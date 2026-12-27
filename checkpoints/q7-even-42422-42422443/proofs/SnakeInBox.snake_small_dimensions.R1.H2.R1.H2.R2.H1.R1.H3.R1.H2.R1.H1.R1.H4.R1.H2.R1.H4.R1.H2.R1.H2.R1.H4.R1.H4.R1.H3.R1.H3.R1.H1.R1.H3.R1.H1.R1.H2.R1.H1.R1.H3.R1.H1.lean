import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s26311 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277145) (lf 90117) (lf 90117)) (node (lf 10625756950164884652056) (lf 102266124582956) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 918844288368394372) (lf 1022431475628900388) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1663147) (lf 990893083829141536) (lf 1663147) (lf 1663147))) (node (node (lf 7379454317793767374980) (lf 113258757996572) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11611234443) (lf 1026938369496236084) (lf 11611234443) (lf 11611234443)) (node (lf 121510062301387) (lf 6493893502061884063756) (lf 121510062301387) (lf 121510062301387)) (node (lf 2023651) (lf 8560172059089269456956) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 786437) (lf 1204243) (lf 1204243)) (node (lf 11215841098488869093392) (lf 15435874400) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1761367) (lf 6493974567954688507918) (lf 1761367) (lf 1761367)) (lf 2089211)) (node (node (lf 1269787) (lf 688156) (lf 1269787) (lf 1269787)) (node (lf 103916399648923) (lf 16845488142) (lf 103916399648923) (lf 103916399648923)) (node (lf 1859747) (lf 990910675210141716) (lf 1859747) (lf 1859747)) (lf 3490079))) (node (node (node (lf 1204363) (lf 3457381) (lf 1204363) (lf 1204363)) (node (lf 88253503491431971867082756) (lf 9372062976718496792620) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486430125394151096454) (lf 1022431476434206768) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16980484269) (lf 118757993938976) (lf 16980484269) (lf 16980484269))) (node (node (lf 1155085) (lf 981871589245796382) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 12482936890) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898083468) (lf 82472767504396) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389566549) (lf 8560262135479863541828) (lf 8389566549) (lf 8389566549))) (node (node (lf 46731190509587) (lf 17046757502) (lf 46731190509587) (lf 46731190509587)) (node (lf 12550824099) (lf 963883576398102606) (lf 12550824099) (lf 12550824099)) (node (lf 53332287348821) (lf 8560136005003482988558) (lf 53332287348821) (lf 53332287348821)) (lf 2089087)) (node (node (lf 981886983952621706) (lf 113256140750876) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 68723570860061) (lf 1044959918052671508) (lf 68723570860061) (lf 68723570860061)) (node (lf 131407277777063) (lf 7969822184643240591382) (lf 131407277777063) (lf 131407277777063)) (lf 3326247))) (node (node (node (lf 122887) (lf 3252619) (lf 122887) (lf 122887)) (node (lf 8486285992611741450374) (lf 138550143057966) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564270279) (lf 1022435875286089788) (lf 14564270279) (lf 14564270279)) (node (lf 17114718383) (lf 6789194543922755797030) (lf 17114718383) (lf 17114718383))) (node (node (lf 81604190059559036492267526) (lf 102263507337268) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8707655931444491223180) (lf 138552156323916) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071970524325265550) (lf 6936714439023520940044) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16712130775)) (node (node (lf 10256777031044682629126) (lf 138547391594580) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16577454265) (lf 9371972927815693402198) (lf 16577454265) (lf 16577454265)) (node (lf 1117012018962432152) (lf 84672327663636) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3416479)) (node (node (lf 18144022454295) (lf 1035953265466703900) (lf 18144022454295) (lf 18144022454295)) (node (lf 69823216705567) (lf 1022413882771505178) (lf 69823216705567) (lf 69823216705567)) (node (lf 136904835916005) (lf 7969714100451206758426) (lf 136904835916005) (lf 136904835916005)) (lf 3309881))) (node (node (node (lf 598057) (lf 3359103) (lf 598057) (lf 598057)) (node (lf 11879653541) (lf 688180) (lf 11879653541) (lf 11879653541)) (node (lf 13758980235) (lf 1022435876628267088) (lf 13758980235) (lf 13758980235)) (node (lf 974965) (lf 114361021104176) (lf 974965) (lf 974965))) (node (node (lf 2214731789) (lf 13691314252) (lf 2214731789) (lf 2214731789)) (node (lf 131404458762415) (lf 16912449620) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107603027) (lf 990896381021896716) (lf 6107603027) (lf 6107603027)) (lf 16712130745)) (node (node (lf 3825410069) (lf 1144001175226662940) (lf 3825410069) (lf 3825410069)) (node (lf 1405154423310975000) (lf 1022431474018287628) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1126020317460381850) (lf 7969822183543728963604) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3244303)) (node (node (lf 105014032031895) (lf 125354929586206) (lf 105014032031895) (lf 105014032031895)) (node (lf 14161584323) (lf 1022424878290599968) (lf 14161584323) (lf 14161584323)) (node (lf 811083) (lf 990910675612794906) (lf 811083) (lf 811083)) (lf 3342663)))) (node (node (node (node (lf 286727) (lf 3473755) (lf 286727) (lf 286727)) (node (lf 10805821584) (lf 117659287601196) (lf 10805821584) (lf 10805821584)) (node (lf 1026932878649892996) (lf 1044959919126413348) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7315693613) (lf 7674692299359418548256) (lf 7315693613) (lf 7315693613))) (node (node (lf 2885787659) (lf 125353251864604) (lf 2885787659) (lf 2885787659)) (node (lf 12550758563) (lf 119853210615860) (lf 12550758563) (lf 12550758563)) (node (lf 121510062301381) (lf 5682263784414951669772) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056403) (lf 990906279847919676) (lf 2056403) (lf 2056403))) (node (node (lf 10134659219) (lf 15301910628) (lf 10134659219) (lf 10134659219)) (node (lf 11879702701) (lf 136354743648356) (lf 11879702701) (lf 11879702701)) (node (lf 12618104419007622332438) (lf 87970459942926) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 1711436586065756268)) (node (node (lf 50031738740763) (lf 15301640220) (lf 50031738740763) (lf 50031738740763)) (node (lf 102816351084699) (lf 1022407285298987028) (lf 102816351084699) (lf 102816351084699)) (node (lf 107598678076773038304280644) (lf 990876590483390486) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277089))) (node (node (node (lf 1597587) (lf 3457383) (lf 1597587) (lf 1597587)) (node (lf 774711505958748292) (lf 1144009971319865390) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1646665) (lf 1044959919931719728) (lf 1646665) (lf 1646665)) (node (lf 7449927727) (lf 6936768495413189017636) (lf 7449927727) (lf 7449927727))) (node (node (lf 81000833945388945089052676) (lf 11543085061) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 126456320278586) (lf 95119232770189) (lf 95119232770189)) (node (lf 12322920480632667160590) (lf 990876589812301836) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7852433461) (lf 118761215164496) (lf 7852433461) (lf 7852433461))) (node (node (lf 83418980732527781374738436) (lf 113258758045774) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 33538930286613) (lf 1144034160575987796) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332287348761) (lf 118756785979406) (lf 53332287348761) (lf 53332287348761)) (lf 1720444884832075838)) (node (node (lf 33537319477275) (lf 6443139100) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723570745373) (lf 1022408384944848918) (lf 68723570745373) (lf 68723570745373)) (node (lf 135805189808295) (lf 990895282181341206) (lf 135805189808295) (lf 135805189808295)) (lf 3457327))) (node (node (node (lf 1171591) (lf 3449251) (lf 1171591) (lf 1171591)) (node (lf 3825541159) (lf 963865984212058158) (lf 3825541159) (lf 3825541159)) (node (lf 15638012101) (lf 1022431477373730878) (lf 15638012101) (lf 15638012101)) (node (lf 1958065) (lf 6936804525309719674918) (lf 1958065) (lf 1958065))) (node (node (lf 113810124955787) (lf 5637570567) (lf 113810124955787) (lf 113810124955787)) (node (lf 1433647) (lf 119860592590926) (lf 1433647) (lf 1433647)) (node (lf 53331750395921) (lf 6936768482219049484300) (lf 53331750395921) (lf 53331750395921)) (lf 2089207)) (node (node (lf 14429659287) (lf 1026938371845161046) (lf 14429659287) (lf 14429659287)) (node (lf 12819259543) (lf 9150612001129799385178) (lf 12819259543) (lf 12819259543)) (node (lf 1558312547387064394) (lf 7010483405318030360596) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3178761)) (node (node (lf 34636831121431) (lf 1144052852273938460) (lf 34636831121431) (lf 34636831121431)) (node (lf 12819325087) (lf 1022431474957811738) (lf 12819325087) (lf 12819325087)) (node (lf 15638241481) (lf 990888685379911706) (lf 15638241481) (lf 15638241481)) (lf 3506491))) (node (node (node (lf 1384583) (lf 3473791) (lf 1384583) (lf 1384583)) (node (lf 15637815465) (lf 15301640244) (lf 15637815465) (lf 15637815465)) (node (lf 14698504387) (lf 1044959922079203408) (lf 14698504387) (lf 14698504387)) (node (lf 974947) (lf 7674692312553558081592) (lf 974947) (lf 974947))) (node (node (lf 5436088337) (lf 13825531982) (lf 5436088337) (lf 5436088337)) (node (lf 105015105872015) (lf 125358687682646) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134419) (lf 114358605185036) (lf 14430134419) (lf 14430134419)) (lf 16712114361)) (node (node (lf 5973155865) (lf 1035922479140667420) (lf 5973155865) (lf 5973155865)) (node (lf 16711622825) (lf 15234859020) (lf 16711622825) (lf 16711622825)) (node (lf 138553297944780) (lf 7674692292762348781588) (lf 138553297944780) (lf 138553297944780)) (lf 3277077)) (node (node (lf 720663361889681550) (lf 139648580960286) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 8338874188302428700867) (lf 124809335013408) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1958125) (lf 6936714450018637217824) (lf 1958125) (lf 1958125)) (lf 3490125)))) (node (node (node (node (lf 548875) (lf 3375457) (lf 548875) (lf 548875)) (node (lf 3422871587) (lf 126455380754476) (lf 3422871587) (lf 3422871587)) (node (lf 113812943986883) (lf 1022425978204897318) (lf 113812943986883) (lf 113812943986883)) (node (lf 1941733) (lf 8560136014899087638560) (lf 1941733) (lf 1941733))) (node (node (lf 11476770955) (lf 139646432673799) (lf 11476770955) (lf 11476770955)) (node (lf 33538393350181) (lf 136347495694388) (lf 33538393350181) (lf 33538393350181)) (node (lf 121509793800333) (lf 6936642381429482881036) (lf 121509793800333) (lf 121509793800333)) (node (lf 1728691) (lf 14765490236) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 16644087928) (lf 10403111059) (lf 10403111059)) (node (lf 11879686289) (lf 139653412798566) (lf 11879686289) (lf 11879686289)) (node (lf 119311441649815) (lf 7674638246268285353998) (lf 119311441649815) (lf 119311441649815)) (lf 14020088513050675347516)) (node (node (lf 102815008776331) (lf 17046683676) (lf 102815008776331) (lf 102815008776331)) (node (lf 9224218816401005428890) (lf 1022424877485293588) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9003074085041039229092) (lf 7969714098252183502870) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3227941))) (node (node (node (lf 172037) (lf 3457387) (lf 172037) (lf 172037)) (node (lf 1026915284316102788) (lf 112161863598126) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 5436416069) (lf 1022431476971077688) (lf 5436416069) (lf 5436416069)) (node (lf 1958119) (lf 7969822192339821985828) (lf 1958119) (lf 1958119))) (node (node (lf 112711552868493) (lf 918828887084204039) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577765) (lf 9371909862027747311674) (lf 130304007577765) (lf 130304007577765)) (node (lf 131405666967695) (lf 7010483400919983849484) (lf 131405666967695) (lf 131405666967695)) (node (lf 2023543) (lf 15571058792) (lf 2023543) (lf 2023543))) (node (node (lf 83572884127876) (lf 1026933973664432206) (lf 83572884127876) (lf 83572884127876)) (node (lf 93091568025198314593337364) (lf 1117018059967332436) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103971162662587912732344344) (lf 6789077440436839301140) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 1148555360443678910)) (node (node (lf 18143888187405) (lf 1026938369496236060) (lf 18143888187405) (lf 18143888187405)) (node (lf 138551150198956) (lf 1022431474689376278) (lf 138551150198956) (lf 138551150198956)) (node (lf 1908841) (lf 107762206408726) (lf 1908841) (lf 1908841)) (lf 3260721))) (node (node (node (lf 57349) (lf 3219847) (lf 57349) (lf 57349)) (node (lf 7046766629) (lf 1135002771931267118) (lf 7046766629) (lf 7046766629)) (node (lf 8560262142083443769540) (lf 124809335308356) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941713) (lf 104464745218086) (lf 1941713) (lf 1941713))) (node (node (lf 7600842263877932630150) (lf 126452763508788) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 34637770711055) (lf 138552290541646) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027448525) (lf 6936804511016068513804) (lf 14027448525) (lf 14027448525)) (lf 2039929)) (node (node (lf 14429708439) (lf 126452897726560) (lf 14429708439) (lf 14429708439)) (node (lf 1107989974287270054) (lf 1022398488668962828) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 121510733439179) (lf 87970862596116) (lf 121510733439179) (lf 121510733439179)) (lf 3293449)) (node (node (lf 34636696870927) (lf 102265185058846) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819226783) (lf 16845586458) (lf 12819226783) (lf 12819226783)) (node (lf 909421) (lf 7969840201240773361690) (lf 909421) (lf 909421)) (lf 3277117))) (node (node (node (lf 1384581) (lf 94566925828124) (lf 1384581) (lf 1384581)) (node (lf 3154485291) (lf 112156629106740) (lf 3154485291) (lf 3154485291)) (node (lf 42336231399437) (lf 15235481688) (lf 42336231399437) (lf 42336231399437)) (node (lf 811059) (lf 118759604551736) (lf 811059) (lf 811059))) (node (node (lf 11879456911) (lf 1106004) (lf 11879456911) (lf 11879456911)) (node (lf 7010555477762724118670) (lf 139652339056726) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48933972369477) (lf 7010429358823966933006) (lf 48933972369477) (lf 48933972369477)) (lf 16711884985)) (node (node (lf 14563877015) (lf 6442876956) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124558541550665770) (lf 1022413881966198798) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 193520556769312) (lf 8560136008302017871892) (lf 193520556769312) (lf 193520556769312)) (lf 3277079)) (node (node (lf 855771350710796430) (lf 1144001175227105310) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 55530505183301) (lf 1044959918857977888) (lf 55530505183301) (lf 55530505183301)) (node (lf 1958115) (lf 91270202834976) (lf 1958115) (lf 1958115)) (lf 3375445)))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 11476983971) (lf 9298122878036193493036) (lf 11476983971) (lf 11476983971)) (node (lf 127007486173379) (lf 1022418282294476848) (lf 127007486173379) (lf 127007486173379)) (node (lf 16980484325) (lf 108862389141536) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624270987) (lf 10604306462) (lf 13624270987) (lf 13624270987)) (node (lf 90671650296583557193433100) (lf 1144050653250650164) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8117504253868195217548) (lf 990873291277369356) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8121131109) (lf 108864805060676) (lf 8121131109) (lf 8121131109))) (node (node (lf 14161240211) (lf 16912539772) (lf 14161240211) (lf 14161240211)) (node (lf 3557187603) (lf 112156629172300) (lf 3557187603) (lf 3557187603)) (node (lf 9076770979996205891734) (lf 7010609502809062080526) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16980484285)) (node (node (lf 120409073868939) (lf 1117004865827602460) (lf 120409073868939) (lf 120409073868939)) (node (lf 33539064504349) (lf 1022435872601735188) (lf 33539064504349) (lf 33539064504349)) (node (lf 57731273252903) (lf 7305658333195195957270) (lf 57731273252903) (lf 57731273252903)) (lf 3162407))) (node (node (node (lf 1220741) (lf 3391859) (lf 1220741) (lf 1220741)) (node (lf 15503532199) (lf 119858445107246) (lf 15503532199) (lf 15503532199)) (node (lf 7047094345) (lf 1044959920468590648) (lf 7047094345) (lf 7047094345)) (node (lf 17114718439) (lf 7969840206738331500580) (lf 17114718439) (lf 17114718439))) (node (node (lf 918828891447050372) (lf 1135001673023848492) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130303739076749) (lf 117661435084876) (lf 130303739076749) (lf 130303739076749)) (node (lf 936862535504150670) (lf 87970325725196) (lf 936862535504150670) (lf 936862535504150670)) (lf 8523800679)) (node (node (lf 10256524826167014998022) (lf 117656804573268) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12416606375) (lf 9371927891819419615318) (lf 12416606375) (lf 12416606375)) (node (lf 136903762043033) (lf 5903651739295679725588) (lf 136903762043033) (lf 136903762043033)) (lf 2072825)) (node (node (lf 10478020867438799962132) (lf 125351037239324) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 16912982188) (lf 16845553686) (lf 16912982188) (lf 16912982188)) (node (lf 13282128667113555558440) (lf 14765178902) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3473717))) (node (node (node (lf 204817) (lf 3441021) (lf 204817) (lf 204817)) (node (lf 11342766245) (lf 102261024309300) (lf 11342766245) (lf 11342766245)) (node (lf 6107553867) (lf 1022435875957178438) (lf 6107553867) (lf 6107553867)) (node (lf 1908913) (lf 7969840213335401267248) (lf 1908913) (lf 1908913))) (node (node (lf 1140973581) (lf 12483338298) (lf 1140973581) (lf 1140973581)) (node (lf 97318524510351) (lf 786516) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027432081) (lf 7969840193544191967244) (lf 14027432081) (lf 14027432081)) (lf 13872496543863466164280)) (node (node (lf 2214797335) (lf 1117018059967332359) (lf 2214797335) (lf 2214797335)) (node (lf 1107989973884518550) (lf 1022413881831981068) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1126020867820241098) (lf 7969732111551181389844) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3244301)) (node (node (lf 88521357615247) (lf 10603888670) (lf 88521357615247) (lf 88521357615247)) (node (lf 1144019321196232862) (lf 1022413883174158368) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 909411) (lf 104463939911706) (lf 909411) (lf 909411)) (lf 3195205))) (node (node (node (lf 1646737) (lf 229381) (lf 1646737) (lf 1646737)) (node (lf 3959775243) (lf 6443139124) (lf 3959775243) (lf 3959775243)) (node (lf 100344827885064449117683724) (lf 2056412) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2007267) (lf 990896384243122236) (lf 2007267) (lf 2007267))) (node (node (lf 14026940557) (lf 14630469637) (lf 14026940557) (lf 14026940557)) (node (lf 8781505959783715618958) (lf 136354072559706) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12544308436063486623764) (lf 6124994650483552600078) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 1040507)) (node (node (lf 12416458905) (lf 12482723868) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124557991190806554) (lf 1022431474152505358) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 843875) (lf 107762072190996) (lf 843875) (lf 843875)) (lf 3277083)) (node (node (lf 53328528777241) (lf 11543150636) (lf 53328528777241) (lf 53328528777241)) (node (lf 97926681079912863791333380) (lf 1022420480512458788) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859787) (lf 990888685782564896) (lf 1859787) (lf 1859787)) (lf 3490133))))) (node (node (node (node (node (lf 155653) (lf 3359067) (lf 155653) (lf 155653)) (node (lf 10625756950164750401552) (lf 9371783753541599313964) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8412634141899923931268) (lf 1022435873675477028) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9224444023323630321834) (lf 101165807632416) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1138699) (lf 5637373959) (lf 1138699) (lf 1138699)) (node (lf 11745452195) (lf 1117010363385823284) (lf 11745452195) (lf 11745452195)) (node (lf 114912724082829) (lf 7674485122781442850828) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023635) (lf 7969885255928744820796) (lf 2023635) (lf 2023635))) (node (node (lf 1543675923) (lf 1089632) (lf 1543675923) (lf 1543675923)) (node (lf 1369121227842846736) (lf 16643981408) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 48934106488855) (lf 6936696425724523053070) (lf 48934106488855) (lf 48934106488855)) (lf 2056411)) (node (node (lf 32437673631771) (lf 14362001436) (lf 32437673631771) (lf 32437673631771)) (node (lf 103916399583387) (lf 1044959917650018318) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876069) (lf 118757188632596) (lf 1876069) (lf 1876069)) (lf 3178785))) (node (node (node (lf 1335435) (lf 3506533) (lf 1335435) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 11677368366) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466154191170060422) (lf 1022435874480783408) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906480301) (lf 14765260832) (lf 15906480301) (lf 15906480301))) (node (node (lf 42333143965709) (lf 1035914784774340638) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915728511147) (lf 117660227125306) (lf 103915728511147) (lf 103915728511147)) (node (lf 1695823) (lf 5903651734897633214476) (lf 1695823) (lf 1695823)) (node (lf 8389566517) (lf 7969930297422576746566) (lf 8389566517) (lf 8389566517))) (node (node (lf 29139004497941) (lf 1026932871938015239) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550824083) (lf 9298276019115222040654) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882133) (lf 104463134605326) (lf 66526426882133) (lf 66526426882133)) (lf 1720444884832141422)) (node (node (lf 981886983751221386) (lf 1026933971449659420) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 33538661785629) (lf 1022401787874983958) (lf 33538661785629) (lf 33538661785629)) (node (lf 135805324288199) (lf 101165136543766) (lf 135805324288199) (lf 135805324288199)) (lf 3375405))) (node (node (node (lf 188423) (lf 3375481) (lf 188423) (lf 188423)) (node (lf 1384489) (lf 139649654702126) (lf 1384489) (lf 1384489)) (node (lf 15638012103) (lf 124809335242812) (lf 15638012103) (lf 15638012103)) (node (lf 16040714415) (lf 6936768496512700645414) (lf 16040714415) (lf 16040714415))) (node (node (lf 81605370651179753903570950) (lf 425989) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8707709976289488486540) (lf 139651667968076) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 7231862344203410636812) (lf 1712209) (lf 1712209)) (lf 2040055)) (node (node (lf 118207768879251) (lf 139646433132551) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416508055) (lf 9298276023513268551766) (lf 12416508055) (lf 12416508055)) (node (lf 1117012018962432152) (lf 6493974571253223391252) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3449251)) (node (node (lf 18144022454287) (lf 1144039658134208540) (lf 18144022454287) (lf 18144022454287)) (node (lf 69823216607263) (lf 1022418280818081818) (lf 69823216607263) (lf 69823216607263)) (node (lf 16712016103) (lf 990879889286758426) (lf 16712016103) (lf 16712016103)) (lf 3359035))) (node (node (node (lf 79791760605869320014184452) (lf 3383707) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12416524453) (lf 14362001460) (lf 12416524453) (lf 12416524453)) (node (lf 13893198019) (lf 124809335406672) (lf 13893198019) (lf 13893198019)) (node (lf 958563) (lf 118759067680816) (lf 958563) (lf 958563))) (node (node (lf 3288473613) (lf 13825064965) (lf 3288473613) (lf 3288473613)) (node (lf 131403519221903) (lf 17046683732) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107619411) (lf 7969876222341210996748) (lf 6107619411) (lf 6107619411)) (lf 136905775325369)) (node (node (lf 5972893717) (lf 94561490010140) (lf 5972893717) (lf 5972893717)) (node (lf 11511308765289616048152) (lf 1022435872064864268) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 139103053766861) (lf 990893083023835156) (lf 139103053766861) (lf 139103053766861)) (lf 3260687)) (node (node (lf 105014032031887) (lf 126454441230366) (lf 105014032031887) (lf 105014032031887)) (node (lf 13624729795) (lf 1022425977802244128) (lf 13624729795) (lf 13624729795)) (node (lf 811051) (lf 14765211674) (lf 811051) (lf 811051)) (lf 3375437)))) (node (node (node (node (lf 548871) (lf 3490139) (lf 548871) (lf 548871)) (node (lf 88521290481808) (lf 119858310889516) (lf 88521290481808) (lf 88521290481808)) (node (lf 1630279) (lf 1022413883576811558) (lf 1630279) (lf 1630279)) (node (lf 8389501005) (lf 7969840204539308245024) (lf 8389501005) (lf 8389501005))) (node (node (lf 1812062219) (lf 136348368306204) (lf 1812062219) (lf 1812062219)) (node (lf 12550758539) (lf 1144034160575987764) (lf 12550758539) (lf 12550758539)) (node (lf 114912724033677) (lf 5903624713299868942348) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056371) (lf 114361826410556) (lf 2056371) (lf 2056371))) (node (node (lf 10403094675) (lf 15435874309) (lf 10403094675) (lf 10403094675)) (node (lf 11879702697) (lf 139653278580836) (lf 11879702697) (lf 11879702697)) (node (lf 119311441748167) (lf 6936723447322287325198) (lf 119311441748167) (lf 119311441748167)) (lf 14020088513050675347516)) (node (node (lf 85232590831888008332066826) (lf 15435874332) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9224227824150620029098) (lf 1022413882368851988) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 107598678076773038304280612) (lf 84672461881366) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3326241))) (node (node (node (lf 1597603) (lf 3309929) (lf 1597603) (lf 1597603)) (node (lf 8412490009117514285188) (lf 102266258800686) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4899528773) (lf 1022420481854636088) (lf 4899528773) (lf 4899528773)) (node (lf 8523735119) (lf 7231916400593078714404) (lf 8523735119) (lf 8523735119))) (node (node (lf 81000834017446539126980612) (lf 11543814188) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460059277) (lf 136351925076026) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858300615) (lf 84671790792716) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980582645) (lf 8560262142076933308496) (lf 16980582645) (lf 16980582645))) (node (node (lf 83418980840614172431630340) (lf 963883579015348302) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339638464533) (lf 125351037239380) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526963769429) (lf 14765113358) (lf 66526963769429) (lf 66526963769429)) (lf 14093884496544902529086)) (node (node (lf 15944730714125) (lf 125351037141020) (lf 15944730714125) (lf 15944730714125)) (node (lf 11658900734476825231388) (lf 1022418280549646358) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 9076870068535266394310) (lf 103364159832086) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3178801))) (node (node (node (lf 1237127) (lf 3473785) (lf 1237127) (lf 1237127)) (node (lf 7046766631) (lf 9150548926545760272430) (lf 7046766631) (lf 7046766631)) (node (lf 14564335817) (lf 1044959920871243838) (lf 14564335817) (lf 14564335817)) (node (lf 1941737) (lf 8560118003799113007142) (lf 1941737) (lf 1941737))) (node (node (lf 113811198828687) (lf 6442876935) (lf 113811198828687) (lf 113811198828687)) (node (lf 34637904994343) (lf 13825212494) (lf 34637904994343) (lf 34637904994343)) (node (lf 101553310987325458780586000) (lf 7969786150348663422988) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16577781975)) (node (node (lf 10671546515) (lf 1035945571099918422) (lf 10671546515) (lf 10671546515)) (node (lf 12819161239) (lf 1117018059967332448) (lf 12819161239) (lf 12819161239)) (node (lf 1558312547387064346) (lf 7231844334202947633172) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3211529)) (node (node (lf 34636831121423) (lf 94568603549726) (lf 34636831121423) (lf 34636831121423)) (node (lf 17114325179) (lf 1022435873004388378) (lf 17114325179) (lf 17114325179)) (node (lf 16712016073) (lf 96767358402586) (lf 16712016073) (lf 16712016073)) (lf 3522875))) (node (node (node (lf 1646727) (lf 3506559) (lf 1646727) (lf 1646727)) (node (lf 15637881001) (lf 16643981364) (lf 15637881001) (lf 15637881001)) (node (lf 14698504331) (lf 120960775381080) (lf 14698504331) (lf 14698504331)) (node (lf 974931) (lf 990895284463042616) (lf 974931) (lf 974931))) (node (node (lf 5436219409) (lf 688133) (lf 5436219409) (lf 5436219409)) (node (lf 131404458746023) (lf 126458199326806) (lf 131404458746023) (lf 131404458746023)) (node (lf 14698569923) (lf 990910674673270796) (lf 14698569923) (lf 14698569923)) (lf 136905641107641)) (node (node (lf 10268893333) (lf 1116987273641295900) (lf 10268893333) (lf 10268893333)) (node (lf 16711622809) (lf 1044959917515800588) (lf 16711622809) (lf 16711622809)) (node (lf 16913244364) (lf 7969840197942238478356) (lf 16913244364) (lf 16913244364)) (lf 3293461)) (node (node (lf 855771900802187414) (lf 963857187447930910) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1613893) (lf 138003474546720) (lf 1613893) (lf 1613893)) (node (lf 1941731) (lf 990882088712699936) (lf 1941731) (lf 1941731)) (lf 3457359)))) (node (node (node (node (lf 286739) (lf 3408225) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 138550008840236) (lf 11208532131) (lf 11208532131)) (node (lf 118211393167559) (lf 1022431475763118118) (lf 118211393167559) (lf 118211393167559)) (node (lf 2072813) (lf 990896382364074016) (lf 2072813) (lf 2072813))) (node (node (lf 13624254603) (lf 10603446277) (lf 13624254603) (lf 13624254603)) (node (lf 26941055082509) (lf 139646433230900) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 7010429357724455305228) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224480056518695862450) (lf 114361960628286) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013723795) (lf 16643981319) (lf 12013723795) (lf 12013723795)) (node (lf 797232803100295312) (lf 138555109113976) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1108004270019068102) (lf 96766553096206) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 16980549853)) (node (node (lf 120407194820747) (lf 112156629106716) (lf 120407194820747) (lf 120407194820747)) (node (lf 9224227823600260169882) (lf 1022425976996937748) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8707908163813707907236) (lf 990879889018322966) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3260709))) (node (node (node (lf 303109) (lf 3285391) (lf 303109) (lf 303109)) (node (lf 1368103) (lf 113261375242286) (lf 1368103) (lf 1368103)) (node (lf 5973286981) (lf 1022435875017654328) (lf 5973286981) (lf 5973286981)) (node (lf 2089199) (lf 990893084097576996) (lf 2089199) (lf 2089199))) (node (node (lf 774698310208405636) (lf 1026915281966759980) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915728511117) (lf 9371927876426256826426) (lf 103915728511117) (lf 103915728511117)) (node (lf 113813078204559) (lf 7674566187574735667212) (lf 113813078204559) (lf 113813078204559)) (lf 8523817079)) (node (node (lf 10000416900) (lf 1035941172919189582) (lf 10000416900) (lf 10000416900)) (node (lf 93091568025196665124454420) (lf 1117019159478976596) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103972048137830297584074776) (lf 7969669061156398088212) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 17114833145)) (node (node (lf 33537319477269) (lf 1035945568885194780) (lf 33537319477269) (lf 33537319477269)) (node (lf 16912982202) (lf 1022435872735952918) (lf 16912982202) (lf 16912982202)) (node (lf 66527500755045) (lf 108861718052886) (lf 66527500755045) (lf 66527500755045)) (lf 3309873))) (node (node (node (lf 139271) (lf 3375485) (lf 139271) (lf 139271)) (node (lf 3825606697) (lf 9298276001523035996206) (lf 3825606697) (lf 3825606697)) (node (lf 1663051) (lf 15235317828) (lf 1663051) (lf 1663051)) (node (lf 1941681) (lf 6936804530807277813808) (lf 1941681) (lf 1941681))) (node (node (lf 7600842271574581174406) (lf 136348368306228) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 91277957943850287122169870) (lf 139651802185806) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027448521) (lf 990893082486964236) (lf 14027448521) (lf 14027448521)) (lf 66528440164409)) (node (node (lf 7895918115861830975622) (lf 139646903238752) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1107989974287270038) (lf 1022401787203895308) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 121510733439131) (lf 8560009907512451268628) (lf 121510733439131) (lf 121510733439131)) (lf 3326217)) (node (node (lf 34636696838159) (lf 9371783745845017919518) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114325167) (lf 1044959918455324698) (lf 17114325167) (lf 17114325167)) (node (lf 893027) (lf 990895282449776666) (lf 893027) (lf 893027)) (lf 3309887))) (node (node (node (lf 1646725) (lf 8925904924) (lf 1646725) (lf 1646725)) (node (lf 3959791659) (lf 1144026463994478644) (lf 3959791659) (lf 3959791659)) (node (lf 44535388872717) (lf 14496522328) (lf 44535388872717) (lf 44535388872717)) (node (lf 679987) (lf 1044956072177893432) (lf 679987) (lf 679987))) (node (node (lf 14026940559) (lf 14362001413) (lf 14026940559) (lf 14026940559)) (node (lf 8781505959783715651750) (lf 14630518874) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972254741) (lf 990873291411587086) (lf 48933972254741) (lf 48933972254741)) (lf 136904835801273)) (node (node (lf 10805780629) (lf 125351036878876) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124558541550665754) (lf 1022418280012775438) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1585320401054597152) (lf 990896381558767636) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3293463)) (node (node (lf 1318945) (lf 963857188119035934) (lf 1318945) (lf 1318945)) (node (lf 55531042054213) (lf 1022408385884373028) (lf 55531042054213) (lf 55531042054213)) (node (lf 2056431) (lf 6789194540624220913696) (lf 2056431) (lf 2056431)) (lf 3391829)))) (node (node (node (node (lf 1335429) (lf 3375461) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 981879283209945132) (lf 1351717) (lf 1351717)) (node (lf 127008023044291) (lf 1022420481317765168) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906676941) (lf 990906277968871456) (lf 15906676941) (lf 15906676941))) (node (node (lf 11476885643) (lf 918821194462494750) (lf 11476885643) (lf 11476885643)) (node (lf 90673421238059478307651620) (lf 1144052852273938484) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707800064226900869260) (lf 81373255860236) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8121131093) (lf 7969930296323065118788) (lf 8121131093) (lf 8121131093))) (node (node (lf 7748434236364146507923) (lf 17046683653) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1532083) (lf 1144026463994544204) (lf 1532083) (lf 1532083)) (node (lf 1108004270018969750) (lf 7969840194643703595022) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 16980353213)) (node (node (lf 837756402512576650) (lf 1144026463994478620) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 68723570860085) (lf 120956211978260) (lf 68723570860085) (lf 68723570860085)) (node (lf 108203214782563847118798918) (lf 91269531746326) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3227943))) (node (node (node (lf 1351813) (lf 3424627) (lf 1351813) (lf 1351813)) (node (lf 11745419427) (lf 11677728814) (lf 11745419427) (lf 11745419427)) (node (lf 7047159881) (lf 1022424880169648188) (lf 7047159881) (lf 7047159881)) (node (lf 16040911055) (lf 7969876235535350530084) (lf 16040911055) (lf 16040911055))) (node (node (lf 918828891648401540) (lf 1144008872278605868) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130304812884109) (lf 119860458373196) (lf 130304812884109) (lf 130304812884109)) (node (lf 8781587041621250719886) (lf 8560009903114404757516) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 8523800663)) (node (node (lf 84023517438318590189256710) (lf 125353251864660) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416606359) (lf 1035945568885276758) (lf 12416606359) (lf 12416606359)) (node (lf 136354006221000) (lf 6936669407425293664276) (lf 136354006221000) (lf 136354006221000)) (lf 17047716088)) (node (node (lf 10478020867438799962124) (lf 126450683084828) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1564735) (lf 1044959918186889238) (lf 1564735) (lf 1564735)) (node (lf 13282196222757367775272) (lf 127553416003606) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3211577))) (node (node (node (lf 335889) (lf 3473789) (lf 335889) (lf 335889)) (node (lf 11879653543) (lf 1035930175722176564) (lf 11879653543) (lf 11879653543)) (node (lf 13893214411) (lf 124809335324742) (lf 13893214411) (lf 13893214411)) (node (lf 15638077617) (lf 990895283926171696) (lf 15638077617) (lf 15638077617))) (node (node (lf 2214731791) (lf 927843786880041018) (lf 2214731791) (lf 2214731791)) (node (lf 105015240155303) (lf 15301640276) (lf 105015240155303) (lf 105015240155303)) (node (lf 941365585509941392) (lf 990895281510252556) (lf 941365585509941392) (lf 941365585509941392)) (lf 13872496543863466033208)) (node (node (lf 3825410071) (lf 1135033558861054054) (lf 3825410071) (lf 3825410071)) (node (lf 1515577) (lf 1022418279878557708) (lf 1515577) (lf 1515577)) (node (lf 1126020867820241050) (lf 990882087907393556) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3260685)) (node (node (lf 105014166282395) (lf 117658348077086) (lf 105014166282395) (lf 105014166282395)) (node (lf 4765294659) (lf 1022418281220735008) (lf 4765294659) (lf 4765294659)) (node (lf 1007727) (lf 990899680496353306) (lf 1007727) (lf 1007727)) (lf 3260741))) (node (node (node (lf 1384601) (lf 1089564) (lf 1384601) (lf 1384601)) (node (lf 11745468587) (lf 125351037141044) (lf 11745468587) (lf 11745468587)) (node (lf 12249124497688531386380) (lf 127558584336488) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2007251) (lf 104466221613116) (lf 2007251) (lf 2007251))) (node (node (lf 11879587985) (lf 14630821978) (lf 11879587985) (lf 11879587985)) (node (lf 8781505959233624260750) (lf 138553095848026) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974708232082422267924) (lf 82472901722126) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1007707)) (node (node (lf 14563942553) (lf 1144016568389681180) (lf 14563942553) (lf 14563942553)) (node (lf 105016045559987) (lf 1022435872199081998) (lf 105016045559987) (lf 105016045559987)) (node (lf 1876195) (lf 108861583835156) (lf 1876195) (lf 1876195)) (lf 3375389)) (node (node (lf 53328528777233) (lf 963864884029063212) (lf 53328528777233) (lf 53328528777233)) (node (lf 97926681115943860034904068) (lf 1022421580024102948) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1859755) (lf 96767761055776) (lf 1859755) (lf 1859755)) (lf 3408215))))) (node (node (node (node (node (lf 90119) (lf 3391835) (lf 90119) (lf 90119)) (node (lf 88521290481808) (lf 112161729380396) (lf 88521290481808) (lf 88521290481808)) (node (lf 1026930679425286276) (lf 124809335046180) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8389501029) (lf 7010609512704666730528) (lf 8389501029) (lf 8389501029))) (node (node (lf 1006739467) (lf 117656804573212) (lf 1006739467) (lf 1006739467)) (node (lf 12550791339) (lf 1135024762163740724) (lf 12550791339) (lf 12550791339)) (node (lf 112713566560397) (lf 990869992742436876) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023603) (lf 108864268189756) (lf 2023603) (lf 2023603))) (node (node (lf 1812111379) (lf 1106016) (lf 1812111379) (lf 1812111379)) (node (lf 1369121227708629008) (lf 16912449632) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 12618104419557713788998) (lf 7674566188674247294990) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 2056379)) (node (node (lf 50029859676187) (lf 14630469660) (lf 50029859676187) (lf 50029859676187)) (node (lf 105015911276699) (lf 1022401787740766228) (lf 105015911276699) (lf 105015911276699)) (node (lf 59930430971941) (lf 14765162516) (lf 59930430971941) (lf 59930430971941)) (lf 3211553))) (node (node (node (lf 1597579) (lf 3408231) (lf 1597579) (lf 1597579)) (node (lf 88255274414894044227608580) (lf 95663954493486) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8486466157489772093574) (lf 124809335144496) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8523735143) (lf 127554087092256) (lf 8523735143) (lf 8523735143))) (node (node (lf 42334217805837) (lf 1116979578067157022) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292621) (lf 119859250413626) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535523106831) (lf 6936669403027247153164) (lf 44535523106831) (lf 44535523106831)) (node (lf 7852564565) (lf 118760544075846) (lf 7852564565) (lf 7852564565))) (node (node (lf 46732801187861) (lf 1035940073407561804) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638579221) (lf 117654187327572) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332287348809) (lf 107761669537806) (lf 53332287348809) (lf 53332287348809)) (lf 14093884496544902529086)) (node (node (lf 18143888236565) (lf 1035941170838618140) (lf 18143888236565) (lf 18143888236565)) (node (lf 68723570810925) (lf 1022405086409916438) (lf 68723570810925) (lf 68723570810925)) (node (lf 128108608413863) (lf 7010609507207108591638) (lf 128108608413863) (lf 128108608413863)) (lf 3440941))) (node (node (node (lf 319495) (lf 3408249) (lf 319495) (lf 319495)) (node (lf 2751782949) (lf 927837187193028654) (lf 2751782949) (lf 2751782949)) (node (lf 14027399365) (lf 15235252284) (lf 14027399365) (lf 14027399365)) (node (lf 1958121) (lf 96768163708966) (lf 1958121) (lf 1958121))) (node (node (lf 113810124972175) (lf 1089588) (lf 113810124972175) (lf 113810124972175)) (node (lf 8707709974640019669132) (lf 13825114190) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412365) (lf 7969732107153134878732) (lf 53331750412365) (lf 53331750412365)) (lf 17114783975)) (node (node (lf 10671562903) (lf 117656804655190) (lf 10671562903) (lf 10671562903)) (node (lf 16577405079) (lf 9372062999808240975958) (lf 16577405079) (lf 16577405079)) (node (lf 136354006106264) (lf 6789122476433113088020) (lf 136354006106264) (lf 136354006106264)) (lf 3514795)) (node (node (lf 34636831121435) (lf 1117019159478976540) (lf 34636831121435) (lf 34636831121435)) (node (lf 1432179320012783646) (lf 1022420479841370138) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 15638257833) (lf 87971265249306) (lf 15638257833) (lf 15638257833)) (lf 3391803))) (node (node (node (lf 1187975) (lf 3408255) (lf 1187975) (lf 1187975)) (node (lf 15637749925) (lf 14630469684) (lf 15637749925) (lf 15637749925)) (node (lf 14698537163) (lf 15235416144) (lf 14698537163) (lf 14698537163)) (node (lf 958547) (lf 14765391920) (lf 958547) (lf 958547))) (node (node (lf 5435957261) (lf 13825515598) (lf 5435957261) (lf 5435957261)) (node (lf 96218744414351) (lf 119861129461846) (lf 96218744414351) (lf 96218744414351)) (node (lf 14698602707) (lf 990899679556829196) (lf 14698602707) (lf 14698602707)) (lf 16712114409)) (node (node (lf 3825475609) (lf 11543085084) (lf 3825475609) (lf 3825475609)) (node (lf 1405189058262794264) (lf 124809334849548) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 14832845004) (lf 7010609506107596963860) (lf 14832845004) (lf 14832845004)) (lf 3195157)) (node (node (lf 105014031999119) (lf 136350046027806) (lf 105014031999119) (lf 105014031999119)) (node (lf 14161600707) (lf 1022431475360464928) (lf 14161600707) (lf 14161600707)) (node (lf 614443) (lf 127553684439066) (lf 614443) (lf 614443)) (lf 3440973)))) (node (node (node (node (lf 155659) (lf 3539291) (lf 155659) (lf 155659)) (node (lf 10805772432) (lf 11543511084) (lf 10805772432) (lf 10805772432)) (node (lf 56630687948871) (lf 1022418281623388198) (lf 56630687948871) (lf 56630687948871)) (node (lf 8389500973) (lf 990895282852429856) (lf 8389500973) (lf 8389500973))) (node (node (lf 9597722763) (lf 136347495137287) (lf 9597722763) (lf 9597722763)) (node (lf 6862972516324592599178) (lf 125351037239348) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510062301325) (lf 6051198665889813790732) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859795) (lf 990910677894496316) (lf 1859795) (lf 1859795))) (node (node (lf 12013707411) (lf 15436128358) (lf 12013707411) (lf 12013707411)) (node (lf 11879702673) (lf 136354877866086) (lf 11879702673) (lf 11879702673)) (node (lf 119311441748119) (lf 91268994875406) (lf 119311441748119) (lf 119311441748119)) (lf 1711436586065756220)) (node (node (lf 102815008776339) (lf 16643981340) (lf 102815008776339) (lf 102815008776339)) (node (lf 9224227824150620029082) (lf 1022418280415428628) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 107598678076771388835266596) (lf 6789122477532624715798) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3178789))) (node (node (node (lf 7158066364012550996100) (lf 3342697) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026913085091496068) (lf 9150422825756193669166) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5973286983) (lf 1022424879901212728) (lf 5973286983) (lf 5973286983)) (node (lf 8523735087) (lf 7969786163542802956324) (lf 8523735087) (lf 8523735087))) (node (node (lf 81000834017453136398098436) (lf 11543085063) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 103915728511141) (lf 138550948364346) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858300559) (lf 6493974566855176880140) (lf 114912858300559) (lf 114912858300559)) (node (lf 16712114405) (lf 14765654096) (lf 16712114405) (lf 16712114405))) (node (node (lf 83418980840616371656237060) (lf 981897977524863054) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 33538661720085) (lf 126450683084884) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526963769417) (lf 127552879132686) (lf 66526963769417) (lf 66526963769417)) (lf 17114783935)) (node (node (lf 33537051025429) (lf 126450682986524) (lf 33537051025429) (lf 33537051025429)) (node (lf 139100906021037) (lf 1022420479572934678) (lf 139100906021037) (lf 139100906021037)) (node (lf 9076870068535266394278) (lf 990896381692985366) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211569))) (node (node (node (lf 1368199) (lf 3506553) (lf 1368199) (lf 1368199)) (node (lf 3288670245) (lf 9298122879135705120814) (lf 3288670245) (lf 3288670245)) (node (lf 15638077641) (lf 1022425980218163268) (lf 15638077641) (lf 15638077641)) (node (lf 15906709713) (lf 7010609516003201613862) (lf 15906709713) (lf 15906709713))) (node (node (lf 6420178585566483398790) (lf 125353251864628) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 26941189316623) (lf 126457662455886) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396576851988690042896) (lf 990888684440387596) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2023655)) (node (node (lf 118208171532435) (lf 1117010364392734806) (lf 118208171532435) (lf 118208171532435)) (node (lf 16577454231) (lf 1144050653250650208) (lf 16577454231) (lf 16577454231)) (node (lf 1558312547386998810) (lf 7969714097152671875092) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3227913)) (node (node (lf 17044242358287) (lf 95668115193886) (lf 17044242358287) (lf 17044242358287)) (node (lf 105015911243935) (lf 124809334964250) (lf 105015911243935) (lf 105015911243935)) (node (lf 16712016041) (lf 990893083426488346) (lf 16712016041) (lf 16712016041)) (lf 3195197))) (node (node (node (lf 1187973) (lf 3539327) (lf 1187973) (lf 1187973)) (node (lf 8560118009301034123428) (lf 16912449588) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8043708269824413548682) (lf 124809335472216) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974899) (lf 103366441533496) (lf 974899) (lf 974899))) (node (node (lf 9731956877) (lf 1089620) (lf 9731956877) (lf 9731956877)) (node (lf 131403384938639) (lf 136353804124246) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698569875) (lf 118756651761676) (lf 14698569875) (lf 14698569875)) (lf 16712016089)) (node (node (lf 10805780631) (lf 11677319196) (lf 10805780631) (lf 10805780631)) (node (lf 136351858360472) (lf 1022405085873045518) (lf 136351858360472) (lf 136351858360472)) (node (lf 53332287299617) (lf 990895282047123476) (lf 53332287299617) (lf 53332287299617)) (lf 3162391)) (node (node (lf 855771900802187406) (lf 86867861733406) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 55530505150531) (lf 15235022880) (lf 55530505150531) (lf 55530505150531)) (node (lf 1941707) (lf 90170691190816) (lf 1941707) (lf 1941707)) (lf 3244369)))) (node (node (node (node (lf 548899) (lf 3440993) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 139649520484396) (lf 11476967587) (lf 11476967587)) (node (lf 127007486189767) (lf 124809335062566) (lf 127007486189767) (lf 127007486189767)) (node (lf 1941709) (lf 104464342564896) (lf 1941709) (lf 1941709))) (node (node (lf 10403045515) (lf 10604290078) (lf 10403045515) (lf 10403045515)) (node (lf 33538393350157) (lf 1117018059967332404) (lf 33538393350157) (lf 33538393350157)) (node (lf 130306960629901) (lf 7231790286609372577804) (lf 130306960629901) (lf 130306960629901)) (node (lf 2007157) (lf 118760007204926) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 16912449541) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 139654620758136) (lf 1466419) (lf 1466419)) (node (lf 972895731106496662) (lf 6936804512115580141582) (lf 972895731106496662) (lf 972895731106496662)) (lf 16980549821)) (node (node (lf 120409073901723) (lf 1026932871938015260) (lf 120409073901723) (lf 120409073901723)) (node (lf 1548349) (lf 1022431474555158548) (lf 1548349) (lf 1548349)) (node (lf 9003074083391570215076) (lf 87970996813846) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3309861))) (node (node (node (lf 565253) (lf 3482023) (lf 565253) (lf 565253)) (node (lf 10846892702916925472774) (lf 11677630510) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7047028805) (lf 124809335210040) (lf 7047028805) (lf 7047028805)) (node (lf 1958095) (lf 8560118002699601379364) (lf 1958095) (lf 1958095))) (node (node (lf 918813498284261508) (lf 1026915279751708679) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130304812916909) (lf 9150611983537613340730) (lf 130304812916909) (lf 130304812916909)) (node (lf 131405532684431) (lf 7969714092754625363980) (lf 131405532684431) (lf 131405532684431)) (lf 8121147495)) (node (node (lf 10201768068) (lf 1035941173053407310) (lf 10201768068) (lf 10201768068)) (node (lf 93091568025198314593222676) (lf 1144050653250650196) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103972048137830297449857048) (lf 990874391325884436) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 2089213)) (node (node (lf 33537319477261) (lf 1144031961552699420) (lf 33537319477261) (lf 33537319477261)) (node (lf 138551150198956) (lf 124809334931478) (lf 138551150198956) (lf 138551150198956)) (node (lf 57731273498697) (lf 114359276273686) (lf 57731273498697) (lf 57731273498697)) (lf 3375413))) (node (node (node (lf 204807) (lf 3391869) (lf 204807) (lf 204807)) (node (lf 7046832169) (lf 9372062977818008420398) (lf 7046832169) (lf 7046832169)) (node (lf 5302231115) (lf 1044959921273897028) (lf 5302231115) (lf 5302231115)) (node (lf 15906513073) (lf 8560118009296671146032) (lf 15906513073) (lf 15906513073))) (node (node (lf 7600842271574514024582) (lf 138547391594548) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 91277957943849737030778894) (lf 14362001492) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027448465) (lf 7010609501709550452748) (lf 14027448465) (lf 14027448465)) (lf 66527500640313)) (node (node (lf 1253401) (lf 1035953267547095140) (lf 1253401) (lf 1253401)) (node (lf 1107986675349635222) (lf 1022405085738827788) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 121510733373595) (lf 6493992585651732906004) (lf 121510733373595) (lf 121510733373595)) (lf 3178765)) (node (node (lf 10551816850933027127310) (lf 112160789856286) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 17114325151) (lf 1022407286104293408) (lf 17114325151) (lf 17114325151)) (node (lf 893003) (lf 103364428267546) (lf 893003) (lf 893003)) (lf 3350935))) (node (node (node (lf 1253521) (lf 3489890311) (lf 1253521) (lf 1253521)) (node (lf 3959808043) (lf 1144027563506122804) (lf 3959808043) (lf 3959808043)) (node (lf 12249124497688531386436) (lf 1044959922616074328) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 111830139851395718072385586) (lf 7231979464182001549372) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805715085) (lf 14362386518) (lf 10805715085) (lf 10805715085)) (node (lf 8781442908838841073806) (lf 125358956118106) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12544308436063486623812) (lf 81373390077966) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 9187586568371679461560)) (node (node (lf 12416393365) (lf 126450682724380) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124558541550600218) (lf 1022420479036063758) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1859683) (lf 7969876226739257507860) (lf 1859683) (lf 1859683)) (lf 3326231)) (node (node (lf 18144022470673) (lf 9150548917749667250206) (lf 18144022470673) (lf 18144022470673)) (node (lf 55531042086981) (lf 1022413883442593828) (lf 55531042086981) (lf 55531042086981)) (node (lf 1958091) (lf 6936768493214165762080) (lf 1958091) (lf 1958091)) (lf 3424597)))) (node (node (node (node (lf 1138823) (lf 3391845) (lf 1138823) (lf 1138823)) (node (lf 55528894308389) (lf 1135001672419639340) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023109831) (lf 1022424879364341808) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906676909) (lf 114359947362336) (lf 15906676909) (lf 15906676909))) (node (node (lf 13624369291) (lf 927828393717252126) (lf 13624369291) (lf 13624369291)) (node (lf 90673421238057828838834188) (lf 112162668904506) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854109071898132620) (lf 8559955859918876213260) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8121131061) (lf 114362363281476) (lf 8121131061) (lf 8121131061))) (node (node (lf 1220629) (lf 17046741118) (lf 1220629) (lf 1220629)) (node (lf 1466531) (lf 1135019264605683788) (lf 1466531) (lf 1466531)) (node (lf 1108003719927611542) (lf 990895281644470286) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 139104664395965)) (node (node (lf 981871590588432522) (lf 113255335444508) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 33539064438813) (lf 124809334915092) (lf 33539064438813) (lf 33539064438813)) (node (lf 108203214782563847118798886) (lf 96767089967126) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260711))) (node (node (node (lf 1613957) (lf 3506547) (lf 1613957) (lf 1613957)) (node (lf 15503515811) (lf 126455514972206) (lf 15503515811) (lf 15503515811)) (node (lf 13490512069) (lf 1022431477239513148) (lf 13490512069) (lf 13490512069)) (node (lf 16040911023) (lf 990899681167441956) (lf 16040911023) (lf 16040911023))) (node (node (lf 1171471) (lf 11678031918) (lf 1171471) (lf 1171471)) (node (lf 6936768500368374268044) (lf 13690994764) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1071971074416656526) (lf 6493992581253686394892) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 7986798679)) (node (node (lf 10256777027746147745798) (lf 125351037140999) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12819308711) (lf 1135024762163822678) (lf 12819308711) (lf 12819308711)) (node (lf 119311374549144) (lf 7010456383720266088468) (lf 119311374549144) (lf 119311374549144)) (lf 3162371)) (node (node (lf 10478020865789331144716) (lf 138546787385372) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 34638576082975) (lf 1022405086678351898) (lf 34638576082975) (lf 34638576082975)) (node (lf 13282196222757233557544) (lf 6936696432321592819738) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3227961))) (node (node (node (lf 598033) (lf 3506557) (lf 598033) (lf 598033)) (node (lf 12416524455) (lf 13690830900) (lf 12416524455) (lf 12416524455)) (node (lf 13758980291) (lf 15235334214) (lf 13758980291) (lf 13758980291)) (node (lf 1712305) (lf 103365904662576) (lf 1712305) (lf 1712305))) (node (node (lf 3288473615) (lf 13690830853) (lf 3288473615) (lf 3288473615)) (node (lf 97318524477583) (lf 15435874388) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728595) (lf 103363488743436) (lf 1728595) (lf 1728595)) (lf 16712130793)) (node (node (lf 5972893719) (lf 1135043454465704056) (lf 5972893719) (lf 5972893719)) (node (lf 66524279119913) (lf 1022420478901846028) (lf 66524279119913) (lf 66524279119913)) (node (lf 1126020867820175514) (lf 6936768486617095995412) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3293453)) (node (node (lf 105014166282391) (lf 119857371365406) (lf 105014166282391) (lf 105014166282391)) (node (lf 13356277955) (lf 1022420480244023328) (lf 13356277955) (lf 13356277955)) (node (lf 909387) (lf 990906277566218266) (lf 909387) (lf 909387)) (lf 3293509))) (node (node (node (lf 1646745) (lf 229383) (lf 1646745) (lf 1646745)) (node (lf 11611234467) (lf 136347495596084) (lf 11611234467) (lf 11611234467)) (node (lf 12249124496039062568972) (lf 15571116136) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007219) (lf 8560145037491505184828) (lf 2007219) (lf 2007219))) (node (node (lf 14027071633) (lf 14630469639) (lf 14027071633) (lf 14027071633)) (node (lf 1450033) (lf 139652607492186) (lf 1450033) (lf 1450033)) (node (lf 12544308434414017740820) (lf 990876589946519566) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1007675)) (node (node (lf 14564139161) (lf 13690830876) (lf 14564139161) (lf 14564139161)) (node (lf 105016045559979) (lf 124809334865934) (lf 105016045559979) (lf 105016045559979)) (node (lf 1892579) (lf 990906277163565076) (lf 1892579) (lf 1892579)) (lf 3490077)) (node (node (lf 10625473221738958618640) (lf 94564442865708) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 125907840311491) (lf 1022424878559035428) (lf 125907840311491) (lf 125907840311491)) (node (lf 2056395) (lf 6936804522011184791584) (lf 2056395) (lf 2056395)) (lf 3424599))))) (node (node (node (node (node (lf 155655) (lf 3440987) (lf 155655) (lf 155655)) (node (lf 10805821592) (lf 11543412780) (lf 10805821592) (lf 10805821592)) (node (lf 1026932878448541828) (lf 15235055652) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315693645) (lf 7231970441589584003104) (lf 7315693645) (lf 7315693645))) (node (node (lf 1812045835) (lf 9060483100) (lf 1812045835) (lf 1812045835)) (node (lf 11745452171) (lf 1144031961552699444) (lf 11745452171) (lf 11745452171)) (node (lf 121509793849485) (lf 78074720927756) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056419) (lf 7969930291925018607676) (lf 2056419) (lf 2056419))) (node (node (lf 1812127763) (lf 15301640197) (lf 1812127763) (lf 1812127763)) (node (lf 97318524526761) (lf 17046683744) (lf 97318524526761) (lf 97318524526761)) (node (lf 12618104419557713788950) (lf 990879888481452046) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 2072701)) (node (node (lf 50031738724379) (lf 786460) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911211163) (lf 1022405086275698708) (lf 105015911211163) (lf 105015911211163)) (node (lf 57731139018789) (lf 1044956069761974292) (lf 57731139018789) (lf 57731139018789)) (lf 3244321))) (node (node (node (lf 1335443) (lf 3424615) (lf 1335443) (lf 1335443)) (node (lf 125905692565667) (lf 1116988373152989230) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466157489704943750) (lf 15235153968) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449927759) (lf 6789194542823244169252) (lf 7449927759) (lf 7449927759))) (node (node (lf 80999653353768227677749252) (lf 94566925893676) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915460059301) (lf 12483035194) (lf 103915460059301) (lf 103915460059301)) (node (lf 12322920481182758551566) (lf 7969687071156861091852) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7852564533) (lf 14765572166) (lf 7852564533) (lf 7852564533))) (node (node (lf 83417800140907063963435012) (lf 1144026464464650316) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538930286629) (lf 1144031961552699476) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526963769431) (lf 114358739402766) (lf 66526963769431) (lf 66526963769431)) (lf 1720444884832141374)) (node (node (lf 18143888236557) (lf 1117005965339246620) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723570810909) (lf 1022407285433204758) (lf 68723570810909) (lf 68723570810909)) (node (lf 131407143297191) (lf 7969840199041750106134) (lf 131407143297191) (lf 131407143297191)) (lf 3457325))) (node (node (node (lf 581639) (lf 3424633) (lf 581639) (lf 581639)) (node (lf 3288670247) (lf 9298086850338686091310) (lf 3288670247) (lf 3288670247)) (node (lf 14564270277) (lf 1044959920737026108) (lf 14564270277) (lf 14564270277)) (node (lf 1958097) (lf 8560081975002093977638) (lf 1958097) (lf 1958097))) (node (node (lf 113811198713999) (lf 425991) (lf 113811198713999) (lf 113811198713999)) (node (lf 8707709976289488437388) (lf 117661569302606) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750395977) (lf 990882087370522636) (lf 53331750395977) (lf 53331750395977)) (lf 17114783959)) (node (node (lf 118208171548823) (lf 1026938371710943318) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819259559) (lf 1135026961187078234) (lf 12819259559) (lf 12819259559)) (node (lf 1794139) (lf 6936696429023057936404) (lf 1794139) (lf 1794139)) (lf 3383707)) (node (node (lf 18144022421519) (lf 1135033558256893980) (lf 18144022421519) (lf 18144022421519)) (node (lf 12819325103) (lf 1022424877887946778) (lf 12819325103) (lf 12819325103)) (node (lf 16712016101) (lf 6936768489915630878746) (lf 16712016101) (lf 16712016101)) (lf 3440955))) (node (node (node (lf 1253511) (lf 3441023) (lf 1253511) (lf 1253511)) (node (lf 12416589993) (lf 786484) (lf 12416589993) (lf 12416589993)) (node (lf 13893197963) (lf 16846028880) (lf 13893197963) (lf 13893197963)) (node (lf 958515) (lf 7231970454783723536440) (lf 958515) (lf 958515))) (node (node (lf 3288604689) (lf 13825064967) (lf 3288604689) (lf 3288604689)) (node (lf 105015105904783) (lf 14362083414) (lf 105015105904783) (lf 105015105904783)) (node (lf 14430134467) (lf 990906276626694156) (lf 14430134467) (lf 14430134467)) (lf 16712114393)) (node (node (lf 5972959257) (lf 94563637493788) (lf 5972959257) (lf 5972959257)) (node (lf 11511308765289616048152) (lf 138003474382860) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16913244378) (lf 7231970434992514236436) (lf 16913244378) (lf 16913244378)) (lf 3227925)) (node (node (lf 7010483411371519295630) (lf 138549069316126) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 14161633475) (lf 1022435873407041568) (lf 14161633475) (lf 14161633475)) (node (lf 109412288176133264657432618) (lf 6789140497428692369440) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3457357)))) (node (node (node (node (lf 286731) (lf 3318163) (lf 286731) (lf 286731)) (node (lf 2617548835) (lf 125355869110316) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768226848774) (lf 1022424878693253158) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7315497005) (lf 103364830920736) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403029131) (lf 138547391594524) (lf 10403029131) (lf 10403029131)) (node (lf 1417261) (lf 126450683084852) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 6493920523659648335884) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859763) (lf 118759872987196) (lf 1859763) (lf 1859763))) (node (node (lf 14161191059) (lf 16643981317) (lf 14161191059) (lf 14161191059)) (node (lf 11879686313) (lf 138553901154406) (lf 11879686313) (lf 11879686313)) (node (lf 135804250415303) (lf 6936768483318561112078) (lf 135804250415303) (lf 135804250415303)) (lf 1711436586065690684)) (node (node (lf 120407194820755) (lf 16912449564) (lf 120407194820755) (lf 120407194820755)) (node (lf 9224227824150619963546) (lf 1022420479438716948) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9003074085041039229124) (lf 6936696430122569564182) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3195173))) (node (node (node (lf 106501) (lf 3359083) (lf 106501) (lf 106501)) (node (lf 1026915284114751620) (lf 9371783754641110941742) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7047028807) (lf 1022425979412856888) (lf 7047028807) (lf 7047028807)) (node (lf 7449731119) (lf 8560081973902582349860) (lf 7449731119) (lf 7449731119))) (node (node (lf 112711552835723) (lf 918828890909671468) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318390243469) (lf 139650460008506) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858267791) (lf 6936696424625011425292) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980549861) (lf 14765719640) (lf 16980549861) (lf 16980549861))) (node (node (lf 83572884127876) (lf 113258758144078) (lf 83572884127876) (lf 83572884127876)) (node (lf 93091568025198314593337380) (lf 139646433230932) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526963769369) (lf 5903633724897170210836) (lf 66526963769369) (lf 66526963769369)) (lf 17114718399)) (node (node (lf 33537051025421) (lf 139646433132572) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685099180) (lf 1022425977131155478) (lf 12685099180) (lf 12685099180)) (node (lf 9076870067985174806694) (lf 104463671476246) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244337))) (node (node (node (lf 1630343) (lf 3187075) (lf 1630343) (lf 1630343)) (node (lf 3825541157) (lf 981880382721572910) (lf 3825541157) (lf 3825541157)) (node (lf 15638143177) (lf 1022431477776384068) (lf 15638143177) (lf 15638143177)) (node (lf 15906709681) (lf 103365233573926) (lf 15906709681) (lf 15906709681))) (node (node (lf 7600770206283894702214) (lf 125351036878855) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34637904994319) (lf 136353267253326) (lf 34637904994319) (lf 34637904994319)) (node (lf 12396644407632368042000) (lf 96766418878476) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 2023639)) (node (node (lf 14429642899) (lf 1026940568519524359) (lf 14429642899) (lf 14429642899)) (node (lf 855785096216887446) (lf 9298276032309361573990) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 12765696388194831515674) (lf 990879888884105236) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3260681)) (node (node (lf 34636696870935) (lf 10603626526) (lf 34636696870935) (lf 34636696870935)) (node (lf 140200551866527) (lf 15234973722) (lf 140200551866527) (lf 140200551866527)) (node (lf 9150634525732254580904) (lf 7010609509406131847194) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3244349))) (node (node (node (lf 1253509) (lf 1105925) (lf 1253509) (lf 1253509)) (node (lf 1400875) (lf 17046683700) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 14496325720) (lf 1679437) (lf 1679437)) (node (lf 811091) (lf 114361557975096) (lf 811091) (lf 811091))) (node (node (lf 10805715087) (lf 688135) (lf 10805715087) (lf 10805715087)) (node (lf 131404458745999) (lf 138552827412566) (lf 131404458745999) (lf 131404458745999)) (node (lf 981902380672499858) (lf 14765096972) (lf 981902380672499858) (lf 981902380672499858)) (lf 16712016057)) (node (node (lf 12416393367) (lf 426012) (lf 12416393367) (lf 12416393367)) (node (lf 1531963) (lf 1022407284896333838) (lf 1531963) (lf 1531963)) (node (lf 193520556769360) (lf 103364025614356) (lf 193520556769360) (lf 193520556769360)) (lf 3227927)) (node (node (lf 855771900802154638) (lf 1116979577060229150) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 46734412161093) (lf 16845635616) (lf 46734412161093) (lf 46734412161093)) (node (lf 1941675) (lf 6936723457217891975200) (lf 1941675) (lf 1941675)) (lf 3342673)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 963864884700430380) (lf 12013838499) (lf 12013838499)) (node (lf 118211393151171) (lf 1044959919260631078) (lf 118211393151171) (lf 118211393151171)) (node (lf 1941677) (lf 107762877497376) (lf 1941677) (lf 1941677))) (node (node (lf 11476787339) (lf 10603446279) (lf 11476787339) (lf 11476787339)) (node (lf 33538124849165) (lf 1117019159478976564) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854109071898132676) (lf 7969660049559096819724) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389599349) (lf 14765506622) (lf 8389599349) (lf 8389599349))) (node (node (lf 12013756563) (lf 16912523388) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 139654889193596) (lf 3959857203) (lf 3959857203)) (node (lf 1108004270019068054) (lf 101164599672846) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 16980484317)) (node (node (lf 120409073868947) (lf 1035940071326973980) (lf 120409073868947) (lf 120409073868947)) (node (lf 33539064504365) (lf 972858890016981012) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892455) (lf 90170020102166) (lf 1892455) (lf 1892455)) (lf 3326245))) (node (node (node (lf 1155205) (lf 3359091) (lf 1155205) (lf 1155205)) (node (lf 10847144904496058220550) (lf 117659421818926) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5973352521) (lf 15235219512) (lf 5973352521) (lf 5973352521)) (node (lf 1958063) (lf 7010609514903689986084) (lf 1958063) (lf 1958063))) (node (node (lf 7527046280383705464964) (lf 1035922481221517356) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915460010125) (lf 13690896460) (lf 103915460010125) (lf 103915460010125)) (node (lf 1071971074416656582) (lf 990879888347234316) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 8121147479)) (node (node (lf 1237015) (lf 1144027563976278094) (lf 1237015) (lf 1237015)) (node (lf 12819308723) (lf 1144052852273938516) (lf 12819308723) (lf 12819308723)) (node (lf 136903762043081) (lf 82473304375316) (lf 136903762043081) (lf 136903762043081)) (lf 2089209)) (node (node (lf 33537050976269) (lf 1144034160575987740) (lf 33537050976269) (lf 33537050976269)) (node (lf 138551150198956) (lf 15234940950) (lf 138551150198956) (lf 138551150198956)) (node (lf 57731273498665) (lf 118757322850326) (lf 57731273498665) (lf 57731273498665)) (lf 3424565))) (node (node (node (lf 335879) (lf 3416479) (lf 335879) (lf 335879)) (node (lf 7046897705) (lf 12482723892) (lf 7046897705) (lf 7046897705)) (node (lf 6107537483) (lf 1022431477910601798) (lf 6107537483) (lf 6107537483)) (node (lf 1908945) (lf 7010609521500759752752) (lf 1908945) (lf 1908945))) (node (node (lf 1187857) (lf 139646903238708) (lf 1187857) (lf 1187857)) (node (lf 105015240155307) (lf 14630469716) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027432137) (lf 7231970430594467725324) (lf 14027432137) (lf 14027432137)) (lf 13872496543863466164312)) (node (node (lf 1677910037) (lf 1117018060839911524) (lf 1677910037) (lf 1677910037)) (node (lf 1107989974287171734) (lf 1022407284762116108) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 120410684874907) (lf 6936714443421567451156) (lf 120410684874907) (lf 120410684874907)) (lf 3195149)) (node (node (lf 88521357615255) (lf 113260301500446) (lf 88521357615255) (lf 88521357615255)) (node (lf 140200551768223) (lf 1022408385615937568) (lf 140200551768223) (lf 140200551768223)) (node (lf 892971) (lf 990896381961420826) (lf 892971) (lf 892971)) (lf 3547567))) (node (node (node (lf 1384593) (lf 9060122652) (lf 1384593) (lf 1384593)) (node (lf 3959775267) (lf 117653516222516) (lf 3959775267) (lf 3959775267)) (node (lf 12248998395249496195084) (lf 1859804) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2023669) (lf 7674701321951836094524) (lf 2023669) (lf 2023669))) (node (node (lf 11879456909) (lf 14362402902) (lf 11879456909) (lf 11879456909)) (node (lf 8781505959783715651726) (lf 126458467762266) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12544182333624451366932) (lf 8559955861018387841038) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 1024123)) (node (node (lf 14563877013) (lf 136347495333916) (lf 14563877013) (lf 14563877013)) (node (lf 94905178115550791936065562) (lf 1022425976594284558) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 827491) (lf 990899680093700116) (lf 827491) (lf 827491)) (lf 3162395)) (node (node (lf 53328528793629) (lf 9371927861033094037534) (lf 53328528793629) (lf 53328528793629)) (node (lf 97926090784102505085681668) (lf 1022418281489170468) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1958059) (lf 7674638256163890004000) (lf 1958059) (lf 1958059)) (lf 3473749)))) (node (node (node (node (lf 1204359) (lf 3424613) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 9150620983040286703660) (lf 55528894341157) (lf 55528894341157)) (node (lf 7896134315035445444742) (lf 1022425978875985968) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16980484301) (lf 990910676015448096) (lf 16980484301) (lf 16980484301))) (node (node (lf 7453250302387237781643) (lf 963857190736281630) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90673421238059478307602444) (lf 113262180548666) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854107422429315212) (lf 990874390789013516) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389566565) (lf 8560226106682844512324) (lf 8389566565) (lf 8389566565))) (node (node (lf 29139004465171) (lf 17046683655) (lf 29139004465171) (lf 29139004465171)) (node (lf 1466515) (lf 113256140800078) (lf 1466515) (lf 1466515)) (node (lf 1777753) (lf 103363622961166) (lf 1777753) (lf 1777753)) (lf 9335178535360133824700)) (node (node (lf 981886983952621714) (lf 963883575726948380) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 68723570860077) (lf 15234924564) (lf 68723570860077) (lf 68723570860077)) (node (lf 108203214782563297027211302) (lf 6936804516513626652694) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3309863))) (node (node (node (lf 1105927) (lf 3539315) (lf 1105927) (lf 1105927)) (node (lf 15503581351) (lf 136351119769646) (lf 15503581351) (lf 15503581351)) (node (lf 14027399367) (lf 972880880249536572) (lf 14027399367) (lf 14027399367)) (node (lf 17114718415) (lf 1044956070835716132) (lf 17114718415) (lf 17114718415))) (node (node (lf 43433863667727) (lf 927837189810274350) (lf 43433863667727) (lf 43433863667727)) (node (lf 8707709976289488486564) (lf 136353133035596) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071971074416623758) (lf 6789140486433576091660) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 16712130791)) (node (node (lf 10256777031044749778950) (lf 136348502523988) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12819308695) (lf 9150611998930776129622) (lf 12819308695) (lf 12819308695)) (node (lf 136354006220952) (lf 990876590349172756) (lf 136354006220952) (lf 136354006220952)) (lf 3227907)) (node (node (lf 1302559) (lf 139646433230876) (lf 1302559) (lf 1302559)) (node (lf 69823216705583) (lf 1022407285701640218) (lf 69823216705583) (lf 69823216705583)) (node (lf 15638257893) (lf 7010483408616565243930) (lf 15638257893) (lf 15638257893)) (lf 3277113))) (node (node (node (lf 598041) (lf 3539325) (lf 598041) (lf 598041)) (node (lf 15637749927) (lf 13825065012) (lf 15637749927) (lf 15637749927)) (node (lf 14698520779) (lf 1044959921408114758) (lf 14698520779) (lf 14698520779)) (node (lf 1071986469257216176) (lf 104465416306736) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 5435957263) (lf 13691297868) (lf 5435957263) (lf 5435957263)) (node (lf 105015240155279) (lf 16643981396) (lf 105015240155279) (lf 105015240155279)) (node (lf 5839167571) (lf 8560136003903971360780) (lf 5839167571) (lf 5839167571)) (lf 16712130777)) (node (node (lf 2214797333) (lf 10603446300) (lf 2214797333) (lf 2214797333)) (node (lf 66524279119897) (lf 1022425976460066828) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224362949183415074970) (lf 6936804515414115024916) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3162383)) (node (node (lf 105014166282383) (lf 10603986974) (lf 105014166282383) (lf 105014166282383)) (node (lf 13624713411) (lf 1130506871300915232) (lf 13624713411) (lf 13624713411)) (node (lf 909355) (lf 114359544709146) (lf 909355) (lf 909355)) (lf 3342661))) (node (node (node (lf 1646761) (lf 1105948) (lf 1646761) (lf 1646761)) (node (lf 12550774955) (lf 139646433132596) (lf 12550774955) (lf 12550774955)) (node (lf 12249124497688531337228) (lf 5903597691702104670220) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2056439) (lf 7969876248729490063420) (lf 2056439) (lf 2056439))) (node (node (lf 14027202705) (lf 14630838362) (lf 14027202705) (lf 14027202705)) (node (lf 11215841098488869093392) (lf 15301640288) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12544308436063486509076) (lf 84671925010446) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 2072827)) (node (node (lf 7969822190145161576596) (lf 13825064988) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105016045559963) (lf 15234875406) (lf 105016045559963) (lf 105016045559963)) (node (lf 1859779) (lf 114359142055956) (lf 1859779) (lf 1859779)) (lf 3408159)) (node (node (lf 87046200935750735069642768) (lf 1144008871808237612) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125907840344261) (lf 1022425978070679588) (lf 125907840344261) (lf 125907840344261)) (node (lf 2056363) (lf 7969822190140798730272) (lf 2056363) (lf 2056363)) (lf 3211609))))))
set_option maxRecDepth 524288 in
private def p26311 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19d27f9cff314020e6c4fc4ff3873e0e9452b4fe583fe3f943b747ff8a6a04a43ff876590a21d9229ac4330a693fc603180a71fdf1d5c3a54fed8f0e080a7f5c1651e651ef6081813a8f5f1ef43d74fe9809601341ac483b909220ec33a4fe78f061d7e427875e9fcb21043c3475790a21d5a7f1c0811fc303c425e4fdf82a20d527eec0fb01013f6e025804d06a93f6638185669faf1fc427c474f80c61d3c4004fd580c6133c7e9c74d10821fb27e8c31101013f3e02482fa8f2321043c84fcd81e602020d0c17d0101067e0d08021033d3f2e139839f06e93f261848fc78c6e0bda7e2cebf0d4217543844fc386b20d44088816f02a53f0612682209f7f0c8c1908f649dfb1f2c3eb880c90073bf44014fbd81f6082a3fec8490ff93eee3eb87ca905320d44144fb9883a16aa430c8610f861c9637c87250cda0dc27dbceff10a53ed627185489f673d6c3014fb190ae204a7a3c5791e8d3ebe35c86250e453eb607880ce9ebb205c7ae4fab8c1e029423d4f6b84ce0db275cc4d1097520c6382883107223ae419083231ed51dde42787768f131e2475bc74f00c520c6382860105120a2c75b47bd90821ef23e0c80f0f811d1e3a387228bcf20c42f34fa98c2e11947c14fa78c6e0bca7b3c7050d220c841918f670ac13d16275802c8e831d0442a480586363d2a3a3c6fb10c221943a3874110a620147a285d50e1d3e960c08f8c9ea71bec22b860b1ea53e8e14286029f43205c42e880b1eb93e7e06584bc9f371bec40b8f9b1eb93e7613f8ef49f37200c39187470cc2214c3844f9990c6200a7aec6fb0a9a152c2ee8f5c8e531be43944f978e0a0a2c0cc83909f2b10741044f938c561ca27c8c6351e31205e37b886110ca1d1c3a08853100a3e423a2c745102d3b2e3828eca9f2315342a585d50cca1c227c7c0bf1a553d661e48f589deb1c1418d8ef48a0f14842834f8d8e0a0c6c1e4838c9eeb388c2b68eac8a7f18347ba87228a7714ec03e853e9f171c141e787309f1303141894f878e0a0f2c7594f858e0a0654760451b8d9e05441ac45158a361a0c28a4f838c6a180a231c46708c600b27c0c6f90e123d247be4f7f883a1b2c2d784c1096e0ba407980cc9efb1be435c86250e493dee13485ce8b3f15e42cf4f798afa18ec20e86cb0b5d3dde22d8f549eeb3d243874f738afa1604120482f8e8e20bc2f34f718c2e3c7415f83090481202e3a2880a9dcf214c3a3880310c23b9a7b7c4590c561be433086650e463bec2a44f6d90ae20127b5c46b1ecd3da604e81971ecf11a40164f6588c211740164f638e463bee77d88049ec300a40ce43e7813a0f9c08c802c9ebf0eb431082be904f209c4334f5d8cd61c8a7adc57f0b0200b27acc70506360e4a7abc6bb0e451f9e41a87e69eab188c78c4f5390ca1d0440288610e8e214c38486650a913d4637c87249e9f15ec35786190b213d360658285079a0bda7a5c6cf02a20d4a7a4cf3910c1209e42488269e8f10342cf4ef587920e2a395cef50e553d1637d85490cca1c327a1c4df0a093cfe2f885e91e7d3d0627286cf02a21472391c6f90e453cfe35785909e7b05f41b64f3b90063ce643188528f5320d43d44f3781aa034c010807502a53cd608481309e670d9403187bf0e9f20cc3a74f3187ba1082797c03b04b2084c1164f2d81f60832059c037056602ca100c15f020a049c1008f2b8eca21443c24f2989ca156a793c10f021a1a4a097c039063e04ba09ac0390269082636682089e4b00e40ba80809e4715f42d386029e43084c1154f1f809e0f8c22d841e9e3b096c12c82be9e3708641464df3887a10fc24b4de784aa09446f982af1bcd3c66382827f0c053c5e31d845b0c053c5601b82b9091e02da789c10b025d3c460858175025d3c3e13d86231e1b117c3014f0b809e110c0404f09856e1f92783c7e5016a188c15f47e5806e02ca3c7c8510f1d1f160bc820a8eff1f1442b877e8e231d1c42987108f8f0ef405f81d4853b087c1d1829c8ba7174c38888530e8e1f0c41b83710bc619d22e9c5d30bae19d41b887a5907621243e34743821204ca14ec3f50d4a02942bb858d103e1d0c3d287e5053a179423e4f0580ea14f2781c4df0a421412780c18f032600b2761c4e50e063b0c2b0846908413bfe43187c29dfb218c4084efb8e82219223dc4c508aa11ea75aceb50ac13be620b802c9def1be43e287c90e821d14432880b0e4617742a6429d8c1e0a7277aced306e93b262bb86a70c123b22779c1510a2d3bc62bb860707ea13fc195858c9ddf15ec2c74eed8ede21043b04eeb8d9e1a4a774c70308be157a773c6f90c561164391866b0a913b9637f861f08be1c7c33d855e9dc70c6c3494ee19d76204276fc70309ca11942ac4edd8e063b0a76dc6a30c1a0e943854ed98e0a0c6c1c54ed78df23b5a767c6f91d9d3b5e39387290cc217443854ed58df2060c767cecf0e8e214c38686610cce1c9c1b98ed390ca3b4642b87c49d9f1be43e1886106e619b4393429d814a0a72766c31706e13b2e18d828507153b2610f858c9d8f13142b74ec58df2200c40287470e82214c43287090ba21c8a761c4651d8313942b04ebf8df613842a44ebd87ba10f435684049d77218c4304eb98abe1a441c84eb78abe3ad627584ed005908262be863d047e16ba103c20700ea0822759c6c90e61) (q (ReplayFast.packedGroup 6 0x1d04422506d82fa1512835c6990b661b62834c3170ba5419e0ba8130a0cb025406a50639e4e04c2830c0e720bf1d2c3d98302a0bb16cc7dac6071f69416e7f78ebea0b33cec38550578c1a1c2a6f3cf6d0e82379a82ac6af1ddd414e22d84b6a0a3200c2b8504f8ff2208a826c60b0e11412e79d870ca0933cec38450479f6e0dd2822c0f301a5410e295856ea07f1d142b7502b89c6402e22b85489ff711642a44fef89ea3f763fa88069f971a6c29586d69f8b1d2c3d983049f8703bc0404fc189ca15627dac3f50b113dfe29386d69ee31ff428244b98bea12e279bc3dd08453c1e29186d69d7f115c75f4ef38c763dfa778c02f1fdd174e37b85d29dab1a9c7784ecd809240fa761c57b205514fe37b853e9d6b3fa47e14de78dee3f12652c04d1ee108060d2820090db1c0c75a4863806e3c1a42bc2571bcd21460278ec2909f0e8476a48498d9e3bca423c1b31949210637e8ecc8f7b010c3de483f8af23fea16dc04d05b520f61338fdc906f1be480548358dfa3f2a419c6fb1f6920b60198fc0903b012c79b43758dfa0dd22c4c5770b11049e01881268b3715e42cd42238066088a110c03304410fe601a83f887ef00d41fb40ab805e02aa053c02f014d02a601780a8815b00bc056413d808604f209dc043027505060218140827f010c09f4139808604e2095c0310255030602080c0818701040614237808a08da11ac045046904b6018812c87f700d41fd422580660892094c0310251103e023840e8e4f1be4393459d8af216723f9c8570fe5206642b881c8ea3218c3a847db90661f6a3cec8330f391e4e41987928eb720cc3ad47b190661ec23b1c8330ec5005e42080168f3721043cd476f90821dba3b3c8410ecd1fe640c87f88fd320643f4478190321e023bec8190ef9179e41a85e6903f212442347b790921eda3fac8490fe91f7e424881e8fab1f543ef482b8faa20b23f7c7d50fdd1f863ea87e0901f203c41547d3901e1f4a3d9c80f0f651e7e407879e8f2b203c3ca47d990a21f623e6c8510f991cf6427873c8f33213c3cc4675907e19d23a9c83d0ce91d4641b867480c71d4c031474b8ea2018a3a4c74b00c51cfe3a48062802f1cfc00b47d787ea181c352847d01420b1410d858c8e570efc31686f9030e09d439547cb8f961f5c4368f509f271be47c943718dfa0dc21bcc6fd06f10dce37e837286ef1bf41bb47098dee1c22387c6f70e1d153637d854c8a931bec2a4454b8df6152a2a7c6fb0a9d162e2bb858a8b1b15dc2c6429d8c1e0a721f1c04f07c512ae02784aa9f5b01247d64fff8afa3ffa811c4d120453f2613d8fc8816703dc0594f3580723cd2798c04f1e613d7e13f8f5e9e9b190c7a650418c563d5a760c7031d813ca63818f289e4309647904f1180723c42789c0391e253c5607c8f149e13023c7844241809a0902211c04f0845109e02784268843013c210441f809e107a212c04f08491cc638087309d671c04759422b807608aa2aec7030ab9156e381855a87271c141c945618e0615822acc7030ab1157e381855e9dcb158c77240b9806e02e205ac03701690fa62bf83e8826700e409940d18092034206ac04901a916be2be85ae8e8700e43a141538096054a069c04901a5033602480cc819f012406740b7806e02da05dc037017504c601c81308b2315ec2c845ad8afa16b22d5c57d0b5508a601d8228846300ec118422d807608b2117c03b045d100e01e8402880300f42004407807a101a202c03d0809102601e840887171c141c5438d8e0a0e321c7c705071d0e4638283909db71bdc76d45938af6164a2cac57b0b291c7e37f871ea0670124819458f8c22163a803c617200d3dce0268f729d7b00f475e473d8e7a005a81fc0cd012e40f604c86028f871f0c43188430dad40ee211857f07ca1a4a81ac693023640d281cc5fb05160a24349903789ce13a401650358bf640d23ffc163006a1ffa81ac5f9013e3d6a819c0f3095a40ca255c4ab07c70f8c21050338132033a818c049009a0bd2807c57d047e403a14dc609043e0a6a817c31b0792146a7dcc6c10c6a15f42e18fb8a05340a4816c04f0a2940ae2c085fb045a0b02253c455098a129a810c36b204140a636085150a2e0f94210502782f60832812c1a5036232a2811c63508b612f2810c3690101407e6c281b119dd35ee6bf8cf5094a35ea683cdc31b260734683501d803a007c0ce4ddb9aee376c0d58ce4a037279c58281f7131d0516361836b028a0d4a388c6f70e213ec675d881a90ab3ec442a4f398dee3ce280cc69f0c0a1c2e37b870aa02f15f4807501584fe0b023dcc7b90f4f20d43d3501388b23afa808c40d18b91c3637b870c9d9b09d4766500f8b861afc7ff500d8546180a805c4e30a953ce638588619e72218273ace751cf91fae41a87ea9ceb161c73a4dbd994a32bc0d58dbc994b06940d88ca48e231c443e15009893e237a3ffc4f30ffd142e2858692a00f00dc01d830904f60b023d2c7a50ce9401610f8bf8a007091460b4fef80c63fbc056500180da01c41894fff8c6216b22c7c57b0b1d3ff618d83508b1f1ab42e3858e904320d44104ffb8c4a166a3a6c8410e9a018a3c5c7ef03fe1f543c54fd39fa6018a7fcc9cd077e27427fbcf2f06a93fd640f884910b10b6e16d82408edb213c3b64fdd82f23f7241cc8571072) (ReplayFast.packedGroup 6 0x1cb4543cfd90c052a063ca874a904f1d2c40785bc8e5b165c280845b1e6e126c2c080f7092e013c3e384bd011a0b7c06681e310da159a34ac61509a2116c2cb883f0a023cdc24d8635097a1a542cd882715021cb432f4a8184d6110c2e7857b0c061c06380873a8e5b1cb439d48278c2a165c2808f370936023424b840b07761bfc39a871b0c0615fc2bd842300fa110c106865f05be03340f1882718e226fc58185b30a462caa4dfc5210a4e2b7a413cc7517e2209c6348c4717a615b40d489be8d2b116c268863501da12f22cdc4d108b618d42cd84bc8bff1c4c374873a8b371854268845b0b2e20fc2808f37093602442fd85ff009e102c3e3863507760d6c07682e71d9a078c1ea8a290cbe16c4377826b0886209c211802b07ca0d0419b8fe310da1a4c34a859b145f138c26f8b289453099c899483f8b2e116c30a84d10c6a2a047c0865f04d6110c2e7857b097a20fc3808603012e0b9c4ffc36d07aa01d4066483f8776102c26886350c2a3e0432f85b1104e116c2cb8a81088609ac2e784bd0af6013c3e3835b06820cdc41f86ff0d5e2ba4301869320720b9c26e89b50b372c542bc86b50db2212c42288290b36176c3148839145e0c5c51449b5936a2a643548b34936b1a6c34e8a7e907f165c13584430b9e0cfc1a083bb081616c4413845b097a15ec41f89ff0c060b9c521483f88b616c42cb826b0886173c2bd84bd06820cfc41f83bb0816209c4da860313ff1a2428b8af0936b0b2419f8337068209ac221845b0f8e0eec2ff80971fc60f640f189ff009e165c436908520762d1459389b516722ac454386950d6a13841d39068a10b40dc28b4fe3812e0f240668a2180ea0db24ffc33f0682165c13584430b9e0eec0158289042a09f421185170cf613742ca83eb1fe627fc3068a6f13222b8c501c6a3210927fe50189ff14421a8c18b86b50ba520fe1dd840b162e209e35c8f7d104e20fa7f0c6910a2d3e06268845b0c6a3f8432c85970c2a134431a8f810e5b116c380872d097a0b7c2098f37093602341ea80cc9e6f10f479b441384ce013c22d87c7082e104c040816f0a2e19ec348868d1fc644dc8a2c40509353e065408f80a287083c1105141855e08aa7c0c33f066e0d0439d86ff0b2e099c32c84d10c2a116c3e3863506da01f457484171f023f8c202849b226e44fe3468516a27b2e841968c08a2770e744b75139a2720e5c1cc8964a27328041d18978a26f180c25e9133854a44d27f1c04f0af616443018693042a12f404b90369f031c4c3578405092d2ba637f804f20763cdc38984969503013c268861508b61f1c31a87390e6e1bbc374865f15022ba4810841315dd2ba622d84d10c6a3f82540c36b09a218d430a865f04ce013c22d87c71502104c7f14a818b2e18541dd9137150218145744a8195021a7c899870895032d0454086a31f0144de77783ff1e6d44d616f80f1062544ce4298ebb1f5e2bc2898c3a712c91f1e01e803709351dfe2bf868d084612f40f2851686eb0ef413a87c70efe0dd2897c60d0e1d44b6382831b1dd544ae0bb8134a21f0c6c887512986460e42893c521024a3f0e26f84f885ef3f0c17b51258c7608f42d751238c76180a890c08f0339447e07680baa23b18b47a850cf824a0cc2283c52109be141c3548125219d446e1288eb6a22b1c6c88a51198d2e1c3288bc6a120ad445618d83cb0719444e30390dca2231d6c3b4510f878e0a141c9510d88ae11f2885c12509f944263598726a20f046427780250339441640a8570a20740e41c55101847e0d6287fc60b0e1d43f60888152a1f719ac87cc5dd0a9143de435885d0e521c9c2e886610e1143be406880b1f7621ac87750f58c761b2c20e85aaa1e7087c353858aa1e30f0c39350ef87821ca439385df0cda0de2875c3c321d543b61cd8840a1d718b439450e98d421c32873c31d0481439613d82c2a1c709ec17b50e184f6180a86fc4e10a9543761fa858ca1b70e0434950d99df6153286bc4630c0543563848f490e4d434e3f98864a13b18ec84e50d18bc21522867c4f9219b1fcc3fd50cb811a00b2864c60d0e1141ee351907a9d8b1a8c7628f5ca18f0e9c351870c8f9f1f3c3b38126a18b1d4442947898f1207f2861c07f218301ec2a2450789be141a826c697209942fe30082c2a17b03d424d4fb38332065c1c38fb2a17701e420147af8f5e0c1285cc18306e542de1bf819e9b6f36dc0e38d28a0eb137c83a50b58eca1d22859c6a1209a3cec75f50b18baa1c22857c31706ed42b63218602a157137c27a484f8782213a854c27f07153f4e3fa881f107613e419286da899b10e412b8fd30999429e3598697212d42963a08708a147181434f8708a143025c06a509f81221f92846c4e1211935e60928d78a13b107425b509b8d421aec29088130ae142661f08400a12f3b142a485d50bba1c247a48722a11b1a846f38ec50a92219484650959da61c9a409c81310221d0475d90938e12174439150919d76423e2a4908d8bba1c8a845c5b1081616aa844c80b0a95421e7a4870aa10b04941d384fd0e16420e3fc885ca1030f7420f507fa09a131481fd03f10b91fde3f387f6a0fb3db42a4507b874e1c2a83cc6a1209941de1fb87d500c541d6291850487ff186c1ff8eeea0e720e443250558c32415282dc3f520b541c604a80cca0df))) (q (q (ReplayFast.packedGroup 6 0x13044a29011125d4686131822ca33f049456c519d97b62f541958b86a33731746388503176d466612d8240a32f047c18c8330a32b042c0478f5aa32701dc07d80f51d85464603b820ca31f11642a6474f8d5e1c7a298c74f0a61463679791870c3b1874777454182e21444220854092b31b542c38958a3170f74202518988ca12f28c3c2130451461607b87e49c870b4472149b589c626d28c1c31b0d9a0d4a1c5c32105120e2a8c0c59504ca3bba8bfc1771e2545f607b80ff093545ee37086e90d2542f607e90bca0d314ac35990690ae145e66848d9503a638528bbc04b009207c28bac1951ece45ba8b9c60105123d142ac51718a7638828b7c19522da0e4a7b3c6911ecd45b63008289051621b28b5c0fb204d45a63198f86966309ac0bc8b30a2cf1d8c3bc516590861b6a84bc6bb09c6425a8b1c86b2081421e8438722a2c305b40a94f8b8c7e3e2a837c70920de1b5a8afc63f1d653d9e2b0846b1ecd457627285129fdb1d347f6515b8d863b8a8accf85032a18041c9438f811e0e3a78bc57d1e2d3b8e3828ee2a2af3aec7d7515588be3b028a9c261062545463ac80a6a29f06547c6514d90321b5a8a5cf510bbe0dc28a4c3bb1db1451e41088088fd311f43f48822a28b1124204513790162174387513384e60dc27cbc45f1f2e127c24b80f90fc9206640c88449f3706047cd51238d061bd2888c6a307361c2a834cee10e45414e35087088287009c010814321093f8e06d81c303f93c7e211841f1e3e448a089c11502261a4a7ecc08d01da1f9405a89c5019a3be622d864314a91e2e5a0873e894317a42fa849a893312842f68498892b12542438602899703a43c584ca9bef0c8414483908fbb1f043b547958f2a1f725a5c2ed14a91fb607487870fda07fc26581bf094627125a0c76d0f3204e411a81bf05920332599c02f01ca1cfa598c6ef06d91f8608281a502511dd6379844f0b9e165437986110b9d12fe3f08774897312e425f4b2b808e010c6d94a978c721cc2009c139002608d2543c1790419296e03c820c94ab188c8704a4b8eda1ef2517c0f5204d289e217874c8ebb1b3431e823f0b59123e2f68601057d0d5e241848f0c050d3e1ab8685069d045e25780d080c3045c349405f842e08b202ec05f00ba018411087950ed61d7450fc127001a029a508c05f00ba003c0098a10868b0d1419d86929423029c88881289407023c05a49ff8f321e322e0c3dd1e6e17042024777863e00b23aac087014e062c3bb8754938b023407680ce8e4b3aec77f87248e031a3c34083548d2b19a433885ff9ea2168e76983708a1311942b0414da06e4214289814d1df1104e130822c85a703ec3e242118c6a134430a84130cbe1bbc38084d10c6a185419f845b096e013c25e86950f8e180c04b82110682142424e849701da3cdc16990848b37139428b45098c6a134422d84bd0c2a1a5430182e7096e104c32f86ef04d6110c1088341012e142421189ff07ca0cdc2ff86928a1318d4268861508b612dc25e84130cbe1bbc13584430d2a180c10885cf0a12025c137833f0b62013c2cd87c707760d6c8428517042a09f433d84dd0b2a0fac248836d02ea168c38d8b0d14222b7450f9139138a280c4dd4a1f94b62a3c89d8a038a563a3a4e2c125227235746ab82931921168e2d18b4f143e2a5c59989c50c1a280a2d1cb0f1552168c1cf8a108b471a5c543870c8a130b9c7f142118c6a134422d84bd0c2a1a5430182e7012e12dc209865f088609ac37785b1009e102c2cd87c7083a10642d185bf228a03b478580cd03c6101424b850907920842284c86d05a709f43f24211812e0b9c07680cd07760d6c10882d30a121c8435d85ff0e4e0cdc43386930ffa207c26e85051072149c595869b0db120e65a5852116611426173809701da03341ea8b0a85a72cfc16983d516810b4e1dd835b05a61a6c34e8a768423025c17380ed019a06fc0aa826f017a0eec1ad88390e4217fc19b869309ba13bc0808a2f04222bb4169c6b305a5084651786bb04220b4e36c88431d761c9a108c6bb0e421be42bb8a270c5a3d4443488670f521ff441d82d305aa091c10882370f3e1dcc09c8508945f1a94353869914f928b63168a4e907315dc5258a2d107126d635b85270a0920e61ad8a2f136a2c5435b86d9108a2abc37e8839062e29ba525caf1145b1cd42b34a278aee292c5168a55144e1aec18b86a720e61c9a543c85910a6207c77f86d9145319b41b844138c6a134422d84bd0d2a185432c8a870c0628a424d863509a2116c25e80f1096e18541a08f8108263cda543ca870e031bfc3804a878c6a134422d84bd0c2a1a5413382df01e212dc02787c70e7240846f98df7150d3e061a0833d1ffd37de03c843d06260a9424d4b3981ba036c6fb4b2982ea0db2574c08b01852ac607480df1a012a663b781388eff1b342d7469588b6134431a857d0af61a54377826b0b9e110c25b46958d021a342be859b09a2185422d86350cbe1a5481181e3096e15843bf8df315322c3439c8566953313442be86350c2a197c34a845b096e1a043bf826700fa1b441b6483f886e31a234ac45b20a61a5425e472d841e08da34ac6810d0e15f422d80f105be104c0668f37011a126a2cdc4d108b618d425b859709a2185422d8635107e140479b84970b361a5439c86ef0cbe) (ReplayFast.packedGroup 6 0xeaa5a8cc4718562afc8ec4a8194f60a3c5a88c471856095c0b28b91055e023c501919517f23d6c248848d240a2afc0888c3b187a2eb42c380e900862a025c8cf1324052d4653d81b3119e3c4c5a848cf8af60a3c1578a03232a2e24248848d240a2e845c68b951722093c193858702ca03a44678a8094f717ec53d43639d6e1b541b150c1a39e04848608b8500fa04d254ad1a7170a15ec2bf81b503522d4c5e982af240e2efc5e3912b064e161c5e586d51529469e61581a91785430603f8795025a1efc7bdd1cf0f2a26642bd8581188e08b4604832712dd2f060708b09810e029a53dc57b0b022c2242bc999188d1efe4cc8c388f2b18848e785fb0cb208968e382be827b04f41298c1b03522f0209ec165044a06a460d813d187508960b28bc1178e04f601a91d2824315ec2be879521823dec0968621239e1efc86085fb0f2a265c20982c501ee409c5ed8b8702c246745ea857f0af6469c5f0828f17e2215c2c391d9044a29ec29d85450f1a048428081710eda04f45d244138af6160420950c18af618848e787bf0f2a17ec2c082bf218208b24cbc1770a891e562bf857b0c42473c3df91a7025a17ec2c0807f0f2a265c584c22d057d265e2258441089e10a403f807d00f215ec2c0828f14b62f6c5ee8be117e22f945f18257008e2c248a0899716aa0394239874302622e94085815b177a06bc7784b0997ba2f6c2fd82c517aa280c8958327177a2e1c0d691d88f2b1efc2258441089e10a403f857f0af618848d3812d0bf21604237849b161208b452d8be117c646745ea83db17e20a3c42b8587044a1e541fc4a5b80fa296a584c7bf0a7611043a186810d1a14723dfc57f0af61efc203857f0af6188433c91cf0e3e1efc202807f0bf616042488adb845a0b12547c0fb02e608321ebc3d70e611efe547812d239e15f42c08659061e0c4418482410f7e08340b68700957f2afc5c7832717112afe194832b17f11efe2c0857b17b62f9c5f08bf10daa08b455f43638f7e0d8a55fcbdd17b615ec5ea832723d12a3e09686210cf2473c38f85f10bf615ec2be828f05862a3c871920917b62f9c5f08bd902d200d42198253157e197c5f285cf01d6110c7e2804717c52afe2bd8657091a2fc436a8adb157e0fd4584520982e603d410650e380f604d2547c6210bf6473c15f812d0af61604116807700f608345ed8bdd170e470c1948a608a5f30f42b68c40825b477431085fb239e19e438f85f10af615f42c09211025a329478e914121c6197c264c0f3011a0fee24680b4825b18842fd91cf24122a3c5eb92150c4217ec8e786790e3e48245478bf10496011490880370be20a3c32f8be504ce0abc188843917aa48641078be10b0e088c3c687970f1e1e4c3cc882b0faa1da411b85bd0b322f8c027812d140646542378b8707f647d48e1412d809e2f840198bdd0af62ef4096808108822f9c57f852f0a561d2426483fa825b05540ba817d170e470c0d6832d02592a3e9088621239e17ec90485f10afa160490992170cbe099c1578311194a2a3c4cc51d98af615f48ec8976a43315ec2bf9206a02309441258bf295032a041124bfd806a00cc5fe4a91887210d46274a8f96521a04347857d0afe2e148f9836d140605f40b78359042210848fd9010951b15ec2be8a91151a16cc54752178bf648525c2d217036606a45c25217971e06945e252138c4217ec8e79213242b19748d082bea427473c62386210be2197c1339213036606a45d08f1117a5484e4c38f3d23fd484631091cf0bf64684162520f88e63bc2906c57b0afe101a905c0e101d22d8250fc74d0e921d643b28a1e933315ec4c4898d0afa16cc4c549978af615f45ee8bf116aa2e1c5f28be1036e11cc4cc89970b662652904c179041a03ec07a82c2a40f12442035205806200d45c8520396a22d740d88b8e96a306cc5a850e38be215f42c08241067a438a900c01d00ca02d28ffcc690ada31d28fec08d01a12d460da8b50a3f72fb48fccc650ada31c28fbcb990ada2e528fac17d08821512510c077144147ce03e807f06d947c60ee8204a32701b48c951ef82e604d256dc57b0afa2b7c56d85b315b947b60858132a3d73c4c0339194a3d3161c54a51e792fa26041fa8988a3cb298453483f514b9478e3af80c08f071e0c3b681389e6b1604797822d00f63cd438051dfa3be2c028f0c445237d477e2d98afea3bb15ec2be826b0b9e01f41b651a18af616048d051db8afa15ec22790c10b9d47664ba85b312e5475e2c38be0a3ab474c6124baf808e010c5d751d381ce3f128e8c021026144fe340913ea39f1c6c63b51cd818a12f28e5cbe92393318c2b68c6ca38f15ec2c08265045947167ee84f8a3872f842798be6a383138c2a551bf8af615fc20251bd80da01dc07c80ff1d8521de43b8bd6901f203c3a548778b322f8a439c87310ee02028ddc489088a100a7edc6810d1e3f6a8cac039232946e6340868f0afa16041a9835507a209028dbcc0917420cac61c51b580da01bc10651b382ea04d28d8c0630faa0fea8d7c8651da20dca8d6c1f713b146ae5b281b1173946a62bd857f234f111c2024c2d97ee161c61651a582f201b410650118afa2c0434085f10bf21a3428984b715ce404456551a384820d524a8c193031e3d6a4a2c6810be217e4346857d0096012402789510a3a)) (q (ReplayFast.packedGroup 6 0x57c09443db88560f6a11bc24b046d45ce1459172a0731c1481c503b809e40ea855c43b249d1dd635090aa8277041c09d42c7820e0b1a0ffc15903fd050e037814284d709ac3ba46958bb21a5282dc6a520b53b0e2f58ec2840300c41004b5182c22d428f1c25f24252d4e0ae8b529877037c61d417f848a05fa540c175150129ee0788a7a8b8311242e0513b872e44ea898c3a5226141ae35a906aa37b118491551938bd6464a8a0c5eb23792f060d38bc0a24b1b348924b3984c24502558c0df16711ef60758ab08f57055c3de42db84b60b6a181c0dd0606478c3d5525781da495a5d6c08d17592a360788a8ca31710f48c551fd81da47f28afc3d522bd2a5e3628a96a10310f484044ab887e12aa798c43d1e613c8601d8f20a4bf190c06582fa9a2f071c68b525d8362357a92dc30921c917267dd885f0e190ffe2e483fea447061c2a647a99dfa0dda317cefb1ea10b5605f862f07863d4443487a90fd60b542f284a88343099c0d044018802488c202525981f202ea92bc08d138a190c06652558496161c1078222a4a71ab42c8503d81e20344546903ca4a3190c25d524f84ae05a43a6524d8c2e197a925c0f7245d2846078907080bb284402e524981fa0832923c0f9091a280a922c6c10a39490e07e9026a483027404d8602a43703e490d523f8c6a116c30a8602a47b21b491dc197005948e630a845b204648de16c80f11d9948d622a8474a46705cc10242f98ebe1db4061800d02710bc617c85f705e11d3e30c874e99e30f0c05f8cf08933126424b4ebd9eb63af41ee8693064200b23c0c85b104216320eac1d50f0221aa918c67d06a548be04787e4a45b1a448b7522b815e3aa6140809e9a5334a475484a51d49126631187e5093148a6318865ea44f3aec82045339d6e200429945ad863e046a20fc41f0b5a108a030c11900c148960429224a32301ec8c8522581b202a2911c61b0b2148861548602802b0054111521f841e08d290ec35701690b1e01780e902b2070402182c6a437122c05a43fb81f20fea90bc6e70dbe044a0ffc1a5038207fa1b3c32b06cd48560bd8544858f3adc3b88138857b0af42f782c6a427168431b8240a42300843f2520983563f92902c449080947a622184228c3b08a430e822c9e57124405a41fd824e3cac0fe51cf87ba10f42004fe5810e02a209dc15903823f9409d420b81de082a87ec1d721f9469e04280d901850d36089815286930d241a68692a30f023407680b486830d0419b8692a28709ac1b6511b811e218a513c047144d006600c801d010141de03a80790a8940463788a21204d400e36086bf08450f6e02383db20ed16b631d85ac8fc3057c3f04fe38122024c3014f7b84b2461a782c02508012ba60e68ae8825b00c40964c8983c641c261dc08508e602aa5e3c17121f92eb607687e48ef312b425886028eb71de43ad80a8974718fc3984b9187c2101a259c4b3096a180a16cc2d905c6180a5a9c50302752d46082832b024d0a7e124836085330a642eb829e9693110c2d283e2967f1d2c3e08360846f011421785990e961e7c11b4adb80660574021843b22352afe38d873a956b00940684a9580f23c12548c26b04c61642546c09705b20342094c1ff1e5604a2540c6e906d929ee16e824100460342525c08b0181211e4238c89035232424ccc6af045907ce0f981b503522d4a467c2bf058a03dc05a48578a062eea41cc0951eb51f4689e8c468f9f2f2c2b68bc88f9b311c0d48bd28f7f2afc5fb8c2b065a2e323d8c0db16f1048639c81208f2b1d0c5d24785970e058c5f3478386520584093410382ae040c09c43ab952231542188c6885ff40448018c0882ff0cb48a1413d82ce057c5cc412d9d6e1da40944121a39e0a3c383812d02421e54540817f0f9e20e409e87bf02ca215c4cc8c2917a6094c07387831776233c1d587d10f9a1ec43c282ff1fc607f41648b83037e2516076808d0199233e194874317411e0e0b2810703821e0c0fe413da39e15fc2bd8405051e2e148d38743119e06a46238c3b027a2eb2467cbd3178e2e8c09ec435008604f241cc7cf0d1e17ec8e7817f072215fc2bd86210cf21c7c54084050f2a048409685f9055e233c5c291a7152a44ac6238bc517f230ec62085870daa2ad40c38b491d8220e459f48cf825a1e543df830f1ef51f3e31091cf0bf60b1420982c283e72f140d38b5c82ff473c2fd862102fe07cc1628261058507ce31091cf02fe01dc33c871f0f2a17c4501848d03e6098432f41f38bf60c3c15f417f8c4219e48e7871f150204840f9817f00ca019c8f48a03091a15148fd894482ff15ec31091cf0bf6160453d817f01ee2b6a0bfc621239e04b453d857f0af619e438f8a81080a1e5409081f30bf643041478707010205548f482af011e280c8ca8f5b091a0404088817f0a7614044678b9116a22a4461c87cf1741233e501848d055e2ff48ca88cf18562afc52548cf940612348ca81b3119e2e8421c8b949497311c5c78c3b175a30f412b8435151a010c074873f03ee292a8f4c621239e15ec2fd858115b5476661581b516b5430601d803705892a063ca8121025a188433c91cf0e3e17ec2bd85810e0e01ac039807900fa01fc21490c114f62a0456d8b91851e0abc04791951eb604045a888cf0f9e30e45fb832d23b11f3e0af8abf0f9e) (ReplayFast.packedGroup 6 0x152a2a4c83b100e15227eec4f91fba15229a2c62d0c4a28ec97b8b00a22f02f417d504f87ea3ed48278774906b0e7c41a9116a6870f2c55347a589c2049434d8317030e0e64198854f0bca17843d283769ee33dc443353418bee0b0a8b7d16f13bd4cfe3088eeea67b185c160533b8c2e0b0a8f1c5b321e542c67b687412162478a99cc5df06ed44761df911ca08f411c368873aa66f3b2c1c58240a08f45a4823533590ba431a823c69b24ea0eec1ea83d3154e2c144c389df14760e840c182750da7411c3864331862e1a6c403880d10161fd43db8fbb09f20cc41bb86d30bc61d4a999c3a10e19422e22f8fc08a0b1adc29184df0ffa207c282908b1e0d17261cd85c894f7096c53d44498892200c0405145877a484a3bbc31d0eed26e609086210e0609ec95d86370612438481882bf058626e49348f2f138a0bd24dcc1210c421c0c35782270d260c7c4dc4fb7a28a1024222865e93731804234846b218200b24c9c99307ea26e241acfb710694cc622284b6a65f18cc398532d8ad63b7a956c6c70e6149d63198eb2a3eb139436781511e963d048fa8516a1bb05ac93a47d78fce20842bb8607255a1f5a7b1cf631d7d1fa62df90f4891f181c1fa86130dfe18dc18490e104f6114c24782c3043602843f490dca1df0624877854aa4d30f44934532b8ac61c7a868c83b1eda4342994c63509a2197a33ac6f90ce94c9e22f81950ac61572992d1ed172d4bbe78783ae9fff1b347ff52a789a24bbc9534a458c5a29124dec9bd214626e2787c7030c6e3c3a6adc71b1ab54c8e38d8d4ea29707bc065931a8ceb1a5433a883b1f76219c8a546958bc61a52990c1ef03d602540684a458c5629122e4c5c910814c7e31b8fa2a4cb18dc932531d888e151298dc5170a2a139c2105319a3fa07a298bc25b06254c560cc81971eb54c4e92092ca86eb060c1ba52ed89a24bb2973d2e707254c461c18602a61f0d5c161530d8b7e197a953c61509a24a9a985c4d108b6126a984c3d51d654c1e1d69266a56749049594ca3836e328a854c31b07960eb48545305a0ee409a828d05121bd3bce779809709814386310812121c14c0e2238408a603130c25c43d78d8e0f5a401c03d00761652320c8031d7d0f5e32083d6a0b7138482d506da3e641b2957c4df255d4bfe36a8e10a5fb0a1431b83092062401c38183c7221e0bcc0cc819704763d6c7b49264a5f7084c16052f9829e13a408d52f78b7e1d7297ad2d709e94bce340831b07923d640c88fe9031a3d6a976c45b0c6a185425b902323164bb424d52f18d9e40e2977cbad09754bb605780b101994bae7f180b8a5d317e434952e784fe0ee2972c1870a9d4b8e31d85aaa5631a8437b84df25614b860c48183136d4b7e360859a87f3161c1fc51238cf6448a96ec1ab196d4b6e32184bca5b306547ac52d78b620fac77746bf8d7e16aa3cec67d0d0a1bd22d7c04d009e16ba11ac2350f3a1dc296ac07f0481167e205859ea5a7065424952d184260902249c31b09254a1e1e5928697831d645e052b18af24ac2967cf2702654b36232855ca59701840cd52c988ca3e7a963c3d122014b163048588a5871fe43a952c189ca1a4a95fcf992535460601583fd23014af60c083769e0f1a6c783528f8d364a3a95dc64308ca180a95cc08f03454ade0c3929a9acf381c0d88d669e0f1adc78352b581d204ea959c06103451f4e3e987728f531ea494d49f7830e27da958c6bd10754abe29184f8a55b09bc2f352ab89c211642a752a98c820f4c75952a788b61272786c6151e194a963658ffea547115423e52a19ada336c0d88e0ca53f099c189446d836e38321efc3df08d94a766d581c71a3d345e7018d171b453d9e8b68f670721124e1e583930bee3e1a242c4850926180a94dc4e1252d3736360851699a7373470081a719a54a6641087e70fad32760d981b519394a5e22b854ea52b3f8c05a48cf919e023c1624f9d875a3e72949c0f701754a461ef84069b53347470681c71b513b2e1e38eca9b8f371c6fa4f61804a3d826e3ccc9034e371a947c6b70a461b6a20dc04f083600b2946c0f9245d3a962068ea4a51701e4814528982e2054a880c6cd2201478e270854e9f5b012c02481ee9e8b01d40684f3f8e0a0e4c349806103323d12277c2f31f5a0bea1f0c32124c20e4a0a4c6190d5e460401e857b0d2601841f383e10c0613bc0a483511ef6478c79f41498d5e1864548822906da3cfc0a491e306b111268c0807f089208a42c852879db217dc7595285a2da3d9c1c951818b2a460411452838636443c272819909d63ad411d802c9e9b0c247a652818c2a18d422d9023096e2eb48c5849a9f3f190c7cf527f850a0f341c9507d9eae138c83e8864a4fb023c05c527b82de054a93cc23f0d9a1d741a885b106b61b6293bd06501aa025c1c852758212054a939c45f0c2a3eca938c6050d3e162a2adc55b0aba13b4235802ca4df13ac2348558a4db117c7aa526b830a3d726fbd2611bed49a631b827b0612185c1798f2f057d21262728848a4cf09fc76c526584f6185c3014f918c2e11947c841d58c5a02fc0ea8f50a4c70c6c1c852618046009c0ce524f804609f4467522b814a0e8c660438f817202441c75213a2223edc87650b9862e0e6485c5133862e0e5c89951038e0a440a7d9c7051f653bce2be8ef28253)))) (q (q (q (ReplayFast.packedGroup 6 0x29329c4c62d0e454e1e0c38f5ca70b18148294fc38a423f0a9c1c19f140609fc161512581ee280a84ec41d24ee4274892814f08c533960528ce4a703180496c4a298e521c9c2ef8a28a6ff416480952eda5da3e5a9bec3eb26f3137c9bc537b89c20fd427e4e759cea38da9bcc52109e94dde35d908ca6eb3ed47fa870a83fb057c0fe53738c6e3c329b8c45f0ac14dbe24d856aa5374a6c79d907890c318b413a83bf074221848c0536d882e14729b5c615263d4da6939856aa6c318ac391462f8c5e20da407c45926c116ee40785baa28f3afc8a39112a6cf12dc82fc44108451b6682f825304aa1b62824c60b0cd61984824900aa6cb3d4c87b8727101619ac8055363830a37129b0c62b20f94c062b7840b26014d7e36186f4a6bb0f5493a535b8d661c8a8e2d013024a13848e2479b8046009c0d1476f8cbe184c39d40138ede1e6c00950df810a03027f3c2b32495292e1568f7a8343111c01e804901e206823ffc1b10ffd07fe0e380db03fe3f9c525412b82c6041409550478b62164a422c523108a21347b687f30e8a437c82381a50ae142b614290aca6b3138c7fd5357a47e2b4a9aad1d1230949c69388ff5214545be31b827b061245bc1615333873629ba8f1c60923c54c7e382931ea3031a8499943f9886a0fe2236c1b108d9186e30d918087c30a241f052bb8e064aea786c7031e19050e0338142a61b184498651f58d7647d2889c6a522254c2e30a930aa1c31bfc87052f38bf64bca7dac6a51f6943ce30490f28f1701143c54fd38d3a3f4a75ec04f1d79206630485b321e62064835501fa03e388a9a9cbad1e6e4c2a2f1c807101a20ec7dd85e306ed4d4626884b690673db441948038c32200a9a7c5bf0b2548d642d87e72469136e03a84da866316cc198934d90323f2a91ac4c524694d267dd8376a5eb1864357852b0d361fd440f92f51f9549de3659276a68f0c24926534587ba100a9a1c3090cbd4cae2b592cca61b18c498650d78c6a435a2f3c6fd0c5a09d42f350a58dfe4292971c98f030e2bea95bc27b0c6e0c2417952af8bba153a095d0b502554a9e13d83aea503061c94b5277883a14728fac62b1ea1291e3168a46a2df461c17a50d185420ac43014a478c56291a85cc0bf1a453ec622d8fb0a14b190c870508f9e92428a82ec6310a09411e34d92ae9f6f099c7924905824a3612481c02703351f2e272856112063ca21bcc7cb06f1240e22f856a8faf4294422448f88be158c7e043318d3641720a4c48f130e0cc42708aa702920eec1e383c9268628ec4ef8b070c5a061435993471ea105261988aa7091e261c270869b02922b9c29186b714ce049427c87f11f323aec8098acb0fae423c58347d78d923edc7c5818513bd16763168591906e3bec7ab414986622a9c8239307141a123c4c384e114ce04941d1814915fe182410f829d157a16448098acb260e3e5a2c8c69b1012201c41087f50f6e162c27c86d50669052685c86b3130e411c481890506622a9c3678a67024a4c1c18d848f09c2151c37f869b0da21abc30c92f1072605241f0902f04663dec11e93450b22165458085b107d616743eb84fc9de71bec391886721a22192198c48f09c21bec82386ff120a261c5338187024a0e643d283310d621acc35a86b725564adc2a78b0716022b9c5658abd08a63edc2be8639083a457c30f8ef30c053ede9558ba315953e5e268928099ef1b349714a458d9a4b3a3ebc7f3104913ee81b8518891f13ec85c8af3091e1acc37c9047154e184c7cb930702423e441d692fd07922b2c51d8a4513be43c44348cf7157a11543eb4cf7a08e04847c88acb260e0f244ef92fd147602fc1d6831b04fe0e4493b898724da18c453391ed0c8a2c0409285b319ed3e5e8238613130e241448186b30b061bfc34d8a0d14ce049414e821f157a4c9c22f856313be3e5c7d88acb0aba06640cb91ed06fe3d6c98f8a3b20ca33c27d8c63509a24a9c8c584969f2f158c506860906363b2c7cb8a3b07d645bc7d8858c8abf117c2b1855e8ea3187c995448fa08e184c4c386b30df2160c2bb86ff0d3647d40908a67024a0e6418b85ff147618dc7878309157a3edc1fa848f0ea21c6c38a8ae71aee4b5e36792cea3eb0dbc1d791f4a57b18c43668504a3eb28341398987073a411c34d8a67024a0c5c14e821f06662af43da8ee51dfe4af285cd349208d425635b875089f7425482386ff130e2bcc57f86130af61abc85c8aa706364d2c5338ae7024a1cd458386b70af613ec433904122de2b2c51d8465263d13ee29184df0d361fd440f92d709f542e62bd9047269a2c1c35986fd06de261c4828903072a1bfc3688a67024a0c5c1d785ff14764bdc9328b0108d611a42bc86250eee42e43a889df15ce0f448fa45ff877e18b413a85fea5af4b5c783534d8e6a411a84ad0472692425435990470d362a9c4c38af315fe0c6c765857b0d5e28ec8b788670fea299c092934b255e2b9a9a5c4e5225945be316890512063d441dd83c322dd46be920819aa173060c1e091af1ea14256823934915e62bfc9a290470c2642523a8c69b09be148c3a88fd6a12b1acc84a89df2172219c39150b9a08e1d3c2b186af130e1a6c3db881f14ce04941cc83170666086c2c885950b62473c7838f4115cd42561e090950782261c85c8a66a6931cd458353479df6) (ReplayFast.packedGroup 6 0x29bc50a83a5043e3b6c3dc8299155e2f549798fbc853321643db885b0f4e208410f8c031802163414c832f066a15b418c87fe97c31974133857b204220f4186831101ee3dcc585857d16221bc41b591a1162e17ec34783b9219e0e4476c8be11e26480c4c850cf9fe6310461e8bdd0ada2c1a858c6810d1e15f42c0835305b61c02827d1d717a940d62978bdc97c315ec2be857f17aa2f5c2c3859917c22f8c21e8f310422100a817c32b18051f361ca81b30f9a45fc5d04fcd98ae31342398b5e9f433e845374b8b971613cc60e4fa1843e30227c5cb0b162e2b8c5788ac30d3e413a79dc25f1ee51a1e340868d0d1e1a1c33c81dd03b640d26c3c57b0afe481269ac57d0afe4e4a62ac57b161531462bd8b0b15c63ccc21483f3237e315259bc6810d1e0b7c16e8350965f15ec2c082ad16270984115420b8d021a3c1a8835502da07742f885fb07b2082c17a4adba3261f1241cc20506a207741aa47b9862e1a9c139821f05361ee41974805980a161c62847678bf215ec2f5857f088a1c6624e84068c5316d4799459f822220e217bc5f10bf60bdc7b94145828a2c0a224c12514dd0a2e54d89c9024a2cda0a2c149165d05060a0902f0792201412e859f06da1124367831b07923fa4402902f02a205f41458191031a05122cfc14108924bcc81783c9100a0974367831b02a21c1499b8f8b0706167c1b6817d02f218a40f785150e3212ca314c07d0ecd167e1e4859f0d9e4cba2cfc6290b3e0c6c1e4902f100a09747c58181266e0e0c1ca844925e645643828afd162e1c344298f9915c64a6c955935715851d9e0be931a8c53050431487670d422b7a3b3cb130c531a6c34b8ae08b3f1c840a0873a89f703ec94f441b88963f32145c3c9100a05d40be8449205e0974367831b1fd205441c98f8b25f20a2c0a241b99bd637e41498cb6828b1b3c11e841b09f5050618d83c922b211249798767260e09fc7ac81810e0a18a41ca859f1f4205045828af314ce1a8c582870d2536214c55e8f99247e4aac565414186360f248ac859f0ece4c1c13f8f5903023e843148395028226144c784e10a963cec874414186360f248ac8151100a167c3b3930704fe3d640c08fa10ace051409a8629072a0d6c0df850121622bec53286a3024a431c69a885910ba1bc437787b70efa36046c39197066a06e456d8140a1630c6c1e491590b3e1d9c983827f1eb206047d08567028a04d4314839509c2152c405885d21d224145364fa193022b8456b8a611f42431a3b3c739077218a622486cf06360f247f4880502a23e3477a91030ece19ec37585188b3f1ce42cf8629162d167e314859e95b72b6c3b84f8ba4fe4e8412048eda5ce0e32412c02b047a10823b3c18d0322112481783c9100a09741c1828908364cda314c3c9100a0c6c0a281510d9e3e2c1eb8a970de21d9c98d459f879220140a886cf14de2b8c2cf867b277d167e18d83c922b22bf427088ed0d461124979880506b640bc11986cf1fd20544978912d1eb2139c2748181032200b44c8823b047a04945218b110c52431c8588859104a1fd43db84f9219e147c336859f0a2923b61ca83a524ce2852224c44902a20f2418d93bd22020f5c03988050d9e23b48a586f10e7523b61e491a5100918661dc8eca889321ec46286cf06360f247f4902f100a097498393bd1d9601bc1b686ab089223b4455444980de01b400d8619089123b64768039007604946ad821f1211235644783a311a94ef61e4902f100a097403793bd06d94efe3758516a77b0f240a8902f100a01b400d825d04822a1c2e190f526414596359869b271a42448b253bba71a1b6a775c7771dd54ee650080a512f13a9e7568d2b094a3a9a31fc4650c7d4ede033806b0e6e15129dac06b00ce14f275cc635009e012422d8eb8a76718ac9ad4f9f8c721b142d74f899f3e3e229d8ce250b3238622add26f1e02156a35fc5c30d7d335e1fa8cd686631ad419853818d56456a7c2d3811f094ebe025804f0a3933961fa8ce483ab0f0c0ea4e7991da23c40404d73816a02ec30b8fe299c339e467081b71ae5445e1199116a75b288454353ab9e6214529d4c4570a99168e31685a2a74f455c42941e186a207841aa52e98362335294bc1c31a4518fe31f84c09ea3214c7cc92969e8f10fc21147118d7a3d1a334c70325d21582331c399030e42ba2e9c71106ed11fe33786630cd219c42e9447788fe175423b4f398afa15ec2e745a39e723d4433385a29ea33d443308f38a74b0e7c30682730f9221740c3870b0cce0dda303c6070d3e1c2a9d1c26504554e86190828907254e7e7f180b2a55f3aec7cc84e3255e3d5a7a3c6271e8d4e7635c9086a73711a41f453998d5204941995129826647b489452c18c1641ea73fc08f00592d3638192c0968b4e345a6852116891d9e03c820d2641015638d8e7e802f1d9c00b8055024d4d4622d9350a72f07dc4c25395870e45b27bfc6b71efd4e4e2218420a4b7185c92d50758d6e41d20fac0f105ba4c5a0ddc75d1551028e0fa80a30375359e6b38cd6a723236445e886110f5420e291877587ea41e48418774a71f18d425b41b983f606e29b0c45f1e023b02848cf9921213bee8098efb26c14e362958148a11f423c7d745ab882e12da16ac631254a16ac11982d4a7173a5c0e58d2a85ab102c16a4a4d8eba)) (q (ReplayFast.packedGroup 6 0x2a1a4b0c2df1911254e022824b0e9110a621483b1075524de04680b2924f036c0738b7091af242487988aa8faf1f5c02685f10bf60f347e787d78d1e1f5a45dc0ef246521de01c85810afe0254085802c90974b844fb8960907f30ac5ed81b323b246545c645998b322f8a41cc839087610e46304839907e31d240cc57b0afe46ea3efc1791e5916665eb859917e11e06302869f0f02428a3ebc19124fd1f3638d83b88f8f470c5c347a7a09e2fc20c8c18d03223d6a36ccb8b184507760ef87c481ff077439c80fe803300643f24699889e0ec22c5c74321610ec61348f38846f15ec2c08b1284172a1c106816d040e01ec8dc40ff83ba04842bd8581162a15f458587a701fe08dc9d18b110d6a1a6450a891b123e0ec4583858b23ba29bc10f90f3103230045fa8c0310420d7c075856d086e212c36c8bd505923cec10547b997b20a445ee458b81fe15ec58a857d16161e9c8ed8236876315ec58a857d16161e9c07f8657046f15f458886b50af62c2c34c81dd024228543048c29046e147c36b884b1042162c14883b0846f08dc63a433583ee27a207fc57d0af62c2c3d38659066a03ec07f8bf10f7247fc58343358cb215f42bd8b0b0f4e0cd43dcc1dd132245ac5f887cd076331ec38d8c46866b19642be857b16161e9c32e8b0723fe2fc41068a8702da42c211bd38d15c507760ee83350dde08da19acb170af62c2c34f86050afa2c440ee835b162a1f5c8354237962e0cd40ee82370af62c2c50a91a11f410cd648e87b925e607744c8823707622e842f885eb234229bc56d913d17e231ec62381b1034a2dac5e98335248e197a3dccaaf046e4ccc1d98c4687630ec40ee8237234230242bd8b0b14de087c50a8f1117a600e497989e915b61d0c5f881c117750ec61d982370bf61a3c62383b123d60e442c4cb1726662aba1d8c23703ba46846048c470bf617ac5b582c5052e285219ac0f705663f9c1d8910f253d0a6612f824083bb247414c81dd0b120cd411b8a6f07664bcc4f487b90e8646744c881f7160d1ee6340868f0afa16041a9870106fe0f1c120825f17e22eec0e08bd28c531f7c42c8eda866b15ec5858335162d162614c90b10b121d0c3df8a6e8b1342c414c8237072a0ee4159874314de17e42bd85eb0afe46dc32d8589139218a44cd9205093518a62bd89c30c0a1a8c9ba89ae8b1317e42bd85eb16162c5c302869f20f6216c410858907d6126c561937515c507762be858103ba42c407d816d0c52096c12083090f720ed488781d704091ee60ee86290afa160412d8241061242c41a582370bf63b6458b8ff30cb2311a314c1dd216205b4340868f17c20d42105c6810d1e082c1aa41dd83ba1a04347862906a6082e0b68207236a0834979807900ee082a314c34b040e46448dc41dd8d021a3c1a8835503ba081a2dac07900ee3ce217bc24f04a62fd214cc73b0d0219e414c91c70de9082e7ed820b06960bda14cc2991fb608dc2f885f90af617ac2c0851f0dda197c8588b3902e21f1c8d4853709363e2a14cc42310720a62211c6810cf2195c37a4299846e0a6436891c71872059432e8c29123e246c12980e718a10a668e38bf0846f1a0433c85b105321ee437a8c55046e18a42da8422907300ec2258fdb0d021a3c07e817b0102096441c442388961a04347857b0afa1604588887704563c8403b842290ef112c340868f0af616041168f2f2282108e03d835106aa108c8f888768b6b1a042d886790dea112c32e868f0af615f42c0822d045e3cbc121828f06aa108c588891f123616d445d816523a6307c2cc8c0a917730342cc8c2e866b17ec2f582bf14de0cd450a46298c521a042d882990cf21ee437a9243046d18a634086790b620a643dc82370cba315437a86d10afa46a45fe8c2d209e095c0b288bb01ce2c4448f862891772fd42c38c1c8b77122c201423798aa1ee434086790b620a6437a86d11fb617c42f5865f216205c42dd84230f8e46a411b47c78af6160401d82611fa208aa11bc5f10bd616c432f8fdb0bf215f42c0823704b60904184830d166e020492888d70f8e254c45d8937043e249c2628c00846f30b42d883ab21621a04347835117c208da211c57d0afe14442114be181f647c22ddc6810b620a6433c87b90dea17c42f5865f216205c462a86d1162e15f42c0807900fe10a429b844708822f8416d91f1082630b411bc25717fa413c0b28bf3008a08dc6008bff01d216642dd42378b0e083c6278c4d01d208da5f9cbf30b0e303a5f0c5f10bd616c432f86810bf21a3c2be858106a208cc1208b3724a215f4851885b10522c44578871115a5134e62086d518550a662be8c5505321e9a19ac3a520090a6662a85b10bd617c414c865f162e17ec8d086f114de0cd480c8edb072a0afc50a4335924224745838a6f234218141ad85fb0bd6216c3f38335142a450416090210142134c26b8ad308f62b0a19ac8590f6e216c410869f0c0a0e9410f8c030b1a0cd42798ae285330a643dcc57b161615f43d3cb110b662c5214cc921123a15ec5858267162e1b448d0836b0de219745f0829906123dcc302807914de290c3d38aaf26661ee488847a78f4e2c1a3ffc1f713211ee62be8b1110a63bfc42c86050d1e0c5c8a2884113d20eec28d8af125622b8a3d3c6f125e61f148fd429985fa0d6c62a86050d3e) (ReplayFast.packedGroup 6 0x2b663a82511805018e0438c530342206441c81090af615fc0318c61015a481c0ba8b631e262f2c1638743176502b6031871918b202b40848c530342206463080e918ea15ec2bf813d173200c45138787080e12441018b62815b314c2bd918b010e0d6c3b2851900c62d8c0848c530342206463080e910722234615846f237e02b45e582c713462ecc3ac874d0e8604f2056cc530342206441c80630eca2d8c043835b0a322234615846f02123184074857b0b0201f403f8f13027a47dc3a481b10eae02b4147822b18060a5c3e6852e80c71ec4629857b0afe267c62981a1103204243c581a118a6206441c80870e322234084816706b626944d3851916d21d2403187570fde268c40c8b9f02ea133c3f649a7a432314a4d2c1a118a6206441c80870e32223408481670af615fc018874d0f0e080c9038b68840704240d882029347069c7f24519806600bc28c488d8f2a0d0c5d7412d834a04b23c5c0d70b3e482c0468f2a8ecb314c90c81a0810f314c0d0857b0afe1d94043878b240e2daa096c10502591e2e62981a10eca021c34086790dea042440c857b0afe101c2488b6316c22d6c36a856d16051d963b2825504ae094460c841317ed1d9661c8253049e30a42098c08810f1ec4084878b18a6068440c8839010e220408480e1005e314c2bd918b0eca317a440c10918a606c40d38ba1185a2f4a043c10918a6021c44081b1034e2e346168bc29103314c0d08819010e1ec408480e1005e1e2c41c8f8b185e1d960238fec810f1ec408480e1005e1a0433c86f50f16314c2bd857f0eca22045cc91bf080e462c03e846f18b23c4c5138bcb0eb2069c04348818daa2c0a3f6cb951e262f223b2c7b10212038401786810cf21bd43c58c530342206441c81b11f161d9436a888d1fd91d9662c8257021206c4070802f18a6011c5138759005e1d243b2857b0b0215fc8df840700fe11bc0548ef1001a0a3c093822b205d1ec60848c53034220648fc47199f16314a0d0cc5323c206822ddc4231e71021e0549225010e2dec43b8bca8a67468417f8bff0a060d0c5d3451996ae46845ad41a198a615ec2bf85eb034217e438c44cb84ae094461891a1180106860848c530b7606840748c628343068463d88810af6314c34687b12316042409e85bb034220e48e4868118da2e7462d8031008e132c5e68b130a322f3c29944cb8af6314c3d8918b18b6011c5ce803118da16ec6318881241a11bc084813d034220e48e489a309962df43f68a272156092c61a83431829132e0e184ca8a6715ec2be89b30a6626c24d1cbb5179e04ea440cc530f6206842dd8109110226865e681a5173914ce2db85b30a6522062f885eb173a06cc6218fe70cbd1ec63d8813490af2f340d48c42907b012c60547b19e8e314a3cfc0e701c22d623cac047008a30423c5c1670e970594619472d84863dcc17f459f81d21ec2265c4a5099516660a48a78897717c42fc84b723f9100e5e98c6917764ad463a885718bd042662984bb021106866c38c528213100c629857b0afe2db490291e10ece06845f28049007a16042bf859f01ca2d54046802d021242c40d080490afe160401e8be50b3e03945aa808d005a04245d291a917ce2b6c07886810d1a15f41338f25087a2f8c2cc85190a062baa2cfc83d15b606845eb804517e22f9421c8bd504a200cc2cf874b0f3e2f5c5f882510af6462c2cc872c8b3f46a45f3815d0f2906865f88be508722e1c4408b5501ca1d9c2cf816102c62f6c0d08be68b3f20f45ea8adb17ae083c0228bf104a200cc01e857b0afe1d243ab859f177a267c904459f95b62f5c07880490b0215fc04a859f005a2e94080878a933f11bc203499d95b61a0434783589103461c2488be8907b478420987678be217ac32f440398a615f420184a31e6246fc2228c548977296c8df4303810a0c0a201c76718a620f4201857b23162f8a201cc5323c215ec2bf8c53240a17c42f5840302e63cb432f4403933e3e2c5c98c5f0af615fc2018b5f0062220421c85f90be202f425d80df008215ec2be846f244a46a44d289a30eb231642db81630e9922062bd918b18ad20f63b380bd18a600f434085f10bf215ec2f5857d0cf2102c4ce89a11b0e478425d8c69235226944d188810b66269c37a865f14b620f24d0d1e117c9267e63b857b0afe1244201ca5b080526763b38c53081617e42f880bd098612ec340868d23522674289899f18e214844d04bcf98da140c5da476798a202f462985f10bf239fc3b391a910323e2c25d8fa1179e1d0c8cd8c55158d2f3e7de8bce9f9f019c1064fbd973e06ac5b44fa19f1646a4340868d0a253e2e2bd918a9e8f01f48df4e7f98a615ec2bf920718ed16ee2bd857f088a16ea628cbed18a2314c6278c7698a3314c62887678ece46fa628c0bd18a617c42fc857d103212f47988c5118ab31942528c5c98a3314c8d4857d1e621a34340851318a2466c5634c5182da43f2627c57b0afe023c24890bb1e552c4e02581111625313638d8566985b042c8df807d026130ae2bf8c530af6101a611c6810d1a012c0278518983f01248654c1d85820ee2607c48d0ad5302e0848f5a97fb123492c4bf3a3a21f925f0c17324912e2e03d8f1290ef012443b4b718afa15fc7a34b3781f6082a589c5810afe00dc73f4adb84b60b747b949f781fa))) (q (q (ReplayFast.packedGroup 6 0x15648880530d66245c02b80550df201bc036807100e6231473c88df11560d840fa88fb10f61e9446c4057922e08ac48888c5043e0a3c055836f075e01c4037836d00da01cc02b8e78815708ac462821f01560fe6037806d007200ec03880731cf221ec0928d5a86c3187c01b803d08be158c24f405780de00e401d80730a8a4e346ac8e39065238c202ac36100e60154037807100da39e202ac3f900de01cc03f8039007a151402a89571116234c1fa8d7880ab01fc01c8037007a4e341fd80551aea325c38d83f5014a015c459405580fe00dc01e8125119a0fd402a81b719c50fee03f806f00da00e401d803d00e201cc444887307ea01546ba832d1c750fe603f900700de01b401b803d00e201cc1fc88a7119a339443943f9807200ec01e83f907ea38f46bb821f024a21c21fcc039006e22cc44480a5024a32621b0c361111e029480388b886c301bc039895d128211bc01b8545271a15ac67543239db61c2c1cf88c085ff239482088f485bf115c83e42dd92b622dc468821f24e10b1e7638ee127650ac6142910f06363e5411f86cd24be3ad2151c6110b290a8610f922a853f07346ca429b9a9e4b746e1426b9922351c0d38d3a84d305946b0425b881a3d0a115c07f12110886037806d00e201cc73c41f5875a015a063c577105e1e8c14d40ab9d96236203fc6af1005015e13d86212181014e954891c80a3013402586910d060d6201fc04d009218042fa82fa8023038c14992550f2e1e443ea875907f2004405540158b0e00541fc4009801218540048b2b0c2200fc02b8db5008a366c02980090c223c846cb8051194211cc45889230526161c6ce864f1b75015e0228d9b00a600243088f211b2e01446508b2b087e195432693451b3a36ec6d882930b0e22d2029c61700110146004861700822eb467d403f9b62005e21e93448013010467d80451b362cac5dc8bb7001201e400b82e505da031c1348602802f010467d800901e603c403b8079008a366c5958bb9176e00fc25988250482169c00b403f808233ec00480f101e601dc0228d9b165617dc10c8241002f169432f4009808a366c5958bb9008233ec5db826b053e12cc10c82a104b610642d2807f096a3b3425780570cbe00246d7833d1912077c0fa8da31b16365414782a5044232843c88bc0801301146cd8b2b0b52010467d8097007e2ee45db83bb001234dc0fa828f04560a941518d971942001c6d5400980723c943bb8352800f01440058009000e0014029832d036e005c8a842a1808a366c11c825b965601146cd826b1772010467d829f176e12cc10c84b5095e090412d825f0cbd01fe03f841504810a7e06880250046025c04c8f2325aa1082135c04119f601146cd8b2b17722edc17282dd05da12cc3018b490cbe1d74255418d831a0c8c93f426996921d741f1422b85420ac4115423581e610fc2578ab5084108860228d9b165600245dc8bb7051e08d411582a30542088211ac28f056a0ac4110cdab1b2e0c9c110422b85ba12cc53d85a72079088e03b807b17e5080e5218201878228aa0bfc6ff0e0a0eca09dc2a5213d04a67a49384824f15ac9b8856682073a742528e988203035c105805b01ae040c0808be501be03ac5b68bd912c22672080c1010206016c9238be88207040402d81270252040c5b680dd0cba2f62094c12700b6040401083fb17d1049e02d81010d1a1a3c5f280df01d62db45ec8103023646cc8584103806e16042bf8c1e82032da408080e3184d040632e8b6901c60364072805b01ae2f945bc8c2121622b6c340868f03ba0d6202dc05b01c22da202dc10301d2016406b806307d615ec2be85810cf200dc59c813b0b3e24dc6008049011a2b6c61e8f5b18260404101858718d2016c0bf8bc9044620f40948127172a31243b5832d038a1f04100829f186209ac8fc417f8b0215ec59c8c01232a2e540bf828f2495088e074813b0206018c2c0857b16723004101858718d2167c56d8049006e02347ad80d70d021a34347811b06b209a401b86810d1a15f42bf82df097647a478581770a2d016e074813b0b02040c2bd8b391802167c56d8c13041e012401b808d1eb6040449b805900b6035c3c687930ed2049c5a08bb0824f30f401b8126840703a42c081030af62ce409d8c010b3e2b6c609820f009200dc0468f5b020224dc61e805904061e343c9876904462ec4093cb13107a2e145ca832d024d088e02c805b01ae2d02101c20f00b6088c147918483431e3c3dd836082771974081412983ca0b7c0664109846a04e2081c0e701d2249c3cf8c21011a0fec61240ad84aa095c12881091831021e08281c30251018e62991a918a615ec2bf920518a606842bd857f240e018c0438203015a018c09d8251010e090c12a810900b60d0c0814109a3422fd2081c57d0b020904164833d02122b6c1158b8916ae2fec5d38b6f0392437c7768102845715ec2c0822b165e496a101d1a105fd04ee0568063010e314c0d08819021247fc5d091a1027507fe07889608277016c0848c5305fe1cb4604833d059209341a18c4b18522eec0e48adb02062e0c3b881ff0ec62f4c86f8c4f16d502b6031808718a6068440c81090af615fc90391a102ea462c17f8f13068602b409d91ff16d62204201413ba3420bfc1a1805b04a2132c5ab8533174e2efc2b681a70275) (ReplayFast.packedGroup 6 0x241a055c8790e061b044378901006a018c356858f006e2d341fe8491042e1f54449820703ee4b3c05544778f02182c48380370b8e18444368703006a018c0178477103211f426188e308a618d476e865f097a098486882d91f122842439c87311f111e623c88f90e722454439c73712361ae484688ea88f320e4479890108f221c639c891488f33b7c471802f006a422c46e84550c16131423c886d8fce216c4364839920221c448a88390e66246a41cc8eb0a4220e401a803100a521c648080310e6e246c7d7887110cd21b6305886c90e31fd447586a11f8521b641d870e907b023c0cd483b90f20e9c4614839a2ae1fc2401c605100640623c0c033006a1e02418c033006a1a9c2c6482f8ce60dda401cff51005206601780352545200e01980350d3e163200dc01b1079106e00d841a8faf006c3eb419180360642343c01b0d0d1fbe00d8eea8fdb006c942455b8036156a3eac01b26c11f4e00d93948f8b006c84e47c380364da23e0c01b21ad1eee00d8f668eef006c3bb47b180363c023d2c01b25e51e8e00d92828f3f006c8ba479380363cfa3c8c01b24e51e3600d923c8f17006c75e4787803648b23c1c01b22e51dae00d916c8ecb006c4a8414d803605323b1c01b21091c6600d91028e0f006c81b46d380363eca362c01b20711afe00d8ec287cf006c1f346a580364082345c01b1061118e00d84628cab006c7b4464f80363d92326c01b10d900b600d802c8103006c040462f8e0a1c0c0cf45bb8c5a16ea314c2c3050209fc0cd460986fe0eca2e4d04b0a9504e60ad8138802b094400a45bb8d7618ba2d4c6a126fd169e30b916e87f7026c1fd4087834a021a2d1c705215908061e18200889b11342dd41dd81de07722cfc6a526f50fe608283f885630f1c1584007852e001a122c245243d165618f92f88013010c00445778c2a3ec22a7c635247114ce1e190b88a331a8c2e443db806a0f6a1b0c36107520e9c4fc44ff9dc64b2a27bc3a10da513c6581814915b10d463a08ed1062e44442eb8370822b0d641a8811524f512e63549126880f012402784b9080d133e0b381650db5132e37690548977013c02584b589ca4912257cdb3094a36d2238c049009610f60e581c919f5101e20388e8882b013c0248e1d1a12129470c4407809e012475343fb80360a2491d43f9835a1e0a1e2c3c5271a2c0c29089f4878b27b44f5852713dd0e9607787c4810f036c0434361a26225ba16ec1390fa60f1208bc6cf0a25040e1a790e706a502ae018802f191501fe00d9315169901ce00d868b1f7e3e8a038c0250052068a037c0f3022d01b63618b2880a713fc33284f6807b1f247dd880b10be153c2ea870e8077188401cc2bd0586085411640378c22171c929401b918a00e448e807100de040c1b6805300da006c01d803d00e601fc35188bd122202ac2d880371212184416e85951cf2090448686770cfa1ad41b0835111b20eec876938d0f8500de05585b100e201cc2c185cf074a236432c864b006e22ac31488d6806f00dc01d9014874b1b141d240aba2d2236436480ab12120e963028053117a484c31983bb0e6102ae01d803d01550d8636483cb1ff901fe03f8916820700e439b891c80ff1cd403f40c7824a14ac6c0407f8072247202bc1031a4900e602b8917018e0d840378039006e00ec038807f05220a5439c8c8d118a0db41948cbe80ff01fc4848361118a087c1fc803b006e330401c8d5700de01b443d820d036237a2063c361018e0e9403f8739118a0a3c029806f007200ec038900112120db410f8e27065235521d2c057018e23541b040c780ae031c48b4271862e17fa063c3a506c209c431686f90c2601fc1478053006e00ec01e9001118a2424304821f018e38a465e8e2b08a61c6c238900886c3015c1fd89170c26101c1b088aa880f0e9420388c512220c5c35985ff073221ea203c0570e72245a1fdc057122e22ac39c83fa880704946a743fb875a0e5446c88c5074a0c5c2ff86b312210e9602988bc84430efc1104361a18209fc46c43238d76421a17fc6310d7d088613a85a280af015c11042dd8c220c8a02bc05700a64e4202bc2ff1222231402b90791db622ac16e827f21820e5487440578d66014c45e803b007a2164429881f1d7643c444a93bd11ea015c7838611208d0bfe029836110a63aec17f88bc86c300f42c790a312110bfe462803d0b1e0d8402bc037007a0bfc48488f526164ddc46f88fb07ea015c0318f9111550d8602993bd21d62252191c03b007a4d3a16ec6150c2e22ba115c6a10c16416475f405787ea015a0faceff1d760f0451440559aa235fc2b68d8280a7015401e88c5200e014c2c7890880a7014c48b873900a9014e455858300a60e9480c885b10a6208475d88d70b621d747d7890c80af3b6c7fa8ec880ab08840fa805700a601544888037007a08ac847885b10a6208475d93b305ba16c43ae8933261624941fa8ec911a10b76029805512221acc11588531d761c9c1dd8859103e216c41081f50d2e423c2bb8057051e1c1c37c92c50dae13c441d831524f20b720fac0530456214c75d8faf03ea4bdc48641f59222014c11588531d7607d42d893b310b2207c49d895512623c1c7ca89468457015402b860d12221a5c38583951d960c8a0fac03b007a1d744aa80ab8c22164a02bd0071155)) (q (ReplayFast.packedGroup 6 0x24964d18e24921724946fd4895921622524aec95d1bf52df61ce83a114252d8e3df896e96c305f429e43979fe60e5c5364b5f824201825adc9cd13a2279c28c89ce9223188c15586029217039c48547bd8f7a24425a0c0dd16812d660d38ce68a8701ac033854282371a1408d4b5393b2279c11589dc908f0acc949429b908e0a6a5a7cd7d19ce06ac6ee4b499bc607046dc4b2b96922cac64781b51ab92d266fa8cad036e350a484c9091a592d0e9378f609683056c0064b2b836206cc6644b238d1a049a514d1a91569027e230809e944f289c5148cdb034e374a514c1a91451290e7c383b49263290c4984ab58bd617e424b4ab18bd617e424f4aa984fa156a53dc27d0c9929e60d68dc294a725e44b6896f0a32263a526d2a92345229e14f88a71b1125862a9856692bb36740e08dca856b0ad480648d992ba258471382511ca9211e8128d3f034e3262135c84704d623646518d38948f27441d089e69487327466f81b11ae10cae19588d4945306d46544a279c1a32dc0d78dc2943f364c70981cf1b8527d61cc83a7155927be2f585fb058927b67c383b28933126405a49eb8bda42fa4e9c5e9268111b64e9846d1a9d274e95081b503663262236c46d196d24c67088d53036e32ea48ec91d126126c610a822e872f3fcc1cb8a1285730ae49104103a5520f54081412d82be04b24d3c031006a00bc64a495b8c3a017c4ad4931926234bc0ad8d4492bb25844ae49a5806200cc0178c8c934737940e08dba933f018c15e8b59183630a443d8bf4927724ec12782571c7d040e36481029283010c4a049478086251a3dec0e70f79244648887bc933b07040e48dd8923b057c48e4925924a3672488c0eb1221258612a824d04a6255c71a495d92ae25524adc5810d25255e121918d11e5255612782571c5d25460198587086a46c24a3c047008a36624a0c045008233e249dce3304a239ca49bc56d1cc524ce141827b04510d8e12b836284d322d4134493182c2057c0ab8d8c912b225468080d91959249e493893101ca037c63f493199660364682492781c203a406d8c82924b071c689491d82ca05646984917809203b404047bd95621ef4688489581c2036c640463d82b622522d7c63d0b5d24565028a0b0e1228223f0c15f0fc1244606e8d04921b0a4c5074879852621e2485c0dd01c631fa484c1c71b75241e0e38d369203071c65047e182c6055c6c847db82b2059c699436388760d8a3b4d21702a500163ab8005014d0fde3568eee8017057c3f0812d0ed2002c3ed83f68cff1c0c37f856718f105b6344867f02da05ec28b475f8bd617e424d40a981ca1cfc3a6875f0eb2469c26280a891f732d40d78dc091eb32e46e281af1c1d23ce47988f504aa091c72548f591e639041258e5491e7092412b82531c8d12fe1ab80b686cf093c1b3440f8a062d4c25f840e91cb13848b240c189c20302423c26b036a211a46fd0d926b5237689c896e91b306b40d78c8a84d736f4135400d859a003214fc8d7053e070467d418992f2257c0c4898491af371414f8d0891ab273c53381f712dd234e2a48ef291a303e46b948cd83464e6c01648c58fae168a460c6a9221501ce34780728e5323042708de721d2219442987291f3243e2460c3c1078642349bb90e90d72214c7cc926b1eba404c0c0896d221e2aa454f8f95154522f608591208837012420d48b9855222de10a8228916b058c0b381691a89030e0188a1e8003010c17c80c300021cfa459c491140522c60899160915f13342b8429f83860a7a455c02700420a3241bc18706ee3bf441b48a7826e341c0e081c719f922560b081651a5d223e42589d2911733bc6f181ab1b092226025804d069d07c68bb81f103d603bc0404409902215c200bc017266210223e2c1b7036a3542158c2b1196238140db8d4885631f140d982b0910333746b781b11c1d21ee14b88798b0e283a439c29319b121c601a8033005e330a437c3f51a9521b60c380c09077362c0e38cfe904f161c21a882690730b9c8198602905f3b447b681872446152c2f2882e903318d48c44271873209c2401c6a923891f562aa819c8f8b4ba46b2478183ee41a23bfc10b0339190634d93ba89df4e3482842fb8c82410a158cd49036a324a11fc63d050a0f1c11f910f056213bc04a82fa8e13182c89b902a8cc3163c585447d847e11f2156c0fb055a454a2e4cfe324390d461cd83508b8b13941fe44cd81d21b6c36b84cf099915262ee85d90a91062e08381cd031504262bd86ad0d25030684484788027198433585c8801f11e43938729101643ea006c24700261d84060800d001e042223ec63b0efe106406583d105f60a1c1418777005a052c9634479a1ee1c2423c85c510d611f2384c5c510d63df4587447d8e4e1ca435d847c88f31714435910910ba11e22e2c86b22123df439c8b0d0e721ca431687270d763e4c51f8aed1f2a2b3a23cc7270d763df47c987270e5219842e8862d0e1211e223ec62d0b8629347dc900f148d11e65a78b4314a63e545914477802e2e44981851284b30964968445d8dfe18c43098602883b13548e64239847217147ff43fda1ea3de412f823d083a1b3431d85af0f8a144c93b814f02e2118c20d84c087d311741f4421789721aa426f92c28157242c487887108f220e4479887308ee237441d80ab1006) (ReplayFast.packedGroup 6 0x2ec64a88bb104fe1c0c7488e2311a2117c5e74bb19d2225443818bb108be23425d8cbb112a21c0c2ad827d0cc22d4a5d8c95117fe117c5d8855c97ff254438188d0976349bc381855924ca04645d88bcf01362fae13e802c979f1c0c3308ead0ada3aba5d8c3d91c3e384c10189d90a42276a3bac5210ee92d4e7ba8eae8f3b1e743618ff6943f1c0c7d44951943e2542587cb05141a0ea44c34a1f9d222c3c50f870511a33abc71181670ada3ab432e86570c8e3994758825508762d4c4688cee96a700bc14a81b510fa474a587ca1f1d22254430a8eaf1c4615b4756865d0c8e134426c8b0f16a626144c1898f12fe26445b3cf6f212d2d4e71181b5176248bc6774b0f8e0a09fc9874a3d843600da50fca1f155a287c7488afb15de162427190ef131e4b8c4f3886d0b220efc312862b14822c3c23e8ad0943f287c5518aa5155e4ddc5504a1f9d220e844c883a1130a0e6c531937714c125465738af3160e2c149bb8ad883a734240e98d948cc3191c330494f8c2e3e0a1edc06312a20f6c5ff40b9975a02e492c8093097924f680f922f174d18e65f581a716cd040e98481510c72040a491c4630839234e4698d51197206ac6e248d391a635040d38c9a91a706c40d28caa893b12743238602904f0f04413485582a20f441a74827a2663b4c884480589c2234a394c17d1ed519863288602897f03e425f45e784e6174a0e4ca1f0bce07240e08dd68bcf36240e28dac88ff1e8c88f84558c6a1302203c0e701c2333a201c4031bf2038c65b440381ce0384666437580c610d42158c5e865717e43b28ec080ff1ce403f422b840e0caa03fc37504561a3c33c807f076508ae203856706ea081c5f4901b00b6018c01a8537237e17e42bd85eb0da20e5437686f10e6e31ec61a83b304ae05942018b2f0cba30144028497104e248c4a7822b1279101e1ba87a50765100e1ba80ff072a31243948bce80ff1b0425d807f0f950dd639c83750a7214dc20384bb0805101e2b383750a7214dc32e840708070c441dc430d89c23f72185c30b061a02021dac3b506230c3c188808086eb1cdc39c837518a6147c56c89d915c2260453081f710aa15c21bac73906ea19846298395160e2c144ef86a108062af4996860b15961c2c22a885b10a63aec23f8aa70dce4d2a23fc3c108fe179c7be8a3b201e2c02201cc5306ea277c5828b070cc20e5428f845f08062a9c9b58a670772261c51d926d024a0f0c3188b011efa219c43287f50e82014c80c83eb0b1e2bfa201c3c11d9e060c4c3437596a6198462983950a3e306c1ba932d08061a84874885d0e8a15c40fb897d20fe25fa201ca6d0ad6081c895901b0806263a1bacb5318a6198460d839508be30c41ba936b077249b43188c2d21d2214c75d90eb1f5e28f2616d12b18a6081c536901b185a263a1bac3950a3e0dd4874885310ba07d43a2857103ee25e21bac395155a2b4480d898f076a0dd47878a4098370e5428f89e721d221743a28c1b13aa4cb476389d6983743a44298ebb0a3e185460d8faf098630f44f14b5394de314c4f48207225626440fb8c2c8cc319845a9873918932b5c1ca8ae118a22b147dc8c3115ba312455b4b538e72314c615866116a62f3e1ca89dd15f643a44298ebb21d63ebc51c823f15ed2d4e6298c2b0cc20e54394cb530e52315c6348fb918622c3c5e78ac098af404c405886b08f20f0c520823f1f5e2c3a5a9c9e716a630a46188c688cc32b8c1ca87390cc130b60928d508cc32bf428f8b1718ae1a842d48c2d0c0a0fac3304b5396a62752634cad10e52275a62bcb1715fa2b4c1158c311585314e0a08c2a98a32b5c6148ae090ab21548634c4f8df21ae48398fae979f18945e74c4b8c160882624cf531f5d30f631885c30cbd30c63768c2f8c2a4ca2616c4e11fde404a615c739076530a67b78ee70e19309e312939c984342444084c1f8c0a16a2181c2cf0605306e81f90e889f313e433993989207008c4814c1584a63faa170c2e107b1079e5d681e697a317d42f4856709392c66367851d0d2207840f442d785ae0b8430148d79c4636e40e38d2a90772c0c0a48b18853f0a7c41d88d697032fbc5e881c317010946128825711e63cbc7134c138ace45542b54c11822244821a9c77706a5045634881148d0f077c3434c0ba53a383a134c15f04d10a7e0c0829e86cf05841b3441d8c6a10725e0c0971781255612989548fb7057c3ed445d8afa11723d1c63526a108a6131822885ab1b2c16a412b806204aa1e3c3c70f451e2e382878a97f71ae48464bf5a716388a5f1c1a716c92f5e5e5819e979f1ae47b14203840608041de8aae865730d45f48b9d065630120f6c1ed067e07a24abc6ff075a255a5afc5f90be212f24abcb5f034523664ab88d897971c1486d4bc98e0a0e040c8869297873c7c10c841e8317022c0c54bc185ca3c6a5dfc9c5128a461c5d6845b21492eee2bf857d0bf217c49b34bb998ee2e6463c8fd8976b2ed407480e71cc12ed66fd80eb1c392ece07480db1a4d2ec67488de30352388a53ccbb114f2353c0d48d3e94f32ec40d98a78976335b470681a51ba52e9e6f18d85034a388a5ccccef1bc6069c7114b9582be358a233c4671d512446488928c972733cc64281ab19f9218e011821910c52d265a48e22972303cc83849a38216068a484c9091c49))))) (q (q (q (ReplayFast.packedGroup 6 0x9fc3828617044218d43d28f590c0606042298711148218b451647118d761a8c76289fb157618b4305832284431ce411045e7954609c451b42218bce119431d8703265606040ca87650441174e3888a1884432bbc5318ab91546317c351860b062e08842e98a3704e6499450445e78e72179a502c1950ed5179e232863b083a4cac0c081950eca280c1d98a31073e33745428a0514ba2b0454e860d062e179a542c39f2772029450989f90c161a8c18b8c79064528c635d84650e06287c932826f150a297454e827114612a165428a5714da288c1d08c4a950b1aec4fa8a85155a09c45204a858c164b04351885306463bfc31690af145523364fe8aa08bc71ce453843538af2085c57141a38bc647020a5c0711112068c0a583528c7701240278454883303248de418f8c46064c0c784650e0618ec78b827d0ab61ec42a98419119a122425b4a7194de01cc58b8af1218e21643fa84b915c520a64148b1694a337e46e481a71999293e668925d1bf929268f6846c93f7288c51b8a391462138c4fd40b98c6a2eb481180b8945b41f457d49fb9ea24b02414c3a714dd1c461d383a913f5189e1d38a628953189c20687eb105212a488b8710902f205c7c94a25872a3bd217cca2515a629bc17c8af0944b30a452f8a25158d28760108f4494332a141d18a189437049418649fd946a09c4530499d94ca09c451c48d194ca09c457b847d147120de809880b10d64eca291c523212a2e6c8958c6a8faf09cc9a447878af2313a3adc18709c61f943ad45fd8c6a35cc8c385fc8e171ec432645bb8d7609c22d7c3bf030e16ea00bd291002d11f636685af08f9193e35d86bd162116769d98f492231153618b854c884b37cc21245918d421a8c530454d824a425224bc73309e10f7e9858f370f4501ce039873709e10be627182f91ff50f3638588531f32061c2a6854b0bca19cc2e9407380e6261a17cc80b266901ce0398b06831b18b47d2859080e7306c24b807307720f7c17c803f8fae06341e6936b071600fc32742f980e6125c17c87870772234441b8b3d1f4a167241bc78711a2287489743df80e6125c17c83b911a215a474842f98772453a039c2f9106e125c13f88d100e60f7c59e8a51168e18b42c881811eb101ce30b827f079a18dc184903100e623b40c0899c87bf2b9c35d89fd10a61c3c86385d115110be641b849711a20f7c50d8b3d14a22d1c35d862d05f1286e50d8a1d943a214a1efc61704fe1c143eb83cd061249947a68fc9256e02648c383df05821cec2c78f2e943b27f45734a1ba1fe431c5384a17832a3e44346850893fb1aec75d87230c5a293c27190908b3b27f4429912f14a216745a349fd8d763aec9578a2d0e451e1e50e8a1b142e28944fe405180a21e1a512c6a3212d1e7e0ca91770f3d0be63a382f8906f125c13f92d8892f306c24b45df830e20dc2ef85908fcb0c5c34e85e38dfa178a3adc4e325011a5630a902326a61e8a24bcaa7160a2c1c2788695201e2cec5338b0115ce2b6418b8579092d1a563ad83a10d2a2b644308a490d76218424b83171449125e37b86a109be43148c04485876609aa05dc0bb0fca312424a84850c2a024c24b4c798bbe174a5acce1b16b237724d0c9a117d131a65c28bdc96771aec35c8b3a973f0a6c38d826a95131d1c5444b4197da2e7c0d88b689507407c7118d851fce06cc7484a7d8d1a1a044aa4881a03e1c6c3e2c7c5110126765738b0715e62c1453386bb1d891f163e28cb90366326a4aac68f0eca19a2486cd1f1cda36ac72e8b411c9d0b4616782d11c891d6e5538b07077e28ea2fec5fd097917b64868e5684a325541288e35049a39521fcc7030bda17d422f9294839f073c4ce8e1483171f6c3f08d4c81b300c485a83f88117022c06f80d9031613143ad425184aa09423afc06307d61d7a53bcac115f640ac577452b94ee14ac2908a8294ef29dc2938a7c98bf2bbc551839b14c5315e33c86810de9170661787a30b824c2a486ce751c6e243466a4c53958a14845634c518bda17d432f423b811a251411d802c916f3dec45b41cf933a073a16bc2d707b12a6654c81c5252d2a666ec81cb19fd267654c899d1b152c764e9924c95d317bc2fb865e869b1b84374816f06992a660e281c11b5d036606c818b22ce2ba253dc70308ca29ec4a74907920e33d2480ccb91202321a4d1cd231b5e071c70a4761811e268a2f3c6a30bcd0be616f8b1c80070574628400185f2000439f876100062a62624c0f918924962628c1691b1930b60b281591b4121ce6168e3910e63962624d09f06ad073e6e281cf1b2930f671181b31b0930c633b92308dbb1b9436e8692916f22dc17a442f885e3a8a616cc2d19960a5c7164c2d852a0a44662436382d20d8a4dfc15b1b211a2e63b89bf0d16306e39c84f081a3134406849bf8d1626fc56a8eaf0a562ec639c8aec937f1ce44df8eae968b0c5c4024b35937e2b542958aec964f44e489d89f8955314ac1634a018732297a4a8cb45164e149c2908b348d171a2c74888d1960a261c113c3a714cd00de11380368f071c0c2328aa9129d1a2e748895114021a2c0cb870316a61e0c3238f0d11a12df61b0898f14260e8c5364a0197623a441cfc39f16fa28041d48aac873f25e44b2839f131d2ffe7468e0d0ada3a225e7c4d909ae020226dc07d09b5) (q (ReplayFast.packedGroup 6 0x2b4c35d86f918a62b1426f86a90972068c28387f10fea1fe42058ebb102a1c8c39382f90ae20bfc2ec862d03f22b3c3a9854d06320b721c7ce8b0ada383a0c7d35d031e298c0c7838f14d90e5e783837d251d0e3e0c7801300e629bc52f904110ce219443587f50e821d148518a69071e29ac34b85270b3a29842b881b31f850e3e2c78a610b224df21bec257167d0d4e22c88de85bf434c25c4271817a129a0c7c18f0e75068e25c90cd1e05063e00980730346063c13882df05f2219c43287f50e8212e48638ae085f33ebc8208acc85bf09c43278b17155e2c4437b831706a5063e807818e8347063c142801325b2068c16f82f915a2203c57d42f98d46431c84b8853244e2b220d1c1a315f909c65788aef15d64e9c86341a390520be458b418f802601cc0d1827115e228dc55183bf031d09c61be8271218d0df658b8a410b762ab2138c85910a61fd475d84b904e22b8a0d1c01306360f244768181032a068c16fcac715e22bbc57286271851068e0d191c11016217443590c715a2410458b42718d764104391862d1465068e57e83a115f5004e8af8012831f2bbc5518519146d04de38d8eae8163138c18b81870345004e0098073031e2cd40588ad515e22b945768a6309c21aa409286b321223f5a058c01300e6063c1388b3508de128c09b86bb0162231c5328a6b1186298427188450d36424440888af208502c603981370d76004c138846f094602c427190910fe2204442184b9166a2b7c47588ef0ae20e3c2b740b180e604dc35d86f904e2134423780130162063c39d84a3141623e447e8af90746149c34e82df0a762b5c61f8e8709be12e47e987f9102a213445742df8d76116c30983af118a28e43168723079a219a09bc27109a211bc03980130162063c2518a15162a29bc48f891b15fa0e8c35b85270d3a1bec27181370a762b8c61f8e87108a3f4c2669104826f09c403980130162063c39d86ff01fe48fc57e8a6f162a116c1d7837d26d60a2457186b7108a141c7e58641026e16c41ad834f23064664617427180e6004c0c7827115722b94531845715da1a7459a8a1b15a909c603980130162063c39d86350dfe184c16f8270871f1a7426642df8d7614ec59a856518da4bac67582df09c642444088571034e06c46f091ed1b010b7e50580a5157509c650a8b1514de2bc45618afd014a1adc293869d2056183c404880710421f9c3fe881f221a26d436b83eb081616c482a8cf71616478c588418f8c6a02c4009807308ca18ec0c786130a762cd43818c710c0628141d78e8f031b44e45938a5681973f4c43340b1831e048437f818d0c6a004c03980cb08b63be47aa82710162116c09086351eaa1bfc77c86bb072e0b7c09086ff1df2116c31a8f550d760e5c27190910fe20e3a1cbc99d154909c675c81210ac61e0a065c18f031a004c7ce839701962ae45518ae515da298c22b83170732061c3598ef72672237a065c27101960f447e4427184e2299416fca570b5e288a138c271147228ac1cc871084e31aec3168271153a0b7c552439780e6004c0c781210dfe185c31a8465143e18ec20e853b166a0a0453d8783252a47b46768d830e3606dc747422183663a3a0c8c7f50971063e009873a81632bb40588a62831b29c40098073162a29bc57886b71f3a2abc1cc81911586063c0c68afc832329bc0098f9d155e0e645788b150d6e06443ad8afc8323004c7ce8aaf0dfa2bc40398b150a4e248453780ff143e0a0429d8ae314f615340929324831f3ae407f8a1f0a7625441408a7b031e0f7c1558e8e831b138c0c387e5238102c635985e6802701cc2f18221016206440c683ff15462b945318739072e061c0098aee87ff1ce41ff89f914ca295c53693a510164e1a1ffcb7d144a431c3518859212e0f363fa84b915ad06360c8861508b6231439c818d07722b945778a37141218b43068f9b1f19063635d861508b6231439c83b916fa06344fc8a6d079a288a0c6c3a11482063457d43a18d76431c3518853212e3aec9c48a38832318542688eb908b61c0c40c87a31f2e03242bd86ad07fe186c2e3870b20062f0a058c2210bc601cc39c853f016206445728a6315462bbc62f81870027004c76241918322299452b8a6d0742177c3339096832327d44fd40b189a23ae431a845b0e723ddc03181910ebe0fac20c80b10ace126229fc4d12592285c3d1840b0a7e2b5451b8aa310c21ce4577453f8d76233478187fb0ffa1fcc43384b90e4e288c1df8a56879b18b429f438f89722332110c5e30e121ce439582210ba615a45778ae514c62ae450483b90d464d9430580a507760f3466d838f15451cae39c822115de2b945318ab90c4e1a8c30590490e8e0f343168aa31e9a28da384c7390e111c463888a1914551c4635d862d0e560b7c54e47098bc608843888b7d0eca1c245be88d114ee2ab4509880d25c60c5c3eb48d18d761a8c48a90970a7e2a9431288d08e132df41dc8569150a28b4532870914b92a162b48ac114ee284c052880b19b611e41dd838e945b1aec3518915212e183455d90d5014a0eec1c78cda8e23178c1108711145a28c64fa8a57074229b2516c76513f727ec512cafb155a286618b85de93f71aec86386a310a6425c75d8aa50e4e26741dd80cb1f911c4613f8a2504421c443b2ca6514ba1c2453647119e9a) (ReplayFast.packedGroup 6 0x123c30a8c5115d2197c29f8b1d08ba18dc7bd8f4f028201c43cd92d5080901ee6178615091a2ba432f85f30be218dc31891fd00f61cec2b384e502a2045e360851d0a2e07bc1a386e70a1501ee248848f0e364154797911b00ee09040a0879a807f00fc009807b0e862e7c609407b807e0034009807b1825036e6178615091248a4798407b809a1bfc3898b9f225604cc014802109d244fc3f7403f8026054424686150cbe18dc2e9400d802605440064011973e1212006c6150026003431b865f09b2004454388548023185400686370cbe135c24484d900264a94617807b00221ce41fb8567205212ec1958f0d1e1e1bc420e89b104d9004630a86370cbe1204244848d08de040c009873b0dfe123c38d871320aa438401f91ed0f360634595822f0022480c281407b8026304c30a800d0c6e197c26b8481091212341648013254a30bc237871b0e262e7c870803f026604d48d9912b031a00a4013807b02aa23cc6e383cf084218742cc894710e24184008400d80264a9461784a709ae003492185d8801b129c26b8489091a13643238013254a30bc28081bf2642045c0f18941112a178436886c10e7240a40a186090ace1b9c37889a712621c0c272819509762554479891d1462359c06d800d086a3faa2f0c4d70c8e185408180130e761bfc24787130d9e050498d92b3218641b48dc41178026045c2efc7391825045e25384d7091a004c9528c2f02061cec5cf8133225600a42748116894f004c9528c2f0206129c2ef85bb8c2a197c617853f1e62145425a817b0e7216ea2efca5b145e1766367931a894f004c95285d30c2a197c6178103094e14fc7988515096a1ce483b906d2642078c58c44b58e7612d45e844a78026174c30a865f185e47f42ec848f0e2605042f885f3094d17660f78013020606fc39d85670c121b0427281950a2e28c4378890c8ba7185432f8c2f002645540f491fd0ba62e7c5e845d38266287409a45bb8c2a197c29f86310b750b3e16582ce8b774c749d545af9c9a395c1668d188023381c0088e108b3310ec2198e80871f0e3c74741178842045a2c8c04f07ba1ec22bac705262115363678141256500466f78de9002232ba29fc61518a2126a0c5c7db03150fe62fc83f885770aac15d86028a4700b4383936c8967145402787628237105c06484b304fa046a287c6770cf6145a16eccdb05ba374a285c50f0a15141e38a8957075d12e60d78cb8894f4ae4367806083171f840c5815d1a5d126613484991d5610d474d4269886e129a0a6c269116a12e208dc707029a046c0164031806200cc6ab400382ce000a1e7ce0b079e3742281c6cf2565136e36783fe897337fc0b081651a99129e21884391d411266219843b1d3d1096959818d24062f7220ec5390a6e020220cce051b9e06946b244098e3605041d943d782a20f5c0f543ff82a23f847a543df808a010468543d782a20f4498c43d583e62f721e7c1a719b10b3e1678d0a879b3f7c349804d0e0e0c561098862848f048418a400d9a06363c6f7800d1be9036e4a0891d1bfa357c68a8a4f1b3e392401880db248e124409d87ab1cd2399c72987710862091c75b43a1987a3a421cbc59916050c663a1912b0a2d050e09a81332256050a081c01322be0f540a883d702060c64990410387aa2a5c8af81510d8e01e403b931b02061bc479e431987aa2a5c8af81512322040c9d686f125162a1a18ac27f0c42274c4f5860285f33a3c2818daa85bf390c68741ab9baa35bc0d58cdc827703dc09d849485bb06ac6b642c789062442139cf47156909c62f585f900c6082c1f590bc8073188c01c425b96a6082638d8e0e8347136c924419180ca3f3a0c7c06900ce0db4444412b8d7a096a063c8c9025502c68488408802701cc0c787350162063c5d880b115e2004c563818f0da21acc0638ad5166a3bec1638ae5264e2ae2063c0b115e2004c56393b310ca3b4443487eb0fce1acc3158a63031e2a8c2f38399062e20bc1e88ae5018e28241d78fab04e62ae41bb81811dc9031e0908f0f1f9209c455c40b181621cd40c740b185f201cc06380b114de29ac31593b310ce1fd43fe881f14de29ac46388c314c21a6c834907526f207e40fd842b072d02c60638073031e004c0c882f90a762cd40d18ae315be2a8416e86bb0d3a0e640588ad6834712e43f88ebb05be1aec9d991f503462aac1df840b081a28fc1048b0c85bf049437f80ff155e2c5437e8317073242542918579187e2e5c588871d14890b7659a853b15c62b7c55086bb27660b1c34e839913fa219c55b881f0c3e117c2b186d70b621d742128add081a3a0c62c92ee832301cc063818f05be1b44293853b032231cc63782dd26b2200c405916315c50b7629386b715fa2b5c82084df0195064699385271f3a0b7482082c710ce064455b42df818e01cc17c8b1505be2b7a17cc739031d0b7e16f904085bb2b8c5618a1509721fdc7d54217a3da04cc2768ee8818f01cc00983a115921bec17c8acf0a4e297c34e86b705ba063c37f8ac50a760c6425c8125153e1fc418683cf1f3217848e0821703020c541c686c90f4a445438a92cf018d0e86039801305f20b740c792d3153e0c6652f831714021bf456785270dfe2b1429d81250a4615345cb8c3f0e3a15d436492ce85f30b74399818e85bb004c0398a5f037e))) (q (q (ReplayFast.packedGroup 6 0x5fe006820482f7044441e4179a3be2c0a0b6c01f00ce04c209dc0f7027635ca0acc0f9091a35ca0aac06b00d23ce20a8cbe31799052e0a58bdb02b62e920a5c15902ca2eaa0a3c18503062a9209fc9e5271a2762097c705259d046e9018b5517ba06dc5c34117a3562fa2011c023003a008414087c08207061c4ee40fb8c920ad2008c0111c3d0316215843318b1026e68c8da5039a373a001c003185a26fc6ff4093879e23ec0da81a9194d0206367835480e30b3c16f403b8d8201c201cc27f213d004e0d88cec8023069c675400d801a00443ef8013001a00440a880910ca61924040800d0022004c01c803a81231bc439440818d9e143c42485170d121a342a6407192c2145a01cc26702a2194c32c81ed03d644d42ef8f6b23e605d43678f811e7a012428a851726361a24346811a802300340098011007245ac0ed84da8073004400686530c92004c01c81510d9e05048588071149205fc1d992410e2a141c272926f275e1fba038c013028200e4008800d01ee280c8458761150500e600981510072004400686530cb21974324801300e21b0439c85670ad61c0c27285550ebe145c28e849b0c0614dc373859107ba0854200407182061cec38d8039022e1f1201cc011001a194c32c86490206004c07b924b14060a9418780390ace1cec78684bb083a315a01cc6ff024201c2008c01100260544040800d01f61b3c0a1865922d6143c37a84db03be0f4428b86911fbe024498b828f09ce050432e81030a0206fc52d820d0072055415684010932026a048c00d0026054408180fb0ca61974324820d02da1cec0d5809301210206008801300771b3c0f380130d9e3ca4062814314f1004600680130022296c07d916b2322064404081470076145436784db0a2e077c1e8869106263f7c2b291bd204620943b14011801a194c3248013022e0504008815121620f5c0388edd0dfe159a038c0f700e1045e00986cf0285027e55e8a67141a0a8457f409b934a2e4c5a78ddb1276010406f8eb70e9a1dc43ac813f1876327a049c273273d024637f80f7252604846b9407182764a52006c013001a1b3c038870309ca21247a08edf1f823ca493793af088210842fc846b0ab608e43bb87ef047a1b9c79e81e080e3004c0a086cf02a200340eb809100e240440bc85170d22146c12e836d0e7228c41d98e9080e3004c00681d70122024c0a086cf02a206fc1ff88891e9605ec348831d063e04bc8c88a5b204e147449181f101de01c40a5809d0136108422e8a310766045a049c6cf01ea28bc54383fe8123075c009814102a2003408181db0122024c9d68c2b0071024e009810303ae02441e881df03b6050404983af07661ce498286170d9e054428a85170d223f7c10584b303c63aa42338281013e068c628420b84324bea049c0130206075c04881db0282054400680398072184c39c81aa807328c439d803905b9024607a8a8701ea0f440ef81410d9e054404883af07660aac81385170322464452d86911fbe082c011809308ba0902105c5150d9e1d8c05a90231049024607a83d10d9e054451791910416083428a850f0a2e05b43488fdf079a008c049809103c6090433086f50c621dba0f3c1430535075e00981410d9e075c1d980c502862202062c14107660ebc090817f0d9e0aac03d80c5011e141a062c15107ae07a491f80c50bf9078e2d2829883af004c367800d02860e8203dc6130dfe01ea0d5c71f260a143a0b0c135026601d4908411799c239ac72d8d1d19b6094c18140db81b605945ca40db9c0205846a7407b8c8e00fe07c85c880731b040a1400d8026003401c86cf0ad61ce42b284e510920c6483b93051406220201cc01300721c0c2728ec10bf211a423586cf18264ebc38987ee8077139428a85170d96214201cc565001b004c0a880130812003432b803f0ebe00ec32286150206004c01c86ff091e1c4c2a640398e7617342e186ed0b96171c01c8f97205100fe01d800d0206004c322861502a21b3c0a0803f0dfe123c39c8713256601ec090922e80f7124430a807900ee019479c849500f61b2c13692b2807f1cec36086ed0b36159a01dc01302a200ec52d8013001a304c39c9215166200fc367851507fe16940ef9023263500fe59880130d9e3f841aa403b801a195c01d875f0026304c37f871325ae2e7a01dc00d002600ec0a88491090e191430a8c130dfe1c4c01f90e107a2079a01fc6cf009a3cec3018fe3259e08642ca82990e0e00b42d283e88077004c0a8803b0e261ce437f8487001a191430a80130d9e00fc3018fe3259e16540f483d700922eb413e852280f722e415185ce807f4774380403b9826004a006c1030026003401f803b03b601ec06d84d924862a1c26d40db83ae314457485bb08ba036a03dca2f109201ea01dc03f14b64644006801322aa01ec08b848917c2004c609871b2322415401d8141031a06aa08bc6150cbe14fc31b8631048200ac1098c131e9e101203dd1910c2a03d4246865f0c6e18c42b382410e360c5201fc01302a2004c081800d007e01ec026861503c61ce406d864709120fdc2b38f2f0e0613940ca832b1e1a0ecc08b82bd1781036e30a865f0a7e036c25a41e38026040c006803f00f6185439d86ff091e1c6c38991ed03c6191c24490551e5e0af43678141084909b61c486c483c7) (ReplayFast.packedGroup 6 0x3fe2be865910ee2d7c0b5806307d61a04346857f0cf243742138bc908a20ed206dc167027a036c07f800100c615ec0208b7b16e625645b740ff827a018c01a853118e1036e031803518ea2e0c02085308017099c59440018002002c3788fda8003002c611804f009600048cd88848017002c07f924301b503fe07f842301b503fe00589f701b503260648c4481b7045c39c800b04e219e4005820714fa15a2064c0630af631f45b4887b180d03162f8865e8037018c5fc8587188d002e005801a808f011c12b824b1819011e61c8249182d006e00d80c5008e00042098b62818b0314005d12b001503160628be9018a002c03183eb0af61604064822f051e006c33c86ed11b200040768063006a15ec43e898913020fcc8ea40c98002011c00d8b62818b06dc062848d008e17ec2f582c300161bb42c0857b045e267c11e873916f9031e148829516ad011e005806307d617e42f580ff008e031c0bb80db156245f406440db8016011c59780ff0002211c376865d00c615ec6318c0518f62d942c384731329031e02380ff0016031c32e8a28818f03fc2be857f001601fc82f8047018e000437886ed0cba0dd439c8b2f108e018c1dc828f17d2318c06d8b651276016c907404781fe15f42bf800b00fe417c3688063006a2fa462d8c2500b6011c21586f1182a30d208bc00100c60fac55a823881ff002c08b84c300fe1c6c28f800102961cdc07f414b8af6052c2be8faf138226ec4d989c70ade1aec34f88128297219443587410e8a15bc4de4117818a1c6c03183eb0bf217ac1dc82b326dd03b60af80ec818b17ac2f880c50cbd03b60b28b8c818b1bb4005401b8de2002e000806307d6031462b800b00362e2c22681170036002c39c806307d617e42f591eb26dd006e00d80c518ae195c8fd401b818a315c000801b238e1efc4b8401b80160314000801b0846000403183eb156a07c200dc71b110e05442b3400b818a108c005800100c60fac08b400b8016006c0628c57089a097c3a187008037031462b8659003503ae03183eb0bf217ac9b740c782962b6c3ca401b81da07cc81a85fb0d1e0e4400088dd018a03b462b85fb0bd60892005c0c501da108c0628c57238e1efc03183eb0bf215ec2f5824303c604f40628c57238e1efc2fd85eb01d60afc0d1801b0016232c0f0401b97ce2e1c5de801b018d002e07580c50002002c8fb87cf08de04140fe911f0386079a076c68f0cf21a34340871b0cd2159a005c1a3027a0004368806323ee1f3c076800b09e630cc5a887dd06cd04b65ea87a70f72283a08bcab5239607c2076cc030ada3002062d1b301da2fa4076800100c60fac2fc85eb018a127c11c40c581da045c10a812d018a4a348d085fb0bd6197415f40c58dde031403183eb0bf217ac24f81b7800208e2062c05b000215ec2be858101f22c4c7f381cd251a280c89f828f08de2dc444680c518f606dc1ed89ad0b6e26aa0dbc063006a0fac36c81b70e92005460242438cba0852076c73901d908f6031857b16ba2fe443c8c4681db085432e8215025a03b492385fb0bd60b0c5be8c4481db197492380ec825b08f410a865d17d208f4377805b0002018c6368b9d179a309421984f3036e220c096424180b62f640718b54847b1ce4591423980c615ec8f3422b8bf617ac8d08c1c842b47ec0f9c001130d07c6031857b132626a20f3cb6d16f215b45bd40eb80b62f940758bd8818b031403141e3893647920f0c11700021b4403180351d6e3fb44008be7003614d20d1c1e705ee09345fb416782ce1d2c5f3414b808e01045bb413d80c610c42198c60822f04f43c240ed86d2078200dc06307d61f1a000c2190036045c0a580ed0296045c000801b02d245fc11c414b8036045c0bb8001089601fc29e41178002045c08d81ab248e310c5f481b31739045e00d8001089601fc0a58b61022e03e44d08f09001a08aa0a5c14b168105460f183b2829705a400040eda2fe068a000c0012256006a064c2b317e50006006806307d603241d5801b0da200d4340868d0bf617ac2be857f000201fc9d785370a72046c0d58b13020214742108b5f128a03b45d68917060e090c78e911b03ae098c0a58f33107d00065a0801b177615f42bf905f0192271437881f116262ebc0a5810100c60fac1d58bed18ca30dc62e8c7d16fe2edc2528257038e0002064c6ed0037086410a801b10ee032462b8151171611320a8c6810d1a47ec5af8d350a2601cc86e919b03e5032610a8f110037006c346815103461c6c093401b842a47ac10a823d18ae195c340868d23f6090403985130a2e34d400d80c916bd0906340868d0482006c86e808d0a262d7c69a4241a3f61a042f885f90d1a15f42bf851723d212dc8cd89c5053e27ca11ed1b3042908e642b8be884531a1c3984215842a08660068206842b31dc5a081f10d021a342be857f02d22c4c8fd851700e6082c8f4842716be25145d685f10bd64d0a105c68d0d022c4c28b91fb0be217e425b919b138a07ce5908c5516fd07c6340868d0d1e19e433481ab189a26820b4cc0f02422ff20b3c16902ce2f6a0f3c2f71831078e2fc85810afe06643c641e18d7e0ee200ac78f0fb200520ebc04500862ea20e6c2b7045106de12a824d234230220d5cc69170a2ef40d68b86834707cc1ea8b55035e2ef20a8c15117d1)) (q (ReplayFast.packedGroup 6 0x51e30b814685af118c2d5802c8133026409e42cf8e860a7a130c07704c24e0a163c2f91d090aee12987af06c9008e82282ef04710006000802282b300040ac413b800204ea097c001025d00fe000803e81f7000407d42b9800215d215ac001057501ee000807a8177000405d42b3800229ea156c00105ad0a8e000834c854300049b9429b80021b7214bc0010cc10a560008a1e852300044a7427d800245ea139c001270109c600091ae84db000425f42678002127212fc00117ad092e0008bca84870004989424180020b1a11ec001057108ee00087688473000441c4237800222c2117c0010b4508ae000936a845300041a24225800213fa10fc0011ae508560009236842300043f7420b80022d320fec001259d07ce000931e83e3000478741e7800249020f1c0010f25078600092ba83af000478641d1800249920e6c0011f2106de000926c8357000491f41a38002153a0bcc0010ef105de00082d880c30004030416b8002418a0b4c0010681044e000811282cf00047ec416580022d2a0b0c00114a9057e000849482ab0004896415180020d5a0a5c0011d9905260008f26828f000478c413d8002180a09ac0010d2504b610f93988243053c259411b9086133208ac637268d040e012802b08d21932080c1470206274207fd2fd0c3103de308865e81db0dfc68f40eb93960ea44f340db878628fa06cc185111d03264838d50818f1d0c09a813323da01d401084ed0a12033c14f40c59b6e3882061cadf024a29aa056c46525b502a60548a991b8a074468440a99532385204fc95f078225e2048c0010691021e000934a80c700048ad405d8002154c5e5405b93ce0e9c4e74047877e25e2020c0490475001e3418006806b1a0c08a401b808202a200acef30bb61522003c4ed078d0016216840e800331dc002800102aa013c02586810d1a15ec2be93af0a86466c4a68949129616cc63e4005800e001454780070cba001c002858b000e0054090800502ea006c9aa875f0ac90056003865d006a005402d8007000a00048fd8b03008e017458784d3188d0176003803500b60014023805d061e1a04002868f0afa16043a18a4c80bb000439d4047a3f6000434085f10e761cc419f8047161e3112023d1a101ee27ba01ac007000a2a3c003865d000217c438d873b148600040038005001600542c0857d0d0217c402d91fb16061c6c39d873105b6011c0a48b2f0bf21a3415985670ac221dc858892701fe140406d40158cb2001e002800717c217ac0628151000f00d400381210af6160402e8bfd0e3608bc00a405d806a1d9a02dc00500021a04346853b132e11043a1851c806b00140008167000a001c0b080350cae1d7c09091fb0b0215ec9d1809f130d00d638d8006803700142fc868d029500562fd85eb05860322003c0070bf617ac00d82c3002a00042bd85810e7608bc2fd85eb058615ec4cf823d250e0e7a00dc001000a001c2bd822b0e763cd42f880070bd617ec1608a42802b016c003c0050d1a46540934005800a2cdc002857b002a00d40908007003605944cf823d018e048403140078bd604842f88bfd000d00d600a80050bf615ec2f58035058601740b2899f047a031c031c165043205da02ec03500b7195c07540358be217ac0b4865f000a03d400a868d0bf6471c88d8126802b001400086810be2005455f8229040d006e0a88004802b17c42f58169000f054432f4005800a001c01a80150236016c090823700ba1efc000857b0afa25cc4ba897712c6006c2d9816a80bb048411b80010af615f432e809123f605e43e8839680b70014003865d01d5005600a87cc806b000403183eb0d0217c42fc868d0afa1a6432d83b123f61d7c2218b0302922cb441d8513096e3f34592840d163d0056002865d024203ac003c0050af6160459c80070cb2000403183eb0afa00549258bfd175a06ac21480350f7e25cc4ba897710ea16cc02d4035835617ec34783910002099c79e88dd010d0056002857b0b022ce400386590002018c1f5812102d21cec02e87bf002a25cc9ae88d50f4d0056002857b0b022ce400381690cb20c2402e87bf0e5a15f42fd8ca50002018c1f58429051e00d40d5800d107e449458988d50c7a11bc08081d717e22f5400a874880bb000404891fb09e1001e00282b30f99001603180350bf615ec2f580ed01b204f4161811b04820594096899f047a031c5078007086a02b42c38b5717120c140af87ad000a474a003c0c700c630245d08b6b227a0934003815f01860fcc02e41778af6283c000857d12c625ac4b485b3227904f607685f10bd605a432f40ed81b215ec2fd85eb0b0203b4161811b274604f45b140ed8002195c340868d0af615f42c080ed2746099409085cf089e110c8fd8513024e01cc10540ed81b203b42fd868f0bd60afc88d83910356237462240ed800216d206cc0010e361cec2f889ec80b7311c5f88c3918122e845e9805b01da093c06c416b98120a5c5b54161824205820b3c44f132d05460008150825b17ec2f582bf00c60fac2bd812c82cb15ec2c0822e810f2f74297808682a3296c8c88f3882973c4c2b0413d80024772043c06317ba31045c78bc516ea13cc0434117948e257a07bc0f70af6160459c857d0cb21a34340851700c60fac2fd868f0afe3edc2288427194a2d7c1ac8211230d) (ReplayFast.packedGroup 6 0x47c4048807101620843fa885d2226029c27e832d0c0e028c4e4411f9d7e2b0a051c3ad0c424a62044c3a7073e028c2c3811f0fe2022458d899b014f13844604089823e1fc43f183a70146161c1cf821d0b0a00cc18b829d051e1a9c22b8ae309c24434460859f02c613d423a80e5065a10ec44887490eae2c2405380890f51047e571839f023e3e6475f411f9dfe3e6458d899b0cc6179409140a3875217940518f99023e2c6c4cd812389c24b9208fd14715c5028e1d4827704f2175c1cf8317074e1a9c40d877b0f6a0ec42c6883122260fc41f689af128600340c3839913e20ccc1978123023e095c39e80a30e7d0ea61cf83a909c22adc4d781870cc61f2440593a887530ea41cf881b0762444c4d792811dfa198a1d8c7b5062e2c6c4cd839927310ea61cf8eff0cc6266c1cf8eff0cc6451c4d7429d93220e7c5618ae3053a28521d3cae315860e7c7da88230ff20fd427088c11321058e27083f50b3e058c27a439f94fe0e7c82d8a72873f29cc53f938d14d642cc39c8a9a86a70e7c4c08739074e2b5c37f8ad9040e46b471185650752276451a835326c60f0c0d583871c290ea637f828503560d4e56f89d906a62b121d3c73515c5098613f88cf1bee098411642098412388a1cfc00d13010d4e0c28352873b47bc8f682f681ef171c07b42439dba3b7c389871704850e6e34b852720fd06b60d68e0e859f2ee41678ba686cb36fc0d68d4886b31be44c6897912de26144c086b30d362d121abc0611079080e1018ff913d10d461ab8e8e86272b5c9c68af8803f007c701431189c21acc9c688370d36424405883c711c6239c08d423b880e37ec0718cb8845f17dc2f780f3029505c6276850880ff01fc0b8823a829305248334013802608ba000c013000102be00980ae8503004c14041038026040a185c0130d150ace0098bce8483004c185421180260c420f4c01307f5078e009821083af004c3f641c780261f4a0c8c0130f85063e00987ba82db004c3bb40078026001a076c01303c50326009879080d7004c3b5406980261c62033c0130da5019600983e680af004c352404f80261952026c0130c9900b6009802c8097004c3e981d6809324dc730401f86a239ba00ece950ada3a4a00ccb350189004e0c8804d003e00740f4818f0026067400c8eb91f5a0eec47f936511c100660f48013003a007c0ce8fad03d2004c1dd818f0302013447f881711d1004e009804f009218d423284c080270064025887f02da0f341d493b506ca004a00cc87f00ca05b4035806700d200641da920100961c0c0c781e9009a013c02480c900ae3a9c1d086470481015e43f806502da012c0c781e9009a013c0249247116610546bd81b30b3a015c58184bb0751015e0b6804f00920e6c25d93b500ae23c2064c87f113a24a445f819510c2236a025c18f03d2013443f80490096235c2aa863b0566491c0b680c901da24bc49481f721360e7449540ed90fe007c00e81bf0336013c024804b06b210541d881c7036603b2159c01f00ce04c443f801f003a06fc0cd80490096240406487c503620dfc8bc40139c42004c6c1418f831e24820f4c049009607a41e7418f80ce019410693b706261cdc7cf804f0092012c0c781e9053e0e7c4ef88a3114a149c752889d0c7e0e9c15988a0831f063c9ae8898875301cc4ef418f803e00740df83a90335013648c801f009a00740c7819b00ca019c10283cf8092012c14f8898879b019c027804b00d612ec2a28514831f003443f404d809a06441e48fac809b013439c818e809b1ce4033801f10fe04c40328205009a0074025806906da0c6c1aa8677079a40741bf8751016a22021e6c06510fe019c1028b9f00ce0194034806b003200e41e5c3ad07210f1e610856e873f0124025839e876b09ec184863720610ea636483cb07510ec6024804b134611c420a43ab93fe09121d4c31b1fd10e9e75c889a873f07a414f889e873b019c027806b0626151417f84bb126a2fec496439b809e012c033806b0a8a14540248d29073624fc293893887374e34290894c86cb23c429088f686a718ac1a942d78c1648d4829422f9dba06640cb84650e0618d4308813d045e0fec144841705ae2e4422a410989ca1c0c3608108816f03e405b42b38a4e40ac4038f990ffa204498089b48537116c311813c84cf28c4133898e8003185c38180010565017e02f829a84cf28c41b28266872f128c06a853284cf28c44b740af88c2008414080af04cd0ae615c8270871336ac0e08e0e85ef0a7c3a182f686f337146ea81b3036a3504655874302ce0a7a089c1130a1a4a221bac553033900fe872803f249904b61ce831702590d9e21b8b3282c3461c0b08bac86cb0e6c4bc4359895e33ea060cad3158a030456443579ce20ca46c143518ada39c21a6c00d12dd0d2630981f2868b061c43684790cd619cc40592230bca17741bc4341801a2642195c8a706fe36a218fc8d3216e1f1202bc0571af613cc69443198632263a18eca75151616a453f4319873625ba023c04712f60c561df89908627012c816430f8d82082a183c00d130d07d61e0839b03ea0d4442988651dad0266850809901a90c0e324813c85f31aec7ab84e31ee10a061408bea838734ac71181c31bc50bde6a88cf50386350216fc69720dd0b76425897b01b22aca16cc5530269)))) (q (q (q (ReplayFast.packedGroup 6 0x257c103804313b6148400b89dd0aca416c75789e10a761b7c373912b09961d3c5d384472132097a00bc06713b2010c4ed8521040e003c4af86ff002e18d439c853b1c423abc38d871301423a3c0b581b500ea087c67640678086081c4af86830c26005c03384650c6a142409c855902161b0c050c9d913b6148429d8d831c421c6c110406793b2010c4ed852112be003c4ea8017039a14244e5927d014a1ce429d8cec80871b3c021800f13aa005c27285090c261bfc31a81e707fa278c4ec873913ca0cc44f086af0175010e39a89e9040e003c4ea89d912be225c44989dd0aca138480584570e72388c40389e5027e07e40fd881f0d361acc17d88e514363f2c263837c801f2764033800f0ac6257c10b8905139d003e05889e900ce117c007870513be27644f3895f0086275c31580b913b6032442c885310ba1edc75d877d0e4619b43588143139e016c09293991ade086c1dc80fb0f9606040de80a107064cf2064c9e700b643a205cc6a121361aec820820510ca3f0c3a081b321d1010e033800f0086117c115801325d9010e033845f001e1c1431a84d1028e08ac81192ed00861a52058d169001d019e4ec800f00ce02c48b489dd13d202e44eb80c90e72279a064d013101611e41dd885d0d4230a4864839524ce272a05cc9e90e72279c84686b91f72278a058c9d913ba13844ef800f08de225c44989e5027e1a6c8b489e90d6602c41e390911df6046a033c9d9001e45a405c400f801e1cd43198eb325520eec5ad400f93b227a403380c913ce03ac4ee84e1211a379c85386b910ca27944f1800f201e043a075c9e713d227444af811710c246044e6885903e21edc4e589cf0e760c5c0969399147a2782064c9e9091e277c23789dd09c227444af8131068a152c087880b10d63ebc4f187391f2a0c444f2406793b2277c4ed89e90d7602e403389e70d42081410793790e761ff41f58f030b1e102c4f082ff0c0a045c4f18625064502e64ed89e913be27740b9880f08161e8c4eb406793d21aec4e889d90ac61ce40338867223a3ebc82089cd13c6275c0f892f70aed019e4f289df0d76137c40f92bd1e0e278c2d992f513c1005e4eb87390e6a27a44ec89e513be04fc55493b313aa219c2b1845f0ffa422c2ac89db0d06417409589e280031cd4232870313ca279c34b89d90322276c1e286b7002e1584000867b1396277c30690c905be21642d887f526f20fac99f89e1210627540d18c2e802f18cc75989d908ca18cc10e80c9028e019c1bf895f13aa272c05c80eb0c2202944f0801719ad08761dd818113ce1a5c4e883d3139a09d427b895e832327644f384650c661c0c76e8fc1255a06041dd819113a220d44e581d116b5083e42c8867212508163f887f51d76216484940db81b62c520efcb7d037228c20e4c34b1db106e613f933a80bf0994382805e835b15ac18541a7812a235a0d2d2ff1c15068630a849a83130e2c481418783ce1f5415c417f8bde17dc0bf83830f8905fe455813882f306fc5c0837905ee06940d6401d803a385209dc5110a821bac09d417781e23b2c83841218042009c367812082eb1aec271909110a61c3c2e885d520f905ce29086bb1e060be43fd85dd1065052e06986350295056e7288e5f059a348a08ec11d083104e631782708017002c5c9413182020622087c7210405016e006805a819f0af42f6401b805e006a066c6fb100902ee317822480db427c05d40698cf61a443418069071a154c88340438c220854986400b8016378c00681670e0a1c0c080400b9bc6002c5cc4011896208e411781788017002c44580ef02e6077c102400b91161d0c005888b034218e4066801100da010c677406d82ea09740368a8102d50336895888a8087002c06681a119a6033c0bb8107039204e43b6815b00860d9c5ac865d001603340d0863902ee010c669815b020e072409c80cf034e1db41b38b59021e1dcc3d98a51080606e4182410f9ef60034153810da0660a5a067c24f04a6061c5258a50819b222c0bf8a268017222c3a1800b02ea0d3a005c88b0e86068431c8131021e0434005834f04fa2882005c88b021a043c01081a10c72289c3a1800d019e0334321834f04fa002c88792a705e50686445817f82e603bc0bf41879bd6069c6634177993e069c6c9416382f247f20a2c249041e0c9c0d0882c8277110437986e3068608a41f2841e8247461c5d6862309060a940bc817723f9047e222848b1e0a486a08ec365035206cc69e40d9844e2c12044c9c3011226da053c47d12d9028e184827b267902262a3808913222b8c00680d9014604744f440a3801a067c39c85890ace0ecc6e940899322028c04485830a8e047c2b38577014d047e0068ae313d21ce408ec185001a081c0a281f71b8a47b42248d5081470034382808904fe06ac0518207014e0eb489487c50742192409d40a795c620a458b8c1f15a5028e382808904fe06ac0068615040e029c7af82c10146059c08e839d13d1029e00682070a8e160c053822d004e37dc1f08133056e0c7a053c00d040e1c14044827f03562b8c87180a3075a1ce412383a1028a430c2468a6f024a0152051c5470ace30f457185471b0a24141458605063902265718ac307ea1384044839f0a8e028c4bd800d11820b7495f87f081472b0c1fa845709c20a741cf86a704fe) (ReplayFast.packedGroup 6 0x3542049c96d047e262a00ac6b30d3a23949c680cd064a00542ee830c80e302dc5528093141601c48548afc80e3261400689dd075a01c413f862115f21bfc39086b306364c1c7658391077628e40c0826103aa06ac060409395ea2be405b8aa515e61cd457e86b301722b9429380930d3a453487940938d6616cc0498af7147218c4366862d0e46219c282835281731acc579814106a6277405c85b10b66024c57b8a3921ea0b5456440b9a69a43ca049c5b10b66024a05bc36f130a00340388207016b067c0988dc4816706946fe40938eba2bda046caab047e2c32038c00103ee2bca037c02700420184026403d8e1a1c3c33286670bae00f41bb405b801a081c1c7825b07650166367820a809301c42d7404580b6056a019ce5f1a26072c6fd401d8c6e098c00e924d116d0016002806d01722ed401982af175900ce05c800500da02345da8bef1bda02cc0b38e0f0066380c193834c80670124002c0051be202e406b8bef0cba37ec06e8d09011a00cc05b809301a100ce32e8dfb01ba34240028df101722fbc8c3848309a205948fe4005800a342406e865d1bf500160028045276202e4046806f0c6e02e40468045000a4ec4037859709562fbc0b04005817201645f780bb000a380c05a91fd095a00cc6fd80df051e08f415a8ded028a383a06fd1fd095a0234037847e816b02ec05c808d01ae2fbc05a80bb01722fbc3008160800b0014019c0b917de048a002c0b9011a08cc02280d71bf6037c70a80e123fa25140378c89094606fc0f28e191b8a365408380051c4205f420d8263006637b2070c0bb0172023406b8bef05ce02d206fcdfb017208cc0228bef077600cc6f6826301be24cc7d340df811a3c548fe806f02c612b4154847e817702e45f785e90bee18dc0b140b9847632e4072865d1c39024e04682ed05ca09b2022c0451a1203740498dfa808b0114049823b0992388a05ac1510169024e32d804480ab2eb465c40458cb22ed2019c0dd1a120bf411d808d176a00cc90d8e16806737c406e8d0905fa08ec0198045051e2eb2022ce2507564952019ce250b0e10d46f8824d05fa0b241668d0900aa49543cb878f105616f42dc8597276208d43d686d1176a37c41658e151c4a00cc21a805524aa1e3c4a98093008a3882049c15d067e365202ac29300aa32e2022c3eb02fa0db46f88e251c2e10d41268033008a0c0492a82cb0f1e38544a9833f1b2a055c8958d50808b093470b8df11c4a161c019828f052632e402a8245008a088c6a840459c4a10d40224055851e0bf416482cd1a1247f4617911e808b01147128bef0f421e64415873f0b72055c9d8813b1b29012602480551c3a039465c405581d203846744049809201b48fe863500a901b65d98e1d01be342202ac049176a035c03680e91766319c02a406d80922ed406b8bef1c3a037c6848055a3fa023494f82a5053602d2024cbb501ae015407480df01ca2fbc6848cb905c6012202ace1d176603846748bb505c6319c06b8049861201b200ec6ef228500660248dfa802f006400b801d0e5e18dc1ec40178dfe2d4c38d8019002e024c0b383bb0152000200cc5f716a61c6c02a801d0032498a02ac5f716a61c6c8a440178032007402a8733002d015631b8202802f00645a9871b002e47b43e240178bee1c6c76c86ff02ce20f40bd8121002d00665a9871b071e1c4c37f872f017618d432486370c8a41941ec80b9011e03ac0ce88bd1822046402a8169003e0ca400c40eb96a61c4c37f80870aa6024400b40bb96a61c4c37f86c300c202ec41e808f06ea09ca05dc6ff16a61c5c38d87130e5e0e3c3e28743021646cc361935f01760d541c2818d05c218a205dc34705d6168409a82990aa6498205ccb530f8a1c4c765863520ca04bc3e287430d9e005a049c38f012602ec05c40e783ce1f5409e40cba71a1acc0fb87810ae2189440a8811103e3aec7e591090b620f040dd8200802b1a7435986f909c24d6c065866f0ce20052064c1f71b8902ee2b681a91bbd02e61c784b91b8902c60df820726c50296103917081431914325813c80eb081c18540198002345c062890912161b54489890f06c6039c00c40678e0a40cc07981f30295006606e8d08802f006400b405b85a234341658d128087219c40f86411301003e18d819e8003000439b804313c6005c4f3800f13aa27644f493a720f1010e00089df002e279c00789d513b20bfc8e7858f13c20fd402182d713ad010e000800f05fe473c2c789e10b86277c4ec801713ce275487a877513b5000600789d513be005c4f389e5209a216c3f389d90c1600044eb847b10ba1d1409f84c50ae6038402183f513c20fbc1f58859103e1edc3fa86a1112e224c30880671f961b6c26785b104ae164c3c4821b00b606c427c89ce80cf019c00b89df13ce003c4ea89d90002275c4f2839b13b61b1c99783bb00860fd44f086b513c616fc3ae916916b5000600789d513b2010c1fa89e113ca00044ed80750d6a1fa44f1400180ce003c4ea801713ce279482688531f3240ac00089dc80eb27944ef8017001e27544f3904d10b2207c4ec8fcb0b62019c09f86f721ea278c000857913ba13847e989ce80cf005c39d4043801e27544ef801713ce279482688590fea04fc4ec86a105ae4de427a89d713b6138499689dc802f277c00789d513b2)) (q (ReplayFast.packedGroup 6 0x197439b87030dc21ba437886ef06d2015c07c80f309aa01a4187884922ba13940438339066e099c80b82f11e62080c2c7895b019d01a602a805701fa0dac1b482b30e6e1bc4032c30b00b700142b540558dc21cdc378843f22ba1bc403c807d09ae001410681ac80a739ec6ea81c51c1d00e6002873a804f207483281ce804700141dc401786562fd200ac6490ca6079a002c06500461b440388005000207dc2784005804e01c40028001002a3714167871b041205e40d78054802b306c00a8017033e060401184ef06a5009e10c8070802b005c00a8a648047005439c8a6a8023004401140058e720012007c303058500160138005001d00a60f58000804f0054535400f869a014c103800f09e214ec2958e20801f01940388027002e003c013867d0052081c342803904d600045df80270cfa081c34886ff0152024414f40398dfe07f2014c3ad0e36014c10380170262370a013c03909d200a4013807080531bfc0374027801a014c103803909d2008401380290c42005c37f86cf0242053c0f18143218641b42d68999186202040cf8f5f070e42dc16d88cf058a18c40af8e228073019401c806900b501be35586c1026901a613f83ca80b7014c1038017016900e631080170dfe067c0ce81e7075a023c3248628802f01c4006873909e2016c00a80170e6a00e452f8a6b14ba2aa4530405b8e7213c42b1805321162cd4052404d80de04f409c828705060132029c01511a900e600a8a6e802f016c38d801723da005c0b88132802f1ce400b805b00ca14ec3898635010e00e200bc73900e2016c0328207002e18d437f815900d209ac2328613027a014c142817e80a71cd402d8065040e005c03886570e2618d437f815900d209ac2a9801514d623540c68053016605a4158406980ca081c39a8465039a429402983d90561005e00a8065002e2efc4b78065040e1f1200bc065040e119403484f1002e01c600a896e802f005c25e4069815a019439a805b002a25bc03483d904e6154c0c740698d861aac10386ff00d2080c08e8357056101a6034827280cb00541a6405b8e6a0054232855d00b6065410388d51c45016e00a834d00b6080c1ec8e9680b7190c23286130aba1564276813880731bfc01c4053802a000453783c114ad010e93a873a802b001400a873916062c544c6800d0002081c0fb8043159e014c57c80b5030a02c422c918f06de388c9308809101611e41dd80db011a18dc1a482851d9612a4032871d02aa2bb2021c0050e722c0c4c6800d000207dc1038043000a1ce4581898d001a000410386350c2607dc37f8af90162079c3bf807080a7001439c8b03131a003400081f7040e010e0638070802b1ccc0218015000a2c0c4c6800d02020004103807a8087001400a8733131a2aac0068001160607dc10383990186031c02d40158e6600540008053000a2c0c4c681f7040e030c06380431a9d014e24b8015040e000400280530e6626340fb8185019247b4038c0c31aa1014e3998af8802b001400687331319001639a8005001a01c40298985002a2602038c3410009014e0388005001a2644049848f12fa139437f8f4113022aa44bf8edd0b8a105c0c9898b03c60cc40294093800a00344c886b30d3a260c0498979062e260426f878713164af443393b3223a029c4bf409380e200140068991000a06540068981012625fc8a7871b2599024e002800d15524c9c4be4071860e0016368800509e1014e3578988800b1cd400240438e364a1a002c04300a600140498335040e1b440388afd15c6031c9c681251a9e35342b1853b1586021c36786af08ee21bc5854043800a024c19a820700e2151c0218352812700144c84071800a2abc00280530ffe01c41cc899080e300144c880530306081c002807100f7067c0644071840e2b8c063812500b74c8c6a34053800a27a201cc6cf0485001600080050072081c0c683af00a62594413897880a707dc707403980720004103805b00a607dc71080711c45014e03d869d00b61acc0008005013e4424433881f0dae16c44328ed10fea21a4410803912f20c5c3688359130214ec83b912b0126139436783950652014c76f89b912fe034c4b683d919e1014e2b1805312fa0fac76a9055131101ee000800500721b4402d835b00f60d62049c6210d6617fc33a837106e625b426e826f030207844bf8aa90abe25f203dc207018e04dc1a8405b800a00e4000851f271a1b544c0820703ee389432b8aa10732016a002c039000200141d6827f040e024c0fb8e0f065244a46a8400580720d7c1ae80010da2081c04981f7000a01ec71086d50a5a389432c86571bf6096c1d188ad11523f1203dc20700e20b3c8bf9077127901c638d912b016e383a021c125271a35448958e20807300043688207008607dc7018613017602e401c80710d5e2a4479e83131c4100e63098a21040e1bfc063906d110200e403d83f9002e04f205dc6d1040e07dc06580b51542031c8368399104e220412d8e0f140e0aac03d40438d6602ec04f8043221102ee00086b3130219044218ebb0199024e05c80010d6626044c280cd10ce207c05d8fcb130616c404386af131216cc049898b05aa17144bf40bb8d66000406688670df202ea066d0f101833ebc04940bb9302137c9c692bd131615e47e940b98a8e00541a940b78652) (ReplayFast.packedGroup 6 0x5e5e380098dce021a001c00f00de081c38280030dbe1b9c03080090339003e30b827f0e0a0274047800e801309fc0008705052a4bf4832805711ae0e1416c400380de081c39b861700021b4413f8705051e005c18580090056001c0cb85550006039c14b80a1001e18c4324925712121ef448580c51a2e095c21d80ab1f89005e03787050d82005c96f8df700760094259401780de1b04103861704fe233c00b800709ca014402f879c802f01bc36080011bee005c0d384b280930dfc1c0861700de09fc382806702ce01242fa807302962844832807701ee4cf414a804c80e70c2405192b701ee3cba037d169007101a668a8d0f1a3601bc690406580e6261a024c27f0e0a0a440e8804880af268c21e81d280533e1c0024021839e00a2002c021000a01a402b8e0e800b08640024057800a019400081f7006a13c439b8065000a015c0008aa703ea2c1a02bc00114b2213c5494005807e01f400283bb2552015a032d35d0072003401f40139dbe004c976805a8097065431a879f0096019203ac72f036e008a02ec30f036e1b9c02d8b5280ab0c6c029404da4c208b2021c1bf008500963118024808f0d3446a404385920e5a012c025015d01067078d1f039639ea00dc0410d1206fc0b380750036073c86e88d2803706fc02d80410d1200ac22f810309da1a0c33d8043008e006c09e872f07b1006e140801a8087016c311801a805b059c021802d04d5011e177804c805b059c1ca805d117600b43a1807b00aa011c0da88f480f7063c015405d872a059c03d809502160e540bb819a805b22ec1ca8167144e2d0c04a810b005a066c0c481ff037202048bf8b5300b9020645d839502ce289c04a810b168600b40cd8289021901be36a82ba80a31ab42e38050807b260c03e8987007a02040178737131a1a5c293806f031a259482b88590d920f4c3fe881f17463dfc4bf85b10eba262c095898080df00bc0f8827b12fa0a541cd897e807b00bc9ae8979130a04c48e0880b10ba01bc01e408192f225b49ae895f077a015a03ec039007f25e439b803f031a02044b6896f062a21047dd885f00fa00ba040c03f031a1cdc807802f12de1a8c4b2899113161834613403f805e25e4037802101161cdc4bc803f0cae191437686590c2e261c4b7808512da09ec92d9269057e257c1038f2f03ea1ffc5ff85a717be057a01fc6170e6e25e44b780810e0602144b68637061209ec01f408192f21cdc045896f0d46022438681f510a6257c040926912d9022e01085c70b1e022c08a811f24b5022e4b7873712f225b4042c3150a31020e02d855c810309d41df862d0e4901f676d90e912cd012602490650725014600386f480930a14850404387123752003c049000e010c1e48050808701243748062800b0014021407b800a077a03ac005182501ce00280d880e3001407f406f800a0c62034c00504cd00ee002803a80cb0014995405d800a2c3a02cc00516f9015e0028a5280ab00145234053800a23b2020c005024d00d6002901a805f00144c7402b800a159a00dc005076d005e0028568800f1ba437087030092006c00b837b0292082c13e833f00021bc43778207000a0dfc1dc828f0e06062c14f892502ce011c01780070ad615440db862305de004425081cd01f6002484080d512ba01a404188d304aa00aa003c55d259a11ac00380d4802f0014381804900361ba437081d7049613941518383070203b402e926f0aae01841dc8001006a084c0208395040e005a020c0410039012600283b30035011e65c8ca1038232aa015c0e31fe1008600283b2803b03ec99e401b8e061ba402a836b00361924329801d004213ac114816900c61c0c234813d0056009402b8f2d03de2a34208938e80431bc400e88490036194c324836b0e6e1c0c010816d04fa011c09e85511e5a0c2a023c73700360074010870302da09f4276802d05020a0c27d929f009203c40f640218ca61924381802108d6005409e8281050e025c27d81ec803b0014029801b0ca6192402a87370dd21bc4169801d13be011c133838e80af0844120828c80a7001400d86530c921cdc37486f1037e0b4c00e804704ce014c39b86490ca606fc1698703002a012419d816d00ae11a410a4057837e0b4c60540498e061ba4378827d00b2154c18540478636018c76c838d09d607a200ec2d30e060cdc0b48059061615442a9813d00d60ab200dc00500aa1cdc37486f10dde2ba4037826700ae006c00e8047067a0cdc1ec80590c6e0a8417a81dd00c9011e37886e90e6e01bc3708047074a014a023c70301523f1c101809b046e0cec187401d8002006e00280570de21ba439b80550dde2ba4037826706d61c0c2a386e1037e0034424807100e605ac4c18a8714b6035c07a80ef003a1494294801b067e0cdc7c0903b058d006e5748fc712da011c72b8e771cfa335468c8255010a006a00ecd6b1d0e33646e88d1b020a022c3aa8da710e60cfc1a1801d009225b2038c0050de21ba439b80550dde2ba403782670de221241c7807280af001437886e90e6e01543778ae900de099c02b800d130e0e3c0ec81db1f8e25b40238e7a80af1bc4374873700aa1bbc574806f0dc21c0c0309067040e20f458e87c500ad01be18d8063010e4b641c8855300e901a621c843b085d015e002898716fa0e3a02ac00500aa))) (q (q (ReplayFast.packedGroup 5 0xe3c68f80191595001e00e800b0aa6006c01080050022002c8f6800700264192003c009001606643608007032e000c22f846f098637348ae814d0f160684917918500ee035c03186e50d5a008c02c826915d208c40e4838f006209441ef8fd48043117c00fc22b0009007600680148037086400ac02f003a006c01e8015002f000c0054015803a006c01e8017002a21943a0801f12c9007600d8983002e0074010898506c205d2010c01b007a012c00e801712ca25fc82088650e82007e76d896e803b006c01e827f25b2006c01e827f002e1c1400e897f05223d34229896d0c5a41f44c2401d802e2d9c4c2401b802e1c8401c89810036261400b803f1f0a000418d8071021225b44c4812921d5006e00d8141002e007400b800100361c142a386b30d7241244c6897d13161854318823f1f7202644b6897f00563e3a00dc017007e2634359801c802f00148b48990802b000487580c0802300e4319802880170054005802b0262378a005c67f0036059c05e8207002e1d0c00a80010056002c4c380110d621b247118035272e1ffc00ed08d1301004600b867f0e86006c05e801502ce00ac0058987040e00740088054803b19fc00e831b026a1b9c2498038803b19fc00d8167017a081c00b8743002a19ec348868300a600ac0058987022600465a986510021006e1038001038600540154019817e28ea00bc0150002081c0158b48802b00542b084ed09ca00640a99289000a05bc2b0870300d6005c03740198036063c00a820700020a7c010808300ea006200dc015040e000414f856109ca1574381803d003600b200cc56109ca1a0c34887030072001c30a835505d20f640a5806b152a005e0509122802b0014235846508be443c06a82070002016c0e1400f83ee467a001c27f0e0a185c001837f040e01247e4800f002e04443a18c11033a027400a81e7003a18c412c804512da00ac80f401780ae0002007c003009201bc103837f00021c14007807f00ad003e0018049040e0dfc0008057032e000c024820706fe185c0008705001e191c0c38bf4801f01bc0018207000e1c143a1814d04fe0a540cc819700920dfc7e487370c2e0004368828f001e061c03686490066005c5658b07008628ea00bc2bb003d003e001820700920dfc5fa8000800701bc39b861704fe081c007800302221d0c0ce8295002e00642fa804f0aaa117c01b8321249e0c2c79786c122ba405c1f184ab00f201741fc901f130d006603782070e0a000c3a1800f022206740038017029a09fc14a92fd20ca0004368828f052e02840a386490032007c0328e6c80331ef415d801900ca2b2c51d80bf00d1) (ReplayFast.packedGroup 2 0x24236927d175a422c6058bc70615004e0028022801747b40034009801a00040058009203d002e0028bad203d002660888d6800f00340054005800a003400b400388be007c0028007003a006c26180110016000c2a980010e06008c02c80090082009c0b38a110b8100260008703038e018c0d586e720ca)) (q (ReplayFast.packedGroup 1 0x341038001251a1f12000c0090056016c002800b0026016400682070002000c6b48e09001e011a004c0110016004c39b8007000a016400682070002) (ReplayFast.packedGroup 0 0x2a001c009800b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26311 : (runProg 6 (evenMask 217) (s26311,get4 s26311 0) p26311).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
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
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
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
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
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
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h46 h47 h64 h78 h90 h91 h96 h106 h111 h112 h120 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26311 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3729,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z781 u32 32),(R (R Z5102 u32 32) u96 96),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R Z1760 u106 106),Z6378,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2751 117),(R Z7440 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4008 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1059 117),(R Z5384 u90 90),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1952,Z6719,Z1952,Z1952⟩,⟨(R u121 Z2936 121),Z7746,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z387,(R (R (R Z4441 u32 32) u96 96) u112 112),Z387,Z387⟩,⟨(R Z1205 u56 56),(R (R (R Z5633 u32 32) u96 96) u112 112),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2189,Z6934,Z2189,Z2189⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z599,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z599,Z599⟩,⟨Z1479,(R (R Z6092 u47 47) u111 111),Z1479,Z1479⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7163 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3780,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z885,Z5191,Z885,Z885⟩,⟨Z1814,Z6470,Z1814,Z1814⟩,⟨(R u117 Z2788 117),(R (R Z7480 u47 47) u111 111),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z228,Z4092,Z228,Z228⟩,⟨Z1103,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1103,Z1103⟩,⟨Z1976,(R (R Z6761 u47 47) u111 111),Z1976,Z1976⟩,⟨(R u57 Z2952 57),Z7810,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z447,(R (R Z4468 u32 32) u96 96),Z447,Z447⟩,⟨(R u121 Z1279 121),(R Z5718 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2243,Z6999,Z2243,Z2243⟩,Z3211⟩,⟨⟨(R Z649 u78 78),(R (R Z4852 u78 78) u112 112),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1510,Z6162,Z1510,Z1510⟩,⟨Z2646,Z7243,Z2646,Z2646⟩,Z3506⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3854,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z966,(R (R Z5245 u32 32) u96 96),Z966,Z966⟩,⟨(R u68 Z1853 68),Z6550,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2847 117),Z7567,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z302,(R Z4258 u90 90),Z302,Z302⟩,⟨Z1125,(R (R Z5596 u32 32) u96 96),Z1125,Z1125⟩,⟨(R Z2029 u111 111),Z6796,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u121 Z3028 121)⟩,⟨⟨(R Z519 u27 27),(R Z4582 u106 106),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1374 91),Z5806,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2292 u106 106),(R (R Z7065 u47 47) u111 111),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3331⟩,⟨⟨Z706,(R Z4889 u78 78),Z706,Z706⟩,⟨Z1569,Z6246,Z1569,Z1569⟩,⟨Z2694,Z7302,Z2694,Z2694⟩,Z3586⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3880,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1008 68),(R (R (R (R Z5342 u32 32) u90 90) u96 96) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1907 117),Z6654,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2914 57),(R (R Z7675 u47 47) u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4424 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1164,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1164,Z1164⟩,⟨(R u57 Z2089 57),(R Z6852 u46 46),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u128 Z3085 128)⟩,⟨⟨(R u4 Z560 4),(R Z4750 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1415 u27 27) u32 32),Z6006,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R Z2347 u111 111),Z7123,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3385⟩,⟨⟨Z743,(R (R Z4985 u32 32) u96 96),Z743,Z743⟩,⟨(R u65 Z1694 65),Z6318,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2731 53),(R Z7388 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3738,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R (R Z5118 u32 32) u96 96),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R Z1764 u106 106),Z6394,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2760 53),Z7447,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4026 u78 78),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u117 Z1067 117),(R (R Z5390 u90 90) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1961,Z6732,Z1961,Z1961⟩,⟨(R u121 Z2940 121),(R Z7755 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4446 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u120 Z1212 120),(R (R Z5640 u32 32) u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2215 u47 47),(R (R Z6943 u47 47) u111 111),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z615,(R (R (R Z4832 u32 32) u78 78) u96 96),Z615,Z615⟩,⟨Z1490,Z6114,Z1490,Z1490⟩,⟨Z2581,(R Z7184 u46 46),Z2581,Z2581⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3789,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z911 u90 90),(R Z5207 u90 90),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1818,Z6486,Z1818,Z1818⟩,⟨(R u53 Z2819 53),Z7502,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z250,(R (R Z4137 u32 32) u96 96),Z250,Z250⟩,⟨Z1108,(R (R Z5516 u32 32) u96 96),Z1108,Z1108⟩,⟨(R Z2003 u47 47),(R Z6775 u46 46),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2956 57),(R (R Z7834 u47 47) u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z462,(R Z4516 u106 106),Z462,Z462⟩,⟨Z1300,(R Z5767 u106 106),Z1300,Z1300⟩,⟨Z2249,(R (R Z7028 u47 47) u111 111),Z2249,Z2249⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z655,(R (R (R Z4861 u78 78) u106 106) u112 112),Z655,Z655⟩,⟨Z1520,Z6182,Z1520,Z1520⟩,⟨Z2659,(R Z7253 u46 46),Z2659,Z2659⟩,Z3540⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3861,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z978 4),(R Z5278 u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1860 68),Z6578,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u128 (R u120 Z2894 120) 128),Z7578,(R u128 (R u120 Z2894 120) 128),(R u128 (R u120 Z2894 120) 128)⟩⟩,⟨⟨Z322,(R (R Z4275 u90 90) u106 106),Z322,Z322⟩,⟨Z1129,(R (R Z5600 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2045,Z6819,Z2045,Z2045⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u91 Z529 91),Z4600,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1379 91),Z5825,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2316 u46 46) u47 47),Z7073,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3351⟩,⟨⟨Z711,(R Z4903 u78 78),Z711,Z711⟩,⟨(R u91 Z1591 91),Z6270,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u120 Z2704 120),(R Z7339 u46 46),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3884,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1015 68),(R (R (R Z5346 u32 32) u90 90) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1914 117),Z6666,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2920 57),Z7691,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4428 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1172,(R (R Z5619 u32 32) u96 96),Z1172,Z1172⟩,⟨(R u121 Z2125 121),(R (R Z6871 u47 47) u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u128 Z3091 128)⟩,⟨⟨(R u4 Z566 4),(R Z4763 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1429 91),(R (R Z6018 u47 47) u111 111),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2398 u78 78) u112 112),Z7131,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,Z3417⟩,⟨⟨(R Z753 u111 111),(R (R Z4990 u32 32) u96 96),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1706,(R Z6334 u46 46),Z1706,Z1706⟩,⟨(R u117 Z2737 117),Z7401,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3758,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z825 1),(R (R Z5122 u32 32) u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1792,Z6422,Z1792,Z1792⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7451,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4047 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1087,(R (R Z5400 u90 90) u112 112),Z1087,Z1087⟩,⟨Z1968,Z6738,Z1968,Z1968⟩,⟨(R u121 Z2944 121),(R (R (R Z7763 u46 46) u47 47) u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4458 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u120 Z1224 120),(R (R Z5646 u32 32) u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2224,Z6976,Z2224,Z2224⟩,(R Z3183 u46 46)⟩,⟨⟨Z639,(R (R (R Z4837 u32 32) u78 78) u96 96),Z639,Z639⟩,⟨Z1498,Z6138,Z1498,Z1498⟩,⟨Z2608,Z7197,Z2608,Z2608⟩,Z3491⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3806,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z916 u90 90),(R (R Z5235 u32 32) u96 96),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u4 Z1831 4),Z6510,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7517,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z270,Z4143,Z270,Z270⟩,⟨Z1115,Z5558,Z1115,Z1115⟩,⟨Z2013,Z6784,Z2013,Z2013⟩,⟨Z2999,(R (R (R Z7849 u46 46) u47 47) u111 111),Z2999,Z2999⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4530,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1311,(R Z5776 u106 106),Z1311,Z1311⟩,⟨Z2264,Z7042,Z2264,Z2264⟩,(R Z3263 u111 111)⟩,⟨⟨Z663,(R Z4870 u78 78),Z663,Z663⟩,⟨(R (R Z1548 u90 90) u96 96),Z6210,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2666,(R (R Z7269 u47 47) u111 111),Z2666,Z2666⟩,Z3548⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3868,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u4 Z986 4),(R Z5296 u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1865,(R Z6614 u46 46),Z1865,Z1865⟩,⟨(R u128 (R u120 Z2899 120) 128),(R (R Z7602 u47 47) u111 111),(R u128 (R u120 Z2899 120) 128),(R u128 (R u120 Z2899 120) 128)⟩⟩,⟨⟨Z330,(R Z4294 u90 90),Z330,Z330⟩,⟨Z1146,(R (R Z5606 u32 32) u96 96),Z1146,Z1146⟩,⟨(R u120 Z2059 120),Z6829,(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3052⟩,⟨⟨(R u91 Z538 91),(R Z4656 u112 112),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u91 Z1389 91),Z5958,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2326,(R (R Z7079 u47 47) u111 111),Z2326,Z2326⟩,Z3357⟩,⟨⟨Z719,(R (R Z4966 u32 32) u96 96),Z719,Z719⟩,⟨(R u91 Z1596 91),(R (R Z6284 u47 47) u111 111),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u53 Z2721 53),Z7357,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3602⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3978 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u53 Z1027 53),(R (R Z5356 u90 90) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1931,(R (R Z6678 u47 47) u111 111),Z1931,Z1931⟩,⟨(R u57 Z2927 57),(R (R Z7724 u47 47) u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1176,(R (R Z5624 u32 32) u96 96),Z1176,Z1176⟩,⟨Z2138,Z6892,Z2138,Z2138⟩,(R u128 Z3097 128)⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4792 u78 78) u90 90) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1469,Z6054,Z1469,Z1469⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z7135,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3427⟩,⟨⟨(R Z757 u111 111),(R Z5020 u106 106),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1724,Z6342,Z1724,Z1724⟩,⟨(R u117 Z2742 117),(R (R Z7420 u47 47) u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),Z5163,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1803,Z6450,Z1803,Z1803⟩,⟨(R u117 Z2784 117),(R (R Z7471 u47 47) u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4072 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1097,(R Z5416 u90 90),Z1097,Z1097⟩,⟨Z1972,(R Z6744 u46 46),Z1972,Z1972⟩,⟨(R u57 Z2948 57),(R (R Z7800 u47 47) u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4464 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1245 57),(R (R Z5665 u106 106) u112 112),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2239,Z6992,Z2239,Z2239⟩,(R u128 Z3199 128)⟩,⟨⟨Z645,(R Z4846 u78 78),Z645,Z645⟩,⟨Z1506,Z6150,Z1506,Z1506⟩,⟨Z2623,Z7220,Z2623,Z2623⟩,Z3498⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3835,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u91 Z952 91),(R (R Z5239 u32 32) u96 96),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1837 4),Z6526,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2843 117),Z7526,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z279 u78 78),Z4182,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1121,(R (R Z5589 u32 32) u96 96),Z1121,Z1121⟩,⟨(R Z2025 u111 111),(R (R Z6790 u47 47) u111 111),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u57 Z3010 57)⟩,⟨⟨(R Z514 u27 27),(R Z4556 u106 106),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1369 91),Z5795,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2278,Z7053,Z2278,Z2278⟩,(R u128 (R u120 Z3301 120) 128)⟩,⟨⟨(R Z675 u46 46),(R (R Z4883 u78 78) u112 112),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R Z6224 u47 47) u111 111),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R Z2689 u56 56),(R (R (R Z7287 u46 46) u47 47) u111 111),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3568⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3876,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z999 68),(R (R Z5333 u90 90) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1885 53),Z6634,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u128 (R u120 Z2903 120) 128),Z7647,(R u128 (R u120 Z2903 120) 128),(R u128 (R u120 Z2903 120) 128)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4370 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1158,(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),Z1158,Z1158⟩,⟨(R u120 Z2072 120),Z6843,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u4 Z551 4),Z4683,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1393 91),Z5982,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2342 u111 111),Z7090,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3375⟩,⟨⟨Z733,(R (R (R Z4981 u32 32) u96 96) u106 106),Z733,Z733⟩,⟨(R Z1603 u96 96),Z6302,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u53 Z2726 53),(R (R Z7367 u47 47) u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u53 Z1043 53),(R (R (R Z5375 u90 90) u106 106) u112 112),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1947,(R (R (R Z6692 u46 46) u47 47) u111 111),Z1947,Z1947⟩,⟨(R u121 Z2932 121),(R Z7737 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4437 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1180,(R (R Z5629 u32 32) u96 96),Z1180,Z1180⟩,⟨(R Z2159 u46 46),Z6904,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1473,Z6078,Z1473,Z1473⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7149 u47 47) u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3446⟩,⟨⟨Z771,(R (R (R Z5075 u32 32) u90 90) u96 96),Z771,Z771⟩,⟨Z1735,Z6362,Z1735,Z1735⟩,⟨(R u117 Z2747 117),(R Z7430 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z784 u32 32),Z5114,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1761,Z6382,Z1761,Z1761⟩,⟨(R u117 Z2752 117),(R (R Z7441 u47 47) u111 111),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z175,(R (R Z4011 u78 78) u106 106),Z175,Z175⟩,⟨(R u117 Z1062 117),(R Z5387 u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1954,Z6725,Z1954,Z1954⟩,⟨(R u121 Z2937 121),Z7749,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R (R Z5635 u32 32) u96 96) u112 112),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2198,Z6936,Z2198,Z2198⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z602,(R (R (R Z4829 u32 32) u78 78) u96 96),Z602,Z602⟩,⟨Z1481,Z6094,Z1481,Z1481⟩,⟨Z2560,(R (R Z7164 u47 47) u111 111),Z2560,Z2560⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3782,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z887,(R (R (R Z5195 u32 32) u90 90) u96 96),Z887,Z887⟩,⟨Z1815,Z6474,Z1815,Z1815⟩,⟨(R u117 Z2789 117),(R (R (R Z7483 u46 46) u47 47) u111 111),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z243,Z4104,Z243,Z243⟩,⟨Z1104,(R (R Z5512 u32 32) u96 96),Z1104,Z1104⟩,⟨Z1977,Z6764,Z1977,Z1977⟩,⟨(R u57 Z2953 57),Z7818,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z452,Z4491,Z452,Z452⟩,⟨(R u121 Z1280 121),Z5750,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2245,(R (R Z7006 u47 47) u111 111),Z2245,Z2245⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R Z650 u78 78),(R Z4853 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1517,Z6170,Z1517,Z1517⟩,⟨Z2647,(R (R Z7245 u47 47) u111 111),Z2647,Z2647⟩,Z3527⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3858,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z970,(R (R Z5246 u32 32) u96 96),Z970,Z970⟩,⟨(R u68 Z1854 68),(R Z6554 u46 46),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2848 117),Z7568,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z303,(R (R (R Z4261 u32 32) u90 90) u96 96),Z303,Z303⟩,⟨Z1126,(R (R Z5597 u32 32) u96 96),Z1126,Z1126⟩,⟨Z2030,Z6798,Z2030,Z2030⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z523,(R Z4587 u106 106),Z523,Z523⟩,⟨(R u91 Z1375 91),Z5814,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2293 u112 112),Z7070,(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3333⟩,⟨⟨Z707,(R Z4893 u78 78),Z707,Z707⟩,⟨Z1573,Z6250,Z1573,Z1573⟩,⟨(R u120 Z2697 120),(R Z7303 u46 46),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3589⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3881,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1010 68),(R (R (R Z5343 u32 32) u90 90) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1909 117),(R Z6658 u46 46),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2916 57),(R (R Z7679 u47 47) u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4425 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1165,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1165,Z1165⟩,⟨(R u57 Z2095 57),Z6858,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3088⟩,⟨⟨(R u4 Z561 4),(R (R Z4752 u78 78) u90 90),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1418 u27 27),Z6010,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2382,(R Z7124 u46 46),Z2382,Z2382⟩,Z3386⟩,⟨⟨Z745,(R (R Z4986 u32 32) u96 96),Z745,Z745⟩,⟨(R u65 Z1698 65),Z6322,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2732 53),(R (R (R Z7392 u46 46) u47 47) u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3739,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R Z5119 u32 32) u96 96),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1765,Z6402,Z1765,Z1765⟩,⟨(R u53 Z2761 53),Z7448,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4038 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1069 117),(R Z5396 u90 90),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1963,Z6733,Z1963,Z1963⟩,⟨(R u121 Z2941 121),(R (R Z7756 u47 47) u111 111),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4449 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u120 Z1215 120),(R (R Z5642 u32 32) u96 96),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2217,Z6961,Z2217,Z2217⟩,(R Z3180 u64 64)⟩,⟨⟨Z621,(R (R (R Z4833 u32 32) u78 78) u96 96),Z621,Z621⟩,⟨Z1495,Z6122,Z1495,Z1495⟩,⟨Z2582,(R (R Z7185 u47 47) u111 111),Z2582,Z2582⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3799,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z913,(R (R Z5222 u32 32) u96 96),Z913,Z913⟩,⟨(R u4 Z1822 4),Z6494,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2820 53),Z7504,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z251,(R (R Z4138 u32 32) u96 96),Z251,Z251⟩,⟨Z1110,(R (R Z5518 u32 32) u96 96),Z1110,Z1110⟩,⟨Z2004,(R (R Z6776 u47 47) u111 111),Z2004,Z2004⟩,⟨(R u121 Z2973 121),Z7835,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z464,Z4520,Z464,Z464⟩,⟨Z1302,(R (R Z5768 u106 106) u112 112),Z1302,Z1302⟩,⟨Z2254,(R (R (R Z7031 u46 46) u47 47) u111 111),Z2254,Z2254⟩,(R Z3237 u47 47)⟩,⟨⟨Z657,(R (R Z4862 u78 78) u106 106),Z657,Z657⟩,⟨(R Z1526 u32 32),Z6190,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2660,(R (R Z7254 u47 47) u111 111),Z2660,Z2660⟩,Z3545⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3862,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z980 4),Z5282,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1862 68),Z6594,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u128 (R u120 Z2896 120) 128),Z7586,(R u128 (R u120 Z2896 120) 128),(R u128 (R u120 Z2896 120) 128)⟩⟩,⟨⟨Z327,(R (R Z4287 u90 90) u112 112),Z327,Z327⟩,⟨Z1134,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1134,Z1134⟩,⟨Z2052,Z6824,Z2052,Z2052⟩,(R u121 Z3039 121)⟩,⟨⟨(R u91 Z531 91),Z4604,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1384 91),(R Z5840 u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2318 u46 46) u47 47),Z7074,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3352⟩,⟨⟨Z713,(R (R Z4908 u32 32) u96 96),Z713,Z713⟩,⟨(R u91 Z1592 91),Z6274,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u120 Z2709 120),(R (R Z7340 u47 47) u111 111),(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3885,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1016 68),(R (R (R Z5349 u32 32) u90 90) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1917 117),(R Z6673 u46 46),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2921 57),(R Z7693 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1173,(R (R Z5620 u32 32) u96 96),Z1173,Z1173⟩,⟨(R u121 Z2126 121),(R Z6874 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3094⟩,⟨⟨(R u68 Z574 68),(R Z4765 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1430 91),Z6022,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),Z7132,(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,Z3418⟩,⟨⟨(R Z754 u111 111),(R Z5012 u106 106),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1712,(R Z6336 u46 46),Z1712,Z1712⟩,⟨(R u117 Z2738 117),(R Z7407 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3759,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R (R Z5125 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1796,Z6426,Z1796,Z1796⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7457 u46 46),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4069 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1088,(R (R Z5402 u90 90) u112 112),Z1088,Z1088⟩,⟨Z1969,Z6739,Z1969,Z1969⟩,⟨(R u121 Z2945 121),(R (R Z7784 u47 47) u111 111),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4459 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1229 u96 96),(R (R Z5650 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2236 u111 111),(R (R Z6979 u47 47) u111 111),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u128 Z3196 128)⟩,⟨⟨Z640,(R (R Z4842 u78 78) u112 112),Z640,Z640⟩,⟨Z1499,Z6142,Z1499,Z1499⟩,⟨Z2609,(R Z7198 u46 46),Z2609,Z2609⟩,Z3493⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3823,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z917,(R (R Z5236 u32 32) u96 96),Z917,Z917⟩,⟨(R u4 Z1833 4),Z6514,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7518 u46 46),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R Z275 u78 78),Z4166,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1116,Z5565,Z1116,Z1116⟩,⟨Z2016,Z6787,Z2016,Z2016⟩,(R u57 Z3000 57)⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z4534,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1313,(R Z5780 u106 106),Z1313,Z1313⟩,⟨Z2267,Z7048,Z2267,Z2267⟩,(R u128 Z3291 128)⟩,⟨⟨Z664,(R Z4871 u78 78),Z664,Z664⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),Z6214,(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨Z2668,(R (R Z7275 u47 47) u111 111),Z2668,Z2668⟩,Z3550⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3873,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u4 Z987 4),Z5310,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1871,(R (R Z6618 u47 47) u111 111),Z1871,Z1871⟩,⟨(R u128 (R u120 Z2900 120) 128),Z7633,(R u128 (R u120 Z2900 120) 128),(R u128 (R u120 Z2900 120) 128)⟩⟩,⟨⟨Z332,(R Z4302 u90 90),Z332,Z332⟩,⟨Z1153,(R (R Z5607 u32 32) u96 96),Z1153,Z1153⟩,⟨(R u120 Z2062 120),(R Z6835 u46 46),(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3062⟩,⟨⟨Z541,(R Z4670 u112 112),Z541,Z541⟩,⟨(R u91 Z1390 91),Z5966,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2328,Z7080,Z2328,Z2328⟩,Z3359⟩,⟨⟨Z722,Z4978,Z722,Z722⟩,⟨(R u91 Z1597 91),Z6286,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u53 Z2722 53),(R Z7358 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3611⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z3986 u78 78) u90 90),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u53 Z1032 53),(R Z5362 u90 90),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1937,(R (R Z6679 u47 47) u111 111),Z1937,Z1937⟩,⟨(R u57 Z2928 57),(R Z7728 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4433 u32 32) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1177,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1177,Z1177⟩,⟨Z2151,(R Z6897 u46 46),Z2151,Z2151⟩,Z3098⟩,⟨⟨(R u68 Z583 68),(R (R Z4793 u78 78) u90 90),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1470,Z6058,Z1470,Z1470⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7141 u46 46),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3428⟩,⟨⟨Z758,(R Z5022 u112 112),Z758,Z758⟩,⟨Z1726,Z6350,Z1726,Z1726⟩,⟨(R u117 Z2743 117),Z7423,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3775,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,(R Z5165 u112 112),Z864,Z864⟩,⟨Z1805,Z6454,Z1805,Z1805⟩,⟨(R u117 Z2785 117),(R Z7475 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4076,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1098,(R Z5417 u90 90),Z1098,Z1098⟩,⟨Z1973,(R (R Z6745 u47 47) u111 111),Z1973,Z1973⟩,⟨(R u57 Z2949 57),Z7803,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z436,(R (R Z4465 u32 32) u96 96),Z436,Z436⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5671 u106 106),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2240 u111 111),Z6996,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u128 Z3200 128)⟩,⟨⟨(R Z646 u78 78),(R Z4848 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1507,(R Z6153 u46 46),Z1507,Z1507⟩,⟨Z2634,(R (R Z7224 u47 47) u111 111),Z2634,Z2634⟩,Z3501⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3837,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u91 Z954 91),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1838 4),Z6538,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2844 117),Z7541,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z280 u78 78),Z4186,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1122,(R (R Z5590 u32 32) u96 96),Z1122,Z1122⟩,⟨Z2026,Z6791,Z2026,Z2026⟩,(R u57 Z3011 57)⟩,⟨⟨Z515,(R Z4566 u106 106),Z515,Z515⟩,⟨(R u91 Z1370 91),(R Z5797 u112 112),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R Z2289 u106 106) u112 112),Z7058,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩,⟨⟨(R Z676 u46 46),(R (R Z4884 u78 78) u112 112),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1553,Z6226,Z1553,Z1553⟩,⟨(R Z2691 u56 56),(R (R Z7290 u47 47) u111 111),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3582⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3877,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1002 68),(R Z5335 u90 90),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1900 117),(R Z6638 u46 46),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 Z2904 120),(R Z7648 u46 46),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u4 Z339 4),Z4380,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1160,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1160,Z1160⟩,⟨(R Z2078 u112 112),(R Z6844 u46 46),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u4 Z554 4),Z4702,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1394,Z5986,Z1394,Z1394⟩,⟨(R Z2344 u111 111),(R Z7091 u46 46),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3376⟩,⟨⟨Z734,(R (R Z4982 u32 32) u96 96),Z734,Z734⟩,⟨(R u1 Z1663 1),Z6306,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2727 53),(R Z7373 u46 46),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3637⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1053 117),(R (R Z5376 u90 90) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1948 u46 46),(R Z6694 u46 46),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2933 121),(R (R Z7738 u47 47) u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4438 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1181,(R (R Z5630 u32 32) u96 96),Z1181,Z1181⟩,⟨Z2160,(R (R Z6914 u47 47) u111 111),Z2160,Z2160⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z590 68),(R Z4825 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1474,Z6082,Z1474,Z1474⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7155 u47 47) u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3451⟩,⟨⟨Z773,(R Z5079 u90 90),Z773,Z773⟩,⟨Z1738,Z6366,Z1738,Z1738⟩,⟨(R u117 Z2748 117),(R (R Z7431 u47 47) u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3735,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z805 u78 78) u96 96),(R (R Z5115 u32 32) u96 96),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R Z1762 u106 106),(R Z6386 u46 46),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2758 53),Z7444,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4016 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1064 117),(R Z5388 u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1957,(R Z6727 u46 46),Z1957,Z1957⟩,⟨(R u121 Z2938 121),(R (R Z7751 u47 47) u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R (R Z5636 u32 32) u96 96) u112 112),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R Z2210 u47 47),Z6940,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z603,(R (R (R Z4830 u32 32) u78 78) u96 96),Z603,Z603⟩,⟨Z1485,Z6106,Z1485,Z1485⟩,⟨Z2573,(R (R (R Z7167 u46 46) u47 47) u111 111),Z2573,Z2573⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3786,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z890,(R (R Z5201 u90 90) u112 112),Z890,Z890⟩,⟨Z1816,(R Z6478 u46 46),Z1816,Z1816⟩,⟨(R u53 Z2817 53),(R (R Z7486 u47 47) u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z248,Z4112,Z248,Z248⟩,⟨Z1105,(R (R Z5513 u32 32) u96 96),Z1105,Z1105⟩,⟨Z1984,Z6769,Z1984,Z1984⟩,⟨(R u57 Z2954 57),(R (R Z7824 u47 47) u111 111),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z459,Z4494,Z459,Z459⟩,⟨Z1291,(R (R Z5754 u106 106) u112 112),Z1291,Z1291⟩,⟨Z2247,(R (R Z7013 u47 47) u111 111),Z2247,Z2247⟩,(R Z3233 u64 64)⟩,⟨⟨Z653,(R Z4854 u78 78),Z653,Z653⟩,⟨Z1518,Z6174,Z1518,Z1518⟩,⟨Z2649,Z7248,Z2649,Z2649⟩,Z3530⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3859,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z973 4),(R Z5261 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1857 68),(R (R Z6558 u47 47) u111 111),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u128 (R u120 Z2890 120) 128),(R (R Z7575 u47 47) u111 111),(R u128 (R u120 Z2890 120) 128),(R u128 (R u120 Z2890 120) 128)⟩⟩,⟨⟨Z316,(R (R (R Z4262 u32 32) u90 90) u96 96),Z316,Z316⟩,⟨Z1127,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1127,Z1127⟩,⟨Z2032,Z6801,Z2032,Z2032⟩,(R u121 Z3036 121)⟩,⟨⟨(R u91 Z525 91),(R Z4596 u112 112),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u91 Z1377 91),Z5815,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R Z2294 u106 106) u112 112),Z7071,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,Z3337⟩,⟨⟨Z708,(R Z4895 u78 78),Z708,Z708⟩,⟨(R (R Z1574 u27 27) u32 32),Z6254,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R u120 Z2699 120),(R (R Z7304 u47 47) u111 111),(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3882,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1012 68),(R (R (R Z5344 u32 32) u90 90) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1911 117),(R (R Z6662 u47 47) u111 111),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2917 57),(R (R (R Z7682 u46 46) u47 47) u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4426 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1167,(R (R Z5617 u32 32) u96 96),Z1167,Z1167⟩,⟨(R u121 Z2121 121),(R Z6859 u46 46),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u128 Z3089 128)⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z6014 u46 46),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),Z7128,(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,Z3413⟩,⟨⟨Z748,(R (R Z4988 u32 32) u96 96),Z748,Z748⟩,⟨(R u65 Z1700 65),Z6326,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2735 53),(R (R Z7395 u47 47) u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3741,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z5120 u32 32) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1782,Z6406,Z1782,Z1782⟩,⟨(R u53 Z2762 53),(R Z7449 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4039 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1070,(R (R Z5397 u90 90) u112 112),Z1070,Z1070⟩,⟨Z1965,Z6734,Z1965,Z1965⟩,⟨(R u121 Z2942 121),(R Z7759 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4450 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u120 Z1218 120),(R (R Z5644 u32 32) u96 96),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2219,(R (R Z6968 u47 47) u111 111),Z2219,Z2219⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z637,(R (R (R Z4835 u32 32) u78 78) u96 96),Z637,Z637⟩,⟨Z1496,Z6126,Z1496,Z1496⟩,⟨Z2585,Z7191,Z2585,Z2585⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3800,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z914 u90 90),Z5232,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u4 Z1827 4),Z6502,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2821 53),Z7507,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z254,(R (R Z4139 u32 32) u96 96),Z254,Z254⟩,⟨Z1113,(R (R Z5519 u32 32) u96 96),Z1113,Z1113⟩,⟨Z2007,Z6781,Z2007,Z2007⟩,⟨(R u121 Z2974 121),(R (R (R Z7837 u46 46) u47 47) u111 111),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z466,Z4524,Z466,Z466⟩,⟨Z1305,(R (R Z5769 u106 106) u112 112),Z1305,Z1305⟩,⟨Z2259,(R (R Z7034 u47 47) u111 111),Z2259,Z2259⟩,(R u128 Z3244 128)⟩,⟨⟨Z658,(R (R Z4863 u78 78) u106 106),Z658,Z658⟩,⟨Z1535,Z6194,Z1535,Z1535⟩,⟨Z2661,(R Z7261 u46 46),Z2661,Z2661⟩,Z3546⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3863,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z982 4),Z5283,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1863 68),Z6602,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u120 Z2897 120),Z7588,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z328,(R Z4290 u90 90),Z328,Z328⟩,⟨Z1135,(R (R Z5603 u32 32) u96 96),Z1135,Z1135⟩,⟨(R Z2053 u56 56),(R Z6825 u46 46),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z532,Z4612,Z532,Z532⟩,⟨(R u91 Z1386 91),(R Z5851 u112 112),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R Z2319 u46 46) u47 47),Z7077,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3353⟩,⟨⟨Z716,(R (R Z4924 u32 32) u96 96),Z716,Z716⟩,⟨Z1593,(R Z6278 u46 46),Z1593,Z1593⟩,⟨(R u120 Z2710 120),(R Z7349 u46 46),(R u120 Z2710 120),(R u120 Z2710 120)⟩,Z3599⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3886,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1018,(R (R (R Z5350 u32 32) u90 90) u96 96),Z1018,Z1018⟩,⟨Z1919,(R Z6674 u46 46),Z1919,Z1919⟩,⟨(R u57 Z2922 57),(R (R Z7694 u47 47) u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1174,(R (R Z5622 u32 32) u96 96),Z1174,Z1174⟩,⟨(R u121 Z2128 121),(R (R Z6875 u47 47) u111 111),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u128 Z3095 128)⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1446 u90 90) u96 96),Z6042,(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨Z2472,(R Z7133 u46 46),Z2472,Z2472⟩,Z3422⟩,⟨⟨(R Z755 u111 111),(R (R Z5014 u106 106) u112 112),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1718,(R (R Z6338 u47 47) u111 111),Z1718,Z1718⟩,⟨(R u117 Z2740 117),(R (R Z7408 u47 47) u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3760,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z843 65),(R (R Z5126 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1797,(R Z6434 u46 46),Z1797,Z1797⟩,⟨(R u120 (R u117 Z2782 117) 120),(R (R Z7458 u47 47) u111 111),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4070 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1090,(R Z5405 u90 90),Z1090,Z1090⟩,⟨Z1970,Z6740,Z1970,Z1970⟩,⟨Z2946,(R (R Z7788 u47 47) u111 111),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4461 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,(R (R Z5651 u32 32) u96 96),Z1235,Z1235⟩,⟨(R Z2237 u111 111),Z6982,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u128 Z3197 128)⟩,⟨⟨Z641,(R Z4843 u78 78),Z641,Z641⟩,⟨Z1500,Z6146,Z1500,Z1500⟩,⟨Z2611,(R (R Z7199 u47 47) u111 111),Z2611,Z2611⟩,Z3495⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3830,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z938 u27 27),(R (R (R Z5237 u32 32) u96 96) u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1834 4),(R Z6518 u46 46),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7520,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R Z276 u78 78),Z4167,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1117,Z5574,Z1117,Z1117⟩,⟨Z2022,Z6788,Z2022,Z2022⟩,(R u57 Z3001 57)⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z4536,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1314,(R Z5787 u106 106),Z1314,Z1314⟩,⟨Z2268,(R Z7049 u46 46),Z2268,Z2268⟩,(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨Z666,(R Z4875 u78 78),Z666,Z666⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z6218 u46 46),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2669,(R (R Z7280 u47 47) u111 111),Z2669,Z2669⟩,Z3563⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3874,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u4 Z989 4),Z5311,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1874 53),Z6622,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 Z2901 120),Z7641,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z333,(R Z4306 u90 90),Z333,Z333⟩,⟨Z1155,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1155,Z1155⟩,⟨(R u120 Z2066 120),Z6839,(R u120 Z2066 120),(R u120 Z2066 120)⟩,Z3072⟩,⟨⟨Z546,Z4674,Z546,Z546⟩,⟨(R u91 Z1391 91),Z5970,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2330,Z7083,Z2330,Z2330⟩,Z3372⟩,⟨⟨(R Z729 u47 47),(R (R Z4979 u32 32) u96 96),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R u91 Z1598 91),Z6294,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u53 Z2724 53),(R (R Z7359 u47 47) u111 111),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z3987 u78 78) u90 90),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u53 Z1038 53),(R Z5372 u90 90),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1945 u46 46),Z6682,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2929 57),Z7733,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4434 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1178,(R (R Z5626 u32 32) u96 96),Z1178,Z1178⟩,⟨(R Z2157 u46 46),(R (R Z6898 u47 47) u111 111),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3102⟩,⟨⟨(R u68 Z586 68),(R (R Z4794 u78 78) u90 90),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1471,Z6062,Z1471,Z1471⟩,⟨Z2507,Z7147,Z2507,Z2507⟩,Z3430⟩,⟨⟨Z760,Z5026,Z760,Z760⟩,⟨Z1729,Z6354,Z1729,Z1729⟩,⟨(R u117 Z2744 117),Z7424,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3776,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z879,(R Z5176 u112 112),Z879,Z879⟩,⟨Z1808,Z6462,Z1808,Z1808⟩,⟨(R u117 Z2786 117),(R (R Z7476 u47 47) u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4080,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1101,(R (R Z5509 u32 32) u96 96),Z1101,Z1101⟩,⟨Z1974,Z6746,Z1974,Z1974⟩,⟨(R u57 Z2950 57),(R (R Z7805 u47 47) u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z440,(R (R Z4466 u32 32) u96 96),Z440,Z440⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5691 u112 112),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2241 u111 111),(R Z6997 u46 46),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3203⟩,⟨⟨(R Z647 u78 78),(R (R Z4849 u78 78) u106 106),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1508,(R Z6154 u46 46),Z1508,Z1508⟩,⟨Z2635,(R (R Z7235 u47 47) u111 111),Z2635,Z2635⟩,Z3503⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3840,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u91 Z958 91),(R (R Z5242 u32 32) u96 96),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1848 68),Z6546,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2845 117),(R Z7542 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z281,(R (R Z4202 u32 32) u96 96),Z281,Z281⟩,⟨Z1123,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1123,Z1123⟩,⟨(R Z2027 u111 111),Z6794,(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u57 Z3013 57)⟩,⟨⟨(R Z517 u27 27),(R Z4567 u106 106),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1372 91),(R Z5800 u112 112),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2290 u106 106) u112 112),Z7059,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,Z3317⟩,⟨⟨(R Z677 u46 46),(R (R Z4887 u78 78) u112 112),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1567,Z6234,Z1567,Z1567⟩,⟨(R Z2692 u56 56),Z7297,(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3583⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3878,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1004 68),(R (R (R Z5340 u32 32) u90 90) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1903 117),(R (R Z6642 u47 47) u111 111),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u128 (R u120 Z2905 120) 128),(R (R Z7649 u47 47) u111 111),(R u128 (R u120 Z2905 120) 128),(R u128 (R u120 Z2905 120) 128)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4421 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1161,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1161,Z1161⟩,⟨Z2083,(R (R Z6845 u47 47) u111 111),Z2083,Z2083⟩,(R u128 Z3083 128)⟩,⟨⟨(R u4 Z555 4),Z4722,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1409,Z5990,Z1409,Z1409⟩,⟨(R Z2345 u111 111),Z7108,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3378⟩,⟨⟨Z737,(R (R Z4983 u32 32) u96 96),Z737,Z737⟩,⟨(R u65 Z1689 65),Z6310,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2728 53),(R Z7384 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3639⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z3999 u32 32) u78 78) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1056 117),(R (R Z5379 u90 90) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1949 u46 46),(R (R Z6702 u47 47) u111 111),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2934 121),Z7739,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4439 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1182,(R (R Z5631 u32 32) u96 96),Z1182,Z1182⟩,⟨(R Z2161 u46 46),(R Z6928 u46 46),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1475,(R Z6086 u46 46),Z1475,Z1475⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7159 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3456⟩,⟨⟨(R Z779 u32 32),(R (R Z5081 u90 90) u112 112),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1744,Z6370,Z1744,Z1744⟩,⟨(R u117 Z2749 117),Z7434,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3737,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z5117 u32 32) u96 96) u106 106),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R Z1763 u106 106),(R (R Z6390 u47 47) u111 111),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2759 53),Z7445,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4024 u78 78) u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1065 117),(R Z5389 u90 90),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1959,(R (R Z6728 u47 47) u111 111),Z1959,Z1959⟩,⟨(R u121 Z2939 121),Z7754,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4445 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1209,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1209,Z1209⟩,⟨(R Z2212 u47 47),(R Z6942 u46 46),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3158⟩,⟨⟨Z609,(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112),Z609,Z609⟩,⟨Z1487,Z6110,Z1487,Z1487⟩,⟨Z2576,(R Z7168 u46 46),Z2576,Z2576⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3787,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z897,(R Z5205 u90 90),Z897,Z897⟩,⟨Z1817,(R (R Z6482 u47 47) u111 111),Z1817,Z1817⟩,⟨(R u53 Z2818 53),Z7501,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z249,(R Z4126 u90 90),Z249,Z249⟩,⟨Z1107,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1107,Z1107⟩,⟨(R Z2001 u47 47),Z6774,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2955 57),(R (R (R Z7827 u46 46) u47 47) u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z461,Z4510,Z461,Z461⟩,⟨Z1299,(R Z5760 u106 106),Z1299,Z1299⟩,⟨Z2248,(R (R Z7024 u47 47) u111 111),Z2248,Z2248⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z654,(R Z4856 u78 78),Z654,Z654⟩,⟨Z1519,Z6178,Z1519,Z1519⟩,⟨Z2658,Z7252,Z2658,Z2658⟩,Z3531⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3860,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z976 4),Z5266,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1859 68),Z6562,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u128 (R u120 Z2893 120) 128),Z7576,(R u128 (R u120 Z2893 120) 128),(R u128 (R u120 Z2893 120) 128)⟩⟩,⟨⟨Z317,(R (R (R Z4263 u32 32) u90 90) u96 96),Z317,Z317⟩,⟨Z1128,(R (R Z5599 u32 32) u96 96),Z1128,Z1128⟩,⟨Z2041,(R Z6802 u46 46),Z2041,Z2041⟩,(R u121 Z3037 121)⟩,⟨⟨Z526,Z4598,Z526,Z526⟩,⟨(R u91 Z1378 91),(R Z5821 u112 112),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2295,Z7072,Z2295,Z2295⟩,Z3341⟩,⟨⟨Z710,(R Z4896 u78 78),Z710,Z710⟩,⟨(R u91 Z1590 91),Z6262,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u120 Z2703 120),Z7333,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3883,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1013 68),(R (R (R (R Z5345 u32 32) u90 90) u96 96) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1913 117),(R (R Z6664 u47 47) u111 111),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2918 57),Z7689,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4427 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1169,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1169,Z1169⟩,⟨(R u121 Z2123 121),(R Z6870 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u128 Z3090 128)⟩,⟨⟨(R u4 Z564 4),(R (R Z4758 u78 78) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1420 u32 32),(R Z6016 u46 46),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),Z7129,(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,Z3415⟩,⟨⟨Z752,(R (R Z4989 u32 32) u96 96),Z752,Z752⟩,⟨(R u65 Z1703 65),Z6330,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2736 53),Z7400,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3756,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z814 1),(R (R Z5121 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1790,Z6418,Z1790,Z1790⟩,⟨(R u53 Z2763 53),(R (R Z7450 u47 47) u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4042 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1076,(R (R Z5398 u90 90) u112 112),Z1076,Z1076⟩,⟨Z1966,Z6736,Z1966,Z1966⟩,⟨(R u121 Z2943 121),(R (R Z7760 u47 47) u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4457 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u120 Z1221 120),(R (R Z5645 u32 32) u96 96),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2223,Z6972,Z2223,Z2223⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z638,(R (R (R Z4836 u32 32) u78 78) u96 96),Z638,Z638⟩,⟨Z1497,Z6130,Z1497,Z1497⟩,⟨Z2607,Z7192,Z2607,Z2607⟩,Z3489⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3801,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z915 u90 90),Z5234,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u4 Z1828 4),Z6506,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2822 53),Z7510,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z264,Z4142,Z264,Z264⟩,⟨Z1114,(R (R Z5520 u32 32) u96 96),Z1114,Z1114⟩,⟨Z2010,Z6783,Z2010,Z2010⟩,⟨(R u121 Z2977 121),(R (R (R Z7843 u46 46) u47 47) u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4528 u112 112),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1310,(R (R Z5773 u106 106) u112 112),Z1310,Z1310⟩,⟨Z2261,Z7038,Z2261,Z2261⟩,(R u128 Z3246 128)⟩,⟨⟨Z660,(R (R Z4867 u78 78) u106 106),Z660,Z660⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z6206,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2665,(R (R Z7262 u47 47) u111 111),Z2665,Z2665⟩,Z3547⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3866,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z984 4),(R Z5285 u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1864 68),Z6606,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 Z2898 120),(R (R Z7594 u47 47) u111 111),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z329,(R Z4291 u90 90),Z329,Z329⟩,⟨Z1137,(R (R Z5605 u32 32) u96 96),Z1137,Z1137⟩,⟨(R Z2056 u56 56),(R (R Z6826 u47 47) u111 111),(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u91 Z535 91),Z4627,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1388 91),Z5866,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2320 u46 46),(R Z7078 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3355⟩,⟨⟨Z717,(R (R (R Z4939 u32 32) u90 90) u96 96),Z717,Z717⟩,⟨Z1595,(R (R Z6282 u47 47) u111 111),Z1595,Z1595⟩,⟨Z2716,Z7353,Z2716,Z2716⟩,Z3601⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z3922 u32 32) u96 96),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1023,(R (R (R Z5351 u32 32) u90 90) u96 96),Z1023,Z1023⟩,⟨Z1924,(R (R Z6677 u47 47) u111 111),Z1924,Z1924⟩,⟨(R u57 Z2926 57),(R (R Z7720 u47 47) u111 111),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1175,(R (R Z5623 u32 32) u96 96),Z1175,Z1175⟩,⟨(R Z2131 u106 106),(R (R (R Z6878 u46 46) u47 47) u111 111),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u128 Z3096 128)⟩,⟨⟨(R u68 Z580 68),(R (R (R (R Z4786 u32 32) u78 78) u90 90) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1447,Z6046,Z1447,Z1447⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z7134 u47 47) u111 111),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3425⟩,⟨⟨(R Z756 u111 111),(R Z5018 u106 106),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1723,(R (R Z6340 u47 47) u111 111),Z1723,Z1723⟩,⟨(R u117 Z2741 117),Z7413,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),(R Z5158 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1802,Z6442,Z1802,Z1802⟩,⟨(R u120 (R u117 Z2783 117) 120),(R (R Z7465 u47 47) u111 111),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4071 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1093,(R Z5409 u90 90),Z1093,Z1093⟩,⟨Z1971,Z6743,Z1971,Z1971⟩,⟨(R u57 Z2947 57),(R (R (R Z7791 u46 46) u47 47) u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4462 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),(R (R Z5652 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2238 u111 111),(R (R Z6989 u47 47) u111 111),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u128 Z3198 128)⟩,⟨⟨Z644,(R Z4844 u78 78),Z644,Z644⟩,⟨Z1505,Z6149,Z1505,Z1505⟩,⟨Z2613,(R (R Z7212 u47 47) u111 111),Z2613,Z2613⟩,Z3496⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3833,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z941 u27 27),(R (R Z5238 u32 32) u96 96),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1836 4),(R (R Z6522 u47 47) u111 111),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7522,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z277,Z4170,Z277,Z277⟩,⟨Z1119,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1119,Z1119⟩,⟨(R Z2024 u111 111),(R Z6789 u46 46),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u57 Z3002 57)⟩,⟨⟨Z493,Z4550,Z493,Z493⟩,⟨(R u91 Z1368 91),(R Z5788 u106 106),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2276,(R (R Z7050 u47 47) u111 111),Z2276,Z2276⟩,(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨Z669,(R Z4882 u78 78),Z669,Z669⟩,⟨(R (R Z1551 u78 78) u90 90),(R (R Z6222 u47 47) u111 111),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨Z2670,(R (R Z7284 u47 47) u111 111),Z2670,Z2670⟩,Z3566⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3875,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u4 Z990 4),(R (R (R Z5327 u32 32) u90 90) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1879 53),Z6630,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u128 (R u120 Z2902 120) 128),Z7643,(R u128 (R u120 Z2902 120) 128),(R u128 (R u120 Z2902 120) 128)⟩⟩,⟨⟨Z334,(R Z4310 u90 90),Z334,Z334⟩,⟨Z1157,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1157,Z1157⟩,⟨(R u120 Z2068 120),Z6840,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u4 Z548 4),Z4682,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1392 91),Z5974,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2339,Z7085,Z2339,Z2339⟩,Z3373⟩,⟨⟨Z732,(R (R Z4980 u32 32) u96 96),Z732,Z732⟩,⟨Z1599,Z6298,Z1599,Z1599⟩,⟨(R u53 Z2725 53),(R Z7366 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z3988 u78 78) u90 90),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u53 Z1041 53),(R (R Z5373 u90 90) u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1946 u46 46),(R (R (R Z6690 u46 46) u47 47) u111 111),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2930 121),Z7735,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4436 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1179,(R (R Z5627 u32 32) u96 96),Z1179,Z1179⟩,⟨(R Z2158 u46 46),Z6899,(R Z2158 u46 46),(R Z2158 u46 46)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z587 68),(R (R Z4796 u78 78) u90 90),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1472,Z6074,Z1472,Z1472⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7148 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3441⟩,⟨⟨Z762,Z5035,Z762,Z762⟩,⟨Z1734,Z6358,Z1734,Z1734⟩,⟨(R u117 Z2745 117),Z7428,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3778,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,Z5184,Z882,Z882⟩,⟨Z1813,Z6466,Z1813,Z1813⟩,⟨(R u117 Z2787 117),(R Z7479 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z225,Z4088,Z225,Z225⟩,⟨Z1102,(R (R Z5510 u32 32) u96 96),Z1102,Z1102⟩,⟨Z1975,(R Z6760 u46 46),Z1975,Z1975⟩,⟨(R u57 Z2951 57),Z7806,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z446,(R (R Z4467 u32 32) u96 96),Z446,Z446⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5710 u106 106) u112 112),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2242,(R (R Z6998 u47 47) u111 111),Z2242,Z2242⟩,Z3209⟩,⟨⟨(R Z648 u78 78),(R Z4850 u78 78),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1509,(R (R Z6158 u47 47) u111 111),Z1509,Z1509⟩,⟨Z2639,Z7238,Z2639,Z2639⟩,Z3505⟩⟩,⟨⟨⟨Z88,Z3841,Z88,Z88⟩,⟨(R u91 Z961 91),(R (R Z5244 u32 32) u96 96),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1851 68),Z6549,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2846 117),(R Z7562 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z301,Z4212,Z301,Z301⟩,⟨Z1124,(R (R Z5595 u32 32) u96 96),Z1124,Z1124⟩,⟨(R Z2028 u111 111),Z6795,(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u121 Z3027 121)⟩,⟨⟨(R Z518 u27 27),(R Z4580 u106 106),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u91 Z1373 91),Z5804,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z7064 u46 46),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,Z3321⟩,⟨⟨Z705,(R (R Z4888 u78 78) u112 112),Z705,Z705⟩,⟨Z1568,Z6238,Z1568,Z1568⟩,⟨(R u120 Z2693 120),Z7298,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3585⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3879,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1006 68),(R (R (R Z5341 u32 32) u90 90) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1905 117),Z6646,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 Z2908 120),(R (R Z7657 u47 47) u111 111),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4422 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1163,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1163,Z1163⟩,⟨(R u57 Z2086 57),Z6846,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u128 Z3084 128)⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4738 u32 32) u78 78) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1410,Z6002,Z1410,Z1410⟩,⟨Z2346,Z7118,Z2346,Z2346⟩,Z3382⟩,⟨⟨Z739,(R (R (R Z4984 u32 32) u96 96) u112 112),Z739,Z739⟩,⟨(R u65 Z1692 65),Z6312,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2729 53),(R (R Z7385 u47 47) u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1058 117),(R (R Z5381 u90 90) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1950 u46 46),Z6716,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2935 121),Z7743,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4440 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1203 u32 32),(R (R (R Z5632 u32 32) u96 96) u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2162 u46 46),(R (R Z6929 u47 47) u111 111),(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z595,(R (R (R Z4827 u32 32) u78 78) u96 96),Z595,Z595⟩,⟨Z1476,(R (R Z6090 u47 47) u111 111),Z1476,Z1476⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7160 u47 47) u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3462⟩,⟨⟨Z780,(R Z5087 u90 90),Z780,Z780⟩,⟨Z1750,Z6374,Z1750,Z1750⟩,⟨(R u117 Z2750 117),Z7439,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3726⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26311 ok26311)
