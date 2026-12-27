import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s35083 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490125) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 1135033558256893980) (lf 12013854883) (lf 12013854883)) (node (lf 68723570860077) (lf 1144039658134208602) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101272225) (lf 6936651389728249266190) (lf 15101272225) (lf 15101272225))) (node (node (lf 1646761) (lf 3408255) (lf 1646761) (lf 1646761)) (node (lf 12550774955) (lf 6641611587432091074604) (lf 12550774955) (lf 12550774955)) (node (lf 98531217821732469624815622) (lf 1022413882368851988) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693645) (lf 7969786154746709934100) (lf 7315693645) (lf 7315693645))) (node (node (lf 14026940557) (lf 1026920779659116598) (lf 14026940557) (lf 14026940557)) (node (lf 132503030849709) (lf 139650057355316) (lf 132503030849709) (lf 132503030849709)) (node (lf 14027448523) (lf 1130506871569350692) (lf 14027448523) (lf 14027448523)) (node (lf 1040507) (lf 7674674281662374150170) (lf 1040507) (lf 1040507))) (node (node (lf 14563942553) (lf 1144046255808168048) (lf 14563942553) (lf 14563942553)) (node (lf 93696104730988573316399126) (lf 13825163342) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564384979) (lf 5682236762817187397644) (lf 14564384979) (lf 14564384979)) (lf 3522845))) (node (node (node (lf 1204359) (lf 3277145) (lf 1204359) (lf 1204359)) (node (lf 8412490009117514285188) (lf 12080021534) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564735) (lf 1022395190134030348) (lf 1564735) (lf 1564735)) (node (lf 107598678076771388835266596) (lf 6789122473134578204686) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1155085) (lf 1089564) (lf 1155085) (lf 1155085)) (node (lf 90673421238057828838834188) (lf 123156845821996) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5973286981) (lf 1022408384944848918) (lf 5973286981) (lf 5973286981)) (node (lf 7584194609) (lf 7010456384819777716246) (lf 7584194609) (lf 7584194609))) (node (node (lf 14161207443) (lf 13825531982) (lf 14161207443) (lf 14161207443)) (node (lf 3691405347) (lf 12214550582) (lf 3691405347) (lf 3691405347)) (node (lf 101553310987325458780586000) (lf 1022425978204897318) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523817073) (lf 6494001599448057430048) (lf 8523817073) (lf 8523817073))) (node (node (lf 18143888236557) (lf 1116987273641295900) (lf 18143888236557) (lf 18143888236557)) (node (lf 31339772813353) (lf 15301640282) (lf 31339772813353) (lf 31339772813353)) (node (lf 12691900403601495359512) (lf 5903633720499123699724) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3227943))) (node (node (node (lf 1351813) (lf 3539301) (lf 1351813) (lf 1351813)) (node (lf 127005875364007) (lf 737310) (lf 127005875364007) (lf 127005875364007)) (node (lf 105015844192430) (lf 1130512367516958732) (lf 105015844192430) (lf 105015844192430)) (node (lf 16712081637) (lf 7969849201842958352398) (lf 16712081637) (lf 16712081637))) (node (node (lf 1171471) (lf 139646903238686) (lf 1171471) (lf 1171471)) (node (lf 846773498580074636) (lf 6715425586424339398702) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6107521091) (lf 792718203456716826) (lf 6107521091) (lf 6107521091)) (node (lf 2056419) (lf 7305658333195195957270) (lf 2056419) (lf 2056419))) (node (node (lf 1237015) (lf 16107217008) (lf 1237015) (lf 1237015)) (node (lf 33538930286613) (lf 123157785346106) (lf 33538930286613) (lf 33538930286613)) (node (lf 8265082710607389065360) (lf 1022421581366280248) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3514795) (lf 7231970441589584003104) (lf 3514795) (lf 3514795))) (node (node (lf 34636831121431) (lf 1008908577555300380) (lf 34636831121431) (lf 34636831121431)) (node (lf 1116994424628740264) (lf 139653278580836) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 136904298930329) (lf 6936696424625011425292) (lf 136904298930329) (lf 136904298930329)) (lf 3391797))) (node (node (node (lf 598057) (lf 3424627) (lf 598057) (lf 598057)) (node (lf 1384615) (lf 1135020364117164062) (lf 1384615) (lf 1384615)) (node (lf 55530505183301) (lf 1130504671069667342) (lf 55530505183301) (lf 55530505183301)) (node (lf 909355) (lf 7969687075554907602964) (lf 909355) (lf 909355))) (node (node (lf 1140973581) (lf 1008901983103090734) (lf 1140973581) (lf 1140973581)) (node (lf 96218744414351) (lf 136351119769646) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027432139) (lf 1022418281220735008) (lf 14027432139) (lf 14027432139)) (node (lf 8121147447) (lf 7231844337501482516506) (lf 8121147447) (lf 8121147447))) (node (node (lf 3825410071) (lf 1008919575289135182) (lf 3825410071) (lf 3825410071)) (node (lf 103915996881045) (lf 1144016568389943354) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564352197) (lf 1130517868430622782) (lf 14564352197) (lf 14564352197)) (node (lf 3260687) (lf 6936768496512700645414) (lf 3260687) (lf 3260687))) (node (node (lf 10625473221738958618640) (lf 17046683676) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 103916399648923) (lf 9298122895628379537484) (lf 103916399648923) (lf 103916399648923)) (node (lf 139653010866382) (lf 7674692288364302270476) (lf 139653010866382) (lf 139653010866382)) (lf 3506491)))) (node (node (node (node (lf 548871) (lf 3490127) (lf 548871) (lf 548871)) (node (lf 55528357437477) (lf 810742494416699422) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723570810909) (lf 9298240000213807661152) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101206689) (lf 7674521152677973508110) (lf 15101206689) (lf 15101206689))) (node (node (lf 1812045835) (lf 3539327) (lf 1812045835) (lf 1812045835)) (node (lf 11745452171) (lf 7896017206044386557996) (lf 11745452171) (lf 11745452171)) (node (lf 127007486173379) (lf 1130507970007253012) (lf 127007486173379) (lf 127007486173379)) (node (lf 7315497005) (lf 7969822183543728963604) (lf 7315497005) (lf 7315497005))) (node (node (lf 7674638256168252850316) (lf 1144014369970962486) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 132503030833297) (lf 1135006070466101300) (lf 132503030833297) (lf 132503030833297)) (node (lf 14027448463) (lf 1130512369127571492) (lf 14027448463) (lf 14027448463)) (node (lf 2089211) (lf 7674692296060883664922) (lf 2089211) (lf 2089211))) (node (node (lf 32437673631771) (lf 102258473943068) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015777091751) (lf 136353267253326) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441649815) (lf 5682263784414951669772) (lf 119311441649815) (lf 119311441649815)) (lf 3522847))) (node (node (node (lf 1335435) (lf 3391835) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 963870381587218462) (lf 1368103) (lf 1368103)) (node (lf 34638576082975) (lf 1022401787203895308) (lf 34638576082975) (lf 34638576082975)) (node (lf 13208400242012121219142) (lf 7305631307199385174030) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 80999653353768227677749252) (lf 138547525812252) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 136350985551916) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564270279) (lf 1022420479572934678) (lf 14564270279) (lf 14564270279)) (node (lf 16174940336) (lf 7969687076654419230742) (lf 16174940336) (lf 16174940336))) (node (node (lf 1220629) (lf 1089626) (lf 1220629) (lf 1220629)) (node (lf 12282405043) (lf 131953610063926) (lf 12282405043) (lf 12282405043)) (node (lf 101553901350691461164236816) (lf 1022435873809694758) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8389599329) (lf 7969741125347505913888) (lf 8389599329) (lf 8389599329))) (node (node (lf 33537051025421) (lf 1135002771930857500) (lf 33537051025421) (lf 33537051025421)) (node (lf 11511025036863824265240) (lf 16912449626) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14564384969) (lf 6125012663782550487052) (lf 14564384969) (lf 14564384969)) (lf 3440941))) (node (node (node (lf 188423) (lf 3457383) (lf 188423) (lf 188423)) (node (lf 8486322024707362447494) (lf 16107044894) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 139650796011694) (lf 1130522263121756172) (lf 139650796011694) (lf 139650796011694)) (node (lf 16711983273) (lf 6789077440436839301140) (lf 16711983273) (lf 16711983273))) (node (node (lf 81605370651179753903570950) (lf 819749699241558060) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 26941189316623) (lf 7527091332868290822190) (lf 26941189316623) (lf 26941189316623)) (node (lf 13758980235) (lf 1130506870898262042) (lf 13758980235) (lf 13758980235)) (node (lf 1859763) (lf 7969786155846221561878) (lf 1859763) (lf 1859763))) (node (node (lf 84023517438318590189256710) (lf 16644104312) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93091568025198314593337364) (lf 136351925076026) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8855446076609772716176) (lf 1130517868027969592) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3211529) (lf 7305766425083811184672) (lf 3211529) (lf 3211529))) (node (node (lf 34636696870927) (lf 1135009369000722460) (lf 34636696870927) (lf 34636696870927)) (node (lf 1116994424494424216) (lf 139653412798566) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1558312547386998810) (lf 7674566187574735667212) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3522869))) (node (node (node (lf 1253511) (lf 3449251) (lf 1253511) (lf 1253511)) (node (lf 12416589993) (lf 1135024762163740702) (lf 12416589993) (lf 12416589993)) (node (lf 13758931139) (lf 1022424877082640398) (lf 13758931139) (lf 13758931139)) (node (lf 109412288176133264657432618) (lf 6936696429023057936404) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 2214731789) (lf 12080021509) (lf 2214731789) (lf 2214731789)) (node (lf 792729753094504590) (lf 6863008549512073887796) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14027432133) (lf 1130507970812559392) (lf 14027432133) (lf 14027432133)) (node (lf 7986798679) (lf 6789140494130157486106) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972893717) (lf 1144031962157006934) (lf 5972893717) (lf 5972893717)) (node (lf 846776247694688404) (lf 9298239979323086733370) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1777861) (lf 1130512371275055172) (lf 1777861) (lf 1777861)) (node (lf 3227925) (lf 6936804530807277813808) (lf 3227925) (lf 3227925))) (node (node (lf 10625756950164750401552) (lf 1144026463994478620) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 105015911211163) (lf 8486511192379956658252) (lf 105015911211163) (lf 105015911211163)) (node (lf 139653010866382) (lf 5534689832924518449166) (lf 139653010866382) (lf 139653010866382)) (lf 3547567)))) (node (node (node (node (lf 286739) (lf 3260753) (lf 286739) (lf 286739)) (node (lf 88255274378863047984037892) (lf 1116987273641295902) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139100906021037) (lf 9371981942711529554020) (lf 139100906021037) (lf 139100906021037)) (node (lf 843875) (lf 6936669404126758780942) (lf 843875) (lf 843875))) (node (node (lf 11476770955) (lf 3277185) (lf 11476770955) (lf 11476770955)) (node (lf 1417261) (lf 8264961094718503436332) (lf 1417261) (lf 1417261)) (node (lf 8486430125394151096454) (lf 1022431474555158548) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523735143) (lf 7674701299961603538964) (lf 8523735143) (lf 8523735143))) (node (node (lf 3422724115) (lf 102263641817146) (lf 3422724115) (lf 3422724115)) (node (lf 1080961229026328720) (lf 9372080995515052818484) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 936862535504150670) (lf 1130500274633703462) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 14020088513050675347516) (lf 7674737332057157451802) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 85232590957988797898440714) (lf 131948911771676) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 105015642841239) (lf 123159664394326) (lf 105015642841239) (lf 105015642841239)) (node (lf 972895731106496662) (lf 6493920523659648335884) (lf 972895731106496662) (lf 972895731106496662)) (lf 3277089))) (node (node (node (lf 1597603) (lf 3539291) (lf 1597603) (lf 1597603)) (node (lf 56628540203047) (lf 1008908577555300382) (lf 56628540203047) (lf 56628540203047)) (node (lf 69823216672815) (lf 792710506875322380) (lf 69823216672815) (lf 69823216672815)) (node (lf 127008761233574) (lf 7010510423617259749390) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 112709673787531) (lf 1089566) (lf 112709673787531) (lf 112709673787531)) (node (lf 103915728511141) (lf 9298122878036193493036) (lf 103915728511141) (lf 103915728511141)) (node (lf 14564335817) (lf 1130512368188047382) (lf 14564335817) (lf 14564335817)) (node (lf 958515) (lf 6936696430122569564182) (lf 958515) (lf 958515))) (node (node (lf 10182728842672787832836) (lf 15033171975) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12550856883) (lf 9371864823832450269238) (lf 12550856883) (lf 12550856883)) (node (lf 132506252353743) (lf 1022420481317765168) (lf 132506252353743) (lf 132506252353743)) (node (lf 1729451534465302640) (lf 7305703374689027883040) (lf 1729451534465302640) (lf 1729451534465302640))) (node (node (lf 33537050976269) (lf 1008905279020367900) (lf 33537050976269) (lf 33537050976269)) (node (lf 11511308765289616048152) (lf 131956428636256) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123709622509721) (lf 7010456379322219577356) (lf 123709622509721) (lf 123709622509721)) (lf 3457327))) (node (node (node (lf 1237127) (lf 3457387) (lf 1237127) (lf 1237127)) (node (lf 3288670247) (lf 927853678659469342) (lf 3288670247) (lf 3288670247)) (node (lf 97322144410151951708749891) (lf 1022401787338113038) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1117024664420122792) (lf 5903651739295679725588) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 113811198713999) (lf 963864887317676076) (lf 113811198713999) (lf 113811198713999)) (node (lf 91277957943850287122169870) (lf 112161863598126) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1679437) (lf 1022425977399590938) (lf 1679437) (lf 1679437)) (node (lf 8121131109) (lf 7969849206241004863510) (lf 8121131109) (lf 8121131109))) (node (node (lf 819738705199775878) (lf 17046683653) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101716973740197) (lf 8855355991966666555450) (lf 101716973740197) (lf 101716973740197)) (node (lf 6107586627) (lf 1022425979681292348) (lf 6107586627) (lf 6107586627)) (node (lf 3326217) (lf 7674728328156437577760) (lf 3326217) (lf 3326217))) (node (node (lf 10551816850933027094542) (lf 14362001436) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 94905178124558541550665754) (lf 138555109113976) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2072801) (lf 7969741114352389636108) (lf 2072801) (lf 2072801)) (lf 3227961))) (node (node (node (lf 1253509) (lf 3391869) (lf 1253509) (lf 1253509)) (node (lf 3154485291) (lf 136347495645214) (lf 3154485291) (lf 3154485291)) (node (lf 8412634141899923931268) (lf 1130517865209397262) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2056363) (lf 7674566191972782178324) (lf 2056363) (lf 2056363))) (node (node (lf 5436088337) (lf 1144013270459334708) (lf 5436088337) (lf 5436088337)) (node (lf 62125695688749) (lf 112162266251316) (lf 62125695688749) (lf 62125695688749)) (node (lf 936861435992506508) (lf 1022431475360464928) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8121147449) (lf 7969741122048971030554) (lf 8121147449) (lf 8121147449))) (node (node (lf 10268893333) (lf 1080987063388209157) (lf 10268893333) (lf 10268893333)) (node (lf 34638441930791) (lf 13690945612) (lf 34638441930791) (lf 34638441930791)) (node (lf 118761350267028) (lf 1130522266879852612) (lf 118761350267028) (lf 118761350267028)) (node (lf 3162391) (lf 7674692308155511570480) (lf 3162391) (lf 3162391))) (node (node (lf 15033704592) (lf 123151745499164) (lf 15033704592) (lf 15033704592)) (node (lf 9224227824150619963546) (lf 1135020364117262414) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332287299617) (lf 6936642382528994508814) (lf 53332287299617) (lf 53332287299617)) (lf 3227973)))) (node (node (node (node (lf 1204357) (lf 3490135) (lf 1204357) (lf 1204357)) (node (lf 125906229436579) (lf 963865983540641822) (lf 125906229436579) (lf 125906229436579)) (node (lf 138551150198964) (lf 9372063014101892137072) (lf 138551150198964) (lf 138551150198964)) (node (lf 1859747) (lf 7674539167076483022862) (lf 1859747) (lf 1859747))) (node (node (lf 13624270987) (lf 9059942428) (lf 13624270987) (lf 13624270987)) (node (lf 59926403915789) (lf 112161729380396) (lf 59926403915789) (lf 59926403915789)) (node (lf 4899528773) (lf 1022401787874983958) (lf 4899528773) (lf 4899528773)) (node (lf 8523735087) (lf 6125012669280108625942) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013707411) (lf 13690830853) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 9297996782744185028662) (lf 3691421747) (lf 3691421747)) (node (lf 62127843434573) (lf 1130506871703568422) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114808510) (lf 6789140497428692369440) (lf 17114808510) (lf 17114808510))) (node (node (lf 12483518602) (lf 11543085084) (lf 12483518602) (lf 12483518602)) (node (lf 828762948696850582) (lf 136353804124246) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 66526963769417) (lf 7231790286609372577804) (lf 66526963769417) (lf 66526963769417)) (lf 3260709))) (node (node (node (lf 303109) (lf 3375461) (lf 303109) (lf 303109)) (node (lf 88859811120685952419553286) (lf 1144016568389681182) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 105015911309487) (lf 1130506869958737932) (lf 105015911309487) (lf 105015911309487)) (node (lf 16712081639) (lf 7969786151448175050766) (lf 16712081639) (lf 16712081639))) (node (node (lf 918813498284261508) (lf 117656804573214) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 846773498580123812) (lf 9298167914032467279916) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5302231115) (lf 1022405086678351898) (lf 5302231115) (lf 5302231115)) (node (lf 811091) (lf 7674566193072293806102) (lf 811091) (lf 811091))) (node (node (lf 10268876947) (lf 15301640199) (lf 10268876947) (lf 10268876947)) (node (lf 12550824083) (lf 112162668904506) (lf 12550824083) (lf 12550824083)) (node (lf 132505178579089) (lf 1022431476434206768) (lf 132505178579089) (lf 132505178579089)) (node (lf 3162371) (lf 7010591498306157215776) (lf 3162371) (lf 3162371))) (node (node (lf 18144022454295) (lf 837769590141796380) (lf 18144022454295) (lf 18144022454295)) (node (lf 136901614297241) (lf 126459138850916) (lf 136901614297241) (lf 136901614297241)) (node (lf 16711950553) (lf 6051252709085342334988) (lf 16711950553) (lf 16711950553)) (lf 3244337))) (node (node (node (lf 335889) (lf 3457393) (lf 335889) (lf 335889)) (node (lf 3825606697) (lf 1135019264605519902) (lf 3825606697) (lf 3825606697)) (node (lf 14161600707) (lf 1130493675953225742) (lf 14161600707) (lf 14161600707)) (node (lf 1117024664285675688) (lf 6936669407425293664276) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 7600842263877932630150) (lf 1116987274648551468) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318524510351) (lf 123156980039726) (lf 97318524510351) (lf 97318524510351)) (node (lf 12249124497688531386436) (lf 1022435873004388378) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7852564533) (lf 6493974574551758274586) (lf 7852564533) (lf 7852564533))) (node (node (lf 963870385950048390) (lf 1026932874287022156) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 99517816152213) (lf 9150548933142830039098) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728659) (lf 1022435875286089788) (lf 1728659) (lf 1728659)) (node (lf 3293453) (lf 6936723459416915230756) (lf 3293453) (lf 3293453))) (node (node (lf 18144022470673) (lf 15435874332) (lf 18144022470673) (lf 18144022470673)) (node (lf 105016045559987) (lf 8855365009061525962828) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101255887) (lf 6936804511016068513804) (lf 15101255887) (lf 15101255887)) (lf 3359035))) (node (node (node (lf 1384593) (lf 3506557) (lf 1384593) (lf 1384593)) (node (lf 3959808043) (lf 1117018059967332382) (lf 3959808043) (lf 3959808043)) (node (lf 56630687899719) (lf 1130488178797658132) (lf 56630687899719) (lf 56630687899719)) (node (lf 8389533805) (lf 6789149498030877360148) (lf 8389533805) (lf 8389533805))) (node (node (lf 11879456911) (lf 927841587856785462) (lf 11879456911) (lf 11879456911)) (node (lf 11216124826914795094032) (lf 126455917625396) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12322920481182758551622) (lf 1022408385884373028) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16711884985) (lf 7674638252865355120666) (lf 16711884985) (lf 16711884985))) (node (node (lf 10805780629) (lf 1144039658738401380) (lf 10805780629) (lf 10805780629)) (node (lf 34638307581975) (lf 136353133035596) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106488855) (lf 1130522267014070342) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293463) (lf 7969930289725995352120) (lf 3293463) (lf 3293463))) (node (node (lf 11208532131) (lf 1080987063388209180) (lf 11208532131) (lf 11208532131)) (node (lf 33539064504365) (lf 9298276023513268551766) (lf 33539064504365) (lf 33539064504365)) (node (lf 1843417) (lf 5903633721598635327502) (lf 1843417) (lf 1843417)) (lf 3342663))))) (node (node (node (node (node (lf 286725) (lf 3539277) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 1135043453861691420) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 68723570860061) (lf 1144050653250650202) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101206689) (lf 7010438366023221690382) (lf 15101206689) (lf 15101206689))) (node (node (lf 7379454317793767374980) (lf 3441023) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11611234443) (lf 95669054717996) (lf 11611234443) (lf 11611234443)) (node (lf 98531217821735768226848774) (lf 1022418280415428628) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7315693613) (lf 6936804515414115024916) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879587985) (lf 1035927978913873974) (lf 11879587985) (lf 11879587985)) (node (lf 132503030849705) (lf 9371864822732938641460) (lf 132503030849705) (lf 132503030849705)) (node (lf 114912858300559) (lf 1022421580024102948) (lf 114912858300559) (lf 114912858300559)) (node (lf 1007707) (lf 7010609509406131847194) (lf 1007707) (lf 1007707))) (node (node (lf 14564139161) (lf 1135043454599921784) (lf 14564139161) (lf 14564139161)) (node (lf 105015777091763) (lf 123159127523406) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311441748119) (lf 5903597691702104670220) (lf 119311441748119) (lf 119311441748119)) (lf 3359007))) (node (node (node (lf 1335431) (lf 3293529) (lf 1335431) (lf 1335431)) (node (lf 8412526037914533249156) (lf 1026919677798285342) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 34638576148527) (lf 1130481581190922252) (lf 34638576148527) (lf 34638576148527)) (node (lf 15369543845) (lf 6936696425724523053070) (lf 15369543845) (lf 15369543845))) (node (node (lf 24740957921293) (lf 1105948) (lf 24740957921293) (lf 24740957921293)) (node (lf 90673421238059478307602444) (lf 125355869110316) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5973352521) (lf 1130494776001740822) (lf 5973352521) (lf 5973352521)) (node (lf 7583965233) (lf 7231817313704694988822) (lf 7583965233) (lf 7583965233))) (node (node (lf 12013756563) (lf 14362386518) (lf 12013756563) (lf 12013756563)) (node (lf 3691405331) (lf 123157516910646) (lf 3691405331) (lf 3691405331)) (node (lf 101553901283135817486237712) (lf 1130512369261789222) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523817057) (lf 6789149504627947126816) (lf 8523817057) (lf 8523817057))) (node (node (lf 33537319477275) (lf 1135001672419213340) (lf 33537319477275) (lf 33537319477275)) (node (lf 31339772813337) (lf 15435874394) (lf 31339772813337) (lf 31339772813337)) (node (lf 103972048137830297584074776) (lf 6124994649384040972300) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3260711))) (node (node (node (lf 1613957) (lf 3359079) (lf 1613957) (lf 1613957)) (node (lf 6715398561535624495238) (lf 15033171998) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1144019321196298414) (lf 1022431474018287628) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 16175112393) (lf 7969930266636251168782) (lf 16175112393) (lf 16175112393))) (node (node (lf 43432789811215) (lf 139647037456414) (lf 43432789811215) (lf 43432789811215)) (node (lf 1433647) (lf 98967723868206) (lf 1433647) (lf 1433647)) (node (lf 6107521035) (lf 1022413882771505178) (lf 6107521035) (lf 6107521035)) (node (lf 2056403) (lf 6936768487716607623190) (lf 2056403) (lf 2056403))) (node (node (lf 47830836387863) (lf 16107233392) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339638464533) (lf 125356808634426) (lf 31339638464533) (lf 31339638464533)) (node (lf 8855378520966094717072) (lf 1022424879901212728) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3547567) (lf 7674692299359418548256) (lf 3547567) (lf 3547567))) (node (node (lf 34636831121423) (lf 1026922976333217820) (lf 34636831121423) (lf 34636831121423)) (node (lf 1116994424628740248) (lf 131956831289446) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 9150593986187843141784) (lf 7010483400919983849484) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3424565))) (node (node (node (lf 79791760605869320014184452) (lf 3506547) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11879653541) (lf 1144027563506122782) (lf 11879653541) (lf 11879653541)) (node (lf 11953832472922519257092) (lf 1022420479036063758) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 811083) (lf 6125039689778361270292) (lf 811083) (lf 811083))) (node (node (lf 2214731791) (lf 1080959577141149742) (lf 2214731791) (lf 2214731791)) (node (lf 105015105904783) (lf 138550143057966) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912724082829) (lf 1022420480244023328) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523800679) (lf 7305631313796454940698) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972893719) (lf 1135020364855738446) (lf 5972893719) (lf 5972893719)) (node (lf 846777897163571364) (lf 8855446063959214129210) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14564352149) (lf 1022435875420307518) (lf 14564352149) (lf 14564352149)) (node (lf 3293455) (lf 6936804525309719674918) (lf 3293455) (lf 3293455))) (node (node (lf 87046200935750735069642768) (lf 1008918473160097820) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 103916399583387) (lf 9371909871923351961676) (lf 103916399583387) (lf 103916399583387)) (node (lf 15034138830) (lf 7969840193544191967244) (lf 15034138830) (lf 15034138830)) (lf 3522875)))) (node (node (node (node (lf 155659) (lf 3178833) (lf 155659) (lf 155659)) (node (lf 55528894308389) (lf 11543085086) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723570745373) (lf 9372026976508780085344) (lf 68723570745373) (lf 68723570745373)) (node (lf 123709622460577) (lf 5903651735997144842254) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1812062219) (lf 3178881) (lf 1812062219) (lf 1812062219)) (node (lf 12550758563) (lf 9297969755648862617644) (lf 12550758563) (lf 12550758563)) (node (lf 127008023044291) (lf 1022424877485293588) (lf 127008023044291) (lf 127008023044291)) (node (lf 8523751535) (lf 7010609506107596963860) (lf 8523751535) (lf 8523751535))) (node (node (lf 1204243) (lf 12482723845) (lf 1204243) (lf 1204243)) (node (lf 797232803100295312) (lf 1144013269855060020) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 13893198023) (lf 1022431475628900388) (lf 13893198023) (lf 13893198023)) (node (lf 2056379) (lf 7969840201240773361690) (lf 2056379) (lf 2056379))) (node (node (lf 50029859676187) (lf 245788) (lf 50029859676187) (lf 50029859676187)) (node (lf 105015777091735) (lf 138552290541646) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134471) (lf 5903624713299868942348) (lf 14430134471) (lf 14430134471)) (lf 3178785))) (node (node (node (lf 1597579) (lf 3440987) (lf 1597579) (lf 1597579)) (node (lf 30239724216359) (lf 1116992771199516702) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823216705583) (lf 1022405085738827788) (lf 69823216705583) (lf 69823216705583)) (node (lf 13208400242012121219110) (lf 7674566188674247294990) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 81000833945388945089052676) (lf 95666571690014) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915460059301) (lf 138550008840236) (lf 103915460059301) (lf 103915460059301)) (node (lf 1646791) (lf 1130506870629826582) (lf 1646791) (lf 1646791)) (node (lf 974965) (lf 6125039690877872898070) (lf 974965) (lf 974965))) (node (node (lf 29139004465171) (lf 1106010) (lf 29139004465171) (lf 29139004465171)) (node (lf 12550840499) (lf 136351656640566) (lf 12550840499) (lf 12550840499)) (node (lf 132505178595533) (lf 1130522264866586662) (lf 132505178595533) (lf 132505178595533)) (node (lf 8389533793) (lf 6789194540624220913696) (lf 8389533793) (lf 8389533793))) (node (node (lf 18143888187405) (lf 819754091852234780) (lf 18143888187405) (lf 18143888187405)) (node (lf 11511308765289750364184) (lf 17046683738) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 16711885015) (lf 6493947545257412608012) (lf 16711885015) (lf 16711885015)) (lf 3457325))) (node (node (node (lf 319495) (lf 3506535) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 16643981342) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1144019321196298414) (lf 1130484879860072462) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 16712081609) (lf 7010438369321756573716) (lf 16712081609) (lf 16712081609))) (node (node (lf 81605370723237347941498886) (lf 11543085061) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 34637904994319) (lf 9150404811357684154414) (lf 34637904994319) (lf 34637904994319)) (node (lf 13893198019) (lf 1022421579353014298) (lf 13893198019) (lf 13893198019)) (node (lf 1728691) (lf 6936804516513626652694) (lf 1728691) (lf 1728691))) (node (node (lf 84023517546404981246148614) (lf 16912449541) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93091568025196665124454420) (lf 138550948364346) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1728595) (lf 1022435875017654328) (lf 1728595) (lf 1728595)) (node (lf 3227913) (lf 7674701306558673305632) (lf 3227913) (lf 3227913))) (node (node (lf 34636696838159) (lf 1144016568389681180) (lf 34636696838159) (lf 34636696838159)) (node (lf 1531963) (lf 136355548954736) (lf 1531963) (lf 1531963)) (node (lf 12765696388194831515674) (lf 7969714092754625363980) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3424567))) (node (node (node (lf 1384583) (lf 3187075) (lf 1384583) (lf 1384583)) (node (lf 1450153) (lf 1144031961552699422) (lf 1450153) (lf 1450153)) (node (lf 125907840311491) (lf 1130511268139532302) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859787) (lf 7010483405318030360596) (lf 1859787) (lf 1859787))) (node (node (lf 3288473613) (lf 12080685108) (lf 3288473613) (lf 3288473613)) (node (lf 855780697969082510) (lf 100067638165556) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 114912724033677) (lf 1022424878290599968) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986798647) (lf 7010501423015074758682) (lf 7986798647) (lf 7986798647))) (node (node (lf 3825475609) (lf 123154362794074) (lf 3825475609) (lf 3825475609)) (node (lf 846777897163456660) (lf 9298276008120105762874) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1777813) (lf 1022431477776384068) (lf 1777813) (lf 1777813)) (node (lf 3277077) (lf 7010609521500759752752) (lf 3277077) (lf 3277077))) (node (node (lf 10805772432) (lf 1135020364117164060) (lf 10805772432) (lf 10805772432)) (node (lf 102816351084699) (lf 9371972922318135263308) (lf 102816351084699) (lf 102816351084699)) (node (lf 17047404750) (lf 5682263785514463297550) (lf 17047404750) (lf 17047404750)) (lf 3424579)))) (node (node (node (node (lf 548899) (lf 3342673) (lf 548899) (lf 548899)) (node (lf 88255274414891845003001860) (lf 1144008871808172062) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 139100905971885) (lf 9372063007504822370404) (lf 139100905971885) (lf 139100905971885)) (node (lf 1876195) (lf 7010456380421731205134) (lf 1876195) (lf 1876195))) (node (node (lf 13624254603) (lf 3309953) (lf 13624254603) (lf 13624254603)) (node (lf 24741897609229) (lf 102266124582956) (lf 24741897609229) (lf 24741897609229)) (node (lf 8486466154191170060422) (lf 1130517865612050452) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927759) (lf 7674728321559367811092) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812127763) (lf 1116994971229945914) (lf 1812127763) (lf 1812127763)) (node (lf 1080961229026295952) (lf 102266795671606) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1712209) (lf 1022418281623388198) (lf 1712209) (lf 1712209)) (node (lf 16980590780) (lf 7969930273233320935450) (lf 16980590780) (lf 16980590780))) (node (node (lf 102264984453258) (lf 136347495153692) (lf 102264984453258) (lf 102264984453258)) (node (lf 105015642742935) (lf 125358687682646) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 6789068428839538032652) (lf 1777753) (lf 1777753)) (lf 3293473))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 1080966172666970142) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823216672799) (lf 1022413881831981068) (lf 69823216672799) (lf 69823216672799)) (node (lf 16175128805) (lf 7231871352502177021966) (lf 16175128805) (lf 16175128805))) (node (node (lf 112711552835723) (lf 1105950) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318390243469) (lf 9371909854331165917228) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712329) (lf 1022431474689376278) (lf 1712329) (lf 1712329)) (node (lf 974947) (lf 7010483406417541988374) (lf 974947) (lf 974947))) (node (node (lf 10182836929063844724740) (lf 15033491552) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12282388643) (lf 9150548930943806783542) (lf 12282388643) (lf 12282388643)) (node (lf 132505178595473) (lf 1130506872374657072) (lf 132505178595473) (lf 132505178595473)) (node (lf 1729451534465302624) (lf 7674638256163890004000) (lf 1729451534465302624) (lf 1729451534465302624))) (node (node (lf 10478020867438799962124) (lf 1035926877187244060) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 101717107974313) (lf 136354475212896) (lf 101717107974313) (lf 101717107974313)) (node (lf 136903762043081) (lf 7305604284502109274124) (lf 136903762043081) (lf 136903762043081)) (lf 3506479))) (node (node (node (lf 1368199) (lf 3506539) (lf 1368199) (lf 1368199)) (node (lf 3825541159) (lf 1008918473160097822) (lf 3825541159) (lf 3825541159)) (node (lf 13356277955) (lf 1130488178395004942) (lf 13356277955) (lf 13356277955)) (node (lf 1080990369708572840) (lf 6125012668180596998164) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 113811198697611) (lf 94567060422700) (lf 113811198697611) (lf 113811198697611)) (node (lf 91277957943850287122137102) (lf 113261375242286) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535388921925) (lf 936833391532834842) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121131061) (lf 7969930271034297679894) (lf 8121131061) (lf 8121131061))) (node (node (lf 963853893275631750) (lf 17046741118) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101716973740181) (lf 9298077849736501100602) (lf 101716973740181) (lf 101716973740181)) (node (lf 6107586579) (lf 1130512370738184252) (lf 6107586579) (lf 6107586579)) (node (lf 3195149) (lf 7969876233336327274528) (lf 3195149) (lf 3195149))) (node (node (lf 10551816850382935736334) (lf 737308) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 94905178124558541550600218) (lf 139654620758136) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980385997) (lf 6789194529629104635916) (lf 16980385997) (lf 16980385997)) (lf 3277113))) (node (node (node (lf 1384581) (lf 3416479) (lf 1384581) (lf 1384581)) (node (lf 3020251171) (lf 138546787336222) (lf 3020251171) (lf 3020251171)) (node (lf 1630279) (lf 1022435872199081998) (lf 1630279) (lf 1630279)) (node (lf 1663147) (lf 7969714097152671875092) (lf 1663147) (lf 1663147))) (node (node (lf 5436219409) (lf 12214902838) (lf 5436219409) (lf 5436219409)) (node (lf 11215841098488869093392) (lf 12080332852) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1695823) (lf 1130517866417356832) (lf 1695823) (lf 1695823)) (node (lf 8121131097) (lf 6789194537325686030362) (lf 8121131097) (lf 8121131097))) (node (node (lf 10805780631) (lf 1080987064931844192) (lf 10805780631) (lf 10805780631)) (node (lf 34638441930775) (lf 123158993305676) (lf 34638441930775) (lf 34638441930775)) (node (lf 1761367) (lf 1022431477910601798) (lf 1761367) (lf 1761367)) (node (lf 3211543) (lf 7969840213335401267248) (lf 3211543) (lf 3211543))) (node (node (lf 123156108083344) (lf 138546787336220) (lf 123156108083344) (lf 123156108083344)) (node (lf 9224218816401005428890) (lf 8412724217184495861838) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510288929) (lf 7010429358823966933006) (lf 6510288929) (lf 6510288929)) (lf 3260741)))) (node (node (node (node (lf 1335429) (lf 3178841) (lf 1335429) (lf 1335429)) (node (lf 99517413531813) (lf 1116988373152940062) (lf 99517413531813) (lf 99517413531813)) (node (lf 138551150198956) (lf 9372081032898448162936) (lf 138551150198956) (lf 138551150198956)) (node (lf 1876069) (lf 7969687072256372719630) (lf 1876069) (lf 1876069))) (node (node (lf 11476885643) (lf 98959536390151) (lf 11476885643) (lf 11476885643)) (node (lf 90671650296583557193433100) (lf 113261241024556) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5436416071) (lf 1130488178931875862) (lf 5436416071) (lf 5436416071)) (node (lf 7449731119) (lf 6493947550754970746902) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161191059) (lf 13691297868) (lf 14161191059) (lf 14161191059)) (node (lf 3959857203) (lf 112162400469046) (lf 3959857203) (lf 3959857203)) (node (lf 44535523155985) (lf 1022421580158320678) (lf 44535523155985) (lf 44535523155985)) (node (lf 8523849849) (lf 6936714450018637217824) (lf 8523849849) (lf 8523849849))) (node (node (lf 102264984453258) (lf 918828887084204060) (lf 102264984453258) (lf 102264984453258)) (node (lf 855785096552431766) (lf 138552827412566) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 12691900407449987498056) (lf 7674512144379207122956) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3309861))) (node (node (node (lf 565253) (lf 3424613) (lf 565253) (lf 565253)) (node (lf 100617059377319) (lf 13690830878) (lf 100617059377319) (lf 100617059377319)) (node (lf 140200551866551) (lf 1022421578413490188) (lf 140200551866551) (lf 140200551866551)) (node (lf 16175128777) (lf 6936804512115580141582) (lf 16175128777) (lf 16175128777))) (node (node (lf 7527046280383705464964) (lf 9060433950) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 792728653582860428) (lf 9298276000423524368428) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5167996995) (lf 1130491477735243802) (lf 5167996995) (lf 5167996995)) (node (lf 811059) (lf 7969714098252183502870) (lf 811059) (lf 811059))) (node (node (lf 12147925139) (lf 15301927012) (lf 12147925139) (lf 12147925139)) (node (lf 6863008549520194945170) (lf 113262180548666) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 132506252353737) (lf 1022435874480783408) (lf 132506252353737) (lf 132506252353737)) (node (lf 3227907) (lf 7674674284960909033504) (lf 3227907) (lf 3227907))) (node (node (lf 18144022454287) (lf 12214255644) (lf 18144022454287) (lf 18144022454287)) (node (lf 136901614280873) (lf 131956697071716) (lf 136901614280873) (lf 136901614280873)) (node (lf 15101272217) (lf 6125039685380314759180) (lf 15101272217) (lf 15101272217)) (lf 3260721))) (node (node (node (lf 598033) (lf 3482023) (lf 598033) (lf 598033)) (node (lf 11342766245) (lf 1144026463994478622) (lf 11342766245) (lf 11342766245)) (node (lf 14161633475) (lf 1022408384407977998) (lf 14161633475) (lf 14161633475)) (node (lf 893003) (lf 7010456383720266088468) (lf 893003) (lf 893003))) (node (node (lf 927837190414786694) (lf 1144008872412823596) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 105015240155303) (lf 125356003328046) (lf 105015240155303) (lf 105015240155303)) (node (lf 12249124497688531386380) (lf 1022407286104293408) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523817079) (lf 6789122479731647971354) (lf 8523817079) (lf 8523817079))) (node (node (lf 1253401) (lf 1117004866834595916) (lf 1253401) (lf 1253401)) (node (lf 103916265447589) (lf 9298122885732774887482) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134467) (lf 1130522266342981692) (lf 14430134467) (lf 14430134467)) (node (lf 3162383) (lf 7010510435711887654948) (lf 3162383) (lf 3162383))) (node (node (lf 53328528793629) (lf 16107044892) (lf 53328528793629) (lf 53328528793629)) (node (lf 105016045559979) (lf 9298086866831360507980) (lf 105016045559979) (lf 105016045559979)) (node (lf 17114603735) (lf 7010591487311040937996) (lf 17114603735) (lf 17114603735)) (lf 3391803))) (node (node (node (lf 1646737) (lf 3539325) (lf 1646737) (lf 1646737)) (node (lf 3154468875) (lf 1135039055815114782) (lf 3154468875) (lf 3154468875)) (node (lf 56630687948871) (lf 1022405086275698708) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584194637) (lf 7010510426915794632724) (lf 7584194637) (lf 7584194637))) (node (node (lf 14026940559) (lf 963870384875814966) (lf 14026940559) (lf 14026940559)) (node (lf 11216124826914660876304) (lf 131953475846196) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12322920481182758551566) (lf 1022413883442593828) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16711876792) (lf 7969786158045244817434) (lf 16711876792) (lf 16711876792))) (node (node (lf 12416393365) (lf 1135033558995271782) (lf 12416393365) (lf 12416393365)) (node (lf 93696104730989123407855654) (lf 138552156323916) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104419557713788998) (lf 1022435876628267088) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3162395) (lf 7674728343549600366652) (lf 3162395) (lf 3162395))) (node (node (lf 11476967587) (lf 1135030259721961500) (lf 11476967587) (lf 11476967587)) (node (lf 33539064504349) (lf 9372081014206750490710) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843409) (lf 6124994650483552600078) (lf 1843409) (lf 1843409)) (lf 3375437))))) (node (node (node (node (node (lf 90119) (lf 3440975) (lf 90119) (lf 90119)) (node (lf 1351717) (lf 1144050653250650140) (lf 1351717) (lf 1351717)) (node (lf 33538661785629) (lf 1144052852273938522) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101272273) (lf 7231799294908138962958) (lf 15101272273) (lf 15101272273))) (node (node (lf 1138699) (lf 3473791) (lf 1138699) (lf 1138699)) (node (lf 11745452195) (lf 6862999537914772619308) (lf 11745452195) (lf 11745452195)) (node (lf 118211393167559) (lf 1022420479438716948) (lf 118211393167559) (lf 118211393167559)) (node (lf 8389501005) (lf 7010591491709087449108) (lf 8389501005) (lf 8389501005))) (node (node (lf 14027071633) (lf 1116992772206690358) (lf 14027071633) (lf 14027071633)) (node (lf 132503030849681) (lf 8412679166894570913844) (lf 132503030849681) (lf 132503030849681)) (node (lf 14027448519) (lf 1130507971080994852) (lf 14027448519) (lf 14027448519)) (node (lf 1007675) (lf 7231970438291049119770) (lf 1007675) (lf 1007675))) (node (node (lf 7969822190145161576596) (lf 1144052852877934716) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101717107957927) (lf 126457662455886) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564384967) (lf 6493893502061884063756) (lf 14564384967) (lf 14564384967)) (lf 3408159))) (node (node (node (lf 1597575) (lf 3342681) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 1116991671687872542) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 34638576148511) (lf 1022398488668962828) (lf 34638576148511) (lf 34638576148511)) (node (lf 125909249589412) (lf 7010483402019495477262) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 42333143965709) (lf 113258757996572) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318390292645) (lf 126455380754476) (lf 97318390292645) (lf 97318390292645)) (node (lf 13490512069) (lf 1022413882503069718) (lf 13490512069) (lf 13490512069)) (node (lf 13577312605488510795824) (lf 7305604289999667413014) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161240211) (lf 14362402902) (lf 14161240211) (lf 14161240211)) (node (lf 3959840803) (lf 125356540198966) (lf 3959840803) (lf 3959840803)) (node (lf 101553901350691461298487312) (lf 1022431475763118118) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8523751521) (lf 7010510433512864399392) (lf 8523751521) (lf 8523751521))) (node (node (lf 15944730714125) (lf 11677319196) (lf 15944730714125) (lf 15944730714125)) (node (lf 66524279136309) (lf 16107044954) (lf 66524279136309) (lf 66524279136309)) (node (lf 12691900407449987383320) (lf 7010438364923710062604) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3309863))) (node (node (node (lf 1105927) (lf 3408231) (lf 1105927) (lf 1105927)) (node (lf 8486285992611741450374) (lf 15301640222) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 139650796044470) (lf 1130517865075179532) (lf 139650796044470) (lf 139650796044470)) (node (lf 16175112361) (lf 5682272796012252938260) (lf 16175112361) (lf 16175112361))) (node (node (lf 43433863667727) (lf 810742494416699399) (lf 43433863667727) (lf 43433863667727)) (node (lf 26941189349391) (lf 8412526041208705155118) (lf 26941189349391) (lf 26941189349391)) (node (lf 13893214411) (lf 1022418280818081818) (lf 13893214411) (lf 13893214411)) (node (lf 2056371) (lf 7010555464011580047382) (lf 2056371) (lf 2056371))) (node (node (lf 47832447049751) (lf 16644087928) (lf 47832447049751) (lf 47832447049751)) (node (lf 33538661720085) (lf 126456320278586) (lf 33538661720085) (lf 33538661720085)) (node (lf 8855446076609906966672) (lf 1130512370469748792) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3383707) (lf 7969840204539308245024) (lf 3383707) (lf 3383707))) (node (node (lf 17044242358287) (lf 1080966172666970140) (lf 17044242358287) (lf 17044242358287)) (node (lf 9150418326558640242840) (lf 136354877866086) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1558312547387064394) (lf 7231844329804901122060) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3473717))) (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 12416524453) (lf 1035945568885194782) (lf 12416524453) (lf 12416524453)) (node (lf 11953940559313576148996) (lf 1130506870092955662) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 811051) (lf 6493974571253223391252) (lf 811051) (lf 811051))) (node (node (lf 3288473615) (lf 1135002772669693998) (lf 3288473615) (lf 3288473615)) (node (lf 105015105872015) (lf 139649654702126) (lf 105015105872015) (lf 105015105872015)) (node (lf 13758980293) (lf 1130506871300915232) (lf 13758980293) (lf 13758980293)) (node (lf 8523800663) (lf 7674566195271317061658) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214797333) (lf 1144027564110495822) (lf 2214797333) (lf 2214797333)) (node (lf 846777897163571348) (lf 9298167921729048674362) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1728709) (lf 1130522266477199422) (lf 1728709) (lf 1728709)) (node (lf 3178773) (lf 7010591501604692099110) (lf 3178773) (lf 3178773))) (node (node (lf 10625756950164884652056) (lf 1026932871938015260) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 105015911276715) (lf 1135019264605634636) (lf 105015911276715) (lf 105015911276715)) (node (lf 17047486678) (lf 7674701295563557027852) (lf 17047486678) (lf 17047486678)) (lf 3309887)))) (node (node (node (node (lf 286731) (lf 3211601) (lf 286731) (lf 286731)) (node (lf 55528894341157) (lf 1008900880973791262) (lf 55528894341157) (lf 55528894341157)) (node (lf 103916399665325) (lf 9372081019704308629600) (lf 103916399665325) (lf 103916399665325)) (node (lf 1859683) (lf 6493947546356924235790) (lf 1859683) (lf 1859683))) (node (node (lf 9597722763) (lf 3211649) (lf 9597722763) (lf 9597722763)) (node (lf 12550758539) (lf 9371756731943835041836) (lf 12550758539) (lf 12550758539)) (node (lf 127008023109831) (lf 1022425976996937748) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211023) (lf 7674692292762348781588) (lf 7584211023) (lf 7584211023))) (node (node (lf 1543675923) (lf 12483338298) (lf 1543675923) (lf 1543675923)) (node (lf 1080961229026328744) (lf 9371972909123995729972) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 13893197967) (lf 1022435873675477028) (lf 13893197967) (lf 13893197967)) (node (lf 2072701) (lf 7674701303260138422298) (lf 2072701) (lf 2072701))) (node (node (lf 50031738724379) (lf 112155286552604) (lf 50031738724379) (lf 50031738724379)) (node (lf 101717107859607) (lf 139651802185806) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134423) (lf 6051198665889813790732) (lf 14430134423) (lf 14430134423)) (lf 3211553))) (node (node (node (lf 1335443) (lf 3473755) (lf 1335443) (lf 1335443)) (node (lf 56628003282983) (lf 1135007169977434142) (lf 56628003282983) (lf 56628003282983)) (node (lf 69823216705567) (lf 1022407284762116108) (lf 69823216705567) (lf 69823216705567)) (node (lf 108203214782563297027211302) (lf 7969714093854136991758) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 81000834017446539126980612) (lf 98965106622494) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 139649520484396) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399365) (lf 1022424877619511318) (lf 14027399365) (lf 14027399365)) (node (lf 958563) (lf 6493974572352735019030) (lf 958563) (lf 958563))) (node (node (lf 29139004497941) (lf 15033171973) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170915) (lf 138550679928886) (lf 12148170915) (lf 12148170915)) (node (lf 114912858316945) (lf 1022418282294476848) (lf 114912858316945) (lf 114912858316945)) (node (lf 8121098337) (lf 6936768493214165762080) (lf 8121098337) (lf 8121098337))) (node (node (lf 33537319477269) (lf 12080021532) (lf 33537319477269) (lf 33537319477269)) (node (lf 94300641405253634983526424) (lf 125359358771296) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14564384921) (lf 6789095450437302304780) (lf 14564384921) (lf 14564384921)) (lf 3506477))) (node (node (node (lf 581639) (lf 3359083) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 16912449566) (lf 1384489) (lf 1384489)) (node (lf 1597507) (lf 1022399588314824718) (lf 1597507) (lf 1597507)) (node (lf 16712081577) (lf 7674521155976508391444) (lf 16712081577) (lf 16712081577))) (node (node (lf 81605370723245044590043142) (lf 11543814188) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 34637770711055) (lf 102266258800686) (lf 34637770711055) (lf 34637770711055)) (node (lf 13893197963) (lf 1130507970409906202) (lf 13893197963) (lf 13893197963)) (node (lf 137454121795762) (lf 7010609507207108591638) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 84023517546408279848181766) (lf 16912523388) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 93091568025198314593222676) (lf 139650460008506) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6107619411) (lf 1130507972691607612) (lf 6107619411) (lf 6107619411)) (node (lf 3260681) (lf 7969849211738563002400) (lf 3260681) (lf 3260681))) (node (node (lf 10551816850933027127318) (lf 13690830876) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 34638710399003) (lf 138554572243056) (lf 34638710399003) (lf 34638710399003)) (node (lf 12765696388194831515674) (lf 6936714439023520940044) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3473719))) (node (node (node (lf 1646727) (lf 3219847) (lf 1646727) (lf 1646727)) (node (lf 1515689) (lf 123151745499166) (lf 1515689) (lf 1515689)) (node (lf 15369543875) (lf 1022425976594284558) (lf 15369543875) (lf 15369543875)) (node (lf 1859755) (lf 7231844334202947633172) (lf 1859755) (lf 1859755))) (node (node (lf 5435957261) (lf 12080701492) (lf 5435957261) (lf 5435957261)) (node (lf 855780147877691534) (lf 102266661453876) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14027432077) (lf 1022425977802244128) (lf 14027432077) (lf 14027432077)) (node (lf 7986667575) (lf 6789149501329412243482) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972959257) (lf 139647037456474) (lf 5972959257) (lf 5972959257)) (node (lf 1499191) (lf 113263388508236) (lf 1499191) (lf 1499191)) (node (lf 14564237461) (lf 1130517868833275972) (lf 14564237461) (lf 14564237461)) (node (lf 3293461) (lf 7231970450385677025328) (lf 3293461) (lf 3293461))) (node (node (lf 123156108083344) (lf 1135024762163740700) (lf 123156108083344) (lf 123156108083344)) (node (lf 9224227824150620029098) (lf 9372062994310682837068) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843297) (lf 5903624714399380570126) (lf 1843297) (lf 1843297)) (lf 3178821)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413499043) (lf 810743593928343582) (lf 99517413499043) (lf 99517413499043)) (node (lf 103916332548268) (lf 9372081021903331885156) (lf 103916332548268) (lf 103916332548268)) (node (lf 1892579) (lf 7231817309306648477710) (lf 1892579) (lf 1892579))) (node (node (lf 10403045515) (lf 3342721) (lf 10403045515) (lf 10403045515)) (node (lf 26941055082509) (lf 8264979109117012951084) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486466157489772093574) (lf 1022435872601735188) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7449927727) (lf 7969930269934786052116) (lf 7449927727) (lf 7449927727))) (node (node (lf 10134659219) (lf 1135009369739460666) (lf 10134659219) (lf 10134659219)) (node (lf 1080961228892078224) (lf 7896044233139708969014) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 44535523156041) (lf 1130504672680280102) (lf 44535523156041) (lf 44535523156041)) (node (lf 2089087) (lf 6125057710773940551712) (lf 2089087) (lf 2089087))) (node (node (lf 10403070090) (lf 138546786844700) (lf 10403070090) (lf 10403070090)) (node (lf 855785096552530086) (lf 126458199326806) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 53332287348809) (lf 6936642381429482881036) (lf 53332287348809) (lf 53332287348809)) (lf 3178789))) (node (node (node (lf 106501) (lf 3408225) (lf 106501) (lf 106501)) (node (lf 88859811084653856798556166) (lf 1116994970222805022) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823216607263) (lf 1022418279878557708) (lf 69823216607263) (lf 69823216607263)) (node (lf 16711999717) (lf 6936768483318561112078) (lf 16711999717) (lf 16711999717))) (node (node (lf 112711552868493) (lf 112159246352414) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915728511117) (lf 1135001672419590188) (lf 103915728511117) (lf 103915728511117)) (node (lf 1777865) (lf 1130517865746268182) (lf 1777865) (lf 1777865)) (node (lf 974931) (lf 7231844335302459260950) (lf 974931) (lf 974931))) (node (node (lf 10182836931263069331460) (lf 15301640197) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12282388627) (lf 9371981917422762115126) (lf 12282388627) (lf 12282388627)) (node (lf 132505178579145) (lf 1022424879364341808) (lf 132505178579145) (lf 132505178579145)) (node (lf 1729451534465237088) (lf 7969786161343779700768) (lf 1729451534465237088) (lf 1729451534465237088))) (node (node (lf 10478020865789331144716) (lf 1135006070465789980) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 136901614297269) (lf 138553498501216) (lf 136901614297269) (lf 136901614297269)) (node (lf 136903762043033) (lf 7674539165976971395084) (lf 136903762043033) (lf 136903762043033)) (lf 3522863))) (node (node (node (lf 1630343) (lf 3539307) (lf 1630343) (lf 1630343)) (node (lf 3288670245) (lf 1080976068271767582) (lf 3288670245) (lf 3288670245)) (node (lf 13624713411) (lf 1022405085873045518) (lf 13624713411) (lf 13624713411)) (node (lf 1117019166727536808) (lf 6493947549655459119124) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 783705509597364358) (lf 1008900883591462956) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 91277957943849737030778894) (lf 117659421818926) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 42336231399437) (lf 1022431474957811738) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389566565) (lf 6051252716781923729434) (lf 8389566565) (lf 8389566565))) (node (node (lf 7896026202252887867526) (lf 17046683655) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103915996995749) (lf 8265105217603160948794) (lf 103915996995749) (lf 103915996995749)) (node (lf 1761491) (lf 1022431477239513148) (lf 1761491) (lf 1761491)) (node (lf 3244301) (lf 7674737335355692335136) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 15033171996) (lf 1318945) (lf 1318945)) (node (lf 94905178115550791936065562) (lf 139654889193596) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 2072781) (lf 6936768482219049484300) (lf 2072781) (lf 2072781)) (lf 3309881))) (node (node (node (lf 1646725) (lf 3441021) (lf 1646725) (lf 1646725)) (node (lf 3959791659) (lf 139646433181726) (lf 3959791659) (lf 3959791659)) (node (lf 47834058006599) (lf 1130522263255973902) (lf 47834058006599) (lf 47834058006599)) (node (lf 137454121730218) (lf 6789140490831622602772) (lf 137454121730218) (lf 137454121730218))) (node (node (lf 9731956877) (lf 12214919222) (lf 9731956877) (lf 9731956877)) (node (lf 11216124826914795126824) (lf 123157382692916) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 44535523139655) (lf 1022435873407041568) (lf 44535523139655) (lf 44535523139655)) (node (lf 8120901689) (lf 6936768489915630878746) (lf 8120901689) (lf 8120901689))) (node (node (lf 12416393367) (lf 1135030260460388448) (lf 12416393367) (lf 12416393367)) (node (lf 31339772698647) (lf 126457528238156) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106587207) (lf 1130517868967493702) (lf 48934106587207) (lf 48934106587207)) (node (lf 3227927) (lf 7969876242132420296752) (lf 3227927) (lf 3227927))) (node (node (lf 123156108083344) (lf 139646433181724) (lf 123156108083344) (lf 123156108083344)) (node (lf 9224227823600260169882) (lf 9298167932724164952142) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510223393) (lf 7674512145478718750734) (lf 6510223393) (lf 6510223393)) (lf 3342661)))) (node (node (node (node (lf 1597573) (lf 3211609) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 819754091852234782) (lf 125906229502117) (lf 125906229502117)) (node (lf 1135011022429913260) (lf 124807187226684) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 13134604257418382426180) (lf 6125039686479826386958) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 13624369291) (lf 98965106622492) (lf 13624369291) (lf 13624369291)) (node (lf 90673421238059478307651620) (lf 117659287601196) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5973286983) (lf 1022405086409916438) (lf 5973286983) (lf 5973286983)) (node (lf 1974385) (lf 6789095455934860443670) (lf 1974385) (lf 1974385))) (node (node (lf 10403111059) (lf 13691314252) (lf 10403111059) (lf 10403111059)) (node (lf 3557187603) (lf 113261912113206) (lf 3557187603) (lf 3557187603)) (node (lf 62128917192783) (lf 1130507971215212582) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523849841) (lf 7010501426313609642016) (lf 8523849841) (lf 8523849841))) (node (node (lf 102264984453258) (lf 1008900880973791260) (lf 102264984453258) (lf 102264984453258)) (node (lf 855784546461073558) (lf 139652339056726) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12691792317210438467608) (lf 7969660049559096819724) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3162407))) (node (node (node (lf 1155205) (lf 3457381) (lf 1155205) (lf 1155205)) (node (lf 127005338427555) (lf 13825064990) (lf 127005338427555) (lf 127005338427555)) (node (lf 140200551866543) (lf 1022424876948422668) (lf 140200551866543) (lf 140200551866543)) (node (lf 16175128745) (lf 7010591488410552565774) (lf 16175128745) (lf 16175128745))) (node (node (lf 918828891447050372) (lf 126452897726494) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 846773498580123788) (lf 9372062976718496792620) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6107537483) (lf 1022407285701640218) (lf 6107537483) (lf 6107537483)) (node (lf 679987) (lf 6936714444521079078934) (lf 679987) (lf 679987))) (node (node (lf 12147957909) (lf 15436128358) (lf 12147957909) (lf 12147957909)) (node (lf 1482805) (lf 117660227125306) (lf 1482805) (lf 1482805)) (node (lf 132506252353681) (lf 1022420481854636088) (lf 132506252353681) (lf 132506252353681)) (node (lf 3260675) (lf 7969822190140798730272) (lf 3260675) (lf 3260675))) (node (node (lf 34636831121435) (lf 1144014369366392860) (lf 34636831121435) (lf 34636831121435)) (node (lf 136901614280857) (lf 136354743648356) (lf 136901614280857) (lf 136901614280857)) (node (lf 16711885001) (lf 6493974566855176880140) (lf 16711885001) (lf 16711885001)) (lf 3309873))) (node (node (node (lf 335897) (lf 3359091) (lf 335897) (lf 335897)) (node (lf 11879653543) (lf 1008919572671741982) (lf 11879653543) (lf 11879653543)) (node (lf 8338874188302428700867) (lf 1130494775464869902) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 892971) (lf 7305604288900155785236) (lf 892971) (lf 892971))) (node (node (lf 927837190347636870) (lf 11678031918) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 97318524477583) (lf 126455514972206) (lf 97318524477583) (lf 97318524477583)) (node (lf 12249124496039062568972) (lf 1022408385615937568) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8121147495) (lf 6936696432321592819738) (lf 8121147495) (lf 8121147495))) (node (node (lf 1677910037) (lf 1144026464598868044) (lf 1677910037) (lf 1677910037)) (node (lf 103916265447573) (lf 1008908577555562554) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 1022424880303865918) (lf 14430134419) (lf 14430134419)) (node (lf 3211535) (lf 6936768495413189017636) (lf 3211535) (lf 3211535))) (node (node (lf 53328528777241) (lf 16643981340) (lf 53328528777241) (lf 53328528777241)) (node (lf 105016045559963) (lf 9371873843126332932172) (lf 105016045559963) (lf 105016045559963)) (node (lf 17114603727) (lf 7674674273965792755724) (lf 17114603727) (lf 17114603727)) (lf 3440955))) (node (node (node (lf 1384601) (lf 3359103) (lf 1384601) (lf 1384601)) (node (lf 11745468587) (lf 1135043453861691422) (lf 11745468587) (lf 11745468587)) (node (lf 98530627489893313900199942) (lf 1022407285298987028) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584194605) (lf 6789194534027151147028) (lf 7584194605) (lf 7584194605))) (node (node (lf 10805715085) (lf 100064618561590) (lf 10805715085) (lf 10805715085)) (node (lf 97318524526761) (lf 136351522422836) (lf 97318524526761) (lf 97318524526761)) (node (lf 12322920481182758518798) (lf 1022418281489170468) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 2056315) (lf 6936804518712649908250) (lf 2056315) (lf 2056315))) (node (node (lf 14563877013) (lf 1144040758250029158) (lf 14563877013) (lf 14563877013)) (node (lf 93696104730989123407855638) (lf 139651667968076) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104419557713788950) (lf 1130522267685158992) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3375389) (lf 7969930291925018607676) (lf 3375389) (lf 3375389))) (node (node (lf 12013838499) (lf 1135032458745249820) (lf 12013838499) (lf 12013838499)) (node (lf 68723570860085) (lf 1080987063388209242) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843361) (lf 6493929531958414721038) (lf 1843361) (lf 1843361)) (lf 3440973))))) (node (node (node (node (node (lf 155655) (lf 3457359) (lf 155655) (lf 155655)) (node (lf 55528894275619) (lf 1144052852273938460) (lf 55528894275619) (lf 55528894275619)) (node (lf 68723570810925) (lf 9150666047623862812768) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101272225) (lf 7305586271203111387150) (lf 15101272225) (lf 15101272225))) (node (node (lf 1006739467) (lf 3506559) (lf 1006739467) (lf 1006739467)) (node (lf 12550791339) (lf 98967589650476) (lf 12550791339) (lf 12550791339)) (node (lf 118211393151171) (lf 1022421578950361108) (lf 118211393151171) (lf 118211393151171)) (node (lf 8389500973) (lf 7674674278363839266836) (lf 8389500973) (lf 8389500973))) (node (node (lf 14027202705) (lf 1135007170716205110) (lf 14027202705) (lf 14027202705)) (node (lf 132503030833321) (lf 9298122882434240004148) (lf 132503030833321) (lf 132503030833321)) (node (lf 114912858267791) (lf 1022424878559035428) (lf 114912858267791) (lf 114912858267791)) (node (lf 2072827) (lf 7305757414586021543962) (lf 2072827) (lf 2072827))) (node (node (lf 1269787) (lf 100059182252060) (lf 1269787) (lf 1269787)) (node (lf 101717107957911) (lf 131955220676686) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564384919) (lf 7674485122781442850828) (lf 14564384919) (lf 14564384919)) (lf 3490079))) (node (node (node (lf 1204363) (lf 3359067) (lf 1204363) (lf 1204363)) (node (lf 8412526040113757855876) (lf 12214255646) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 69823216705591) (lf 1022399588180606988) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892455) (lf 7231844330904412749838) (lf 1892455) (lf 1892455))) (node (node (lf 42334217805837) (lf 123154362794012) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915728511147) (lf 131952938975276) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027399367) (lf 1022418280549646358) (lf 14027399367) (lf 14027399367)) (node (lf 16174948529) (lf 7674539171474529533974) (lf 16174948529) (lf 16174948529))) (node (node (lf 7748434236364146507923) (lf 737285) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959840787) (lf 126456051843126) (lf 3959840787) (lf 3959840787)) (node (lf 101553901350691461298454544) (lf 1130517866820010022) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8389599345) (lf 7674593220167616217120) (lf 8389599345) (lf 8389599345))) (node (node (lf 33537051025429) (lf 927837185984806940) (lf 33537051025429) (lf 33537051025429)) (node (lf 66524279136281) (lf 16643981402) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101272279) (lf 5903651734897633214476) (lf 15101272279) (lf 15101272279)) (lf 3375405))) (node (node (node (lf 122887) (lf 3424615) (lf 122887) (lf 122887)) (node (lf 8486322021408760414342) (lf 15435874334) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 139650796044462) (lf 1022435872064864268) (lf 139650796044462) (lf 139650796044462)) (node (lf 16711983305) (lf 5903633724897170210836) (lf 16711983305) (lf 16711983305))) (node (node (lf 81604190059559036492267526) (lf 810742499986800684) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 34637904994343) (lf 100067235512366) (lf 34637904994343) (lf 34637904994343)) (node (lf 13758980291) (lf 1022420479841370138) (lf 13758980291) (lf 13758980291)) (node (lf 1859795) (lf 7674638250666331865110) (lf 1859795) (lf 1859795))) (node (node (lf 84022336846697872777953286) (lf 16643981319) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93091568025198314593337380) (lf 131953878499386) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8855446076609906933904) (lf 1022431476971077688) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3178761) (lf 7231979448788838760480) (lf 3178761) (lf 3178761))) (node (node (lf 34636696870935) (lf 1116994970222805020) (lf 34636696870935) (lf 34636696870935)) (node (lf 1116994424628641944) (lf 138553901154406) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1558312547387064346) (lf 7305631306099873546252) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3506485))) (node (node (node (lf 1187975) (lf 3424633) (lf 1187975) (lf 1187975)) (node (lf 1384613) (lf 1117010363385823262) (lf 1384613) (lf 1384613)) (node (lf 11953940561512800755716) (lf 1022421578547707918) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 614443) (lf 6789122476433113088020) (lf 614443) (lf 614443))) (node (node (lf 5435957263) (lf 1144009971924451374) (lf 5435957263) (lf 5435957263)) (node (lf 855780697969082534) (lf 9298086850338686091310) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 13758980237) (lf 1022421579755667488) (lf 13758980237) (lf 13758980237)) (node (lf 8523800631) (lf 7969714100451206758426) (lf 8523800631) (lf 8523800631))) (node (node (lf 3825410069) (lf 1135024762902249558) (lf 3825410069) (lf 3825410069)) (node (lf 828761849185206420) (lf 9298185936127558189114) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1728661) (lf 1022425980218163268) (lf 1728661) (lf 1728661)) (node (lf 3195157) (lf 7010609516003201613862) (lf 3195157) (lf 3195157))) (node (node (lf 10625756950164884619280) (lf 1135019264605519900) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 105015911276699) (lf 1144026463994593356) (lf 105015911276699) (lf 105015911276699)) (node (lf 17047486670) (lf 7969930265536739541004) (lf 17047486670) (lf 17047486670)) (lf 3350935)))) (node (node (node (node (lf 548875) (lf 3244369) (lf 548875) (lf 548875)) (node (lf 88253503491431971867082756) (lf 1080958476085461022) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139100906021045) (lf 9298194966416557129828) (lf 139100906021045) (lf 139100906021045)) (node (lf 827491) (lf 6789095451536813932558) (lf 827491) (lf 827491))) (node (node (lf 10403029131) (lf 3244417) (lf 10403029131) (lf 10403029131)) (node (lf 6862972516324592599178) (lf 100067101294636) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7896134315035445444742) (lf 1130512368053829652) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584210991) (lf 7969840197942238478356) (lf 7584210991) (lf 7584210991))) (node (node (lf 1812111379) (lf 12483354682) (lf 1812111379) (lf 1812111379)) (node (lf 8855234388183685070992) (lf 9372062981116543303732) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 13893165199) (lf 1022413883576811558) (lf 13893165199) (lf 13893165199)) (node (lf 8389566525) (lf 7969849208440028119066) (lf 8389566525) (lf 8389566525))) (node (node (lf 50031738740763) (lf 123151745007644) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015642841255) (lf 14362034262) (lf 105015642841255) (lf 105015642841255)) (node (lf 14430036119) (lf 6124985642184786214924) (lf 14430036119) (lf 14430036119)) (lf 3244321))) (node (node (node (lf 1597587) (lf 3490139) (lf 1597587) (lf 1597587)) (node (lf 56628540153895) (lf 12482723870) (lf 56628540153895) (lf 56628540153895)) (node (lf 34638307647519) (lf 1022408384273760268) (lf 34638307647519) (lf 34638307647519)) (node (lf 15503777959) (lf 6936723447322287325198) (lf 15503777959) (lf 15503777959))) (node (node (lf 95117487743115) (lf 245765) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915460059277) (lf 9371864818334892130348) (lf 103915460059277) (lf 103915460059277)) (node (lf 1646789) (lf 1022425977131155478) (lf 1646789) (lf 1646789)) (node (lf 958547) (lf 6789122477532624715798) (lf 958547) (lf 958547))) (node (node (lf 83417800140907063963435012) (lf 15033475168) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12148170899) (lf 139650191573046) (lf 12148170899) (lf 12148170899)) (node (lf 132505178595529) (lf 846773493613166640) (lf 132505178595529) (lf 132505178595529)) (node (lf 14167666970339759226976) (lf 7010555469509138186272) (lf 14167666970339759226976) (lf 14167666970339759226976))) (node (node (lf 33537319477261) (lf 918833285130780700) (lf 33537319477261) (lf 33537319477261)) (node (lf 11511308765289750265880) (lf 126458870415456) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 136904298930391) (lf 6936669403027247153164) (lf 136904298930391) (lf 136904298930391)) (lf 3440943))) (node (node (node (lf 1171591) (lf 3391851) (lf 1171591) (lf 1171591)) (node (lf 2751782949) (lf 17046683678) (lf 2751782949) (lf 2751782949)) (node (lf 4765294659) (lf 1130485979371716622) (lf 4765294659) (lf 4765294659)) (node (lf 1117024664420122824) (lf 7969669061156398088212) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 96216999387275) (lf 11543830572) (lf 96216999387275) (lf 96216999387275)) (node (lf 91277957943850287122169894) (lf 9297996778346138517550) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 927853687049044106) (lf 1022424877887946778) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8389599349) (lf 7674701301061115166742) (lf 8389599349) (lf 8389599349))) (node (node (lf 118209782145171) (lf 16912539772) (lf 118209782145171) (lf 118209782145171)) (node (lf 103916265447603) (lf 918836584605384762) (lf 103916265447603) (lf 103916265447603)) (node (lf 5839151171) (lf 1022424880169648188) (lf 5839151171) (lf 5839151171)) (node (lf 3293449) (lf 7305793446681575456800) (lf 3293449) (lf 3293449))) (node (node (lf 10551816850933027127310) (lf 13825064988) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 94905178124558541550665770) (lf 139654083887216) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1843405) (lf 7010510422517748121612) (lf 1843405) (lf 1843405)) (lf 3178809))) (node (node (node (lf 1187973) (lf 3375485) (lf 1187973) (lf 1187973)) (node (lf 1400875) (lf 131948912263198) (lf 1400875) (lf 1400875)) (node (lf 15369609413) (lf 1022431474152505358) (lf 15369609413) (lf 15369609413)) (node (lf 2056395) (lf 7305631310497920057364) (lf 2056395) (lf 2056395))) (node (node (lf 3288604689) (lf 1144013270325116980) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 9297996781644673400884) (lf 1450033) (lf 1450033)) (node (lf 13758931085) (lf 1130512368859136032) (lf 13758931085) (lf 13758931085)) (node (lf 2039929) (lf 7010510430214329516058) (lf 2039929) (lf 2039929))) (node (node (lf 5973155865) (lf 1035951068658057312) (lf 5973155865) (lf 5973155865)) (node (lf 31339772796951) (lf 117661435084876) (lf 31339772796951) (lf 31339772796951)) (node (lf 1613973) (lf 1022435875822960708) (lf 1613973) (lf 1613973)) (node (lf 3326229) (lf 7305757426680649449520) (lf 3326229) (lf 3326229))) (node (node (lf 15033704600) (lf 1144031961552699420) (lf 15033704600) (lf 15033704600)) (node (lf 9224227824150620029082) (lf 9372081008709192351820) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510288977) (lf 6493920524759159963662) (lf 6510288977) (lf 6510288977)) (lf 3195205)))) (node (node (node (node (lf 1138821) (lf 3473751) (lf 1138821) (lf 1138821)) (node (lf 125905692565667) (lf 11677319198) (lf 125905692565667) (lf 125905692565667)) (node (lf 1135011022429913260) (lf 9298276032309361573990) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1859779) (lf 7305604285601620901902) (lf 1859779) (lf 1859779))) (node (node (lf 11476787339) (lf 139647037456389) (lf 11476787339) (lf 11476787339)) (node (lf 33538124849165) (lf 9297996777246626889772) (lf 33538124849165) (lf 33538124849165)) (node (lf 1646665) (lf 693636812631130134) (lf 1646665) (lf 1646665)) (node (lf 8523735119) (lf 5903651740395191353366) (lf 8523735119) (lf 8523735119))) (node (node (lf 10403094675) (lf 1144016568994218042) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 8264979114614571089974) (lf 1466419) (lf 1466419)) (node (lf 53331750412365) (lf 1022420480646676518) (lf 53331750412365) (lf 53331750412365)) (node (lf 14093884496544902529086) (lf 6493992592248802672672) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12483518610) (lf 139646432690204) (lf 12483518610) (lf 12483518610)) (node (lf 855785096552530070) (lf 131955757547606) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 66526963769431) (lf 7010429357724455305228) (lf 66526963769431) (lf 66526963769431)) (lf 3195173))) (node (node (node (lf 172037) (lf 3514795) (lf 172037) (lf 172037)) (node (lf 88859811120682653817520134) (lf 1135009369000722462) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11732696719070564040734) (lf 1022420478901846028) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15504023753) (lf 7010555459613533536270) (lf 15504023753) (lf 15504023753))) (node (node (lf 774698310208405636) (lf 113258757996574) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915460010125) (lf 1144008871808548908) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663051) (lf 1022435872735952918) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 7305631311597431685142) (lf 974899) (lf 974899))) (node (node (lf 99516071190675) (lf 15301910628) (lf 99516071190675) (lf 99516071190675)) (node (lf 12550824099) (lf 9372080996614564446262) (lf 12550824099) (lf 12550824099)) (node (lf 132506252353741) (lf 1022425978875985968) (lf 132506252353741) (lf 132506252353741)) (node (lf 1729451534196801632) (lf 6936804522011184791584) (lf 1729451534196801632) (lf 1729451534196801632))) (node (node (lf 10478020867438799912972) (lf 1144013269854748700) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 136901614297257) (lf 139653010145376) (lf 136901614297257) (lf 136901614297257)) (node (lf 15101272265) (lf 7969687071156861091852) (lf 15101272265) (lf 15101272265)) (lf 3211569))) (node (node (node (lf 204817) (lf 3285391) (lf 204817) (lf 204817)) (node (lf 3825541157) (lf 1117004865827602462) (lf 3825541157) (lf 3825541157)) (node (lf 13624729795) (lf 1130491476929937422) (lf 13624729795) (lf 13624729795)) (node (lf 1117024664419893416) (lf 6789095454835348815892) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 927820697673220230) (lf 1035922481355735084) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 105015240155307) (lf 11677679662) (lf 105015240155307) (lf 105015240155307)) (node (lf 44535388872717) (lf 1130517866014703642) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389566517) (lf 6125039693076896153626) (lf 8389566517) (lf 8389566517))) (node (node (lf 963870386017198214) (lf 17046757502) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 103915996995733) (lf 8855401027962940342330) (lf 103915996995733) (lf 103915996995733)) (node (lf 1728707) (lf 1130517868296405052) (lf 1728707) (lf 1728707)) (node (lf 3260685) (lf 7969930276531855818784) (lf 3260685) (lf 3260685))) (node (node (lf 18144022470681) (lf 15301640220) (lf 18144022470681) (lf 18144022470681)) (node (lf 94905178124557991190806554) (lf 7896134317226884448332) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16913268940) (lf 7674638245168773726220) (lf 16913268940) (lf 16913268940)) (lf 3326265))) (node (node (node (lf 1253521) (lf 3473789) (lf 1253521) (lf 1253521)) (node (lf 3020251147) (lf 1080987063388209182) (lf 3020251147) (lf 3020251147)) (node (lf 56630151028807) (lf 1022401787740766228) (lf 56630151028807) (lf 56630151028807)) (node (lf 7584194661) (lf 6936714443421567451156) (lf 7584194661) (lf 7584194661))) (node (node (lf 10805715087) (lf 918834388602028086) (lf 10805715087) (lf 10805715087)) (node (lf 11216124826914795126800) (lf 125356405981236) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 44535523106831) (lf 1130522264463933472) (lf 44535523106831) (lf 44535523106831)) (node (lf 13872496543863466033208) (lf 7010555466210603302938) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14563877015) (lf 1144037459715145824) (lf 14563877015) (lf 14563877015)) (node (lf 30239992635415) (lf 131955086458956) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106587159) (lf 1022435875957178438) (lf 48934106587159) (lf 48934106587159)) (node (lf 3277079) (lf 7010609525898806263864) (lf 3277079) (lf 3277079))) (node (node (lf 2617548835) (lf 1026943867054456860) (lf 2617548835) (lf 2617548835)) (node (lf 1548349) (lf 9298276019115222040654) (lf 1548349) (lf 1548349)) (node (lf 1585320401054597152) (lf 5682272792713718054926) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3162439)))) (node (node (node (node (lf 1138823) (lf 3227993) (lf 1138823) (lf 1138823)) (node (lf 6641602578041397330052) (lf 837768490630152222) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 138551150149804) (lf 124807858315334) (lf 138551150149804) (lf 138551150149804)) (node (lf 13134604257418382426148) (lf 6493974567954688507918) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 7453250302387237781643) (lf 229381) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90673421238059478307651596) (lf 11543461932) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436416069) (lf 1130491477466808342) (lf 5436416069) (lf 5436416069)) (node (lf 7584210993) (lf 6936669408524805292054) (lf 7584210993) (lf 7584210993))) (node (node (lf 12013723795) (lf 13825515598) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 117659958689846) (lf 3959873587) (lf 3959873587)) (node (lf 62128917192781) (lf 1022424878693253158) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523849825) (lf 7674584212968361459744) (lf 8523849825) (lf 8523849825))) (node (node (lf 18143888236565) (lf 1080958476085461020) (lf 18143888236565) (lf 18143888236565)) (node (lf 1515577) (lf 15033172058) (lf 1515577) (lf 1515577)) (node (lf 12691900407449987498008) (lf 5682272791614206427148) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3211559))) (node (node (node (lf 1220741) (lf 3506533) (lf 1220741) (lf 1220741)) (node (lf 127005875298467) (lf 14362001438) (lf 127005875298467) (lf 127005875298467)) (node (lf 140200551833775) (lf 1022425976460066828) (lf 140200551833775) (lf 140200551833775)) (node (lf 16711999689) (lf 7010609502809062080526) (lf 16711999689) (lf 16711999689))) (node (node (lf 918828891648401540) (lf 136348502523934) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 846771849111306380) (lf 9372080991117006307372) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6107553867) (lf 1022408385213284378) (lf 6107553867) (lf 6107553867)) (node (lf 111830139851395718072385586) (lf 6936723451720333836310) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 810731505810817156) (lf 15436144742) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33538930286629) (lf 12482986042) (lf 33538930286629) (lf 33538930286629)) (node (lf 8855446076609906966728) (lf 1130506872911527992) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3416479) (lf 7010609512704666730528) (lf 3416479) (lf 3416479))) (node (node (lf 18144022421519) (lf 12482723868) (lf 18144022421519) (lf 18144022421519)) (node (lf 833265998702641304) (lf 138553766936676) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 16711884953) (lf 6789122472035066576908) (lf 16711884953) (lf 16711884953)) (lf 3326257))) (node (node (node (lf 598041) (lf 3391859) (lf 598041) (lf 598041)) (node (lf 12416524455) (lf 1080977167783411742) (lf 12416524455) (lf 12416524455)) (node (lf 1613893) (lf 1022413881966198798) (lf 1613893) (lf 1613893)) (node (lf 909387) (lf 7674539170375017906196) (lf 909387) (lf 909387))) (node (node (lf 1187857) (lf 11678048302) (lf 1187857) (lf 1187857)) (node (lf 105015240155279) (lf 131953073193006) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912724082885) (lf 1022413883174158368) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121147479) (lf 7010483408616565243930) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214797335) (lf 963883579015348302) (lf 2214797335) (lf 2214797335)) (node (lf 101716973625493) (lf 1135009369000984634) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777875) (lf 1022431477373730878) (lf 1777875) (lf 1777875)) (node (lf 3244303) (lf 6936804524210208047140) (lf 3244303) (lf 3244303))) (node (node (lf 53328528777233) (lf 16912449564) (lf 53328528777233) (lf 53328528777233)) (node (lf 103916399648939) (lf 8855401037858544992332) (lf 103916399648939) (lf 103916399648939)) (node (lf 17114521807) (lf 7010609501709550452748) (lf 17114521807) (lf 17114521807)) (lf 3473723))) (node (node (node (lf 1646745) (lf 3383707) (lf 1646745) (lf 1646745)) (node (lf 11611234467) (lf 1144052852273938462) (lf 11611234467) (lf 11611234467)) (node (lf 98531217785703672605851654) (lf 1022408384810631188) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389501029) (lf 6936768486617095995412) (lf 8389501029) (lf 8389501029))) (node (node (lf 11879456909) (lf 1008906381149601846) (lf 11879456909) (lf 11879456909)) (node (lf 97318524526737) (lf 138550545711156) (lf 97318524526737) (lf 97318524526737)) (node (lf 12322920480632667160590) (lf 1022420480512458788) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1024123) (lf 7010591495007622332442) (lf 1024123) (lf 1024123))) (node (node (lf 12416458905) (lf 1135039056553410672) (lf 12416458905) (lf 12416458905)) (node (lf 93696104703966975552176150) (lf 117661569302606) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12618104419007622332438) (lf 5534662810227242549260) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3490077) (lf 7969930293024530235454) (lf 3490077) (lf 3490077))) (node (node (lf 11476983971) (lf 1144039658134208540) (lf 11476983971) (lf 11476983971)) (node (lf 33539064438813) (lf 1135032458745249882) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101272273) (lf 6789077437138304417806) (lf 15101272273) (lf 15101272273)) (lf 3457357))))))
set_option maxRecDepth 524288 in
private def p35083 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x193484886f90d4e1c243858fc11f4217942da8083060a111a848c18120bb040c0414fc18d8a1084213839516593e866b085f519d13e4e028804f00a6015448a897b0732144434886e3120e258c2138717110a216c42490650b56259a68ec94f01052d0e38489570dc61a44385890f0dfa237c215827912760ed447683fd06363e4c1e7493b8e12255c385890f11be10ac22188f50462347249cc6410c9619347e0909921262efc3859091212e18e43538d5b1aae128c2f782ef0e121bf4385893717822e845a18939126a24ec5dc80df0612040c18286910dc62a8c6728adb04ea05b42158fa1202a07a4116905ca123424418490a2a1273f0484950a396861004551509d820a020a84bc7090bf24272849c7090d52424c5df4fc18c82426485286a9177e428c8538301077218e438486fd0e163f045e08b431772425c83f86d707fa1a44854c6e32141429e1dc87090e16110c84b8d4d1f820ff45a150a5977e1c245e0871f0bf62eb2851c6fb0b821c2484ecbc10e3e2eb284cd0990df619045df909d0e3e16e45d650a18e221ed438b509d8e122f0284cc641177e1c24136864b0c72426484986a9213a2f0284fc2312129427617786fd0e1624dc5a18bb912761a44371830506122b6c20b827908560ed480a8231164942663859098a12b1c2438584432129426e3cb8748a1330ef420c50978e121c2c5a18bc1084e2c9284ac2491a39424e5e0871f175a24dc29e893aa12324dc49dc93b0105423e2d2874d80c61d34410508d86ba1062842d0850e95422e251816d0be21694844c529210f207c842c865101d420e1848082a10319c47f18083009e0bb2417c88520e241920ccc6e50a9a171c41788370fc2221c1e986610e2d065e0cc8027032d41fe5df8687154541f618082ea8b9b0f4c83b85cca0f70e741ca811d02ea054a823c709208d41e6381831f031e3e642e390778fc61fa4418484f8e121c621c0c6ed0701205643488148a8b15144274809906e20227d7c705031a3eba83ac7e90fc541ce3e6907190b62122811c705084e408a837c705063e10941e7506d9f4a21ba835c705031e1722834c081062940a63089028a0cf03e406b4381828a0e02832c47b0c51418e13483c8a0c314ac2885041895e020a427c829109e410282fc54d0b891dee435877aa0bb1e4482dc74d00c51f4643287d08fab20cc3ea50598a9a15f282bc62f0ca91d163a287a690e32144334473f8e7e21c282ac2870ce9414e43f8826a0a301ec03f81ec83e312340f8501180c640441d8504f823a0562826c5570ab200ca188c26b06150c3618880790619412e26684cb006518b6308862ca09313147f45047887a1c62822c43f0e31410e30a8619048941062e286b90cd140fe388884d8cd221bc43f884c9f0b20bc7c28fac9fdb3fb415c830104891d063a0882ea07b21cc41444c78992131c019503b8a8a20a281cc02f0329116e04e845b024a00ca81bd02b110540d630b861900651ffe42d87fea06719f428c84b9014e136a818d01d09b940be0608510a02f184c7f447b5a02e21f23a1c7430f6940b631587af8f5e40ae4348846a05311ec31648179092216c40b502781fe0c4a80ac717202a0b3a812c669105a216c4284fa18e0609e4215818d1f421c5a811c31f079d408613c831f07ad407e2e284db203b209c43f87faa0373cbc76281b91ded4066413901790fe21ba3d8c85b0f6140563d8885b1109404e1d7806320231f4c3a6c8570e99403e2298490a01b010412d81f90445402e1c583bea013040c0fa500780a6097416d8242816f00f415a80b6a00b21b43c6500381d2078208dc11b02321b32800c32b07d93ffe19483969ffb00fc1948335027d3fee2c086cc9ff317bc35185269fef00fc0bd80829feb07e41104ff384ce19527f8c05508ae13142474fef8c26185c2384fed84ba096c15c4f4f9e9e126c24c8f509e9f3d5424f8f4e9fd7142c22b848e83ff07fc1474fe98e160a0433a4fe7830612d47f14fe5898a19d278ac25104aa3c527edc0531fb53f8e029825f01053f8608b813e9fbf09641d44fdd822e05ec09f4fdb848e00c42494fd98b161b327ebc17f03d53f5625385050a8d3f4e02a84ab01053f4615a83149f9f18547e6c7090d993f2e1b483be9f930ae47e14fc787ba064a7e2c0fd03d53f0e01e80b68f2f21b43cb4fbb80a63eea7dec25b1f793f061de864115ed3efe0bf81f29f7b014c0fc82469f77091c00d80829f7303f40828ddc8fef21ac3fb4fb78dfe3ecc2e483d1104e1ac47dac74510de1c427d9c6ff0fb21f843a2874110de20bc2e385c90d5e196c3884fb1885203140e74f9f8e0a12f40c68f9f0e8a1f644138faf87aa1af42e54f9f8efa1fec7cf81b28e271c1c3894fad8e021b9c21987169f5712cc0414fa990c221a43ee4f939f261c5a7d3c8010cd21d044294fa590fe1f622a2c73f110114fe29f807b0a893e8e28b84b909b53e3e3448f8e9f433e4c1e94f9f8bea136a7cec32b06d13e6e3ba88650ebd3e660c783d69f2f08747cac61308de18927c9c8811f2321cc3ed4f8f814e0a827c6c31b079d0f0e3ad886b10150f061e1807d07813e2e18f83d49f131c0c0c783d29f0f21fc43e4f858e82221a7c1c0a7036507c630a82410c6107be0f7807703e13e0625c847b09f1194603b807d0629193e32780810ca1) (ReplayFast.packedGroup 6 0xc141dc808296871c2c0ce8b4318a6163c0dc8c4e968706fc0dd858f19352396279885f0e1623940ce90671685217e848885f0df52d0e65d8c570b1e071464f495fa12216d47d08c5691cb23942c286fa91cb15cc38586ef0df2217c67b85ef0946163c64f804902c6168c40d886b0ee20524089819b19751d9e3b388e49277206c47cc86b0ee1220e385893a8ecf192c326836f0d5224e42a2857b110623e437d885f0d861c2c34e86ef0ae616440ba808301be0c2407f80f90ece35f46798c45093a05b42f985a3103e21943c78903127706bc20d8d5692070dbc325864d0d5224e42a2857b10be07a467947678daa19fc30d860f0dfa126c27b8c7518ae308c2f7816d006a168c40f881d10ca21b440787670a52134426b861d18d620ec23888690ade00c443a8c4b04421c440d58135068a316247cc5ab11c9220e27988f90b5617e444148fba0e220b247cc36f1aea24e42a2857b0d521b5433f864d0c36183c32586fd0d861a7437786fb1af217bc251885f19de03c40b688e50ae616442d18175103e2074041886510da0c2407f880f0ece3104294803509ae134430e8d69107611c4434856f006221d464782210e2206ac09a83451a11239627987090bd523862d1881f10ca1e3c0f3485f82fe41722bdc6a90daa19fc31c860f0dfa1b0c3378051009e015428888e107ee15ec37c8591124224fc34989250dd241947da884286ef1a4c3759065108a0ddc439885f0d7d15ee337804f00aa144402980510e121b1437d83990af6239465a8c4f196213dc49048e58cde013c02a851112422394029804f11f20dd469384f718b923e66a484f718c1239602a80531a8a0dd4691457b8b26242447e890311f21a4447285af11f6153423d857a91c319bc02780550a22014c02886390d8a23841cc893b1aae34fc6328d191aa632ac1ba84f711f124ee02886c500a60e644af8401127e233c180893a92bf1c2c48748e18c721c2c37c88e1121e014c200893f16860c0446748e18d86014402a85910cde013c2888d571ab631946a98cab09ee15e44af436f9272151431c864d0c9619c4353836f0df6238465186fb0daa19fc30d860f0dfa1b0c338870b01063fdc1de857108be13a430e8471107600c4434822310ea1c441fb82b9200a2a4c1fe8a86a00b10042038aec92c7078c4b187749a2b2074688c86d0ecd328e027805305d22d0c49f4985894216924b7cfc10e91239e3c781e886df0dbc470c53d0a661c242f348838e121782417c2f9018e1ef4419876286df1be435386390c9a17fc36a860f0e121bf436286710b5616fc0418051009e014c47082e9073220bc47288e70d2a1bac118862b18ba34546888ca3108a211c165836f10e621a442f88830d7e153438b896891cf25f438f896e91cb23fc38f890891c31c244b5871f12d920be473871f11c1205e08681488a8b18e432689390c961c2437e86c50ce2205c35485450df620bc4728915130a34762df8082930b1bec38485330b5617824bdc2f9075e1f443dc4753a00a1d4a48ac5c1120f14f404148e58c1e01440278053130a25ec17483990d221b8c4728907046240dc315482f8e121b143858421105e34740418177072e245268ec4210ce2427a2a2c8170d52193432586710a8a10844178d1d0772020c84fc0fb05d61c243858b4b17aa42062158ae29a3b1c2438589159a0a2f52417c4210e121b14385805100a6261448a839d084e241a3e0c8690f95151637c88170d5218e432689390c961f042a28d1d00d20ef40bd81750772420441782470062427c30d86c30a5611c42b8509fa10220bc1238031178e1b0c248859117361c2c20b8b4b15562e2c57f847b07f2354a2a2c7c1102e1aa431c89390e121bf4385853317aa2ea45a58aab178e2e2c34886e304ea1a0c25f85450e2d425e385841a8f83205c35486390c9a24e432587090dfa19c438590970f81426636c886190d2218435f47c1873e253c5ea8b4b178e020c34886e302020af415d83f7040a0d6c57f871706361b64440834710e61f0284bc6710e1601a41de83b9210220bc12381f908320ae284ac865103d3406435875a92c721943c7482f8e1219c4385844505cd205e31c864d1272192c38586a712c61bec40b882f00d201dc1de817b02ea0ee46828d010602420684a8bc715c608c45964d018e16341430d830b044e34045e34d059696109c5964d018e16105c68282df0c1e1bf4361866f1f2640546808b9a9a0b34146448d4d068a2bfa7c9c6e30d223e4c2c85037a06e1c5a80ac6e30d2214447c9c4730e2e40dc3144d018dc61a4438b888510b621248328b8a905f193431c86fb102e1a9c30786fd0d8619bc68083052102020c7e9842105be01444bd85910a221a44371882f12cd340632686390df6205c3858d01076a2d2c4a79015178e2cb4215909e9a03347430d870b0612089c5a5870b082e2aac57f83f9041a340240bc70917a915ee374857b102e18a24b1c70917aa17e47c9482f8e2e20bc4b15093901a3f0643687529f4303e40414f93976a18e4385866f0d8a1bf449c860f0d4e1be47c98b4b0d4e192c32690910df21b147e08fa1084e10ac80a8177072e2cb280ac083060a2b8a7e0c64b0d4e19347e0822905de18e438486fd0cde108416d85e50b6a161404180f90a222e2c5718bc70d2e09e437190149f83)) (q (ReplayFast.packedGroup 6 0x216c3ed87cd20460dec1fb839f06d5349e67786ff0c8224dc46e88eb0cfe1b5434c88831a1223cc1fb86e708624282684c03f00823e72677ccef1a1218e437f8641007e010449b88dd12a624f4475860f0cfe1b5438c869506560da41fb840d07b6233433a8271096e40fa691ced91cca06946de4cef910623aa413c8270c7233bc038833d00e60efc032801b048600fc02088dd11e624f421882311a463d9473d83431eb5348e38a844899df01c40378cef1a3317f40f94cef904e0dbc6778d0992a6110438c4cf784f23e32677c06500e6006c41382430c720cf44a6864100e20064020836f126e23744a988f3127a1c64118815119de2334203820d083e3d62677c8b1007e00f402082811fd20afc1ee88a119de24bc0ed8cf39dae36ec0d28e6299df019403a85db0bba248c7f5891f028a11ec760483d9dda39e40cf8f22904f20f44134c93854e19d2413c641126e253419e836f104e18e43d48417007e00f402088cd080e083478d8dcd1cee06ac45047a98cfe183c36b8cb112a62334203820d11ba24f434c82710dc6324c30f8839107621fc43488430f5218ac163829c992719fc37f8c92996b14c43544c93927a1b8c46e86990c1e187c6498838996310ec38c4c6b8e32254a413c94d0cfe1b5c37f836f18d61c644a988dd104e24341fe8279063610ac63048278cfe1bfc198828107ea0fb40c383f71fd212dc388886f0d9a21fc2a588270b9624a2651c4351161327e2a685c6900f216c4034c6b8c7224f4210894d0cfe1b5c37f88dd193631ac4864c9b91ba1a54210867f0dfe00f4020828108760afc4a983f72151324e43f887d0e2d31e663a8dc1034a3b7263ac19f035636ba638c03f007a010c7368dc5034a3b82635c3fd04f20c6c630c3cf10a33ed43ec44d5807e00f46438c3b0356339a269c6810db2183c382827906360f3c3ec87df10fe216c41c88510c3a19a426a84d31885317630481f498af0cec3664c538e0a09e421183ce989f181c8044c4986623f5c1ca483d80e201bc0f547c5868e20f442d87c4988b0cc421c841f07d9308e01e804112df0c0413e82ba92bf0a7449cc83b10d21ea2481c7b10fbd22467d486be910700fc02088478652211a169c6950dd608c481682d2908f0ed41b3481f841a33fa405c96f00c5201616c82df07e91d9e180841e8cdf0a1c21c82ec8b6b01bc039830a8af7211c43488048a8b1c7c497452590b620f21b7c36f129a00fc02187090d86254c38f892f088716e42b8436f88861d9c326836f127215142bd86390c36183c32586a910be1c2438585b50a4a03e4041875b19d219bc5a68bb7149e10942e08b2f07721bea3adc7090e160b7c223466f8e1619bc2e086fb07721d6c517877188662c4a3adc42d084e289a337cb41085a290a292c64b0d52217c2da8cf30e121c2c34e86ef18ae039c33786fb0a4a308c405881119d221ac42b875b11221cdc37e808b032e32ea37ec047019210d4065466f8b6a1c2437e866f0e16313c041830518c116d667987090cde17b438f85ef171a33dc2f2895f0b0a40ba221c767127215141b7857b0d521934307864b08861dc440f87090b6a31c462781bf037632d466b8587023a054a40fc6390c9a1c2437e866f0e1628f45278a470e3e290c2e0808301f20c146388c5d20291dc632589390a8a0dbc354857b0886193438487710b6b03e42da80828ee317d432589390a8a0dbc2bd84430c9a313c04189390c1e0dbc3548767088618e438486fd0cde1c2c18285b918a5110e3b3864b0c9a0dbc35489390a8a15ec31c861b0e121c2c34e86ef0df61dc422180df01fe03e418288830a4a203c405886510d6207c3ad8903189231d402380870192070c2238d649207128c0b685a491070dbc354864b1272186c32686390a8a15ec3b386fb0ee2110c18280f901fe0c2406f87090e1635f46228c7102da220c023808712061e2c435875b0192070c2238d608ee317d42f98d7c8887020c1dc83bd02ea056c7fb869d0dde31e46be8c93196a043463580e318e2326c2218d6103821dc40f244438e121c2c16f844299371c2c0d684191aad1dc6024870b0f161e4c43588330ee2224c0a481470e6e15e42138d750a1e2cea635c175196a01241dc815b18d635840e081e70f1621ac3b88149028e15cc2bc83791aea3f6c6934c7981060ef40ba815b1fee1c2c34e80f118d6149440888570f2207a420c8197193606b40d18c788a4b149c29284a30936127c2688d791ae2114c2384c9b81e2356c6558d4d09460704647c52703ce204442b879098d71c243858c228e9721943a5806298cb149c842806298c317e46294c5d8386316650b842b145d314e56c8b83176e2ebc5a0842b2029313e38485b58b6a17042f24c4188e61442472c0632136083a470c83b10d221d23b3c4f30c9619341b786a9127215142bd885f0c721c2c3b38491092a403c015802f0ae623946798d6d033a419c66b8c7101c606ec2c2885f19e61bbc4708d7c96870b6c12248e182da17cc25088e091cb192c2798639127215141b7857b0ece124401586a920ce192c326854506de1aa449c857b0ece13cc31c8495201e1244015802f11ca15cc01887090d861c2c3778b430b0a1bec6118c4118973fdc2b84c4181e217d418282451882128c0b688e0988331d46b28d2b059a285a611c447088a) (q (ReplayFast.packedGroup 6 0x21f483d41998e0a066264fc0531fd90b4e30882d298eb03c48454b438dd2419244ac4a31ff1224e3828f9890ff1a4c7c0487389c23582438c7011a5521b63848cb090d71c2482248058e162012434c1ad18e9219e3828cf6902f012440b486580a62d0a431c701193d2176381905e90b705d480548598846408242bc08f1f8d210e07f8fd087a71c141e9461d8c1e1872097c037025d18a63088628842300e410842138072084a107c039041d118e01d846288cb00ec23240ad806a02b2054c035015102ae01a80aa829701240a54149809205220a6c0490299051e0248146826700dc09940c7808e031a065c0470195032602380c8819b011c0664235809608d211bc04b046d08ce0258232826b00dc09a44678076119a11cc04b047104c601b8130906f1c147c5447f809a11fa240c04d090111f6026847c89070134241462b8c2218aa3a8c87f0ea1204643f88428f0721fc3c1401590ae00523f9c8570fe51e8e42b87a28f33215c3cc475790ae1d5a3ddc8570f751d8642b87608fe3215c408473b90ca1cea3f4c8650fe11e8643287a08eeb21943ba476990ca1da23e4c7e90f911e263f487888f031fa43c04819906e2062400c83710011e1e41b87868eff20dc3bf485590b621c2429c85b10b111464348450907721a443347c390d21f0a3fac86910751f9e3f387f4904b1f9c41248138fce204a419c7e711291fe63f387f88fcb20cc3f247bd90661ef23d2c8330f491e6e419879a8fdf20cc44947eb90da1fba39cc86b0e711e76435879c8d7f218c35f475190ba1afa334c8550cd11d3e429866888a31fac22840638ea2018a3a4c74f00c51d1e3a480628e7b1d1c03140158e7a005239dc73b00291f8e3f187e911121c5a414c42d031e0f4435e870107a6199c35b86610e2e220443988290b950f3e38283ce87af1c141eb43d18e0a0f421eac70507a91c4637f87108e2f1c0438b45c98e0617222e2c7030b89171e38185c68b971c0c2e5461f8c1e187a310c60f0c41354e0278d529eb7013c833436f8e0e0dba7acc27d20f902de07f80b69e4701548074f1b80a2413a776c70b20013af602a8fea9d6b096c7fa4e7b807e3f7273cc03f1fc1090e0298242848b014c122424780a6091a125c0530495124e02a849289230154248448f80aa123a24ac0550929092602982488443010411043f58e160fd205ec03d017902e601e80b884071864101445d8c2e117209fc03f027d036602780d881bb013c06e46318c2a18c20a9c05102a50556028815482b301440ac415780a2055a06dc04f01b5035602780d481af013c06b40bb807a02ea05fc03d017d05460288150843f010410f42278082089a111c04104450896020822488e3010c23843ed8e160fb21f7c70b07dd0fc638583f087e71c2c1f946258c2618926adc04f1ab534fe37f8d3e9cef014c8214e6d80863fba731c4011c4f063c7d98f888e731ce400a4dc581aa025c04c86749b772f3457182f115551166249861708b21b326d0cda11c8e069474b4d7d8d9a049c6b64d798cda0a3414586cd1aeb156c2ae80329ae335c47a185ef1e8935c62fa85f31ef935b6336866b013e40d26b4cf611ed20dd47614d65805e009c2674d618a0217ec2a04d5b81f6140c6a94d5784fa03ec08082e91f7a0aea6a9c09901ad3526027805305d13516341820d053934fe3818701180934ae34a86e30e2d349e30c866d04460aea607c60f0c22303a684c4b90a2e13ea677c5bf0df5328e18487ca988b0ee46224c9b8b561bea63fc5550ae131ae0c081f498c305dc0ba86fa989315943664c45876e020a49ecbc708f62e6a43ec05100a60e72428ce0b1b0606946f648499c4e3ad40e28ee0904f007c01081948fb329345da81db13bd1f3629586a88f9714cc35447458c221a5437582310c551c663a287d889ab160c37d4065929a1bfc320836f09aa308c032893711d6233433f86d5110623cc3e5890d04ea10043e6871912a6214481147cd863e308c466840104ea190449b86d50cfe1bfc2108c608f97220c4798641126e1b5433f86ff1a120fdc388886f10fe21f4823895311623eb434886391279105e376814510d21f2c1be406589aa308c4a686ff0c8200fc01e8041067a1b5c49b88cd0cfe101c1068065082e243473b8dcd063609d43d5887f0fb20f540d288a08f57183c41c861e80cb13541b7894d067a190449b8c23119a08343d5801900e201940a88073077e23cc203806f008201d431c8fbb083e3d7c75e83751eb11eae1438c2318891ea642d87aa89ab253437f8641007e01043e686150d9213543d4893711ba243449e88eb0cfe1b54441836906ce23cc1fb839f08460c7c11886eb0e220dec3e088748f5313544a6864106de1b5c37f893711ba243433f83fd0e2221bc43f87d919ee10842158c6a89ab019403987cd20861854037803d0082237449e84d511d6220c684840d11e60c2c46682311a1e30bc14a8cf889ab1f3430a893d11ba0194039904300e200fc020833d09aa23cc1df82311a2631fc1a18cf889ab019403987cd208601bc1b787a9189232c44a988dd1142328c26a47a9929a190449b86d50f9a185449e836f19361ea23edc1a519711f364a68641007e01041b7882719de349c49b88dd121a23ac307869904f210ac44188f30c721b9c18f893d046218ac422884910e6) (ReplayFast.packedGroup 6 0x83a8afc2b3044145761ff89aca2b7456c1fc83fb1331456e5498405137d456616f80f90615455e2048998a1ab0e2416d90d49f5309647d451558e3e2f328a9c4730afd4546385832b07e619b4366508b8e16422a8a7c28107e1453627b857ea2730cc489c514b9a221dca8a4c0950329451e21a86990e2d45160e28e24a2870cc41cb49c5938a2e928a0c33108760fba89fc50b0b2144f677385ef0af23b942828ee2a27701dc1895139887244de14383f4a26b12f426e5131a0b644c2899c93b0b411df6829877ca26320842d0512f88221c4a896c0ed0a5244ae84980aca22b04740a9510984e243aa87ec3b521b143be13c8f8895bf110442749c5938a174456f4c41881e2bea5ecc40f0e252b7e4e28bd9179e17942f38bb10e0e17545bb89db03de12f40c585c910621d0483a888715be442462087231795422e19886cc988315542d58c9b18820cc41da86cd0c2a184c65c904f1cf612bc2b84c419652422c7d6869117852b7e5a3909f105127165ec8bcf179a43bc2fc8adf168e27144188f8520ea2ca438d882917960ff488d8afa95bf43bc2fd85f9179a2f645e7870b0b9e276c5bb818b0d0a12f42e4882b10621d0440a878910f2221c8428afb06562b7c38d8bca95bf2f3c87e85eb172e153456f911b16512b7e4a189411f5a310434c86910cd613342858adf178618c4366823d209943f62ec8c9b170e0ed487a8b2898831b94219814503a615fc0608c40a1ef081422f8624a1df2f345ec8bcf0e3e2ec25efc4b50cb12d5e10686d90c3d27164e285d921fa15345ab85cf031e2f7a4e2c5cf138a43da86cc32906c92f668778b47031e445486c85d517b1436688a90d921de2d1c0c7831f084a20c483a9129a13e0f4288ad0d921de2d1c18f8425179a43744ed50efa1b20db487750d9a1b244545948bcd168e063c4358adf085209e42ea8bd9106241d484f8f88a24f0ccc1225125885209e444950d9a22a2ca45a3818f21b217e42ed85cf16ee2f7c4ed86850e82100c43c8711210a1b3c57d8bcb22370ed437d50d9909e44545a3818f1652108421f8adf04f243642ef8b970a9a43f441890752235436656f8bb1170e442486c512386520ed41b1512184fa0af288fc27d05d5447613e8674a2373e2420189daa233063c1ea5117841a0d1a88ac86d1651444e2aa86cc97b32f7c2e485df17b1444625f869b09fd442e1f086cca1df2ca487785db0bba442c887c421109d442e2e7910b16522f7c4188789208e2b7c5cb814503a603145c350efa1de10bc8238adea21b1ca45e550efa1de442e0c589daa1df442c82390eea217172425f85c70a9a442a877cbb115be20c43c49109039a0514877910b972e177c5c3510983b6276a7c2c31f084a3e12883d03b0b9144168258674a207031425c82d50e871d0c33450dd8806063486e51019af20fca60cc6d70d0e306287fc08d006543f64e285c6a1f706340cc50858dae421287ccfb3105143de5ec85c8a1eb1a5c7d650f38d0a4012878c17102a141ce19583f29f0b20c43a09075110e224c3308fac99ef063c67b85c70cc23e121bdc6eb04621d14839837a9833101c3884c0b86560fba603cc070e521c6c60549c5831e062c4e24c0798321c7c6034f8b8d363e2a5efc5c90b8e12f42a68bde97b312fc25e8bd8a1df10bc86c50ed84ea100483750eb818a1a6c1684ed1837206f476850e984520b523a8c75110dd439e3a5875e87030c7c1c05077a0ee1722872c18f21b9438e0a286ed20b1438625f80c50d3613ea86fc31f07a143767d983d0a1b705dc0ab50d9897e03142e481cf839e1e2441850d7898a178a86ac25f0491434e03c807d03d9434633385caa19f01dc2a450cd83120f42865c32b06c943261ee8196a18f05cc0a850c58d9a0c5c1e850c3843a1892860c27507a542fe14083eca17b0cac36650bb87e60a1c22450b9812e037285bc2811dd942d614590b3851a4132858c0911f8542be43c877f0365422e30a848d0aaa326c2d5908a9f07062c7c150ad8e82171a855c1fd043d42a607d82eaa14f114c24750a58daa19fc41687410a4a21e430f8711040a0fdc1b550a38c62098432c40cf8512033c17550a184c2090a84fc3f70e25426e2ea84710ae205ec848c11b06a604fa845c6cd0b22047c82e508588121c4283ec4630fce018a83dc6d10c3941e66b08510a0cf0fdc38846bf8e821afa832c09501a9417e25a86faa0bb05d40a8504f84da194a822c26d0cad211613483be903312fc2a68845109640f440488190b9613fc0e2857ea0871d243d28232a07f205441550378f7a1d22817c17b027d40b614383eca04740142e4502186360f4280fcee30af23b9a80ac09501b9403e08d813ea0171d243de82f8a00b4064388500182963fe647c873c9feb025406b4fef8e2240644314f8383b63e0a43fc51710fd3fb607d80da9fd7201c4164fe18b0a170a7eec54d1fb712f42e24fd184d6194a7e3c4bf0b893eee08e81509f6b062c7d7c4bd0b913ea63a487bd05f53e8633f87109f3309e41eb4f9384d6195a7c6c0f901b53e2e13888549f03114c2494f7d82d6404a3d5c6d90f550dde30883769ecb1c047c94f5f8e024052417c0e5105d173638285cc9cc71c0c80f4dc584ea398a6b0c04f1b89355e17f8d569a4f184c69349158a762452695c4bd1f5d33de21290789963)))) (q (q (ReplayFast.packedGroup 6 0x99c15d4fa98d3a1a9c7d48c80a4b749246754c4b8d8e1be4625802100d204fc2b84c4b84da1be43638c4aa4b314248c15257921a006400b819b1252063465c8c77035630a292ac18d24a715342e352518826184c30a807b00f24914329924f86121aa2926c5d51cd9492e4d683430df2351a924c5f51ad5491e2fa8d0aa48b01bc03c8101020e349a921ccf10bde33d2920c6150c2e1614249431da46a0c7291fc5f30bea35ea91cd23913b948f634a84d2a47713a42568470a473081c2088b49032e07bc525818903b632e291bc3751939488e01f9222a46b01bc03881f4a46312b408084eb0a9148ae4408f9107a10bfe309861500da01ac329420797660bfc1035227820246e281bd03705e50bfe91382ff082227545218197031210b4665431d863a31ac37d42ff882619b430986150c3248c417f92352456088c15d83011fa10bfe38a8411088e0ad49188411082619b46a482ff0e2a179217fc715088a0bfc64d522ba4621084336922b05fa099415d52358e2a1044223523382021502918c4130102417c42d84ab0e2a1b1c37c922f8b22179217fc6130c320e241db8223245e0bfc4978c44a45f19b415d82e9007a03d4622522d84ca088a915c6fb244e104c1fb866d00f209ac133864d18d60aec4ea8af5176215ac914922b190246e43518c90a4570c6c0cf83d119361f845cf8b910e82218a914cce119b60d0c63d522788222d0218ec7ab1f7d04ae095831d0691081e2088b4113aa081c0c6818914d9489613683bea447045c498c08f206924b6309861500fe01f432947ab80f2040c07e8d26840f2edc20983f70e1a213c2108af5040e0c6c32dc83120ea0f42103c84f0842184c4968931175a2bd4399831b11160f447d28b9f0b92171c32d84c10986154c3d582070e71488625f85c8a0af12ac82b5133877e0f241b686ef2266052a3a6c74d0b39415e1309056a43f1fcc410521d84be091a90dc1f9043d486607f8fc2a42f0b347b04ac58dae1b545625215a14218c2909c2670c4948460be8e78a41f03fc08384f0a41b15342e5520b8c2a444a904c4ef0ae1481e8178570a1e743cc7ee4b438c222d0a902d1b100f631aa901c17502ad239e3a588e6a4031b3408d832b205d47fe131830aa3fb0cc41f651fb84ce089a8fcd02f0df515f6257847086fb1ac435586af0f8220541be857d073e164c37d51f78e1247d619486cca1ef1ffc3d484d921ee0a728f9c275079d47c60fc8242a1671b2c8e890b307e547be3118570a3db087415c51eb830247a608281f29fff0ed47ff51e787221b328f2c64d00ca020a8f1c2cd04653fc67f88674a3c305548efc121023e1b328eec08d01ea3f0c05c918301aa476e262911ca3b303dc0f551d7821a04ca8eac6310ca5474e2738674a3a30cdc14583f2a39f04bc1d487d50ed947363ce8233058603528e5c03501da1cf2281c5030ce947260748035009204343a38d11035604c28e3c10f033e04c28e2c6050d51470e2278462a38304a42b851bf80fa170a8dec1070a9146ee03b85c2a37313b42a4513b80fa44ea8dbc147002208ca8dac26b062546ce1348312892b12ac24a51b18302170a8d7c08100f2151a8d6c6f90cad46ae194839489c7138c33a423b80a605c408a8083047605428d4c257007201240b0905aa34f05a40868579029515862b086cca32f141c06c5191866a0cbc1e2518f8d462ec28c3c7690ebd3d1e09186cc9c4b0434098479b83fa088a3acc55f0d99016e02f805b00c2083c3cd876d0eb2137e097800b0151084610891871e8d0e1e1c386cc842308442b48f4c8423128c24e8f4b1e92137c07d8e25231e141410844dfa32e3acc2508f47093a3d2402a84a31e96464424b8ce719d24104130826704da09ac7928f1d1e723cbc0fb83752352134427584df1b860a548d38e250a0e46668cc8674a34f016c03082c9010e469c11951a988a64674238421189423d1c24e8f4908a6125c23886231e3a186c2518f4b00c212442a186270c5e04040838f251b863cbc0fb82c90421465e24b84a31e9612747a484a11e8e114c8d24211852a08d48cb8210a34f02b47e0879ea34b14142c7848ea3471bd45d951a1892218cc2a3519f811e02e28c8d1911e9a12847a3849d1e92128c7a58077092e141422984e90a8611c28cec5050a85466e04d81948a8712443198542a31f12847a384a3231d466604b80d6a32f1e743ca5191a3223d2c24f9196a32346442828f490932465e2b48f46a32b1c6c3918bb4a3271c8c52151918b5a060c79c81771d66125c8c88f4709323d2424a862f1e4a0e6c1ba85bf0b76213c5958b2f0e462c8a8c8c5ad23223d2c03b8497232616ec2a051938b5a463c8c8c4970936127c7a490a71e8d463e2748f4aa31b1ca45ea518b97122e0c3918b8ca313021c065518789323d2424f8f4b0a0a12847a685850c0a213c2f051858b0a123a8c1c08d01ea035a8c0c6c9073145fe1318222a2fb0994110517b82063efa8bcc1bf02be45ac08991778ebe1dd40a4421383ee084c11b861b0c4e1952820c043208145d625185f101e231928b9c0d1088d45c68268570a2df238430e516d82f60d741e4516b811603228b4c0f101ce387a7bac4a3093e3dd211cc2510471459e0bd83688eb703e416f875b1ac145961c58156a2c70e2c0ba83c69f0312947c0516183ee) (ReplayFast.packedGroup 6 0x35c79692e91c694c4e0108019005a009c8269311865e1b328c8c4af1a66060c37c9301261646441b4920b261f188c32a530d82160174099876b0fe64bbc7618061049a34cc227930508ca3dcc30d81830df24c0425a86552322482a982c44f00c2017498291d70c361dac3f98464a60b15e4030805d23ae1d943b5876f0fee1fcc412859d0b421bbc982521fa43e1672985c1830df20f12984c62f048d4c1e6988d3302354c16030824d089e11f424084630c4e145c32a84b31ee14c0e2558492a603060c97fc4b525fb17e42e152fb866a4be66988d330ab21b3297bcf2d25eb06946ea80fd25e713bc05c52d7a5ae38d2978c0fd1f854bbe6988d3323bd4bb606b8e34a5d7093447c87f7021600b42bc814b09060db4313822f048e3d82974c1bf03763b0c08e8ef4a5cf03b426b80aaa5cb022405552e3893611f24b1c15f0372258c0a452e184da020a96fc7d50ef14b7642785e4a5b7097c1df52d9810e038406452d785ca3daa96acd311a6606fc8ee8e34a5a7023407a80b8a5a30e0c36648c384ce3f4a460c8c31182020a967c26d07914b3600c802101054b2e0fe833aa593005c00f808286a30d4436644df9f82137a963d1df254d4b1622a8470a30b12c42829184a5870134227907ca58309b432a51c782ca471a95fc35d1cf54af604880930ce94ac62c392b0a577188c238521b84b6486a95cc4f701914ade0e2916aa56b477c0a95285806e4a12959c03702d2128c94240ad810e135c05652b182ee4452957c0f51f8544ae01e80fd0105148e24f80e709ae021c895852285b30b6433a52ad892e01ec3f691c309a202e2955c57902914aa60878343025d0a8e14a80ac85370a6c32e82a2a54f05dc2c38152824316340908152a54b14346a952a384ae0dcc1d452a18a1e123a94fc50f1fe94a762aa85ab0ae1452e8a581309f57041c7d5529b8076128482d4d898116031a434c8691b12068c6ca41dd83ba1c4a93fd27f035e068c614529985720afc07f80b8a52f19b43098619251602e403c80ff04460ae294ac57917214a4e04a9034a51719b49455291876a077a947c05100a64602946cb41084e2c8a63ecc7d19fa34f41a28c8298df038c637528b857e49dc15e528982ba04340a35287868a4582942d05b0ed604c2941c0f52503023406a527f998e068461b527d9a7a06bc61a527b81d249e604480a8a4ef184c30c917ea4eb17542384c8582f207d263ed275190a0cfc63e527586820d0c67f527389da02e28b3c3c122ce0f1a938c03b0072341a472c1f711c949be93781ad034631da937cc85033e331a936c0e901e2310a26fcd1109bd49ae01b803b191549969328c3703563212932c1ad24c949a600f80670171499e1af81de98b7012c0238c5a81b3023406c5265835e30924b8c9710e9549062549240a4c733ac0cf8ccea4c333c40cf8cd4a4bf1a9c8274c73810e31ca92bc69d209d494603c80770791492e03f80810791491e0b981ea8f5701bc3d55243829224ec2ce523d9cf201a4911522d82e248b23a9c75303c548b608a813ea37317ec3544fa78bf21bea6a3c6a319f507762e881dc89a7126c3a3431d8c261854136865500fe0f220efc6130c3248b20eec1dd03be1bbc208841307ee19ac30986150c9e0c7432a84b3095e1aa415a830109e2134c4278421175a2bd45d78b4116e648f456c4d1d9a8e350c26b8c3489a7184c30a8bad15ea2ebc5a08bb716e62b64348842b09a50c7618e826b0102077c37786150c26193c68e86a8905f009c05c431d8cda104c7d486150c26077c37784b50caa09ac15d826d00f20774208856b0baa02e45cf89d515ea2d04047818d040f331465e834318ed07760ef86ef0822104c336860d0c2618541038513248a0c748dc84b10c9e3ea432a826d04c209ac34e924d057609342b580a109da02e4042808f011a0ba492181dd13ae27644df89cd13a626943828681097a1a5413c8fa709b507760ee81db033e330c65f8c5100960b244175243a45232e44d68aed031a2bca91fc15f029148e63f98776a46b01340248caea373081c259820703be1bbc68ec413248a1b1c33686130c2a3ea432a826b249a175403e82bb0ae202e4646c027027d0c762098207248a077c37786130c2a0c72625c6c70c2a185c2c885050921081e0ef86ef0826184c30a8207246a1eac18ec1f500fe01f432a420783be1bbc309861515e2193c30986150d520c1c25a865483bf104c103923924a20c740ef84b3096a2bc691f924283bf104c91c9251063a10440ef803d007e495c45041dfa49a104c7d4923924a20c741038c4b0df615ac57889ad2452323432681df13b6491c2ea89cd0a3e492c6484c8d91463472578c4132472081c928831d249a312c37d856b1f52077457891b9191a48a28dcc8ed19de020a578c20724a2104c91c831d249a312c37d856b03ba3ea4336864d04d6077c15d91b9033e323457d85d515e202e428f808f19a946e69148cdf19e21a8c57d4fa98c2618641338222991b184c30a81ab033e32347d4865304ce491c1a185f51a8d3ea630986190c9a1aa411182b5248e0d0c61a4c8d8c2618640ef864d0d4e088c69384ed0172023c66283431979077e33686130c2a46e20eec66d0c2618541488c7b1906322c2fa81df03ba00ec6489241191a013424c8fa92373194c7e891b924bb)) (q (ReplayFast.packedGroup 6 0x1d943bd88f9029e02b47ae803700ba009c0108019005a00bc6978d311a664a1424b873d09a20d4495984a1093a3db47b78471209a477c3668ec302460cd477a930901123d8405481f705320a4c00a84bb09b243dc3fe87df08a2153c2a88149029641bc0c843519cfe01840a7810b00ba4a147b983511aeb15a47b64351805e126424f83511edd1cf608581310ed61d5c6988d330156022439e414f8092053c76147eda3be3b0a3f3c183259d120625a91b080c339fc03091c8878b3bd409281230789018673f8061015a3d746988d3309021cf677a862f824a3d1a2a1c36d0dde0eb2240c4811d86057402e8027004206946ea912b01fa3f0c05c84ed25ea06040bf829109a23dc47b68f691eea0d0c8eb876b0f321fcc107801308c51206010811d1dea067c0d28f2d1baa05cc895406180f6125c25584b3096a12bc7b78f711ee63db40b4806109023b0a030c4b51ee612bc7b684ab1ede113c2598f71092e01ec013857900c21fdc97184f309ee4bb2240c03700ba009c6988d33023a3bd40d28dd523ba02e471a84d101ce4b0a0a7c02d005e013402584811ede3d840a784ab0c5e124a240c04d00963dbc9848f60815b02b423ed2ef1d850f166988d330d9902b60178d311a6611f47b784811eda02b4250849f1ee60d468c28f708177060408292cc815b34cc698847d1ede12047b684ab1cfe0574024803700ba008401680bb0a8601dc06f873d0e9623e43aa83510b623cb4895810501ee37547b88e35015a0a448c8821e86a3009c0108019005a34c469986f924724c041b68d7506a20f122a1c4ab02ba012401b805d003200b40178fd303063da43f387790eee1f5482d92d70a86088c19e83a88fcf060479681830b6312ac0a0810b005e161424992a10c5e38d46b492e9028d150e0c08f2d095603c40718f711c6a141c24785b1234102ee6998d3108fa3dbc2408f6d095639fc0168f7322e2186c05d821f0a863da48e3861b09560574024803700ba042c0138d311a66467423387ed0fd61f9c47c881d0e8e1dbc8eb9197055a02e47f8857302960e942d051979baa0af407680e104fa3dc48cb8e34a33b12ac013802f09a202e46ea84d7233a3dc28e3c15d009200dc02e810b0042037c39e806320b64a1447c88250fce1dac23391d7255a3cb40d58dd502024b547b881470be20e942d24543805a087c30d84ab02ba012401b805d021600842a18063250a1f9c23384d1238e4ab48e4cf2d033e47240918ef4a55b01dc89581051baa135c7b851c99a6234cc0cf8ef5024a1b328e3c15d00ba009c00c8fd3017205fc6ea91c91e59150e2558019005e34c469980df1fa605fc79680e901e2038c6ea8f711c6a0ab428384e30a8502ee8b8861b1cfe34cc698847d1ede12047b6815d009200dc02e802700320cf4197821d23ae0d943b587f320b6119c06f84d11fa602ec0bf8dd501d23cb28b8c47d1ede39fc0ae8049006e01740168223067a0cbc8eb876b20b60d9400c80df1fa600b411184ab005e34c4699817f1e5a03c40718f711c6a0d44283855d091d15860138021003200b48b84481804e008400c802d0c464134988822288fb39fc0ae8049006e0174085802700420064016802f255a12047b9847d1eda12bc31192bb209a088c19e813324121dac2748dd520b603b47b8447d8af20574024803700ba042c013802d089e15848eb833d0446186c23287ed0fd61fdc47c847d0e8d15862bc804900ba042c01387650ed61fdc47c905b08fb11f495580df09e6030c9764481a55a120473f802d096a15847b692d725d6471a96bc36d0282008400c802d01be020c0c181811ed235a479683730486038c96b52eb8c36113c0ae8049006e017403187e708c94ab624e84991ee615847b644819cfe0574024803700ba12047b984b50ac23db422792ad00c61f9c975861b08c94bae01691c7a38e088a956c0270042006406f808303023cb407880e31ee238d428480d6a47312d4024805d0216060c37c92cd2602037c2b99000a38f0cbc97c4561805a34c4699862304460cbc2b0448182ba042c01691a70ee634442408f6d0c46088c19e81328903469c3b98d1102ba471c8eb861b067a088a030c15d0092017401384b3095e3dc47b691cb255a375202ec02d049a01849778ec300ba3da412b8f5d090212ac25a84af1ede3dcc7b693071cfe4c1419e83a10446186c8e344819a6234cc08d84809f373e6c0a351c7889e469c91c8464a3630604895448180ba12048c8c32f06c912060108019005a009c8268e7f00ba3da412b8f5d04a63d841268d311a66088c31185710902464412344818bf201747b482571eba188c7b6861b004200640168027209a094c7b080611a6234cc313862f0c6a3dbc366844f0246119477a87ed0fce1fdc3b78481238e15cc8d88f2ca3df00b41219191866a1b3202ec021003200b4013904d25f609346988d33023639fc02e8f6f26123d841278f5d06a24c2c8f7822280bb008400c802d004e413497d92ef1d8609340949191067a4c2c7b985790ae2093497d930b1ee6008400c802d004e4134030805d021634c469983c10dde1684366881d0246344477a8131238e4bda8c8c12925f64bbc761806100ba093408580271a6234cc09987650ede23e4412930d1eda46447b9857925d64aac2d084f30dde4c4c1e2807702fe) (q (ReplayFast.packedGroup 6 0x172290fc08f017947ce1438eeca3e3405406e809707e547be08a8152a3d70c0415c820523cb19fc8e7c6d50c3d08fe11f8202a39308541014743897e1d0c87551c785020ae28e1d02323a146ee14091fca35f12ac24751ad86620fca8bfc2bf22fe0af2811c029005a06526e6c4bd2045241e05384051b9914ee29d890687f30c6c1fc91f2a2071a6c88151ab8c9647928d2c6152209440638591009ecb18447b24f5f8c223d7a7aec26b1eb91fb625087ec832305a40c851a182ce473a8bac16d22e935e63858d7888b3015422c4e63897a398a2d0c1c50b41467673b91ee847700fc11d50bd863e42f27cdc1631f353d1e0b38f468fe701443f9519782ce4aa2149c0e705250a8e07582a2a323058c9555189849e4a1a8c2c26d235945563929154a2bb0fe48ae5157880e455a44ac0f311293eae1338faaa2f314247f64f6d84ce3db2604c4b3181111d626484748ac304ec2b05171895e4aea8b0c24f22c145a60d0927aa2cb0ed48d54b438d262d0a8afc0e12311452e131915ea25703cc8b4512182ea4592432c25d10c921663828858908709a442150f7811a4aba873c25b23e1429e25290a69e4712947914eb580823ad285ec275084e0f3a851c43b23f9258e1978962a13b06ac741506f8602448282bc18d0b913fd620987128b3f40ec38b459b84d6196202fc59b00be167a7f8c101017d3eae257930e9f3715e4089814a9eeb01240b1874a9ee7003c0654f718b9e179a7b7c0fb0a123fd27b6c62304451fa60b7874a801300ec3f4874b0012118a7b5c0ff08f93da607c90649ec30f0c2904f5d8d4e46f47ca86589e8f0d0c09a4e25820213b48cf4d89a146193a6bac60b23d535a617186749a6706ec6c44d2f820e0c5268cc26b1f55345604e809b0ce930263538f9292c70cb401948258062088240bc50901f6150226cc685097a13623f9c17321391fb690f84628ef71c2c85e476f865a0cbc825475385b21d4607c8d608e7b12e426c45b1a10a0c643a845a1a56e044c7cd455180f646ea168c68f05a1153e3908c088a0f10044e04503866240b2240c3fb07a111f60478fc288eb02cc233c283013d11460ae8e2483cb163c0a9414182ea0e2c0a840d9a0b620842d1405d81ae055c2ec81f2802711f46988d330026057408d8e7e802711447b481e50ae6004c040807d01b23dcc97e86ef028201e402e810b004e34c4699826104ce3d846b48f5d023618bc0fb8e7f1dea0d0c1d687cf11f247340a381c51c6911461368012878b021c22840d9878a07942bc8f6f005e004c0408573091e14147b884a3254238d427980d90092050402e810b038a45ac3af87750e96051c01c8f5d04ca096c6b4445181c202aa1a8c2ad0ce907960f28f2d002601f403c81ea83cb0f1408581b9247e23e43c583511c6a11442338f7108ea14240748dd502be12040f244bb89c602e2240c5ed002601e404084ed0a8111d62338f710092057c08581b9247e1ddc22883511c6a1dcc7e080130102017401789630bda11d47b6803b20b612647b78507092218f48d744758bda004c03c80810a12150426884eb25ca3752233c04902be042c0dc923f0eee114402e80f112c617c47b98d750076127c82d435186a211460cf93071cfd0d46071917909e6042c0dc923f0eee1d843b98fc102be012400980790102017401789630bda0d447b7848f0b0a3dcc2f8929b1ee23db4274854086a317b4045807901020a4c7b8854109a202ac2768dd485331d4c055429381164ae2009d307002508d60bc8d188427129c8d240d981b2129c7b880ed01ce375471a850f230506460988d150b41053e2fe81ee81b3123c28292a11ee2039c71a40ad820249ca030c50901f6035a00ac08925cd004e73f8021002a004c0b281691e5a12047b94013802a053c03080ad1eba39fc01b805d0216008400c819100263dcc25a84811e5a036404192fd01be03d408085731c6a3dc4974914b102e3b0c08e85891dea3dbc045849b21ce4ae206cc02109023cb425a814f006e0174085802d02ee060c7618f69068604bc3b2876b0eda340447c879d0f321f542d892a31ede3dac06c821306da4b5c121905b05860b9471a92e9019a11d440b421382163da402e91ce81b33d846b482128027064400a814f00c239fc02e810b003204c43b2876b0f3a1fcc149829909a213bc7b684a12536470c23384631ede186c00984ab1fa6415c32a8f610c4e08d411b82c306a23cb407180f11c6a3dc428380d886a305cc0bf8d68853339fc030814f002a20bc149c05d0216037c08092b31ee106463778061015a3d7473f805d021604c43b687d505263dcc37c8190852701840858e7f02621dbc41286ef002a00bc14c8f6d095e0a4c2d2859f093a128c2b98f6f1ee24c0c275863508e10a4e14c8f6d095e00540a780611cfe0174085802f0bda0a4c9598f7109d648c432084708527164c1498014853339fc030810b0262164c3b58015029e017494d829381be009c0108019005a02e4826920883233da4091c343076102ee29c8470802b39fc6988d33002a05743f640159baa018473f810b00420064098801501be03a407680e11e5a3dc471a84b30176020c7b9817302fe06440918f6e83233b0c3b288f9004e34c469991a71ad2035c06a82e10a05048e013850701ad00566ea8061021639fc098876b0eae) (ReplayFast.packedGroup 6 0x2df420486850e2221dc3ff887510760c643e18349068e04b45d58c5302561f042f6895512a24dec3a6824f06fe437c0c58dcca6f71b849c086cf1602173c5be84090d0a1c449c4887498a71b3c37b84d98942128c26c48378e522eda39ec6ef06da0f2c30f937b17aa1b3c9c38bb70e7a0f049c08b010832314c4f08403063e173c5be8bab0d0a06343888efd10ea21bc3e18fa5068e20dc102826f25311cf630f937b17aa1b3c39e8c53955a43b4527473d8c3e4dec5ea8727179e4e1c5db89e108061b3c39e8ae518a641d443d87110cfe1a149c6473d84fa0c0465a86a9171a144c29b8b7d0d0a12e438888770a4a1ffc26d873d0142117c15d90c3040a47945e0538d97823e5c5be53878c3e46349bdc61f13c20c7c38685d1176e4de42ea938716fa2eac0c6865d0142029c5568ff527022c04369937b105620c43e19075068e314c41b820515ca09bc18082baa6f7187c2ea8b7d13c24dec5d5465d897a063432e87fb20a6172232ec4bd031a1724418878120ea06cc41b85f50cba4e329cbc18d244145a64059168a6db09f4180936d0579215625e8854a72b0ff458050558e1641529c9c70723e949ee145927aa7231b949ba423f866608fa5abc68316ad461625a9184a267058c89945b18dae16c29c7c0790cb14e3625e84da8f8b1a0c5ab820d0f894e2e3938bcea71320ec37b538787f60ffc5808bd51fea2ab29c2c8330f7d4e0e2118a16a7030e94580537f896215029bcc72d179d4c9e29b86a88ccb20ac418886120ea19941ea50ed8d0e43b2921c073008200fc03883c706d51c6638c8f8ea19b01dc2a047b3863e109486644fd89fa20243d94ac395f62b0c1788a86912710944494c53863e314a8f6c45308e111463b48450a1bf058c9214481831a120283bc7050d3209e442a48858e0a09d433e885490b31c1c993461fa6f21c6c5d48723176a109c37093810c3e41d49c28889173617649bf461fa6f21c6c9c089df0e422f343918bb520ee109c370831f217a0f5c42c90df155609bc57183fb06022bfc65a82b90d5247b49bf82050a6e2efc4428b7b0a4a187a99cd33926e9187e36886810c3d4de683b8712a4573c8c2c85077a0ee465438d907707ee109c9c1922b0e3641dc3708ba9084e277c0c69379270b41d444487e10e82153438b865f0b954e0e86f9381975206344ef522b8e3641dc370831f07ee2e2c91589dea6ff4dd45c5537d8ce60ba283bc72307ee109c18f85d1173e17545b984bd13aa063483b83d0a6f706347d753798bb22e6a915d22b14994dde3308716a6eb1a5c38b537381e61d1a9b8cdd91e6e068477e536f84fa0ba29b6d2d305d14dae8388744a2130bc48845111818a44429b4d195176d4d9e13c9360a6cb06345365363863e0f5a449c31f0e06224a9b0d06d079d43b620090ed20db41b4388448b891618c2606c2691fed301e243845c8a9f301c2a78c0ca6bf12cc96050bd87fe42f29aed1df02b14d6e3f183d6a6b312cc2a04c078dde1c9c603503f828a062c82c903f0b8d092613082489127063c9ab85cb1123199c331889111254d5e212831f031e4c029aac18b14854d4e341874ea5f30ffc13a867d25f124e633b82f116ae24e46a253518e422eda915c697031210b49158716a69f34540c9534d9f4a20e2983c18f0e0a44949809306a63712fc98d534b8cee21529a4cf4101053e2e7c5882ca1df10a487753478d9a4c36199930ca3d709f48f553459fe24d0e95b86a8909b1844349884ca6830d54366533f833e3a3a99ec041007e0da28f7c17123dd4cee24692149c6f3cbc76281bf1c6d4ce681d8fc6a66f1c2482a5321a6420fd299ac3e30ce94cce2959331898a13c2997c1891db9067668a819ca65b06c46d3532b8502428a994c43d20594c9e0ee911c9e83010c02086249b8337047a184d71e814c963b4880ea6474af405e53218502107a97cd2f907a94c7e0c7818913e94c761fa83f10656107a8a6c1450dda45340e9531b8d36215298cc05300aa18c298bc67305751e8e11987a30eed424e8498520a62b07e41224299811203a40d082988c571844315531380ee20ba62bc02f0062315a988c5190e794c3e341861c88d700c42359238a61b0cd4019530ba07a3e442e5866707a5004e009819f03563bd46ea808f03354c2682985caa60f1f742e5866310c14c1632892b28f5f063453a462b8dd22182167c2cf0f5e18aa8e4c32d23914c06382882b1062218483a866507ad206623d88191685472613f91c8847b0a1411e8202a5fb010401e82c0a5f706240c789f2833b18bc0ce52f98d76215214fc0a70d120a7a97bc07d00ee0c2a97ac26906154bbe08e8140a5db115426752eb86ea3c82974c1a71db54b96140832b081a0fca85bc40d216d4b8e03c8077078d4b5e33e8f8aa5ab10f414383f0a26f10f489b52c3897a172a95dd2bd01714ae60d681af1b254a6694c808f057d4ade07f80bea56709a41e345038872140a956d2ad1e5940e60159038a17742ec1f752af9db206a46de52ad9baa068477a448b80aa122c01952aba04a172a954c10108f941e6336867320f14a8e08181eaa53709ac18a52878c5e0652942c07b20d13d6e1738f5b05d949ee19b902307e949ce90986568c5b1a4c23d88190c5948fe1e38366a4731894909821e8cd312f4334885520ea20b469552318e82))))) (q (q (q (ReplayFast.packedGroup 6 0x15d431547c9a0be184c30a904f095e12ac25993f5179e351c0ee93e70df20ee45ea8bc116021b6433b8bc927f61b1c33686c9149e27840f584090e2221dc83887c910820fd489c838b15ca16445ce86e9194a4e242bc8cd9037233d2652cca50d4632ca420ce7b08851f263098615209e12bc9fa86c7280246d21a3d05f0c26185482784af09664fd45e78d4703ba4f9c5ea8bc116021b640ef93fb073e1b1c8f28d0b10821a8c3e48cfb236a0d1c5a694018a0644e495f8442868f0c6c1fe83469a8f2c040ef861317821854556820d209e09b49fa84b3062a351c68553fba7f6417a9ffc20d15594fee5db86130c2a193c82786f927f34fd42598fbf15e1417e5e786c90c26185432786fb20be0e649fc8bb70b0e4fec9fec72b17a94fee5ce8bb703ba2ab42ea89e116fa2eac28f854d10214fe630a86131f4e193a9fbc2611ced4fd6309861527e701ec03c8652a7e34c0c288538b8c2a185c9c553ef8d920b7c16e8394a7db04546b64acb8e5a2b2a9f5c6130c320ac49f4c26304414f9e5e9872717a91eae3d58fd6a2d333ac61e8ccf01d205948b453e58df612d47e85293823a4a4a82fc6130c2a193c130905ea7c712d4329505fa0be194a9f0c6130c2a01e42998652a7bf19ac03f852f02a61214288518da31a2eda49cc27112714f7635493db89664eda9eccbd5179e1c9c5e94fb98e363ee29b4cbb30e4a2f2a8cad18d26d22eca8c6d18d17a21c7c5e9518da32a46329ebc4bd097e2db29eac10325e94efe9df8880a7a72b5c1788a9ea7a32ec438e8bb4a6434c841f753cf8e3a25029e6c55521154f2e2d5855502f605d494e859124ea121c79153c986ba0efa9e3c87f0af62d0a9e2c64b0c9a020a830c055009e131483052d7a5ae20b2878cb4716961c9c5a448c38082230a860c3330d9940a616c8d609ee704548784acb8e4a2f4a50dcacb086610c450d4acb959610d4515497b84b225ea240c31b090123ee1ff90c08ff323ec814447f80c61d2c3fc875f1ee611fa9e1c68708161c421c0c42507014f0625f83491fd613fa9dfd03d24414ef60d58ddea7771c7c5d952c390de414c96153b986361b5c9b050298dd240a29a5c6e30e2d43ae307934a920709e487589031f11442613c9108a76f18543098654a76b21dc2928b56a7671a0436a8710a6a7183c382827526a51d3e307868109721d3a9d8c1051f7d4ebe3188457235d4eb61338220a7570cdc14583f4a7534af405b4ddb9bb6068479c50afa15e30629d3ce3f1e7e06fc766516786c6097c8b350298d2640a29d2c68521094e8e0478032a74308347c7539f885a1c5a9cec041007e0d9a052c0a5165d48fe0398041007e01c491f539b83b6274a3e3c04b0f8d4e662ed8b9a9f631c147d85119831e446435e85c6a71b15340c785caa24b4e342e54fb1831e12fc86f87df105a449435e85ca9f33063c25f8fb10f0a40f47c885cb0d7a3e629c6c8310f12074a9b5d36b10594e2e2558490a7131a54314538783120f529c0c2a924314dee5a6936d8806278298dc29715594c3e215843116254c062198b20a5c31c6c526521b854203ac14e4c8f82da03c4647520b81fe0c428dbc5031659442621483d2a1bf09e498d502ba602172a7dbc4031f6d3fbe37387169f731c745e54ddd8dd22062629c72b176513f634780c52212147427e459f8b3e218a472c18b1fdd20ee2ec91ee906f12cc97048118d12029c73147fd882a1c4a3e3c24f11c91e863ba87a1236d1f16158921a8def477c0a844db856a3daa095c4bd0d12029c26d849f226902965d580a517aa1cf45a6812b17b22c02370c32b0e160a1c1f986bf9a2a06521d3c7ff22690dfe05e921f051a0fca095c0a517aa17540528bd5025617445db4273804e01dc09f412ba6f202945ea873d169a04ac139429b84622f22095cb7d0da60e9418c89e1080a04ac10283470f8e1dfc7c18a4e82572df434489e1014e0a441b686ef067a0f0436983a502562f04309873d169a1b8431286430c66117c5e491350ffa40ac9c4874515ca17cc2f79055268a36fc6ee8fb910e504ae4f080a517aa1cf45a686d102564e045808319225e06dc55642778e063f742a686be84e744bc55641b7880a1f12095c0a517aa1cf45ec8b4c814b27849c586cf0e7a2d3438580a5065604ac5be81b7179209cc556840b24162e748798baa84e72df4195870b081a4b9414081872532081410e8bc11756482c5ce854d258620b429291e4836f04ac052873d169a0db431381b7155a103497282812532081410e8fbd17824db48f28ae5107220443a241b782562df434288370bda1cf45a680a50d3a1b3c4ab895312aa2544370840b014e1c4443b887510f214943ff87a920e220ec3bf8c53171a1d14572827317824794104930f08c22eac25e84db036e3194078837f036506de37083a70dee05b40b481b684e70a1c053869d0e16184c82a84b709ba136c22f849f0c4a081410c829b1f1e4414079866104ee09cc08585270c52203c227873a98a704ac5be86cf0d0a102c38888770ffe029c25c84dd08be21e43bf9071106e2d0c5ce85a70aaa15c409481b50a372eac1bfc18b149d0d262a68fc68257173c41b40a5906e2c0420486cf0b9e2df4342871110ee1ffc5d584bd025a2e7409580a509b6146c2ec8b8c825b1b3c879412b8dc24e043678b010b9e) (ReplayFast.packedGroup 6 0x21d43e481770fe62c049e2820d01be14e46838cfd19b62df42308d411ef921d610580bb04261bec0ee8aad0c262f0430c864d04421b241cb918108424fdc21c8b4d10ea417c580487596ae4d341fc434d8416084c3258613178202ec0ee8aad0d06254c4ab86190c9a088438983f722ea2c041a693c5188a21d28bac6c9076a446c82fc56b06cd3e8e07f8d47a5923f0a63bc4b510991f6e3ed8c2d8356068463b495f84da4f6a426c26b276d207e309861927d120666858c2d09ae341a109d1c10426082c35480bb03ba184c30c8bd31782084c9d68aad04164f6c13687c91602083467e86f51a1a471463589e1149e2edc0ed8cda8f9302ec36ec71307ee184c5e081dd155a1a0c5ec89e1169a09d42e885d5176e2df45d580a71f3d13d625685708427184c05d861504d619549ed807f096a17445db900915e102ee36386130c2a084c13680bb09ea19543e4916d096a15c227ac0bb07ee2f543098bc10cfe254c4ab821304160ed41dc93c50df22c041a686a90a7a49146a38c1915590d361778309060a2ab4572820d16ae09c44af40bb92a62f544ab86131782084c10584f525220ed41dc93c5160202ec184881e8177084c27a83b516021be44a9895704164a445ea861317820e7c33686a9057202ec556834d183113d6109826d04164f6c354821304da18543098655096a12ac3e493db063a2f5433584f5231a1b745c68511149e2eac36385710ac2173c62889e122922df40c58c2919aa135c66746dd89ea184c30a821304da195425a84ab17a62f545e0867f04161b1c336860d149e1b745ce859107162eac8fe8b4d08023ec4556830115c91b7630a8bc90d261b7440c8baa89eb184c30a821304da1954255807b27b62f241058d551aa213d41808ae527ee345c116884d09e613dc06d8c62909b084c13686150c26195425a8d5927b6355403d895112aa082c34e9175109913d6105869d17aa18545e4895512a2184c5e0867f0daa084c13693db0caa125c25a8d551ab212ac6a885ef155a18649d68cff041201ec97a8503169a09d427a884d9fae338a27ac6ff01e205b48ba88e709ea21349e14cd1a72a2d32628c9570cda1b2491183f326f51f26309861504da1f22498d20908e11fd661b8d4f09ae35523e4c4af0ca919be07d86a8847730ac66f829519b5084e527821323021b241cb89e10fea24c41b3905f047619bc947820b236a106c5a684470f9206241729223072b326462881bf1971084e4f087f50d9224c41b3905f04764a3c3368a4f0426336c66f92291972488c15d8c2b052a2ab2109c9e1245227840ed8bb70fea1b24498836723de169c0eb81d912a64a3c08a903512a2255411d866f0cda185430c821305762ab420d8cc307ba02541ca82eb1f45330e65e8cc3052a30a2109d1ef0ae6185c9118cc3198a336412c874d093a128c668821319a924c64a987f5047619bc947866d1602106420f82bb149e46d491693dd040e047449853dd93c248a60c58baaa36b1b2430a8619072e460421c8fa384c20912337c6c90c260d8c5e091b517a908ee3fa8841047619ba19fccdb19c20cfc671466f8d920d8c9168c7d160108ee420905f0fea082c11d83070cde10349168fa316011f6e3ed8c7a9f4748a44f08a4f0d8e184c0ed8bc117aa2edc33f86d5210a21dc292861d08be15c422184b5276d19be105823b0fea3e8a11dc41b10821fd494786c90476107c1b3866f07ba0e549c4c25d1ced19be33686c907ea045490585b51ada09ac8ac423ba272210408e818704164fbc33783050fea1b2420f836704764f7c5ea861317822e345d58aad13c21b5425f85c9203340649e1505fa0be21048f2c1732545470603d8079276d417e947820b0d921aa4082905f248e0e6282fc6a90966184c30a905f04c2060437d8654a0cf33fc6988295186d417e30986150d5212cc0828261235619526a0c25704b233ea643c45f0ae120e66818d410686321a3facfa9040a0104947820b0d92184c30c906706ca1fd4420826302e204541109083206a0c0473b839520be111c880809527be2f545e0818723ca20e48298bab24422e323fac7f50416099c9ee50678c2618649d687f50416086c9f593dc8feb1fd41058041251e184c30c864b0c9a4eb492786a9010621d663088408feb1bec105928f040a184c30c8fa90d4e4eb45e08bd50cfe1b548f287f510ea419c25886c906ca05f4020866d057a086c0808082a36b19b415c8b01103f207c55644eb89d611c2841c6130c32010413190830441162630a86170b12124a82fc8410d9249dc9f591ef06c93e8e3648301060e0ad473b87c90729207e203881e9a8f082c4ab895301762edc1da8b01252219fc1cf866d10ee1ffc1a68aad248a0aec62280a10a5e14d45c68fa316f90d3643a87c30daa1b1c203820d23820d3205dc6130c2e12b405d8c44994b173c2384c3f83b62782420c6c90c2a18641cb8865230109de37482768f9319b415d8301088d1eae08a808d206919de25a91d48aeb35cc6b384d7187d0d1e6138cb309ae32b2105d3fb20be2f3c10583b50ba24f9a105cbcf20be351c0ee93e70dde184c5e08b010cee4fec30a904f0df2125c25984ab068e082c3e481dd17aa2c045a683fd0636184c5e086d912a2255430a8bc9083235443d58d551ab21bfc2f68ce301e205b438880d910ea)) (q (ReplayFast.packedGroup 6 0x2da60ec6130c2a193c426869d05f234d25e7c33d1f511e0e2b5897c8ecf499c0ef8c8b067a06ac0b2812e8cdf4fac40f8d4f052206bc054451b88b2359a230c29505e5108e17688ef05d50b3630a861905860b341258d1e8747038c0778c5e85372ef43918bac842709849ed41d18f0606e40dd8c4c817702ec30681d108420a6c57282130746118433686c905ce293c2128b4d07da1d9c60e429b88c20a6c0e8421388c20744109829b885e293a109cae50746074421080bb0cda18541098fbd05ce0a6c40f421383a2108405d866d04262f3c1d1829b86023072109c0bb0c1a084c364836706c60e8c0e884210cda0b9c176804f197a0a6a1d1c46103a2108410980bb0cda1b24309861903ba146c5a6842307464e744ab80a515ca18349d682e705da0d9c4aa80f907410e8e30c81dd0c2608941d181d08a3718640ee861303a22f6411283a388c2084c05d83a319fa0dc43068cf887431bec0be93c48537201420d41d181762cbc05d80a505362b940e8851b0742255c60e8301017623bc33782130df64fac36491ab02fa309e1b3841e983b084c9ec89158c2618549f248ef8c2a186412e82468dbb320c67041d18dba074405d84451839074605d86dd183a1b241098c5111de19b46a483a107ba2c04527840d13c22ab40e889150cda1b2430986190c1a4eb49fa892d05d20d9c0f590f71ee6309c66141d19932184c5e086d50dba19b405d860d05d203040e849158176029410986fb0d52193448a48efa73a23ba613c23b037206846134c998a362f523c1cc9d038a31520e8c1ef0a360e841fb8213149e2f544f08bb70cfe076c3888ce119ba21bc1ba878303a1314662893dd149d314619e866d0dba352410980bb18a248b464c860d05d1326665e8ccb05ca326265ec03f0c32185c04a81170065314619e8fa9067a146c1d082131072081c1ee84188f5f4c7c3d78996983b19b45e7c60d05cd2f262d781568dbb0a6c572451b8dba146a4aad3f5253525460c08c4e8a3718640ee8613044a146c1d18d028a3718640ee8613044a0e844a883dd0746278428d8cbc92a30e840ee84148c1b185430c860784c2091a1d0cbc918a21c4c1d043a396024ffc5e043a1842634f460e86eb017618343098bcf07420e8c3038ce317aa2f044aa8951175627840528a4f0dae19fc0ec81db0e2216c45db88770a9a1ffc2dc85cf1ab22df426c874c8c0f084c05d80a50c0e07ba5e7c0bb04262f3c58046078c0e1bea5e7c6c91a7a18541b183651f7a2f3a65fc6c90c2618649ce836306ca452c9f64c5198a232fc0ee8b01155a10144f04cbf96022f5420489e098a30a6c10980bb0cda1b2430986150c320d8c1b28ae5014a4eb40ee8bd518a20af483793e4993332fc64c83751989320e91b8cdc979f3dcc5e7429b8c2a186405d82c304960a6c2248d1a983f34f467081ad24fa488c6414bcf99520dd468b497d8be635ba4bcc07f01020f1a4b4c07f01020efa4b2c6130c2e48ea44bc17b27911fce30a8619243915de2488d66845f2f3c9fe8bb6814b02945e942138176184c30a826d0fe608bc17f892d209e4fd482084b309560efc2bb821306be225a484cb4d26da2f5244bc713112e173c6aa866b179e2df43fa851925a614445c648978cda2f5462889e1057e20be2058aac8427084c136822f125a0bfc9fa90410fe61b1c221457784da02ec117892d077e0bfc9fa90410fe6084c363835d08850dde81785cf105d08be3f985ed04261be437786150176186413682470d3a350443a9121017619ac36386130c2a01440278055112e24244bc897d0a2216444b2896908f6307c6b98d2118da35dc65784a3045e039c2bb8f7506ee223c36a872ea243350443a82130c961fcc30a80bb0c3209b4123912122ea05ec7fb90832792493c07f8cf91a2e4c6c6175121a242084c3f9864b22ea3504109864b04da3fdc1828ae4a24302ec89051758d8e184c30b8ca508850a6e14d8b2ea2432f241188b2e979318545e44d41a3721fca337c66d060a19bc17447f38fe62eda43ac6130c2a35023f9c7f304261be430a80bb0c3209b4123866d0c2621d417382ed01f23efc5788d418966497a43ac2131a82192c37c917504da19b430a80bb0c32091c3f986a705d203ec8c68c4b088a352489083dd0e2621d48d5518d82ea4b340a0512184263504325826d0cda1fcc8ba86a71a92185405d8619048e0ba407d8ff70d8e1b2489081270bd2034c4a99034a2eb350410986f915e245ec3544d4184261be430a861327f2413a3f9cbb704261be430a80bb0c3209b4123861310ea0efc6a08ae50fe62bc41a684b3058e413c353905f99be17cc69d4f7d969a358e2118b2e9a8309b405d82130df221d41df8d411ac617cc3f98ce69a8302ec22448758d8e184c30b807f02fe05ec578857109d211c23f9c6130c2a1fcc827887527621aa243ac6130c2a413c10983bd27aa040c0ee895723551fce03d8fbe8f9309b43098615209e217c354446181762cba1a6cd290be63372109c6150c2609b405d865500fe0f1a105c1db047502ee05d81dd155a254c4ab861317821864109820b0c9a0884325834d0d5211841da83b9188a1be4580853b020204141068bb7047617cc6864461841602ec109834d0d52192c92681dd155a25444aa895312ae184c5e086190c9a0884377836d0df6) (q (ReplayFast.packedGroup 6 0xe341c487cf06da39dc6568d5d2512340c17581c123b233aa02ec129006e347c025823300ba32b40ae826508f21d1c2698d6b01da146c61e44d39a3e0174656815d04ca00dc02584790e8e037c269451b8d92184c30c80f301ce03c469a8c6919d609a48a58c4d02fe3f2a269c4b31a3e0174656815d04ca00dc025877308f21d1c08686c90d8218541d48d6f189611646b391a723220de46ae89b31a6a03bc6274479892e0b3417383a984da1be49ed42e7892e1b2436086151ade1274625851a859b184c30a82e71ad508e613482df077e4564220906525c90176119875d02ea0b346ae823900ba34d423c84d3187a0ea463482df01aa009c0a844d38eba0b346ae823900ba34d4269807508f209a40ba82332566014409486c90c2618648a58fcb278a210a1d4c75d059a357411c805d1a6a134c24b817504664acc68f804b006e03840ab85b31ade05a41d444d388f209a48c644798c2a185c03d80f9020e03fc6348d6b187a457c27984f70aed01760ba82331a3e012c01b866d0c2a185c17782510f4a0ba40a880271792017403d80d101ee03ec2488ceb1ad6359c0b284d280bb08cc0ba866d05de1e941748151004e2f2468f82510472012c3db803700ba33ac0b284790e8d01760ba82330cda0bbc3d282e902a2009c02e4bc981be03cc06b85091ad51e965e480df01d603943d28c3c9793347c128823902ea08cc02587b7006e319464184790e8e05940b48ceb1ade2f240f944798c26185424b84789907347c02580370c2618546418747092e4b02641c17502ca07ac6754c659a3e094411c87b727ea1a7417c423982ea08cc68f804b006e184c30a82c3047234d412882c918d2054401380d500f6037c07b80fb19d635ac0b2874705cf128c6b786f925810b360ba82331a3e108417382cd058e31a469a80f9109e02ec13482c308424bd41df90b7261d0b9e68f87b7047234d412882e71ad61e7e07986a305f10b9e68f82391a6a0944336842105ce1edc309861522f231a407284b308f3495c17c423984d205d41198d1f009600dc1e388751ad608e437c8d6f02d2128c1d4c2650e8d08e607880ed19d63f1461e42339a3e08e43098615046605a46b786f9096a4b02119c03704ca11e41c58d5d02ea01441b6804b0f3e09b46328d0703ee478c1198c6905860b1c06a8d35002e02349648c3d092e0ea43a34c6584da184c30c80412522020c9ed84971ad61d1c07680f3187a452c69a42658c26186402c824f04a2341c69a93eb229621d41328c3c88f305d402886130c2a01ec23c824f04a2341c69a9083209d11e606f807b071635741b6804b0f3e184c30a874725824a4437c8d071ade07dc25191e31ad603ec634423986da347c025879f0ee600dc36486c10c2a32b41ce815d021a4a240a58573136634d41288d0318ca01ec06f8cc308b21d1c6348d67059211e411c4c659906319463481bf19d5340e0ae810d029615cc36486c10c2a01fc0c184591ade469c6b34cc38d921b0430a807b01be03ec22c8d410e8d320e6328ceb01de06e43a38ccf1ede35ac94f8d0298cb07cc30086031ade35ac2519372936726cc63480f905be419466781b9189f3f5c67549b3837e231e675880d82fe4a8a3e7c2690c2a186412390d51cee0e3416e836d1aba32b463481cb25111e7602580491a3e0e3465642658252353c0d8826504d220343c680a10e261e74675817f02061f3c0ef90632516341c18a8297068a231c8d547cf820605fc6b586c90c2618541da83692582193c62f881f118612d434e83011ace35bc2f7852709e613dc7c68c6884cb35ac134881d0f1a1b243ce8ceb02fe040c7e592b31186099437786f91ace35bc2f785a30ae615e40ab8cac84cb186430982650442185424b8875209e493c6b588c31a051e760ea925b03d11626645836d11de347c3648615073e000c64c82311a0e0d9c1a189b2846f040c11b8375248e32b211bcc8304d608dc03f807100d2217c9db4237873e313c1cf87cf0b12341c0fb92710206000c16182530c26185403a84b3095612d46b58d671ade1bec2f7864f0d3a1e7461e823701ce1e969408c68846f012c3a480d918ca1e9411b479d8096472c1d4879d01b2319411bc47b046d313e13593b7189e1bea3e7c26b0c26185430b8497276e3f4437d86a7030235ac24d8d67260616bc80445898206094c1cf82290096184c30c804104c6452c64c8c3d02f200d41d49013092e1624041918111e90ea607680e11ad631a40278d1880070ea40018ceb02f24a8a001cd731eea320c66182530096184c30c83af0f9e1f4c3ce8233000607dc82d8d0701d2452c61e4f7582b605ac0b78ceb189e35ba6bbc04b1a0e49c40fb90429ae70ea41b683751ee632b2661c39f092e184c30a884d1fa21bec3538d6b093649046b34589892e00fc0288171109a34642c486fa87530e7c309861519320ea41ba8cad1986125c4268fd10df61a9c2c4c5891a8335ac681c49b1acd330e1cf8c9907520dc46ae8cc319d6340c6458d070686059c93582530096416c3e98d1b99060ec2681c0e301d231a461e82df011a037c06a4cfd8b12359a661c39f19320ea41ba91e51959326636493eb06ca49da1d4cc8b02ce094c68381f7068608cc3ce87cf07510eb61d68c838dde213425a86f51add317e24b884c98a3023490c4c4d811a) (ReplayFast.packedGroup 6 0x43c0198ccf011e04d2003c08b0ed6014402e8d4302ce001c68380412526333c0878bcf025d001e045876b03c234d40018d6b0262016c028805d1a86059c01b8343232e04bc667800700224a4c3a3803d0f2e30f414a820e83c3014402e8d4302ce04a464c8d070686465c0978ccf02164a4c0388f6927de0542098c05d1a86059c06f80f301ce03b40788d3518d230f46758237011a347c16e80d48117000c6b58799011603cc07382651a6a035e6348d1f0153097416e8e76811700dc0018d6b00b601746a1816720b6012c68f800700ba350c309808b201a341c1a1889a811704a43648615067a0d9c8d0836d1f79016e24b84a3093633f46b7400380ba350c0b38129006e1b2430a805b0006333c087808b067a0d9c0978c990ed61db469a87bb0faa02a4634804701ca416c24b91a107620db43778fbd1a3e0b2460e40a981f6000c667810f00ba350c045833d02521b241b3805b0c2a46841b68fbd1a3e0dd465680a9248e33aa054c003199e043c02e8d4301160cf402d91a102521b241b3861506da3ef468f8375195a012c0b3812f0eda1f541d886ef1a221e3464c8d350ed600dc07781e920b617b424b85991ade05dc2c385c28117000c667810f00ba350c02d8167011604bc3b58d110f761e340548ceb026234d407791a103c20db40dc81bb195a31a4284917901f6035c161802705f2054434e892c826301740018ccf021e350c0b3808b025e1db43ea805b1a3502a602e8d4302ce041405482371a3e23bc420817318b902a67d48d070006333c087805d1a86059c045812f0ed61d5c69a80a9187a0a5404440a9815203362768ff081533ea46838003199e043c02e8d4302ce022c097876d0faa1dac3cc805b0522458468f82130a861832044c08901d602a2045c05d0116350a001c00319d6180c0f740038006038c166400380ba350c02d800301930cf4045c3431f52341a02dc6130c2a093412c8d350d4e12cc329400380ba350c0b380c903c2022c6ae81e90c2a186406687550f7204c402d88651a3e000c1618f6918d206fc65692b112f9016e02e81290d920d9c6838d4302ce34d4173805b255230f202dc037052a02a426f88c5001a016c3a342e78cda389415d413180ba04a43098619193234d40988225201a0a449228d1f05e60b0c164906518d104c602e81291932350c36486130c320d9409891a10216002c42b8135987a02a414893ac82630f74020866d0c2a0db47de8d1f06ea32b4028929305d21102066c05d1a86059c3b48134819301746a18167025200dc30986150f1a1e3c68887d10192341c64c8d3504b23ea419e812f0762001c377874b092e3fca064c78d1a223d1a045c1c3059901760988d35075233ac07782e7019a022c02e8d111f8219b47128c3d019202a40058767057626621d4c08b03c704140f142e7819a022c0d58e2518790b367b78c6883bf0b7c832413190ea022a066c08b00ba3f0466780cd187a069409880eb019249e2066cccf021e0bdc045805d1a220b34675926302ca04bc19e81df1a0e0b9c066825502610b9e04583a9020200f46b782e7093a05d46b3826d1fa50bde025879d0fe6347a166c08b0202078e3048fbe819b022c066813190ea34d2066cceb02ca333c01b80ef0e961d7c0668c691a660b241658d1f1aba0e243f940cda4b2022e02e8797006e033468f804b04ca022c69a8251029e33ac0b2813105860b24634928303c6053c0668d1f011634d4128804b046600dc61e80c922d1078e0458d35019a347c01b804b00ba1e5c1328251029e33ac0b28d6b046604c41648c6905861a8c3a5880f202a13cc9248526826335ac351823320150326309861905220a548be8d068117231c0988c69011630f4043805d0f2e033468f8265009608cc6b58fc1006e059433781ab1a0e0f14127874b0f1e1d7c06481c3059a3572064c0c90a2e078a166c9b3037632b49778cce811704c4634826900ba1e5c0668d1f04ca012c11980370c2618648a580ff1a0e093c16682b509b60c2c66782c301163f5c675816503761d2c3af80c6859b1864309914b1a0e04c413480cd1a3e01743cb8d11025219b43648d4f06d20d148c482912432023c667810f034e04bc0b2815d19d632b49ea885b05d904c602e8797019a347c1328d11009e0b34683880d19d60594098803d011a40d40858c4d1a9e0d140d6812e826300dc0668d1f00ba1e5c13282cd1a0e093c119804b101a33ac0b2874b0f1e34447e08c3d03560bdc14880a9001604c217bcd07049e03e4134830b22b20b0c6ae8d77109e02ec2199002859b013c134805d1f82184c30c804103be08848a5835b067a0a4461e8d4f0362137c93c815d199e4a4c65642659ad6184c30c80f301ce03b469a8c69187a31348a58c511a9e341c1489188819b08cc6b5825f1cee033407980e71a6a0b746344233892e0b32066c0cd0fe60e34656815d04be39dc161879d006e1d2c82d87b90eee1f3c3cf8d34819b097c73b82c30fe60e246ae838d195a08cc3bc87770f7a1d841328d3505ba31a40e580cd09e613dc9c58d6684cb097c73b82c30fe6184c30a861904aa341c94882210c9e0a4434e82f684671fcc1c48d5d071a32b412f8e7706da19b43e792891a6a0bac0e081c704aa33ac6678d0701ee4a7c0208d671fce469c6b7405d8cda1dcc02e87f304be)))) (q (q (ReplayFast.packedGroup 6 0x179a02fc6c70ad216442fe85e2802309ac426885f00d24a8a003c0010ad233c4073800718f60304000866b0d8e184c30a861719ea05a400884f30a2212947c084710ae6163c2ef9209193a02ec0cb8c2b021a06c40438ce307ba339c37e81cb22ed004600380010022017636386130c2e12bc498401199e218540008f2319da13dc0038c7b0c26185c61581b1095e49d423885cf15e22fcc5fa867f0daa45bc38840078ade0002001c71b14e1000600380010bfa33aa000c0070006322c30986150c2e15ac6b78001092e128c24e8d6b1ace1244298864f209e3e9a000c007000217ec6b540018006322c0878ccf0ad600440018c8b019231a40718d6f00be32b402e80d70006322c0648c6903c2206c0aa88f9000205220f0cd6f000e17b42ce4155808e185430c881b1042340447c905b029a0524126836d0016091c063822b1a3d017e0018c8b019231a402380070bda185430c805102e2445491185730b1e30f402f8d67006a206c27b874d0fee3404241915f049a0b0c11682451a3d043e00880070bda000c64585fb0bf235ac6b784a301e2078411b8d4305ee05ec9338d0724e209746568115245a0d742ce8d4f0ae6068c0aa88e7071a043a12ec1e1000e17b406b859c846f35bc6b584a3000e17b4119c6f50b49078600385ed0006322c01f90950f1e07a40d081e7187a01740dd8cad18d201443d5405f800e17b4309861500be167437786f5092e4b046a14011800600446454131809e43fa06bc6150c2e15cc2bc93031acd022e25885c280bb000c64581b9037e333c0648c68800f01740018c8b011609946758007007e19b430986150ad613b46b78c3d0be62ecc37d84b310ea05ec933904f04da34d468382bb0a72020c14a88d480bb175c0018c8b01160994675800703ba1c4c7f88c3d0ad635bc06b85f300b9035e045800319160d7495f8265245a333c6758cad034217cc0dc898e8117001c06b8003191635ac0f08d6f0bde2ecc37d826d0116175c0ee871306ba225c43684148117035c42781e1000e35ac6b785ef17661bec04593f5125a07d467580031916499c9388d0705ee1344078816d0bde128c30a861918ea169435188211a6a416c432810f849e347a045c08b03c235ba045cd6b0946164c34e800701ae1c540018c8b0c2a186442786a90bde022c4328bb31a3e1bec933917b1a0e49c4675824f02da03c40318813106614a439784d10e1a175a003c0d7000e213c37786c70c2618540f08d6f0dea350c960826d0956359c8b18cad0b224a52003c0031916001c37786130c2a1bd42f78d4326be35aa06bc6130c2a043c377864f021e02ec06b81310465035e08780d702631c4c37780031916184c30a856b1ade1bd46a192c106ba492a06bc003191615ac2eb8d6f046e35ac2f78003191615ac6b785d7046e35ac251866b09e2134434e810f0dde035c309861504ba350c960806d0956488c6b38ccf031604c463480e705260f0c29441318006322c01f808d02620b9e08a903484bb000c645856b1ade1bd408742338e461c6c4fd410f821e179412e82330bad0b360bc90088467000c645856b1ade08cc5d985ef0be635ac675826582f247a2119c003191615ac6b787130ae6184c30a864d0c96326c9e5835d205e48b40858cad189608cc899425d821e179c0018c8b0cd61f34830852b04d6483c12e8bb3276e414492d425d807e192c7fb83a0846f14ac2f3410f81764da405d810f13aa1c944ed420fa2aa4f42087c0031916043c00341e1800615ac645410f85fe035c0018c8b0c2618542c986fb209e12cc2558d6b1ace17bc0878c69197a4d5466741318b261b1c917410f8cd6030427b85111705035e0018c8b173e035c675856b1ade043c08285ef1ad5043e0018c851915035e0018783191503260278cbc80bb1bec5d9405b82f203f40fa401182da001e2b58d6e8007001c001814f24c6035c61e8ceb1c4a016c69a80ef00ba350c0648167021e35bc9588cad021a0044099410f821e001c001814f24c6035c61e8ceb1c4a35ac02d8d350be21aa48c7410f800e000c0a7926301ae30f47128d6b00b634d402e8d430bf2043a06bc00701ae000a087cd6f0df61aa435186f51795016e003800300b630f406bc1ab029e33aa02dc05d1a86059c30a861901fe035c11b8d1f04ba091c02d8841026205cc62e8d6a81af001c0018ceb24c606b426d8d4e80b7022c02e8d43025232646838343000e059c01b86150c32014c12e824706da210402d905b0fa60eb202dc0ff007a185424b805b010635ac6308c088117012c02380d6800f01746a1812904b2095c69a8c991a0d000e0018d6b00ba350c0b38007195a04340458c3d019204bc3b580110f3203cc1328d351a3e210447740c980ba350c3098619067a0d0c1a08d071a9e0adc112408b800e32b408680031ad601746a1816701da0044064812e802304340248d6b00ba350c0b380370c2a185c3b2876b11f2416c24b849b1ace124c2b9814b06da0dd43068d1e800f000c6b5805d1a86059c094803700a2016c04587d30ed604c40038c69008e1d1c3cb810f1a0e0d0c8cb812f199e042c008820f026a30f414a8d350b120eb209ac6190c2e00f49d1410f800635ac098803700b601746a18167000e31a402387471f82022c3b580510c26186430b80411f520cf4097810b0016) (ReplayFast.packedGroup 6 0x372c0d28ee689a7134c49785d11299134e038806f0bda07b401e8019002e01d44a688a103b6175449481951236062c6388da709ae029c77288cd18461522256d06b0cce4462253c18f0d9e12963428dcc868b0d14921448390b2105223cc6cb0ae10f3676f91451d650f1632d85c68747365473481a11cb10e360b58e88868b0ca499e433f80a6013c33982ec84bb190c9a44239878a13dc8494235894a47b20fbcae503bf10b456641818e0e1c2c20c41318ac61b32097c335024d021e15490b080af015c043800703de3272043c00700ae17f464e405780ae17f4043410f95fe1c6c57e408783de015e043800701be1b1c33686c90c2618640ef80571972043c67880e701e6315466f804f011a02a409890f72296313466e81270522338c1f981810ad633d40fb82691fee04bc2558ce7073a33b42c883cd06f215e458a41f799c6210419f86dd15d2100c4d5410f810e08d4003825d010d016615a80cc80af001c02b8cf11c4a021a02bc087000e015c02c80df0c26186408741df810e001c02b805901be184c30c81f7047233c4087c0e701e6315466f81310192452c0ef810e8473021c71281f7810e001c0fb823904bb04c462a80e5068908e60fb8087046b009c05641f7800e32e404380df0cda1b2467880e701e6315466f80a921ee313466e81dd19c60fcc0978ce7073a0de41e68b188303001c66d80a919ba07dc02c80df0d920cf41b1813722c21e548e6838d06da08e46734131807a186430b8130810f021c12e8181046a03ac0038cdf01be32141d0423583aa08d2126c6c7049a16421d0c6c7190e000211ac18104ba021c076800701be000422f86c719e207cc0bc8570830308d404380ed000e33c412e8180846b037c12e8c6b074106060c082348743021c0758007068b075466f425d8bf6021c07680070bfa33c2126c4a71895021e0438007185609742fe824c84bb000422f86c7030215c2126c007185608d606f81f2810f001c61580df0469001e003808703aa49b20aac2df22f1021e00380f101be19b436486130c3200f48a5824d04ba3134685804f011a02a46aa8d25010e0e8c66a83f307420b9c0aa83691922357c1a283cd037a287a1d1c6190c26452c6859223192246241488f6a874303c41268cb3000e09740548d25189a355406f866d0d9233541f981a3025e357c1ce8379079a26e2097c08d02a9021e078824d0c32001c309914b1a1609740548d2503ee013c01e808d206a042c626805701be1e543cc876b025e32cc1c68086825f355401e805f05ce49bc6488345025d0e3602c80df06f24732126c00703ab12cc12641478f46051a003c0ef071a0e8c07892591a7100060008569000d055616f80d4810f035416f8d5e800f001c00086130c2e259425784710ade1344277815504d6021c0ea83a1192a06ac6234155800212bc4b286130c2a0554354904e82ab00044b284af02a9075662181ab1921021e000808712ca001c0ea845195e227521e1c5110bc50eb629c93f484bf19b430a861904be09141238fe30712041c85442e780a20b9a1d4c4a30a42421c2ce43a18c2618549db86530dde1a7463a438d81de03a461942f982da057c65b42f78af21d32179c04d00963482149c16b1a9509760788c6e821f339c66d80a919ba07dc085808d01ea31ec363866d0d923274093839d06f2136c8e68ce306d20fb43b28795068a462409783ff15d1001e0038001029e31544b2810e83c309b47fb410f8ad2184c30b84af08e2134409a86ef249a33c4027861519ea2bc437d84a3209e1a7435480f9235613bc0ad8c2b0b4a03b484440878c26185c2578ca4802317bc5d940078002001c0a7801080bb31f444e40118c2a13cc7918ced09ee0972003c0070002004402e8ced0c26185c25284710c2a3e042c78c9d09de134461583c50ade1d542288c7a80bb00044b280010086184c30a84af00ba01547918f810bb2434c32a87c91935017633580c10a22184c00084af00861854452805d0caa1f246778001095e184c30a8653114a410408186a880bb0304336826b04c234dc69082e90592269a008c0070002017412e84af0022038407281e1021e093461940118c26185c257847109a200443aa83c5052500460088087052725940f040118022184c30b84af08e2134430a80cb0eba3f0405581e1020a0a4c7df81f300fa33bc32a42938c26185429b860b0c9e413c37d41e18c26185c257847109de310a008c4af00860b0c9fb81e11a4a0b240088d3883c30b0c9fb84af021e09340f08035185e0b24619424d8c26185412641e18526041416193f70c2e184c2578471008e343c17b8d1304b20bcc0f08d2885ef0414309861502fe413c99381f2852704143b486130c2e12bc238804705920a4c29b86a705ee3efc69642f784a60bcc6358d3a85e712743f442938c2612bc30a86530c9e413c7e882671a5a33ec7a38c810ada1bea12ec96519e109363538fd0846f0e343f9405d800e11cc060851300b908b6200871080bb19ac28889ce800f0004003814f045a15a42b7805c845b30ac2b787da845701a40f641e18c1631aa0b9c1791f89055637d81358c261854327884d0d51043e3098617095a13aa02fc051023a04d2003c00112ca000430a800700be3c8c7c085d903dd017e060866b0a2217f402f8173023a05440cb80d790da)) (q (ReplayFast.packedGroup 6 0xe401d867f04bd202e33f880b0f8923ce2e8894a91d7328c46348e1a6fa144246ec035007644d246ac4030e5d233635e83d49017238401c803b04bf1b54310408981d609444058088802f005c12f42e7802e0b9a3e4c0170f91231e00b93c4918b005c9a348b1802e4412245c0170915229600b930c8a77005c29d476f802e1dba450c01712c5227600b90b49137005c8594883802e469243fc017220121d600b8d7890e3005c6934867802e35f2432c0171ad9116e00b845a90bf005c622485b802e412a263c017098d215e00b904c906f005c81a481b802e3f8a019c0170065020e00b80828fef1c2c0cb42f782c60bda3f9c6990b3d1fa603481ea8f9f031489247c7813a133a3e2c6d51f411ef600b86c506720cdc14091048f6f1b1c361935c8753058c2bc84f707511eae20490ae8f4b128c64747a3831a3eda009c1ad002516ce13a85b28c370c6c30d479f8852240a3cec4291f311e6601c87c68b3f1b942cf47978e06437a0dbc6d9036d1d9e37687668d0f19c483c41df886a077a116c68704591e5630c90c08f1b1a5c9cf47838d2637723bcc72326f10196266806483e310e40f8477780f64f823b9c0fd1f7d156e2ad8c068dbb155436e47438e061d0a3b6c429260d1da638292f88b631bfc2d847678a9a40fa055c4b31eb9003e33d931080130d843e2400589ae00243aa80ab000a003c00c44078816101c4db44d389a6102c2048a868ec310fc88f475d88061eca3abc3b515f51b8e3718bc30c2a1b9c59486e5279a2e5a397c18922111c667fe81308c3b1b5430e46fd8386072c75c46dd80aa01442d585908d4f3f747f5887e8cd318e47de465b855618a628686748b6b161c86d412182ea04841c386f68af7000461d84d71abd15b619491128a8b356c8cc4543802e20da269d15713591196227849908c90a8e26b82a2868b023c0ca434380f601e432b42898dbe1a3423d81f58c5215ec27c414d8736449c1cb414984a60dd41d792df029901c62ac819480df058c0a440658512034c04f4041802e09ac041403f802e346201ec39710ca0e6200cc03b09ae127c83e4017807a00641a283f7002e243426988dd04f2196c2a186d50cfe1c4443790531f4a24a488c88b0807b005c00c854509a6220c56f8952802f15144a9886d002e006401f80411f3a134c195923f081a237446682f100ca250200bc01909a600fc0208f9d081a16d4038806f002e03540f581f50bba237445088b1123e031470f803f007a36140d58dee83eb00640378071007e01047ce81eb09a610342da88dd114223cc458892f085e076c79783dd068501ce6d3801b9b3e06fc6c0401991d6006c00c894d00e623342038f4103e901ce269806f00e6006c18980190ada106497e461b8dae0ff49b340758ce613c2021c72b221900760e181cb1d59006e475854512a6019402080430cb6006c31289368037251403980750c361954353890d09a6006c00e80750e5221b449785dd0cd24852353c67f09a623741fe8279221e4ee2334c5db091d196e00c894c80cb00640324207840e17bc2f98e70840f3a542fa8e7280331c4c00c840f0cb6134c56f84d30036005c00c840f08260a3c2da8f410e0e01bc039807511064edc10341f38356067c6d54019803207ca329c54d0789006632d886d082200647a08945126e228447588f3119a1b4c18c83a5036d081e334865880330fdc7a081f3225e006431c81f589a6237449b88eb119a24e44a0401983e61744038806f03ea134c32d912f0b6a3d04383801900e601d435383db08760f741df81510ca6081c334c6a910e619d2103c01709a601bc06a803f008222c447581d1040d0e76198839c868700fc01e8d2283e719a41fb86a7082a077445880170032064c475890d00e201bc2e881f30e0e24a449788a103b60c6c210803f0082063c76a83d11ca20d0c3f08edb0e824b442a585c68d4f213c32d466f8db2445a334c65b09a62b7a32dc54512a5183638186688a8b15144a6860d0baa246a306cf41126e1834466868309a62374138860f0d321c0401f80430ba224bc3918945253a24a449184bd204a2172306cf41126e175448d86810c1e134c46e86990e021c4c89783f7121a228413c86691251182e215886720ea222443845b387fe083438c83f88aef0f6c33a456d89a601bc01e804100e60a0418982ba8a8b1c3438d93cf00ca2512298c3190a35134e26980430a6200fc94e85450ba23d0449b85d50aee01c403788f31246246c49789290e4a3f744a08831184641d446681f5114215b485e820d121a2f6447545458a62010c01f929d0aee134c038804100e615142dc84430b9e1b2c37d8fcb07ee25349e78923123624a432090f30daa24da2c4c6d521e515de2c484d30aee253429889370c824f3a2c4c577129a14c4021803f253a220c36a85890b9e24a44508923123623ac20490f28b13134c2bb85458a8a25322bbc4d30ba215dc392892e8aef14c42e885d5008600fc94e888300e201bc2a188eb1282308c46681f5041a24bc2b6c03d0082248c48d89291142153405388110bea36e22a1cf41126d14c626989450e3625342e885308a6f012480041f1a2720cc40f88241196114c64a284d30e4624ba28dc60f213113ae106890689a7254c45884d3109e108421e843f114224344798403063e439449444df9ce6) (q (ReplayFast.packedGroup 6 0x14745284d079a0e38aa68dc0ed01ce360a68ccdc901c238aa689c0e901e2038c6c34d0f88b21442683c6fd1e95340e0b5815f1c9133f65178427149d33ee131826906cd33ae07480e31b0933564a7871d12ad325664a8c538e4e314a658c69d19612b7650b8ad715aa2b743c18ad2999f12bc22982350c6a1242647c69d191d31be637893299872aa41788ae0979f013c952850f179d32f62a485050a02019c5e74cb79ce239340df8df4996703440844cb1a7b23ee43908bd0919f237c17888ce995b290c3958a4c994b1a74117c20f045d32565da872d17a1323e6dd872b18a931960b28c64991737ac72881bf1c89321e28c8b82990703947154c819c3231e60df8ea698e317c449c4c6980a631a2637c72b129d31ae0238e06829703940758d82821b04340a542f780920bda634c8a1006607e41b44c6582d2057475d4c5d82be05b47274c5595420bc456c4c518b1e0562627c14715c931360bb85c296d31c2c383871f0e4a1c8c5b5836f16d10d0665c8ce118f60d946718341034e26b2625c66b09e131166e581a91dcd0d661ac86cc8f6f16343db412384ae048a43ac33110e92b2621a84331591310e4c980a7142121a61d181af10d131067118edd038a3ac261ed15b135930ee0d381a91b150e8e63c83a2985f3a8476f81bf1c25308e61181c9037a071c6fc4c23879a06ec0dc8e0280170b240054c1d937e262c0c789d29813288457a81db135905260b08148980f36146f781a51c192fd66e98e7d034a3bca5f9c6a316ee2e1c28b8bb0979f11744504005893e00121e7c3cf0fc21d042ea8c9b139a2f264e88fdd13a526e65ae871307ee26e418b898b0baa274c0c783d10fc21d042e484bd13992f0e2348032972b0b0c2204b5d865626fa5a2c9d50e56277a324c72d13a9191e3238649010526e619489b9221e2d14216842513792d164cb8427130d26e62108329065626244dc8433109e272a58ccee51dc617bc2c28ee6962b063c8298fa521a23e22574c4c71fd12b060bf81050a85287e13e8a1d8c2619d250ac3010d5127c62aa85a90ae1270615689b783f6087a4d9c16902da05bc73349ab8cd6144204dc09501360baa412c623104a45c22d1c055095607822bcd1ef0b463dca0c8c579021a06424d3ce0d1db206fc74d497d8a3220424b2ce5b1dbe06ac6d84929805224a24b1c18d0789254e3d78a38929b062c3f949459e2617d477349418a3e204249dc1a5034239aa49cc4a30b4924de49a898f26ca28c249ac9351382062c5ae49358312063c4f849318b7e4ad2497c92f1e7a17bc79d492f8bea17cc7bc439b80a2014c1cd4929804e0cea130c05304c2020a493c56b23f10a6e0c683fb24620a6a0fec1fd0449248e18f83c4920f09d49b1485d90ba370c79f81b11cd5217648381ad10b901be2bc806e8c1b0ffc306491f923e2b0421a8a1c923f10c42198a14923710ac6b140c7831a031a48cc9190be617d47bf49199e9a17bc7a5490d805e00c419d460d84ea1a24306490b85c6356c33a48cd9f2240f40c690570b8e199c4664907a77a3a2a481d1651d6a211a47dc32d044123ce06e80db005201e412148e9828a4492465c077077d217673581af1b2d10e60d88dbe84831c0c95541f1850e10e4120913903e23d6c04a82ec8f5b01fc86747a184ce09b41b347698a660c1435447578b56169c5d9470186ba48b225dd2bd09751ade0248f9b093a3fe234cc163093a15e42ce45a38ada48b2037c1630b4624ec037451b87e647443648481867222c20a3d30f158e109c56640c7a15a06da006c82d106241d43b4400b84a21e843af80c7001600340a343f984c60d8a1ebc31f031a0f5a14dc18d0a3506de14d83f90c720fe4481870107ee0a6c44388dd0baa2dd44ec8481225e2f645528af9110e23743d687e1036e1c5c330864127422ee2240c88711ba2d14474851a836f1adc37386e5164e2e542d58c9b223619041cf8af9177206dc2408aa5225e2d121fcc9030e4a1f844ed83f9154e44bc7fa8b4709022bea1fcc903110e1c944ed85d516ee23745e1870107ee0a6c3d687e10d120fe405386990e2e23cc33082a1041a18d45dd47018e26240a371d1c304411a660c688fa87f31c9414d87e10dce1b945948b970dc6326c5a383f90ead146e44387e107a21af4465429b8536240c44387010a36217430a872317322d2457093cd0d323fbc595485d8e4623745e24701910e1c8c46e8bc512060a6c28d88870e461c1c30a8b9912922d242aa93cd050e1b345958339066e1b9c44193751711146e383909f110e1c8c46e87e117322f144ee85550c2a0634862429b9206221c3918725179623743f085ed0e2a1b942a693910e2e197c34c885d10562f148c58ae10e2627741fb829b120e2d2214dc70117b207c457e8b2b063218cc28d829a920f06344654903920617b438a91949207240c31c915492071c7c44388dd178d23ce6208b4691d32d140c689d891bb1a449a548cb878a0f4c35b9376915f096c98a489f89661522400c40d10012156262920f01f23e04288483f8e062152405c13f005a087a401c80b1269097e4798927006a00dc44f825f126a20fc2e789191196200c3c081b5031622ba465c68511b920fe44f83f70812100c20588e91216232c400c21d1f2e0a0494c92e484bf19fc12f883f100223742e7891884bf) (ReplayFast.packedGroup 6 0x6ec63c4c6b9c3206e47044c07990e2dca434cdf710d216825face351dea0714761404181fe409c03580408edb15343b640df8bf2037a5a7c2df1f19189e31389dc931f03fc02040df81be194638985d68bff168465640df8ad6037c2fc869d0bfe15a432882b10ca718946b1464780da01a42e145ff81be17e461285510e12194c2f185ff0c523584171884e8bff037c2fc87090aa2309434e85ff0ca64aec3238b4f0b42263c6598d32931f263c3968992969f037c2fc92049093143481445ff896217fc3d685c28c4f1c9c4ef40df8ad6037a303c8491a7206ec0dc8e048b4311fc31385a10c0e3202137c04f04dd269e15a92b68ca71a7430a861327c5191e9538177096a4b32313c6a308fd181e0dd81b90d4638222d0c6a308b911fe4d3847f037606e46fe447f9c3e0714756426f81f2010206fc0df04de43dc74985090b7a16e40f7847f0c32184c3648e6d0fb64eb437c8367139a275c4d68999041a206223fce9304de213c06f87090abe1b3431483d905c6025c73e8414879f1a8c699426f8b723a4c42780df0b7a1c2434e83cf04de0c3482382db05ae10542af85690d9a4d0431286750a16301c3b7426f8d3a16e42de8e9304de0f3e6fb87770a9109be749884f01be0fdc38488690abe15a436683d9082a47dc1a78adf26460c5c2dc85bd0bae07bc427842109e616fc34e8065197a39dc174826f08fe0f3c5ae447f9a2634cc3518d030b4207cc5fa92eb1b41117675c8e2b038a3b9217ed2611921037e2dc80df10d207742eb40df9d26213c3848e95225e07742af85690d9a037c027850d0a1e18a4078845d0506229206fc709109e3a5489781dd0abe1b3418b842107ee037c4e989bf183a194c4e840df8d3a1c242de85bf109e3a4c74a912f082607742af856905fa1b3427985b903de0fdc2c98b4f1d52110449482c304fa21646a482e90a161404100864718d6350405082b701721be430380df1a06189c23f8c2d1ae6076c5918b9f0ece2e426b9ca411476290c32e8a2688ff38ac7aa8d731e9e11fa754c1dd0abe1b342b485bd0b7204bc1c783331d5234cc2a485010a0a01e41558ec085fb0a9c15886750c4a132c266850b1d8a110417e82db23a93b16366838f114a301e03591d4969f1c24897869d180e21642858b4f05620bf416d8ec18c4a47525a7c1ef19661a8c4d38189126a062c28f8b4e996728ec28f8a428c8f09f465982bb0c8e4032603c1dd0d9a44bc279869d08820db4968812f071e0ccc7548c07054e0ac413586750c4a142c8ea4ea983ba49a415788b0980f07bc8958d030d4616860f98c071d5a168476c4e958b72175a749c5b90bc53a4698e841a843b08744234e8d8abe15a462586cc86ab0d548554e89a33a00ca6c5d1d11b1537967a58eb9038e3b926eacde503563a426c8ce891baa36440d78e7e9d133cb46de81b11cc9002e0b0800a9bab06ac0d68dd49cfb0a3c22081fb108d1326264809e86ff0cac1bf4e7784c20b940844e15832e0e8a0f9ce1503e606846c84d339a6636d46cd81a11cbd36d60cf81ab1b6934ce7728dc9034a34ca73acc7d18112f0e47d8364898f131c5e18d7c91f723ec1b54e4f87ba106a211c66d084539364cc82f11349392638492869b97372c52548378d921b1c41b4dcb8e4e29326b5c36506d61b241a84a5d94a235ac28c8a5c80170dd40054c6b809231aa61dc32d06cd21a60bb8dca874721a41d18c3b265a394270ac1f31ca9384e6d681ab1cad38365178403149930b651781db168130a6510898b145e0fec1d14c25810246fa3edc7db185630b4612819f1851365609883571b2937ee4ee89ad074a26ea6fcc1832496170a6fbd241135537d61fd8409169537be1b082ba9bdb05ac8084de99cf24c8420c42bf8cda0afa6eec62f07ba4d3a6e9c2a90ce9373633682bc9b971c2495a4d1f9d1a067c7844d039a06347a6dcc70903390aae15586749b3306946e44d9582fa403a608c60f0c2230426c6cd8d15511dc621687709b1b2a3c39e8a929b17450496a82429b0b216c28843799d963ddc1bc8f6295a72b4c1788a9a9afb00cc42b845c927b24f45c54d798a322e2a6bbd27704c60ac485586cc81e712d46934037806e00ec01a8d9881d303a40794d739e76095c78f4c6b809a31aa6b7c25904aa39d268fcd1f1c8e05847334d6d9ada06f40dc8ec49adb3bdc0e08e9a9ad729445294d63896a19646c4807d095119463288d629ad30b7c3a88841088103a607780e881e703a407980eb1b91359e01b8039006a36326b1c55120d2170a6afc3e70d99357650b82f11415353e100838f0675350e28e851f16d912a62548fe0985f117445243cd985e0f326a0c03700763a4a248cc57092120de093883698af185c62b4d3b838e3b7268cc0491a3134e670a81bf1d45349e32b92130c9d308e0248d26879b0f346118e0b03963a5a681c1651a0534de1ec86cc9a6b095412c8f18990703cc6414d338ad639c20fec1fd044a18643664d2d90b6178a693c04d00963b0268cc04b008e37ea449c54d1125322e68c8c8a871b26cc1c64d219d5207047874d1f82ce05940ae8eae9a372e548af4d199a3206ec0dc8de89a33391c0e28dec985f308c61781c3038237da078cd69088103a668c80e901e2375a68ccdbd01da3cca675cceb1c3e03846de4d139a26346c68c4a518a3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a1a765cbb513aa102c5504ec588122bd2760cc3d0d51194e1de86529d6f134c4ef8aab080a2bfa328ceb70ca22a4c2058b4a9d6f26fc4cc840113bd0eee1de83bb1d5314e429a80829d4b01fc8664e9d84fe00ca74ad13b10893a4e5da8b4107fa2bd2743c39505c209644984e098a5638243e6473d96461cf45a04e7d8bae15a49994e77969e3fb43544e75968e06345d24e6d97962ca41d28afa9c6f02cc2634e1789c61aa23bcc31908620dea1cec77917950e5e198839d072d151607d85449037060c831439d83060f04928924b10360e726ccce17149931ae19d8d9918d538ae98b82bb050635f2707ce9d1c1e06fc76d4e178e52292a709c0431799226602088989c131d4c2884e07909e179a702cd53083d22a619c83df1161166e2cd88a89bfb0f34459430586060c140414dd580d6019c1854d53860e0c240414d359a6a3cba52fc42d16951c8627086a88ca70eec04145a9938a29222cdc71f114d0f3e52a851714bd0d5634e83cf06aa16ac2cd8c9503ba0c349f586c9208e21ac2b58415260a0d9a2cdc72101750d562c086530e0e0f3c34e85a90b5615a4135859b0c4a1b34158835485b3354c16c4db5a51a2eda69bc1811a6e10626cdc2db0c6135062d485ad2591349e21490e4987b0b5c33a4993a192213a329c5ab19290f3e1e785690d3a18542d580f2879f07bc1e785551ac50f3e2d583cf0ad2155434e8d411f9a264c32943cf8b5630f42b485ad0aaa12d42b5869d1a820f3c69385df0b0e213c7e6898b0b0a16843188e77071e23ca1e7c3cf072930f62d5869d192a35042ea85df1879313e3968a4a828f051c7be8c4e9b334d049654d93833e3a1a4c9c267056e0d524c4c7571c523adc0e28ee28eaf1d5c70b81bf1d491d5e0dd81b91c0d05260a48f268037067c00d47218e421c943ab47bd914a0e5a30fc993132e262430f89868f4b1b243de400581da001211cc49b047117c62f887a4871b05941c64c7182da31c2091c167024535ce21293828c5b1ba431641ff812e07fa0aec15d23ad04360ae810c8fcf1be43f34c8381de320a62ec16518b9209613388248ab7132c2ad47438d8a426a349c69b0e8507d634981f4803303b400c423981da08e265fc051197d0b4e21782d2803b38dc00e8dfd0382387a6b1cd39032d07de3b88b2e83bf07dc0ef84291699350e20990f69a8316ac56593510ead34e6385910a9a6b370c14a8f1c9a6719cc101885a9a471b143648d9485c334d478b82571e5507fe17081fe99d7460c94192d321ee131442c4cbda35a11223acc1090eb1301e6a18c06899b13342334cb393c21c944ea4c918312062c5af4c8d991a03520cdc1170335323e5bd872716f1321e20d8419056e0d9a10bc2170c49242e4858d60990319e433d89e6803706ac00d414b829633aa63cce0d131530f6302853e8c37277c4d689a50c3626fa614c9cd17eb14644e749319c2606840cf8d9291f7219c351839490cf219c72f8db51dc9219e4338db50342366a433cd991ce11d6692e8082807f15ac01f46778ef6065a328c3ff08062aaa1a0c9b70ce902d611a92c50a2100fe2fc80b518f200fc0cb85f9007e23ec42740b58bf202d2083cc7d135902d634e80b50962489c01f8107208e065a083c0b50bc614141a0869d007e213c08385d5113e4fcc0cb843b20464852083c03f032e041c34e830d068200fc42786f90e120f9c1ee90cb23f6053c2af86cd168a31f4932823b150d0d0601f884f0e12065c30983e70eb1041e37c80b509621a7432891bd020e09ac1a083128ca31a7401f80b50bc6213c282850110ce0b041338197208e10ec80b90e70ced02d6498803f0e121a7405a808f068a3f0c9fa862e816b00fc498884f2192023c38483450ca2065c2f1862f016a411c06a8df69263213c01f870912623a341f381969263213c01f819711f70f7432848698e562c8a433c84f219200fa41bcdd51e9500fe2fc803e8bff0abc33a439583e6348a1a0c709122a0c548ed85e285ff4af42ff867481bf1b243638866807f32042b5803e808307441ca403f8b7e16f406f85e300821414284852d007e0d0427682fe8bff0abc7e142ff898a175438482ff065e0cb4195832915be019463784c685ff21a417f434180a2436c0418267108d0bfe264869d05fe19d201fc0df0bc601042848505007e213a0a5c0ef029500fe2df852d03da17542ff886d083200fc27683a2807f16f42ea803f18de217a01fc5d510da10642df81ed0b7a1c24130898b007e24c41c883411f5239d201fc5d510da106443585bf07320cd41998c6f098e11d461e803f191e2fd22ffc52d09da1be42df85bd04c21a742ea84c521b617fc0f684210e120e8c41b904711f621a4174891504d6476c18a48fb83da0e8c18b86c923b630f44e989df190e30a241bd0db0b7e07b43848adf1316470c41b83f310d319b43ac48378d3a1b2419c83e5209223ec264847f119e131a2ffc419083e3fa423a82ff85fe20da020cc9103de16fc2de80df0bc6175434e85ff10d64a0c0208869195917fe64885bf0b7a037c2f184c50e12436c659851100aa263c3848c9121b617fc659c04f23ba023441b45ff81be17540f790db0bfd324606f85e3098a15a42784c87a1ca26fa47dd04720920c32450c8fb08ea2282640c0df18f3175464a4c6b84fe0aea22ec45d18d6) (ReplayFast.packedGroup 6 0x1cb432e4a0f94ee28cc5378a0f15da295220ec2b51bb21072509cde3188a06bc0d18db68cbb284c52b8a2b146a19745384e29a66613147c08e089b8f39842eb4d67976624dc621c6f51df9284e6218a56871b29d451c8a5b15da284a0d2c93109be0e342b886f5104a2ecc6b385f31c5244c424e8dc713f606947374cd999ea33640d08c469ccb215c546448d891a1642730c56f26650b8e17186289cbb02cc26291d30a2209fc02a8032960f009c90342c7858e2c1a72bcf350bde3cca729ce810be63992721c5ef176139062ea93589c6b2b8c572871f15b1384e90485d69bcf18e42aa929d0b5648aa3acc62505621d6239ec73d17651de660380a515ea2b645918779175d375e7208e3488571c8c5a4842b15c136f61268af09b670e747934d9d850242c2658d3d91f7232c264acc951c262ec21bccdd706f23b341ba8f66951b11bc2b849fb9b6639740d58ee289bf367426f458b8bea17cc6f381a113f513d643385ef0bea137a071d37f09ea1502005c92f01c617d42f98dbd1c86002c54644918b1612420a4c5f50be6067c78940e3925e038c2f786f502923b3a6ecc5d51f41002e0058ed29b7f03fc6df4dd786f20dcc1b88ebe9b7f021c95d44bb820212ea603cbb3180e2bd221ccdd9257210e26d6cdad1bae36fa723cea5049a403a6d6c1a3035e36b2720ce57035a4ba221cc4391e6d375e0d48eda863b0c748c042cb8aaa1642163c2c7059536a63858da9238d36f66eb8ef903423cca35bcf311b7a3cbc7958f351d5a3b64790803506e2094c4de86b69b533ea41a8483d84b220f2632c70b2669317662e8c649b1f39a457a4cf39b1e33ca632cc651c82058c7234d9d9b5236740d08e609b5306ac0cf8db69b1f36a46c781a11ca536a60d5819f1b5120f6128883c9ce33a0c76c4dd19ce2347a6c9cd931eae12847a84d938946127c7a949b39e02364c79d438d871a26cc7394a8d9de206846e84a8b9f3e3d12542ca8b151a2a124dec16d1379378e7a28de31e153a3e2518e8e9e7b03fc95d4e739e7a059c0b58e729d1f12847bd4e8b9e7e3c0c0cf8e8a9cd30fec5a041699d1e39a40b48f449d1f05b40b28e8e9a3f347c7a14f9fa67e3c2a61cccc919ca068461c4e67a4fe338a21cc4391ccd378e0d08de29bc3378478481a11e85395e72b81a31ccd0b2e1658e2e9d07069c7324dc98352372210fc267043d39c673881a3035a397a738cee5034e39c2603c3a51645145e28b8c069c6b3bf4741819f1e6d37c66f8819f1c21124625584909beb0c7c1e44b07a42e38d24b1c56f09e1021e07f808723a51396272857084cb09940bc90090d51232e03c88ca8683099c1a0422b80ce08aa1e4c54d12c50e6e035806907920e6a576c3ff04ea029c3448f9e950b100c5424a87a2b62a1c5764aef90be19346778082956337d4576840315fd2a265448ab095172a345458aee951b10141fd8409152d101e583840708122a327becf7d17a9039e27b80e69f4302f413980be9f374f5c2e44f9980523d1a6d5d2af034606bc6d54dd99bb2427479b4f97977a2de42c48b98907f184434a883e966b102c55446e98dd21bb459a4f9195e62c841d28ba696671b945994f89a5864e927bfc54d0dda14c27bec40916013de65d28f778e4e2e9a7aac6ed1ea92a26204840b15113dd642b908a96671b9c5994b079622101455f4ab1960e10145584c1b8d9e2c3e58786d7183534ae13a829f0f4e414c7d28d2a9bbf12f430683ff0b952b561788ad48b971ab42e5419b9e7e377c42e81a103363c0a545c3fb07fe2a2a7b5c6530df52d660ba91e096671b6c59946658db61b945ac45cb8d721acc35d86650b953d8e38d8ba69ec31c6c5a447f9869208c43fc4f5da2361c6487e4cb199622f327adc54d1f8e20b48388b429eab1b5c20487110b6221bc33193089e9f40ec46e4f4d8dae12927a3c46f2471039e0738f6122d5199638286649bcb04a40da4931926237927a0d0b11e53474c05f4f2797664d445d84f1f9946365c8d54f19a4de338a78bcb4107fe2a82787c411229d315662a8bb09e1b194c20f4ef78baa269a6cbd06124d1259626b912c9277259449d8dc3033e365a6f2ce671b7e069476d40e58d963792005c0e500153bce5a08bb708562b62603cc0717613b9e42d8d7c9da337dc2f04e13992a384a3dec39b0f79390e2fa8e429c8331746328e728a2f301c28b4b87a3ea4d7228bcb870a2e2dda2ccd08b066237922cac5990b2a2e62625c00108be312a6f2c89d07e934be146809e9a431eb48f443599b9a0d641604a9584d634ba528cd211bc90f3e52883ce838f2a547738f4d038e3aea687c6130c5d19162f98e4084bb191412e41fb83f64fa20e1c1c31e9a070c77381c91c592b2e31c8d0e873b2b2c1ce4ecf8bde3ae2720c5ef1dc938a602680471c51386e08f839102b1348669081bd03723b3a690cf0d03823a9a55cc1bb0372380254aced11a41070e0e18f0f037639024fdc5f51e25070e0de81c31c35141e28389fb0816100c54a49fb95720ffc5b2450793f6141c4ce49bd82c626f2271c10109c63fc24dec16f1d5d038e0718f351c5a3cf475d800b1e51138e85884e2930f26944de84350862261a4dec9bd085e265a71cc07b271d038e77980ef01c638e2779cf3501ca38b2542c40b15092b3e8408a37086a2b3a543d15b22ba)) (q (ReplayFast.packedGroup 6 0x1c2c7038c650c5222c422d8501023a1aa4135884f00161c2c2f293cd1ff6123412382ed03de1de448c80a50e46286a04ec09d032907467b49149067240b20dec5e70bca14ac7ec8510810f20dc65b86fd1a0e06ac6c3400b83de065c0058a87082a021c7338f19198e43dc9168fa1126e07442ea8d98810f07d464a81bd0016465406685d70e12021c35441bd801610540de8713192908fe1428d7c837b06f40fac00b0ff906f6005841503de065c1d1856b245a2a1c61c8dc704fe07bc5098c3902ee359c6e4854514dd04be62281bd1a763ac2005c19703de002c09781dd1562331c6718937185a076c0a441818c8a25120a6c029003e009c14188b0825f002c389812e82930634520412f8292065c00581ef025e159c2b785d709a215ac5098ab1187248b464a8e6120de09fc2f182731c0e26f42b9859108ea110402a88c5089a05340bbcd99148505363038a6f0fd904be005819703de04bc0a6800b0e250536005819703de0e8c0a4c5d709ce13b48ca8709192a374c354412f83ba2ac478c40ab992a022e95d8101249d002e045841903ba06042ea85670292179c7e6900f00ee4aec0558273001502ae43588591252315c267400b832e022c916856b015604bc20c85d5029206040ee85e704fe05342f1900f2276159c08d8fcd0ae607bc4278d4f0016290a0a6c1ef0a2e11720a4c18108320774045856f025e02ac0a4865b0a1e18a4312827d1c721a1a0a4c419011605242ef856f029a2164285818108320774045812f015615ac916819703de08fc1e68177201e168403f8d9b24e636220a6c1810832077404581490bbe159c09780ab0ad648b40cb81ef03ea324c0a683cd047d09fe0bd900e83eb065c0fa823f948607bc627817683eb07bc2d08176829302ac6d9412f8156022c20c81dd030217543d6900e8157022c20c81dd030204bc20e80aa825f10642ea812f011615ac916841903ba06041fb81490d520bbc1588c9306021d442b785670c4a07d42f1859108e6065c2f181ef047e28f45208a451476285c517869b272e1c0c13c87410e9d08fe22e823f0b1617bc58c8e2d038a3aea11fcb8316822b643cf8b9e83eb213c0a6c441201e046c366833300d2216a0a3c14712310526097808b0ad648b420c81dd0302065c0f785670bca179c354924f091a0c1c1808d6122da111c1e6814d028e2464521412f88321754045856b083207740c081490a02324c04581810ad604bc0a4d22d1c8e178a097c419011615bc0ee81810a0a140433a82ab04fe403c08d80691c5503ce2768db68117106407982b7056a022c0ee812f029236ca0bbcbcb172e2ec473a85971289052620c85d503024aec9288077012649a46db8ceb032e07d42ef81770aa221ac0ab81ef047e0abc35185a11486052472b42af9cda24bc5d8423f83de26cc22e8e6d189e301a0fac093083233ac0cb81ef0bc64bb463f83550b0e145c22e8a4882ef01e403d84cb109e110445286cd0aca189432c412f830203cc20c81dd0bfd03ce0f781970302106404581f510ce36cc2ea83af01e604bc26f801112620f04831886b227504be0f78db3103624c41578db3184a154401f831310d639b2079c1ef032e219c1ca86a3085607bc0cb8867072a10642ea85690abe145c0f7819710ce1a8c3398db3030214342ef8df90c8e08fc498821701e618dc3ac8e6d110605dc09743af883206040ee8c93083207bc0cb8181011607d443381ef072a1a8c0ee818105560ebc215ce4309bd0ebe2ea8db30ad2189411f82af8bbe145a11fcc2517bd07d60ee85d50a7e14242828501099a19d442c82ab04fe227c2598d89068601e4033862508da18c442b8e88811710640ee818101160ad4055c2af09761aa2045c1ef032e10640ee81810116219c35482b1054e324c1808751015607d426f801112620f048318069109e4b441c483830ab2155469985e283eb0c0418381dd0ad212d42af86250caa4c6442792c71aa611042d6812f047e34b2055c41903ba06040cb81ef0bca179c2238555099a132c49d814707362312045c08b056202aa045c513083217540f781970d3a0774386818105220e5425988170296022c25b931710e6140413392511c0e179c2f18d6512621c542b985551f9a31ac6a7825923ce0ccc3cd836d1a320bec6818f6d0c661ee43df80370fa21dd43a58833075e1cd4378842b147a291c23b81f48857076c645810d1b41022e0f784190baa12cc40b814b032e1a740ee870d03020a4488e82ab0cea119c13f808b09be10ac38a855b07824b3c034884f10ae4b422adc39512623a1c37a82fb270a1cc2215c1ef088e24ec2158ef2811712cc2ea81970ad2157c3f386250ab630bc2ef87bd02ee022a617ce070bc615042208fcd0b0a019c61747bd896614142ef8647184a35f432a812f2429156e0f785e50bce111c2ad858712761ef40a3442b8856077c5274dc9942635c42c586450bde372271bc4df1be300444334de39be2388a6dbc101257535be0c48edd03833a7c0df8e10837b07040de8e9e988b3cfc76681b91e0509ce06e827301b529de2769232840f38fc76681c51e05004637a8010829305241034a7194e239c40d181ad1ca90b8617082591ade09540cf8ee894e33cb473f819f1de91ade6b686b694df076c6204a5d94ba29da51ace370bad28ce1aa803e9457) (q (ReplayFast.packedGroup 6 0x96c319824481c3137c2798c8b02ba181c00d87650ed612846d0885111f21fc40e2810d1b4e407c070850510ce191426b852081ab002c199841b0656444c1c684cd0666106c43685d721ae03549ae839a81ab002c1959137192a19d414680d48737106c0bb857707990e361c685d523290e362f2800b232a103c266833307ee0e6c2bc8db3001615b42f384450e7a144c1e6838d0e4619721cdd1950bca002c20784cd06664c8c005856d088a24ec1cd87710149144e28685090ea61aa2273c58d0ef50f3e1e78a5c899b002c266840f032d133626683331c9e213a266c00b032e103c8ca44cb885e10a458b44b7a1ce30ec850447d8e4219d20aecc8b003605746d043eb82d60faa23ac587043d113649d8413944e35cc51743799006252a199c44d054e0ccc384800b081a104c64a83011926175c7f290d706f2381a226c00b08263254199800b081a104c35487090016175c3e6884f09c244742f183798ada1102199c00b082646520d2c9630bad02ae23a867480bf371c703400b834a02ac364866d00160ccc1f9805f0c2a184c23e807900f6195202fc0ab00160ccc0d286c90cda0fcc91e837903de017c85183c11a064ca430a861904960a4402b866b1b5249dc63e8c0919b6337462f879886f307748ca433380160ccc05581dd0c2618540d280cd06f2411c3278439a4161aa21bcc1a501560ccc0ee80cd19d618646d986a9026a02dc03684ab004e36142f34333883e069415a81a5192a06f6354811d89da175a055c11d0e2602aa08ec0ab001610440d2870b0baa4c8a055c11d034a002c38591dd037a46548a080ab019a0de4916856b07820ccc0bb4379834a02ac0668eb7037a0474005919522820f040f7870b23ba375c1d28c0714de16d46b840ab834a002c385828123a602aa0dec1bd034a107c15a800b05021c2c70b8c9486e7138c9d486a8824b1614288411d834a04743898345024a358a18ecdbf0d5109fe0ed81cc84e71c2c1f48674823b06941a2811d2046175c27381870142002c385905523a631947f490b107d23adc03c92512286090c1bc8b23144e2a3c5758b2d03b61eaa0decc95034a107c005870b0115069600581bd034a09cc0f782df0fb648b413f42df87820e946708cc5034230d213fd13927ee0c72139c1a503de06f43ed922d0082002c30986150c9e1b2433683f504fe0b7c21e82730a1204d403d807f19190b7e916844905be1aa42b58509049a17a213fc6c90cda0fd489c886d04e6465428481dd026a1aa40409158834b069413f8a43189e29221b8c43906e60dc46d18e9903423aaa21cc39706ea373c79281a11ddd10ae6d592ac84ff10ac0d2827e885707bc21581a5037a002c21c8c950ad627148978db31426450496a83c1061a107437a8aa915fa330c20292ac887310ac246800a885706946d9884f037a06940f78db30746002c21d83c1085624c20d5cd81035637aa0d2c1ef034a06f4005886d078210e422683a5083a213c246c70b07b211de2b386cc889b0694427843900160694823870b091a11dc226871288ef10e400581a5208e1c2c23b848d84e61d4428486a888ef10e4916800b034a21b41e081ef037a0744603844d14de15ac75b8dc91fd211d627085d6889b002c0d2886d078210e491681bd03de10ac0e844398016069443683c103de06f449883a503de06f41d1800b034a21b41e08931109e10ae60381ef00161c2c1ec83db0cea1b347c8818b0aaa178c280855f0301035606e87510f9603520d2c1a508471c4c8ca441d9b5a4dc21d2ca2114960e9451343eb82c205bc75d43979d6636940d08ea0855f376c77f421f896a31320d2c5e7055e087c916800b0e1617942aa856b034a44fc33a41a5855e087c00581bd034a48b41cb81ef0e1619cc3a983cd073702948c98a4a872f4f342f2421f83de06f449d821f078224c40528c07072e1c8c2198b2a843f06f4005839b0662179443a83f4834b0abc0d285e7245a06f400593ab03de1c2c10587cb0d520a1c6b0852f079a087c2f2933b0ef20ebe52582e18e46293a10fc39b03c2450a0d2c5e7232a07bc0de8395055e002c78793ab0e16082c3e687cb0d520f7c1438d610a0a087c0a585e50ae63fec9e6855507820b840d242af80160f6c1ec81ef037a1c2c2f38629041619d428085e504d60abc91685550ad645b48458333072e24bc5214397814a301c3918a4a866707bc0e88c071f22062c0c042af83de06f4005870b10ce4f347fd83c109be0044498420b8cea140435441d19c1e074471081c51d5d07460dd81b91bfd06f60de86150c26074432741f587ba213a0e8c1d103ea1c4a0fed2651856338c0d88c7a83eb002c0de83dd109e17940fa922d1cf2484403f824d026907d6005870b037a000422f83dd03a2213c2f286130d8e07740fe857113e24ac409a83971ede108c42680bb0c2a07bc3bc87231496082c55441d1801607bc0de800108be19b42eb93330bce074494590a31d6e0f0469e8ce3180e076c0bb41d1801606f4000845f0bae4ccc1ee8e06837b06f40fa8712837b07d400582af192a175c3858e070f9a3f9426281d107d6213c0de42af80160fa41f385d703ea408c0f7870b1fca19d435f85e709c2045c85183c11d1a343c21c917f180e3adc6b841f5801607d41ee827f909e36ca0fac00b07ba0f841f19023104e) (ReplayFast.packedGroup 6 0x2de05b80ff10860ad400f864b1e19044e363800108be110a037c1ff0bda1bbc12281970bf617e437d85cf0742174493492d324ce423414280ff181a0ddc2d1849722363dcc0208e0d00de331c0898ca8850b19b435482b927ea02fa037ce0d1ab232a40378d5084b73c649378cb9034e31ea12ac25504a233e2122c1ff032e17e411f87db0df61744846423fa4fe399c61581a9197107fe30081ff0df5087e15f865083ff05fc3018fd7254606920fcc17f254607ac0d2c6a927e905d61ff8d2a82a3487c3e38350821b0044005803d021a05d40a884e710da3c6a0bac00b0022043401e819702a31c4c0ba870900a215e4090836521b20cb4197815118a201dc51a8f4082eb1c242bc83a2807b00f408687091b7e1aa4086870901e600f20aac2b323fd05060159302815732246a681ad19d100f6008800b00be0e8c2b3877b00221c4c02f8141021a213c008800b074604f42b391f7256610742b58709088200f416b80aa8283004402f83a3001605042b3877a8283004402f83a3001604342b3813d23ee050413683c68283004402f83a30ad6284c005869d067a10ac20e89bd04b21bd45d98ba716920ec42f9818d0fa63b746d387bb07fe03ac17d411d8ace4b42086c011084503560cb919b1dd9017e3fb862f0d7d00f65098dc9234500460f780110c261854327803d0022002c02f80d51dee103c0ee866b0cda065c3ed835d05ce027c07c8f7327de0c4206ac05f002207740fc8011007a002c02f840f03ba19ac33686c90c26186404b86a9275a12cc1b382e70baa205c0cb809e80bf00f4008866b0cda1b24005805f27d6035415a84db016e106c87b8e91004e05041b381711ee603340f2843b0a22179a06ac01100be4fac01e800108be19ac336800b01aa0b9c086811d02ea027c0aa8e9082eb175c86493331c0d04360b880510cd6354c0d285350bad035602886c9024e33ec1b385d702ea3aa202fc03d0022017c06a810d03f30334354410d85ce02cc2eb40d5807a004423a83a080bf00f4008866b0016017c08687db08360b9c6978f730d5244e48bc405f802200f423a90c900be0e8201ec011007a016630986150c9d00f6008800b007a03541ae805903ba213c86487db019a04d421c843f12f1016600580d506ba00f4008866d03f209a402c8127056a136c07f841b061610f474840598022213c86480590fb507e606a8097002105ae036806b276d043633682bb06c21f6a06ac03d002219ac363884f01aa043409a8c7704d612ac2c8816b03ba45641e1416b802204d403d826b007a049c15a841b0297411c18541278002117c335811d89e2175a086c01103aa0356008803d109e1b2400586a904264f6c8c082670f420354207856b049a19b422082e90a12178a06ac11d002219b415d841b1c9e411c0bb9179008100f6008800b01aa00f41ae800108be1b1c63b8570807b002c00880d50d92186430a803d021a31dc5789195081e1cf2086c01103aa035600880d5001503c60788ce102c23272078c15f02d6329a06ac6c90d52084c4af93db2302099c3d0919503ba103c6c680cd0ad608ec39e80c38be6417c6868295188d025e4af86a8802307bc19980110e0e425a008c4cd00160e3406a80c31a86025c0088579024224c42ef85870a8a38da008c579024224c42f1850910ce004410f84de812f03542ea809681c3062c0c48b3e812f0e3404b85df001603540618d43081e13348898357069e15144338517109e35a43544097801603542078333021a030c06a84cd0bc61434284850f071a13cc0058d43009e103c19985130ea618a4074809703fe308c070812706ba04ec2b785671afa47dc14280f114a2071c35b85ef18a9049e074886709be0e5462e8cf30bde128c44a86a304a225c440740e18c52025c286850f009e15ac2b485510abe2f3c6b08127047d030e06a85d500160354207838d099a0ccc07085df01860dcc05e89a7017e3fc40138077021a052c2c691f702a1052e23f8bf308b9030e1c680e10bbe133400580d5081e030c1ab9112818715cc199800b067a15542b6911326820cbc1a78931021a030c2c3815109be3a946f840c3879a030c220410d945e290c5058a3b15da2902061c2c319160574122801b0eca1dac6d0885111f21eec0e280c3021a369c76a837504ae33cc16d84610729038600580e106ae11da070c33326460ccc266838d01c24b74005812112622e1c95a92c70f6e01f403b815b09be0db4435839306161bd4679856502962ecc0258253006e165480940e1871a213c06a800b066613341c6840f07ee0cf4070843f03f21b2c2f184f300ca15642ab85650abe091426f825b0dea24c41ad826d0c4a0f1c03f80690caa08f401941f987ee0ccc26680d50016103c1c680e1087e0a34366834f03f10a36005833d0bc613cc1228a0f1456290a122cc8b02ba006c3b28da110a234040e28d1b1b4d07e6498800b03f2178c032824509be1bd412dc65d17650916197832d0ad2191c773876f0a0a3b020fcc00b067a322c00d8da110a207146d385e309e6346c8c3815c81c3002c199840f067a11041b691f70bc615942af84df01c207e41868a0f1aba0e520fcc00b081e11041fb81f906b60ecc1c48625048a219c35485ef05de28c45368a531a562832122c5050a5e18c432a41f986520d9c1cc81f91d6a)))) (q (q (ReplayFast.packedGroup 6 0x35c02587130c0a175a06bc6a900961c4c002800108be1b1c36486f906ca069463e8afb08864a7401f822e8097012c05bc56b0009012e002804b0c0a02dc32685ab00de185445189d513b227442df8ea9118e27343bb93c7139d012e0448005034a044c4c98005096a035c02585ab0b7e09bc76841a58c26185464c816d84ce1aa49f14113800a012c2d580d704d6022448a86c906ce01bc089884f02da07748ac82da82db213c36081ff08320ad4180843b1cfa436c73b81fc8227001402585ab01ae09ac04486c906ce19b405d811303ba10541fa91591da1044e48a84b500de16fc2cd8e0481af1aa402580b7800a01bc026c04d13b5022637c8004809b28cc659404b8bf2001600286fa802f013405482f2800b0e840bd80171cf20ed406492bf016e499c002806f1c4a185430c921d0cda075438982e900960d3430a89a513b208c44dd404b857e3b2c833899c802f0e840bd80b70966005c93381d500de001417e808900961c4c15f866d0d92044a044c17b06ba04fc01082fd24ce19b40ea826d0a860aec3bb889701ae1052025c0010076356466382f7186e33fc6988d1709420a540258088816f0e840d280c90c2a18640bd8e79076a487462d8117257e499c1268d1315e20afc000845f0cd613c4002806f0c26186430b89e313ee229c4ce88190fea00cc1048297010a30ac623816d016d06960378005034a2bc412a866d0d920fcc38983a124ce0afc17dc00108be19ac27889e30a0e1fd212acaf10002117c33581a509e20e84933800500de184c1ae89b113c627dc40c820d133a077412a41a58742001457881a502f601bc17d88a7118e27e40378b44868f01b403385408667233c4a140058bf6001217ec17b0201001600286fa8473000422f87f51aaa30dc63182391aa10056000803b0e8e239c7e08cf119720054615429999c6331c65481b90002117c67187f5186e0a646634293857e19b43648e7905f2044e1f98650800b0a4c08992670bda185430c8005019239ec1da921d05fa3dcc0b142fd98b6344c0df86ef000200ec17e908f016e31cc62342fd837e0bf4188ccdb049e337205bc1bf00de1bbc000803b0e8e423c7e08d7b25ce311a002c0b70e26044c9338293057e000422f866b09e201bc33686c90c260fcc32887f51aaa30dc67f82f713ca266c104800485fb01bc3778001007607a4473878f212a2614686824f1a510be615f800108be19ac27886130fea33fc4f289af041a266a17bcce302da356215cd2670002117c363866d06ee03fc58385cf057202f2149c113034a0ddc88d85a300de1b1c30a85cf25a626ac7b9859105090a3667f87991a2d069607f81a4850b274c4ec898b13a21e0c4e7425b921e23b41fe894e82c70be40b1416f82de0a4c67a404d809a011c63641bf8002127c2508d7a816f1bec0df8113257e174405b825483fb226406f41bf8df606fc1ae8112837f1aa49fa892d0df6044c73c83770ba20952082c105138a2642082c71d13bd01be082806f03dd0416082856b03f903c6078923500ae000401d825b0f261d2424c8c6d195e33b40df81e684b71fbc39b41fd850a0a340fe8e2504b50a3617b87db020a01bc14642f7820a01bc14284b1019a489c53b81dd0b7e3c7a16dcdf70bc50a16082856b020a01bc14281fd0fb60a362d590c925b90a1608286f90d92184c30c8285020a1be464d8fa9020a12d4037866d0b7e0a342ea85e30bca37dc137928301ea02347e4904708310a3608284b500de49a4969898f1bee1aa49fa919f01720bf401383cf254e0102085c26706c5041637d81050df60e84085824d02f64afc14642a385b633d2146c06f0e26175c62583ad104e150a126c1170689042e37d83a105ee08fc1ae902f02161c040008cd9094209b40bd806f08be1b1c33686c90c2a225c12a81dd0baa10541fa843b084202ec2f28573049a36f47b29133068e2fa212ac26d112e0d74817802102f60954846841f03aa44e415191ab05190bde1d0817b02020bec17b410189da0404934854285f707746ec835d0e250bde57883a100de19b436482f707e624dc33686c907e632e46638c2d08061f6217bc26d02f6000422f86c70d920d748468de9112e2c1c20f913908760a8c94185a3017226ac7b8410585ee01ec03381050f910bde0378fbe850b1e841b3828506c90a8e92793f4850b0adc110416f82de05b4670425590e2107a0b1ccf502c63272122c04b009232820ffc6c90c2618649d68c2680df17e4122806f03fe17b4377800108be19b436486150c32185c37d811302f6499c1518e79022e4afc064911b07da0afc2fd8f73243a209c0ca8d13010a09544aa869d0c960c1422485db26060a146158ce319e2364c66d829712c90a1600082db02da128414242db988e06bc6ac428598b6000401d908f0b4a20843f8828505af34941278d0a850b000422f8c750a4e15d426b84f71841095662d8d1324ce000401d86130c2a1aa4084904f0b46125c12a8ced19ea337c64e8f1505ed095616b825505f2000401d874b211e1d541428d7a85af34c40d78c3285471bec089817b04da0914037866d0d920fcc1ae85d1083e40bc9128871004244e4146864b1aa50a369fa8312850b311c1518d0c848b17e408982850ba20912142d2230b9e49a2122c6fb022601bc33686c907e60d742fd8377034a) (ReplayFast.packedGroup 6 0x2d3c52840cfa56e033a082c403168d03c61c9936f088d039e0008f3c81bf24ec96983cc81af2b5454e40cf817a033c05f40c9a5ca0dfa061c9a701774b4c03185a080b3271447d92d300c6016205bc98b086626ea04bca610a322962044c71d012e0222054ca4d0812288204fcab11d15025e28c8a608113295438e8a58810b10cc563406f80ae1bea031c1572626056202ec10513c101662d089c480af0004090404d96f61c745bb404b8dca1ba2020c2a503f500ee4508364802f14b442a40078e16146a002c49d03210006000800502d500060038001000a213403f90090c2a184c0038005002e1c4c42684ab00fe075463b81bf0c9e000433686c915e20e8401d83f30082141c6aa8d51198e012c11f82fa80974adc87b84d118c624d4073404195e206fc0258041047e2752020c6c90c2618648a5804106c5012e002800b13a90106309861922960c049c482910cda1b241f98713000a418c959833d0112465442792830716010200bc00700020014426807f201231dc00881d508a1001e003801700021c4c0ee8613000a185432786a90ad6033413280050c2600440ee8619275a26644ea80c3047500ee0009223024d005e01d8001000a1b2430986150c9e1aa404b93db04ce0d8c0058016807700040028011002f00144ef801593ba1ca44ea4007800e1c4c0038001000a00440ee83a10cda1b2436086130c32005425a8475026a025c9db93ad0426033403c8c250f42460472085090bbe037c1748987219220e44d64015800a00440264007800e0e8400080050d92184c30a84b5276e4b043d082670016041a003c005074212d49db82670002185430992c1000a1854309864f0cda07fc0de82ba800317ec2fc85d10bfa005402e804b0bda1b241d08115245a3dcc02b800101aa0e2c037881f06c5000608a817105ce06fc000803b0cd619b436483f3013e01bc054881f23de07942b980170ca2338c6ac8cff05ee345c003824f0e99015e00a804b00ba0e847b9836d245a0cf40b881bf0bda00146e682bf24ce035c0cb911510da15cc05d81a502de0a8c60f859d0dea208c3ea83aa802b017402585ed002a0e8402c805700de207c06480050d9204d4255807b00fe08e473c806306c5015e037881f0192001436482a3026a01fc73c8363000a04d4255807b00ae018e13492b30ca2140c185405780ae000422f8d550fea318c6a883a91951016603780c9022e0afc933884100b2001436386150c3204d425585911b0a0a1202ccc1f05460a4430c8617006602140df80050d8e184c30a81350c9e12ac34e906f0b22361402c86f517a22e645d38b8900c602362018b4880c7001430a8bc50d9242fc2248715149603c4129862c80b3000422f8d55186e1fd4896401582c6015c02e804b037e17b4002800108be184c30a8619047e0e840378063108223bc122864f0d3a02349d68059002a347412b8818811b0174025823f02c60e84031866d0d920fcc2f6829900de010400286130c2a193c837884118961b046b481fd130e15ec4e64041808231e2031c66d0d920fcc2f6829924ce087a02ec66d00961b241d0922307e606fc309861900c60b9c9168f730b9e023419e806f22964adc65f8291046e0e2c42782ed00ba31e4044c2f7011101760ef805c8113338c003828c80c70e8402586c90c261864037914b00c60d8c00286130c2a04d4327807f011204fc2e78027252d018e02583a1244601bc07f82b9067a184c0b181bf000a1b1c30a864f0b4616440448301250626ac03182848113173c9a240638b9e184c30c914b00ae19b436483f30c2a4b4c95b80410522327c706828c80b3016418881e90f221fc429482d680b3000401d806311ce204c2948cf0809717b4002800108be022462583a100de4fac05b80592192045c064884f1a2602ec089819702e244549168fbb216e163c19e836d002e012c38d89df15562dec0538d1d0dea311a025c16f037e000401d81f919ea352c0258d0c83f3312c002800108be261441187d516f20eac68e4113909e00143638619026a12ac2c88d850bd501660028089074201bc05b80d700b2044c3638005026a12ac2c8869d108223bc9f585ed03f207f62ee8b4f109d07e6122805702de02ec2f584f303f207f438d89de83fb336437a92e119c233140dc8ca683f306fc00281f919b227720fcc0010076261484788210fe2149c16b4113800a02dc06b884110ca010409d8112834b277c0b6c71b13b9044e62580050002117c16f83a51a3a263202cc00500b1035e335866d05ce3dcc04f80f927de20ec06d40b784d245b2044c5cf011101be00286130c2a01ba044c0050c2618544d3806f8d52193a002c0050bfa01bc115800480df01bc00281ef0c020012037c00500de2b0437d406f8df607e4002405d99ce319c0dd8cca8097095c6f64005809602243648005016e0d92002c00500d2008409f80d724ee0224002804b00de0172002c0d70112001425a89150096044c364836506c605f48414113800a16fc06b92770112075400284b5122a012c389806f1aa6263c1498c7d136a134c17c40d78096022433680d7022613b415e800500de184c30c93ad0ad61b241b181068227012c36480050ad61b1c000845f088602241b2806f0d5205b408989d482db184c30a816c82271c4c63e8aff0e562bea06bc0b7000a)) (q (ReplayFast.packedGroup 6 0x4bc8b992d107120e0c56585591a65084e10f8445025d07fe2b0911b02b211140978a7f14e629a451b8d0521f50456000801306de17ac08a88eb029a084c97281ff07723e9a109c113033715840ca41158002004c2f581150226107c44d819a822718e481190390df639ec221855908b6044a0fecc15157e13ac5884115802617ac038836f0ac2446c0ac8115042607f452642138df60ef43b488c683fb00042248513079904562b085eb0c7240e408a419ba1160466000841f06de046437d83a311964aea067c7c527862a8a038c00100260dbc2f58071032e07f420c80cf1f4e192c1dc88eb201e110c1d186cb25a602f40498aca819f106455881970bd613cc31c836f0c821a74222821f025e066c0678212833700046518a15029a4aec209819a843f47bc3db844283fb065c2f584f30c821a742b0911b02b211140fe841b0ca204bc52080cf832e1944222841b025e28ec0cb80ce83fb328c475864b0ca604f40c240cf888a106c328812f03fa033c6e08de10be2284a04ac1bd1212129436a8bc080e3000400985eb0c7201c488d908b1f4e155c2ac864b0772124c475841f2386226c7ba80951b0901c600985eb0c721904038821f042607fe000836f0f4a0a0433a8a15089249ec99088b108b607fa10fc63906de19042b0809b04272eac0eaca4117462e8454f930111ba1b543da93c281370004044c6bf25c901c600985eb0c72190404d807103aa28ec58d8433011101c63208071142a134c0fc86d70daa2bda06ac0c30dae1b54586407180020dbc320844901aa49ec3d28281029a4c84458807103ff045c22141d594b62f8c5988beb1606062c33f81d481ab07fc06a86d70daa247c58640d581aa247c2048f4d21e6062c5148431143107fe0ff86d70daa2b145868b05129a288a0ffc0d503fe102c2048a891502253450441ff8d0a43cc2528711031621bc5328f8711b9035620380c2813718e43208561065603540ff809b0842022651d8b6f16fa02245ba41ff94762dbc5be8ad103162b243f940d58656035404d842103fd026e143927b07ea06548a4809b05da0c0c12341ff83fe07e436a8a4517822e4c0448bb883ff00041fb86e081ab112485b80d507ee07f2061d0f3018612920fec1e503f21b540fe8b2481ab0cac06a90ba83fb29145e08b93031610cc3f941f9a1e612940c58a3e83cb285c56d8a8303161b5420584a4802716a40098627002607945d48dcb196207e40c581e516f607ee25e85dd0bb617245c58b9b105a20ac3468519100e1f0414484f921c22f1c2398ae30c6221ac8238229165a0e045a541f997a207967bb872703c907c60c592532442172425e8bd683d3062c92992210b9212f45ee85d917c5079665885dd0bb6372c0c58679191e2e645c48f9b0a9a146441687411f1225f4731880710f22bf455490e10ac2430c5708bbd10d64ecc5958159035e051475c41dd9dc23b9426b8da683ab15347aa41bd8316254a061c18b14d5004e00985a88113062c026c6910b3d004e0098567009a1c240df8fa6809b017400985670186326c2ec81bf0ace326c0bd81a5032e01340de871d011228dc539818d19ad06f60cb8a6314b628e428c87af19ad01362b38c9b02f606940de871d19221c7466b8d79009906fe000817b21221b320dec567193605ec0d28b7d121203848468b8d0a323c220d2c0010e161dec80740c38026159c8f780c3034a1c74526871d0d162ea45cd8b4b01c210b42cf41a58002065c0d2911b156210647d38a4f025e0e0c3668cab19ca06e466441a5832e1bbc2f681a514fe30145fd8b37031605143b38ea71d2e1ccc6389095111d06964848a4f17562cbc0708b4d02df3ecc3ae40c38186004a0b1c4330b3d030e00085672116058c5be8a4f01862f540008187173a2eac2a68f890cee2c02061c16316fa47bc08c80c3173a2eac597818b028a3a9c75184d71b3d058e345871d149a2cb45d48b9b0866062c2cf415d973a2eac7ee8b7c826b2acc5578fdd156d046685d9151023247e2093cc692391004e00984430ab2049c04e805d109e00041398196824f000463f844313161b0c7d381211902152c02e85dd024e30a422e8a510182108409a89d313a226ec60e93d711d104d688d886b0c35049e02e855710da411c0b585a101b623cc03d92a10c620a12043d0471349004e00084430ab21b0c63f81271f4e048409a8c5d04da1b0c37785ed02c61774043801300b205bc43383a309be1a8c25184190b4a0e5419e881d1a2205740c8cf8d02e3000407c82d8810f0004365819723360d1404e9149208e21b4043827307d9021e1ee80870d460074186840d1d2905be07380ba80b30164823816b861a4b9474a4013a23621ac4368419156203841d18dd11cb23b7481386a30025058e2a58b7d17aa17ac62e86ef173a2eac7ee818b105a20ac3a08f890ffe205443c8b0122362cbc87186ed028a13642bf85a508e620743f58163013a452428841639c8a3a5c75181ad0f8a119209ac4430a9631fc7d38a4f0bba293433c8a3f148228ec9eb8a3d1fba1a3428c882d0e82398c403907110a621e405084fb16861a9484280c1148e0bbc510863f0212194a093c44318fe000438a85eb0d1615642ab871d175229345cd818b0b3e1084219842d086a2cb45a58ae30b3207c408ac09d022745249f8410788ba) (q (ReplayFast.packedGroup 6 0x4740968b7114762dbc5b6878316e904763778197023a110450a841b0ca206cc0ffc0e10293052451741b39e163c246388edc823b0004377911b023a2ac420c8a8b1a3e317449c412d8c72125442784210c821c24436904704922b746118007025a28fc5238a270ff22902096cadd000e054409686b10daa0dec5dc4151963e2c843c18b26825b2b74096887710de41c4829874503e22e8a096c0c50d3612e434286ff27864e9438883f701121844118874506f6440c425831706420c8c13d880923e21ce427f844f1c650226552808915f1001e5bf8b1d17022e149b58fdc8007000c0098007015302a44ef4115a5f64efc3c64113932e242450289e913ea129c4e540a982da2782038c909140a27a44fa812d13dd001e1b780070aaa4a740df8c9a800f001c31c864100e2281c60789e713e627f450089ed1392153425e86810d221714416874120ee4d4c4d48a15134501c60008641000e0dbc2f5819700e231e43288a150a26111c03783cc800f00041b780070aaa4a749008c9a800f277c32085eb00e20fdc0548113000e134a054c9e107ee0f2c31c8b5d223642ec05b818713a6274402689d88113158404d407193a627444e6858913ad000e00081b307ee000c009807118f202a409c870b2386158497290b705024a642b68c7f207211244588151022901c600181b300e2004c0448bd517522f445bd86db031612f42e48741110e451c57183f70bb228545c5865121ea46da044c55501121c6c000890921160292044c0010812100c0cd8b4915fa1c2c2b08088836706cc0388117149e06ce0018071002617642aa81b303fe084c10bca151752062c5e886db042e48843a08887228e2b8a109cba90002062c5c58697244220c43a09075110e20a47d68bd10db6451c5a58b2d15c61c2c281856d083d07fe7b1800103163ecc414871b17123d845bc82130866422c59541b383662f540ff8bab043f1b3c0c584a516f907fe6018bed03d2062c3428741094a21e458790c3045506ce5ea81b30d9e07fc342871110de414c0f48baa842f2fc45ed8ae7031612f488391468427062c25286af0d564ce20ffcbe7155e40640f441b398062af45f681e90316029c41887811bca31fa0cdcb3517a104e6505840b149904ce54e840b173504ae5278117a5c2292a003c281000d045613e83011bde41ba088c18b045103564178bd4819f000481192391a2a066a001c071002617ac0678ca30d52285406a81970222000c63c8909047a100c7b040038bd604545278003048d0456000844703be04544d3893b042647bc2898397199a06e467441159d1647bc09741118002430c312821704ba2ac420c82b3054a0e8c61c81391161035600085eb0d520c1c50a87a505023fa4088811525ca0fcc1fb80d504762ea411c8246822b061c811809d0ac2088c94c83f701aa08ec1228a4c81ab2f545be80d517550446000870b029a3fa41408625042e0ac442d8857000e045c2b840cf8bd613cc69f807100261a742f680cf032e106c3288133022a08ec1238111067a04aa088c111175104563288bd5046e0452099c00109e61a742f68cb50c4a4d141d18a131bc230e48f78e8f0a26344c293880f212a04cc20e89bd046504ce0bd835f20c504ae542812b17ca2d7c5ff8b09156a10b42d9412b83160444114882d1062149483a882916ce2d5c54b4111831608a4416882b10621ffc3c0907510522dac5ad8b5316ce2a5c332854d014e04ac30786d110c220440d981b503b2075c0888133264a149a001c0030e3629e452b858914cd04d61948398822b1f141158aa30d122faa067c0710026033c08a81ff1d6e107c8e18225026a08ec5d48247031608fc78591390782310c5e8413597aa107c2f58135149d07fe0098071019e045410f8227048e0004385932303fd08f65d48239831608fa0ffc5eb03fe0fdc195856116f62ea40c58229047e20b43a0828722721ea4443931d1666108411c88dd0e2e2f1c330823d040a0d841ad8f8f09be24c437a8aba8473062c114823f0e8201944438ee7006623742448bc6844f087c0ff83f70475087e5ea8bd30d9e07fc1fb8bab018608e45f58683155d07fe00081fd91361dea08ac0010e1617ac2899345022a48e420f91c2822b000431286330e161584195821910b622c444e857106c20d7c50983ef083a108437a8bd31ebe2f12067c70b0bd634fc0388013204640e490f8115049a107c11280cf03fa089c1238187045220ac11f8503021e2e6c5df8f7f1659033e8118225083e061c067821f03fd033e8118225083e3adc11d80ce849b00042f5870b204615848cd88b0848f4b8453e4245975208fe1148741110e2b8c21a87f3228e1b6c5fc423b9ec61c6c7cb4239845608de437905302b908ae38887c50d9e304a114c5c910c612f45f0422797ca2ffc58484eb156907f60fe8bee843f1c6c5088a5714f213ac51241ff94ea296c2038c1b094904d606792b71969033e2038c1b026a1d0443c80ce826b07a409a8be7180213ac5854115800218cc91c8513260615846c2407180260dbc0388fa70aaa06fc94e406380c60f32038c001002604540cb807106de17ac0ff8ca3142a144c95d821314fe31e45398a69146e2b3c87d4213888e077c1e691ef127507fe2f5841b0ca207fc526800106de1904109864d1f4e089c325805710be) (ReplayFast.packedGroup 6 0x3e9c49c806f25a20edc1c28823079a027c81387e5058e10da055c003000e003c0cb85dd0ade02ac08283a3083603a450a844108990416000870901164d12074c0010e12106c3548a151f1a324c2208d6502b20f32055c00f015603a46e580d481d303543938ba716922cac5cc8403084a37d206ac10517961b3c5d281f916ed032600085650ade0e8c20d9341095e09f47c982ba815700040018007001e065c2b787091f4e31242578095069e194c1d18dd101fe29c435185a8812b106449488cb0129022626f86f5095e41144984063a5a6018a007c003000e02ac00785650ade022405a884f014b000405240b580021dea007c5dd08be003c6e58a48801f27143938c8f1712003c5d387fb20a607c2055c0010006001c2b2856f1f4e422c3bd88cb00021dec384884f257602961128d370745004e0c68dde800f001c0958003000e004c1b7804b012f159404e85ea809700041b7804a80bf025c53d4013949e292438e8a4c800f004c0cb8007000615bc2b2805f014a285422381df1276037c96981c3016a02ac4d386a8816b00040ef844702421b3418b80b50dea2f445e98f6121ba3d8a05acf391d0a067c77f40a588364d0c1d1405f80020dbc04e85eb0097190432585130169004e0008007000615bc2b2804b0026017c2ec908b014a085c10983f71d6e20947ce405f8aca2f5402f8a150479017e2f5845f00be2ea45bd811117a220b42928aab177e1a2483d405f80021c2c31985131f0214443668673066e1202009c0010096000c2b2870b000e117c31c908b013a17ac320805f00262ea45e38b2d1736062c348816280272fbc60a86810025017e08e864b207211c2025c00100061594385804b0bb2422c04e80a50e362e9c5958b8903164efc87a404b800615942b7800708be012c064805f1ec61c6c0c58b79173203542a692e51f12043a02fc00100bd035638d925316f22aa44168685014e0e9a064c0010e162eac5e980a5043e0fdc7be80d523764b44865404b800217ac22f8639211619040258107023a04640ea915107ee0324074411d942a1e949728449264103260ea818b019219fc83f41078c8240e42be40e996de2e4c36a81f88193494c47287410daa221c5928bb908662372025cbab16fa05745ce8b2f18222f042a68685105a012c36a85b10a4a07e4580862107ee08147ce40078006001c0648c9116f62ea45ea8b4b097a297c14d8cb10b922bfc7c2911b165903260008565138a2dec5d48bd5031612f42e4868b0e82221c8458fad1659004e5f78c05157e07a425e8012813b00042ec8c9b0242333c2c84013814e40c2003c003000e004a04ad2f30745004e658856f01c2004c38e8b47020a43e45d2401381c22eac5be8909169a02547a68fb30f66188c5808847165d001e00189c5000e1c745d54007938a19e438e81e9105a1d0429287ff10f2421438e8b7d0e3a19e42b7845f097a1374053867916022ab4195840d10020da45e08205239d000e00389df000e262c00389cd000e000c00985dd017a02744e9884f084217740648a15133237144df40c98c661a144e789bf134a275c3078fb0813b18cc34286ff0bb621b48238087139e274c4e889d7013a12e47ee860f1f16266205ec5dd0bb60a12003c00716f6001c52680130006001c2ee85db17362ea45c58349031612f441688310f62201c83a80bd16960324571886b142a2cb45558425120d03265a58b8b0d360314888842904f211cc49e90e90c6102f65cd854d171621b45968145109e411c21087cf15c502760008fe9275e42840188029099d001e08e8003002617742ed800716f22dc451d8b6f16da1b3c0f8818b0a9a20b441588310e82201c40a878920ea21e49e18a99142a2b4487088d5167221b44278b1b08424532003c001023a000c00985dd0bb61c242f68685000e065c06784b901d2213c210809d0d52022c50a924f1ac2032456687a315ad027600080e1019e065c384841b0ca2027476e8f0925a64aec05e8e1100f601dc015802709ee054c247875681d3383452581b31481032607080c8819f2cec20182228193032406291ef0356214204ec197019e106c32880e11bc23c1426b8dae81130004384831c800f001c43683c10e12158404d92e3208e4bd43544007800221b438480890d52022c50a924f1fd20c1c6b28159013a001c42793af0c76362c130848d0309001e7c68add000e032451f8a471eb62902064c1070c0e03140a8408990da033c0449047026603a41fb819b1d6e032420e86f5142503a6099863303ca033c1118379018a07f431d8227083e04b48f78fa101d1089e000877b0aae159c24784b70c6103a6074841d1bc2284c21583eb04b2145437a8947211d07f67c692b725ee055c303845d02a3135c6c08d7f0372360a099d023207246bc90a40cf9496290409c81b281130004823886d0e12022406783f703fa3ada067c223019e1aa41778add02a2031416940cf978a06cc5d14089819e0794113840b081204cc54d8a9f011211ec062869b2781089e811824b044e088a0f2c1e515ad089e80a8f1b15ba0544062842f044e432471d8e2f06ea3802113ce3d1c620dd4701422580021c246af422397122e040d9c6cf03f104b61d192d31bc50476001801304be176c2ee8fa70bda0e7c38480570c72213c37787150d3a1cdc445888f212a))))) (q (q (q (ReplayFast.packedGroup 6 0xf7c20883d901ce04ac087833f10b504ae1ef83371b6608046ea820a81cf1b7442d800e81bf1c1c05b401b8e462772000c00113aa0f2c6c7818916462e7c3d987e10e8217547d78b7280030f2c4ea81ef00021c1c0f28b91193617542aa8197017604ac06f400193aa1c1c2b985e504ca213c0e9819b03060b5c7fa81e5000202ec2a58b9f0796363c0c483c506362bd2000c3cb13aa15cc2f28ff51b1e213c0a785e3032e0624383844112d2232c5cf885901ce00040ea854d26163af4645801b0f0a09b216bc18313aa15cc1e5818904ca1c1c0e981970e0a1ff488d8b9f0a9a2c8c78b87b3028a0c7c37687dd192e0df4430418393aa15cc1e5819b0e0e060c1e5855f000e0c5c78b83c9173d060e0c185e5109e178c3838ff505ae157c05d42d788824b6c422800126dd066e4ea85730796179413285e30e0e1bec01f819b1fea363c677855f000e0c5c1e4896b11d62ff20cdc3cb0baa275413286fb0b26065c16b89d504ca1bec677819a85af2e7c3b38b22833727540a787070466066c1d1855f0426105216ac18b173d09960058ff505a624dc0cb81ef002204342ea8f171dba30b41328aa116e605d45cf4265985a2a845b98b9f04ca2ec2169cbd900150b462d5803e8447088c167c55f22350b1e259807710e6003a15fc05f0bc504b6284812c836f192c57740c7831a031c0db86b50d7a1d0482b86670cbe4d6a15ec4270dce06dc3a090570cce197c3f183d6857714f492742b98bfa1b742d7825e851f1bac14742b38bfa0a620aac0ff02a90aae67e82a5886610945a6428f8d2a08c416742898bea3aea128c6ed112500be39489a0805718e4354864b109e1c24285849308b2003c0fe802b005e00c41f2828f0676328c57741e58112249a0e9cc6103c90566055815882bf1554090411f997a0fc206ec159023e0a2204cd0b901320372077c4bf0d36031487782790852063c3cf879d0fbe1f842e680ef0f62201c3c3855305aa444487081d304a2126c0af85368547153458a429b85063a720dec7af139606f45b042998bf2097a14bd165115e448a09cc13913150a4e4578398815f22943cd80af05750a361fe8af285133dcc9018364850b4bdc9f492b306c509ee50a80d51ab63d62139c0c50f62201c87086a305a109be389835b0c49026604c800e84db407c0e6408b81164d12132c69f00250986087844884bf17442fd800284ab0514596424f8316063451b400180020b8a126c0010a25092e0008272829b00040a640f3800203ca123c00109750916000847c847f0004714423d80023972045c001011500f6000803c821b0004086420b8002082a11dc001068108e60008dbe846f00045ac423380021c62115c0011e5108a60008f5c844f00043ad42258002479a111c0012725087e0008e08842f00042714213800247d2100c001115107f60008c3c83f700046ca41f980020bfa0f8c0011ac507a60008d3883cb000495a41d580024aea0e1c0010bfd06ce000890a83570004649419d800221220cdc001264506160008e4882db00046ee416980020aaa0b1c0011b7105760008ae882a700042bc415180021d42099c0010ad904c60008628825b00042a2412b80020e1a090c0011f9904760008130823700049d4411980024f3208ac0010ded044e000819c82230004824410f80024152083c0011a2903a6000933681cf00048ed40d580024472067c0011fc9032600092bc817b000480740bb80024b4205bc001222502ae00091de814b00048ee409f800247da04ec00123a5025e0008742812b000462440898002046a038c0011fb1017e0008ffa80bb00047f4404b80021afa007c0010ce9001e00086cc800b10bc59740038b9e003c2ed8003001e001c00285650096177485380bd109e3f3c318838f0402401c354404b8c4e276a002c001001e3e9c384800302421774853804b0ade001c0028639050900160cb85dd13b61bbc6148c1d1e223c4c72f80051d4d0166000908a809700040018565001e1c2400385dd208e422c62490a7066e4854142400f800e003c02580590bb201740b689f3140627244f589950db6045202ec113140d0166025800f000e277c0b68071140d012e00180070096176404b836f00b9012e001800700ba012c2f5400f800e02a4001800700021594845870b013a278405b805d0c72274c4e689d113b23d3c7ee4007800e176c00080030aca15bc00385dd214e003c02c8197011247dc20c8ab107463744096810500be324478384f71715022602c8197001e001c2ee80030ade022408283a307ee106c0748a1514e628b451b8a69082637d2044c003000e003c02c81970bba02540558197214e1594044884f1f9e18c42208d9b1c360b942d08bcc811332440cb856f214e027c031808913f62fdc60b847b17f1027e0cb870908820294073809e814b15bc1d180c908310256000856f0e123e9c62484af012a194c1a783a31ba203fc02f809f81762f3202cc001000615948458001001e000c2b2856f000e0164082884f0ef6029202cc059013e02ae6e58a7a813f27145e88c8f1752062c0fd4059813e15bc7d380591499027e2b28225109d003e00080070bba000c2b2856f001e065c05591f708320e8c6e88105013e03546478519019d027e00091f708322ac41d192d302d22a2c38486cd10d60db438a85ed0dde) (ReplayFast.packedGroup 6 0x228c05680110042007c0c9806900ce07b400c806d018e170c0128a130e260942012c0c700d2019c05681ed009e0084061870900320094035806d24d2351c913823d00e5031e00c8021003e064c05680330579030e05680191b6502b60a185d1003202b42e8814319a902b616c898080e74c64063404d9146062c0c489108033019c3f48018807b04741b24019904e00f4451806900ce007c027805100d601b4056801911820f3402680b912ba04ac46d80a712da062c039404d807a006406185cf12ed006606180ad009a23fc2e780ad009a013c02888b3079a006445188f70256232438d840b120a23f4320818b094a1b54480404d80321c3416485cf003202b4459804f00a20f34210801f00ce02e4095804d0e3600f4077895b057208042f5404d80321c6c026412b807a0b5c224404d9146236446986390572062c46b804d11a103be00c803d11460144053819b125605140c58d9e818700f40b48018815b02b401e8231003102b60568331114601a40338021025604fc06183f31b3a0e8a061c0ad028e1084451812b263200f400c83f701de23c436b86dd0bca25b42e780c312b903be49f80190e1a228c46e88810e7e0b242e788ed274a2472056c0190e1a02b40a481c501dd0526056803d00321c340278051079a111c16b841a815b00f400c80ad01de0524489871b122d0526451804f00a2100c6b740ef807a0064034806700d601b416d88c0815b4c6409588a300d2008409f801f074602b46e8806d00ce01ac6a382d724d2173c6cb803d0032013c48784031bc603bc46088bd115a182c45540ef9146013c02880ef14de13dc4b0403d80321c34451806900ce01440f588b303da00f44138149046a04ac14e890f0832096c997414983d622cc14e806900ce07b498c82090292011214ec8a303b624ca104c8b303d601a4451806703da00643868051109e013c21e82d70ca2106c53789328293052449f41eba632176c2ee8143117a22e445b8f5b117507160958418828717742ed931900ce01a40f580c7803e00840ca80ef127e249423d8920808b014c0278051038900664a785d11266228c01082df003e064c033806903d6013c02888b3079a108417280ef0e260fdc02a86390dde1a74012806d03b624fc495890f01c2031c4668e0b1d2e1cc441a888d0fd6190493a8ee1089e126436e85d508c6249405c86a7203e0a8c0a18da70ad61e9c1fb88a300a601142c985f709ae006429186f912b220f410482750d060a72172c8a300ce01a40f5805100790b7e5ec882705be01a403381eb009e01446fe42df80d201ac16f871307ba0f6417283bf0e0e1bec2af800685cb174443682e38066179216fc8a30ba2002a16dc71b117d0b6638a8cd5128507167558e1d038a3b5a16bc27d06023522164c94f0e3e24ca074c43d01d10a9616488e284a3094462982a4857b31bc4a142a592ea259c2cb898285072dbc45a814511ed09b64ab8725126509464b9804312fd08d621d814681d30cfc074419b8e1a08c449282b9033624ca118c9570e362522095c05300a204aa100d061123906ae138883e8337253c0b4c71f12ad052647a823111bd051e198887c826b1c1c04b412b876a04d2077c055009e01444c440ab871602ac82e408d93ba02345e840e7a7322ed2071cab113be2ac404c83fd137d037e13e830120de460c17540af81761bea04ccab1135900ae38485e321ae14ac015821e812f285406a86391aae12cc439408b87ee1c4c7494071831e153418f842504a21c3c1e240658ba200ce032898b00ca290c3838037026600cc2ea80e700e2177c1e7853f147a29245208a2f147605243468cd30c1a3fd45054071949e290451782bd144d01963838037026607bc2ea80e700ca01c42ef84450116076c0708edf054a07da045c44503de24d46da8edf185a2edc5cf8b7316463e147d7407180ca00dc2f3815f00e2099464d834f0e2501c601985d50a7e01940f780e703b6145c0708ee480cb1c1c01b89b9016d00de06f871301ce10540f785d50aaa1c1c01b85ab0dba326c0f2857100ae16442298ccf046a177c282850f0a16287450f8065079a0a0c52188a5028d00de00589d501ce00cc2ea89db06aa00dc2ef839c806f07bc29f80e28067175407385550e0e01c42f3815f0e26213c04581ef012e1054095879510d60cd405d838f0132326c005803702d206ac23386a9091612cc1a38541006601e432a846d0c4900de2ea815f0e26213c095886b134a1c1c2aa839106da0fdc0458573015e115c22a85910ad600da057c5d502be1c4c427812b10d626944ea87070aaa02ec64d841507ee022c2b984cf015e1aa492783071a82038e60e8180815f1754267801f0ce60db43838ea5017a038c03c8309015e4c5c3198fab006f00dc4c589cf13a603bc4df412b921a24a426784830881025e0cd834f193501c607387070bbe04ac0388485090e16142c780970336002c136861f03de0802136c0e702561c1c03884870a16003c02a826c812f15543208097193509b63838133066a0a6c3fe4065888a111c03288a48257155438380070bbe04ac0cd800b13aa082e00d89e084031c1c222824d0799066e4dc818383de0432095c5550e0e16ac2c880c980ae326a032c0c900c903de07b8c8481cf1c4c073815f07b2213a073c7070bce037c19c83370e26)) (q (ReplayFast.packedGroup 6 0x4bc03580351d66012406e818902c2028c78e825701ee2084041901b1a6a03b4161903681db3acc52183cd01b6143c7a4856b0d32071a041ca43079a054440282dd010503ae07580ed1e5e3d2c8bc850902e1028e75981611b8600d44ea893b0ad6071c0ab815b01d6028c797800905620dc4548415b84220124847415784b2094c79780091e4901ae6e180351d66012452183cd13aa24ec01d86cb00d60d5c0ad817b025a0abc6918a51038e128c49c882101da416c07b82591aee3cba099c1b90342369207bceb323523c72073c1a90346370a06eca4303de275402d893b00ee037436581a5126903760f789d500b624ec7b98079164624dc1fa828712764eac1f78243112e0dc4157408386e22c5a035c3570179016e0f78a430076029402d89d5079a01d4031c06b02ae3a2c031807721ae07e202dcf7300b60f32019ca4313aa002c008803318160374041818916aa2c5c0a28ecd0352069c0d18da51c96016c759408393aa0044521803b1e06020c0528db1035e06c476f80f71cb5020e4ea8011001600cc06e8a4303de0f3201dc70b007500ce4ea801d03de00ca035c06b13aa00740f7803314860f342c3808319d201ba041ca4313aa020c0cf81bb1be5020e4ea8a4303de007401983cd0b0e3334037407582ba068c0d68e5a80672ecc08680330a9d01ae521801d176e10d4216843315b22d0489c8b22807724d4666401d93aa1c2452180e705860074132855500d601d40058011026602d405b832d065e132c49a8f030a0e020c72d81b1035a36c40ae92830ee600ea041cf0302a6020c76f83cd035e4a0c6d84083859a016c1ac40758aaa01d40cb406b803a15544ea806b00eb02d4005406b803a2754384806b0266002a035cb9501cd00ee2aa90d320a201ac2eb803b0b5a12a42b491e9010601d4264403b8ae22a34234803a80d701ac709416f9d8a2ed200ec0e70e1200742ef816f0aaa077c64d80b5205e015c6f3416f909e0b0c38480ba803b039c1618a4313aa05bc2ef8251173e00740cb823d18aa3fd40458b8324422d0441890750e5d08f60a785df0586290c11e8ed91f1a382c0628b82847b290c6168b83047a1e7a00ec0e702de177c1288b9f0e060b0c521912f18aa0c3400e8cc117062ec455084bf25ae488200ec14f0bbe405412d8713003a16340f4425ba1921c4a128ca4305aa27520b7ca4313aa0b545da8bb105a215545cf86790e12177c64d8b83037e48842eb8c7f151a20b422f8bad0a4a1872073ca4313aa039c56c904710d605bc5a040e795b2039c823818481cf15cc073416f880606245cf816f164508f61fb84030e262ed211ad02f19dd08c672689da84574cac4dd42098412051c5a24209845608244ee422b828e1922113c0650aaa07a2104c209043f051c4ea4209939e08244eb85ed0e2618d44ec93c713a200cc2aa81f0841317b44e784b90d1a2fd433d820913a61c0c10f882d100e214c68486a521d60b1404381850bc5087e4e985c91792061c03242098bda32ca100c2b503db42c411541eb885212fc0c78fb10d721ab435986bb2055078e304812a83c34ed460c40e58876039402c41df8ab20ce400341c585a21bea0dbc147001506ce3b480668337043c03f8066832b155464d85ab016e015c2c884911e460d4c94e40fb844e03ec35441938316494a0c2c1970065050e65181428177178c2aa8c9b017611020b4c3fb2041057676f81a71cd5052e0ef8c59149d03ee07d81b28293078c354402ba1fa054c7ff4025804a4b9200cc0190055051e00c82b2828700640db413f80320a6a095c01904bd048600c8298821f00647b5410780323992072c01901c9040e00c825c81df00641dd40e98032194a063c0190609030e00c8d528173006469940ad8032263a01dc0190075020e00c84c680e700640ae406d803223aa035c019236101a600c81e080cf00644634055803221d2029c0190a75014600c876e809f006444d40458032116a011c01910ad008600c8082800700843848003109e0f6c270800e8007008420686a904d6000c081814a80070cac384800300be000c01085f90045000e195815f00322f64010800300471c2442783db21ae003a010c01906561c2401180450041013602685f31d9d01361448ed280470064195870900460116090887f0aba012a011d3270f9a1aa42598539008a21b4011404580320cac38482bf1ed5008619580450b9e435c010404586564ca4436802523a24b941f992f7050a19cc959863306c6098c1858fab241d009638481070309008e38485e321ae087c067810f00460f6c42740238e12033c14584ab02221f34195870908b218cc14240218e1218e42f1864b08b2087a00fd2530b9212f45b740199166006403480670042007c027805100d601b405681ed0046009407480450a8e140402e8195061e0ccc23f4045904e008c01280e900d600640338045061e01a405681ed009e01442d08942808b008c0568019225e0af2012c0ad0049008e0568023004b09b400c894280470094010801f032601a403380ad03da014400c802300d601b438486dd053a0af42ea80b90a92013474b8045062a0c4c7fa886b06760a0c04a81dc808b01a403380ad03da0a74010801f0326013c00c8051057a013470580250dba178c03685d50a92011402a805308fe168447082a4804b) (q (ReplayFast.packedGroup 6 0x42a020c0530d52011438580410276012a022c32b0e16013c003404186560d9407d8055265221b4020809b078e25e497b8801008a3f3c32a409b86560d9404d864b01d1026e19580fb0c820da418486e280bf09c4147404186560da41b280fb25ca0fcc97b80410c820f1a02ac32b06d22f6402a83f3050e01040aa8641074602a202ac32b06d20d9407d8bd900be42dc77691f325ee010432083c700aa4bfc04d405f97b21c2c1f4805f0256179c06780e680bf0364195870b00bd03660a385e480a72f6406c8053028e4652082c25517350366001871301b2175a022c32b00ba011410a91672391026e095919480a7014c1de90cb026e0cac1b1810500a60ef486581370e16026a082c07d0e161904110804b23a1014e326832b0e1602dc0298105004214bc2f141058a66178a07dc26907f103d64f081331375030e7da877d1f0502b600b80ad1496045c3918160815b005c0618a3f0aaa0ae4521871f0159030e2b980170e2a030c52685d10bc9030e00b871f02b902b65268713003307c40324017828e293c0568171149200640bb86fb0e12175c00b8555037e01fa00bc0170bc500665218a4f02e229243848713131607bc42780fb219204340b88a49149e17540828a3b13161c3438480ad14821bbc31c86410df61cc45238a4500ca222c3408a3f1a021534353803b09be17bc2f98e6325b2214200bc0190c721f3400b819a815b02b425a80c2815b02b42e8898b0e2616fc00840c381ea030c51e40f582e2292405685d11486262c09c8a3f0b56292c07a82e0827302b42ea8a3b02e229242e88a43148215cc35385c30c72291a061c0ad0baa28ec0b88a4913161c4c1fb8a4102f628fc7ee882d0f5204e406186a914160bbc063829f04e2285a09cc17b147e05c45248533027105ee05685d1148616ac2ef83ae827302b40b88a490ba215cc03385c2815b05c45248a4d02f605dc2d585bf0c8229142f186d5015a14cc03340ad8b5628fc0b88a4906de16fc2de80c302fa02b409c8a3b0c7208fa09cca4d027229020bec5ab147e29340b88a4914821f3451d8139827243ca0bdc5a70b7216ec2db8a3f1496173c0bd8a3a8187030c354417b949a1b3c5208fdd21e620b48388171149204e415d80c3004232d431e8a3d1686291a0b8c147014f32b405385d10baa28ec0328a431316290451f854d1fba25044188a0b20ea1c94527912f109e3fd451780f7084205a451040a782e2293c520817b147e15340cb818713161a7489790471416175450b8d5d061a19f451d921f0d1e09c425e80a7186209020bdc1970aaa07a438941718e4a05862e88a4282bb051c521415b8e161c4c42783db001d055e384800e82a7051c08641518556289a099c427137d00ee2b381be805f106c001841e802b274c099803b002a000c01785cf13aa050639589da8077266401785cf13aa01d401789ad0b9e27540f0803a805f17544ef40158baa277c01785cf002901d639489dc805f26fc01785cf13aa05442d581330e1205043958075133d04ce09989e082a300bc2e789d50baa27442a6815110de414c7e389ce82a319443e2803b93ae1cac32089da805f173c4ea803b005e1ca44e3402f8b9e00ec0178141931604f613a8401031e3ecc25683d50e821ac443c822c805f00bc4ea403b933226fc099803b027a1b54200822d10de414c7d284ad131504f64ff89c31316443c6e241338baa277c2e78132807718d401d41338e3e2752097c1cf241904960fe830c822729045908145171d00266da8008820f1c1c384822e8207446c075890281f3176c0c240f783fe307207ac5db030503b633185ca81d705f411940e7828e175a06ec70b03bd036630281e2816303e40ce40a3838635aa041c5bd0b7e008202dc9510df501260de805b009101d631c8075032901fe2ef87090192379a01bc5db0e12044c01b40758e1202dc427806b87061bea02dc71d1ce90126648824f14e500ee262846f0b9e00ec02d86c30ae201ac999852b0c8243dc02485111f8616140a0406b807611bc02d86c30ae212d4362870b0baa484c2628657230a4a742df806300424cc407a8511260611ac20d836480b701ac02d807f00ee11bc90980750cae03a46774075a66642c4067406b80b601dc23792131f2a26dc7a380291f860b1c998405b88de484c7ca80632662016c4e080ce80b711bc909805b00c712cc296802080b711bc99890f7098a016c255851080b711bc9988f95043200ec2ea92130b9e0084058810700460124320929d042608bc2c982d1165229245d28b970ece276a024d33121ee13140928550807711bc90980490c864ccc01d81031f461f2a024c0491f2a12cc23792130a5a008409e805b098a1c2411d40498ad611bc9098f95266200ec405835f00921bec1a1405b8b9e17541174049a1ee13144618510807701dc09e8f991f8500d667d8314806739ec37d400983de016c0198a43007627540048153127601d40528062801327545218edf03ae0764377803b079a3a840528db1127600d40d78f0301060abc0048049025a15ac52884a3038d002612c825704a635b477580091ddd01260249013028a03642b581c680b7290c01d89d500b607bc49d8f7301ce04bc099806b1e72020e0bd835d017901ae521803b03de275402d893b1ee60f340998dc301d6084401986ef01ce) (ReplayFast.packedGroup 6 0x26fc4cc8275213e0f4a032c01717b226b2022c23501790006000814700ca1792000c0fb1fea02a403581090002216407d8ff5008a051c03285e30a02435c435912f032e1c1c0f2814f0df613d446581d482133fd406e400180ca051c00085e2815f00fc089400181f63fd4054800100d70b4408940018e0e03ec7fa912f028e0114427844100d605340548421032e027c0f28713029e1bec0578479071215642ab8023027e003c09882030a020ac415b84f50212045c0008a4280d702542b4806a822f17540a3889f029e045c3f391b309ea23ec5b141178baa053c37d81c50ad239d40ee8b50815301940a380fb109e44bc05485e30286110207dc0fb008903e611c83a280cb03e40324113802e2bea022cff50089042e383800681f73fd40db40f9a25e065a074c1470bcd03760a3801715e903661a786fa81af1c947fa8aa6808b005c4d64005800a011204fc147002e302204cc2ab03ee0542046c0171601010e00b8147001626b201ec043007a246c38f808d07ee2cbc056831f21ca2eaa046c03d12360f2c161844b0e3e1c3405685ed121207bc61f8f3e80870f2c01e82c315bd00f6046872b007a2bec18d83fd174a349c524403d811a1cac5d2803d154e04f4524403d8e56010c88d870d0bda08bc04f8581172e2e941da8329020e00f4021911b076a17b4083872b03f6050410e9255214a2eea046c72904f20f2c38680d7109e02b42108099174e0234713409981ae213c21080ad04f20b0c32080c301322bcc1468ba10dae0c6c33f936081330f2c3868e2707fa0262061c84f0e12027c19483b5223618e405585630185035e38f85ed04f20b0c1e5870d232a02b4223814b1756389c1fb8cd10c720a5a061c29306cd030630882768177083434186d90fbe1f743d487c31a8a486c337834b02ce25ea03cc31b085a0f4200bc713028e005c02ac0190bc900de0a3801f8232179200cc5550031005e00b89d300aa03dc00f87e10e82494c91089d10bbe273a00fc01700aa03dc4278421137e0c6c8944017909e01540a381ff032e00dc383814f0e2a005c03c81db003e03e40e985e3171e3a5c08980bb174a00fc89e401f80aa065c032842100aa07fc01b8715002e01e40ed80c107f6007a060c197029e1c1c0e98e97028e178c2108715002e2cf42ea814516722c4c25e80bb025e2d1c060803f0a3e1174282901e803f0c6c1e887e10baa1d0400f407980aa0cf40a38b41003a2e445cf8d8f0636213c21083c8806f00dc19e807880ab051c01b833d00aa02e400589dc817321b40a38707109e190489790470e2618e48fd81e500fe03741ec83db0492178c05c815680ab1c540a3801700aa276c5d88ba5225e2a9c20280c3018b17545bb40558e2a051c00b80370e0e01545d989d5003a2e445cf912f208e062c0e9884f10da2a8462a830d164610140a28ec321923a6a02ac00d00aa1c5400b8707225e411c18680c503b6273c11885df0be600fc0e9886d13a23b240a289ba818b411c8978715002e00dc02a80c501b208c4569818b0bbe213c43680d70842494c4188789039a05142ea8a8f1636101406140d9a25e1c5400b803700aa031406c85df139e2a6c20280c30baa2db206cc147225e411c18681ef007e178c72b850102b503160a381ef0e2a005c3838b81174e4e6c2ef912f208e074c436830d27a6044c7564055828e07bc38a80170a3a01549cd912f208e0c3456b93d3018a3ccc8bc8e1e80ab13cc02a85d501b1015625f851d0e2a005c0c585c9208e44bc416880721c22a0c20280c30baa2b4201bc147006e03ec4ea40378dde003408580fb01d21bbc19e803713a601546fd833d01d2045c01b8713021603ec377813300ab21b443589d1134a1b7c02a89be82671c1c0a385e3049a0f040a381ef0e0e213c0b6815903a100de3898227006d045e07d89da821703a438a801681f7051c07d40e9828e03a407dc6ef067a002a074c6ef0415036610489cc815702ac0e984d5044902ee38985ed0e0e21ac1118415028602ea054c86b0269026e05b85e4810b02b40ed8b9e8103062c802925280ab1b4c18d876c801b0154006872d00d3051c13289d4801b0154006808115510036056806900aa2774042868d174e12fc0c59221001a0b4c5a4408593ba2e9c0428fb5203a40ca042c5d316f102067fa8079836e2772034c055171201a42ee89dd00e3004438940698d3a051c6d940558d3a32c464a80690e4e01542ee8b8880ab1a7464a8cb10bb602b4034869d1ef201a43938b9900e22cac0a280550d3a32c42a684bf109e108421e8ae1018a0212038c0550d3a21b4658405580d219e4393869d192a32c4038886b0bba2b8402a8dca80e301a43938b490d3a2cac03c8b991b9601c47bc40798d3a32542ed8cb080d31a7465880690bb63252034c69d192a32c42ee869d173632c4427842100f2372c5e887030dbe2e2c25f808121e24e34416882b102a026c571886b020a2cb482c86f300d1026e13c827281031a746588079109e10ec34e8c95196202042ee8b8a8103372c0408ae3165a10bc5cd854d020a031425f8085a24a062c31340818d3a411c65840798d3a3de45d44069863e10942a68891271a15349ab4055974e2d240f58b8880a7160c109404f869e001a025c0150bad001621a8004808b02145724021810201e43d0802100d2)))) (q (q (ReplayFast.packedGroup 6 0x213c004401b8036213c1b7806701320a1c035c0c5019e179a033c84f06de09ec556869d058602b4377836d0c822f040358b4d04ea014c580831b01764e1c4f0401b8e2a02b421684350866006c0338b4101ce02e4591870b0235019e38a801280371c7c391801b015a10b45b4871f086610d438a806701ce02e4044811b84f601ae281806b008d014e7ff911b00a6074a035d0b70e1601aa087c043021e065a058c0b10321045e38d93ba822700fc05e410f87d2033a03fc70903ca01fa085cc4115720702082c18301ab04144ea40cd865205cc86c8173019901d688d85c1045100f60a389d500e201b44ed803d00e901b610f869d028201c201ec9bf01aa269403689d5007a01c2081c06500710356036836f02160c0450a80d504fa040c31c824720de00ec1ad8c9b007219a46ab92a526dd042e038864100da27544df871f13c2275c4cc886b0daa26ec876898a80db01c403685cf139e043c4e6406d8242190415c89d10b9e27344eb810b00da05fc677410b8daa035c085410f8d0a0ae44e889bf0c82275c30786d502160fdc06b89d3069220b4292879723d62692085d0f313a5042679f8e3f274e06ec7dd8f02820b01d4038410384fa2854123896e82030b0408086a8801f15642ab813f001d012e9048042805b09842224029805200b409340018002012a017c001005d03fe00081048093000402440f5800205ba071c00101c503b60008eb681cf000471a40dd8002325206bc0010ca103360008c86819700045a240c780023a42062c00101cd030e0008e4e817b000465240b98002083a057c0011b75028600087d8813f00045df40958002106a048c001155502360008b7a81130004596408580022b8a03dc001176901c600089de80df00045e3406980022d92033c001169501560008b8a80a300045cd404f80022ea2023c001083d01160008afe808700042eb403b8002106201cd11b0072086c0418ca30152178201cd11b076a0ca41b3836f01d5006e0008bd080331aa40489380802f11cc165401380024652004c22f0003005c5ec814f032e1c4c009801900d2015405e8001028e0c3400b87070012007442785e3024a00e475e80510df6043c04a8d9b04de4fca004c147002e1c1c0618445001100660a3801b002200640a382e28033006400080550026006c3838067109e049401c8a9509e900e60a380170e0e16ac2f1855f0211006600b835d0032051c008801a803315ac37d40138072004c00b801b000200340218019008a0b4437d803b06ba0e5472980cd033e395a01dc01b0e0e00ec538404580363b640ed80ac803300e402187250026006c0008bab169a063400c40438026006c000814715422d045cf8175008500e60098055003600040a38e751762006676c85f50be63be477d80cd0ad607ca009c01300320034000801b002e033402a8147008a00e45508a9301ae063455682d1030100e600080130036033400c80450d421a8c34f90f71906051c178803901ee30b477240458d46006c0a380f7010a3b9201cc01b07fe09d400686ef0002005c06690f70142051c3868707031a03b47728e191e1200e43ef87e10f5222143bf82a1098612fc0da8205019604a40b288470ebe1d8c68087d10fde1e2c0918f01069e1be400381810a962c8c3998cf703cd00e6023801b07fe0634076827501420f5435e8327064a090426184bf0982032c2e3875f105a1cec3d4803905410066000801b00aa051c5a38aa7174a2ec457680c48027051c000801b003202b40ed8aa100aa2ec461680850d3e004c021c5d516e500660a3801b01ee005c6d3871300320a5476a836106b63944498816704b2004405683f7002e0cf402a870d0dde326c1d887d71066010c5d28b470e622e5c21681988087326c0a385e5028e28cc37d40198e2600040a380f700861a8c7728aa10032005c1fb801b0002051c3838725015a2a4c54f8aad146604b437d804f00de446c705835d0a96368454781cb1245010e02a8001154d006602a8001001a2a9a00bc1470036002c0388019028e006c0f7800100f6010c1d18415208e005a021c7070112011200bc04300e200640a3801b03de01540008017072901163838044808701c40a382e30086000402a8147061a006400d81ef0e0e411c20a81e51c2901c603d819703ea000402a814700f6006c0cb800b208e0c3400c81ef0e0e07946c88017802e2b0a00cc14703de027c0008019150e10540cb80f71db900660a380190bca213c03880010876232c05f90d702b5006600c871280f7015400b808d15f61c9406e40718086326c021814700aa179405786fa80cf1c1c07f82010e25015602a86ef0171015600d814700e201ec033805480f701dc02a8713081e051c03d884f0446110400c81b30bc501ee02a81470bce019c03b807b00361c4c2078197028e07bc00087070f9614cc063811b0c82111c0a58103127600242b5891880cf03d4033410980a2001a07ac3bd19dd02e600d814700e1015600b8afd0002051c389841501720152061c2cf042502a643580c28037005c00d89d1135a15544dc810a80cb16ac88d401b80ca443c0a38017135a01942108bd913aa278407a8725003602a44ed40fb8d1206aa05ec001250902a6000870700d71904081406593a6019400b89ad17b203da032c0650a9a171c41890750002) (q (ReplayFast.packedGroup 6 0xaa415680a3077a02ea00ac02b028e00548bd805a802b001c033809f1aea1bea007c217003100360a38567000e07bc04b800700a215ac0344007828e003400380bd01220054519801d0016025406c800f02be435c021401f801202fc03b8114803b0054012800a800f01c400e801f00160d4c05e87090ace001a00fc1c5017900760f78071003a065c010801f01ad00861d1803b0bc9007605e801d003f0054005801f05a207bc70a8043009602cc011401f806200a200ec0bd05a2010c00a800b003a13a423c8571253a0d9401083bd00c6178a00ec0bd003a057c05e8709002a002c1b28009046e213c05681ef0882065c2f1803d0216034401a401d817a0b44021801500161b2c546801d06d6099c5e1401d817a010c16886cb09ca0054384884f011a015c0b181ef00790026015801d001243f4005886d006d00460a3809a8013051c004809500720254385804700221c2c00f80b701ca179200ec01d005500e643680128057051c026401d8ad6007200fc3310652002a00ec0550ace0162008c0c300a5002600480110092065a008c14f002216e409540118022002c08c8078802300243fb8011003e012400e80c4803f065c004c147003e00448a0800b001200e4026801d0151007e0048011003e0a0408f401f802200240058039088e00ac0a3801e80731c2c384814b088e03dc6664009801200e40a380908073004489c800b0012003400ed0fd00ea01b2004c011001202e421f80e880130024008805f003a44e40058329067a09f41618291015a0db401c82eb26de0e2486c80cd03a211fc12c80e105ea1ee43e88fdf07d6075c65d811c8013004402f9139001200e48c14009803a1d84004403981a6018404040118072051c008403980ca051c03d800b2236044c01c407b828e019403cd2dd08761792032c0650232002a038c015017901b688d809101d5013600680ae807b02b400085a1014a23ea012c0d9000d000e03d8042800301c40a389d50e3e00f40a380d513c201b4000800300fd00060a389d1004a2734000814721ae0172012c9e113a6000c4d686d7009a276406090f306320fdc11584d2800727840368003139a02d42a5804d13b2274c01289991fb620b407d8086809b051c06a806d0099013e1f3870b016e043c2f14009803a00240274069837e1bea02ad11b00150086365807d0041012602481b7028e0352024c40d009207bc02a8603001a019a02ac80d254605e48654049881a0034020400b832e002a01dc04309de4a72005c03b029e038c01e80ad00f23b746728189028e015400583a3245a15ac085812d1ae1002e056803d029e038c03c8edd0312051c02a800b19ca0124034810b1e7e02ac2da80f31ae101e60a38078809302948c1928321ee1c24664850900920202034c0ad1dba33940e480a51c45015602a806880f300f405681db014201565a0803d001601e406580ad007a06240458055109e108457a816920ea21ec3e28bac819702b401e818900f2022c427842115ea19e436b906d02d101e65a0803d01162bd45db80ad031210b438e811700f241d444488dd009a2eba00ac69d002901fe03f85a8815302a42d440c5820616a205dc1010b5102e606f85a8815f060c2d44039807216a200cc0190b51029e8dc85a8813f05242d4402f805e16a2020c0410b51025e0a985a881231a7408340358d3a00d2046c69d0249012634e80488113066c2d44003800616a2042c0970b51020650a85a880f709142d44073821a16a2037c0ef0b51019e35485a880bf41bc2d440558c8216a2028c36f0b51013e7ac85a8809b18e42d440458c9a16a201fc3090b51007618085a8803714e42d44017860e16a200ac84f087a005400b8067028e2b6200bc085002b051c00d804d0172213c21d82c30e1616a400e8017007e1cac18680ad009e03fc05781d31d923a6c2f785f303163b1c75680151a41005e056884f084216a42ef806700aa024427e82d10192005a00ec0b9015a013416192e5003a177c427843b0e1616a41688c9b01920b2c465816b1faa3efc06d85a0803b013497280b9109e02b421d84210bc6044400e80450112014402780ff011a0c64376854d1fba1c0c415837d0c5614c40378635013d00762d4872b0037013405c82c30b52006c62a884f08762c8c9728af5063201ec33c8a43173e017c19b833900e62dcc00e80c480bf01ec9728af50dae0a041f9801d13aa0fdc0408b90803702e44278a43009a10ec21082c30b5201ec591867901762bd405a92e50f6e0c34550827100be2ebc31a8bad0c1e2e7c3498b830bbe006c0538e9a818b213c210803f17221bec7ee839f082e20aa05dc07b0dae0cf42d48679148600744ea8b9101ea02ea053c18b13a9013602680b5109e10ec2a5818708420b0c05680a72046032c59189d517222e7c0c981450dda03144159215102a454a065c0ad0b52033c2e388310f12032c00d827e819f16a4395804e818b2c8c5c88b9f175e4dac92940a7909e0f9c38580b6809b213c1f3870b016e16a4427843b0196029c00d804d00f62bd407a8b910cf21b5c05dc081173d0136427843b1e36178c2d4803f029e0134280824a803716a407f801b0e5605145c840b9801a16a200fc10501b900260788444800b002442780ad000a052c427801e80cf02b439589c4803721a459440098036) (ReplayFast.packedGroup 3 0x14400a80090109000e00780070005005600a800f008e0254063870b0656051c05b8043000e002486b802f005900560068015001e006c978809302ae002401390c721ee02b400c907301ae00b404c8206803743dc056800f003241cc00680090242035c08585b50f6e012a00cc00b001e006400d90f70e1602b4076809d003e042a00dc70b01fa07b200cc00d002b053c1d1400f801a001c33880150032006c00783a2803700643388007001e0054015800d02420fdc00c809507b6001449d4019805619cc003805d0016006415380a700ce010c00d806f0df601140414019800e19cc02e800b002a00ac338800d0746))) (q (ReplayFast.packedGroup 2 0xc3fb80ad001203b4002885d011e02947e180770211001e001800700820f8c3fb814700d5000e0a381ef000e01cc00780510012000c00b800b015a02c400680190bc9003600680f9002a017442783d9008602dc86b4017800e005400b803f01060222001c00700e601440014019889203241e6400f800e) (q (ReplayFast.packedGroup 1 0xa002c00500060f9c3fb8010800b000c0a38007002600142b58032800b051c00187f7000a0f8404d4005828e001c00980030fee0014140806a800b) (ReplayFast.packedGroup 0 0x4003814f000a051c001804f109d00160028007832e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35083 : (runProg 6 (evenMask 217) (s35083,get4 s35083 0) p35083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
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
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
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
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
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
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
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
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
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
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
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
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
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
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h96 h106 h109 h110 h111 h116 h118 h119 h122 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35083 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R Z4896 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1509,(R Z5827 u109 109),Z1509,Z1509⟩,⟨(R u111 Z2487 111),Z6907,(R u111 Z2487 111),(R u111 Z2487 111)⟩⟩,⟨⟨(R u68 Z173 68),Z3882,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1058 117),Z5057,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1789,Z6122,Z1789,Z1789⟩,⟨(R u53 Z2759 53),Z7113,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4348,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1212,(R (R Z5351 u32 32) u96 96),Z1212,Z1212⟩,⟨(R u111 Z2005 111),Z6364,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7347,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4720,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1367,(R (R (R Z5600 u32 32) u96 96) u109 109),Z1367,Z1367⟩,⟨(R u111 Z2216 111),Z6715,(R u111 Z2216 111),(R u111 Z2216 111)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3729,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z913,(R (R (R Z4939 u32 32) u79 79) u96 96),Z913,Z913⟩,⟨Z1553,Z5954,Z1553,Z1553⟩,⟨Z2585,Z6935,Z2585,Z2585⟩⟩,⟨⟨Z228,(R (R (R Z3998 u32 32) u78 78) u96 96),Z228,Z228⟩,⟨Z1101,(R (R Z5120 u32 32) u96 96),Z1101,Z1101⟩,⟨(R u4 Z1833 4),Z6182,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u64 Z2874 64),Z7179,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4428 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1250 57),(R (R (R Z5435 u32 32) u96 96) u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2052,Z6422,Z2052,Z2052⟩,⟨(R u64 Z3269 64),Z7411,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z654,(R Z4765 u78 78),Z654,Z654⟩,⟨Z1396,(R (R (R Z5626 u32 32) u96 96) u109 109),Z1396,Z1396⟩,⟨(R Z2266 u42 42),Z6749,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3501⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3783,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z961,(R (R (R (R Z4983 u32 32) u79 79) u96 96) u109 109),Z961,Z961⟩,⟨(R (R Z1600 u79 79) u96 96),Z6004,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u116 Z2703 116),Z7004,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z281,(R Z4118 u79 79),Z281,Z281⟩,⟨(R Z1128 u118 118),Z5193,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u53 Z1888 53),Z6245,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u121 Z2939 121),Z7220,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z493,(R (R Z4454 u32 32) u96 96),Z493,Z493⟩,⟨Z1300,(R (R Z5514 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2078,Z6498,Z2078,Z2078⟩,⟨Z3337,Z7445,Z3337,Z3337⟩⟩,⟨⟨Z711,(R Z4819 u78 78),Z711,Z711⟩,⟨(R Z1442 u96 96),(R (R Z5642 u32 32) u96 96),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2287,Z6783,Z2287,Z2287⟩,Z3564⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3837,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u116 (R u68 Z1006 68) 116),(R Z5010 u79 79),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨Z1724,Z6060,Z1724,Z1724⟩,⟨(R u53 Z2729 53),Z7063,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4228,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1167,(R (R Z5244 u32 32) u96 96),Z1167,Z1167⟩,⟨(R u110 Z1952 110),Z6306,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u57 Z3003 57),Z7299,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4528,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1331,(R Z5565 u109 109),Z1331,Z1331⟩,⟨(R u106 Z2164 106),Z6580,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3386,Z7568,Z3386,Z3386⟩⟩,⟨⟨(R Z779 u32 32),(R (R (R Z4837 u32 32) u78 78) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1479,Z5678,Z1479,Z1479⟩,⟨(R u111 (R Z2448 u109 109) 111),Z6842,(R u111 (R Z2448 u109 109) 111),(R u111 (R Z2448 u109 109) 111)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3686,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z877,(R Z4905 u79 79),Z877,Z877⟩,⟨Z1519,Z5848,Z1519,Z1519⟩,⟨(R u110 Z2495 110),Z6911,(R u110 Z2495 110),(R u110 Z2495 110)⟩⟩,⟨⟨(R u1 Z180 1),Z3886,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1065 117),Z5079,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1803,Z6136,Z1803,Z1803⟩,⟨(R u53 Z2763 53),Z7123,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z384,Z4368,Z384,Z384⟩,⟨Z1224,(R Z5395 u109 109),Z1224,Z1224⟩,⟨(R u111 Z2012 111),Z6376,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7356,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z602,(R (R Z4737 u78 78) u79 79),Z602,Z602⟩,⟨Z1372,(R (R Z5605 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2224,Z6732,Z2224,Z2224⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,(R Z4957 u79 79),Z917,Z917⟩,⟨Z1567,Z5966,Z1567,Z1567⟩,⟨(R Z2634 u52 52),Z6939,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z249,(R Z4044 u78 78),Z249,Z249⟩,⟨Z1105,(R (R Z5124 u32 32) u96 96),Z1105,Z1105⟩,⟨(R u68 Z1853 68),Z6194,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R (R Z2909 u118 118) u119 119) u128 128),Z7183,(R (R (R Z2909 u118 118) u119 119) u128 128),(R (R (R Z2909 u118 118) u119 119) u128 128)⟩⟩,⟨⟨Z440,(R (R (R Z4438 u32 32) u96 96) u109 109),Z440,Z440⟩,⟨(R u121 Z1265 121),(R (R Z5439 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2056,Z6430,Z2056,Z2056⟩,⟨(R u64 Z3276 64),Z7418,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z660,(R Z4782 u78 78),Z660,Z660⟩,⟨(R Z1415 u32 32),(R (R (R Z5630 u32 32) u96 96) u109 109),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u106 Z2270 106),Z6766,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3530⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3789,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z968,(R (R (R Z4987 u32 32) u79 79) u96 96),Z968,Z968⟩,⟨(R (R Z1604 u79 79) u96 96),Z6012,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u116 Z2707 116),Z7042,(R u116 Z2707 116),(R u116 Z2707 116)⟩⟩,⟨⟨Z303,Z4132,Z303,Z303⟩,⟨Z1135,Z5210,Z1135,Z1135⟩,⟨(R u117 Z1907 117),Z6256,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2943 121),Z7233,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z515,(R (R Z4460 u32 32) u96 96),Z515,Z515⟩,⟨Z1311,(R (R Z5518 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2082,Z6512,Z2082,Z2082⟩,⟨Z3352,Z7454,Z3352,Z3352⟩⟩,⟨⟨Z719,(R Z4824 u78 78),Z719,Z719⟩,⟨(R Z1446 u96 96),(R (R Z5646 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6787,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3570⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3861,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1013 68),(R Z5027 u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u106 Z1743 106),Z6070,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2736 53),Z7072,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4261 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1178 u119 119),Z5313,(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨(R u110 Z1961 110),Z6316,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u57 Z3013 57),Z7309,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4620,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1339 u122 122),Z5582,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u110 (R u106 Z2173 106) 110),Z6604,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨Z3415,Z7633,Z3415,Z3415⟩⟩,⟨⟨(R Z784 u32 32),(R Z4848 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1487,Z5688,Z1487,Z1487⟩,⟨(R u111 (R Z2452 u79 79) 111),Z6884,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3692,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z887,(R Z4918 u79 79),Z887,Z887⟩,⟨Z1535,Z5856,Z1535,Z1535⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6922,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z207 65),Z3890,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1076,Z5095,Z1076,Z1076⟩,⟨Z1814,Z6146,Z1814,Z1814⟩,⟨(R u53 Z2817 53),Z7139,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4392 u109 109),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1232 u96 96),Z5417,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2026 u119 119),Z6404,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R Z3183 u46 46),Z7377,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z624,(R (R Z4747 u78 78) u79 79),Z624,Z624⟩,⟨Z1379,(R (R Z5618 u32 32) u96 96),Z1379,Z1379⟩,⟨(R Z2239 u123 123),Z6736,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3741,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z935,(R Z4972 u79 79),Z935,Z935⟩,⟨Z1571,Z5981,Z1571,Z1571⟩,⟨(R (R Z2665 u119 119) u123 123),Z6962,(R (R Z2665 u119 119) u123 123),(R (R Z2665 u119 119) u123 123)⟩⟩,⟨⟨Z258,(R (R (R Z4070 u32 32) u79 79) u96 96),Z258,Z258⟩,⟨Z1113,Z5163,Z1113,Z1113⟩,⟨(R u68 Z1862 68),Z6208,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2918 57),Z7192,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4443 u32 32) u96 96),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u121 Z1274 121),Z5453,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2064,Z6454,Z2064,Z2064⟩,⟨(R u64 (R Z3286 u32 32) 64),Z7427,(R u64 (R Z3286 u32 32) 64),(R u64 (R Z3286 u32 32) 64)⟩⟩,⟨⟨Z669,(R Z4792 u78 78),Z669,Z669⟩,⟨(R Z1420 u32 32),(R (R Z5634 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2275,Z6770,Z2275,Z2275⟩,Z3540⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3806,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z976 4),(R Z4991 u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1680,Z6038,Z1680,Z1680⟩,⟨(R u116 Z2714 116),Z7053,(R u116 Z2714 116),(R u116 Z2714 116)⟩⟩,⟨⟨Z317,Z4156,Z317,Z317⟩,⟨Z1153,(R (R Z5235 u32 32) u96 96),Z1153,Z1153⟩,⟨Z1924,Z6266,Z1924,Z1924⟩,⟨(R u57 Z2948 57),Z7260,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4465 u32 32) u96 96),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1316,Z5528,Z1316,Z1316⟩,⟨(R u57 Z2100 57),Z6542,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3359,Z7462,Z3359,Z3359⟩⟩,⟨⟨(R Z730 u47 47),(R (R (R Z4829 u32 32) u78 78) u96 96),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨Z1470,(R (R Z5650 u32 32) u96 96),Z1470,Z1470⟩,⟨(R u110 (R u106 Z2386 106) 110),Z6813,(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,Z3583⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3874,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u53 Z1027 53),(R (R Z5033 u79 79) u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1761,Z6080,Z1761,Z1761⟩,⟨(R u117 Z2750 117),Z7076,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4312,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1186,(R (R Z5340 u32 32) u96 96),Z1186,Z1186⟩,⟨(R Z1973 u118 118),Z6326,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u64 Z3059 64),Z7327,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4657,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1346,(R (R (R Z5590 u32 32) u96 96) u109 109),Z1346,Z1346⟩,⟨(R (R u106 Z2186 106) u122 122),Z6612,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3422,Z7646,Z3422,Z3422⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R (R Z4876 u78 78) u109 109),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1497,(R Z5730 u109 109),Z1497,Z1497⟩,⟨Z2472,Z6891,Z2472,Z2472⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3722,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z899,(R Z4928 u79 79),Z899,Z899⟩,⟨(R (R Z1549 u78 78) u96 96),Z5870,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6926,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z3976 u78 78) u79 79),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1095,(R (R Z5115 u32 32) u96 96),Z1095,Z1095⟩,⟨(R u4 Z1822 4),Z6170,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2821 53),Z7175,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4421 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),Z5429,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2033,Z6412,Z2033,Z2033⟩,⟨(R (R (R Z3259 u119 119) u123 123) u128 128),Z7400,(R (R (R Z3259 u119 119) u123 123) u128 128),(R (R (R Z3259 u119 119) u123 123) u128 128)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z4755 u32 32) u78 78) u96 96),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R Z1391 u123 123),(R (R Z5622 u32 32) u96 96),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2259,Z6740,Z2259,Z2259⟩,Z3493⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3775,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z942,(R Z4978 u79 79),Z942,Z942⟩,⟨Z1590,Z5992,Z1590,Z1590⟩,⟨(R u116 Z2697 116),Z6977,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4088 u79 79),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1124 u118 118),Z5176,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u53 Z1874 53),Z6234,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2926 57),Z7196,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u106 Z470 106),(R (R Z4447 u32 32) u96 96),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u121 Z1280 121),(R (R Z5509 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2072,Z6470,Z2072,Z2072⟩,⟨Z3317,Z7435,Z3317,Z3317⟩⟩,⟨⟨Z706,(R Z4799 u78 78),Z706,Z706⟩,⟨Z1430,(R (R Z5638 u32 32) u96 96),Z1430,Z1430⟩,⟨(R u106 Z2280 106),Z6779,(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3547⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3829,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z987 4),(R Z5000 u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u65 Z1700 65),Z6048,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2718 116),Z7058,(R u116 Z2718 116),(R u116 Z2718 116)⟩⟩,⟨⟨Z330,Z4180,Z330,Z330⟩,⟨Z1158,(R (R Z5240 u32 32) u96 96),Z1158,Z1158⟩,⟨(R Z1945 u46 46),Z6274,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2955 57),Z7295,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z545 u79 79),Z4492,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1322,Z5556,Z1322,Z1322⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6550,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3378,Z7491,Z3378,Z3378⟩⟩,⟨⟨Z760,(R (R (R Z4833 u32 32) u78 78) u96 96),Z760,Z760⟩,⟨Z1474,Z5659,Z1474,Z1474⟩,⟨(R u111 Z2432 111),Z6829,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3878,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u53 Z1038 53),(R Z5044 u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1773,Z6108,Z1773,Z1773⟩,⟨(R u53 Z2755 53),Z7096,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4328,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1207 u32 32),(R (R Z5347 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z1998 u47 47),Z6350,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u116 Z3098 116),Z7337,(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R u68 Z583 68),Z4692,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1358,(R (R Z5595 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2198,Z6636,Z2198,Z2198⟩,⟨Z3428,Z7718,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z840 65),(R Z4885 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1505,Z5814,Z1505,Z1505⟩,⟨(R u111 (R u110 Z2481 110) 111),Z6902,(R u111 (R u110 Z2481 110) 111),(R u111 (R u110 Z2481 110) 111)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3679,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z859,(R Z4901 u78 78),Z859,Z859⟩,⟨Z1510,(R Z5836 u109 109),Z1510,Z1510⟩,⟨(R u111 Z2489 111),Z6908,(R u111 Z2489 111),(R u111 Z2489 111)⟩⟩,⟨⟨(R u68 Z174 68),Z3883,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1059 117),(R (R Z5060 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1790,Z6126,Z1790,Z1790⟩,⟨(R u53 Z2760 53),Z7118,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4352,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1215,Z5362,Z1215,Z1215⟩,⟨Z2007,Z6366,Z2007,Z2007⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7353,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4724,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1368,(R (R Z5601 u32 32) u96 96),Z1368,Z1368⟩,⟨Z2219,Z6716,Z2219,Z2219⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3730,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z914,(R Z4946 u79 79),Z914,Z914⟩,⟨Z1564,Z5956,Z1564,Z1564⟩,⟨(R u116 Z2602 116),Z6936,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z242,(R (R (R Z4000 u32 32) u78 78) u96 96),Z242,Z242⟩,⟨Z1102,(R (R Z5121 u32 32) u96 96),Z1102,Z1102⟩,⟨(R u4 Z1836 4),Z6184,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u64 Z2879 64),Z7180,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4434 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1251 57),(R (R Z5436 u32 32) u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2053,Z6424,Z2053,Z2053⟩,⟨(R u64 Z3270 64),Z7412,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z655,(R Z4766 u78 78),Z655,Z655⟩,⟨Z1397,(R (R (R Z5627 u32 32) u96 96) u109 109),Z1397,Z1397⟩,⟨Z2267,Z6751,Z2267,Z2267⟩,Z3503⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3784,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z964,(R (R (R Z4984 u32 32) u79 79) u96 96),Z964,Z964⟩,⟨(R Z1601 u96 96),Z6006,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u116 Z2704 116),Z7022,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨Z290,(R Z4120 u79 79),Z290,Z290⟩,⟨Z1129,(R (R Z5195 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u53 Z1891 53),Z6246,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u121 Z2940 121),Z7228,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z500,(R (R Z4456 u32 32) u96 96),Z500,Z500⟩,⟨Z1302,(R (R Z5515 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2079,Z6502,Z2079,Z2079⟩,⟨Z3339,Z7447,Z3339,Z3339⟩⟩,⟨⟨Z713,(R Z4820 u78 78),Z713,Z713⟩,⟨(R Z1443 u96 96),(R (R Z5643 u32 32) u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2293,Z6784,Z2293,Z2293⟩,Z3566⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3840,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1008 68),(R Z5011 u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1734 u42 42),Z6062,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2731 53),Z7069,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4240,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1169,(R (R Z5245 u32 32) u96 96),Z1169,Z1169⟩,⟨Z1954,Z6310,Z1954,Z1954⟩,⟨(R u57 Z3010 57),Z7300,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4548,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1336 u122 122),Z5568,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u106 Z2166 106),Z6582,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3388,Z7578,Z3388,Z3388⟩⟩,⟨⟨Z780,(R Z4842 u78 78),Z780,Z780⟩,⟨Z1481,Z5679,Z1481,Z1481⟩,⟨(R u111 (R (R Z2449 u79 79) u109 109) 111),Z6843,(R u111 (R (R Z2449 u79 79) u109 109) 111),(R u111 (R (R Z2449 u79 79) u109 109) 111)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3689,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z879,(R (R (R Z4908 u32 32) u79 79) u96 96),Z879,Z879⟩,⟨Z1520,Z5849,Z1520,Z1520⟩,⟨Z2498,Z6917,Z2498,Z2498⟩⟩,⟨⟨(R u1 Z186 1),Z3887,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1067 117),Z5086,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1805,Z6138,Z1805,Z1805⟩,⟨(R u53 Z2808 53),Z7128,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z387,(R (R Z4369 u32 32) u96 96),Z387,Z387⟩,⟨(R Z1229 u96 96),(R Z5396 u109 109),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u111 Z2014 111),Z6378,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7357,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z603,(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),Z603,Z603⟩,⟨Z1373,(R (R Z5606 u32 32) u96 96),Z1373,Z1373⟩,⟨(R u111 Z2226 111),Z6733,(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z922,(R Z4963 u79 79),Z922,Z922⟩,⟨Z1568,Z5970,Z1568,Z1568⟩,⟨(R Z2635 u52 52),Z6940,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z250,(R Z4056 u79 79),Z250,Z250⟩,⟨Z1107,(R (R Z5125 u32 32) u96 96),Z1107,Z1107⟩,⟨(R u116 (R u68 Z1854 68) 116),Z6196,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u57 Z2914 57),Z7189,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z446,(R (R (R Z4440 u32 32) u96 96) u109 109),Z446,Z446⟩,⟨(R u121 Z1268 121),(R (R Z5440 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2059,Z6432,Z2059,Z2059⟩,⟨(R u64 Z3278 64),Z7423,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z663,(R Z4784 u78 78),Z663,Z663⟩,⟨(R Z1417 u32 32),(R (R (R Z5631 u32 32) u96 96) u109 109),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R u106 Z2271 106),Z6767,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3531⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3791,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z969,(R (R (R Z4988 u32 32) u79 79) u96 96),Z969,Z969⟩,⟨(R Z1605 u79 79),Z6032,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u116 Z2709 116),Z7044,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨Z304,(R (R Z4137 u32 32) u96 96),Z304,Z304⟩,⟨Z1137,Z5219,Z1137,Z1137⟩,⟨(R u117 Z1909 117),Z6258,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2944 121),Z7238,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z517,(R (R Z4461 u32 32) u96 96),Z517,Z517⟩,⟨Z1313,(R (R Z5519 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2083,Z6514,Z2083,Z2083⟩,⟨Z3353,Z7455,Z3353,Z3353⟩⟩,⟨⟨Z722,(R Z4825 u78 78),Z722,Z722⟩,⟨Z1447,(R (R Z5647 u32 32) u96 96),Z1447,Z1447⟩,⟨(R Z2320 u46 46),Z6788,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3866,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u116 (R u68 Z1015 68) 116),(R Z5028 u79 79),(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨Z1744,Z6072,Z1744,Z1744⟩,⟨(R u117 Z2747 117),Z7073,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4262 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1179 u119 119),(R (R Z5314 u32 32) u96 96),(R Z1179 u119 119),(R Z1179 u119 119)⟩,⟨Z1963,Z6318,Z1963,Z1963⟩,⟨(R u57 Z3014 57),Z7311,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4624 u109 109),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1340 u122 122),Z5584,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u110 (R u106 Z2175 106) 110),Z6606,(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨Z3417,Z7643,Z3417,Z3417⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4857 u78 78),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1490,Z5697,Z1490,Z1490⟩,⟨(R u111 (R (R Z2453 u79 79) u109 109) 111),Z6885,(R u111 (R (R Z2453 u79 79) u109 109) 111),(R u111 (R (R Z2453 u79 79) u109 109) 111)⟩,Z3625⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3696,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z888,(R Z4920 u79 79),Z888,Z888⟩,⟨Z1544,Z5861,Z1544,Z1544⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6923,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z208 65),Z3891,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1082,(R (R Z5102 u32 32) u96 96),Z1082,Z1082⟩,⟨Z1815,Z6148,Z1815,Z1815⟩,⟨(R u53 Z2818 53),Z7146,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z398 1),Z4412,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1233 u96 96),(R (R Z5418 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2030,Z6406,Z2030,Z2030⟩,⟨(R (R (R Z3206 u118 118) u122 122) u128 128),Z7383,(R (R (R Z3206 u118 118) u122 122) u128 128),(R (R (R Z3206 u118 118) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4748 u78 78) u79 79),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1384,(R (R Z5619 u32 32) u96 96),Z1384,Z1384⟩,⟨Z2242,Z6737,Z2242,Z2242⟩,Z3473⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z938,(R Z4975 u79 79),Z938,Z938⟩,⟨Z1572,Z5982,Z1572,Z1572⟩,⟨(R u116 Z2693 116),Z6963,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z264,(R (R (R Z4072 u32 32) u79 79) u96 96),Z264,Z264⟩,⟨Z1114,Z5164,Z1114,Z1114⟩,⟨(R u116 (R u68 Z1863 68) 116),Z6210,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u57 Z2920 57),Z7193,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4444 u32 32) u96 96),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u121 Z1276 121),Z5478,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2066,Z6456,Z2066,Z2066⟩,⟨(R u64 (R Z3287 u32 32) 64),Z7428,(R u64 (R Z3287 u32 32) 64),(R u64 (R Z3287 u32 32) 64)⟩⟩,⟨⟨(R Z676 u46 46),(R Z4794 u78 78),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1422,(R (R Z5635 u32 32) u96 96),Z1422,Z1422⟩,⟨Z2276,Z6772,Z2276,Z2276⟩,Z3542⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3808,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z978 4),(R Z4995 u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u65 Z1689 65),Z6040,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2715 116),Z7055,(R u116 Z2715 116),(R u116 Z2715 116)⟩⟩,⟨⟨Z323,(R Z4160 u109 109),Z323,Z323⟩,⟨Z1154,(R (R Z5236 u32 32) u96 96),Z1154,Z1154⟩,⟨Z1925,Z6269,Z1925,Z1925⟩,⟨(R u57 Z2950 57),Z7278,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4466 u32 32) u96 96),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1317,Z5530,Z1317,Z1317⟩,⟨(R u57 Z2102 57),Z6544,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3373,Z7463,Z3373,Z3373⟩⟩,⟨⟨(R Z731 u47 47),(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1471,(R (R Z5651 u32 32) u96 96),Z1471,Z1471⟩,⟨(R u110 Z2388 110),Z6818,(R u110 Z2388 110),(R u110 Z2388 110)⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3875,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u53 Z1030 53),(R (R Z5034 u79 79) u109 109),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1765,Z6082,Z1765,Z1765⟩,⟨(R u117 Z2751 117),Z7077,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4318 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1203 u32 32),(R (R (R Z5344 u32 32) u96 96) u109 109),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z1977,Z6328,Z1977,Z1977⟩,⟨(R u64 Z3064 64),Z7332,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4660,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1347,(R (R Z5591 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2189,Z6630,Z2189,Z2189⟩,⟨Z3424,Z7647,Z3424,Z3424⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z4881 u78 78) u109 109),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1498,Z5732,Z1498,Z1498⟩,⟨(R u64 Z2473 64),Z6892,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3725,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z901,(R Z4934 u79 79),Z901,Z901⟩,⟨(R (R Z1550 u78 78) u96 96),Z5872,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2560,Z6927,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z218 65),(R Z3987 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1097,(R (R Z5116 u32 32) u96 96),Z1097,Z1097⟩,⟨(R u4 Z1825 4),Z6172,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2822 53),Z7176,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4422 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),(R (R Z5431 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2034,Z6414,Z2034,Z2034⟩,⟨(R u64 Z3265 64),Z7401,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4756 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R Z1392 u123 123),(R (R Z5623 u32 32) u96 96),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R Z2263 u42 42),Z6742,(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z3495⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3778,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z948,(R (R (R Z4979 u32 32) u79 79) u96 96),Z948,Z948⟩,⟨Z1592,Z5994,Z1592,Z1592⟩,⟨(R u116 Z2698 116),Z6982,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z277,(R (R Z4092 u79 79) u109 109),Z277,Z277⟩,⟨(R Z1125 u118 118),Z5190,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u53 Z1877 53),Z6236,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u57 Z2927 57),Z7197,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4448 u32 32) u96 96),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1282,(R (R Z5510 u32 32) u96 96),Z1282,Z1282⟩,⟨Z2073,Z6474,Z2073,Z2073⟩,⟨Z3321,Z7438,Z3321,Z3321⟩⟩,⟨⟨Z707,(R (R (R Z4800 u32 32) u78 78) u96 96),Z707,Z707⟩,⟨Z1435,(R (R Z5639 u32 32) u96 96),Z1435,Z1435⟩,⟨(R u106 Z2281 106),Z6780,(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3548⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3830,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z999 68),(R Z5001 u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u65 Z1703 65),Z6050,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2724 53),Z7059,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z332 u79 79),Z4188,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1160,(R (R Z5241 u32 32) u96 96),Z1160,Z1160⟩,⟨(R Z1948 u46 46),Z6294,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z3000 57),Z7296,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z546,Z4504,Z546,Z546⟩,⟨Z1325,Z5557,Z1325,Z1325⟩,⟨(R u121 Z2123 121),Z6552,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3382,Z7492,Z3382,Z3382⟩⟩,⟨⟨Z762,(R (R (R Z4834 u32 32) u78 78) u96 96),Z762,Z762⟩,⟨Z1475,Z5661,Z1475,Z1475⟩,⟨(R u111 Z2433 111),Z6830,(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3879,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u53 Z1039 53),(R Z5052 u79 79),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1782,Z6110,Z1782,Z1782⟩,⟨(R u53 Z2756 53),Z7098,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4336,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1208 u32 32),(R (R Z5348 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2001 u47 47),Z6354,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R (R (R Z3101 u122 122) u123 123) u128 128),Z7338,(R (R (R Z3101 u122 122) u123 123) u128 128),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u68 Z586 68),Z4704,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1363,(R (R Z5596 u32 32) u96 96),Z1363,Z1363⟩,⟨(R Z2210 u47 47),Z6654,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3441,Z7742,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z843 65),(R Z4887 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1506,Z5816,Z1506,Z1506⟩,⟨(R u111 (R u110 Z2482 110) 111),Z6904,(R u111 (R u110 Z2482 110) 111),(R u111 (R u110 Z2482 110) 111)⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3683,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z864,(R Z4902 u78 78),Z864,Z864⟩,⟨Z1517,(R Z5837 u109 109),Z1517,Z1517⟩,⟨(R u110 Z2491 110),Z6909,(R u110 Z2491 110),(R u110 Z2491 110)⟩⟩,⟨⟨Z175,Z3884,Z175,Z175⟩,⟨(R u117 Z1062 117),Z5074,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1796,Z6130,Z1796,Z1796⟩,⟨(R u53 Z2761 53),Z7119,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4360,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1218,Z5384,Z1218,Z1218⟩,⟨(R u111 Z2008 111),Z6368,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7354,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z595,Z4732,Z595,Z595⟩,⟨Z1369,(R (R Z5603 u32 32) u96 96),Z1369,Z1369⟩,⟨(R u111 Z2220 111),Z6719,(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3732,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z915,(R Z4949 u79 79),Z915,Z915⟩,⟨Z1565,Z5958,Z1565,Z1565⟩,⟨(R (R Z2611 u118 118) u122 122),Z6937,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨Z243,(R Z4008 u78 78),Z243,Z243⟩,⟨Z1103,(R (R Z5122 u32 32) u96 96),Z1103,Z1103⟩,⟨(R u68 Z1848 68),Z6186,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2882 u52 52),Z7181,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4436 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1253 57),(R (R Z5437 u32 32) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2054,Z6426,Z2054,Z2054⟩,⟨(R u64 Z3272 64),Z7414,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z657,(R (R (R Z4771 u32 32) u78 78) u96 96),Z657,Z657⟩,⟨Z1398,(R (R (R Z5628 u32 32) u96 96) u109 109),Z1398,Z1398⟩,⟨(R Z2268 u42 42),Z6755,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3505⟩⟩,⟨⟨⟨Z88,Z3786,Z88,Z88⟩,⟨Z966,(R (R (R Z4985 u32 32) u79 79) u96 96),Z966,Z966⟩,⟨(R (R Z1602 u79 79) u96 96),Z6008,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u116 Z2705 116),Z7037,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨Z301,Z4127,Z301,Z301⟩,⟨Z1132,Z5202,Z1132,Z1132⟩,⟨(R u117 Z1900 117),Z6250,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2941 121),Z7229,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z512,(R (R Z4458 u32 32) u96 96),Z512,Z512⟩,⟨Z1305,(R (R Z5516 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2080,Z6508,Z2080,Z2080⟩,⟨Z3341,Z7448,Z3341,Z3341⟩⟩,⟨⟨Z716,(R Z4822 u78 78),Z716,Z716⟩,⟨Z1444,(R (R Z5644 u32 32) u96 96),Z1444,Z1444⟩,⟨(R (R Z2316 u46 46) u47 47),Z6785,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3854,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u68 Z1010 68),(R Z5024 u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1736 u42 42),Z6064,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2732 53),Z7070,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4248,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1172,(R (R Z5246 u32 32) u96 96),Z1172,Z1172⟩,⟨(R u110 Z1955 110),Z6312,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u57 Z3011 57),Z7301,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4552,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1337 u122 122),Z5570,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u110 (R u106 Z2167 106) 110),Z6584,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨Z3412,Z7579,Z3412,Z3412⟩⟩,⟨⟨(R Z781 u32 32),(R Z4843 u78 78),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1484,(R Z5685 u109 109),Z1484,Z1484⟩,⟨(R u111 (R (R Z2450 u79 79) u109 109) 111),Z6850,(R u111 (R (R Z2450 u79 79) u109 109) 111),(R u111 (R (R Z2450 u79 79) u109 109) 111)⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3690,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z882,(R Z4914 u79 79),Z882,Z882⟩,⟨Z1531,Z5852,Z1531,Z1531⟩,⟨Z2507,Z6920,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z202 65),Z3888,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1069 117),Z5087,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1808,Z6142,Z1808,Z1808⟩,⟨(R u53 Z2809 53),Z7131,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4370 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1230 u96 96),Z5407,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u111 Z2018 111),Z6382,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨Z3158,Z7364,Z3158,Z3158⟩⟩,⟨⟨Z609,(R (R Z4739 u78 78) u79 79),Z609,Z609⟩,⟨Z1375,(R (R Z5607 u32 32) u96 96),Z1375,Z1375⟩,⟨(R u111 Z2228 111),Z6734,(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z924,(R Z4964 u79 79),Z924,Z924⟩,⟨Z1569,Z5974,Z1569,Z1569⟩,⟨Z2639,Z6941,Z2639,Z2639⟩⟩,⟨⟨Z251,(R Z4060 u79 79),Z251,Z251⟩,⟨Z1108,(R (R Z5126 u32 32) u96 96),Z1108,Z1108⟩,⟨(R u68 Z1857 68),Z6202,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 Z2916 57),Z7190,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z452,(R (R Z4441 u32 32) u96 96),Z452,Z452⟩,⟨(R u121 Z1270 121),(R (R Z5441 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2060,Z6450,Z2060,Z2060⟩,⟨(R u64 Z3281 64),Z7424,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z664,(R (R (R Z4786 u32 32) u78 78) u96 96),Z664,Z664⟩,⟨Z1418,(R (R Z5632 u32 32) u96 96),Z1418,Z1418⟩,⟨(R u106 Z2272 106),Z6768,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3533⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3801,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z970,(R (R (R Z4989 u32 32) u79 79) u96 96),Z970,Z970⟩,⟨Z1659,Z6034,Z1659,Z1659⟩,⟨(R u116 Z2710 116),Z7047,(R u116 Z2710 116),(R u116 Z2710 116)⟩⟩,⟨⟨Z306,(R (R Z4138 u32 32) u96 96),Z306,Z306⟩,⟨Z1146,(R (R Z5222 u32 32) u96 96),Z1146,Z1146⟩,⟨(R u117 Z1913 117),Z6260,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z7248,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨Z518,(R (R Z4462 u32 32) u96 96),Z518,Z518⟩,⟨Z1314,(R (R Z5520 u32 32) u96 96),Z1314,Z1314⟩,⟨(R u57 Z2095 57),Z6536,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3355,Z7456,Z3355,Z3355⟩⟩,⟨⟨(R Z728 u47 47),(R (R (R Z4826 u32 32) u78 78) u96 96),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1450,(R (R Z5648 u32 32) u96 96),Z1450,Z1450⟩,⟨(R Z2321 u47 47),Z6796,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3577⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3868,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u116 (R u68 Z1016 68) 116),(R (R Z5029 u79 79) u109 109),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨(R u106 Z1746 106),Z6074,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2748 117),Z7074,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4264 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1181 u119 119),(R (R Z5327 u32 32) u96 96),(R Z1181 u119 119),(R Z1181 u119 119)⟩,⟨(R u110 Z1965 110),Z6322,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u57 Z3015 57),Z7321,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4648 u109 109),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1341,(R (R Z5587 u32 32) u96 96),Z1341,Z1341⟩,⟨(R u106 Z2177 106),Z6608,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3418,Z7644,Z3418,Z3418⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4874 u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1495,Z5706,Z1495,Z1495⟩,⟨Z2454,Z6886,Z2454,Z2454⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z895,(R Z4921 u79 79),Z895,Z895⟩,⟨(R (R Z1547 u78 78) u96 96),Z5862,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6924,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z212 65),Z3892,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1088,Z5108,Z1088,Z1088⟩,⟨Z1816,Z6150,Z1816,Z1816⟩,⟨(R u53 Z2819 53),Z7158,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4416,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1234 u96 96),Z5422,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2031,Z6408,Z2031,Z2031⟩,⟨Z3211,Z7398,Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z4749 u78 78) u79 79),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R Z1389 u123 123),(R (R Z5620 u32 32) u96 96),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2247,Z6738,Z2247,Z2247⟩,Z3488⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3759,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z940,(R Z4976 u79 79),Z940,Z940⟩,⟨Z1573,Z5986,Z1573,Z1573⟩,⟨(R u116 Z2694 116),Z6972,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z270,(R Z4076 u79 79),Z270,Z270⟩,⟨Z1116,(R Z5170 u109 109),Z1116,Z1116⟩,⟨(R u116 (R u68 Z1864 68) 116),Z6212,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u57 Z2921 57),Z7194,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z466 u42 42),(R (R Z4445 u32 32) u96 96),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u121 Z1277 121),Z5502,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2068,Z6462,Z2068,Z2068⟩,⟨(R u64 (R Z3288 u32 32) 64),Z7429,(R u64 (R Z3288 u32 32) 64),(R u64 (R Z3288 u32 32) 64)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4797 u78 78),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1424,(R (R Z5636 u32 32) u96 96),Z1424,Z1424⟩,⟨Z2278,Z6773,Z2278,Z2278⟩,Z3543⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3809,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z982 4),(R Z4998 u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u65 Z1692 65),Z6042,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2716 116),Z7056,(R u116 Z2716 116),(R u116 Z2716 116)⟩⟩,⟨⟨(R Z328 u79 79),Z4164,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1155,(R (R Z5238 u32 32) u96 96),Z1155,Z1155⟩,⟨Z1931,Z6270,Z1931,Z1931⟩,⟨(R u57 Z2951 57),Z7293,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z543,(R (R Z4467 u32 32) u96 96),Z543,Z543⟩,⟨Z1319,Z5552,Z1319,Z1319⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6546,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3375,Z7468,Z3375,Z3375⟩⟩,⟨⟨Z758,(R (R (R Z4831 u32 32) u78 78) u96 96),Z758,Z758⟩,⟨Z1472,(R (R Z5652 u32 32) u96 96),Z1472,Z1472⟩,⟨(R u110 (R u106 Z2391 106) 110),Z6819,(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3876,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u53 Z1032 53),(R (R Z5035 u79 79) u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1770,Z6084,Z1770,Z1770⟩,⟨(R (R (R u117 Z2752 117) u118 118) u119 119),Z7084,(R (R (R u117 Z2752 117) u118 118) u119 119),(R (R (R u117 Z2752 117) u118 118) u119 119)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4320 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1204 u32 32),(R (R Z5345 u32 32) u96 96),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z1978,Z6330,Z1978,Z1978⟩,⟨(R u64 Z3071 64),Z7333,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4668,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1349,(R (R Z5593 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2191,Z6632,Z2191,Z2191⟩,⟨Z3425,Z7662,Z3425,Z3425⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z4882 u78 78) u109 109),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1499,Z5736,Z1499,Z1499⟩,⟨(R u64 Z2474 64),Z6895,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3726,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z908,(R Z4937 u79 79),Z908,Z908⟩,⟨(R Z1551 u78 78),Z5915,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R Z2581 u52 52),Z6933,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R u65 Z219 65),(R Z3988 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1098,(R (R Z5118 u32 32) u96 96),Z1098,Z1098⟩,⟨(R u4 Z1827 4),Z6174,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2859,Z7177,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4424 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1245 57),(R (R Z5432 u32 32) u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2038,Z6416,Z2038,Z2038⟩,⟨(R u64 Z3266 64),Z7402,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4761 u78 78),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R Z1393 u123 123),(R (R Z5624 u32 32) u96 96),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R Z2264 u42 42),Z6743,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3498⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3780,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z956,(R (R (R Z4980 u32 32) u79 79) u96 96),Z956,Z956⟩,⟨Z1594,Z5998,Z1594,Z1594⟩,⟨(R u116 Z2699 116),Z6983,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4104 u79 79),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1126 u118 118),Z5191,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u53 Z1879 53),Z6238,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2928 57),Z7205,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4450 u32 32) u96 96),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1288,(R (R Z5512 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2076,Z6494,Z2076,Z2076⟩,⟨Z3323,Z7439,Z3323,Z3323⟩⟩,⟨⟨Z708,(R Z4812 u78 78),Z708,Z708⟩,⟨Z1436,(R (R Z5640 u32 32) u96 96),Z1436,Z1436⟩,⟨(R u106 Z2282 106),Z6781,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3550⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3833,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z1002 68),(R Z5005 u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1706,Z6052,Z1706,Z1706⟩,⟨(R u53 Z2725 53),Z7061,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4202 u32 32) u96 96),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1161,(R (R Z5242 u32 32) u96 96),Z1161,Z1161⟩,⟨(R Z1949 u46 46),Z6298,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z3001 57),Z7297,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4512,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1326,(R Z5559 u109 109),Z1326,Z1326⟩,⟨(R u121 Z2125 121),Z6570,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3384,Z7502,Z3384,Z3384⟩⟩,⟨⟨Z771,(R (R (R Z4835 u32 32) u78 78) u96 96),Z771,Z771⟩,⟨Z1476,Z5662,Z1476,Z1476⟩,⟨(R u111 Z2435 111),Z6833,(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3880,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1053 117),(R Z5054 u79 79),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1787,Z6114,Z1787,Z1787⟩,⟨(R u53 Z2757 53),Z7107,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4340 u109 109),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1209,(R (R Z5349 u32 32) u96 96),Z1209,Z1209⟩,⟨(R Z2002 u47 47),Z6358,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z3105,Z7343,Z3105,Z3105⟩⟩,⟨⟨(R u68 Z587 68),Z4708,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1364,(R (R Z5597 u32 32) u96 96),Z1364,Z1364⟩,⟨(R Z2212 u47 47),Z6656,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3451,Z7754,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z845 65),(R Z4892 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1507,(R Z5819 u109 109),Z1507,Z1507⟩,⟨(R u111 (R u110 Z2484 110) 111),Z6905,(R u111 (R u110 Z2484 110) 111),(R u111 (R u110 Z2484 110) 111)⟩,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3684,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z873,(R Z4903 u78 78),Z873,Z873⟩,⟨Z1518,Z5847,Z1518,Z1518⟩,⟨(R u110 Z2493 110),Z6910,(R u110 Z2493 110),(R u110 Z2493 110)⟩⟩,⟨⟨(R u1 Z176 1),Z3885,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1064 117),(R (R Z5075 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1802,Z6134,Z1802,Z1802⟩,⟨(R u53 Z2762 53),Z7122,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4364,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1221,Z5388,Z1221,Z1221⟩,⟨Z2010,Z6370,Z2010,Z2010⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7355,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z599,(R (R Z4736 u78 78) u79 79),Z599,Z599⟩,⟨Z1370,(R (R Z5604 u32 32) u96 96),Z1370,Z1370⟩,⟨(R u111 Z2222 111),Z6725,(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z916,(R (R (R Z4953 u32 32) u79 79) u96 96),Z916,Z916⟩,⟨Z1566,Z5962,Z1566,Z1566⟩,⟨Z2613,Z6938,Z2613,Z2613⟩⟩,⟨⟨Z248,(R Z4024 u78 78),Z248,Z248⟩,⟨Z1104,(R (R Z5123 u32 32) u96 96),Z1104,Z1104⟩,⟨(R u68 Z1851 68),Z6190,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u116 Z2904 116),Z7182,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z436,(R (R (R Z4437 u32 32) u96 96) u109 109),Z436,Z436⟩,⟨(R u57 Z1254 57),(R (R Z5438 u32 32) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2055,Z6428,Z2055,Z2055⟩,⟨(R u64 Z3275 64),Z7417,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z658,(R Z4773 u78 78),Z658,Z658⟩,⟨Z1404,(R (R (R Z5629 u32 32) u96 96) u109 109),Z1404,Z1404⟩,⟨(R u106 Z2269 106),Z6764,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3527⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3787,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z967,(R (R (R Z4986 u32 32) u79 79) u96 96),Z967,Z967⟩,⟨(R (R Z1603 u79 79) u96 96),Z6010,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u116 Z2706 116),Z7038,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z302,Z4128,Z302,Z302⟩,⟨Z1134,(R (R Z5209 u32 32) u96 96),Z1134,Z1134⟩,⟨(R u117 Z1903 117),Z6254,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2942 121),Z7232,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z514,(R (R Z4459 u32 32) u96 96),Z514,Z514⟩,⟨Z1310,(R (R Z5517 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2081,Z6510,Z2081,Z2081⟩,⟨Z3351,Z7453,Z3351,Z3351⟩⟩,⟨⟨Z717,(R Z4823 u78 78),Z717,Z717⟩,⟨(R Z1445 u96 96),(R (R Z5645 u32 32) u96 96),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6786,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3569⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3860,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u116 (R u68 Z1012 68) 116),(R Z5026 u79 79),(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨(R Z1738 u42 42),Z6066,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2735 53),Z7071,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4252,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1177 u119 119),Z5266,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u110 Z1959 110),Z6314,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u57 Z3012 57),Z7302,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4616,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1338 u122 122),Z5575,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u110 (R u106 Z2169 106) 110),Z6602,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨Z3413,Z7588,Z3413,Z3413⟩⟩,⟨⟨(R Z783 u32 32),(R Z4847 u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1485,(R Z5686 u109 109),Z1485,Z1485⟩,⟨(R u111 (R (R Z2451 u79 79) u109 109) 111),Z6869,(R u111 (R (R Z2451 u79 79) u109 109) 111),(R u111 (R (R Z2451 u79 79) u109 109) 111)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3691,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z885,(R Z4917 u79 79),Z885,Z885⟩,⟨Z1533,Z5855,Z1533,Z1533⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6921,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z206 65),Z3889,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1070,(R (R Z5089 u32 32) u96 96),Z1070,Z1070⟩,⟨Z1813,Z6144,Z1813,Z1813⟩,⟨(R u53 Z2810 53),Z7132,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4372 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1231,Z5416,Z1231,Z1231⟩,⟨(R u111 Z2021 111),Z6402,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u64 Z3171 64),Z7365,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z615,(R (R Z4744 u78 78) u79 79),Z615,Z615⟩,⟨Z1378,(R (R (R Z5617 u32 32) u96 96) u109 109),Z1378,Z1378⟩,⟨(R u111 Z2233 111),Z6735,(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z926,(R (R (R Z4966 u32 32) u79 79) u96 96),Z926,Z926⟩,⟨Z1570,Z5978,Z1570,Z1570⟩,⟨(R u116 Z2649 116),Z6961,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z257,(R (R (R Z4069 u32 32) u79 79) u96 96),Z257,Z257⟩,⟨Z1110,Z5137,Z1110,Z1110⟩,⟨(R u116 (R u68 Z1860 68) 116),Z6206,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u57 Z2917 57),Z7191,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z461,(R (R Z4442 u32 32) u96 96),Z461,Z461⟩,⟨(R u121 Z1271 121),(R (R Z5442 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2062,Z6453,Z2062,Z2062⟩,⟨(R u64 Z3285 64),Z7425,(R u64 Z3285 64),(R u64 Z3285 64)⟩⟩,⟨⟨Z666,(R Z4787 u78 78),Z666,Z666⟩,⟨(R Z1419 u32 32),(R (R Z5633 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2274,Z6769,Z2274,Z2274⟩,Z3539⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3803,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z973 4),(R (R (R Z4990 u32 32) u79 79) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u1 Z1663 1),Z6036,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2713 116),Z7048,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨Z310,(R (R Z4140 u32 32) u96 96),Z310,Z310⟩,⟨Z1151,Z5233,Z1151,Z1151⟩,⟨(R Z1919 u109 109),Z6262,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2947 57),Z7259,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z535,(R (R Z4464 u32 32) u96 96),Z535,Z535⟩,⟨Z1315,(R Z5524 u109 109),Z1315,Z1315⟩,⟨(R u57 Z2097 57),Z6538,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3357,Z7461,Z3357,Z3357⟩⟩,⟨⟨(R Z729 u47 47),(R (R (R Z4827 u32 32) u78 78) u96 96),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1469,(R (R Z5649 u32 32) u96 96),Z1469,Z1469⟩,⟨(R u110 (R u106 Z2385 106) 110),Z6809,(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,Z3581⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3873,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1023,(R (R Z5032 u79 79) u109 109),Z1023,Z1023⟩,⟨(R u106 Z1755 106),Z6078,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2749 117),Z7075,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4310,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1182,Z5338,Z1182,Z1182⟩,⟨(R u110 Z1968 110),Z6324,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z3052,Z7323,Z3052,Z3052⟩⟩,⟨⟨(R u4 Z566 4),Z4656,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1344,(R (R Z5589 u32 32) u96 96),Z1344,Z1344⟩,⟨(R u110 (R u106 Z2180 106) 110),Z6610,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨Z3420,Z7645,Z3420,Z3420⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z4875 u78 78),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1496,Z5707,Z1496,Z1496⟩,⟨(R u64 Z2471 64),Z6889,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3721,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z897,(R (R (R Z4924 u32 32) u79 79) u96 96),Z897,Z897⟩,⟨(R Z1548 u96 96),Z5866,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6925,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z213 65),Z3970,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1093,Z5113,Z1093,Z1093⟩,⟨Z1818,Z6169,Z1818,Z1818⟩,⟨(R u53 Z2820 53),Z7173,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4420,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,Z5424,Z1235,Z1235⟩,⟨Z2032,Z6410,Z2032,Z2032⟩,⟨(R Z3237 u47 47),Z7399,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R Z4750 u78 78) u79 79),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R Z1390 u123 123),(R (R Z5621 u32 32) u96 96),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2248,Z6739,Z2248,Z2248⟩,Z3489⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3763,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z941,(R Z4977 u79 79),Z941,Z941⟩,⟨(R Z1578 u32 32),Z5990,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u116 Z2695 116),Z6973,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4080 u79 79),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1119,(R Z5171 u109 109),Z1119,Z1119⟩,⟨Z1871,Z6214,Z1871,Z1871⟩,⟨(R u57 Z2922 57),Z7195,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z469,(R (R Z4446 u32 32) u96 96),Z469,Z469⟩,⟨(R u121 Z1279 121),Z5508,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2070,Z6466,Z2070,Z2070⟩,⟨(R u64 (R Z3289 u32 32) 64),Z7434,(R u64 (R Z3289 u32 32) 64),(R u64 (R Z3289 u32 32) 64)⟩⟩,⟨⟨(R Z678 u46 46),(R Z4798 u78 78),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1429,(R (R Z5637 u32 32) u96 96),Z1429,Z1429⟩,⟨(R u106 Z2279 106),Z6774,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3546⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3823,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z984 4),(R Z4999 u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u65 Z1698 65),Z6044,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2717 116),Z7057,(R u116 Z2717 116),(R u116 Z2717 116)⟩⟩,⟨⟨(R Z329 u79 79),Z4172,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1157,(R (R (R Z5239 u32 32) u96 96) u109 109),Z1157,Z1157⟩,⟨Z1937,Z6272,Z1937,Z1937⟩,⟨(R u57 Z2953 57),Z7294,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4468 u32 32) u96 96),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1320,Z5555,Z1320,Z1320⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6548,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3376,Z7474,Z3376,Z3376⟩⟩,⟨⟨Z759,(R (R (R Z4832 u32 32) u78 78) u96 96),Z759,Z759⟩,⟨Z1473,Z5654,Z1473,Z1473⟩,⟨(R u110 (R (R Z2398 u78 78) u109 109) 110),Z6823,(R u110 (R (R Z2398 u78 78) u109 109) 110),(R u110 (R (R Z2398 u78 78) u109 109) 110)⟩,Z3587⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3877,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u53 Z1033 53),(R Z5038 u79 79),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1771,Z6106,Z1771,Z1771⟩,⟨(R u53 Z2754 53),Z7085,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4324,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1206 u32 32),(R (R Z5346 u32 32) u96 96),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z1984,Z6332,Z1984,Z1984⟩,⟨(R Z3076 u52 52),Z7334,(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩,⟨⟨(R u68 Z581 68),Z4672,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1355,(R (R Z5594 u32 32) u96 96),Z1355,Z1355⟩,⟨Z2193,Z6634,Z2193,Z2193⟩,⟨Z3427,Z7688,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z814 1),(R Z4883 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1500,Z5750,Z1500,Z1500⟩,⟨(R (R Z2476 u46 46) u47 47),Z6901,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3727,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z911,(R Z4938 u79 79),Z911,Z911⟩,⟨(R (R Z1552 u78 78) u96 96),Z5927,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R Z2582 u52 52),Z6934,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨Z225,(R (R (R Z3997 u32 32) u78 78) u96 96),Z225,Z225⟩,⟨Z1100,(R (R (R Z5119 u32 32) u96 96) u109 109),Z1100,Z1100⟩,⟨(R u4 Z1831 4),Z6176,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u64 Z2868 64),Z7178,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4426 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),(R (R Z5434 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2044,Z6418,Z2044,Z2044⟩,⟨(R u64 Z3267 64),Z7405,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z653,(R Z4764 u78 78),Z653,Z653⟩,⟨Z1394,(R (R (R Z5625 u32 32) u96 96) u109 109),Z1394,Z1394⟩,⟨(R Z2265 u42 42),Z6748,(R Z2265 u42 42),(R Z2265 u42 42)⟩,Z3500⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3782,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z958,(R (R (R Z4982 u32 32) u79 79) u96 96),Z958,Z958⟩,⟨Z1597,Z6002,Z1597,Z1597⟩,⟨(R u116 Z2700 116),Z6992,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4112 u79 79),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1127 u118 118),Z5192,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u53 Z1885 53),Z6242,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2929 57),Z7217,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4452 u32 32) u96 96),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1299,(R (R (R Z5513 u32 32) u96 96) u109 109),Z1299,Z1299⟩,⟨Z2077,Z6496,Z2077,Z2077⟩,⟨Z3331,Z7444,Z3331,Z3331⟩⟩,⟨⟨Z710,(R (R (R Z4813 u32 32) u78 78) u96 96),Z710,Z710⟩,⟨(R Z1441 u96 96),(R (R Z5641 u32 32) u96 96),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u106 Z2284 106),Z6782,(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3551⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3835,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1004 68),(R Z5008 u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1712,Z6054,Z1712,Z1712⟩,⟨(R u53 Z2728 53),Z7062,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z334,(R (R Z4204 u32 32) u96 96),Z334,Z334⟩,⟨Z1163,(R (R Z5243 u32 32) u96 96),Z1163,Z1163⟩,⟨Z1951,Z6302,Z1951,Z1951⟩,⟨(R u57 Z3002 57),Z7298,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4520,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1328,(R Z5564 u109 109),Z1328,Z1328⟩,⟨(R u110 (R u106 Z2163 106) 110),Z6578,(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨Z3385,Z7512,Z3385,Z3385⟩⟩,⟨⟨Z773,(R (R (R Z4836 u32 32) u78 78) u96 96),Z773,Z773⟩,⟨Z1478,Z5676,Z1478,Z1478⟩,⟨(R u111 Z2444 111),Z6839,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3881,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1056 117),(R Z5056 u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1788,Z6118,Z1788,Z1788⟩,⟨(R u53 Z2758 53),Z7108,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4344,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1211,(R (R Z5350 u32 32) u96 96),Z1211,Z1211⟩,⟨(R Z2003 u47 47),Z6362,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7344,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4716,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1365,(R (R Z5599 u32 32) u96 96),Z1365,Z1365⟩,⟨(R Z2215 u47 47),Z6714,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3456,Z7782,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z849 65),(R Z4893 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1508,(R Z5826 u109 109),Z1508,Z1508⟩,⟨(R u111 Z2485 111),Z6906,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3675⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35083 ok35083)
