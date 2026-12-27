import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s33969 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375405) (lf 6125057704176870785044) (lf 90117)) (node (lf 12013854883) (lf 1117004866700378188) (lf 12013854883) (lf 12013854883)) (node (lf 14161633475) (lf 9298194941127789690934) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280644) (lf 1022407285433204758) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1138699) (lf 3408215) (lf 7010483408616565243930) (lf 1138699)) (node (lf 11611234443) (lf 100062269456412) (lf 11611234443) (lf 11611234443)) (node (lf 8043708269824413548682) (lf 17046683732) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584194605) (lf 1130506871703568422) (lf 7584194605) (lf 7584194605))) (node (node (lf 10134659219) (lf 3277185) (lf 6936723459416915230756) (lf 10134659219)) (node (lf 132503030833321) (lf 1135033558256893980) (lf 132503030833321) (lf 132503030833321)) (node (lf 102762974726246480931749908) (lf 1008923970718318676) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389566565) (lf 138001997496390) (lf 8389566565) (lf 8389566565))) (node (node (lf 14698373275) (lf 123154362794036) (lf 14698373275) (lf 14698373275)) (node (lf 136351858360472) (lf 1116994970222805044) (lf 136351858360472) (lf 136351858360472)) (node (lf 68725718605853) (lf 1022405085738827788) (lf 68725718605853) (lf 68725718605853)) (node (lf 14167666970339759226976) (lf 8117360102938608271372) (lf 14167666970339759226976) (lf 14167666970339759226976)))) (node (node (node (lf 1204359) (lf 3506485) (lf 792714903646765076) (lf 1204359)) (node (lf 1368103) (lf 136348368306260) (lf 1368103) (lf 1368103)) (node (lf 47834058006599) (lf 9371864826031473524794) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 1022407285701640218) (lf 1908841) (lf 1908841))) (node (node (lf 42333143932939) (lf 3318163) (lf 828746999200677914) (lf 42333143932939)) (node (lf 103915728511147) (lf 15435874332) (lf 103915728511147) (lf 103915728511147)) (node (lf 121509793800333) (lf 15033204832) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735087) (lf 1022424879364341808) (lf 8523735087) (lf 8523735087))) (node (node (lf 83418980840614172431630340) (lf 112159246352412) (lf 792724799251415078) (lf 83418980840614172431630340)) (node (lf 12282388627) (lf 11543412780) (lf 12282388627) (lf 12282388627)) (node (lf 972895731106496662) (lf 126450683117652) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2039929) (lf 6493893502061884063756) (lf 2039929) (lf 2039929))) (node (node (lf 51129505521677) (lf 12483354682) (lf 51129505521677) (lf 51129505521677)) (node (lf 103916399583387) (lf 963883575726948404) (lf 103916399583387) (lf 103916399583387)) (node (lf 138553499295962) (lf 1022398488803180558) (lf 138553499295962) (lf 138553499295962)) (node (lf 3227913) (lf 666610815545278478) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1351813) (lf 3309887) (lf 7305793440084505690132) (lf 1351813)) (node (lf 1384489) (lf 1144034161180262490) (lf 1384489) (lf 1384489)) (node (lf 4899528773) (lf 1116994970223149114) (lf 4899528773) (lf 4899528773)) (node (lf 136905372803273) (lf 1022413883174158368) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9961593089371192508422) (lf 3506539) (lf 738678305187987488) (lf 9961593089371192508422)) (node (lf 34637904994319) (lf 113256409186332) (lf 34637904994319) (lf 34637904994319)) (node (lf 1071970524325265550) (lf 138554572243056) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7584161841) (lf 972878682836893752) (lf 7584161841) (lf 7584161841))) (node (node (lf 14429905047) (lf 138547525812252) (lf 7969840213335401267248) (lf 14429905047)) (node (lf 34638441930775) (lf 9297978763947629002798) (lf 34638441930775) (lf 34638441930775)) (node (lf 136904298930329) (lf 9371981935014948159574) (lf 136904298930329) (lf 136904298930329)) (node (lf 1024123) (lf 8559955859918876213260) (lf 1024123) (lf 1024123))) (node (node (lf 1319063) (lf 15033171975) (lf 1319063) (lf 1319063)) (node (lf 68723570745373) (lf 126450683117620) (lf 68723570745373) (lf 68723570745373)) (node (lf 1794263) (lf 137998239399950) (lf 1794263) (lf 1794263)) (node (lf 3277077) (lf 792711605111881742) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1106053) (lf 3359055) (lf 7969714098252183502870) (lf 1106053)) (node (lf 12416524453) (lf 11677319196) (lf 12416524453) (lf 12416524453)) (node (lf 1044953874296258756) (lf 119860592590926) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 811051) (lf 1022408385884373028) (lf 811051) (lf 811051))) (node (node (lf 5436088337) (lf 3375485) (lf 7969840204539308245024) (lf 5436088337)) (node (lf 7010555477762724118670) (lf 1117010363385823260) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5704933395) (lf 8486511192379956658252) (lf 5704933395) (lf 5704933395)) (node (lf 974899) (lf 124807321092158) (lf 974899) (lf 974899))) (node (node (lf 10805780629) (lf 95666437783598) (lf 8117423179721670639676) (lf 10805780629)) (node (lf 855784546461073558) (lf 9298086850338686091310) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832853147) (lf 9371981940512506298464) (lf 14832853147) (lf 14832853147)) (node (lf 2089087) (lf 6936696424625011425292) (lf 2089087) (lf 2089087))) (node (node (lf 53328528777241) (lf 16912539772) (lf 53328528777241) (lf 53328528777241)) (node (lf 140200551866551) (lf 119858981978166) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332287299617) (lf 1022418280415428628) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178785) (lf 7010456383720266088468) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 155659) (lf 3522861) (lf 7231862348601457147924) (lf 155659)) (node (lf 55528894275619) (lf 981897977390645326) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042054213) (lf 117660227125306) (lf 55531042054213) (lf 55531042054213)) (node (lf 65427989127207) (lf 1130506870629826582) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 1812062219) (lf 3178841) (lf 8117288053041151606810) (lf 1812062219)) (node (lf 12550758563) (lf 918836583665713180) (lf 12550758563) (lf 12550758563)) (node (lf 42336231399437) (lf 126458199326806) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389501005) (lf 1022425978204897318) (lf 8389501005) (lf 8389501005))) (node (node (lf 10403111059) (lf 139647037456389) (lf 7231916400593078714404) (lf 10403111059)) (node (lf 8855234388183685070992) (lf 1144050653250650140) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 48934106587159) (lf 1117010363385823316) (lf 48934106587159) (lf 48934106587159)) (node (lf 7852564533) (lf 1130524466037358662) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537319477275) (lf 139647037456436) (lf 33537319477275) (lf 33537319477275)) (node (lf 33539064487979) (lf 688180) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057741) (lf 1022418279878557708) (lf 68725987057741) (lf 68725987057741)) (node (lf 3162371) (lf 7010609501709550452748) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3506487) (lf 7010591491709087449108) (lf 1597579)) (node (lf 56628540203047) (lf 139647037456468) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821732469624815622) (lf 9371873833230728282170) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273498665) (lf 1022420479841370138) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 80999653353768227677749252) (lf 3457381) (lf 7969840201240773361690) (lf 80999653353768227677749252)) (node (lf 103915728511141) (lf 17046683676) (lf 103915728511141) (lf 103915728511141)) (node (lf 990904631520952460) (lf 138553498501216) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194319) (lf 1044959919931719728) (lf 16175194319) (lf 16175194319))) (node (node (lf 10000416900) (lf 9060384796) (lf 828753596270444582) (lf 10000416900)) (node (lf 29140480991253) (lf 11543543852) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426882133) (lf 1144050653250650196) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121032761) (lf 5682263784414951669772) (lf 8121032761) (lf 8121032761))) (node (node (lf 51131384569877) (lf 13691297868) (lf 51131384569877) (lf 51131384569877)) (node (lf 9224218816401005428890) (lf 6711574580) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101288663) (lf 1130491476929937422) (lf 15101288663) (lf 15101288663)) (node (lf 3195149) (lf 7305586271203111387150) (lf 3195149) (lf 3195149)))) (node (node (node (lf 319495) (lf 3195205) (lf 8560172037099036901396) (lf 319495)) (node (lf 7046766631) (lf 1035951068658057312) (lf 7046766631) (lf 7046766631)) (node (lf 5436416069) (lf 13690896460) (lf 5436416069) (lf 5436416069)) (node (lf 1080992019110232232) (lf 1130506871300915232) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11745222795) (lf 3441009) (lf 6789194540624220913696) (lf 11745222795)) (node (lf 34637770711055) (lf 1135020364117164060) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843434569) (lf 139654889193596) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192074417) (lf 1130507972691607612) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2214797335) (lf 11543814188) (lf 882802289357127728) (lf 2214797335)) (node (lf 34638307581975) (lf 113261375242286) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117012018962432152) (lf 9298167939321234718810) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2072827) (lf 6125012663782550487052) (lf 2072827) (lf 2072827))) (node (node (lf 10403111055) (lf 819207) (lf 10403111055) (lf 10403111055)) (node (lf 16912982202) (lf 1080990361923141684) (lf 16912982202) (lf 16912982202)) (node (lf 1761487) (lf 1130524462279262222) (lf 1761487) (lf 1761487)) (node (lf 3211543) (lf 8117459183229922230286) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1646727) (lf 3178833) (lf 8117315072439892623382) (lf 1646727)) (node (lf 15637881001) (lf 112155286732828) (lf 15637881001) (lf 15637881001)) (node (lf 6107553867) (lf 131955220676686) (lf 6107553867) (lf 6107553867)) (node (lf 2056431) (lf 1130506871569350692) (lf 2056431) (lf 2056431))) (node (node (lf 11879456911) (lf 3473789) (lf 8117423164328507850784) (lf 11879456911)) (node (lf 8781505959783715618958) (lf 1035947767908483100) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134467) (lf 1144027563506171982) (lf 14430134467) (lf 14430134467)) (node (lf 111830139851395718072385586) (lf 1130522266477199422) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14563942553) (lf 1080959577006932014) (lf 972881979022901310) (lf 14563942553)) (node (lf 66524279136309) (lf 8265123225404600696878) (lf 66524279136309) (lf 66524279136309)) (node (lf 120410684874907) (lf 1144046255204073572) (lf 120410684874907) (lf 120410684874907)) (node (lf 17114718399) (lf 7969714092754625363980) (lf 17114718399) (lf 17114718399))) (node (node (lf 1297089471455658008) (lf 17046757502) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 12819292335) (lf 131953610063926) (lf 12819292335) (lf 12819292335)) (node (lf 15101304993) (lf 1022424877485293588) (lf 15101304993) (lf 15101304993)) (node (lf 3293473) (lf 7969687075554907602964) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 548883) (lf 3178801) (lf 7010510426915794632724) (lf 548883)) (node (lf 88253503491431971867082756) (lf 119855693643860) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681115941660810297348) (lf 126456320278586) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214782563297027211302) (lf 124804636737558) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 11476770955) (lf 3293529) (lf 6789194537325686030362) (lf 11476770955)) (node (lf 26941055082509) (lf 1116994970222805020) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132727140365) (lf 139652339056726) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584211047) (lf 1022435873809694758) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161240211) (lf 8925904924) (lf 6936804524210208047140) (lf 14161240211)) (node (lf 1466419) (lf 1144008871808237612) (lf 1466419) (lf 1466419)) (node (lf 12618104419557713788950) (lf 1035947767908483156) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121147479) (lf 124809334456400) (lf 8121147479) (lf 8121147479))) (node (node (lf 51129237069845) (lf 963870384875814966) (lf 51129237069845) (lf 51129237069845)) (node (lf 94905178124558541550600218) (lf 819252) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51132995575837) (lf 1022425976460066828) (lf 51132995575837) (lf 51132995575837)) (node (lf 3326211) (lf 7231979437793722482700) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7158066364012550996100) (lf 3309881) (lf 8560117993903508357140) (lf 7158066364012550996100)) (node (lf 127005338427555) (lf 1135024762163740677) (lf 127005338427555) (lf 127005338427555)) (node (lf 127008023044291) (lf 1144016568389894202) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642341) (lf 124804905173018) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 112711552835723) (lf 3424615) (lf 891797393983979546) (lf 112711552835723)) (node (lf 846773498580123812) (lf 981896874993221660) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 61028331806791) (lf 16643981412) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040911023) (lf 1130507972423172152) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256777027746147745798) (lf 123151744991239) (lf 8117423167627042734118) (lf 10256777027746147745798)) (node (lf 33538661720085) (lf 138550008840236) (lf 33538661720085) (lf 33538661720085)) (node (lf 103971162662587912732344344) (lf 1008923970986836054) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 136904835801273) (lf 6493920523659648335884) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 85837127663780156267462668) (lf 688135) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 33539064504349) (lf 1144031961552699444) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101255887) (lf 1130504671069667342) (lf 15101255887) (lf 15101255887)) (node (lf 3162383) (lf 720654011073822734) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1368199) (lf 3211591) (lf 1044916484390387732) (lf 1368199)) (node (lf 3825606697) (lf 131950455947364) (lf 3825606697) (lf 3825606697)) (node (lf 7047094345) (lf 13691027532) (lf 7047094345) (lf 7047094345)) (node (lf 893027) (lf 1130511269347491872) (lf 893027) (lf 893027))) (node (node (lf 1140973581) (lf 3424627) (lf 7969786161343779700768) (lf 1140973581)) (node (lf 105015240155307) (lf 123151745450012) (lf 105015240155307) (lf 105015240155307)) (node (lf 101553310987325458780586000) (lf 112156897607756) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175186096) (lf 124807186874428) (lf 16175186096) (lf 16175186096))) (node (node (lf 3825410069) (lf 94566926155820) (lf 891809488611885104) (lf 3825410069)) (node (lf 105015777091751) (lf 123156980039726) (lf 105015777091751) (lf 105015777091751)) (node (lf 51133398278219) (lf 9372026973210245202010) (lf 51133398278219) (lf 51133398278219)) (node (lf 2072701) (lf 7010456379322219577356) (lf 2072701) (lf 2072701))) (node (node (lf 1269903) (lf 16107044869) (lf 1269903) (lf 1269903)) (node (lf 34638576148527) (lf 1135039055815114804) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843297) (lf 720657310883774484) (lf 1843297) (lf 1843297)) (node (lf 3326231) (lf 675621313334919188) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1646725) (lf 3342673) (lf 828744800177422358) (lf 1646725)) (node (lf 3959791659) (lf 131948911951900) (lf 3959791659) (lf 3959791659)) (node (lf 13758980291) (lf 14362001492) (lf 13758980291) (lf 13758980291)) (node (lf 1859755) (lf 124805576261668) (lf 1859755) (lf 1859755))) (node (node (lf 792721505079378060) (lf 3383707) (lf 891800692518862880) (lf 792721505079378060)) (node (lf 11215841098488869093392) (lf 1080987063388209180) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 981902380672499858) (lf 8265123242996786741326) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1859795) (lf 138001863278660) (lf 1859795) (lf 1859795))) (node (node (lf 50029725442059) (lf 1089588) (lf 8560262135479863541828) (lf 50029725442059)) (node (lf 11511308765289616048152) (lf 9298167915131978907694) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332555817037) (lf 124805710831654) (lf 53332555817037) (lf 53332555817037)) (node (lf 8523849825) (lf 6936714439023520940044) (lf 8523849825) (lf 8523849825))) (node (node (lf 15100813465) (lf 963882479369502796) (lf 15100813465) (lf 15100813465)) (node (lf 1144019321196298414) (lf 9371873831031705026614) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1859683) (lf 972858890016981012) (lf 1859683) (lf 1859683)) (node (lf 3195173) (lf 6493974571253223391252) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3309873) (lf 6936768486617095995412) (lf 1204357)) (node (lf 774711505958748292) (lf 126452763508820) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 109964384813188) (lf 139650460008506) (lf 109964384813188) (lf 109964384813188)) (node (lf 1071984270166999238) (lf 1022438071759241238) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 11476885643) (lf 3440987) (lf 792718202181648410) (lf 11476885643)) (node (lf 90673421238059478307651620) (lf 14362001436) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939109294114947084) (lf 131956025983066) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735143) (lf 846773493613166640) (lf 8523735143) (lf 8523735143))) (node (node (lf 46731190542357) (lf 1089564) (lf 8117423166527531106340) (lf 46731190542357)) (node (lf 3557187603) (lf 8264979109117012951084) (lf 3557187603) (lf 3557187603)) (node (lf 14564384919) (lf 1035951066443415636) (lf 14564384919) (lf 14564384919)) (node (lf 8523800631) (lf 1022438076188426328) (lf 8523800631) (lf 8523800631))) (node (node (lf 18143888187405) (lf 1080963975053443126) (lf 18143888187405) (lf 18143888187405)) (node (lf 105016045559979) (lf 16912449588) (lf 105016045559979) (lf 105016045559979)) (node (lf 139103322218715) (lf 1022435872064864268) (lf 139103322218715) (lf 139103322218715)) (node (lf 3514795) (lf 972854491232206860) (lf 3514795) (lf 3514795)))) (node (node (node (lf 303109) (lf 3473723) (lf 8117414150532183326740) (lf 303109)) (node (lf 8486285992611741450374) (lf 1080983766262743130) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466154191170060422) (lf 9371927876426256826426) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404873) (lf 1022407286104293408) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 918828891447050372) (lf 3359083) (lf 6125057710773940551712) (lf 918828891447050372)) (node (lf 846773498580074636) (lf 1080976068271767580) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12322920481182758551622) (lf 136354877866086) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 9372026984762097385646) (lf 124806918438968) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14429659287) (lf 126452897726492) (lf 7010609521500759752752) (lf 14429659287)) (node (lf 93091568025196665124454420) (lf 9298167914032467279916) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 136904298930391) (lf 9371954913417183887446) (lf 136904298930391) (lf 136904298930391)) (node (lf 136904768684216) (lf 7231790286609372577804) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 12819112091) (lf 14630821978) (lf 12819112091) (lf 12819112091)) (node (lf 68723570860061) (lf 1035951066443415604) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843407) (lf 1130511268139532302) (lf 1843407) (lf 1843407)) (node (lf 3293455) (lf 6936723447322287325198) (lf 3293455) (lf 3293455)))) (node (node (node (lf 335897) (lf 3440973) (lf 693636811356061718) (lf 335897)) (node (lf 11879653543) (lf 1144050653720461432) (lf 11879653543) (lf 11879653543)) (node (lf 15638012103) (lf 138552156323916) (lf 15638012103) (lf 15638012103)) (node (lf 909411) (lf 1022435873407041568) (lf 909411) (lf 909411))) (node (node (lf 2214731789) (lf 3424633) (lf 828750297735561248) (lf 2214731789)) (node (lf 105015240155279) (lf 138546787287068) (lf 105015240155279) (lf 105015240155279)) (node (lf 1728595) (lf 8265105227498765598796) (lf 1728595) (lf 1728595)) (node (lf 958547) (lf 1022438074309378108) (lf 958547) (lf 958547))) (node (node (lf 10268893333) (lf 1116987274514333740) (lf 8117414170323392626744) (lf 10268893333)) (node (lf 855785096552530086) (lf 136351119769646) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 104576584816600607743361050) (lf 1135030259721994336) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 114852565098911132447113276) (lf 8117261023746805940236) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1564823) (lf 16643981317) (lf 1564823) (lf 1564823)) (node (lf 1432179320012849198) (lf 9297996782744185028662) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 6510321745) (lf 1022408384810631188) (lf 6510321745) (lf 6510321745)) (node (lf 3391773) (lf 6125012668180596998164) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1384601) (lf 3473749) (lf 6125039693076896153626) (lf 1384601)) (node (lf 3959775243) (lf 12214255644) (lf 3959775243) (lf 3959775243)) (node (lf 14698537163) (lf 15435874388) (lf 14698537163) (lf 14698537163)) (node (lf 1126030763894587562) (lf 1044959919126413348) (lf 1126030763894587562) (lf 1126030763894587562))) (node (node (lf 5570207763) (lf 3506559) (lf 1044923081460154400) (lf 5570207763)) (node (lf 97318524526761) (lf 136347495727132) (lf 97318524526761) (lf 97318524526761)) (node (lf 48933972254741) (lf 9298167932724164952142) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389599349) (lf 1130524465903140932) (lf 8389599349) (lf 8389599349))) (node (node (lf 12550627475) (lf 8926167092) (lf 12550627475) (lf 12550627475)) (node (lf 136351858475176) (lf 12482723892) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725718605909) (lf 666609717308719116) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389599345) (lf 6936768482219049484300) (lf 8389599345) (lf 8389599345))) (node (node (lf 87650737709102135901454371) (lf 112159112331340) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 5570617411) (lf 8265123229802647207990) (lf 5570617411) (lf 5570617411)) (node (lf 1859779) (lf 1044959918052671508) (lf 1859779) (lf 1859779)) (node (lf 3211559) (lf 7231844334202947633172) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 90119) (lf 3440941) (lf 6493992585651732906004) (lf 90119)) (node (lf 8338730055520019054755) (lf 1144026464464650316) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 112162668904506) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280612) (lf 1022413882503069718) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1006739467) (lf 3424599) (lf 7305631313796454940698) (lf 1006739467)) (node (lf 11745452195) (lf 1116992771199516700) (lf 11745452195) (lf 11745452195)) (node (lf 1679437) (lf 119861129461846) (lf 1679437) (lf 1679437)) (node (lf 8389501029) (lf 1022421580158320678) (lf 8389501029) (lf 8389501029))) (node (node (lf 10403094675) (lf 3309953) (lf 7010510435711887654948) (lf 10403094675)) (node (lf 132503030833297) (lf 1117024657037197340) (lf 132503030833297) (lf 132503030833297)) (node (lf 102762974726248130400518164) (lf 117654455763028) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8389566549) (lf 1022435875957178438) (lf 8389566549) (lf 8389566549))) (node (node (lf 981886983751221386) (lf 8926298164) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1531963) (lf 1144016568389681204) (lf 1531963) (lf 1531963)) (node (lf 53332555767885) (lf 1130491476795719692) (lf 53332555767885) (lf 53332555767885)) (node (lf 1729451534465302640) (lf 8560081960708442816524) (lf 1729451534465302640) (lf 1729451534465302640)))) (node (node (node (lf 1597575) (lf 3522869) (lf 7969786154746709934100) (lf 1597575)) (node (lf 56628003282983) (lf 138547525812308) (lf 56628003282983) (lf 56628003282983)) (node (lf 56630687948871) (lf 927843784531230778) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243941) (lf 1022408385213284378) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 24740957921293) (lf 3514795) (lf 8117396139432208695322) (lf 24740957921293)) (node (lf 97318390292621) (lf 16107044892) (lf 97318390292621) (lf 97318390292621)) (node (lf 120960038027460) (lf 126458870415456) (lf 120960038027460) (lf 120960038027460)) (node (lf 7449731119) (lf 1022425978875985968) (lf 7449731119) (lf 7449731119))) (node (node (lf 83418980840616371656237060) (lf 113258757996572) (lf 8117360117232259432486) (lf 83418980840616371656237060)) (node (lf 12550824099) (lf 117659287601196) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 136347495727188) (lf 1777753) (lf 1777753)) (node (lf 8121147481) (lf 639588118269378572) (lf 8121147481) (lf 8121147481))) (node (node (lf 51131384602653) (lf 1008908580172857402) (lf 51131384602653) (lf 51131384602653)) (node (lf 9224227824150620029098) (lf 1008919572671742004) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1135030266232520908) (lf 1022399588314824718) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3260681) (lf 7969660050658608447502) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1613957) (lf 3350935) (lf 882786896194338836) (lf 1613957)) (node (lf 2751782949) (lf 123154228609120) (lf 2751782949) (lf 2751782949)) (node (lf 5436416071) (lf 1144016568390025274) (lf 5436416071) (lf 5436416071)) (node (lf 136905372803241) (lf 1022418281220735008) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 81605370723237347941498886) (lf 3539307) (lf 6494001599448057430048) (lf 81605370723237347941498886)) (node (lf 34637770743847) (lf 1035941170838618140) (lf 34637770743847) (lf 34637770743847)) (node (lf 53331750412365) (lf 139654083887216) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129454063665) (lf 1130524465097834552) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7896026202252887867526) (lf 139647037456412) (lf 8117414165925346115632) (lf 7896026202252887867526)) (node (lf 31339772698647) (lf 102266258800686) (lf 31339772698647) (lf 31339772698647)) (node (lf 1117015867454570696) (lf 9372062999808240975958) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1040507) (lf 5903633720499123699724) (lf 1040507) (lf 1040507))) (node (node (lf 12819112079) (lf 15033491552) (lf 12819112079) (lf 12819112079)) (node (lf 139100906021037) (lf 131948912345140) (lf 139100906021037) (lf 139100906021037)) (node (lf 17114554575) (lf 1022435872199081998) (lf 17114554575) (lf 17114554575)) (node (lf 3293461) (lf 8117360104038119899150) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1187975) (lf 3408207) (lf 8117288050842128351254) (lf 1187975)) (node (lf 15637749925) (lf 100059182432284) (lf 15637749925) (lf 15637749925)) (node (lf 1663051) (lf 123159127523406) (lf 1663051) (lf 1663051)) (node (lf 614443) (lf 1022413883442593828) (lf 614443) (lf 614443))) (node (node (lf 5436219409) (lf 3391869) (lf 8117414157129253093408) (lf 5436219409)) (node (lf 8781505959783715651750) (lf 1135024762163740700) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107619411) (lf 9298167931624653324364) (lf 6107619411) (lf 6107619411)) (node (lf 811091) (lf 138001460625470) (lf 811091) (lf 811091))) (node (node (lf 12416393365) (lf 981880385204600878) (lf 972880879511273532) (lf 12416393365)) (node (lf 1515577) (lf 1008901980485746734) (lf 1515577) (lf 1515577)) (node (lf 121510733439131) (lf 9298240000213807661152) (lf 121510733439131) (lf 121510733439131)) (node (lf 8523800687) (lf 7010483400919983849484) (lf 8523800687) (lf 8523800687))) (node (node (lf 53328528777233) (lf 17046683653) (lf 53328528777233) (lf 53328528777233)) (node (lf 12819325103) (lf 123157516910646) (lf 12819325103) (lf 12819325103)) (node (lf 6510288929) (lf 1022420479438716948) (lf 6510288929) (lf 6510288929)) (node (lf 3211553) (lf 7231817312605183361044) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 286731) (lf 3408175) (lf 7969732111551181389844) (lf 286731)) (node (lf 55528357437477) (lf 1135020364855738446) (lf 55528357437477) (lf 55528357437477)) (node (lf 55531042086981) (lf 119859250413626) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273252903) (lf 1022424877619511318) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 2885804043) (lf 3211609) (lf 6125057707475405668378) (lf 2885804043)) (node (lf 12550758539) (lf 927843783054671900) (lf 12550758539) (lf 12550758539)) (node (lf 51132458688525) (lf 131955757547606) (lf 51132458688525) (lf 51132458688525)) (node (lf 8389500973) (lf 1130512369261789222) (lf 8389500973) (lf 8389500973))) (node (node (lf 12013723795) (lf 94566925828124) (lf 792723699739787300) (lf 12013723795)) (node (lf 1080961229026328720) (lf 1144052852273938460) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48934106488855) (lf 1144031961552699476) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852433461) (lf 1044959921408114758) (lf 7852433461) (lf 7852433461))) (node (node (lf 51129505521691) (lf 12214902838) (lf 51129505521691) (lf 51129505521691)) (node (lf 33539064422427) (lf 14362001460) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332555702301) (lf 1022420478901846028) (lf 53332555702301) (lf 53332555702301)) (node (lf 3195139) (lf 846753701128798220) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335443) (lf 3178809) (lf 828743700665794580) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 981902375437156438) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821735768226848774) (lf 1008908577555513402) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66528037642343) (lf 1022421579353014298) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 81000833945388945089052676) (lf 3506533) (lf 8117414153830718210074) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 927853678659469340) (lf 97318390243469) (lf 97318390243469)) (node (lf 120960037978252) (lf 139653010145376) (lf 120960037978252) (lf 120960037978252)) (node (lf 16175194287) (lf 1022420481854636088) (lf 16175194287) (lf 16175194287))) (node (node (lf 10201768068) (lf 117656804573212) (lf 8560118003799113007142) (lf 10201768068)) (node (lf 33538930286629) (lf 126455380754476) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106603545) (lf 8265123247394833252438) (lf 48934106603545) (lf 48934106603545)) (node (lf 8120901689) (lf 5903624713299868942348) (lf 8120901689) (lf 8120901689))) (node (node (lf 51131384569869) (lf 13825515598) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227823600260169882) (lf 126450682986548) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101288655) (lf 1022408384407977998) (lf 15101288655) (lf 15101288655)) (node (lf 3244301) (lf 6493947546356924235790) (lf 3244301) (lf 3244301)))) (node (node (node (lf 581639) (lf 3260741) (lf 891794095449096212) (lf 581639)) (node (lf 3288670245) (lf 1135030259721961477) (lf 3288670245) (lf 3288670245)) (node (lf 5973286981) (lf 117661435084876) (lf 5973286981) (lf 5973286981)) (node (lf 1117020816129196200) (lf 1022421579755667488) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 13892968591) (lf 3482023) (lf 6936768493214165762080) (lf 13892968591)) (node (lf 91277957943850287122169894) (lf 1144027563506122780) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62128917192783) (lf 8855365009061525962828) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175186152) (lf 1022424880169648188) (lf 16175186152) (lf 16175186152))) (node (node (lf 3825410071) (lf 11543085063) (lf 7969876242132420296752) (lf 3825410071)) (node (lf 93696104730989123407855654) (lf 11677630510) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9150593986187843141784) (lf 9371954915616207143002) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2089211) (lf 6493947545257412608012) (lf 2089211) (lf 2089211))) (node (node (lf 12819062935) (lf 1106020) (lf 12819062935) (lf 12819062935)) (node (lf 138551150198956) (lf 1117019159478976564) (lf 138551150198956) (lf 138551150198956)) (node (lf 2089175) (lf 1044959917650018318) (lf 2089175) (lf 2089175)) (node (lf 3227927) (lf 5903633724897170210836) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1187973) (lf 3211601) (lf 6936768487716607623190) (lf 1187973)) (node (lf 1400875) (lf 5637570588) (lf 1400875) (lf 1400875)) (node (lf 6107521091) (lf 136353267253326) (lf 6107521091) (lf 6107521091)) (node (lf 1958091) (lf 1022421580024102948) (lf 1958091) (lf 1958091))) (node (node (lf 10805715085) (lf 3506557) (lf 7305793446681575456800) (lf 10805715085)) (node (lf 8781505959233624260750) (lf 1135026961187029020) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 8043744299713359953998) (lf 14430134419) (lf 14430134419)) (node (lf 2056419) (lf 1044959920871243838) (lf 2056419) (lf 2056419))) (node (node (lf 14564139161) (lf 1116988374025961518) (lf 8560280146579838173246) (lf 14564139161)) (node (lf 11511025036863824265240) (lf 9298140893534214635566) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224362949183415074970) (lf 1144050653250650212) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 140204511707326) (lf 8117288045344570212364) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 1297089471455658000) (lf 927853682350473292) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 140200551833775) (lf 136351656640566) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101272225) (lf 1022425976996937748) (lf 15101272225) (lf 15101272225)) (node (lf 3326241) (lf 8117261028144852451348) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 548899) (lf 3211569) (lf 747678907372978196) (lf 548899)) (node (lf 88255274378863047984037892) (lf 123154228576340) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115943860034904068) (lf 131953878499386) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407277777063) (lf 137998776270870) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 13624254603) (lf 3342681) (lf 6936768489915630878746) (lf 13624254603)) (node (lf 33538124849165) (lf 13690830876) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928820162573) (lf 123159932829786) (lf 59928820162573) (lf 59928820162573)) (node (lf 8523751535) (lf 1022438072832983078) (lf 8523751535) (lf 8523751535))) (node (node (lf 7748434236364146507923) (lf 3489890311) (lf 8117396144929766834212) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 100067101294636) (lf 3691421747) (lf 3691421747)) (node (lf 12618104419007622332438) (lf 1135026961187029076) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121147447) (lf 138003473989712) (lf 8121147447) (lf 8121147447))) (node (node (lf 33537051025421) (lf 981884783385329718) (lf 33537051025421) (lf 33537051025421)) (node (lf 94905178115550791936065562) (lf 15435874356) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 68725718556701) (lf 1130512367516958732) (lf 68725718556701) (lf 68725718556701)) (node (lf 3416479) (lf 855760900383555596) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1089541) (lf 3359035) (lf 7010609506107596963860) (lf 1089541)) (node (lf 127005875298467) (lf 1144031962157006934) (lf 127005875298467) (lf 127005875298467)) (node (lf 127008023109831) (lf 8265105217603160948794) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807751488355205487591464) (lf 1022435873004388378) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 112711552868493) (lf 3457383) (lf 972862187813601306) (lf 112711552868493)) (node (lf 792728653582860428) (lf 1008918473160097820) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535523106831) (lf 16912449636) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718415) (lf 1022424879901212728) (lf 17114718415) (lf 17114718415))) (node (node (lf 84023517546404981246148614) (lf 123154362794012) (lf 1044926379995037734) (lf 84023517546404981246148614)) (node (lf 64324987297813) (lf 139649520484396) (lf 64324987297813) (lf 64324987297813)) (node (lf 103972048106303450790821912) (lf 8486511197877514797142) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16712007896) (lf 6789068428839538032652) (lf 16712007896) (lf 16712007896))) (node (node (lf 85837127663781805736230924) (lf 1106004) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570860085) (lf 119853479051316) (lf 68723570860085) (lf 68723570860085)) (node (lf 17114603735) (lf 1022420479036063758) (lf 17114603735) (lf 17114603735)) (node (lf 3211535) (lf 7969714093854136991758) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1630343) (lf 3260743) (lf 8117540251321749930004) (lf 1630343)) (node (lf 7046832169) (lf 139647037456484) (lf 7046832169) (lf 7046832169)) (node (lf 7047159881) (lf 126457528238156) (lf 7047159881) (lf 7047159881)) (node (lf 1007725) (lf 1130512368859136032) (lf 1007725) (lf 1007725))) (node (node (lf 2214731791) (lf 3473779) (lf 8117360113933724549152) (lf 2214731791)) (node (lf 97318524510351) (lf 6711574556) (lf 97318524510351) (lf 97318524510351)) (node (lf 101553901350691461298487312) (lf 1035940071327039564) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16175136944) (lf 138001326407740) (lf 16175136944) (lf 16175136944))) (node (node (lf 5972893717) (lf 981879285692973100) (lf 990888681219424304) (lf 5972893717)) (node (lf 105015777091735) (lf 11677761582) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765696388745191374922) (lf 9372081016405773746266) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 8389566573) (lf 7305604284502109274124) (lf 8389566573) (lf 8389566573))) (node (node (lf 1564827) (lf 16107217008) (lf 1564827) (lf 1564827)) (node (lf 69823216705591) (lf 1144046255204073524) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332555800657) (lf 1022405086275698708) (lf 53332555800657) (lf 53332555800657)) (node (lf 3162395) (lf 7969669061156398088212) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1253521) (lf 3375445) (lf 8117414151631694954518) (lf 1253521)) (node (lf 3020251147) (lf 136347495333916) (lf 3020251147) (lf 3020251147)) (node (lf 14698520779) (lf 14630469716) (lf 14698520779) (lf 14698520779)) (node (lf 2056395) (lf 137999715794980) (lf 2056395) (lf 2056395))) (node (node (lf 1204243) (lf 3408255) (lf 7969885240535582031904) (lf 1204243)) (node (lf 91882494582086001678942224) (lf 1135030259721961500) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48933972369429) (lf 9371927887421373104206) (lf 48933972369429) (lf 48933972369429)) (node (lf 1859763) (lf 1022435875822960708) (lf 1859763) (lf 1859763))) (node (node (lf 50031738724379) (lf 425991) (lf 1044943972181082182) (lf 50031738724379)) (node (lf 136901614297257) (lf 837769590141796404) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725987057755) (lf 124807858315334) (lf 68725987057755) (lf 68725987057755)) (node (lf 8523817073) (lf 6494001588452941152268) (lf 8523817073) (lf 8523817073))) (node (node (lf 15100813457) (lf 981896877879017548) (lf 15100813457) (lf 15100813457)) (node (lf 1597507) (lf 8265105215404137693238) (lf 1597507) (lf 1597507)) (node (lf 827491) (lf 1022435872601735188) (lf 827491) (lf 827491)) (node (lf 3260709) (lf 6789122476433113088020) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335429) (lf 3375413) (lf 7010555462912068419604) (lf 1335429)) (node (lf 92370051022980) (lf 126450682986503) (lf 92370051022980) (lf 92370051022980)) (node (lf 112163408068740) (lf 7600977394952135344186) (lf 112163408068740) (lf 112163408068740)) (node (lf 1071984270166999206) (lf 1044959918186889238) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 13624369291) (lf 3473755) (lf 8117360110635189665818) (lf 13624369291)) (node (lf 90673421238059478307651596) (lf 14630469660) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939107644646129676) (lf 136354072559706) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449927759) (lf 1022420481317765168) (lf 7449927759) (lf 7449927759))) (node (node (lf 46732801187861) (lf 229383) (lf 8117450188125295378468) (lf 46732801187861)) (node (lf 3959873587) (lf 9371783753541599313964) (lf 3959873587) (lf 3959873587)) (node (lf 119311441649815) (lf 1080987063388209236) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798679) (lf 1044959922616074328) (lf 7986798679) (lf 7986798679))) (node (node (lf 33537319477269) (lf 1135007170716205110) (lf 33537319477269) (lf 33537319477269)) (node (lf 105016045559963) (lf 17046683700) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103053766861) (lf 1130522263121756172) (lf 139103053766861) (lf 139103053766861)) (node (lf 3383707) (lf 1044912086343876620) (lf 3383707) (lf 3383707)))) (node (node (node (lf 565253) (lf 3506491) (lf 8560136008302017871892) (lf 565253)) (node (lf 8486322021408760414342) (lf 1117012563281772634) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486466157489772093574) (lf 1008908577824047162) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 132506789404841) (lf 1130493677161185312) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 918828891648401540) (lf 3391851) (lf 6493992592248802672672) (lf 918828891648401540)) (node (lf 1433647) (lf 1117004865827602460) (lf 1433647) (lf 1433647)) (node (lf 12322920481182758551566) (lf 138553901154406) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1974385) (lf 138001057972280) (lf 1974385) (lf 1974385))) (node (node (lf 12282159251) (lf 131950321729564) (lf 7231970450385677025328) (lf 12282159251)) (node (lf 93091568025198314593222676) (lf 11677368366) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 136903762043081) (lf 1135024762163855446) (lf 136903762043081) (lf 136903762043081)) (node (lf 136904768684216) (lf 666609716033650700) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 1319067) (lf 14630838362) (lf 1319067) (lf 1319067)) (node (lf 33538661785629) (lf 1080987063388209204) (lf 33538661785629) (lf 33538661785629)) (node (lf 2089185) (lf 1022425976594284558) (lf 2089185) (lf 2089185)) (node (lf 3178773) (lf 7305658328797149446158) (lf 3178773) (lf 3178773)))) (node (node (node (lf 598041) (lf 3457357) (lf 6493974572352735019030) (lf 598041)) (node (lf 12416524455) (lf 11543085084) (lf 12416524455) (lf 12416524455)) (node (lf 14564270277) (lf 139651667968076) (lf 14564270277) (lf 14564270277)) (node (lf 909387) (lf 1130522264463933472) (lf 909387) (lf 909387))) (node (node (lf 3288473613) (lf 3449251) (lf 8117396142730743578656) (lf 3288473613)) (node (lf 131404458762415) (lf 139646433132572) (lf 131404458762415) (lf 131404458762415)) (node (lf 5839167571) (lf 8265123241897275113548) (lf 5839167571) (lf 5839167571)) (node (lf 958515) (lf 1130524465366270012) (lf 958515) (lf 958515))) (node (node (lf 10805780631) (lf 11678031918) (lf 8560136028093227171896) (lf 10805780631)) (node (lf 855785096552530070) (lf 138550143057966) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 12765696388194831515674) (lf 1144037459110953056) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 16980590812) (lf 6125039685380314759180) (lf 16980590812) (lf 16980590812))) (node (node (lf 1564815) (lf 16644087928) (lf 1564815) (lf 1564815)) (node (lf 1432213954964701238) (lf 112162400469046) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 53332555735073) (lf 792714904921833492) (lf 53332555735073) (lf 53332555735073)) (node (lf 3473693) (lf 6493947549655459119124) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1646745) (lf 3490133) (lf 6493974574551758274586) (lf 1646745)) (node (lf 11745468587) (lf 918834384642424860) (lf 11745468587) (lf 11745468587)) (node (lf 13893197963) (lf 16107044948) (lf 13893197963) (lf 13893197963)) (node (lf 7584194661) (lf 1022413883576811558) (lf 7584194661) (lf 7584194661))) (node (node (lf 1812127763) (lf 3539327) (lf 8117540257918819696672) (lf 1812127763)) (node (lf 97318524526737) (lf 139646433263644) (lf 97318524526737) (lf 97318524526737)) (node (lf 51132995510293) (lf 9371954909019137376334) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121131109) (lf 1044959921273897028) (lf 8121131109) (lf 8121131109))) (node (node (lf 14698111123) (lf 117656670355508) (lf 14698111123) (lf 14698111123)) (node (lf 136351858475160) (lf 918836583665713204) (lf 136351858475160) (lf 136351858475160)) (node (lf 51133398294557) (lf 1022398488668962828) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389599329) (lf 7010555458514021908492) (lf 8389599329) (lf 8389599329))) (node (node (lf 11208532131) (lf 1035940073407561804) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 8855446061760190873654) (lf 13356277955) (lf 13356277955)) (node (lf 1859747) (lf 1022401787874983958) (lf 1859747) (lf 1859747)) (node (lf 3227943) (lf 720657309608706068) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 155655) (lf 3457325) (lf 6936714443421567451156) (lf 155655)) (node (lf 1351717) (lf 113258623828046) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 113262180548666) (lf 1613893) (lf 1613893)) (node (lf 107598678076771388835266596) (lf 1022418280549646358) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1812045835) (lf 3473751) (lf 720660608143589402) (lf 1812045835)) (node (lf 12550791339) (lf 1135007169977434140) (lf 12550791339) (lf 12550791339)) (node (lf 44535388921925) (lf 123159664394326) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315693645) (lf 1130507971215212582) (lf 7315693645) (lf 7315693645))) (node (node (lf 12013707411) (lf 3342721) (lf 6936768495413189017636) (lf 12013707411)) (node (lf 797232803100295312) (lf 1135039055815114780) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1761367) (lf 1035945568885194836) (lf 1761367) (lf 1761367)) (node (lf 8389566517) (lf 1130522267014070342) (lf 8389566517) (lf 8389566517))) (node (node (lf 18143888236565) (lf 131950321729588) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638710399027) (lf 13690830900) (lf 34638710399027) (lf 34638710399027)) (node (lf 68725987057749) (lf 1022407284762116108) (lf 68725987057749) (lf 68725987057749)) (node (lf 1729451534196801632) (lf 7010591487311040937996) (lf 1729451534196801632) (lf 1729451534196801632)))) (node (node (node (lf 1204363) (lf 3408183) (lf 8117360107336654782484) (lf 1204363)) (node (lf 56628540153895) (lf 139646903238740) (lf 56628540153895) (lf 56628540153895)) (node (lf 98530627489893313900199942) (lf 8855364999165921312826) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755045) (lf 1022413882771505178) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 42333143965709) (lf 3375461) (lf 7010609509406131847194) (lf 42333143965709)) (node (lf 103915460059301) (lf 16643981340) (lf 103915460059301) (lf 103915460059301)) (node (lf 112713499443340) (lf 131956428636256) (lf 112713499443340) (lf 112713499443340)) (node (lf 16175194343) (lf 124806381568048) (lf 16175194343) (lf 16175194343))) (node (node (lf 83572884127876) (lf 8926167068) (lf 7010591501604692099110) (lf 83572884127876)) (node (lf 12550824083) (lf 119858310889516) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348821) (lf 139646433263700) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528440164409) (lf 7969633027961332547596) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 33537050976269) (lf 1080966174076698682) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150620029082) (lf 1144027563506122804) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138553297944780) (lf 1130485979371716622) (lf 138553297944780) (lf 138553297944780)) (node (lf 3293449) (lf 8117234003248553295886) (lf 3293449) (lf 3293449)))) (node (node (node (lf 122887) (lf 3547567) (lf 7969876226739257507860) (lf 122887)) (node (lf 3288670247) (lf 123154362826848) (lf 3288670247) (lf 3288670247)) (node (lf 5973286983) (lf 9298239979323086733370) (lf 5973286983) (lf 5973286983)) (node (lf 1117024664621465800) (lf 1130504672277626912) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 9961593105863934074886) (lf 3285391) (lf 747685504442744864) (lf 9961593105863934074886)) (node (lf 25841409253391) (lf 1080977167783411740) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843434573) (lf 138555109113976) (lf 62127843434573) (lf 62127843434573)) (node (lf 7583965233) (lf 1044959920468590648) (lf 7583965233) (lf 7583965233))) (node (node (lf 1253401) (lf 94566925893676) (lf 8560136023695180660784) (lf 1253401)) (node (lf 34638307680295) (lf 7600896323561772761134) (lf 34638307680295) (lf 34638307680295)) (node (lf 1008925627905540248) (lf 8486511200076538052698) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1007707) (lf 8117243009348296425484) (lf 1007707) (lf 1007707))) (node (node (lf 1319055) (lf 819205) (lf 1319055) (lf 1319055)) (node (lf 12685099180) (lf 136347495727156) (lf 12685099180) (lf 12685099180)) (node (lf 1794255) (lf 1130522263255973902) (lf 1794255) (lf 1794255)) (node (lf 3326229) (lf 8117414147233648443406) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1253511) (lf 3440975) (lf 6936714444521079078934) (lf 1253511)) (node (lf 12416589993) (lf 102258474123292) (lf 12416589993) (lf 12416589993)) (node (lf 5302231115) (lf 13825245262) (lf 5302231115) (lf 5302231115)) (node (lf 109412288176133264657432618) (lf 1022418281489170468) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9731956877) (lf 3416479) (lf 855771895499833376) (lf 9731956877)) (node (lf 8781442908838841073806) (lf 1144031961552699420) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107586579) (lf 9371954907919625748556) (lf 6107586579) (lf 6107586579)) (node (lf 811059) (lf 972881979761164350) (lf 811059) (lf 811059))) (node (node (lf 14563877013) (lf 1008901982968873006) (lf 8117540273311982485564) (lf 14563877013)) (node (lf 31339772813353) (lf 8265105211006091182126) (lf 31339772813353) (lf 31339772813353)) (node (lf 14698569883) (lf 9372026976508780085344) (lf 14698569883) (lf 14698569883)) (node (lf 8523800639) (lf 7305631306099873546252) (lf 8523800639) (lf 8523800639))) (node (node (lf 1297054836503805968) (lf 17046741118) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 140200551866543) (lf 12214632502) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510223393) (lf 1022421578950361108) (lf 6510223393) (lf 6510223393)) (node (lf 3244321) (lf 7305604288900155785236) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548875) (lf 3457327) (lf 8117306064141126238228) (lf 548875)) (node (lf 55528894308389) (lf 1144027564110495822) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926090784102505085681668) (lf 123157785346106) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798918) (lf 1022425977131155478) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9597722763) (lf 3227993) (lf 6494001596149522546714) (lf 9597722763)) (node (lf 1417261) (lf 963872580610506780) (lf 1417261) (lf 1417261)) (node (lf 51132727140421) (lf 136353804124246) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315497005) (lf 124805710479398) (lf 7315497005) (lf 7315497005))) (node (node (lf 14161207443) (lf 95666437472284) (lf 8117360116132747804708) (lf 14161207443)) (node (lf 1080961229026295952) (lf 95669054717996) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 47834326425623) (lf 1008926169741606996) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523817079) (lf 124809065988176) (lf 8523817079) (lf 8523817079))) (node (node (lf 15944730714125) (lf 12214919222) (lf 15944730714125) (lf 15944730714125)) (node (lf 94905178124558541550665770) (lf 14630469684) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725987057693) (lf 1022421578413490188) (lf 68725987057693) (lf 68725987057693)) (node (lf 3227907) (lf 7969840193544191967244) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597587) (lf 3227961) (lf 7969822183543728963604) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 1080981567239487574) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127007486189767) (lf 102261292957754) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129454243913) (lf 1022424877887946778) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 81000834017446539126980612) (lf 3359079) (lf 855768596964950042) (lf 81000834017446539126980612)) (node (lf 103915728511117) (lf 112155823800348) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695823) (lf 15435874404) (lf 1695823) (lf 1695823)) (node (lf 17114718439) (lf 1130506872911527992) (lf 17114718439) (lf 17114718439))) (node (node (lf 1237015) (lf 119855693643804) (lf 8117414160427787976742) (lf 1237015)) (node (lf 33538930286613) (lf 131952938975276) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526963769431) (lf 9298140915524447191126) (lf 66526963769431) (lf 66526963769431)) (node (lf 66527500640313) (lf 6051198665889813790732) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 85837127663781805736280084) (lf 13825531982) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548349) (lf 136347495596084) (lf 1548349) (lf 1548349)) (node (lf 17114603739) (lf 1130494775464869902) (lf 17114603739) (lf 17114603739)) (node (lf 3260685) (lf 693632413309550606) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1171591) (lf 3342661) (lf 972858889278717972) (lf 1171591)) (node (lf 3825541157) (lf 1144037459715145824) (lf 3825541157) (lf 3825541157)) (node (lf 7047028805) (lf 119860458373196) (lf 7047028805) (lf 7047028805)) (node (lf 9150666052579047833768) (lf 1130507970812559392) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7600842263877932630150) (lf 3359091) (lf 7305703374689027883040) (lf 7600842263877932630150)) (node (lf 91277957943849737030778894) (lf 117653516222492) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62127843434513) (lf 981896874993287244) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507124957360) (lf 1022425979681292348) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 5972893719) (lf 11543830572) (lf 8117450194722365145136) (lf 5972893719)) (node (lf 93696104730988573316399126) (lf 117659421818926) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1117015867454455960) (lf 1144034160576069722) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2056411) (lf 6789095450437302304780) (lf 2056411) (lf 2056411))) (node (node (lf 1269911) (lf 15436128358) (lf 1269911) (lf 1269911)) (node (lf 16912982188) (lf 1144040757645852724) (lf 16912982188) (lf 16912982188)) (node (lf 2089167) (lf 1022399588717477908) (lf 2089167) (lf 2089167)) (node (lf 3277079) (lf 6493929535256949604372) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1253509) (lf 3244369) (lf 792716003158392854) (lf 1253509)) (node (lf 3154485291) (lf 6711312412) (lf 3154485291) (lf 3154485291)) (node (lf 6107521035) (lf 138552290541646) (lf 6107521035) (lf 6107521035)) (node (lf 1958059) (lf 1130507971080994852) (lf 1958059) (lf 1958059))) (node (node (lf 11879456909) (lf 3539325) (lf 882793493264105504) (lf 11879456909)) (node (lf 1450033) (lf 123152013983772) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 9150548944137946316878) (lf 14698569923) (lf 14698569923)) (node (lf 2056403) (lf 1022425980218163268) (lf 2056403) (lf 2056403))) (node (node (lf 1269787) (lf 1144009971790233646) (lf 8117459212916736180292) (lf 1269787)) (node (lf 94300641405253634983526424) (lf 8486511175887282241582) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1810525) (lf 9372063008604333998182) (lf 1810525) (lf 1810525)) (node (lf 8523849849) (lf 6125057699778824273932) (lf 8523849849) (lf 8523849849))) (node (node (lf 1297089471455625232) (lf 112159112200268) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 17114325175) (lf 138550679928886) (lf 17114325175) (lf 17114325175)) (node (lf 123709890961569) (lf 124804502519828) (lf 123709890961569) (lf 123709890961569)) (node (lf 3522851) (lf 6051252713483388846100) (lf 3522851) (lf 3522851))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244337) (lf 8117315071340380995604) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 123154362794068) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 918844288368394372) (lf 136351925076026) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108608413863) (lf 1022435872735952918) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10403045515) (lf 3359067) (lf 7010555466210603302938) (lf 10403045515)) (node (lf 59926403915789) (lf 13825064988) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132458639373) (lf 14630551642) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211023) (lf 1044959919260631078) (lf 7584211023) (lf 7584211023))) (node (node (lf 1220629) (lf 9060122652) (lf 7010609514903689986084) (lf 1220629)) (node (lf 3959857203) (lf 9371765739143089799212) (lf 3959857203) (lf 3959857203)) (node (lf 14564384979) (lf 1144034160575987796) (lf 14564384979) (lf 14564384979)) (node (lf 8523800679) (lf 127558583386192) (lf 8523800679) (lf 8523800679))) (node (node (lf 51129237069837) (lf 1008906381149601846) (lf 51129237069837) (lf 51129237069837)) (node (lf 94905178124557991190806554) (lf 16107044916) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725718491165) (lf 124803965648908) (lf 68725718491165) (lf 68725718491165)) (node (lf 3449251) (lf 8117423153333391573004) (lf 3449251) (lf 3449251)))) (node (node (node (lf 106501) (lf 3391803) (lf 846758099175309332) (lf 106501)) (node (lf 127005875364007) (lf 1008926172358901850) (lf 127005875364007) (lf 127005875364007)) (node (lf 7896134315035445444742) (lf 9371909862027747311674) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108807751488355205353373736) (lf 1022438072027676698) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 774698310208405636) (lf 3211625) (lf 990876586591518746) (lf 774698310208405636)) (node (lf 846773498580123788) (lf 112156897542172) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 61028331806735) (lf 17046683748) (lf 61028331806735) (lf 61028331806735)) (node (lf 17114718383) (lf 1022425979412856888) (lf 17114718383) (lf 17114718383))) (node (node (lf 10256777044238889312262) (lf 8926298140) (lf 6936804530807277813808) (lf 10256777044238889312262)) (node (lf 93091568025198314593337380) (lf 9371873825534146887724) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103972048137830297584074776) (lf 8855446079352376918102) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16712007864) (lf 6936642381429482881036) (lf 16712007864) (lf 16712007864))) (node (node (lf 10805797015) (lf 14362386518) (lf 10805797015) (lf 10805797015)) (node (lf 33539064438813) (lf 1144034160575987764) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843415) (lf 1130506870092955662) (lf 1843415) (lf 1843415)) (node (lf 3244303) (lf 8117288046444081840142) (lf 3244303) (lf 3244303)))) (node (node (node (lf 204817) (lf 3342663) (lf 5903651740395191353366) (lf 204817)) (node (lf 7046897705) (lf 1135033558995271782) (lf 7046897705) (lf 7046897705)) (node (lf 13490512069) (lf 131955086458956) (lf 13490512069) (lf 13490512069)) (node (lf 893003) (lf 124805307826208) (lf 893003) (lf 893003))) (node (node (lf 3288473615) (lf 3506547) (lf 8560081971703559094304) (lf 3288473615)) (node (lf 105015240155303) (lf 126450682986524) (lf 105015240155303) (lf 105015240155303)) (node (lf 101553901350691461298454544) (lf 1135019264605585484) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974965) (lf 1022435875286089788) (lf 974965) (lf 974965))) (node (node (lf 3825475609) (lf 1008900883457245228) (lf 1044931877553176624) (lf 3825475609)) (node (lf 101717107859607) (lf 126455514972206) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765696388745191374874) (lf 1035951066443448416) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 8389500989) (lf 693631313797922828) (lf 8389500989) (lf 8389500989))) (node (node (lf 12819030159) (lf 16107044871) (lf 12819030159) (lf 12819030159)) (node (lf 69823216705583) (lf 1144050653250650164) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510321753) (lf 1130491477332590612) (lf 6510321753) (lf 6510321753)) (node (lf 3277083) (lf 8117243013746342936596) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1384593) (lf 3391829) (lf 855766397941694486) (lf 1384593)) (node (lf 3154468899) (lf 138546787024924) (lf 3154468899) (lf 3154468899)) (node (lf 13758980235) (lf 15033172052) (lf 13758980235) (lf 13758980235)) (node (lf 2056363) (lf 1022435873675477028) (lf 2056363) (lf 2056363))) (node (node (lf 1543675923) (lf 3441023) (lf 972865486348484640) (lf 1543675923)) (node (lf 11216124826914795094032) (lf 1144037459110920220) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 51133264076869) (lf 8486511193479468286030) (lf 51133264076869) (lf 51133264076869)) (node (lf 1728691) (lf 1130522266879852612) (lf 1728691) (lf 1728691))) (node (node (lf 10404224881745549475850) (lf 1105972) (lf 990910671452045392) (lf 10404224881745549475850)) (node (lf 136901614297241) (lf 12214255668) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332555816989) (lf 1022395190134030348) (lf 53332555816989) (lf 53332555816989)) (node (lf 8523817057) (lf 8117315066942334484492) (lf 8523817057) (lf 8523817057))) (node (node (lf 123156108083344) (lf 1008918475643289676) (lf 123156108083344) (lf 123156108083344)) (node (lf 4765294659) (lf 8486466144289054965814) (lf 4765294659) (lf 4765294659)) (node (lf 843875) (lf 1130522263658627092) (lf 843875) (lf 843875)) (node (lf 3309861) (lf 6936696429023057936404) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 7231916391796985692180) (lf 1597573)) (node (lf 94569074278532) (lf 131950321729620) (lf 94569074278532) (lf 94569074278532)) (node (lf 112163609419908) (lf 8265060181606887161914) (lf 112163609419908) (lf 112163609419908)) (node (lf 1044962122311188646) (lf 1022405086678351898) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 7453250302387237781643) (lf 3490139) (lf 8560081968405024210970) (lf 7453250302387237781643)) (node (lf 90673421238057828838834188) (lf 15033171996) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121509793849541) (lf 138553095848026) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449927727) (lf 846773495223779376) (lf 7449927727) (lf 7449927727))) (node (node (lf 83417800140907063963435012) (lf 1105948) (lf 8560172045895129923620) (lf 83417800140907063963435012)) (node (lf 12550856883) (lf 112161729380396) (lf 12550856883) (lf 12550856883)) (node (lf 14430134471) (lf 1135030259721961556) (lf 14430134471) (lf 14430134471)) (node (lf 7986798647) (lf 1044959922884509788) (lf 7986798647) (lf 7986798647))) (node (node (lf 51129505521685) (lf 1144014369970962486) (lf 51129505521685) (lf 51129505521685)) (node (lf 103916399648939) (lf 981896874993221684) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103322218701) (lf 1022438071088152588) (lf 139103322218701) (lf 139103322218701)) (node (lf 3178761) (lf 8117540246923703418892) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1155205) (lf 3522875) (lf 855765298430066708) (lf 1155205)) (node (lf 8486322024707362447494) (lf 1135026961925505114) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8486466157489704943750) (lf 8855446063959214129210) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835915977) (lf 1022408385615937568) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1171471) (lf 3441003) (lf 6789140497428692369440) (lf 1171471)) (node (lf 34637904994343) (lf 1135019264605519900) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322920480632667160590) (lf 139653412798566) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 62129722695761) (lf 972878681226281016) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14429642899) (lf 136348368306204) (lf 7305757426680649449520) (lf 14429642899)) (node (lf 1499191) (lf 1116988373152989230) (lf 1499191) (lf 1499191)) (node (lf 136903762043033) (lf 9150621006130030886998) (lf 136903762043033) (lf 136903762043033)) (node (lf 136904768684216) (lf 7969660049559096819724) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 10805764239) (lf 15033171973) (lf 10805764239) (lf 10805764239)) (node (lf 68723570810925) (lf 1135030259721961524) (lf 68723570810925) (lf 68723570810925)) (node (lf 14698602703) (lf 1130512367651176462) (lf 14698602703) (lf 14698602703)) (node (lf 3195157) (lf 8117315068041846112270) (lf 3195157) (lf 3195157)))) (node (node (node (lf 598057) (lf 3490125) (lf 6789122477532624715798) (lf 598057)) (node (lf 15637749927) (lf 918828887084204060) (lf 15637749927) (lf 15637749927)) (node (lf 15638012101) (lf 13825114190) (lf 15638012101) (lf 15638012101)) (node (lf 909355) (lf 1022438072430329888) (lf 909355) (lf 909355))) (node (node (lf 5435957261) (lf 3187075) (lf 7010609512704666730528) (lf 5435957261)) (node (lf 105015105904807) (lf 1008923970718318620) (lf 105015105904807) (lf 105015105904807)) (node (lf 6107603027) (lf 9298140910026889052236) (lf 6107603027) (lf 6107603027)) (node (lf 974947) (lf 1044959920737026108) (lf 974947) (lf 974947))) (node (node (lf 12416393367) (lf 11678048302) (lf 855785089639366712) (lf 12416393367)) (node (lf 828762948696850582) (lf 139649654702126) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14832853203) (lf 8855473106447699329120) (lf 14832853203) (lf 14832853203)) (node (lf 16980590780) (lf 6493974566855176880140) (lf 16980590780) (lf 16980590780))) (node (node (lf 855771900466610318) (lf 16644104312) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 105015911309487) (lf 113261912113206) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510321697) (lf 1022413882368851988) (lf 6510321697) (lf 6510321697)) (node (lf 3490077) (lf 6789095454835348815892) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1646761) (lf 3539285) (lf 6789122479731647971354) (lf 1646761)) (node (lf 11611234467) (lf 927841584031383580) (lf 11611234467) (lf 11611234467)) (node (lf 14698504387) (lf 16643981396) (lf 14698504387) (lf 14698504387)) (node (lf 8389533805) (lf 1022418281623388198) (lf 8389533805) (lf 8389533805))) (node (node (lf 3422740499) (lf 3178881) (lf 6494001601647080685604) (lf 3422740499)) (node (lf 132503030849709) (lf 1080990361923141660) (lf 132503030849709) (lf 132503030849709)) (node (lf 102762974726248130400632900) (lf 9298194954321929224270) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121131093) (lf 1044942873944719428) (lf 8121131093) (lf 8121131093))) (node (node (lf 12550627467) (lf 119855693643828) (lf 12550627467) (lf 12550627467)) (node (lf 1116994424628641944) (lf 102261292744756) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 68725718605901) (lf 1022399588180606988) (lf 68725718605901) (lf 68725718605901)) (node (lf 8389533793) (lf 7231916387398939181068) (lf 8389533793) (lf 8389533793))) (node (node (lf 12013838499) (lf 1080976069681348684) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 1116992771199893558) (lf 14161584323) (lf 14161584323)) (node (lf 57731139018789) (lf 1022405086409916438) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260711) (lf 7969714097152671875092) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 548871) (lf 3506477) (lf 7010501419716539875348) (lf 548871)) (node (lf 29140078338083) (lf 963883579015348302) (lf 29140078338083) (lf 29140078338083)) (node (lf 55530505150531) (lf 12482936890) (lf 55530505150531) (lf 55530505150531)) (node (lf 1892455) (lf 1022420479572934678) (lf 1892455) (lf 1892455))) (node (node (lf 2885787659) (lf 3490135) (lf 7969714100451206758426) (lf 2885787659)) (node (lf 11745452171) (lf 12482723868) (lf 11745452171) (lf 11745452171)) (node (lf 51132458688581) (lf 14362116182) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315693613) (lf 1022424878693253158) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161191059) (lf 1089543) (lf 7010555471708161441828) (lf 14161191059)) (node (lf 1080961229026328744) (lf 1135043453861691420) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 48934106587207) (lf 1080981565829988436) (lf 48934106587207) (lf 48934106587207)) (node (lf 7852564565) (lf 1022438074980466758) (lf 7852564565) (lf 7852564565))) (node (node (lf 18143888236557) (lf 136348368306228) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638710399003) (lf 13825065012) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332555767837) (lf 1022408384273760268) (lf 53332555767837) (lf 53332555767837)) (node (lf 1729450434685173856) (lf 828739302619283468) (lf 1729450434685173856) (lf 1729450434685173856)))) (node (node (node (lf 1335435) (lf 3424567) (lf 8560081965106489327636) (lf 1335435)) (node (lf 56628003266595) (lf 139646433132551) (lf 56628003266595) (lf 56628003266595)) (node (lf 98531217785703672605851654) (lf 9150512904345811009594) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498697) (lf 1022418280818081818) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 42334217805837) (lf 3424613) (lf 846761397710192666) (lf 42334217805837)) (node (lf 103915460059277) (lf 16912449564) (lf 103915460059277) (lf 103915460059277)) (node (lf 120960038027404) (lf 136354475212896) (lf 120960038027404) (lf 120960038027404)) (node (lf 17114734831) (lf 1022435874480783408) (lf 17114734831) (lf 17114734831))) (node (node (lf 83572884127876) (lf 5637373959) (lf 7231952430489609371686) (lf 83572884127876)) (node (lf 837769598262853778) (lf 123156845821996) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48934106603593) (lf 1144046255204073556) (lf 48934106603593) (lf 48934106603593)) (node (lf 8121032793) (lf 8117206980551277395980) (lf 8121032793) (lf 8121032793))) (node (node (lf 51129237020685) (lf 1135009369739460666) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227824150619963546) (lf 123151745450036) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138553499295948) (lf 1022405085873045518) (lf 138553499295948) (lf 138553499295948)) (node (lf 3326217) (lf 6124994650483552600078) (lf 3326217) (lf 3326217)))) (node (node (node (lf 188423) (lf 3178821) (lf 8117450179329202356244) (lf 188423)) (node (lf 3825541159) (lf 1035951068523839584) (lf 3825541159) (lf 3825541159)) (node (lf 7047028807) (lf 113263388508236) (lf 7047028807) (lf 7047028807)) (node (lf 1117024664621465768) (lf 1022420480244023328) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 11745239183) (lf 3408241) (lf 8117315077937450762272) (lf 11745239183)) (node (lf 34637770743823) (lf 1117005965339246620) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535523155985) (lf 139654620758136) (lf 44535523155985) (lf 44535523155985)) (node (lf 111225344864161882050265136) (lf 1022421581634715708) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1677910037) (lf 94567060111404) (lf 8117423173124600873008) (lf 1677910037)) (node (lf 30239992635415) (lf 112161863598126) (lf 30239992635415) (lf 30239992635415)) (node (lf 1117015867454570648) (lf 8855446081551400173658) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1007675) (lf 5903651734897633214476) (lf 1007675) (lf 1007675))) (node (node (lf 1564833) (lf 1089636) (lf 1564833) (lf 1564833)) (node (lf 138551150198956) (lf 139646433263668) (lf 138551150198956) (lf 138551150198956)) (node (lf 2089179) (lf 1022438071222370318) (lf 2089179) (lf 2089179)) (node (lf 3162391) (lf 8117423154432903200782) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1384583) (lf 3457359) (lf 747680006884605974) (lf 1384583)) (node (lf 15637815465) (lf 426012) (lf 15637815465) (lf 15637815465)) (node (lf 6107537483) (lf 126457662455886) (lf 6107537483) (lf 6107537483)) (node (lf 1958115) (lf 1022420480512458788) (lf 1958115) (lf 1958115))) (node (node (lf 10805715087) (lf 3441021) (lf 7969849211738563002400) (lf 10805715087)) (node (lf 8781505959783715651726) (lf 1008926169741606940) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14698602707) (lf 963883575726997582) (lf 14698602707) (lf 14698602707)) (node (lf 679987) (lf 1022435875420307518) (lf 679987) (lf 679987))) (node (node (lf 12416458905) (lf 1008901983103090734) (lf 8117450202418946539582) (lf 12416458905)) (node (lf 31339772813337) (lf 9150548926545760272430) (lf 31339772813337) (lf 31339772813337)) (node (lf 14698504347) (lf 1144040757645852772) (lf 14698504347) (lf 14698504347)) (node (lf 14093884496544902529086) (lf 720652911562194956) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10625756950164750401552) (lf 17046683655) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 17114325179) (lf 126456051843126) (lf 17114325179) (lf 17114325179)) (node (lf 15101305049) (lf 1130507970007253012) (lf 15101305049) (lf 15101305049)) (node (lf 3277089) (lf 693635711844433940) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 286739) (lf 3506479) (lf 6494001592850987663380) (lf 286739)) (node (lf 55528894341157) (lf 117656670355540) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681079912863791333380) (lf 12483067962) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798886) (lf 1130512368188047382) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10403029131) (lf 3277145) (lf 747682205907861530) (lf 10403029131)) (node (lf 24741897609229) (lf 1080966172666970140) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 138552827412566) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 137999850012710) (lf 1957999) (lf 1957999))) (node (node (lf 12013756563) (lf 95666571690012) (lf 8560081973902582349860) (lf 12013756563)) (node (lf 1080961228892078224) (lf 11543150636) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 12618104419557713788998) (lf 119853479051348) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8121147495) (lf 138003205521488) (lf 8121147495) (lf 8121147495))) (node (node (lf 33537051025429) (lf 927841587856785462) (lf 33537051025429) (lf 33537051025429)) (node (lf 94905178124558541550665754) (lf 15033172020) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718556749) (lf 1022424876948422668) (lf 68725718556749) (lf 68725718556749)) (node (lf 3260675) (lf 8117414146134136815628) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597603) (lf 3277113) (lf 8117396136133673811988) (lf 1597603)) (node (lf 100617059360931) (lf 1117010363385823237) (lf 100617059360931) (lf 100617059360931)) (node (lf 127007486173379) (lf 1035930175722389562) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454243881) (lf 1022425977399590938) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 81000834017453136398098436) (lf 3408231) (lf 882790194729222170) (lf 81000834017453136398098436)) (node (lf 103915460010125) (lf 963882476215304220) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523139655) (lf 16107044964) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911055) (lf 855785090914435128) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256632912558071889926) (lf 123154228576284) (lf 855775194034716710) (lf 10256632912558071889926)) (node (lf 31339638464533) (lf 136350985551916) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526963769429) (lf 9371927891819419615318) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643491687329514818043960) (lf 6124985642184786214924) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 85837127663781805736280076) (lf 1089620) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33539064504365) (lf 139646433132596) (lf 33539064504365) (lf 33539064504365)) (node (lf 1843419) (lf 1022413881966198798) (lf 1843419) (lf 1843419)) (node (lf 3326221) (lf 6493974567954688507918) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1237127) (lf 3162439) (lf 990873288056635412) (lf 1237127)) (node (lf 7046766629) (lf 131948912345095) (lf 7046766629) (lf 7046766629)) (node (lf 5973352521) (lf 123158993305676) (lf 5973352521) (lf 5973352521)) (node (lf 1117024664621220008) (lf 1022424878290599968) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 1187857) (lf 3391859) (lf 792721500716531744) (lf 1187857)) (node (lf 97318524510375) (lf 119852807913500) (lf 97318524510375) (lf 97318524510375)) (node (lf 62128917192781) (lf 1008918473160163404) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507124957360) (lf 1130512370738184252) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 2214797333) (lf 918828890909671468) (lf 8560172052492199690288) (lf 2214797333)) (node (lf 105015777091763) (lf 119858445107246) (lf 105015777091763) (lf 105015777091763)) (node (lf 1794139) (lf 9371981937213971415130) (lf 1794139) (lf 1794139)) (node (lf 2056379) (lf 6936669403027247153164) (lf 2056379) (lf 2056379))) (node (node (lf 12819062927) (lf 15436144742) (lf 12819062927) (lf 12819062927)) (node (lf 1564735) (lf 1117024657037197364) (lf 1564735) (lf 1564735)) (node (lf 1144037465285902542) (lf 1022401787740766228) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 3293463) (lf 6789077440436839301140) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1384581) (lf 3260753) (lf 8560081966206000955414) (lf 1384581)) (node (lf 3020251171) (lf 126450682724380) (lf 3020251171) (lf 3020251171)) (node (lf 13893214411) (lf 139651802185806) (lf 13893214411) (lf 13893214411)) (node (lf 1859787) (lf 1022424878559035428) (lf 1859787) (lf 1859787))) (node (node (lf 11879587985) (lf 3359103) (lf 7969876233336327274528) (lf 11879587985)) (node (lf 62125695688749) (lf 1035951066443415580) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698569875) (lf 9371909873022863589454) (lf 14698569875) (lf 14698569875)) (node (lf 2056371) (lf 124807723745348) (lf 2056371) (lf 2056371))) (node (node (lf 50029725442067) (lf 425989) (lf 1044942872669454404) (lf 50029725442067)) (node (lf 11511308765289750265880) (lf 8855446057362144362542) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332555817045) (lf 124805308178464) (lf 53332555817045) (lf 53332555817045)) (node (lf 8523849841) (lf 6493992581253686394892) (lf 8523849841) (lf 8523849841))) (node (node (lf 10625756950164750401552) (lf 112159246417996) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 17114325167) (lf 139650191573046) (lf 17114325167) (lf 17114325167)) (node (lf 123709823844512) (lf 137998642053140) (lf 123709823844512) (lf 123709823844512)) (node (lf 3178789) (lf 6125039689778361270292) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3260721) (lf 6789194534027151147028) (lf 1138821)) (node (lf 774711505958748292) (lf 8926298196) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 918844288368394372) (lf 138550948364346) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407143297191) (lf 1130522263792844822) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11476787339) (lf 3391835) (lf 7305703371390492999706) (lf 11476787339)) (node (lf 90671650296583557193433100) (lf 688156) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827939109294114947140) (lf 126458467762266) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584210991) (lf 1022418282294476848) (lf 7584210991) (lf 7584210991))) (node (node (lf 29139004465171) (lf 100064618266652) (lf 7305757420083579682852) (lf 29139004465171)) (node (lf 3557187619) (lf 102266124582956) (lf 3557187619) (lf 3557187619)) (node (lf 14564384967) (lf 123152013983828) (lf 14564384967) (lf 14564384967)) (node (lf 8523800663) (lf 138004279394384) (lf 8523800663) (lf 8523800663))) (node (node (lf 51131384569883) (lf 1035927978913873974) (lf 51131384569883) (lf 51131384569883)) (node (lf 105016045559987) (lf 16643981364) (lf 105016045559987) (lf 105016045559987)) (node (lf 123709890977997) (lf 137998105182220) (lf 123709890977997) (lf 123709890977997)) (node (lf 3482023) (lf 7305793435686459179020) (lf 3482023) (lf 3482023)))) (node (node (node (lf 172037) (lf 3440955) (lf 7969840197942238478356) (lf 172037)) (node (lf 6715398561535624495238) (lf 1035947769988956250) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8486430125394151096454) (lf 9298140900131284402234) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803303) (lf 1044959918455324698) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 918813498284261508) (lf 3309929) (lf 1044919782925271066) (lf 918813498284261508)) (node (lf 846771849111306380) (lf 1035940071326973980) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 43435743043599) (lf 131956831289446) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040714415) (lf 1130512370469748792) (lf 16040714415) (lf 16040714415))) (node (node (lf 12282175639) (lf 9060515868) (lf 8117396151526836600880) (lf 12282175639)) (node (lf 93091568025198314593337364) (lf 9371909854331165917228) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103972048137830297449857048) (lf 9298167937122211463254) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16711876792) (lf 7010429357724455305228) (lf 16711876792) (lf 16711876792))) (node (node (lf 10805797007) (lf 14362402902) (lf 10805797007) (lf 10805797007)) (node (lf 68723570860077) (lf 123152013983796) (lf 68723570860077) (lf 68723570860077)) (node (lf 17114603727) (lf 1022424877082640398) (lf 17114603727) (lf 17114603727)) (node (lf 3260687) (lf 7010501416418004992014) (lf 3260687) (lf 3260687)))) (node (node (node (lf 335889) (lf 3375437) (lf 6493947550754970746902) (lf 335889)) (node (lf 11342766245) (lf 1144040758250029158) (lf 11342766245) (lf 11342766245)) (node (lf 14564270279) (lf 136353133035596) (lf 14564270279) (lf 14564270279)) (node (lf 892971) (lf 137999447359520) (lf 892971) (lf 892971))) (node (node (lf 5435957263) (lf 3252619) (lf 7010591498306157215776) (lf 5435957263)) (node (lf 97318524477583) (lf 131948912214044) (lf 97318524477583) (lf 97318524477583)) (node (lf 101553901350691461164236816) (lf 1144026463994544204) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 958563) (lf 1130522266342981692) (lf 958563) (lf 958563))) (node (node (lf 5972959257) (lf 94566926286892) (lf 8560280138883256778800) (lf 5972959257)) (node (lf 105015642841255) (lf 131953073193006) (lf 105015642841255) (lf 105015642841255)) (node (lf 12765696388745191309338) (lf 1080987063388242016) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 8389369917) (lf 7969687071156861091852) (lf 8389369917) (lf 8389369917))) (node (node (lf 1237135) (lf 16107233392) (lf 1237135) (lf 1237135)) (node (lf 69823216672815) (lf 102266795671606) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332555800609) (lf 1022407285298987028) (lf 53332555800609) (lf 53332555800609)) (node (lf 3375389) (lf 5903651739295679725588) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1646737) (lf 3424597) (lf 1044917583902015510) (lf 1646737)) (node (lf 3959808043) (lf 837769590141796380) (lf 3959808043) (lf 3959808043)) (node (lf 13893198019) (lf 819284) (lf 13893198019) (lf 13893198019)) (node (lf 1663147) (lf 1022438072698765348) (lf 1663147) (lf 1663147))) (node (node (lf 1812111379) (lf 3473791) (lf 990879885126402080) (lf 1812111379)) (node (lf 11216124826914660876304) (lf 131948912345116) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 51133264076821) (lf 8855446074954330406990) (lf 51133264076821) (lf 51133264076821)) (node (lf 137454121795762) (lf 1022438074846249028) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 10404368996933625331722) (lf 112159112134708) (lf 1044956066809086032) (lf 10404368996933625331722)) (node (lf 101717040758936) (lf 1135007169977434164) (lf 101717040758936) (lf 101717040758936)) (node (lf 51133398294605) (lf 1130481581190922252) (lf 51133398294605) (lf 51133398294605)) (node (lf 8523751521) (lf 6789194529629104635916) (lf 8523751521) (lf 8523751521))) (node (node (lf 2617548835) (lf 1008918475777507404) (lf 2617548835) (lf 2617548835)) (node (lf 5570601027) (lf 9371909859828724056118) (lf 5570601027) (lf 5570601027)) (node (lf 1892579) (lf 1022438071625023508) (lf 1892579) (lf 1892579)) (node (lf 3162407) (lf 7010483405318030360596) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138823) (lf 3473717) (lf 7305703368091958116372) (lf 1138823)) (node (lf 94569275629700) (lf 131950455947348) (lf 94569275629700) (lf 94569275629700)) (node (lf 1630279) (lf 9150503897146556252218) (lf 1630279) (lf 1630279)) (node (lf 1071983720075411622) (lf 1130491477735243802) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1155085) (lf 3539291) (lf 7010591495007622332442) (lf 1155085)) (node (lf 90673421238059478307602444) (lf 819228) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121509793849485) (lf 139652607492186) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523735119) (lf 1130506872374657072) (lf 8523735119) (lf 8523735119))) (node (node (lf 83418980732527781374738436) (lf 112159112134684) (lf 6936768496512700645414) (lf 83418980732527781374738436)) (node (lf 12282388643) (lf 113261241024556) (lf 12282388643) (lf 12282388643)) (node (lf 14430036119) (lf 1144037459110920276) (lf 14430036119) (lf 14430036119)) (node (lf 7986667575) (lf 5903597691702104670220) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537319477261) (lf 12483338298) (lf 33537319477261) (lf 33537319477261)) (node (lf 103916399648923) (lf 1008918473160097844) (lf 103916399648923) (lf 103916399648923)) (node (lf 123160135155916) (lf 1044959917515800588) (lf 123160135155916) (lf 123160135155916)) (node (lf 3211529) (lf 6493920524759159963662) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1220741) (lf 3162431) (lf 8117423157731438084116) (lf 1220741)) (node (lf 8486322024707295297670) (lf 1144034161046044762) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 9298167921729048674362) (lf 1646665) (lf 1646665)) (node (lf 136904835915945) (lf 1130494776672829472) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9961448974183116652550) (lf 3457387) (lf 6936714450018637217824) (lf 9961448974183116652550)) (node (lf 26941189316623) (lf 1144026463994478620) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893165199) (lf 136355548954736) (lf 13893165199) (lf 13893165199)) (node (lf 7584161873) (lf 1022435875017654328) (lf 7584161873) (lf 7584161873))) (node (node (lf 118209782145171) (lf 136348502523932) (lf 846773492338098224) (lf 118209782145171)) (node (lf 34638441930791) (lf 100067235512366) (lf 34638441930791) (lf 34638441930791)) (node (lf 136904298930377) (lf 9298194958719975735382) (lf 136904298930377) (lf 136904298930377)) (node (lf 2056315) (lf 8117234002149041668108) (lf 2056315) (lf 2056315))) (node (node (lf 12819112087) (lf 15033475168) (lf 12819112087) (lf 12819112087)) (node (lf 68723570810909) (lf 1144037459110920244) (lf 68723570810909) (lf 68723570810909)) (node (lf 17114554583) (lf 124804099866638) (lf 17114554583) (lf 17114554583)) (node (lf 3227925) (lf 6936768483318561112078) (lf 3227925) (lf 3227925)))) (node (node (node (lf 79791760605869320014184452) (lf 3539277) (lf 720658409120333846) (lf 79791760605869320014184452)) (node (lf 11879653541) (lf 1080958476085461020) (lf 11879653541) (lf 11879653541)) (node (lf 15638143177) (lf 117661569302606) (lf 15638143177) (lf 15638143177)) (node (lf 811083) (lf 1044959918857977888) (lf 811083) (lf 811083))) (node (node (lf 3288604689) (lf 3219847) (lf 846764696245076000) (lf 3288604689)) (node (lf 105015105872015) (lf 1080981565829988380) (lf 105015105872015) (lf 105015105872015)) (node (lf 5704933443) (lf 9371927886321861476428) (lf 5704933443) (lf 5704933443)) (node (lf 974931) (lf 1022424880303865918) (lf 974931) (lf 974931))) (node (node (lf 14563877015) (lf 918829990421299246) (lf 8117540271112959230008) (lf 14563877015)) (node (lf 855785096552431766) (lf 8265069182209072152622) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14832853195) (lf 9298194964217533874272) (lf 14832853195) (lf 14832853195)) (node (lf 139104999932092) (lf 6789122472035066576908) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 1318945) (lf 16912523388) (lf 1318945) (lf 1318945)) (node (lf 12819325111) (lf 12214501430) (lf 12819325111) (lf 12819325111)) (node (lf 6510288977) (lf 828743701940862996) (lf 6510288977) (lf 6510288977)) (node (lf 3522845) (lf 6936669407425293664276) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7379454317793767374980) (lf 3359063) (lf 6936696432321592819738) (lf 7379454317793767374980)) (node (lf 12550774955) (lf 963870381587218460) (lf 12550774955) (lf 12550774955)) (node (lf 14698504331) (lf 16912449620) (lf 14698504331) (lf 14698504331)) (node (lf 7584194637) (lf 1022420480646676518) (lf 7584194637) (lf 7584194637))) (node (node (lf 5570224147) (lf 3244417) (lf 6789149506826970382372) (lf 5570224147)) (node (lf 132503030849681) (lf 1117019159478976540) (lf 132503030849681) (lf 132503030849681)) (node (lf 102762974726248130400632852) (lf 9372062995410194464846) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121131061) (lf 124807857963078) (lf 8121131061) (lf 8121131061))) (node (node (lf 14698111115) (lf 123154228576308) (lf 14698111115) (lf 14698111115)) (node (lf 1116994424628641944) (lf 1080966172666970164) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 51133398229021) (lf 1022401787203895308) (lf 51133398229021) (lf 51133398229021)) (node (lf 8121098337) (lf 792710505600253964) (lf 8121098337) (lf 8121098337))) (node (node (lf 11476983971) (lf 1080976069815566412) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 9150620988537844842550) (lf 13624729795) (lf 13624729795)) (node (lf 59930162274341) (lf 1130491477466808342) (lf 59930162274341) (lf 59930162274341)) (node (lf 3309863) (lf 8117288049742616723476) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p33969 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bbc1e783d306b22fb25a0c6ef0ce619a426080e900fe05a40af835d03b6032c93c83d307aa2d0293ccee30bca3932511c04f009a014402989a714aa0d7426086990e2a266c50583d308d21d9c47988e5112e49e4511495d93c201fa42cc74b13d21c5434c874f13421cfc4ae83d504ee25d41d9831510b20e32742c74b13d21d3c4d0895d07aa0fc44c682291d0927169378669252a271413286430d9949be33492158c821b2a4e2d26f251e4a5c659874f250a4a6439986371dae3b4c22785df05da1d343a5873f0e9e271c65a8c95181e27244e29283195a033c18180ef05fe1a6438a8b291c922d4c138815707aa485490081ef0446493a942d2850606303c1db8b28a52b4a54947873719664a663a6874b192a4a4c63b85790bce3b6a94bc6690da14a5694a874f181d4a5665983b9153d4a260b58734a4df4a3c3a586690da21b2c659929502ce05ac94985ef0ada4a5c17e83750c6e1d2c39f874f172232d46078cad251249bc38283b30d321c543cb529786ea1d2c3a783f125123b245c883b3181d4a5639b85410e964a4e65a877119414a4643984fe948b290c522807e8f2f1d643cb8766a51f1d3c1e452878e961d3c1f89286a51b017c109928b8fe21e7a944c74b0e9e303c65a83d317c94a1e11e8e84904b46344125285938e4a0e4e5807ea50301448d9823906ea006c8e747a380be1e8c447527f8f42235c436527d8cd21b2a33ac6750cd2473c03f927b809a0baa93cc4dd0ade154a93bd23524a149d647b925f24b149ce0b5807e913b1c5c2718555113a228c41d88f9072219743b352718d421c5c90a526f99661a2c594526d85fa49ae35582e6a4d30e44932855aa4cf0c94191923087cb1d2c35a83e4a4cb20f4422889ea4c71d2c356876a9107236c44151b18e8e05cc2bf91b0a4c3211441e525f919622ca90cc665243220e2909c74707a6484a219c4330c3149768ce88e0a4b701f4187475d8e9e1d72430c8f110c1487e2fa921ea4b3108c30651998b161a340539198a4af09941c05255814e102c24d5253a07e066c874523388ba01fa8c0c74f22fe0ea48c08323064a48ca928c4e30aa51f4e46e87d2a49f1f9c926c7a300bd45fe3a7867705120a2c8bf524b91ae20b2418c8a1106114462718510a493185432552478d561b42471c8bf0cc91e4e3c988e2a48b0c744055243850a19e2920d2310cf148fe4788894a47b1aa436552178e9e0c7490b45478a4a14422a1c74f063a0f7c1d2430b8a8601ec2a34307861601d4183447b82820d8223bc47b08ee00c2308c5f50c2148ee23791d687cb0f943b543eb87d61daa91cc5f70bf608e23cdc79b1172199291bc66511c223c445c480790ba228c40347998f32227291ac8e5112d48ce23f847d006148c623a8471006148be2628498a337466c44b522d87860ac2915d22311e948a62fc85fb0061216e465885aa44f1a042628465014e1262912c4dd0aee154a902c0cb050a0f8c1734835850a0b9a405c14106b51e5e90288ee896f17d441a88390f261e5c40588af117e0b3430884b70cc9488e46d88b0a44309dc165437b86f6199290fc4230c21221645988cb11094876076830ca4031d9c90082caa437199444d9219919622fa90bc3df074548563a2827707aa05cc8cbd1970ecd484e18d838ca42309dc18d8394a41f136c287520d8aa6482e24c889511e2215a904c16b0701481e44a920591e22382901c8cb1019480640688cb11ed47fe11b86b1047547f602882370d6246da8fdc36f00be20bc3d1c8c50f4547e619086f7021a0d6a8fbc3fb086d47d6020825703f6086a8f9c35306ed47c607781f4a3df014412c82d5046d02d601e82ad016947b63de91eb91be1f8a8f4c0d903c9041608381050ded479e03d806504720bf432451e58d5602d404982870cf1478e28a86f6a3bf477c879844321e94786088856509e1477e222844f21e1477601f816300fd185e2fb86170cf1476e02983ff08de10d28ecc25904ae0ac2875d0eb0886110487650eba1e2112487551d78e9e09fc33c51d58d5e474e23786788003003400084f908194746122824b2171471e02891c6a39f014412d807e824b040c09251cd8206058c09251cb84f647262398678a38f08ec0178438a38b147437b51c380a6116403f50f98d821b1487c51c1855a0c3a8dfc5f70e961bda8dec2af237146ee15891b9807a02d23f8c8df0fe146de12b805103f608ea8dac2d52367014412c823c909f237442746d98e8220cc41d879b0f32238444e85550aae1b6432a8758a3630e4c8d7c6e70ab11e5610783bb0f2946b63a4875ca35746a43ac88e10f3620cc466838d0cc21ba28d4c6510cae1ba41c691a791a2236c41b51a5820204a242cd18f0ecd1e562c8840b0e0e029c2f98605114e1e544018859053a198c24d51a380e615128d0c4db0a4a143a8cfc17b02fe00c28cec8f11065466e3c988f2a333130c2328498853b1a3414e5197a31e0e428cac7cb11ae1ed28c9c74d08e615aa3afc7490ebd464622d8732a31f23cc8c6c8e510690a76053829ca3170c541c651898cca23cc1bdc8e511750de61bd807906f1461e18d8392a30b1d1426e85790aa5460e47888eea30315ac37a83a8a2ff15ac27684ef006145f62fb86b1046a187a8bdc3ff087945e623284230971191e0398079061d1916322807d0c8d) (ReplayFast.packedGroup 6 0x222425ac8dd0f8d0e2639b87a90966110c44b874f0d761c842f280e1129a0c0c07680e9096a108c1c483cb1b69253639b804b0e9e1aec390807f23ba05140ae894d1c2e37146fa80f503b63ba40f687e10fd2237445087c7120634ac097878508460f4c608494d8e6e01fc0ae81450e9e1c8494d85350846142c1c483c91c111ea644b804b0e423c3c72b844502ae178c3d4807f23ba05746f78e13111b142c29a888911ba1f1c69547a982ae1114067830301da03a46cb8dc1006a020c46781e70fc61f9446f88d70f52223405585370906102c20e8ef0919f1d3c0cf83cb1da522ee937927d0c8619a436889c50432216444b81ef1cad12d622184b31b8a36a46bb85df02ae14d444688d710da135c241848f083a36e2258c6370c861d3439f874f0e624a5425a85390a7a01fc07482ff117612cc25884af1b5217946068c7516a2324c8c28277243522ee3a68e571df2168478944b5a52a12b43a6874b096a3aec72b81550b9e4a5472b86730ba2150403f80cf01da03a46cb8dc1006a020c2f38f13094e07b40d0841d0fc63bc446f84950f5202aa25ad295095a1d343a584b3096a36a407485cf1163150403f44b58bca12d46428423194512d625986730a8201fc07680e91aee179c6e484a70922312c2118c52870b12b44e2927d0432216433486d10c6e190c31085f324de1d343a586731e020e1429192951ca6179445892750a8201fc07680e91b2636f425a85e71e12129c2488c4b18a631342718884916314e46518cab192631d434d871508d24614306925f11350e16782926f24fa190c33486d1138a086442c8737112e394c0ab8f0101c2113c2ef86370c421c841c284f5a53614d21c2c74f070a0e2427a489782ce4a1227ad28f1d9d0e2660883b317250e167828f010e021a0c2f9873f0ce61a6c38d9259115a22bc45888f111ca236c45288e1112e22ec46788f50c06180420284f50eb20e14707815d00fe0c0c07684a51b26123c1498b1c870b1d343a5873f0e9e1424374838908d2327c60583850ecd0e2633285530712302a27ac4050ce615b424684f50946312242cc6690da21c0434186370c4217cc39f86ed0ce6013c0268053098221641d6894d0e6214844d689cf0d3626dc2118f011e0a1c6c92c88ad11e2229447086010eb210142b6848d09ea128c4f743478d361c7492c88af068e263e47288cf0dd12536339804d0cd2014c2608051009e1d343a586ef0e6e0d744a6898f1c26369470784b31359263e339804d0cd2014c26089ad131e0144026899106863a3c2598dac93233aec2598db0931f014c0288eb706863a2a4a6c523133a264c4cb898f0d32265429c899109c6108c44248598ce6013433480530982014402786370dde21641ae894d1da63ab46da8e811d9e38241a18a078966263a4a6c04f0dde01441ae8a07076e273c4a682fd1d09281e3a789a090b318dc3a78731140e26841db89cf10b20bf44a64a078dda013c02985210ce6013433484c11da63b5c6da8ecf1c1212cc2858a06a54f4a9c58b83b3161d4a9e1db83bd16f14a960f388b391661f2a951c2bd167d4a86943811f253f222c3dec8df0f794a762058c4ea537223446b8b1b8fca07b2588cb1107662c6a943c44b0a6d4a0e51e879ea4f31f940f751eb8ae647aa93ac74d0e96173a3dcc2f5017e206445087b8932b26543b8899ca40334342c78cdaa3d715f42bc8cce9a5703d40984cf19a8a33c42118d2a9df31774649857918e9086633482190da139ce7398ec99d92338c2bb8d1c9d9315bc2b88cd49ce7352466e85831a2539b68f587a89cd333241ea8b5a904f236c4134e518e12379e46d88d10dd12dde46b888c934f1f844aec8dd0f6122ce46b87e4843349f431b86430c422714937874f04321cdc4d3895d00ca01cc0b1815d06ea2ddc45982fd250e32ec5ad822917d922ce3a78b77060a087c4598cba96ef305c1e98bec91671d3c1e38b7705b217cc39f86ed0ce619a45058a551166323a5bbce6d1bce3b241988b9894171c5434c8a0b0a41295638a86990982282e20f876724561832459c7150d321d9c47b88cb11664964636495d8c86282c4ae4a23a4be20e2505c74f0606087c60b874f078e2cc45cc83af041e39a24d3c74b1991221638d850f110a183210cc74b199249f439886370c8618844e285f324de1d3410c85410a72323c4d38a231939269e38b873f0ce619a43a7804d00a2014c4d38a552506130434c876724ea282a511c67300fe03b42f384a7083a288a435c86b147b237c3d44a2398fe316420585771df108663a6874f1446352461b8a3d0431288e654927d0c6e1d3c33486730dde1cfc3988a23182e086693e926f0c864a5439886ef043249e41e983d516ee057c1ad8bec96ef01fc17f8b5a843349bc93e86430432088417686370e9a1d2c39f86730cd20f3c16a8239005e2ddc29e851700fe03a42608c6d16b632ec34f82770e2a48025bbc5cf08722d060ed84c08433190c94a87310c6e1d343a586ef0e9e1c849419279252e173c5a084bf03b210e41ae802f07f64a640a2816507e20bf410c83c716ee17947228da91bfe38fc6ea8e51048e011406b8343006e11248fd4b778dde0d747698ebb1c263a3c7398def06620d0c5bb529980fe0bfc1f852978a7a01fc2a282ff07e205041ae529582d24a16077807ea507)) (q (ReplayFast.packedGroup 6 0x1e5e48c879711a300f4021856d0b2a12ac4d4480d8f0a3d840c6907e8f0b06140cc8f4e891312244e6866906a21cd2244c3cf13be1a0c2f987050e8200f4021848907be267c4ad83b304ee0c541c6869d0e7f20cc41c88f11196229447088bf0c0218263ac86650ada121c23184a91351154627c92a089131e1417683cf13be1a0c2f987050e8200f40218489133e256c1d98277062a0e3434e8833107220dc47888cb11b6238440688bf11a21d6416586650ada182423184a90dd226a42a8858908ca26e44df85ab135512262fe803d008209fc15b839b1232122408d89ae891300fc021873f1ff2061c7f144858d0a1c242f9874704ee0c541c68833107223c446588a5117e18043328489090a36526c1c3270ded35de3a3827707a20e3252ac5ed23e1282e18e827f06c206d41d549ef866a22a4465881e939f0c741ee89c5879a0e8a4dbc03d00820bf413d82b2935b0a644cbc8a711b6200a4c9c66d0da122ee90188389173469c374488d841e399a444c2431d292166941805e815f017c94180ae905b01ac03783048f631a9c3b54785807a0104366866d05651cfe01f803d00863d042fe8f388ceb010402190ff225617f489346698d4a186a269c5390e65105e38b920e87170c741ac4385919622a210cc219007a010c93e86370c42271433984a513be1c0434185f30e9a1d2c39f874f137227944cf89cd13521a64233857d135e102c26e8601114a229c47888db112a22e447385590cca0e2c3ac4219a4de49f432186690da2271410c88590962134c72b83850e02105c39b867500fe0c0c3c2467580e614f42a081650cea0bf43c246759baa3914182874b0e9e19d43b88c1917360ecc1978e49055238ea33ac74d0e961cfc3a78c851956324c6068c7516a22e3c38b84e30af20f541d983152355105e31b86430e961d3c35d87311cb6177c20b807f02ba0dd46ff878505fa0fc433a8e4c8f0b1d3c95383c71c9119d63a5874f250238fc1a48bef167e0f545eb4417819e03b407484171b0636a4434808309ab01144c944d3870a271493e821910b219a436885f324de134c44484d502aa1cc429186370c421d343a5873f0ce619a433a87710bba32f464f8c6f0b92324438d84e30f0a130420f88850a1e196c93b88808f0b1d2c37781db03ae3b8c1ad8e1306822fba33ac6430e9619d4074878500fe150465546758c6e190c310874b0e7e19cc334874f1b82034c0f687e111ba1ec44168045018a3c0415d86750b722232416cdc10ce619a4025841f0982318c2a0807f01da265c6cb47858e9e03a403f854118c6303406581db16a20f5477144d581c2179493789c50be649f410c87010cd21b4442c838509a622240aa86830c6e188435d872103da1f943f387e911ae2314450882d10de240c26a878500ba110c224836f0c021c6445288f1115a1f1c65185b918cd1f1e34c860c89a70e14937927d0c8619a436889c50432216431b86bb0e6e1f1c26980cf01da03a445d841710d221bc46e88c50f621f9c4678d9b1b8a01144cbc0830181233e0ab81ec917719a4368926f138a49f43218637043221641c287370f8e134c07480ed0606033c7878d971b82055c4678045010622ec3f0899391ba1ec406047c78bca178c78744d380fe0dd40ae814523ba1aec39084d31e1e37bc70980f51326034c6e08997135a3b8c3e381e8935b1d2c3a782d907e1265e3a7819b07923b4a3e3c0470e9e1f843f488dd11421f1c4818131025e1e1428583d31e0212fc602499382ba384c0238375028a264c77181ed0fc223743e38131025e141428583491e02471c74744d380fe051435d80e1132e105e26a84d3089e110c22484831e0a3bd41fd8416932f07b443788c50fcd264e1ba815d028a1d2c3a783f105b20aec17e81ed078e4a9c3f08e091b6a237402387b101891e8646b87a100bd264626a8897a4fe017a444c6370c8618843988ebb0bca222403f80e905fe1d2c39f86730cd21d3c44685b90e9a317463085790bce3b0a446cb5118c632ac6518c0d07aa2952444cebb0bca148c3a5873f0ce619a43a7853d0a8222245a88c631956328c60683d51d62076c52a48899d7617943a6874b0ce619a46428c631956324c65184e30d322214065841f09811ea602f928b04211bb645388db11cd0e260ae807e870b12b4937927d0cd21b444e2821910b20e141c486758c6e47dc77886430962395c21d8505086e00bc014874b0dde1d3c390867505aa3a3c02486ed0e6e3c3c0ab85e3089614d444488dd0f8e1ea494c813902c6384c6958dee8f530cf41a981351c251bb632187310a724a5a16ac2d5047119d672b85050e4219d46e080d309ea145c78744f582ae178c22584f48ceb3b8c37780e9019a01fc16b853d02723a3c1b08f0f1c260d242f185b517c50e2693789c50be649f410c86690da221641c28643095a18dc21d8437005200b41c485e50c42145c28f85b50e6e1d2c39f86ed0e9e32ac6518c0d14160f4c1e783d517c62d441ba82ff0ce912c694a88970e6d0e261c485170e6d0e26282874d0e9e1c8439888971cb6177c227851f1bfe011c0a68535111223743e3813101f6060c70f4385938a49f410c88590cd21b4434186370c8617cc9378721070a012c2588737112e1ea422184b30712396c6d485df01d201fc8ee81d7028a37544468dfe929b) (ReplayFast.packedGroup 6 0xf405d4127807e049a095c03f025518762fb861c8c3717dc30d46198bee186210bc041042d087e020821e9d0b010410d421d8082087220ac0430829106e021841a8833010c20c441d808610721d1c74f07450e963a783a4874f1d3c1d343a98e9e0ea23adc7490eb530de3a08c369aa71d046a94e8180a248e23c4c7890029396e22189909caf1b0436291329ca733045ad82ef166139367a18fcb031a415270fc6f70226387a724c67105160a24722c6f71c7f13a427580309c7738ec86f85df21c138ee2f285e322c5387e3388e1e8aa3054c01d85509c3f19bc04e92289c2f447c89a834320d5384e01680250901383e2008481004a13c2704c6990c1d37fe026805105c919a62fb82350cd130de3a28747186d37d6343820f053137be18e83df08f5354e3a287431aa510ce35485f70c6e10ca6eac69d0e2a1d9a6e4c5fb0ce2086c1594dc58606185a6e0c7150e2e34fa6cdc3751b3536f645885ee9b733e5481f819921d133560b481f4916314fc45849c5938a2af466a857b19b936d60c281991eb136c60af815d0e6d36b629e85209b531ccc39a816b06ed36964e7802b021208e41b04d9b86e601fa6cbccbb0846323a6c9cf631fee069c8744a0b837617ba4e7c04f00a20d824e2c9c50b2215fc68949c595b215dc575413786ea04dc1ad49b58d524852477c5f50d3a1c74114860e91a305448fd48a98be6229440d8603066a1884419c3630e6920162fb866880c325c403089b70d56277c3a0803f007a010438289c712921a0c1de820f100a0f1c4cf90051ee20c5413888a911e220cc1c9818d123122a62f988a51002180c14c8621112b0bb4366480580c226dc10c89df12920ef44e3820f050a20144c5806d00de0ddc44a83cd008244441d3911506820734832489587c60182402c285136e273a245c8cb100905d601e8043095501864b8806102ea277c10c87050e82271c4ad899f0d060ecc44a875911c223c441988bf079e0f5424548958cde00f4021856d095226a42c789ae8f2f11a48c2406192e205d42fb89cd12b60184037923900da00fc020879713160ddc1148e7d1bb20cbc7304797938e05d44ef821907be19c437983ab02da23bc380868300c201bc91c8741123223443ac88e111e211ec0c08895136a219c4dc44b7831a38720bac17512e1121e83d8ff1031a3d720bac9df00da00fc030801b008201bc243823706ee19a425b88a902ea256c4c589cd07ae08a40e3879691df00f402083ad077a252413f82b691531d84036806f06ee018400d8237007e01041f8895b133e262c4e683d504521e5a0bac06d00de0ddc030801b046e00fc02089c712b6262c4e683d7045205d43cbd12520220cbc88141759316256c4e682290d060e0c030806f003608dc382806b007e00f40208797060a25241de820f21fa400485c8f6d22021dc406f814f03320e6c0f7908b0fc2021407b87d302e91e5e1eb87190d421d0401e804104fe0adc1d68796896f0184037801b090e08dc33489df043222a44f287410f620f3c2e689c712b6267c4c589cd13561a0c1d98277117e1a7438e8229096d22fe13b918a915308644f283e70f611cee83c8f5b031a3fba334c6370cd1121e45f8487138e277c34187050e82256c4cf83d5076609dc18a838d106623c4470875911a22462243c48700d601bc10c88a9060a18244e3806f00c2006c11c806b060a0c744a4820f0e760f3c1b081b5079a150a45fc219090e27940e387b0915b0a8433c48a980c2006c03783df141608e4453c6370d4a1b2a243c487138d200e304822105da0b2a243c9df00d601bc10c8487060a182440183c7007e00f40208949077a083c85f8f71200a066448c480380d601bc18286830be61c1418e848913ca25241de820f12b62734350826d0e2a1cec1e789c50cda1b343108603114a229c47888db115a200c30782bd05311cee4ad806f00c2006c11c806b002e01041ef910722060afc7db80cd0c2f1aa436846098c6e15a635286cc89130f843d8448793be086424384890ad218244ad83d5133d182634185f30e0a1d0401e804312b6267c35083b304ee0c541c68833107223c446588a511c222fc30486048ad3086424583ed13c9122634185f30e0a1d0401e806100360104037831d04fe0adc1d68489075605b448c8181137216043ac88e911ce238446588db11e222a440e88950c06219c31089b508f6202c11c83630d4a186430b833508c646ba245c7b113c912261d686830be61c143a083cf07c227943b8895b123226fc35088d10eb223a447388e11196236c47888a9103a23bc30187670dc21c5c19a89b506c614e4310873a890f277c34185f30e0a1d0401e8043043212243d889e512b61a842b4899f076609dc18a83d5071a20cc41c88f11196238445f87590cca15b423184a91352122c2438f908ad31a0c3a0803d00820c7413f83ab07460acc0b683ad1232364c36491d711a2118c3ac88e10dee23c426c8569112a15644dc4d93863a0e8c1d683ab02da1a0c3a08061003601bc0c089b90b021d6447088f1112a219c4da847b04721a9430c861708c6155a433c4e30aa91cfe46588668913122431b89cd091218841e789df0d0617cc3828741007a010c4ad869d1b26267c1d98277062a1cfc1c64d9392b61a741e786830e8200f4020827f07c20adc4f283ad0e2a))) (q (q (ReplayFast.packedGroup 6 0x149408d84db09fd4b4e07580baa5a31ef43e452cf8d421d9a93bc11b066d237e261919911be218442b45478a4a136c2a3870b023649da966c24f24994b2e1e090058e06401295bc31d07c24adc95c52c98d0a1812963c3dd050a0eaa962c46709354b0e08d8500a58348fc3eb52bf9c920e8a95ec3c323594aee11a8360a5730f843b552b78cda0eaa95ac31d0ded471e29191c6a5671dc465252b180e6049a957c20f0e12180a956c66307294aae1d988be87d71ad41f552a98e1e379a950c27b05694a6613d82e6a52f09ec33c4335841e0cd2945c4dd0aa918162058604a50b11a435184bca5070e7c37b52818ef632fa23bc4770cf1492e40a924b06e131161dc8173188949fe1eb88daa4fb197c2a952598e0a1a2c92c527789fe21d643a8880a4eb0234018526f82e62272899c705226549b6189870524a149a63449010a4b30ef43ac52518bea1c746f34e5b8d46396a665c46908ce332a927c7ed11c148e692781e4a45b1e843da522580fa01e42a6454789b6151a908c6612229341e27184dd1a0d483618d838e988b1b641c74bd181d612925bfcb7f17a20ec46224b7f877e0ee45bf520584b608f2895c4db225547fe039854ca3fb0c541c951fb8d6e19e28fbc4db09f947ce04891b8a3cf05b41d551e58e16379a8f0c3850c01473639986190a46107c28751c78c421cca8e0c7990aa946c60fe8216a35f046c1df85010eb221ec47551ab87f610d28d4c6850a4a1c1c26d8583081613f424b91a790b621e28d2c8870dd1465e37d84e30a5244428c5c59d0eb5461e356845708be18628bdc25d046d45e61d691aca2c7080411b5133877e1d62421c40d1086017a895c5290a1d449e22b84590e65449637d8600a22b1e64374511188163c22883c7352207117c39b510184d2192287fc26506ed43f62878883113143a640c879ea17f058c09350b9850a0e8a845d0110aad22a610788a8a0f317942ef90f2a0cb041409350558f3e206417a4f018d0a3c02784c5771e12232a81fc8f3246a232a808d2070eb140163458758a00312d43c848d58ae2119c46a4ff98c023fbe27e8fb790f622aa7cac59f0eb53e462cd875a9ee3130c46f4f6d8e7e226a7adc4e30afa119c2a94f4184ce1922789c4dd1e1f11a42a94f0989fa3c16426889885ef1e7c40c82f69e03102c3004ef98d061d6277ac27707293bc626d886590ca220c2874e5b84da230a704c3fb08711e263c487909197119c46548a98e1222a21a3c5f5068d37560258e5a8f7303543dc40af806a02ba6dac74724d136963a2920c8437098410d4d2b8e8246aa482c3211b4922162fa88849207119c8d8489d8e8e2272478c07923cd239601e91e48ca7194c8d448e38e36496246fc69b22f123762fa8e0891b71d0c6ea44898e9612221f5c74b07d523660ce8db48f0b066c3c248bf8e8e22fa46bc0471a551f1e2fa87c685ab014416a48678e86219a46ac74524a1234e0ae91f2919b0f4490848cb8e8a4892000c44b0001231628a91e0914703b48e043918e8e0e42300c5f30c01047601b811c8c1b17d430642138072084a10ac0390429084601c8210881f00ec207440d80761032208c03b082102b601a80ac815300d405440ab806a02aa099c047026504c60238130826b011c09a412f808e04ba090c037024102fe02280be8187011406140c1808a0302062c045018908b6024822c845701241154123806e048a209c03b0825047e01b811e90ff1d1c8c344278096109a214c04b0851109602584248857012c215460f8bea183a3ecc8e50fb121d647288748fdb23c43f6486f91e221fa3c7c8c50f1d212e462884a8ffb23143fe47f3918a1fca3d6c8c50f59205e46288168f6f23143db4853918a21ba422c8c510a51e3646b878c8ff7235c3fd47cb91ae1f2a3dfc8d70f7d07e642281f8904721144114809908a20223efc8450fbd221e451888690f7228c43d485d914621723eec8a30fb9230e46588e290ef236c46c481d91b62072426c8db10ed210e421884c9127210c4494871908621c245bc8431209215642188549143228445b48419142210240cc8a110311ffe45087fe8feb22843fa48c19142240a3c5c8df0f15212646f88488f1323743c4483f91ba20fa3fbc8dd0fed1ba646a86e8917b234c37447ed919a1ba2332c8c30cc91e9e46086648f4b22f433241f98fda07e202fc7a700bd1e7e3d2805e8f3b1e7c02f47918f3a017a00ac79100291e3e3c780148f1b1e3400a478b8f160052774c3d50d421d0c0b98277232d20f641e884511f61d9a1c6c74707190e563a38394871f1d1c1c743938e8e0e4a3acc7410eb11d9e3a187668aaf1d142ab455b8e8a156a2a9c7450aa515563a285548ab31d142ac46038be6180a302c5f30c091e5634687948f631d2c3d842198e920862771c27b24d93b5e12b91fc9da701448ff40b581da02d2767c05323ed3b0e13f922c9d771adc9024eb7807e4732092c03f02493ac604791bc846f014411b423980a208e211dc051047508fe028823e8873014c21c443d80a610f221bc053086d10d602984348877014c21d4ead80a645ea3b5c74b0ed508f6028823c87571d3c1d5456b8e9a15aa747c59b0ebd02e601e80b8816f00f405b42038bf6080a201c5f9080504a601f8128819b0134066461f8bee187a745c03f2349050e02781428177) (ReplayFast.packedGroup 6 0x173c0ec81d30a424b6c2cf8113148a00f415680b11bfe48a2522c9650eb61ee44fbc5f90b3e10644b3c66f0949259647185f70f7217e421b875b0b3625944b3867119ca0be44fac2610565259e33386710bee17ec74282b305aa0bf49a987351b52270c67d496591c61ee43338671007a0ab46ff86d112ca02dc04682e512ce4e5c03c873506ea36a24b3c7b900fe473c67249658cce19c42fb807501ca1924172873506a236a2471c5f70f7217e421b83cf062e1d6c3b083c3075a199c378874907e207640ed81d316820dcc47183750e66148488085cf0b3604ac9d186210bf63a1437886710de617dc1598303148a259c70f8a4712fe25945d189f492cf17dc524898112ce27dc5d1c6990909238e1e1876103b20fc45d188e296830f0c3b081d907e21bcc2fb85fb19ca2d025d1c6f30bee17ec03c816b168308e41ae48e383a607643dc83170eb60eb433786f10de617dc2fc812b022615142e0859f0832129496f80b1245229244998967146a1c5477447b9879e0c5c3ad856d0ec20eb433386f10de61d24034807100ee01ec03e9107224e234c1bb835119ea1ccc365853b02562d042e788e307d2076c0e9859b061a387c670809f016e1c5434c80810ece23dc479885b231a2e8c66c84231d1236ec77f8ea30092092415f86c30f712d06333866f168133d603d807d220e0ddc469912700ee0c5c3ad86670cde1bc431086410e6214845a088e38bf63a141e7856d0ec20eb433885f10b9e0fa42cd830d0566027c67087150d321d9c47b88f310b6497c8c68ba311c6336666c8d311a6a1a14232922e97472e8c45f8b5e99c317dc6aa8bb915de33d46998d5d16da338468c869f0e2e19ec13b84650236136c205930c82ff05fc0bd922899f717ec1a883731d0a33ec17d89bf1b3533ee333867105660b9401e80e51b3533c61308e8499cb1cd403c82670c862a745c78ca5025633946ee86c51bd9339608d8c7497f3390c71c832f1ba50c5e1e18c0c84eb4e5499d422785fa1b320fcc275044e082418b81f896d30f0c6068a9d194e38940b986670bee17ec2fc875b19e233943b583ed07de171c2e685cb17f208fc5b48d45087a08a47444ce599e217dc2fc8d5b1a9617042e2859b087a33948c88d1f08163bb2678c5f719e235846a585c10b8a34e42118cfa99e317dc2e385cd0b9633c2712cca70cce1bc437985f70bf617e43a48cab0ed607640ed83ed07de074c2e685cb1bf608fc21e8e231c5e4e847138e2502c605ac03d807900da019470f87330c924e8e15686d09c4b199c2fb8377273e099471b8e250c161b043668d5ca7430d0c5f1539f84d20dda9cece371e3a06740d08df91b3e4e6e0819399811e48a29cbc5f700f601e4324539580ea03bc0758dc8a727227c930838ea72311a42ab524988b249223d1c7a30a61492612e9248a71f212c447538d84b608ea4a5c9731296083c4e4538b83f6085a9c4c0ed23713ee67dc82c10592447a7dccfb9057a07447df4fb983a23ee29c3c32305120e8a9c2c61f22f618629aec6fb26b94e0e07684a4a70303bc66a537f881622aa10fc261043d4df60e983a8a6f718dc36552699eb615f4934517f8bea238a2b2c6f50aba15948bf83aaa6f31afc25c52798f4249e29bbc08f074d47562fb91d4a6eb1014300537384720d629b8c31d07454dbe46188bca6db0e1444d48ab8c02125c42ec85d1155464620e845d23214dae131821ea6d3117420e536786261fb29b2c73f09714d8e1b185230e6d4d86138838ca6bf07ec11b535d8c6218028b1c63f22c6187a9adc64300c201fa086c2c90455042e086810b0ded4d6623786b7252d4d5e27c80f502414d5633584a4a6a7187c3245351893e19e29a7c32305120ea29a6c11d06d620c43e1534b82c2049a9a4c4b5025d4d1e01a80dd0f214d160b380e72465048e07b8185023d004642487bd00ba016408f812300224d0e1068410a68321543e8481989f20fd420642f38f3e2064179533f8e660dfa99ec12f001e08aa3d9c0890f664bda99dc16703e94a3633584a68c5b00e4316862325191936398864c89ab022426a533981d6335299bc4470f414cd603e830ca667054c07a850b02654cc6087808f073e060a997d25f11794cb63628ca4a657043c37b532981ea047a993c1fd1d094c9600480a8a64703dc0c6811e8f671ecc05653218a3e10d298fc08f016d4c7625a88d6a6370fec20c53198106030405587b3947a1eca98bccab18b6162466453158eda1dd465453138ef63322988cc6b18c61dd463740c38106030a987c6f306b94c363a1876711ee23d4461884d0dae1402985c25f1d094c261308216a60f07dc11686070c9548ce0219232a60b113c2f080e113214c0e5cc8b31075e305a980c0cb07e14bfe27184db1a254bf618d8d2aa5f7035406990cea5f3058c1c052f78112030297ac0e101ae3eba8a5c44f0892452a979c037007600e480448a1889e3c5231ac79f114218d2978c35302ba0dfa977d2ef17aa1c2c69452ef8dfa1bfc5d751af8e0a46ba704c4551c114bb60fb8210a5d70aac10b52e99bf20cc473c52e7876a299a972d2e5075e0ec452d52e5962e0eec54352e385b203a418252e1877e296a96fc043007a129296ec77119814ad63a792b4a5b7059409552d984fe0e9a103c317040e0ce2963c31d258d4b5e3b88b04a5ab)) (q (ReplayFast.packedGroup 6 0xbe46a548f18cce17dc36586d10602117c32542f985f217dc2ebccb70c4a32ba17dc5f715fa189457b42f98bee18ac3188cac83c307842f085db1e31078678885d71e19046617c8cd91b1a0bec0f0811908be10264878d18823333643ad8d8d05f60be41e18d31023200f401f8919138e46442cd89a9135e102c6ff411982322a5c33881e11c0a0be43ad856d19b2363417d8d3113921cdc08c840904ce0acc3218aa304ba01e45338a9f0e120f0c54383150e8e24742fb8aa125b60eb44e5854515263e440588a9b24521374478896514f2494441b88991caf0e4c712c6630ab12596379896491e31bc4379816d027a044a204ca67153e1c241e18a87062a1d1c48e85f71542148c698866f0be2192403f853d152e2a6438d84db1bce1fb444c887309fa102c5498f9115363c4c54a8617055a129208cccd905f2363417d81e11a62272439b92db1c0a04642048b8911e22fe2702c5fb04c63a12478c5f7033223c432482631a8a0cbc2f28eb891e3199c2fd86430da23a141568d45065e362208cccd905f2363417d81e11a62272439b92db023210267128dd283c73c1427f41198eb6336417c8d8d05f6078469889c90e6e148c310856d02362e4438381191b6214f45c584db03c62e14342840b1ff1078e2fb8b930e364e5c1e18b790e8e1bcc2f885fb1f222e340b985551132220c6f3850f0636108c5ba8b8706ba23c430b411982362e444ba81190e6e19c403f85450482190c1318267172a0acc4e58b85016248a46ff840903c639044b9c6c51ca9078e2828973006e078c3cf924d027a20c43e6837111ae38126ffcd5b1c9d272e267840b1ddd272639889cb004201944ba891d024e272408d89b2939709a42fb91010e62366c03f91dd1b6227244e58a97121e38524e5c2690bf617dc11d8dff02362dd44e58e159c9e13e472c4dff84d217ec2fb823b0cce19c45ef8c79139638f46fe822906922d2c72582fd03b60b924e5c1850bc638547488e330692074c77349c99ba618b62f18df283c333646c682fb05f2199c2fb828d0e6a272c03e824104b609941308ce51a6237fc6a28d5b1a9617f44e48caf195a2a7c0f081e30c5a07dc72b8e7a9397336439992db1b1a0bec4e582f8a45f046c2058de8a323267c00c8017030626e40b98e1d1b9e06646bf512789c61552713c1731c6d272e6d485fb1d0a1ccc33386cb1396116c6ff8d451ab6352c2fe8b91153e31dc08d8e258bca37b24e5c7351a6237fc6a28d5b1a9617f44e589c71b3537fe71c8e551bfe393a6c6c6670bee17ec03b807500d64e547428d311b1a38e472a8e4f1b9219246ffce5f0bfa1afc6574dc986061b426c6c0771a620be46ad82f90eb617ec03a8e851a8a33642f285e31e1a4b6c6f68d8d030a06647188d950ac202cc2cf4d8d94ce2a7c19785fd1d721cc478a4d5b8bca3bba6a5c5e51e2935162f28e709a6317e420c4d199caa177c72c4cfb8bee17e428b843885e70afc17942fb95fe0bea487c5e30bca3c32486c90d121e01fa66cccd9154933d634e848499b30be41e185f719b2191465c8cb1182a32fc3118777198e338471b85c702e6326a66cc75b07863362672c30104d21b3266cc3ad0cce17dc65c8cb1172e30543848747062a33646728cc70ed633d441b85cb07da171c6468beb1936138c9284cf5879e22fc1f78b5899cb2e5c2fb8cb9075a1c5434c8ce5079e1d9c479918d117e2d6417e8a4899cb199c67286d1055a0bf45ac83d51c9638ac0c38d8c99cb276c33386f30bee09d49ca81f500f601e40ad81610c960d6c3668beb055a0f4c6c68e2b031a379266ccce119b2331a670c66703a61daa66cccd90ac2326a66cc5f719721c5460a8ee916b2074c0e88ee297470d0c6fe4b69807e4e6a5a0c6f30bee17ec1ad835d07d208e2581ce791bf20cbc7624aff80d601b40fa4af98bee2be4581862315fd2c6e0b1812a95df17dc56b8ad50c462b4a523cbf914d5238e2fb806900ce192217ccca705f22da23dccaef0c462bc213ac27502ce01ac0fa43179e3a062c9ce42f985f20ab43dc83170cce19c42fb88e30e6a441c524864904ba0b8c5234a498cce1b42471cb8f055a0abc4df8667051a09d436885f7194632844e089bd194a188c2fb88c90e62440421f88e31c82398c7528ea701c208340ab8a458f422c6a471c6c51caa39c47708f0d01be0f54106815721d20bc2464cf150d8a3aa217cc7b9137e199c2fb82f900ee01ec03e9107224e0bec6e48377242a0c3454e8ca11946329431188c91cbe367c09581991bf1232665085f71946188c33d86990e2a0bb4333866f0ce211742528c4f11c60bac260822118c62374262922311921b1a471c6f305ae075c1b042f98f720c5c17c8a451386238a522c9bf0bee01d46e483031e8232846518ca516a2188c1ea8eea91c70be418b87b9137e19c437985f70bf629144fa8a470472238a523c7350f720c5c379825d11c70d6447149f582d601fc13289f4948b26fc2fb85fb0e661cdc1348d9b0472238e2fb8ca316a22f8c1ea82291d050bee13a8cd50e6d0be63dc86f30bee238c17c82fd1e8236a44e789bf05f5238e3338671056647d417142fb8bee0bec17e8d9b1e821cd23dcc8e30f72199c33785f70bf2076c2e484390981259609f835c91c71ee43ad87610cce1bc433886f30bee17e421b88e312ca) (q (ReplayFast.packedGroup 6 0x174498f8d7b01b2055c2fb84f503da1fa446087870d76440422c81cd010337ac2858dcc802303e46c68b1b0bf2106c979814f002202040cc81851b324c7c71940819b1a39d414680811c6617fc75382ad175a36622ffc0df0fb102066c68e75263e366406c87d88023053c2fc841b0ada36341468081002239bc6c284f9250e03644458199147a4c942a84407830a0cce07b8550802315b404083ad06660042040c14f01f2363458d85f908364bcc156931f01023a847378e2d01be06143ec408189f202046398c07152e05cc71040f98cce17dc03b8dc9220102060a7844b09f24a1c6aa80f9189226c463b888f041a082408b8407249a1e3c0678081016d03e627c8ad3124e29ac5568acf0bfe083407c4333829e363458d85f908364bcc19984f91b1e03640cc87d98bee2a7c0f7891b14ce1f943f4820d0f42230421f878707ef1aec8804333829e363458d85f908364bcc2f88b89189226c463b8c73180e2a5c1048329022e1a143a2846702e606646bf8d8f19c24a1c2038c81111e1e3c34c8279118620e41c940f988ce053c22592870aa2223c07b80f9249a156406c80e1241500462fb80111726046c55040118bee31e2000c7330e42363458d85f908364bcc2fb8e391cb2393c6e9844b09f2054c29b888b111e212419980110002286c6178cd31a222eac2038173041a082408b878f1c3a493405080cf07ed0046225815309f214dc447888b0aa224a44928927002203cc07b9229249a387404780951b0203446d340018bf2106c727844b0e422c6c6e9815309f214dc4458849147a2244460888f1b1a4bcc1d680011c3a06346c082ad1c8225cc3c340019c7217e420d8e4f02a613e4225856d19c2000466b8baf144e08345d4400182da17e420d8e4f1c7218841468c2d115e1f640d78e55091e037400080ac985b1a6438a81530896183c3068049048620645d4d24d019e02941fbd31f1b010cce2fc841b1c9e35bc2b685f10bee2b4c6908cd11a1e2ea4616841108ce05cc199832907ee156470e889919c2379c38a8d249a4709d408c8b1b0bf2462c20d85d71b1a33d47318e391cb2397c7278dd30bfa1c9c27c8d229cc709d467a86670d9609d49ca8cf502322c6c2fc918b08364d4c73182fb1e363bec27c8a969cc70664917931f1b32398c6cf522f830a4c34917539580ea01cc1c053539be6398c6fc530d9c6e398e3938e62a45f3c6c6f98e33030a0bea8c8c07b00fa0e027fcc06b272923c66f284f91dbd225e0b0812a84eb09d42ebc1190bd21d6a13ac1190ba217dc2fd85f904ea390c2eb86bb2316106c759803b232238147328a49055a099c17e88971b1208e475c8ff90e6e036473e844909ae4b6c024824310da37840a787a0912f3acc01d86bb0bee17ec156826705fa3624325823911e23ae47fc80d9087e39f475f84d70092090c0ab8896a323175c57cc6670d95175e13a811923162be48c88ec50e6a175a904c1030251175e2fc841b1d6617dc6aa92090236378496d85d7197e32c43118cb8a41317dc63e8c770c4a31e28c8d18b15f217e420d8eb30bee19149cb910702563d046f08d551d2e3ae408d86c518f52be62fc841b1c4e3aca17dcaf905f618c454f4bcf8c462f3a736c8930a6d33960c38bac84eb339413a8119078617e4394875b23161cd42cc841b1cda04a40818aa51962305464d8c5718fa05cc2058e2c9cdb1ca4731c5f908362a946588b9718ae48bc63e4ce584ea04641e185f91cbe1d6c8c5859908363bec6728df91aaa2c0c1578d9f0332389e5498a9708162a7a6aacb891722102c5c24ce58e6a4b6c094890f02062a9460a8e2719352fe64ae80be975b036404280a915ff39b40f34485a6921f8213ac2750232199c2fb875b090a191432582670da112162f3873685f31b147314275a20e117422f807b1c0a04641e186670bee19142f7918b0da2166415682fd025609d417c872b1cea36646f9832f0332299a17cc5f10bee32e46588c1519362d6462b8c7d0e8e119c34e82770d0a486c46542759cb2374c5fc872b1c2a2eb208cc5f702321c8417c848504ea339457f8e431cbe3554325845f0e5639626aac0790256121408c82f904ea339457f8e5f1c0a2fe45c74aff8e4217dc2fd8aff272a07d403d807902c23a143258b03171d339617c81190bee328c3128ca084eb121417c81190e42199c2fb827519ea397c6728d550c621b2c6ae4ce5890a09d408c872119ea397c17c8ce499eb17dc134864b00f60e02672c7210cce33d43938ce5241239626c6c5fb19e1355e67a8d550c62357267ac6250c56355a242c48505f2046433385f7153a3284651862519ea367c15686cd1192329267ac199030e37e471b92db1d6e243a242c2f902321c841e183ad0cce19bc2fb86210c8a3634325845d0da20ab417e84a5090a1dac1e78ca1171e328c6068c4f19ea2d427fcceb91d66123c6c444858bee32845c78ca3181a32ac6278b510d320f542424d8d84ce04643908d198bee29243224d05804a02da681c5fd1c9d33660a481309397012c0238e0c939315d463949658bee34143128d02921f243c2ebc7270e523afa17cc1190e42199c2fb82f904ea2bfc9ca8cd503ea01ec03c864b0d96175c487cec50e563c6a2ebc5f70bad0be608c87210bee1024478864505f2397c2ebc77f0bad0be639085f70c8a) (ReplayFast.packedGroup 6 0x3649fa811d065e44d40b593aca7eb011c22f80590f761f0425a924d27fe4fd489e8443227d4ffe2f3854ca7e317b40b4854c9087406474d8e9f10864fc49ff8f79031a4ff29ffc025004203ac05b8851228213e427b913b0942450a428c45f10a1452e27c93c5094244ea421d01910864fc2088d0930222043c74d8e9f0ded210e80c884327a6441474d8e9f22964ff6849932b82224caa9f2c44f227d452e9e6906b028e01640128021031a06447bc9143261603ac8dc80b727b605a40b3828d090644fc89d9141226a452c19793570f821fcc4258211002610329e6c0210212424c0c2818d21963de40ad930a908701dc21f845908be117489e913f228244ec0a9884720d6042442193cd2125211e22f914102a6116489e843f01e64f944234843806e01640128109212606347bc81bd016e3efc24180d710854fee015802d009601249fd913d223e04fc22c861508714fee0258049227a4fb488f4ea781c206140a780f309f2178475353f9a79641aa9fbc449227d4fd60b593f388b204b4079802d0a2e10e430a8e17025d4fc6865818527e2043c84953f19d363a7c0c2909302221bda9f4c0dd227d4f9625a92eca76f0cf40968021003200ac067807f02d605a489a8e1721960d0411b80d3276d4f56865934181c244fa214d3410851211e0a3804700b2009422e913f22764d1c4238f78a32b4654097405980b244d412693d5220921460b4930a86fb15842d0421b804a46e202cc24100564fa410d913d00b209041be885122814d0e9c7853090a34f2c8358241005600b474d8e9f1d0a4414121911f0476181c082901910a24f921bec16b0e620df2428c3f500ba142c21488510f7a21249a153ef84763b4c30c421b848200ac9f480590482006401593ed223e090c10d9104a7db185411d53eb9d363a7c08253e9a28a093c9f1ce852209391603d837c85a708dc88f4059804a008400c802b005a3a6c74f832127aa4414121824f223e451402c86151c8a4f8202cd3d5220a093c8a28321004a008400c802b1d363a7c02c8e4527ad016689e914101e64f2c835833d00b2142c09987c910921ef451e93d5220a093c8a2832105a644ec1fa93e32687017402c935709f24d0a169c057005a3a6c74f845d082a120c08286f72032044484982d309ee450c2508f7927cf06349dd53e5a73244ea9f1cb1b20314f8622c8438a7bf1c9c29953dd8d7e135a9edc18d27b63de2169c059279641ac079812f0f921ef401282d302464c8c0c890cb1ef2450c9edc0eb27b3128405b53d782d61cc422f8548a7ab09049e9c02b1d09121624281e4a7a310347bc8483279f03ac05b53cd830a432a9dbd3b71f7d4f2e74d8e9f02154f26241848f016e3de29e3c23b223d4f1627c93c3882a44ea9e0c3fb08aa10529dfc45b0a894ef606e848f01554eee04280aaa54b05249528130a77304bc1b78bc390621f3a169c14705a62f0a9dbc2df22714ed62f281e6a767115c21a53b1811a039405b53af869e1bda9d6c26907014eae08191eca66f012c99b53a98032008403f53a7802e007c03f53a5931e22bc30853a389421052421c04b07ea210a9d0c2690c954e76357861a8247053c091539b8122024c33c539988ba10629c5c25727154d4e25980c099a700dc6695325806e054c2278cd2a61b03948dc530b807a03ac03f520187da0fbc11b4e73a61639cc90085850b123332985d1eb1ce527164e2930b261a164c2c78ab0a61b4c2c567859519994c2e2c085790afa2ab2423c43f00ee211c40c8483016d4bb62858130853f03dc197811c852f0a5c32b829ea5a301dc03a8419005e3a1294fc0f70322054c27b922f823e4a7c298520b849a0d041b551ed82ca049a8ecc4bf0869468e03b91a285a74b4408f40fd81f603f488a8558812f025c16980cc9d4f079c8f6811e9cc7115425f91aa9c4300ec225924c9c37022405f47858f0a3ca40c48f34800300048d64cd199a2067c0c48d7e9bc3142c70d4ddda3b20b541ad823a9baf32843118ca29b43142c6424aed812a48a23dcc7b915d9361671985e11c611fa63f493989a1f19c46874d6f809e01449874d25981a0f4c5f14d238bc23afa690ca271cca3aac1988de09a23034c6df4d0f856e2f3c15a4aef89f22bba67dcdd302a63962672d1d904752f160a38bc381ea04ba5e0c6f3038606f41b04a1b8bee2f045e2862b178525ce4b98efb08923c52444ca1b111239e2670c33125d9335e0ab814f1be5334e92687c1023d334671481871b1530be020803d056d30b606c808501512f3e2fd930a9797038c06a8dbe975b116c20c4bab82e630525d4c16103e92b4e0e282ea948b2f3c5e54a27944e378c1958dd6944f0cb41978e669437093c1248e60936300ec01c8e6e92e711442268eee8f5307dc3d44927924e066c0c48dce924f378c0c28e28923703640708d949183128420d4891806e00ec6f447e9803e018c05b47d99e2a178478d45ff811a0332179c6c305e5175e2eb8ea9048a3a522ebc253049239ea08cc45719f50006000811904eb179c3ad40f99c9e061471640119caa061471840018bae09d46c681190ba20f0c2fc828d0ea21d6c8c5859908362c6c9798d230e421ccc00080f9002237cc6eb8de902ae112c2ff8dcf0fb233946bd47d9855a02dc6ee808d01be092c6d08045148917fe6f987330e42))))) (q (q (q (ReplayFast.packedGroup 6 0x41ac02380c305a644ec27c8cd308571f4489f42d3818641ac0859145097e45042298537203210ac16990cb08a6011c01b8059227e03842f092788857011c01b805901e600b4282850b227a115421a8819095a1e84669913f10da14949e2848309a10b4e169913d08aa00b420c42d3818641ac023810b228a12fc8a084530a6e406402c80f3004a0b4c21593330f9212d43de811f09ee450c9ec8f79268e44fa215d0190216451429b84bf228241ac0238453006e0164015833d0f461f0c7df913f0966035c215885500bd1f0e83587c3223e0d240e191388f870cf4085841f00564fba3d1c6070c164f1a169c453006e0164079802d00ee033c07580e7266e334c7bc8fbf0f564f1404184830155030e83580470216451425f914108a614dc80c803700b203cc01587c3227a142c3e990cb106244ec3d180cf01d6039c99b87911ef23efc89f87b5109e12d425980c3085604cc15d860b067a0b4a418c4bf2282142c085914508a614dc80c84f907ea4f4c88285fd0822212444593de8f4744fc0859145097e450429b9019008e114c02c80250f4613dc8a193d91ef24c749a347d3a28a45042298025033206743e98f792286118403b93d88f8741ac01287c300ee115489f913b279220c43e8c0e10fa2432a418c4bf2282406427c8047021645142298537006e016401584138f3a212420985fd27c51e8e02380370f4620c486547a381c21e8a418c047006e1f4498e87908fa3035c9e147c3a0d6011c0859145097e4504229853720321f0c28287d30fa2432a3e9c03700b200b40cc819d1ef2450c89f934122961e8e2f087a28fa31f0c282906b008e042c8a284bf2282114c29b9019006e016407980250042006409887cd0fa2493444980cf00fe059c89a872d0a6613e427b913b22864f6c3e947c3a0d61f0c01680470216451425f914108a614dc80c803700b21f349268819a3b244fc06b8fbe8f8700b421a84ad20d6011c0859145097e45042298537203200dc02c80f3005604bc19e91d9227e3efc06b879112ba4bdc0629093057608dc88f834903a644e225fc5370216451480c803700b203cc015802d0f86432c40c913d08ae44fc0708451097e4f3483580470f22257425a8131025e141419e8435087212b4357861b046e0aec06280cb1f7d12fe0859145227e11443e190cb01c2206489e84570a4614dc80c803700b200b428b8435095a20c48358109212612fc7df8045245a4bda418c0e1006e01640798e9d1d32011c3c8924d19a612d43e0811d0e1604c409784db0e3e143c18991a4903344fc02c810b228a14dc80c80370f86432c07093370fca20648358109212606149da48198096042c8a28447203200dc29b80590f86432c0708791096a4cdc3da80f3005604bc19e8819030a424c0e881d31f7e44e425980c5057608dc7dc4819809601640859145088e14dc80c80370f8648e486547c5830a079a3e1c5370216451480c803700b244fc3e187c522791f4e0dd90928f8b06ec0e290931f7e035c04484b3266e1ed406047c3a79641ac023810b228a44fc22881690a4614dc80c803700b203cc01080191d363a7c22b930b00fe3de406780e7268e49343ce8fbf096a1f4c3e08a3d27fa020c0c69323023a02ac9de813102ee1c2c26d8f088a6f40640a393f8884312cc0eb8fbe8217406401093ad0216053c0a990cb10a24502085d3ad27f6210c9e99105203200dc02c80210032042c29b914108be2144865842100fe152406780e50a0a3efc89f87c311ae41ac084851b212644f40448443245a4d4a3e1c4b50fc2079c2e8854c8843117c9fd803700b203cc015815f02d641ac89a832f023a1eec3e087c312ba12d43fb883127e6482c89e91390f8a206419e93b7046e493415d82df1f7e031421088d6903303cc89a805926991f1688f8e17260d14de08593ad27f6210c80c805901e600640168847023e1eec3e087f710961f1468284830a6e44ec2258e211032103489e801308b2470c924864b223e181c11693d502b6059c70b4d05a032210c9fd93ad005a211c68287c580b203cc06794008a6f03cc0168847023e1f1444993fb00b200842509143227e4c9422780d70ba6033c0708fbf0a6248cc865850502b641ac2858e632279042e9d6884327a6441480c802d021614dc8a0884789f213dc89d914308ba4e8a29bc72100b203cc9f8410b8e42210c9e9910520320164079811f0f8620c408591410e624fa2085c84301e6406408f87c511261c8408593e50a6d042e9fd8843203201640799401021644ec9e988430042033c91993f502ce178c865410ba0324f4c42180f3023e1f144498721275a008474d8e9f250e4fd4085906b0bc6211c865816726154fd680c9105226a0cbc53553e9a26a0cbc1b853ada0323a6c74f93ad028e4fd29d6cf7927d24eb29e1c1c51f7d4eb680c88431ef24eb49ff848327f603cc02c8cd3087e00b49fb93c2a7ff03cc08f87c10f5a3a6c74f93fea8034c9489f53ada7f6210c80c803700b200b474d8e9f275a45040a984f92276117420a8483227e0374227879d147a4ffe055808527f94fee02393fb20d54eb642193d3220a4064016845f275a450c27d841922754eb674d8e9f275a4fd6085906aa75b01640798147275a1c849f8c731226a0cbc08e87c310620dc29d6c14708be00dc07993f12196) (ReplayFast.packedGroup 6 0x230a97ac26506094bb60d281a721c54bae1a190c2a5cf11a42ad52e189ba4b827c3d0a11f0e061c86c52e188ce156205bd39b016d18062bb8600a5bb1fb445252cb81da02ea95fc66b09451806383867b0c62137420584670c024db42ac509ba13e06448144db9a1364afc0ce8db88c3b0f7430e4db9a57e064483d4d939b72364c0ce81a11e6d4afe7ed818b1fe1426e8699025030a426a952c053086200c2950c25b04714a1e133830e9acf18ac6b3527389ba1562200c40109e1492626e86810af6029c2628da4a4731bd41cf856aa467273c018522f8e8a13744c748878e3e17d421184e50dd20d244438512a4170c741ef83aaa3ef0bf475d4903850a0f8c1d5466588ce199446192611136240a8ecc7990aad46ae04780b8840b1aac17e86cd056218841029194a34b0a0c1178202a32b1a0c3808602900309b46fa429d8d0a17cc107826d07761e6c400829ca2ff1aac13d82fd05c647d4158514b84fe4dc2401c8031009451622c8434a117119c2be908a812302e40489376a2830c541d793609117111444544e58bea4e9207ec4e501f944fe320935aa27b1d3c95f440d88961032210c14b0841151e2c38546a277055c9824e498e9e39226d2c4671b49104622284108f871c0c3e147c582921f123d9c0d10f6531162c08c44a2231c1c8884aff86362bfa14fc151053d001e06b8006a273035c9a95135829a4bb2670c24319c11fa601e87e883f317cc0fc511f81a24c62835c26926893efe0a693568c9b09a43264fb98eee4b72784c3af25cd3b5e1de92e08c2b116430a44bf88ea12fa767c25d27d93a9e33d935c985b061c6164e9f8d3645fa74ec5932595398e12f92ea9c43035c97d4bf981c64bd246ec71511b9235e0a388d68f8f1c543e342d584b20b52466c747119923161fe88c491470994451481181aa0bd45fc88109c2f0234986425784ae4d7a04bc0e9012d115622a931a8bff03942ff4dd588b634c2686c455235534160fd8ed699a711547674ccf8d6e032c1754aff84e20f4c1c64afd82a648ba56cc2fd25412b460b98556959f49941c94893a3361d9a447c45f0a9914ce1329272882305341fa850b08224e3c299488b8076012c0a688851c421ed43e680bf00124bb2442c047029a1e8230ac615086d214635b84c0909f03b429b484b8046106240bc8170fcd211e0888ae7159e16145754843a35a169a418c09b013219e2412c16520c9206635491d28fa70c6c1a68825071910369a1840c8c1b198c32e873f24be12e435f860c8fa31ad41f7876a8f87163c8fb47af88ca125a3d6d1330626493a174d2f701f64652170c2e90cda0b823d1d22907f61bdc19180308c3b0c7485c410782c2049c09281070ad5176e1d8838e8a6f023c8dc4111822215bc2ba857315b1147e5738d0d0b26352225fc0b105030a0404e442b88562b442c78ab2885716542c98cce8827108c311888485a706ec2b5411182222bcc2bc8ad0822316042bd8d1c8217051c9944059a49a223c29a4003a7f23a6c74f8003028e041480c400385a644d40858505000601f403c811122821524390812d00b203cc74d8e9f082609741318e17220a041480c832f08430db49a4882a8827042c1698505000601f403c811122821cd42a442d382161414001807d00f204448a08075005a3a6c74f825b04d2041488f914520324cac84982d3227a1874305841303ea432c0c28aa08827424c80c91450bd6432c89f86d3030a1afc57e42d3886a4e7421c411f8106047a088c1110216142c89e802d000601f42828435227e113c8ec8fbf095a10ac023812d00b203cc97b87b50f961e840978039220a098412b8e16842701e403a81f4823f0344055410ba27e047c0a3810a823f047c08540138026084a08fc037008e016401682d3023e104c926913b08a24e648a2411f81ae3efc08f81c52195047e08f811085a71f3446b411fa27e011c0a480f319b21f3416987c9147a000c03e8059005a038495285db2286104c89d93a31ef2047c20a44138076112492642d3830a042e9f5901881872bfc055400781124d4a001d3eb227e030c210815b097e450480c800309f244ec003804b008a44f47df845501ce4ea2003c0252032030c0849093084212fc8a0800309f244ec27b914327b61e8c085914508a614dc01b8059005a1e7451e800700ee03ac9e28f79023f120c9dd4007a032009406181092126108425f9141000613e489d84f7228614dc085914508a601643d180370f2225740ad8021003201fc9ec84551ef244f4042935305a5000e21087a301860424849810b228a12fc8a084530a6e406401b8059004a00ac00193cd031a064403b8f7922864f3c0de93d909063efc89d80450825000e061842102b61e8c0859145097e4504229853720320164079802500420064669811f0096011400180070f8244f47df87ad1096039c03f845522764ef49e844218f46030c08490930216451425f91410a6e4064865913f08423a9c89d44218212424c0c2845300b203cc2108cd30096011489e8fbf0a3e398a210c5e1006e01643d78455227a108435f8dd48f5f13dc8a185e10212424c0c28453006e016401693c52296120c7bc808501561eac3d7933710e244f426884ad26411e8e06181d71f7e034c0e090ca85a706f47df40c38216451425f914108a614dc80c805901e6)) (q (ReplayFast.packedGroup 6 0x139c54e8b8f023605c45f1836906f226f481483c3112e4824094812b21ae427c0128073030e46e47c249bd8e42139c54e817117c62e3c1bc8369023640a49048129064a0e923aec4e7052a05c45f186fd192613745c7836906262a742bd811b137a206c19b83ad0eb926f63a2923f24fa4d9a3c5c81b066d139e606817117c6139c65583d306361d1c14a87130dfa1c844de830b190a136c2948ee51bce20dc3c58a9ca3cf1d1c138846525ed3ede0b88be306361d1c38986fd0f1620dc6f389c18be632823c5d17902e22f8c1e9831b0e8e1c4c37e93e30fda206c3c549bd937a170464949bd852a303427384dd02e22f8c65583d306361c4c37e8721137a0c2c6428529255a05cc54e49bd91021724631488189ba1a7c3b388f3246a4fe478983ad0ada1d7a3c5cb8f06d249da273cc0d09ce171c64944e782e22f8c18d84dd24c6328c917888109cd183e114860e89cf05c45f187130b96173464293ed18c50a5665482950eda32aa14acca90ef2509a147c28f052a230a0b8d30d181a0f7c9868c0d138226f42738a9d0af613747db833d0dfa1c849fa8b2723ce0c2c64285290e222e3c08d83bb09fe21cc43e923f10de208c789820718c6173465588670aa614440b8816f08d61e2c3e48773025e32940a2814b0c2e04ac92b902ca3cf4c346068fb727ea2c9c4e189bf09ce2a742bd84dd171e046c1dd8ca10d0e083ca1a831d1c92479c2aa54358dfa226c44c8385109a207430184ff0e5a0ceaa0fc6870f4d4c3627384dd0e8a2a745c78173023615ec1d8941f0aa93a9e1da82710d024c32273cfb7286a328464984e7153a321426d85291f22313c2c88ea6a86b139c3b98c930b7e32aa6fac67b05de4abc4cbc9971be9506e1e291aca7ff1dcc65551cb9c7e1482273cca1286a324c2738fb7181a472c970c3df27e9472e7db8a9d164e2e3c3ca9233189d3a3e35492e108aa128a41ec4730b3615aa273c70d0e8617cc7db86fd137e270c6528a9d1d1e2e3c08d83b1062a20f4627859108164a4464284e728362d441ea88bf107220dc1c2884d1e021c9c281483d953a2e3c1d880010706166c8e593ff16a250241ea883d117d3a3e1c183c5164e2a747db8b8f0f2a3a3c6275435994a4fec655543391e61d9aa18c71125231bf426d85290fda4a42a17c8990aa53c1627f8f050aa550a68ce88a4a55b1d1c77293211bce156c41b92ac9f6f50a465447c388163c047db87c2a85b1a8c232879aa85350a43b683ed195550ae44d93c988d24f22a14c7790eda32aca13c7b1194922e626e811b0dfa0c540b983b1283e1564331865f11720e4aa12c66d05694e3e2fa938ea84718749c38238a84309dc1c9541f862a1bf444c889f0f32213440e926109fe0cdc1c987250cc21ba2a0ec67b1185506e000874d0d564fbc23e847f28331bdc9bbc31f26ed081613d8204a82f4b2c36852378bea1a6c91b54158b222bca96ec185206d2ede2058bb6a2ff0fa48bf46058d0a4b7430254138d4e232c44d83851e02188436554118302240aa07c2290c214b7e91a927ca4670f7c18e8473279a06042cd828b051215ac27684ef25be48ca9fcc747231a4fe2a06c1730af62272970d2e1263150263509408a3971d3435591caa337466c787540ba4ca156aa04c69f16bd490e3559242a80f1aac94b533580ee4cd2a02c3cf0f61500e76093669b6b05cc6da5401917e2dc29ffc6170ebe4c6415683c4a7fb0fb43b553fb87da1ec29f4d3e907554fe69f1898ea7ef11bc25253f58786452a800d00102614fb629493ec906320c49a953f3834a3d1a9b3c71326cd4fc62b78f12a7df000494b441d88b610729dad3b502613a9e37e840b1fde3a9a888c4dd22214c8e26d9322a7db108c28741fb83f60aca24bc85b092d4fae2fa869b08d2230a09fc13f09d6044a954c5f525514cce18e83df241605f44e7817924514b8670b84c0a58b238491f92e109ba239c42688e910b64ccc96253c786361c0c9e353e984fe0f32986d30d07254f96381874109b64ca29f1c6610dca0e329e3c4db278d4f7e096822106c14f6e1e683a6a7ab17f420753d38af24a2a939c57924e54f460c68f6aa79f102c3d753cd8302482a9e5c28507c60e9a9e4c6a311854f1e38f8d2a90d705cc43553c580a2014c30f53c384564c6e3fe87cca5fb1c4c97e486b89ba4c6a315c86b09a1183e348862b0e1e183a061c08501b2061c06153298bea4ca2082c1050251469618f91a49b0700b40178d82a77b13143d753bb87d24aea9dbd25f1d3d4ed63c787cca75b217496244fd89fa4e9643d86e8a74717d434d88c2a73b05cc9ad926507214e3e34d879aa58b15dc9625377864200c29b8c5590cc60e42917c6fd245d4d8635b84790cf13a9e2058ea6a6bf023c0c1535d883212aa9adc17325c1395e91f919d1cad4d5e0128126a6a74cac0c152c1a5c24b040d8484190821f3a9a6d159163640e2567cacf25c14d1e91f8558a68b20dc9a1c5590cbe379a9a0c4dd02e64c849705333831a1402994c71b1bcd48be2fa870f245d4c96356861aa64714a427f53218e8e226444f8de724c219841ca52e18aee4b8298ec4dd0af64c6e23485588573010401e82b8a63311bc253530d8dca230a985c0a70d1a0a6a983c07900e60c12982c46509353dee80d9095031a3dea97dd0391f1e066487152f78d1a) (ReplayFast.packedGroup 6 0x21fc2738c9c90ff457c43f8f94a43309dc90c8d76a5231dfc64c487f8b764a42273c6fd0e260c6c3a384dd09ce4d6c2bd817310fe4a2a9add291154e457c3ad85bb0b3d139e1d684dd25221bf4389831b0e8e50fca2188b909ce4d6c1e7889924c64aa45c95443a35a2a9aa1fc7130e8e50fc45c915f170950fe8af8a92a42313743a3817326b64844567529188f21c4c64f9445173546768d68cc8a30b0da45cd48818dfa17cc27e840b0d0a220232ac77f198507ae26e857903d61d6432886551bce22648c2515fa2be50fc1b487130e420c6c3a3833d06f24674a2182950a5e172c1858ebd0b8e2a6c641811b0b0e4a428cec721287e0cf41bc915f06d21c4c3a3854f1172510c14a852f0ade172c1858ebd233a173444c8f131529510e2dd915f90d6457a946c4a709564a3423893990d95457ea21943f06d211e4390833d06f2511c14a852f193e3324554859b0b82161c185915ea88f510c23c9438a88b1d1c45c8aa8a8871d1ca1f87131172510623c8aa8a87f5104a1f85c717195106389831b287e299c27383d10fa22ceaa1fc479173550f63bd85bb02e150ee44c889f1bce4984330839290d71dec0b88479155221aca1cc5af193d21ae23c877919861dec0b885930e260c6c27383d116ba16e43558c6f0da221ac17e8799166623ac74e487f9132227c6f392610cc221faa1acd77167550ce2b785871535509e64e857b154d4fe60b9928aa7db137426d8d2ea6e34dc42c9858f15254dd62c3858315254dc662c8591154d1ebe20587aea3ff01dc8ff47af89861eba9b3d261072535de18d8d76a68732d427e8c5aa68309dc1c6530d84fa08da569c1c715a5089e3558226a4271aa426051e18d9e128c310937488ef1aa423b44cd899a12e257fc049008e0d322edc1730bb522f62f986850e8e1a8413b88c289cf05cc27345b18e924fb223cc4790eda478464e877519520f4c3898f8515fe498490988fb191e16c445e4aff88f21db48f08f85154e1dcc6608aff119a2cc45ad920d8d5650d2273c7470dfa137427351e18eda11e43ba85af195140fe81f8766a337466c990447988f246b2757c6b7253116ae13d86ab05fa0b8a23cc479262a1db423c83ad07a63abc2d5920d1d5e1db423c87130b5632741e98aa702e64784909d26111f620ec3cc84e30ece196c2ad4eaf8eda11e41d683d30e2616bc757920da41a3e1664e8173154d3abe3b6926111f622f69908c6c8927166463a4479917a1dcc3a48479075a0f4c3b087130e420c6c3a38383067a2e241b48379284e000454b8c7318f605cc1c7926111f64c8462e861705fa0a8415683f1169620647c28eaf22ba1a8413b8c490926199245ec77508f216bc63a447988f20eb437e876d07a61c4c18d9315117a327426e93f911e64c846368aa7281a47862d88c8e917b11e42d79314910322f439391e088f3220423c86fd07a61c4c18d87750ee605c464c918b15464d0462a488191021dd42d581709103220423c86fd075a0f4c389831b0ee631a464c84dd26cd22062d793708cb305cc9a14479a6e21c8419e83790e920eb41e9876106360e0ca1380010cb21aa430b82fd05420fc440c867908f222041b48eaf233a20dc90688bf14c205cc5a7519d8dfa1c4c18d8747103a379c98684dd153522065c68a6716762e140b98277159d196632c86fd07a61c4ca198881261a206c8c1919d242650de32e876691032a6c4408a94a8672e344408b868cb316a437e83d30e260c6c3a3865924264f8c32e876711ea20746f384db2865196637e83d30e260c6c3a3883724c2207447d865928672a649868b8aa84f0e0c1e253718eea0a529b3d3f90d3e50ca9a2c57b10d5196626d8de70cb21d9a990c69f0ecd4c3637e831b2619270635089c09f6f19ac36649c18d3e2d8227ec5f3081613f20b8c171052a2f8a19bc3bb04da0bbc9854295852a3edc1f386fd19561d0c9a28c9309ba2e3c1b4831326420eb454e811b066e206c4e09366a68b32ac3a181710dfa1c8454e8b8f06f20da4189811b26420eb419b881b0b820c2c64284db0a523af49b35321a35a3edc14a931507ce32aa97ec27f06093ede3898295079e1bf4606874706364bf41d68a9d1f6e324c26e857b02e64c849a29370a5fb46b497e4fb78b8e3eda97ecfb7181a0a541e786fd19522a742c983b925fa4f1c26e8c850b7e324a7dbcc0d052a05c465583f12822509c1d68a9d286e324c26e8fb6a86f3e446278773194a1aaca1b8aff04e220e4245930b05da1b42a1bcb27286b0bf43685427a35a504698a8caa9d1f11bc74744e78af64c849a284e6a80709dc92e53ed8d6e4fba991d19d117d4c361b492f782360ec419b527d804249f292ec38d24ba1d62956c6fd264549f60328126a45f1a4c34f8cf6a13f013c02681dca05b010c01e84a895ff0ed457f4ee5845220dc413834a917315ec45c4e2591ea1d9a440c3d3063622023c5c11b0fda1e2a0f5c8e711c2379c91f927c83d307a402a81ea910f1a6c44349bd8b260ee49e3475d84ee50b2273c1731c4a0e5214ac1710e422f8c14a874909ce1d7454e8b8f06f20da408d89bd1dca32ac1eb8b510b8250441858c850de614a4082902c9dcb1c8414a875d153a2e3c08d817117c60c4c1b483790dfa46b493185bf075a328c1858c85066e17d426d85292806206a4dec721052a))) (q (q (ReplayFast.packedGroup 6 0x6b298ec899109a226c92f8cad153e31dc46e811b0e16188427f85230e650cee5308b5316922c345a58b4f02364c74383820f067544f628183df063a17044e78def00663c041ed85b5256a392490584e902fa13ac018822f046613641d6913ca8e72d3c1778b24a27b44f43bb8ca316a232845c78b2704da188c6fa513d8e8632dc2fa8c9916ae2cb4657913d1e1e50ae1368687285544f62e48c68a00f0f342814783994a1dbc654450380660c741ef89cf22790f6e2e58c8107be140c2e583db27ea33221edc5030b960f7c18e813700663c044e78def067a1d3c1c1938b28e651d48328aa91c924ad408d920b09d213ac0be8031045e2d741ed8cc3060e0bbc801820f19690f6e39086bb0f0632d447e820f107e0f6c80354758b962ccaa39c5cb1735140e2e58502a7d3240c1448238874b4fa41d245038a0632028d7c3df248a0c7409b80331bde096c4e7843328460f346e289b500fd140e1ef85cb1736140c2e08c9f235e51c62e48c6ea35f1c14a2486831969140e1d683bd22962cca019c0330b9618742818751079a26dc4f289af8ede274a3eec76d13b5140e48c83df248a140c0b680330c3a0eb43ee836313be25c49fa89c71292083c38489af0af64a2c483c11b06770cec44c47dd8b8226e23c4c77502e2284a050c58703c500ce1ef8def248a096c036838107be1e248a583ad27ea09fc00d8def248a096c11c850302da17043a789b9135e24644b889df2686271c483803301421a0c4d4913311c2475491f939113551e261ef8def248a096c74092b5007e26bc48c8971023625244ad806b25ea006c12d823900821e244e982ef2006083c4e347898c6e1a9428e86188a0701ac1ef9245063a050448185030b6a4cea281c06b002e172406681dc89c31904321807e89bf1aa4029804d08de1302104c6b1046a0ffc83540a58c6e1862050c11b244623ac3ee81b1014202940d688e7109a23a41c287030d12102c376915f235e140c12784530412137c27081570f1151be18f86f6936726bc4d9807ea8db1ddc663502d8cee40b2a35c3150bb551a69ca933a85971a74165478b8e8a1374385878aa8cf1a2c1e08758a78f0f4c9e34f6d88d24d847b684bca8cb06647c452e789c64b9aa0fc78703da22dc3f5525d862a1c1492e521f8e36487aa0ec7150ecd21fe38e887ea3cb13748f251fd82e647f2695c5f328391b5e37186d70dba1b9469551458bee192a36dc3b70d1609c441d88eb0b0205cc3ac86db072515f634287010afa1d6245dc5f30e8e09c4a0f47a78be61a1423287a687ff187c30d83ff22890b2e1e88d77045222ec165546384c6085a144c32305120eaaa30d39b01690cee40e833aa8bf48fc8c185570aaa196c36f8766a43f1a6c90f52238b2a1a2489947a5811e00c21bdc69b084617d43d2837b2446218c9bcd3791d3d16a62d48bee8f5301243d4545d8772163492e545b8b1a211a5a2c459086d1ebe2f98b448b071a1477285830f5d1d763a3875ca8b311cc2cb84a2a8af3064a2ac3b9155144ae388912aa8a70f541eb8bd6a8a316947c7544f8a5e05c2a26c8cb2222226c393912d870a3b925a2c6871cb522f634f86a11689217623288bc8f5f21743d74fc5a2863f1415f912ca89717a42b553dfa7be144a9e4c277279151263cb8579202115de26e840b0aee14023edc85b0fb5511e3b78cbea88b1c648cd544382da156a8b7c62322dd1bb62c78ee50dda1d62a20c77d194d509e35591c89127224c43353ad98fe2a5c2c08c72a687509c2c98579153546a6261846523514cf622b8438a4ef03bc1874da58afe1a340538da4a33b16049b051858c4233c20f1d3f1023613740f14ddf86261c2c4c74d4d804e00ac0c142cf84b207fc16782368f53090c3d447fb8f961fec99e49a7810602fa2b1c6f72656158c0c1481f855a213a3e2c0d30f8a269c70d47139dca102c9d646fd8816353237cc46f094516a62d486f9233916a664086fd15524d0c60c874f0e261c8419e83ad06f246145cd8313023649dc40d85a9193e1d1426e87ed0be204146ef45a9875a32049a18c190df233245cd86fd155246141899277104221ec40f885b02360f0c599944118b616449568c910b7a31bc8cc85a91955510637c8f91199150fe1148cbca87b0eec27346f98df22aa29f7c9030de6499c92151fb850a47ea9eac3ff09014d862718f0ea6b701ec0fa46f9a6c24d6c5cd91850df21c4ca1c831319020efc3a0927709ba206c40e87ed11ce194489953618ef632aa9adc58128714d0e14a8479190130b60b985752721216642c8c2ca4871d3c9215333889a4f52976c19925d94b263a69360a3931d348e452af8e2e4c828afc707259141ae3a493ee9e0319c49994ee58e0e3c02678c687255d27be026906a8c9b117c32641fd83fa33c23d6c7050f591e8e02987a29157119c455486b80ea193a273c687255e083c4f7429589ce21ac14a84e78b8e139a307cd771446183a43fc31b1dca35da14ad44110fe11e48af82950b0e14bc27386fd0e260c6c3a3934309b61704648487f88f2139c43f8cc8a553102c65a521187622e6a43fc5990eb5139e43f84e70ef605c48af8751138a1bf423c831b0e8e327c54d8c4d077216cc34487591906239c26d93c725520f3c9318c9690ff139c18d871308f21bf48af943d1552316c1dc921089cf) (ReplayFast.packedGroup 6 0x1a1c4f289e9235a0eb45cd822309c2366ca454e7581da4e9c8dc4b4188be1f0a25bc4b710a306640c38dce8f87099c8a2425f8bf6097a376d33b03ea056c03c8b408923363c2488eee8a0f5234a4c8cb50416000459986870bee51d4133864b00f6117c3ad86ed2316141a376ccab23e21022105c2750cce19bc2fb8e750f8652641348cb519921a0c380820b075a2144325949100ee32043768c5b094a525c368485184160eb46648cb50d0627944f494990f8639d413a866706ea13845cd86d104470bb418182ff16662d741078cf104da26b2105c9e5199227a465a94990f8609d41058d8d06ea13845cd948d0606521a105c2750cce1b441058cc90ce2485ca2b420b8bee52643e182690c96116465e82751d9a45d410582fd16ba51fc73f822310a2108c2da8c9090a352643e182690bee192c22f8ed51da211644f189e704ea1aec333866f18de44ec2608bc11c8d082e2fb94990f8609a4325845900ee19bc97a820b18de12be0658850841709d435d8cc90bee32f44f389e3196a1a0c38094990f8609a4325843f08be3b4476a84591d9a45d42ef8b330bf6518c733820b00ee4bd430e8c1904e212bc72384b31b660b5c5e044af8e82077c0708157227617bc93c84af0ada48dca33549995f209d2588cb11077a0edc5c154918bee09a4a485497855a207c97a92c7079552566c58ecb091e3b42a48c45d0c95523e34186eca9130dd489f47c393ca523c3e194891e020f22a44ccb5291233223e1d48f1ace1f0ca4854939c72390c1958e46a9233a2c6908b9a8f87523c13a86f3079a0ab43e1835907be0f2225bc4b71ba5523e5e7948d949209d2a45cdb11acd522633882b11736521e4468b328a3717dc2fc851b0871521673085fd1d0d22361de888ca8eb32f43128cc69ceb09d43108af89acf1bcc2fb85fb06b60b549874d039a0638e23e1c67105660bf41808e808be30cbc73a450798b616646408aa9014e1c4c64f427584ea330c17c800128ea0dcca3d89e913ca359c33785070e66148c45885391baa1f0c9c188c88a0f330c13a82f9000251d465a867b1ace17dc880873108b217c40008cc9173630641d9874115520f2476a8ecd0a0e16bc4708c9f0b0244ca2f8c9e51e01141e65a87090bee32f44f285f10b6a3c046488c190e36141c18a87ec85f32e6c6c6947b196a2ccc1078e7904d24aa418782f91ce1359e13a8cc3196a32aca3d8d670efa36346648b9b1cf20004a41c20f1665359e65585f70c8a1cc4954933b081109d637985f71ace19149cb8737275a117c1ae82750a321512a40c77d199109d62fb86450e6e09d42fb85f90c8a1cdc29c93990c42179c291866f09461f0e65a8cc91902324462d87010f8551fe12e8e80a8fb1bc437986eb037e06e470f52a98bee35ae03b80750c912d162fb85f91689359e6618d6b0e6a359ca368cc71956243c8c58dd51902316c9548efa9acf17dc6b3547b8bee32d43118cbc9adb2d741778b329acf359c31886231ad9359e2fb8d669ad71cd46f74d679ace35aaa36c77f28d951e62fd82a904bf097c10b5475998e1de4664545b86b206fc1ae54479cee17f477b54338cde17e4a15c4a7083521667278d8f1c5a03640a78858a84700041e453f58e6e117c7a053e9921e32fa576c10915d94eb62fb864504ba440a989c45f0c91440e8818648a35f46bc6535175a62632aa6fac26d1be92f565ea85e50bc645d25ead0fb0bbe43da5e3cbd5178e18945e652458cda1b326f7ccc919861de46634d138eda511a281cca707b71ddc65f403387be172c11780331e0237bc922825b0b820e0428183db28460eb41d085b51a2546be0b88d1e9a270e040b1816b0e9e4eb46898c9f15522e6c6408cab0caa15d408d91af289e20642cf9052a75b05b49a18b97154a326c63e8ca70e16046c26e85752516226444f884d0fbe51d427f53438eea4a9298ed3132822329a989d313198a1dc46635313a62a4c4a952c17118e9472e145817d24150f6e019831d07be273c9228def028205ac281817d02f20f6a8d7c33b0b964bbc6898c9f15522e6c6558c6f289e078a89ec46708d2311a689c5cb198d211e07792f48a070f7c922816302d600cc6f7825b063a273c0a083ab27d204fc14583da89eb516c08888470b0e344a1edc233254a472a117c5b5063a0f7c2e080331e0208bc9fa89c904fe482c0b6874f026e41941ed87210a0a1684803850319522a746498b8f0e0a137408d928b1132478c0dd81d1109a414c7ff8fa50a02034c27a450387be0f6c11793f50a061dc4553450387be17041ed822f27ea140c805c7711939140e1ef85c107b608bc9fa827f241605b480389c90a060eb426e8555113e1f7c7dc8771235e2e64636870b28ed401e63f877118e927269a193ac845f17042da822f06762a5c483c9c918e90ceea198a9d0af6324a117cdef063a0f7c4e780331e02401c95a84e91c92482c0be84eb006208cc11784d90e9e04dc83292450b6a4e2c28183ad07b61d0c11085c10eb6167c89e881906762e1c5c78b9317122e445878b3b171a4fc42fa942a867705b41b1874f0676402c6328c6118ba2c7c54a928b0e12083c483500b82da4c746398c9315362c9464a811b041e478c0dd900b1fdb178c7f6531d8e8611a4787889b113e1f7c98e87090f5e2c8452d8b2728ef046c0f194758bc6)) (q (ReplayFast.packedGroup 6 0x7dc11587f710563a2c705814b1b620db2701c32f1c0605846f44e079dde03840aa8e6f03ee26c4123804904561fdc415879112e638041b74e03979e39bc1978de903ee3a2c0938e0b01e60d0c0a58ce5263604ba6d8cdb11c031c843e1845f0e563bca6ecc343067e382c0df8ede9b9b02349c44db18e523bea6d5c08d016935cea3c825f1d960a340cf80a899cb091c1a1822a97470bac68182e68c2317dc2fd82bb059208fc743439b992a083c592422599621dd4650420ba75a1cd20acc6250c4632fa09ecba3027a0f3c1058b5d02b2199c33885f7236e2f3c17141598c220e6c89d813d041619c42fb85fb044a0cfc6b98e671cfe33940ac4d739ae618441e442258c220e6c6b9822507923aaa6b9cba316ba27944844ba3a27604f41e786710de60f4460c89e913ca16a41d546118bf6000409e821d22760894105850902b21cd43108e651cf20cfc1fc8e6083f31cd439b816509c104f61058bef03f22d745d18611027a35cc17e83cc9b0f19bc9c184a5274e02d26b9c2251bde35c62fb93f50e69340e2fb85fb04b208ea484c90900a2340a1a6c34d1c85340e333867107c649ec4844ba384162e8c30886670ce2340c6b982e49a072e8c1058d7103b6340a5e3cbc71cf535c630886211ae1242637989089ae70fe46b8c2250cce1cd43668dee9adb00fc2fd85f9012a040c0184d698cfa1a0c6b44d038cce19c417183f91dd52f1e1a18e02974707e45ae4b1182ca4ea48f64a2783aa044a457d2a9250d20460b48a548c2317ec000821d0c220564735461183f218441f18b5c8c2304f4283c00107890fe62fb85fb06cb097411d413d83f2515c1fc813d1d8d05665cd9483196904f609e81d91c0d04f609e82251d56082c2fb85fb068639fc11d825d1dba1cd45e3413d844a3aac10585f70bf60d9409e8e7f047608fc16f91b5236e01e412e8db31d36348476e8159024a38a20acc08928f6204209ec2251d560d9c2fd83431c0e04f4283807902b23a14513413d844a3aac2fb85fb0bf204045138e051d0a3b7403e860b1d9a04f421c4507839606fc0ea8e291c8e36cc0698e1b12ba1f840f28127124d0fe61cd800117362ccc1dd8aa887372e6c66483bf15510d365d18e3c83f3082c2fb85fb057608fc0fc83f10a0e3a0a0fcc20b057619c4379839b07560d341d485f70bf608fc1128cb513d22794284943f1c462aa41fc8e3d01de070c6d5808903f24c1c18384e10e690fe6a3c85f90316061c7498d87118203b41569485260e0c1c2708e94873727a44f285a8869b0aec10585f70a0e0e6a0fcc5f7197a1c7434e89e313ce32d42fd820b057608fc7118d71044a39f40008d0319922e6c47488e711da1c0418981f906ce497c413834d24a2184407d850d07f24ed21cdc5f7041617ec15d823f1d062c441cd820b0a1217dc65e85fb057608fc73d82250cce1cd431088ef115e1e4c68186d105f1340e65a866f0de200046648aa917361a0c899856d0b0215ac64f4b118ce21bcc2fd85f9075205f40bc89e913ca00c252bc7010d065172529c07b00fa0dda17ccd6d1985089617c8d3105f2082c112807b00fa116c99f48a194a63bfa229c8a108a6114478648a191423c6a529cf150c163a32519c44d08a63bca4f7c5f70bf64e324cec5f70bf210e42de8436921316a448142f9844a2be46c682f891ff330ca408caa91e338546e942f991e20be4112866f0bee32d465e8cc30c463bec76e88a3190212942058c5a91e308942fb8cb5197a330c31188c88f8b340c72f42f9844a082c33883ad06f236a413282b105f2330a2d4c17902fa48a2284c5a9198d141ea1f8b5c89cf3064a2a8cc8844b09a41058225272e0dda1a3c707291d09d625285a4844b141c2e882750e621c842fb820b0bf609a411d86210d76139c10586670cde1bc42fb804f009a014c484899d14a6295c2608521141a28cc2118d731dfe3a246dd8f031c1a113c11280d70a1222141a388ff0e021e02273c2750e6217dc10585fb04d208ec2738e910f8a058c1bb47c58bf237649cc94291d0d139ea3394750bf629245ae82fd28c61f142fb820b04d208ec333867105d623c413a92370c420d8c6408bef196a27945998349068a1c1c2708db1173638046e6833109cd23c602482750a0e174439887210bf237947358ee71dc200dc0a98243089e27bc72580e12732017c4788e6c93df09d43988ee71492190413489ef096223c451247c596ba082c58889e50f892c462fb85fb04d208ec333867115a51f162fc82750a0e51d43988a490bde4e645ae82d905fa48dc2708db128fe0f148d68cc916221f14723547f8cde1bc437986eb28fe129470f8561073646b42d2547f8ce21bcc42783a9079a462c96547c58ba20f8c0e983c51b66378c70387c51c5151d652482750c8209a48ee82ff16b9519e1059466a87f50fc5f75467a8ae08a45f754578bee32f2a14c4f9190148de33382ff0da1141e2838caaa2eb03bc99d45078a0e09d439885f7041617ec134823b0cce19c45698408a28330641e88bee9c8b09a42fb910109622922283c2750e6217dc10585fb04d208ec1bb81671956141c89d8e4516b944ee1058bee9c8b17dca1f45079d22178c71e42758bee09a41058e450c95082e13a8af904ea199c10586d0844733c4a149140841709d428386410c4232d410580011666) (q (ReplayFast.packedGroup 6 0x5740028db700ae2f3c75080451d66054401b85fb23ea381410e8e871df60a3417940059dde06f40df87c102ba013c02b8eb302a200dc2fd81c91d420014737804115da38b407b811d065a47d4702821d1d963a1c77d828d055e08b46c78a3d013d00160df87c103923a8477781bd02ba013c02b8eb302a200dc197829f023a38b4002800f15da1e7401e87f11b1e0a4410841c980ae3acc5e78e6f053e072471641bf9dde1fcc0df80e301ae0434750825f9b6e3a1c115c25905ae3a020f3c6cf0d8632fa0dfc0371dde057402b8eb302a249340248e8700ae3acc8fa8e6f065e244a0aec43f089e110c3fb8ef2815307046b3409f810a036c054408385660f1202bc0570fe2045401b86f10de617ec2fc8eef06a6027c7438049021a057475082450106393c0a781e71dbe08ac15f8db7009a097c0df803d011a289c01841bf84be020c04f8e8702ba3a84122804906a600dc6c781bf10b1097e0ae8ea1013e3a1c01b804900ae1fc408682450106393c0a78eef06a6079c76f822b057e073c6db422b9dde1b141a9905483cf091402487a1102a0af417a408381060574750809f1d0e071c76f82bd0cce19c417181670cde07d42f48ef7094629840efc191034e38b498f8d8e81070574750809f1d0e015c3f8810d147a03ac0738d8f1b6e06fc04180a9031a06ec71641bf8bf60a3414893091cdd057602b87f1013e3a1c0868353147a00dc0ae8db703be363c04181e71c9e059c115836b023e02a4248828d1dee097c4238e6f0576090c8f881bf0bda269c7058ef3110a1ed21b5c18d037238b2115c1e71c9e03bc0b3815d1b6e077c6c7808300ae1fc404f8e87021a28f4333867105d6211c14680a9034e07d42f48ef683cf05746db81df1b1e020c02b87f1013e3a1c086804906a63bbc51e8037029e35cc0cc8e6f023e090c3d087e50f6a030426181e683bf05746db826500ae1fc404f8e87021a01241a980370cce19c42fd8e6301da39bc12181df055a207c1828e2d05760bac044822b1c9e053c3d087b5017d08ae0b381f525a60f8c8c583ca83bf17ec7318e6f02ba099404f8e8700ae1fc43de86670ce23b2c1988ce1051a4e240478e2d01ee063c08e814f028e393c705884711a60baa0aec0570f7a01346c68e6f02ba393c0a781df007a023491480f31b563b2c198819b0239077e01b809f1d0e015c3f8810d1b1a39bc121835300920574727814f0f421f946c7819923d1057604f816704ca2f041bb410d9dde17ec07180d701ba3a846db8d8f1b56398c6e68ecb1cde0a34670409f86a63bbc12d8e81013e038c06b8ea105ae36da04fc09f13de0d54705814704b63a0415d81df006e1e8492688150f9a184417a8ea0813f096c74082bb0bf6027c3e687b7021a3a8416b8db7134e03146c784ad0966398c7768e6f168a093c77d410d8496043202bc7c900ae027e28d89ee80af00dc7438049013e0574705814700ae0d4c3ce8eef01c603847508e4f04ca08aa1a9c43f0bee0dfc777415d82ba0d4c750415d82ba3b7c1b580df0c150dae743824507ee057476f8049102600dc1b586270f390dae2fb843f14660dac77d4627829e182e0df8e4e87ef057476f8e8706a63a8415f8e0c86ff113c4b98ef30e624e820aec15d013e3a1c1bf82bd21fe3a821bfce8710260d4c75082451dde0bd607186c505e90dae1fb82f486a709940ae809f1d0e012445a803706fe3bbc0de83531de6054c22780570f390d4e777872102321cc47768efb12e6182c12486bf0c6506f607080d71c9e06f46db409f9d0e0dac04f814f0382393a04fc3531dbe0cf43fc8057013e07dc086cd8d1cdd027e08681d71b6d015e2fd8057048609141248e6f1d423beca3c8e63013e363a1b5c33d0f920daa308c2650bee17ec11d851b86aa0cf41b5cbc51c1508b602482490f39077e02480471d0e0d54705409f9d96069413287e3013e46b40ef8e4f02ce03bc6c692571a1e39bc18782930662251c89f422b82ce0dda0efc1df1bfe07ba0e5cde9067a340c74385f703962f3c1148e6f065e29ba0eac1cb03aa0cf41a1822b1c1507566d881d4845706fc0de8edf0c2236da0eac36304421bcc0ea873528b62faa0eac26703aa01ec0368065096245120eac3630cce19bc0ea822b009a014c6b78eef1b6e13045038eec83ab0d8c0ea8bcf1cde07dc4d882470bee116422f8eef1dda3bcc39b85df0c8a1aec11680d7038a36da116c0490f3e01644c887ff084608b2115c26701de17dc8a28f410e6e44fc52a875a83ab099c2fb85f9087e451439b81691dde110c77693e10a7247c20e5ce0306d608ac01f8247009219bc33885fb06860cfc7058edf009e04049148dd903aa072c04e8e4f1b6e38b473181551c2a386c4d8922c86d70d8c11085f71b62146c705930f06860dac77d873517fa189c5ff436b86c610fc3e187371dde110c08c8eec84570d8c5e7822b0686382c1b5851b887e28cc77d87c30e6e146c77784431dd90dae5e7822b0686382c19f8edf06d6393c70a8de91cde0cbc0a88891048e0124926882f1b620dc270ac0d31c1b07546db4e078c4a3bea519c43f1466111c3fbc51b1dd90dae5e78dd9045737a40a882471cde07dc197822b0fee20ac1b54e03848e2f3c73781f704561fdc4158e071c9e380c7068de902a20daa706cbcf1cde381c7278e03048e) (ReplayFast.packedGroup 6 0x27e02b809f0bd2393a086c7330d9602a63938120813f027c02b85e71dde0384054815b021a3aca0adcef31dde113c02b85d1000a37a433383630e561cdc29a8e8b1c16056c77d86cb02431afc65f40a980ae174494d409f800a027c6f44089809a49d202bc5f70bf202a42a781bd037e158471680571c9e04842e281c5038210f46db8e0b1dda022407d81770faa1edc0038eee824317040544057800a37a402b81211de602a40de85c102e22674776850b02ba2b720b8c43f02423bcc05481bf0ac238b42fb85f91dde17840b885c5087a1182090c0a9000a37a40b285c10a8a06f409086670bee117c77d8d5b242a1ee20dfcef7037e393c2ee80051bd202a4378866f0ad606f401f85fb0bf224cc8cf41df800a37a40d08d8f1d6e2da4759804f00a235bc7058e87068626320dec0051bd206f444b8e4e837f02a433786f105a506f605480051bd219bc37881bd1dee15ac25181a102061fa46c741bd9dde02a40028de90ac238b46ad81bd25b63bca0dec121000a37a4291844f0e66015c0b8c15701f6056c007894d19b1056e2fb85f90a0a142c9f08eec82430484727815b1ab6329a0adc1211c9e02a40ad8eed0b820c2c779944f000a37a47458e0b0a1634040aec5e11ddd056e0908e4f0152199c4ce811908b23bcc77d8eef0bc2077a090c12102b6071c76f81c51b6e00146f48161027a199c33891f11d420b9c3ba82c102e22d8a0adc0051bd20584090866702b647c4368415b994e0f6c09e41218b8e02a6054815d1dde3bcc2ef8ca70e6e04360028b1b1bd102a60de8001021a05740028de90cde1d6c8f680a90b3e00946ff84a5194e46e495481be821b00146f48667021a3bcc0b281bd0eb646b436586d108be099c6c3859e821b3bbc22785230d7605740ad87610242199c2fb85fb0ed61b442ef810d05aa329c74387371b1a071c73789b11c9e090c0ab80e100be21c445b84d70f02120c3a891eb0b463bda0aec15b0cce05740fb8efb03bf1b2c0ef41f78cce1dac39086f10bee07dc779872b1d664e8413484591dda4bc470585211b4107de00282111bd10576390815b000a37a40fb8efb02ba3bcc108c16508be172c2a541f7800a37a43948b1b1d65077e2fb8d5682b7056c9a1813c8203040491441bd837a0484337856d0eb6128c0e5d1eb1d9106d69ab91b882b7072c2cf81df036a00146f486670cde1bc42e48af9168a056c65386430c821b449c18b110a421cdc02791dc82b7056c0e541df839606d40028de90cce19bc33886f30bee17e42e7859f0c2e48f49fb84df27c22da42608e2d1b5607140ed8ecb075237fc76f83871819072e0908ef70eb607548f581cb0aea15fc67141d58cde128a0e5caf30bb23bba0dac13d0a0604f40da8a9d0eee2a8a0dac0051bd206d40dfcb1b0e6906f62d08ef683733ee43c141b5824200146f485f711c606d4779845f0c9a19247a08eb3041609041318ea11d0e39bc0fb81b91b6e0afc02b814b068633941b787fd105d06e60028de91ada38b40b781d71c16052c1a193b8836b238c09080051bd217dc2918737220211647778eed0bbe06d46db8d6d1c5a05cc0eb8eed0a461bc433886f31c1614842858c3303b60eaa0dbc1d70a4106d6333866f017a12cc2608c628243048477b8c9302b7356c727815b0b3d05762ef8eee82b700146f4866f02c22f440fa4121822a0484573856d0cde35242ca84a319b504ce2c5858d19b904862b681150cde04842c5858d09463372090c56d022a19bc575858909462ac208ac56d0eb503e60268d6c815319bc9a585a10b3e009400084a517a246e204fc14900af3a2c705400f8a62513c29a40058266027c002815b01f205746c78e4f1dde02a475080df00ae3acc08a8151006e06d47798119039a3bb44e58e0b0886493407a800f105e04841b88d5b02e106d6099815b1c9e3bbc0548ea10cce1784368932c8267027c002815b1c9e067477b8eef01523a8402b8eb30cce179c099415b82b605746c780eb013e001433785e91dee128c0ef415b81523a840e38edf02ba363c07586670ce217dc2fd81f50dda01e40ad823b1c163a1c17183492545057604f8005031a06647168e4f0372015c04f80050152063471681991c9e05747438ea11d66199c33886f31dbe0b8c1ac82bd067e2cfa0aec6670ce21bcc2fb85fb037206dc0da82e706b608fa099cef30e6e1b44362872b197d02a604f800500ae3acc0a885f70bf602a46c78199034e393c77b80ef03aa3a1c12c823b0bd21bb2054c0571d6605442fb85fb026607547438259015208ea099c09f000a393c07c819b103e3b2a086c049008a097a04fc0571d6609441268ea1179e39ba002ceef00ae3acc0a880051c1603d404f8d8f022a04743e0800f0fe6038c0868ea11d0e359c681411580ae3acc2fd832f065a39bc76582af0439027e0028e0b01ea011c77780571d66054401b85fb01ba003c08e832f1cde2f3c702821d1d423bec4b9828d0d860bda007c0f5008e3bbc02b8eb302a200dc2fb85f90f761f0425a924d087e25cc2218eed08721414099833d06860fe474340059dde015c7598151022a00dc2fb804f02ba06fc41787c1037a00146db80450f3a1fc404f8e6f065e0a7c08e8e2d01e6003c10882150392363c1488ea114de072c1b68e011c0d07262fd85f9007a1e9204fceef037a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x365406b8d75010a07146c04085810a246a055c42911ad021604280e104be36ac026822b1da23a3405580b503ae02ba05ac5fb1cc639c45b48ded19c20a3442740af81c23844042825f04563a346d58ed10ce21bcc71883a90312076c770836106920e1c53b40ab81c217ec0428e631ce2097c1158e8d009a00f4046922901e636ac02a80cf0ce21bcc3f787f30f8202bc708934901560cf477082d9039e03342e683a9260102be768803d021204044938ded06620472055c05506924d22054d3c3025d021607080df1d49001e223924c800b00146ea80050bf24e64003408188122a7202bc5fb0bae398c4444007800e001469887332321001e00280810bf2021402b80071182367a003c0050102021402b8739000e0a4422985f90836115424184a11b2236646ca8d8900961cb42f080e101523a2c6bd8037015d02a66c8804b1b321bc42908d7d0a1628bc02c4085810a094c12a824f1d2e2f3c73240859d8a09441268ea9179e39e202bc085000e0a4422980a900ae001c06c8035000a11540558f0a80af001c0028199030e37e402b8e368157012c93c40a9810a001c39c829108a602a400380d9006a00140fb818708aa17e4698841b00f6120c05580af0096272c7458dea815f017c43893dc815737b40928e308153001c39c866703321b2c17d4085800e0a4400284530fb202a431680851d7e02ac22a8f0281570954003819901b200d4002804b266e1eac01a879d0f7a17ec2fc8d31083601f424180ab015e0024146811d042e17c2042c007000a1f64054862d0332036401a87390522114c02186f10bee178475c872d04aa021405a8eff00964cdc3ce87ab0f7a030c29281df1a6236fc034807d15da096429088a11a79030e08581cd1c2102d622a8004810b001c0cc800501b2361404284551dfd021604280350bf24cdc3d580c3015502a600380d9006a0a4400285f91a62106c22a807b090604946c28085030e02ac3d580a9266e3c0c2f08efe815302a412a8d22810300142fc80810cde50aa054c255049e3ae46c68e708103001c00285fb0102038406f825f1e223c34752808d1cc602d47388ed10346041c0548ded09ee0cc453540a99c2e00041158f110cde1bc42fb80f90ad6115445082108103001c00281e10bee0b5c229810d0242120c698845500d202040548f1b1e3a3c547858df909ee2b540e48215084604242688e3710da1efc09141c989ee2bf494f80f3039238da108cb0115aa15e457440a985ae0844040c005021a34c403b806908aa0b5c0038043062e020405481bd9c6a06146fb40a9831606746e7408185c6335c378845303c217dc08485370a42272c000808105be02a42c98d3b1a7e28c4314862500b102061718081033a06f2171cf19033a37ca16fc9650e663422086c10d025504060278100821b043400242d7820e001216ac81705e10b4e02580491d1106f60de8f068523055c0aa8ebe84bf038468842598de617dc2fd823904760b7c1ad42159e36378478541598bee286c10a81590c622f22116c06503e9030e241841a813f392c71c822b1c7a03cc6e986f10ce21bcc6fe811306c20d2440f93491c8e0e8c3dd87ef0662338408e83b516e5001e0038005013e00146ea85f9038a4e64061421d8d7e2322054c6670d961ccc7888f1d01523c6210ac5f7148a286a061cdcb0cce1b2c3998dc3015236fa003c007018600142fb84ad19a617e49cc81e91baa084657c873305f507de57c82fa83d33c542598f0a83cf348448a415d838e1daa061c00702ba17e40029399017a199c33785f708aa13047858ac301862b020efc5f909ee106c78884830942047c6ca41bf86aa27ba0aec007083e02f40ae41bd9e32142c70c4177876e1d620aec66f0cce130454a415b89b61402061c6230d962b12003c005000e027e6ea809e800f030c00280072866056c69885e900ee2ea20adc005017a010c37886f30dd6070470f80691a61043603d8d30800f00142fb8007021a334a003c0050186056c0038eff1c5e048406b848309423c1c6ea8f03089e174c26884d510d1001e06180050bf223046ea86f10cde15ac33380bd0982056c090848302ba035c22181c10a4205dc2e884d110da21a43e5895d000e44e47198dfb001244d20bbc1c70cce1dac2e7415b8bf2056c20d815d9c6203ac2508f11032e06447688ded1baa05840bb8f1508ba057439b817082ef3c3433386710de6188439386cb0eb61ccc65f86c11d4a0ab41e581c70755056e2fb84ad19a612cc717812109423c1c0cb81911d9a37ac0b0815b1a6105c633385f70c8a1f0c368415d84d24ea485f415b9baa3c0c333845d1e16049c58d80250e723ad405a872d03ce3a8a090c5f90835042602781090391030e0dd80051baa030a086c5c91c11041e2fc93988187001404fcd3108ba397c72c8e550cce043202bc1031a6201ec0934005800a37a40618e2d0206041c04f8ef700ae19bc2f58e4f0946077c3f4815a8187030c6db8107013e3bdc02b85d10bd604647278eef1dda062c003895d0241056e6c780c31b6e041c04f8ef702323bbc2488eed0966447a061c107013e3bdc02b85d1000a37a40268d6d1c5a075c70585eb1c9e05240ad8d8f0922030a0adc09f0cde128c9d841218fc207a2083c09f020e17bc02b4107813e19bc2518ef7000a37a4083875b1389) (ReplayFast.packedGroup 6 0x283a021c2d913ca271c0fb918b039201bc03885ad0b6e006432487330a46073c021895f2222258a0e7c9eb22222822021c06f00e216b400c86492316271c02186a305ae27cc51c8a370816073a00cc5b70392006400d801d00e21ab493185b309e210d48df938506ae187a16bc4dd03ee271c8c5806f00e2192439984d30a4644444fe89f1082627ea12cd3af1b5107de4e381c900da01ac037807103ee25ac48682590c9e0b5c8c5895e85af072412c896905b225b42d6896312c218c433d803f00861804389840b031a412212cc1c905b225b42d689630df60b7c4af941312c107de16c825914b216b451d81f705be28045108707282507de12c82d914b216b451d893d007e010c0378071197e193c33d8a210e0e15ec0fb898702360b5c500840b08ce15dc82488790d7e125a16bc1c900d600f4020806f0b3a40b41ac41f784b224f416c8a590b5a28ec65f8a210af601bc038864f039201ac02080430612256417781f714021674171914d0bfa44320fbc03d008607da12cc1e105b2279437d838708160964a0985ad069a24b212cc5b300de01c4327840b00da00fc021854905ae0ebc318825906fe28b21d7c40b007e010402191712092447477e84f309ee1c8c194888085af010c16b897b0a5245c21c3c2df13510d361a6806d007e010c03885ad0b6625f42a48a2b02360dfe2949044869b0b6451285ad14210b8e01f803d1f06409c0d3915685b30d344ef8743039201b4035803d008601bc038895b138e1a842f9837f129209b434382d913520b8c9fb82df136626e44d589bf08d2486c9f842d985b2271c1bf89490d0e07244ad826d105a17cc4e9874300da01ac03780710c2e26cc4d5942d114a3b9431086d286ff0e1c4df89c706fe26a434285f30392256c3508743235a4af43ad83ad133e166448c82770cca26e21c3c2d912e2274c0e4895b0eea276c8d692bd075a229c4cf89cd07aa22fc93088fb11b50dfe0e4895b00da01ac01e804300de01c417193f7136626e44d584dd08d246b495e83ad133e24641b6c3d5065709dc6da43178af63c4a16fc59d02e90b660e4895b069a277c16c86bb039201ac037830c85b31ddc036806b007a0104037807105b20b7c15c8ec305660eb44df899f04d624648c5875b07aa26cc4d48599273a26e216fc777007e010c4ab894512aa462c33d870912a2242c4a7811b0b22102c16f901d0b321b0436288ab12a50b6601f804105de0b64521897f041e400c18b8a1285b300f4021918b05b20cac1078979122207dc4bb432b807e00f44c18935142e27e408d80a71e610b6601f803d0082010c7b7910920060b64053832b12690b6616c89ec8657102c0538924816b0cac05a436b839201ac01e804100de09fc1acc30d05650d5608d92ac814b1a9405243538e0651221a6c7510eda26bc03089da865b0c4c16a4317823624ba16cc91f023625da12cc93b023626120f1c6830e06102c2c792c48393078412c803f0032005c02182d9138e078c4a489b70392274c48c899f12e21d6c3bb811b137e462c2cc89a91372060c205831683c7078416c89c70e0e01b4035803f007a0104021832d13520b8c8c589b9137e15bc0fa891927ee26ac4b8820f02363fb40f1432d83c2271c4b8879512310b6616c825913be01844d7431782e63f8a17ac68d24a90bce31b873285b309643ee89df05b20bcc4ed42e3807a010c17142f3935209648c5878885c711cc2cd84a885b3277c0f082d913b6271ca2689b885b31d6c12c859905b10b7e01f804100860b7c205911b208e083c08d890a85bf00fc01e8957126a029c08d8f3e85b31e244ed42d7930618c44c242d58be63942148cffd1ed20634843425f8d12422a12cc7d113c9094e9c9855484233ffc9e8908883ef102c0538f7c83cb3cd47fa81871fbd0786036806b00de01c44d941df8846483a0e4c3c30391075e67883af132d073e262916e839309ec617417b80a2013c37a83608247014402686770cd60baa08fc11f096618aa009c5fd00264cca090c2d503d904760bc83251205044615f82f0821b0524242410b91660792083c749251d04061908112816b0cbc81d40af8d0a4dfa02ac101010a01546fe80af019e0014202866f1c22035c6d193b11c2e128c0fa81610169040604280551bfa02bc00284050cde384406b8da3276217a4251409f89ea0226088851e80ab015405781010112033c04f4101819e0014202866f0de2128c96993b1263e00042b589c51e22035c6e3408980aa02bc067866f0de20224969931f0002169ca2585a4811301542f4808881872e643b68b968113015406781f50112359c68180af0186015405a86670ce22b4c98340b580ca1bcc01e86f1000202c42d0922902f6044a044c0c300aa02bc37886f3016a022470b8113000217a41be40c3912e015205acbcb1b5e035c752409f8bd24cea02ac0af010a1bc433886f30bf602d402a8e5501ae038c6d38e41045602247318dab02260ea458d8e471ace524c1a68b730772298a02ac0851caa02bc04280550bf6027a05ac0af010a01542fd80b51caa027e06b80e31b4e390404480f91cc6073c04f40b5810a387405786710de6395406b80e31b4e39041158e171b5638f40008e470752076c725836106920e1c5ec4089807a17ec2fc8088815f02bc06880dd010a39540e28dbe815f)) (q (ReplayFast.packedGroup 6 0x186e3348b5a8c2315b426e88f91076182c1d6860f8ba2153c8d685a08c17094c1c886e1286d1806439881b0e16046c1c4936309fd17c63a486a50cf11786237938301d2382426045db88e2100a2ebc3430219174e05c80bb004a4ac201cc035007200ec01b900d1e5a128480445b7869a1c2c26d93a484c309841bb41f38fb606c20f8c1f103e601fa2d9c74109ba44543cb45a98e0a49a2229c3d708a5163e37383928b131c5c8cd457d806a00ec98245778e36108c34d846909c6219425c41cb839604cc6a441f9829a054c7ea4017802e07e22b5c0171211159600b85a88a97005ca3e4549802e3912270c01709c114d600b94188a67005c9f74477802e11da298c01726ed147e00b8f008a37005c299450b802e1e8a0bfc01702fd140e00b89f48a03005c2b244fd802e38fa27bc0171c9113d600b8e1e89e7005c6de44d5802e366a269c017116112c600b84b089a3005c93344cd802e4602254c0172461125e00b92288923005c8e74489802e470a018c017006101fe00b807e890b1a8421444538452114a240c24504a244a204dc09b090111863808ef888ab005c3778325064609fc23b4453a43e48ac957443f847a481412e873c8873052c09741eb8e8207aa184c74523c9093e1848256821b03ec0864013849e004a0bac31502e910d601c87a888631a149e744298e2e224a212c7452791106e5778004869b161c1a64223898a088a209c74f23f5075e13881d682ef1a2c0bb41338aea04ca1ffc66b07fd0fe62fd946e87a30f4443f43f78eea19521c4c70b07110c86075933a827f0c8409f43e18e0e13f21edc7471d4d0f1e3a087ac875f15fc96040fd8e8a03f21d3c69509990e2e2bd93f887130c5497b43878e8a22e21bfc67f27790dae00b845f04ce4a52155c2ab109d0b5e16b83c1077e2c3a117c71917d21c5c645870d045e32fa1acc6630cc21d1426e91e5285d0d3638592d4819309c413b8b2d16ae329464c874304f64acc660836b069a226444f835924c22fa455191ad075a0f0c6098b9502e60c541c980c90cc232dc38a91e518f50dae2ba8aa286b3227c9308b95257a0c4c60983d30bb62a8a1a6c0010e920d3462a935918d23c4c63d434d88ce09ec2ab816d154605cc60983e307860e9a064d17d083e08d435889d707d2333c1758c69017a032434f8f6d191610c41714111848a43a4088433591964db47724331a47a185c13386a908de4c6425180ed080a001491d924306090c268db8637044e4e2a14fc185053d0b8e00b937708f50b7e00b91f924810b6631d856885af3b5c53340c18f6e2114060800d08490af607a91348573112401d80e102aa1e7214cc12f10820f62123c1410a41088e2328695097107861238343026b0dbc5e1813483930b0415f9130818b3f0c7de82bd1f8d02d6340826d05de0a62041c31306d20782016c029005a060a037c039259901ae00b807f0a66099c39a4041802e013c1c4401d81ae12cc062401b8e0615e4808927280331a9431c86ca802f005c4ef8223129207244ad8971077a088c0418621039201ac037801d061a006400b801b008202d417789c70c46083c4e691050d5a4c943b583c707c208da041c971003a005c4ef822312920ef40414223839201ac037801d061a005c1b583c9057105d638283b3280502d600e89d280e319dc252406d85de2002030c77d250100fe19790ba803b25c416c89e500de01b4030838105c6271c4ed803f00de01c43258175133e1a9c0e4801b003a01c43bd8489137e16dc05a938482eb1a0c0e4895b076609dca0292ab24ba49843bd856d11da26fc0ba85ad135215f44dc403f844600fc4cf4223938e088c16b89cc844707244ad801b00de181c11c830913160da416f403f8d4e1d2c00e8071280a00fc3bd89cd137e18642db80b58b6610d201fc1c912b64aac13b89c7007e010434e86251606088c4a486830be61d0441c83851186465423180b50cf20a84922430987c20e2a171c01713bd0b5e353801d00e20b5c30c4061802e018216fc2290ce907de0fb85df0bc63fea0fbd04d0bca3ff200bc017235900f60cc81851e95005e01e801903ee4fec00b89d283ef00640e4801b003a01c40fb86ad270a0b5e2e685cb086907de0fb806f007a0eb400c80710c960b5c35386cd05da07244ad89cd133e262c165c27705950b5e0fb803d075a072416b89db12b627344cf860f13150b5e4d28cbf13320a5450e4017802e276c3bf89be83ef01bc036803d070200640e4801b03ee4ae418e83e10d5a4dca0fbc3c3007a07dc4ed89c7139a24644b8898b12921bfc312831306d250f20fbc06f0392006c11b83c3105a00f400c80710d5a186c368864e810707244ad89c712e225246fa89d2807b020c01e41cf863a0d82041c019002e01b4037807107ce1ec493185cb0c921514399403d80320724035803d008201bc0e783ed27f61dac186866d010507863848334839f0064037806d06ee1cdc00b80710b96151205ac0b522b60cc4818401985b2279200bc2d903ee462c4e3875b0b32078400b8a03003228fa021c229243d00662f388cb0e66226c310912c802f00643ad8599235a462c3a481c9002e007435385b709021b444168001115900664e381f723160b6400e806f00e2010c51289ed143a16b42db8019140a286421b8649098a188c26991730846) (ReplayFast.packedGroup 6 0x1f6489b824b22251f66126825122190e5626e83948f0b07940cf87848faf2fec1eb8b6e8fab4b9453342bf831e064c79541e5901a0792004c2bf001107860a581e08f8305240a38ff08f7f468c66a47bb9e423e7c0c68faa8f733ddc80b818d21211ede7918fa1031a3eb2088d04b2086044480947ada15e423c08890b08e5b1eb43ad85ed02d207d42e580770e591eb62dd873702ce1ccc0ae86a70d5a1ea66b581f48f4b1cb43d1c5c10b3d1e869b085cb153115c6549857115351e7e551879d953a1df45534789954a1dfc54e4143828607723c1c4a90f03100c018476389c643f49b047618ad6104a39ec70b25851ce625491d68af315e49e9920720091306358906a813319bc33384c0812b025404c82e683fb07f41fe86f68e5b05a42a2472b898a36921acc717062a0d643894729840600c2302c5f3041e1812391c7070e1629b2389c1730726499443346fb9fc242040cc8f508c1b18341bd46ef8c424eda193c027064d1b9e100823a8dc305cc12946d59f62431415f90ce88430d0c21046af8e321c5438b8bf48cff077406585ce8cf7133c6d246779f3217947b44675831a061c7fb466587a60e3a331c0e900fd196e32d8f3b01c23caa32dc0dd01b23fea1afc04f00a20d7a193c025064d19562bd86108c9f014412e807e8c230c5426e81731cae18020adc4db274a056a1c7c173076247641c7447788ee3d8c86e81a51fed11de308819b08ed0a4e14985fd165118ee31d86c50d8242da31dd0990d7e427231bd1b3040518ce34388a88c6305cc9c8462d8fda1802315c1730729110622085e30bca45a2220d0e70bbe4392088c441022118a69d393a9030501f603e80790a89189e34f8767255e189c38c8bf48c37460c3b3458f91ea189a20ad18d246a05cc20a85550cc6163a050c70b01411846a3290328c1f0c2444c439184ee0f541c8460b80e60dda27bc69d281d11de7fb819f1e6d096e11b825b04ba1cd221cc40b1fde457a1d7c11b014e0eba20cc7b124c6440c39a4283862a0b5211ac23505050ff622e83fd083110ce13d930c821b03640c3810c885f0d040f688b3087110b61d4934f0de60c9423b44158aea2b421edd453167e0f4c5a14395a3820322054c335238e4442005c89b113e49841ed4009848a1fec3da80bf0012002c054428782ca4efa141c6af0c3e10bc06583e905d60a1c1418531006204ec9dd433987aa4b3a127c4670afe154a112c71901921e643a1856f09ba154c32d865f0ece377c47940c98ee2032427b8fb88193089419c88050c6e10cc1ca84f716b619a411886d3182e47bc1128339100a18dc05284f7019223e45f68719264231b4198824f085e10b462c84150ae232cc8b391190bfa45aa219c39509ee23e435087670e321c5c5f68c170066323a1cac43309ee23e41ca87670e322fb21cac3950ec60ce440282210c6e10cc27b882917da0c6c419834a872b10cc27b88f90c4e20ec60087190ece19741ca8b0088670ce427b88f90c4e10cc30d8cba886710cc34f8339101e09dc401860a886710cc19c84f711f2189c4078cfd0d4a18dc402866904422d844e08895244110ce27b88f90866183c35087670e2e323a307c33909ee186c112c4f7044910ce19c84f711f2189c2198cba8c1713dc47c862710761a843b386e11dea05cc580433989ee0ce21cac31b02e60e5227bc0c90eb50e3e0b9838e819313dc30588a7019223e43138c788c1703243bb8c7a871f23e441d838f0dce182a27bc0c907bb1dd463e43398ba21d8498e422f814a18dc20f87330a46143a112c8f90c4e32ea064c60f11f2032411287771826189c3bb8cb707ba2d5c11792ce844b032419c877702e62a8a064c33911f21dd4313880f019213dc314817314c2184455282770d42200a064c0c9067205b447c8775104217442a7859f0b420f0c31582250c7118ae26f853289ef23e43ba86271822229c60a40c989ee18ac3bb85d1067213742b6883b0a9e18b48cd86e118260eb4064838c8c5b30940b98ac48c571ddc26e856d0c5913de19c88f90eea189c27b8611114e18aa314c6110c5218ae5d58aa48c2330440b98aa089ef0ce40b684dd0ada23e431384f707ba4b1c633944517cd13de2a785d111f216841e187750c4e20843a1822518ce2cac5aa93f108d2226c3d78cac867317442a785a111f2183c2a7856d28be21cc308862b0c6617442cf874f0eee1dd441083c30c6218ec8ea839d09ee089645382250e0e0ce227bc9d715462e5427b834d191518ee26e856d0c2218ac3bb862d0ada183c2a784dd0c2218ac2e8859f11f218cc31883c30eea20844538c6b23361b5419c4631875a23e43bb8627196e18c4633863987861d3c354846f247a185c133830500ee03a49c185e1098234c440c839d238918ce2a785d10b3e1d3c3bb8627050a0f7465b86330ad62062319c3dd075a15b43138c670c63517c3eb84dd0c4e466c36a8b9328ee2a821eec3dd0c520a143a784dd0ada1ddc2e8854f0c5a47542cf462d98d208bc8cd43dd8eee1dd465f85f7050a1d3c26e856d0eea17442a7876107ba167c8cd881926210f762d086b10e321c5c9e28c8d0bee0a142f88beb0b3e134411a83dd08f518ae47c87750eee30543138c11114e304a314c6b126f50ce65ac8225172e2cbc55286a10236083c1dd87670dc20ce2313c6992839))) (q (q (ReplayFast.packedGroup 6 0x4349eb816b0a8a461c099882a839316844644133902e18ec0e48185057d043603e86bb0fa2468c186891f0e9604cc08687bf108e171c12b8769054a4e6c8dc42a580fa247c3a582a5235a1d6c1539350854b01f448f874b104a1aec2d086d50f3d095e18581dd02be246a0f5cca918c6324c1a98c7482231c0c0f5410d821a04cc2e384ab0b4204448d683e707890446185807d0ed64d5422d854502d61062086c133051a17342e384ab00fa1aec18587d123460c3448f87db0e421fe43a585230b422094281876903b2076c1f68da908be1cc40868071094a0acc8ed825707fe1e1401a8147102620ac15286c5022212047c387ad1c9a43141a18892854b204c46d87bb05d200f425990cc821b46b46d48731051a247c390874b0a4612746868679054a09f42199385028e204c41588d10d8a0bc47c389151fa2404c79d8fe706860432468c8db007a00fc44a45038ed619b49aa845b0a061062255c6bb0fa2468c03e830d0956129c3ad84712732232604f88c88fb71f6c9aa815c89eb1bcc37884f490372364108818b03423ca23fbc0df0fed114640d845090572434488436f8866095c15940fb82960dbc41584b5178a04bc07d8fe68ffb1ff4627481580ce01aa099c5bb102a171c2cf875f0b8e1f4435d91a300fa23443a5830d123e209409948d18bd61efa36acdb90d8a175e36a85d69183234446090e2907703b403548338d8a20ea3d9c4b30f651fc641986c10fe122063609076902b205444085e7061520563ad88fa8fdf205436087ee91f716ec3ff88819102249447d86bb0eb605943a588251ae209941bb92b7079124960b285e71636246e883854491f722043a585bb00fa247c41248c99236232227dc4fb091a2ab236ac6d511f63fea074c04d01d11f0615692ca885f18ec84a90571fb61cc43e080f5085e424248dc6c51235247e35d85f72626087236ac6d50bad220635d87d10b7601f48d1830d110216ec2e3859f0eb604ce2cf86bb02661e7a48dc6bf22ad23268a986c122ed22062dd87be81d303a403542e9828e0ba401e87b925d63932361cb6508462d7a15fc8150d861fba0e5c4d50a621cd4327835c826704cc0e585d684230afc10845d7a16a413c0c290f684170154708820b1d1a395471885d71d7100460088dec8dab06740c58fe685e3120486c86d511120bc2174c03d0f76416c174907a83971b146dc41c98c76205c46d81850d824142062c1c9018a072c8a3421d919208743608ea48f5b22040a781850f5a3eb2449d0eb08a2224c7fd48dba13240840c290ce902f43e440b41a3833a068c0c58fde8b0b161454b41a58b0a15bc64e419f834a236c798819f203106968658f5d034a3fc248cc3cb0355244e5bc8b8916ea0a545cb48db8332066c7bc48d380e20b9a04ec4750139234646888d31f1e061c85548d18312068c46848a5914a244c0d0819d1e6100f646d803d030e3cc248ac18503323d52454c8a91f49244e7c08199204924465508a9b152a15dc54c490d953a132c54a490b8ce22e8a0e5c2c9224504ce09981cb0b2a160466d41138de61bc40894909831e422247dc19121091fe603480650a891fa616487e88f0b011c3fc42bf91b23fac0c38f3e83d307a46e541e58f0a079415f93f31fad236e01e8fda90a33d340cc8fdc896f12dc6c088511af606146bf48d38342062c7a748d1833e3d62460cf6b0326422245ccf4503323f5245acb0715220ecc53941c983920312459c119013122c61d883bf182d229686988a51fe10ade33882b685470a8c33c47fba06a061485341ab91661fec4588f2b03563ffa459c8b3033e066c0d18f3e91674bec0ce81a11e6922c60d492ed1ed51fee7b092ed1fe9051e3fd814688af115c21d42a5854a19e2455c18d1ecd22a60cc819d1e4d22960d38f5c85bf0c7c16f48a1898a315a44bc325006104460888fa0912b2e1c2658b8e9127234486c48919b2e31b2444c8891ff500fe7f8803f2191222686c832f218122060258049008a3eea01ac037007600d479c4813902622023fcc04b0ff1051e0a38fcb02963fca409c0df1025220640980e301b63d9a43fc4cb099e311a42cc85922ba41d41a1912e90b32164838833f20cd21661a083492251211e2e685fe892f211421b41138226125a422c5f91b0505460238150908300ec07088409053037c07091549037037c40d445188a2206a3fdc14f1051092e12582512179114607187fa889b11342248451229d2106224927882a301240228fa6828f05440a7814720b9198e0268662889b4554226914881a3034406e8fc090771afc83748339f061afc7bf4813902603640708f7e90273d7406e90ce81af204c7d780d11eb9034e069883301ba035c78f48339ece03447d840d381b203840698f22905b45540039150905305540a48fce90430134072807e903738845fc8fc0902f433c35f90d4902b409c35f9020902703640698f20901f27843b789e88fff1ffc3bc9440901b1aec6f78d130ee63312401c6bb037306e447f48018d624f123ffcca90efe33120a9c14f02a51ff62628c6285e3492c17847fb81aa3ec23fcc0451f511fde06a80db1e3d054e0a9814720c1055e0a481571fa5001e02580068fe72c9c1778b5085731ef415c47f18d8a3e6a3f7c6c520a11fa61e7833f05c22cfa3eec3db16b91f6e0b493be8fb3) (ReplayFast.packedGroup 6 0x1aec02e80130bee14ec7a08005080a51e440180710f82169c2df8e731e3a3c446ce9447091e3142038c005080a19bc03884a280bb172402e408d811a2e3a02ec5cb01ca1d6c2e087db0026048407283c3055a167c40887490a7614f4074805d0fee20c40168bad26a90176009881102420ab407283c30e9220948f1856d075a074c36a8433079e0c4402e80e0824303943a491e30026204428c85150d76191c07a853b01d20f14085c785072e077207dcd251955039e07384a681ef11d406640f58c8e47fc92d854c81cf11c49ae40ab85a20b6c33c403f8e9214f4995806b003e060a009c013007e0872038c5bf0b4100fe00986f10d76238c0728001007e1da41e2403f8026039400086bb0f3e17dc32293972552193428c81f5007e167c05d85bd042238c46ca820b030e395201fc01301ca146400086bb08be4aa49cb864f0cce37542fb864d0ce2259c70b82e50b964c3c09e82f90eee3a5c5e38be2802700fc0dd801280bb1ddc2658c6e8027017400986bb007e05a43d4405d802600fc3cf845f0f4a1464241879f007e004c0b4888f01ca07d4073806326721cb43a4863f0e62181c02e85050daa04842e480fb0a2a145c8f18071175a12741f980f5051a130499380ab0d8a1edc1608b5d0eee2d42055c7bb0f7202ac7ed8f3120421ecc80f40ab8156042c0c68895065e3dba07ac6d501ea00cc1e240f581ee19e41ce88448157415c84b9099088602aa038c07126aa0b7c07a4121838e00fa085cf7f031a408207dcf7b0d8a42b47c9818d207903de358861305f21eec3dc8f7b0fd23dcc807818d211903d69aa88d322c50396023879e81bf19cc25240d195962b1c545847914f900fe4158519007d03061ed91410fb902366068c930c2231d201fc79f007e023428a85c10f0a023c2d093310e92158a046c79f0f461e7c01f80130a2a17041be8785005a1d24418939926a900fe3cf87a30d76004c22f879f01ee0174398853d0a0a17042d0874923c603d404681a9007e0974410864903ba184c0609350811b14143cf801308be14f4398805d01a203dc2e085a1093e12843a485170b92478c18885150806172c2b683ad01be236c2f2808d03ba0f3c1cb80e1992631d460684dd0dc1023646d80e10bca1454026808d03b614d42178185202e140c5f140df828e1c8436280df03ba0394090825101f6078419e813104ba042a098d013030a423a090d0a1030a40aa072cfd1030a416206fc0df0d8a013441080e51c2e02342ff81db048209740e5828d05762164090877717dd042e06082011da64d4207bc79f00ba120406840f584c60abc8d840d18b961b52060c35705ba0a9201fc721007e030482d80f72192108486140c18e421b1482f90d903c2431202ec82510361d342d040138f3e1e8c28c80132672042c009805d09064b6c3f785050fe203440dd863b27ce1eac3e588d680df235c06087cc80bb039c66a40478b821682009c5190026205a01bc5bd0b3d004e3cf92db0fde042c0a4804701ea141446b87cf0f921f3425a87f510921064098808f006e033c07088290a6e4c7c75893d9002500de96d87ef006e1f8402e91550bca07b202ec6bf00de01742268343105901be35f879100de092412b9121055e4e2a098c10b0a0a4b6c3f788d7096a1f840984419821614143cf92db0fde235c25a87e101ea04c436286c11e2e158499891e2868712849e0413182921fc41a191e881eb205c96d879f0a0a042c09987ef11ae1f3c3e487f5109203d406780df01c220a440984512762385c04693d9237a004e241828d2292004c12b40f58216141407a410b9066106207ac0f5029e042c098456fa54a329a2a5c53106b51156379845481bb110c06e41c38386152a17ac59105e90e562b7839490a31d149f545f18cce242a0abc14f02ad047e2fb85f081bb037408f450b8e9e142a423c04b008a3f22415c5cb0fb5206e3a488248ffb2a943b98aa885f31aec17c87770fe51fde28c81dc8f3f172c3cf47dba8da1eb66539343235d1e7e3ad88028b1715d42c5858719991e163a792828ed31d3c1cf85650ded1d2e54e9375152d0cfe1a0833f20d1092e125877d0eee2c2a125caf50ede2bca0d4c24b2176093486440f79fe203dc83d41a38e9606a40d18fff03123faa0d1c1a3032e3f5a0d4c74b0352066c484474b8e963fd40d190388e9706a487181852155084643f87fc834f213c0d541918422206c0c88f47034e3f5a0c8c19503223caa36acaa90eee2a72281cfcd0682406a081d2a72605036e081818281a3036c06844ab8eb60f2206bc7f701ad121e4288187030a3cca240c4330d8a00f2219c4331fce24548424433886624540c38f3a886722ac7fd423b876a0ee4598410d821a16ec185423984760fac11c43438686205a20cc88120d90d0e3f881990fdd04362dd810c85d3348453341c9a72e1cd2086c1c90e6204340e9807d0831096612c8734839304340e987d10b8e0ba4047876b0cce1d2c8d181c923724af49a941c98d7601f490e81c885e301d41bb42e985d204340e9876b26aa116c944854485d31f442e386bb00fa468c186859f0eb60722086c5bb021900fe01f86c5111106a60d481a3032241fa15fcc7f0ae631ca152c1ff046d095e88786bf221500f601e8486821b1efc03e86bb0fa2468c186891f0b8e17343a58523104a)) (q (ReplayFast.packedGroup 6 0x15b42e7807d23460c9c187816d194a324c6428c0d0d2610a431986b701290c9e016859f06fa1d248d187f900024cac0c184f1011e1bdc06f9399064e116c26a873482ff4eac8d187f902da1efc3a685610302159c0bf86c10eb61be43278caa8df3501c47289188c9f303432783b91951193e6428b510e2e193a360c75b03710d1e6498c8519520224433879911d60d1a35fcc93190a32a40448b2710ce1e6436d46758706324c64280890c662272339cca90772303204ac383012a0b9c0c186712655193e32783388cdb1bec33a8f63030a3cda335cff31ebe063483e464fa31e0e42326c461252519260a384611a2d18fe2fa8de726521c5469c463b863631121adc31d06b518ce6068cab07aa2d42315c2111949184e33586ca8bb31c3477445bda14a40cc0c68f888b17043465245858da606e201fc7ff007d15c60ab81531ff9158e002840512cd153662c8c9d11aa323a297cc7b0a4a322a28bc17b09a9145662e852518bd0906a3682408a0f177c82f45038bbe3ec224ec74d0abe1714a0385fe81b7023c06d43c1862a493a1dac3b507820ee458c43b596720ed461f41cf839e30fa215c42b19c6505468e43b7951e2c141db8a5e892b2dfc5388b0507662a3a248c07710d512360028405091a1be42e7448d99424a7463a44758e2e1c645f944718eee322a226cb211652102c58e44438b1615c2141c747050510be1e18c710a5e3232210d2e51e122c3a20cc7771729100e1d88b8687ef322c3bb8c90878714b42928c7c86070c0c5ea439d99522a741e08b2686af32a454e83bf171d0d1e2308ca086870b5c5538b3107762e6211dc23b162e0f0460b433d87e20772181c5d90bba175487a42e585ca16342c38c7e85cb161455342df8f320322038c64100e10b766548c0d07662e3a06fc0df26aa20c216dc8b920c50b46609817319310afe4548fb4854b14246058be108f2326a131cf75202a066486340e58166039212ecd65187a11e45fd4259800a12542468d9484af199c0b886ca84830fdc65f41a9863a06a41ad41cfa8022ef20d4c16b06f24e548c88491039d06960d282be80d7110c224916c80c3117c369403f80c2330200dc5c10352006c035801f00c600fc00091b90a7627da035c5c100d507860028c7b195e102c62a406b807e01ac3ad41a98eb600fa035c53b003634c4333866f0a7a167c0d4806b0da106a600d85cb027a00fc00080130a4606a42b5851f060e07820d4c01b0a0e00fe0d489c3035200fc29d801b0a7a0eb4698866704821b2c3108c75195232841a38c4e835317040d442418cde2924035d38300d506a62d0801b0a7634c400285cb027a1dc463f8cb30816075462c40e981d21b42085cf110bca397201fc013194a006c2e58fb90279006e00d853d0a7603a401f93810e9e145428c810b23c503d626e8f04807f172c2e0853b0a7a006c0d483c5044a26841e487490eb60c0c18080f5102215b4074803f0fee0f3c28a82590d9222b4231891d12ea0e3c4dd40f58352006c29e853b0a460f1411289431452172407a422586020c0c03f41a98b8206a200dc5cb003507d66278a9d18c62d445c78b27194205a6232829c822319ac368401b8b82006c019816903ea0444803861718ba0f0c3a183ad0d3e18245ef8c7317122c8463c8c7708d21b4418985f50d0e18cc3cd86ab04da2d2a100c705174d04460fa801b006605a41d6852302220f0c30b82010e862e1c5ee8c6118ca2c7c38583130e3213742f987ed0c650806304875b0ada08045f18c93171e082e65187191e260c4c2fa860e840318241008c9717c22e345928c950da20c4c31986ab230649fc5a742018e8611a49f8889b0f320324923820107ae2c4c3d78be4840329840508b3a822305a40fa81110c2e318c3b88c6c822307d400d803302d20eb4304809f04022f8c6548c93171e1c6418981108403402c78988990ee22fb465d8b990e3217d4189830883eb3204a388cab0a462aa464f80a1173503969aa86d0811b1184341842511d1006e0b483ad0402006c60385c10c1231e438a8a9718e63ba49238b4a8037006c07285c1153a1d6c2b683ad011903962e080e483c7046c6aa40e582d2006c3ad856d04020eb42cf861701ca318454a8c050c222e1a072c75b0ada14f41d68523078a078c0fa89bb0da6138405980e51b9107d69f8879901920f549068a610c222cea0f1cb79150e0284605401b8402401c2e08169075a027c2d081f519522a746498c0d19421c0c0b9868308c2078c0f5801b11d2313c3548463070a47820fac16903ea080660c85c1195632045548587075a327c3088b9a83eb1dc464e8c1717320c543048cbb0bea1c54184889927e2172463641698b8205a40098523035200cc0f0cc7b19322a8c6528b9517d202841128c6907ae3aec5ab41a980260eb4255856d0351072e61e8d1b1a8e18445dd41a998f6304c64c8aa30c222e520b4c0131985052660983d516ad051e2c98e9d08c22ca2098c4dd0c5504868c7833881eb283452689890142170452040e5a6aa19b496882b281c3195c89940719096138202ec3150221004e35d801300ba01c43ff800101e901c602e80130a7614f403880e101ca16fc7ca40e58026017429d853d01c204f435d85f70a763d0429e80e911661ddc1088dd71e29038600284050cde4e0c40a8d8680e3) (q (ReplayFast.packedGroup 6 0x1d3c2b5811d07c6501c1448030861315ac142942680c332940dc8743028e1a4c3b98ca7257a32145c78b270e2e0eec18f8c9309c61d6c63a856d00c22f8c18983090ece0f5c5a8832711324d842a98c6308c61d82193cb8f05aa3282184c8f511e64b7c1844061a57a018428f92b50e660c9c08e84010ec2173a193c621164e2e3c5a88df519410c7e0dc8147257a2c9c5c78f91189e31d43ca8ca085ef11bc3b0403188fe11f4018417b87be147c95a817b0a0100c60918030828f30346558c85028e1c5c63a8c93171e0cec0b983b1062a1c2c1404147828e32aa057c707015d051e642814728360bdc0a38061063e0c9617e80010e920444a03431f8c664d0c65391ad05e60eb45c78b51063e20dc45f42f7990a0bdc191d343194d0bde0a38f9105ed0c7e3a38c75171e328c26d83150e1618fa17bc2f72836051a17bc2f7028e0c7c07d800104f64b2491787170e8e1d6c8d6876709260eb447984db231a4f8c5f18ddf171d0c7e0a3800105ee09ec96482090e2e1d1c63a8b8f189e328c26d83150e1616442fa862c85ef15bc642814716a218cc3ad856d235a0eb424984db171e4c8c30042a18aa6062c2ad42879446487a140c4e30422219a11ec3150dfe08463a3943a840305cc973416989561d7a0a3cca9181a19cca088ca7028e32ac63a8c8517c6164c9e341478e8206e4339816907924a4c2f98683040245fc33482111a72347c5df8d6109b6051c18a871b249d08460b48741082e31d45c78c8509b60f040a342018c6631d45c78b510b2605d20fac221243d05fe26d932e82d31c0c100411987ce498a080c4870cd502ae59c8ce319f22ef45b881691ab1025614292fc81271aac2ff406180c20c2a035cca727fe3292030c061021a01ac3e88ca50f6246b41e783e7075a2a742e385cd18c6324c6428c0d16a211a4271832a80d701842e3806b0f624fec1e783e701262a7203ec7b1100a02949d9802f00fa4802049cc931952303431d8be280d7162c030ca9d195602543df874302fe02ac03091ad0eb64af445392db0ff2468c035859f017617142af84b7248650240fa406b8b3614cc31c85ce80c302ac0bf80950f7e01ac8d1807d0202024c0c881650a8a049c08e830500c1024e04a817f015601ac08091a30f7e02ec8dc809306fa0f340d141018f7e16842d3855f0232040414384a4823316842e287f90b4e14cca04856d2346148c8dc802923964ecc23a80a502320f3c3b3839d064d04668f993da82030f340f2406b81561d3c0bf80950f7e468c96d806b0b9e168435483310322123405b406ba5b601f43fc827f24161efc2e2806b08e614cc453823d020213340c89193055e48e405884ef09da1ca2080c5c504fe482c3df92db00d6229c22b87f908e601f42ae8101096e475c08c86c91b51046696d87bf0ff21714035827f114e115c2ae8101096e01f43a782110565040613f84a10162176c08082ad269e225c1d4410182021b42035c7f9051a1aec2d3842b099a064445385d7055e0ab49d8845717f201846dc86d3108e10742a2873125e601ac0a287d905ed04063a786670d4a1bdc22b832506461e0a055c17f012a1efc08085cf05021d243ad89b50542167c2a2861708de057c98384af0cfe046405542a18eb646b43a480010b3e185c1508818850304042e7817f0b420a0474787bf012a027c8d180bb07962302140c17f0202173c2d080950f7e26d42a281650322068c0e7c2ad0c2d06f60de8e5c8203073c8d683c502fe073c2e28f910eb6229c20b84570aba157c8d683ad0ff21d3404a87bf00024b6ca0383b508aa18cc33681d903b60fc49d781010e6a1bdc18f828126d21e0222ac5c50abe1d34a0394090aba0eb4156849d00c21b4c2a286210dee057c18881dd079e1d9c47b88f3070a497c8c687c70d864d046158c1d1dca30ea1dacc1116da04845dc41cf8f7e02540e792db0792068a0e7c45507960ed40bf85a70ada468c2e280950f7e4b6c0f291f3114e105c0e7942708b7249c723432791ea23cc44187930c9234dc67c8d5f08460c9a22ac5c502fe15b44538417241a073ea04863305ba1d9c479918d0f2619340e744178e2e1c546994211a64e1bda0bfc0950f7e468c03e82110b9e05fc3a781b925b64af41878ebb033e36e401e859f23e647549898133194905fe10885cf0372506c3a48001235a1d6c1d6859f26b205fa1bec287094508461088f91037104861ea8121117d0c9e69b84171a39084603e91a3012a1efc10881b9257a02ec18792db007a4cb421942118b8a468c04a87bf042202ec96d8326867b033419e43278c5610ca108c1b90eb64b6c2b6855f064e130422b8ca5042231d46318c85171e328c08d842320950c9e63a8c63190a30345c7863309b64abc8c1860082ff324c6428c0d24e22d4204aca9d19561fe40bf85cf012a1aa4193874f0aca0df422a91ad0eb6167c1d091d288ab05b41ce834686fb15940bc874f0d5211548eb84010ded0c9e0bf85cf012a074401683270eb6229c2cf933d08de484a193c17f02da0c9c35f8c0c864f074c04a817f03a205b477183570cea303204ac0951955067e3f98ca4812b1b040bf85cf275601f48d187f903a2074c3df837d0b3e11bc04a87610aca0c3495e8537033e11bc46284a4833f4ad4193819f08ee1fcc3eb43278e924a0a04ac37d0e92) (ReplayFast.packedGroup 6 0x15ec5a48317247e180426e857b02e60ec418a870b04221c3420b436d8b5e0db48c5843a885733bc2158cf28877320413b921118b6327c0b98acf062a2e6a215ccff174a1c441c3436da3160db21e0c70d070d0db608a85af22f20f041b683d50e2e49bc05183d5255e23dc5ce885d1765105e5b38b3d0e2e0c5414043cb8ee6326a19bc337100e489a1e0c3c118bd0e9e3b98c6a87371c440a343918b720222143ccc91cd23e146478b5b090a327202ec0890b720172141c5930b2a312211ac801046909e638b871b1979017604485bb00b908065a78be1192e08a41438d7680bb0a0c04485af00ba09e46648201182d07d621185f509c63c3c7b6825f113602f4135925f03ea0baa100cc9d191e31b434f846904021e649068b31117632ca13cc5af04f2302c6048c05233a1e64475920d162e3a746034279872209e46488c6f233a1e6436d920d166507ae0f58460872350e413cc2790b020e4462f86310f321b6c9068b22872305cc2c083b910ce1e6447586db08c2483459442798b5e0e44641827907a62f821c8c5af190616bc63083c905860ee43558669192e108c36886cb242a0bf49b5843b222e0e6c5c6405d80ba0e4460b437d89c61c5c2bf919b0846138c2bf837d049d0e4602e80890b5e33241c88c8f0e2e31b4100879911f20ce45ad43919a5a2dac38b833911e648d4195405d811216bc02e8391074e0f2a200d21f05930b2494243918722100420b8c90883b1b8c36e86e50422156220bc581077231bc1e39360880350e41c8c3b9080216040b9876d0db20e445ac44018b5e0b0e3b68c9a80bb022414185af00ba0b0c1e5cc39186a30a42c0919d0f3223ac273846118850b0e02e8c0900ba22f42d78d530e2e301460584e30b0211a48ce919b1136497c5a18c0f0be61a0c46182c3243e229c608405d8b5e01746488c6f0772327c2c08201078f1e644758461196901761dc85af00ba317c1b6cc83169a31c423484dd06d9017638b83b9078e2d3c59d805d16950f1e0518ee917190f0638b8c611dd22d221dac40b0e790e9e3b68c14873b1db4635408d862a0232141c0890b760a0a13ccbe1137a31ca05fc4230d361c6c2fa84e308d2080444d88990e7e497c44184bd09720e9c74f850f0a261af4264862f110a109442887b504f202fa1bec89b1eda497c164921e868f136c189870b110d0a0e1418c91191e0c7e3b78c8a850702241418cc909ce330c637867d0b5e327c1a98c808507022418f8282866320346604283982e16bc97f871706562264659828317310cae636820119390c7e18f876f18250c7e1dc80890ede31ec6348caf0d060d4c2d78c98858b1c0c3828b8883d7238491f88e70e82138c2c08658828f138c0b9823d0401028e1d88120811b046ca18408b8be60232044ca9d006300c404583e70f6200c4044808b0b8e0f9c1f285cd257a498c3ad856d19261d146528c6319462d4459381eb08d21a0413693a31135022e01885cd0062028c9fd85c70f620fbc0458c848147028c2e680308147321401880a3028e1f4404540a3990a00c416280a285bb497c44182dc81470fac2e38c93194a30346318ca316a2138c051817308d2108c13b855b11361cfc92f885109721af474f42c5990a00c42e680310b8e0b141f683ef01150b169318030811730346498c6317c62d440b984e308d2502c46640898062022c044824987ce1ec20f5cc8526c2318a08cc4e30e22108c78787631136497c3938e9e811700c404485c707ce17340458d351ac6351c68d8cf709b61e5c44d889924be220c9318d5d0e36108c9f2921f1776144c1888313044204b41b08bfa811700c404485c7013e173408c81eb1a6e292c6a48d1d25fe33e46af86951e2611a438d8423113622643b18f6d0e7e497c441852709720e9c90f8e9f0a261af4124888510a21ed404582c5017d07ae33e80310b8e17341ab81ea85bb4f7c90f4119823200c2044c14700621f4465482dd181a324c0448b8f16a20c540b986d92841051e2e3803081471a5c3488b6c806300c454e40618e0a0efc3ac83c711c2197c9a340319956051c030803106560cc41a39343194e028c3ad856d114e1d0c64289c319262c9c65185330bea1a645a8831f04da318c12f86871941028e0308031065646b419883ad0eb615b43a886bb02da4d0c6428c93164e2e3c3c38c7509c6219c45b811b0e16226444f87eb109a1f7c27f81b1035a14ac05181ec868f0cac0188f948663051c95e832b806201840a3931d06560d1c1ce83cd0a860cc21a3c32b006232a40b6839d19262c9c2bc8c74865700c498e8061028e09fc195835724160cc619888a719521d0c64289c319262e3c5f18ca30a66138c382831316a24ca41eb858e866332a46428c93171e16a4627432b82da0d5c1a343098d0e083c91e86170c420bb44d68cf084bf11a490d936081571c1412f403180c2051c01885c52686329c0bd875b114e02ac2b5855f248500c60a3806100620cac1e68181262a329c18488a70b8a150c055432b86124c54653827f0b8a4f3445380ab96a232146318be308a6328a018c14703021714030874300620f349e58543281211d419580aa806309fc01893cd281211d4654832b96a22e3c6278be324460f5c30d88e0864f0f5c3b3431fa35a229c31c41238ad604741f19243270e048c25440318302))))) (q (q (q (ReplayFast.packedGroup 6 0x1a9400c86d10d964c1c13381f11cea3d820a3cc6d0ada09fc0a3808704fe15fc2718c6d18b211a42b692af11e648d42ad816d17da114c65d85f70d4a475c36889e109a20ea4156928c828f11a438b84e307be482c0b68a0b0ab6148c44c88830a22143c0968d97114e06a2056c00d058601840ad80ad18da4d8444d8b5b01b311a43a28b310f5e32ca05ac6ff02360a02056cc6d16b64d8444f87df1136497c39f83850e2e138c8cd83cf0f322264234827f1382153c3a2874f13c22e64043851f2396452c90583ad02da05e405688a70d4a33148eb86ff07fe08cc39c8c590536188465986850f4e0b543019125058e0ca425d848f036102b665d8d97080100361618061001a02ae2bd8c7e801b0b0c03089c10e8a0034055846926c2226c729830719820f342458b5b06862cc40a380b51d320a3a055c06118d9003638b82c309c601844e0815b04fe31b48cd8b99001a482c043cb5b07ae2fb2006d361113e1f7c44c884d113611a438b84e323361d140b683cf051a2d6c66083d717da452c1d680ab18fe046c385873d09fe06c40d6852b0a4e03640f687e3147a2124056800d010e34ac20740ab8e7e131425d82c71a5632ca030c15b06a60f8c14282c301560bbc9ed83cd02da324485c83110c3a16043a284e300c246743cc8b9b11d60b7492c871f162901862718581174a2cd45f8868b0e3e0182177c2c306a602ac6488c6f241a46743cc88eb0b020db45cd40ab82b60d4c1f182850586160418f93db079a0b5c0b680ab27221e6447584611722496459440ab85de048c5c380ab188d0c7e1c38359241a0c7a1acc581233a1e643b788eb241a0d621c3d20d05dd0d4e161835319222e6c63783bf0b020f1c8ce436d9ad244ca1a9c2c302b60db41c38c5f17160efc63883530d06321a1c3c58109c61c5c3b68387233a466c44d873f24be0e940618b3b114e0b9c5c943a5a33a1e64475889b24be1cfc2c083bf08c232c4453839d995a108c90f82c916a50e1e5c3871709c61d141df8705073a2d244538c67076a2f741ef831d070e0e9462e827f02da15e458f43b58d420f5c18992511c490e1e1df8581241605b42aa879911d61184632436d85860c7c2c082ef233a1e643b788eb06b32e548998683195d0bbe3b78c6885cf108c20042dd91d61c1489986510dd10b0e04482c30b5e3272161c0892872056c044876f0b5e31841618c8319320b741f183df169e2f8422983ca85bb1c5c17382ef114e325c16e8be108a62d3c90683cd02450b764538c97063a272463984db05ba118464a42dd884623a416e88e685df1a7c5c682e70e8231342ca8689244623a44709183255e313423282ef079a024459280a728a10bbe39f920d114e2d3c64b842327460b1c25e41f58e8a1a6c0fa42e7877e16bc5c6429b8d4a19e49ea8618850314a407a4143817202ec70b8025239601cc0a142718d620b9a0adc0890b72002a046cb4b01462e2202ec7951929002e04485bb00160174044808d185230d461884db0b5e30e42bd8f13113221348c58c211886102c39e8b82811b002c604808900ba002c0ad8271011a301c140918b062e2264426857b09ba0a6c956811b16f6465c5be429b983e2e041da8c408503309c8c58c1b232e308a138c08d18121c5c2718c05180e0c5c2bd889b1132497c4418c13045e30442118e9f238e1d8a0adc00b011201748c58c051806301c26285910b5e302c465889b10b610c460741478d020bbc136829a811b16bc605400b811216ec02e808906da002c2d7815b028e4bbc0468cef1a16350c6978bb127da0e1c2bd934502362264426881d09fe1c941c4414786da002c2d7815b028e0f046388c8302e613749a28b8b044e1c34646422787620c543858210828f0db400585af02b6051c5c48b8d02e615ec43383591132220c4898b972256107c211917d1725051e38b836d001616bc0ad874707620c540a3870b044e1d6c2b6859d09b6326c626852907c23252113c71702e615ec140414787621c5c62e8c73028e31f2104c27126cd056e8c581690ada08240ad8d0b1a5e115c5d8415b8412056c5d78bd3174a2ed48d688a7268a0f145e6889b0dde089a0adc20924221d1c18a840302361c2c32a8d5119be229c6a785f50e361bf40ad4403882e349a104c20908c6100c5ca8417a35a48341e2440384120ec432a84550bea32641e5c8a7192d08266388b89017f0ec418a8c5d0d3e1d1c63d8c730d56229c937871318f20f3c32b81f480170db405f85af079602346778d0b1a8634bc5d88695052a0e1c0b9934508d22fdc387800b1a82082459b408da5de100c2158b9b0e8e0ec464f817308d215ec20e808d198d100e5d78d291a2a33a41cdc3b107350f2e6408b9b2422195464f40bf86da16bc2018473082e100c3498475079605cc9a284690af6002c21483d30ee627645978beb017e082465c44758ee631f2239c36d0b5e100c1d343c199ce2e8467683c119d5100e0b4856d080631c4231cb8b1906115e1d886548807506c1ac91ad075a100c5c48b8d12de503405f83d3172608245ba4403a35a0eb418a840308aa17cc33087131929115638584db062a1c5c3a3862c88070c5438b8c7302e60a043848c7686b3100c62e8b8718c20d6462f443b98ba2e1c58f8c470f2a319220bc77319190db62d7836d16ba2d2c5a78b3b09ba) (ReplayFast.packedGroup 6 0x16dc64040ad808202b460c8b9b062a0ec43a38c910e9204f41c88cc30b8a327c2ba84e302e6094c20a9127079e231c44c889f24c20e4ca1086570cba2d7406593591d5e316c17684cf0d8e32d40558623046a32f2056c041015902e61089126816b00b41af81830276152a056c39109ce332460c8b9b1922163418a85c5193e05cc89386d90f320e4c47580e08137174447f4041a57a010402ec0ad199101061c885c504fe1d3c09e85d119922e6c6488c9f0e0a49a462d881911fd00660cb80190eb5009627184dd18e100661c8819702b602242d792bd03420eb42b6859d017200640b691ab24120104012805d227a065405a81431136226444f868d014e216c245884d0fbe126424d81af0afa06c4263814f03da1f9406c856b2486026c08883f305da4c2c14b8d5504de09cc4a581170f19036634680a7093607cc34f8743035901762f380d8808305b42d787430706229c0208c49188e2e146258c4d18a60c5c26e869f0e16046c38b8429227a17d421183471136226407a8de70e7e497c441852b06320b9c14c851280831c840b686bb0b5e0eb43a8838300ba44f40ca889b113e1e6442d87df11f210ec34f8041057615ac9218e0f256a189c3c388fd116e20fc3f583d903521a340538499036206bc263814f03d901060ca889f0fbe226c42d913d0e8604cc34680a7093606c40f181ac8033065c044859d0ada056c2d78041004a17a400c402598922e146258c4d18ae1c2c08d913d050100662ce82230ada16bc0e48e8b025604a40398025023a384c066843b03ba0e6408f8018844702ec3e0941700ee01d436986a50c9507262ce856d0b5e12dc2f380d9227a02d40a1868d014e088c92192c70c260de4310810104620c5c19a889b1132216c42681c9093508c65c48c7d06d22f7a111c143014e1a3434f8743035a0c5c44d889910b6213424d81f385ea07266588d5506aa321a0a1cb0f165e2c8c59082230e160a0205acc5f170e31ac05a8c5c81b32c945c68c83193631cc053811b0a523cf2020c0890bd2065c0ad88a7011216742b685af039201040a19417079e0f8c1ef868f0d5e10ec06c8766839304ac58d927d00e6005a06cc8f3246a006462483171899006602e8019026501765928b8d00ba31ca020c7210d7616742b685af0ea21e1c2f389010866214c0208c49188e2e146258c4d08d21c2c08d80f50cb6149c26b40418e421d4435d8787116e1fac47e883f096a10cc25b88a70b5e0e0c06c81c905760f8c92186ab213e19b408886131d5a48541ec826705fe138439b843b035201040a284c7014e07b47b28f431ed20af479541c9a27a1d0c099843b0d3e006433681ad062e226c42d873f24be0bd41ce8c86835b31dc5c4829d1695006634f868d079e0f7c00c86af207e2d2a099cb1f16462c34595869f06f903666308b25171a31cc26380a702363cac4678f3c817316742b685af257a06841d680b9026603640b681f3032a226c42d877318d62cbc9138c5681b315b409985e901b104ce5ca8c8b193231ec66580b5197d036606c80bb0ba61f04248813281b315b406c811d02521dcc1d388a1086503660d68773074e11d4597924918ad02e62ce85af257a06843a781c9017205b48d580d884472c3c08d8b2081b316bc1d6859d0462068406c822284632e5464c8b2d18aa0ebc63d40d98ada1d0c0f9913d032a226c44c838510b6220c1188c47163a31245c28c4b0d02137438b80d918a61ac48e6918518a108c61189227087508c61188b1e83e731845928b8d189a31cc91380a7023607ca111c59d0ada16bc0d08743044616742b685af075a06b40ca889b10b6122c21d8231168e2c745c2806d18a108c6913844d06fd06b66308b25171a313419b8b4e817317a43a781c9075a02e41f18903258e050c33683110eca179c39b873306c64e7c3238481172a32645968c5518f6029c08d8d790f1502e63a781c90ada0c1c1188143017202ec1e78397005200940d684f102664aa437b4231860e15b43a1848104472e546458c9916ae2cb46348c5518f61a8413680a70d1a046c6bc825e839304ac58d81c9020906b66458c9918d2341c2c441a197362ccc3ad859d18b632043ca8cb4832b44f42ab855b0afe138c625418b832a06840c58f4c832b065483e419da052067486b4195832a3d7a0d4c7190e8a2c3c5918b1d16520c4c27185f30e1244541274197811216e400641478a7e146a091cb8d17c20da464d40ab97de1c7c05540ad877e2e6a055cb9b065a32d2006c0890b760032030c26d06f500360308cc900c20b0c0ad800d0156323c056857f241a0f340918c58815b1c5c27183e30e8a31b49b08899241a051a055c061191e018416180ab0e2e0b0c271806102b600341f18745015a31b49b08899028f0f345cc90b906220b5465940d988461832056c71709c604742b587450e9e31b4234869f26c2226c44c8b990e7e497c66089e1015a316406c86b1252e1ce411883fe81b332ec6cb9378815b3304111841f1b2e45f45f6832d196500360308cc900c20034647401984da11a43a280190dbe1b8c8c49320803311a43a28f0f2336226c36e8e5a801b0184161815b011200340568b5b09c631b42348147079a006406c80871136510c2a14019879a138c6368469255e23cc91a855b054205b40ca81970a862fb42298cbb13c2)) (q (ReplayFast.packedGroup 6 0xd34439886f2306136c08e8717255e02dc20f8423015a46b411783c51822028c9068b54815b1ddc0568c13196e0f4c8be8be8823b316c8d48cb481eb026c6408c0700321c5c046800d0eee105c63d409b803201b4006809b0a5a03d408e80a10eea320208ec775193d03d639080f524661dd428440f5a57a1dd407a409b803201b404d857509c6036444c884d11060d346408c7d0e2e1a7c3bb80cb18f6108c1178c78813701b400c800d0136331c4ee8c7d19360d340c0887910e6216c8c192af079e4af42808b2f233220f462b409b803201b4006809b193e31cc38b80b70eee02ae20f84231932029464b409b81564af44538f9104f2026c1a680b710f2108c42d8b2b2332314a055cf91257a03d43bb8c55165a02ac63d40f59902316c59980ab869a469c8cc409b964231e446f8c4880fb414c87d81991f3901b60368015170e00642e38c610aea1d1428a8c5d0e160d3408d887301ea48fc32f9127071605b460292b717ba1c7c04d406d8032005403685d10b9d01b600a80190ba24c4400a8b87003201b463787170e86317405b85b70eee107c2fa8c69014a319a036c313062a2f740bd8c048033003400c85bb0111006600c91ac801b01b45c5806d17320054006812f0b1a01b403e8b930e36108c34d811d01962e3203ec015001a01b405585d10efa1dec5ca8b9700fa0bca097c01500da2e1a096c173185a4994a10411f8c1e3c4a036c06d191e0efc00a800d0b1a02ac62f811d19061df464587b107ce0fbc6438c0901162d3208ec5c70155038613b91fc80db0054006811d0156047c07088b1182e0c542e3806d193a0cac7c284e3113e094c93083cf28420e4c9318b5b0cae32ec35a81f481c30f9c2e3926300da32746cb8cbb0e36038208fc11d01560054006858d0efa04b43e885c7023e0f3c097919d0267226444f884d24c20d34a358c06825f2d3c60581750d063252096c3e70b8e047e93187b10ed6326465b868f01731c6c05c411d802a31b41df8705002a00342c680ab0efa31a49fd87b117ba171c1f38c650e3e0c4c63081eb180902ae0558b99002a003405587711735038634d80ca81b315d49b040b98846032a055c015001a174498e8015001a02ac05c8771191e370444880b718fd032e23493610ec6226c2ef9364817302ac00a800d18de324465e8279084602dc64040ab802a00342e881b9014a107c17280ab0ee2323c63f8717016f0d3443a91a081570054006805d1922332465a846111ce21341a68c80810f021c66440158b9a0052020cbe117ae0ec4020409b862616da020c57509c60c540b980b8802b00541c8804119221dd4646404187220054120804101361dd45cb8b2f247a31f4310834d10f20e146788cb081370e4400a82410ba24c743a486a9008204f45998cc717360eec2e28c9f0156316c40c826b013502ae27185750dfe14b438883bb11aa029c6d2889b1132227c2f2848b10ee1f7c36886cb03660bb43108297065e1cba04dcb3317360c2465a4091a5ca10845bc405ba8e63262020c041002a0e442e8931d00b61dd45cb8c8d0e2e1dd42e8931d257a3054051920d16b1016e00a8391198e2e6c64885090e224b8460c83b10b8a327c2ba84e302e608f48934041802a09041c8401587220104048801500b61dc430b923d05da188404d83c5235a32cc60b8b9903ae2cc204dd23d0c86229c35486170bc211bc3b0830480b7024400a80410722026c3b88617114e2e6464782fd04f22d6c051805b182d026e354846f0e9246b400088ad0c2d01b62c685751939016e26f86a90e9e09fc91d85650ac6073c2164015802a01042388390802b026c1c880410e2e1714048846f0e8612b403687770eb646b464c8b9513a22754596852f18f615b41d683c509c6046c1a685470e161d84439887d10f604b407a8b57247e21bc41180c90cbe11b4235928b241e081c1e783d70fda05b40b780150f1e0a245f4831110aa1f341ad8361025e4a8402d8607084d026e1c880410e2e1714048846f013616c43bb92bd193205241688395015502461c885c50ba23e541c880410b8a02dc06c809106861dc42a68c171662227c7c28315041102461a183cd0ee2174473985a3193a31642a68b31014e1e647c780c9079e024205bc3910082032c2e280e1016e045e4588b7907722e6205bc3c90722174473985a31db23b6c35487711b8a305c05b8ad9050d03868fb827f0e9e171435480e107be147c18e8679026e273c6e289b509c208947db40e18ee232742a6808705bd03663b88b98819701041c884710b8a01041c8841901961c5c22187771826326416884e310ce089c63d40cb80820e4404d85c508324af40658c99165a31541dd88d5014e119c44d848b01b22d5c75d82ed052e083c65740d98e861a8414e8cae81971ddc1c840ad8e2e0d3443987772306304c19c8b5681570234603409b872201b62e881b880831714020813d07222e6c6488b33193e01b4354809b235a229c1e280ab18b611bc92186388157235444d86cb070a18846788cb48137138c2ba874516662e6c1e68cc924b2239c470923f224e05b40b980ab0a863062036c3910b8a327c020809b235a2ccc64884e3198619ec62d846f173604f41e2841316ba32041dd834d10f2122c0368cb480830e440208c19173632443a38315015a229c65e82790bea) (ReplayFast.packedGroup 6 0xc69888031194e30345a88cab0bb2324a018c0310eea2e5c64d8c150aea02fa018cc9f16ba2e6c60c8031117d036e09d83c5054e002c2e585b500d6024c2e485c10252074c06d926b026a0304091819c825304ec1e282a7001617242da85c10b96068404981811d1607649358135018204a20d0c241194e4ffc12e41818126077492383f0827746b402e406b848201aa09ad311054a142407d84690eea2e5c60a866517d5017602e800b0b9616d40dc40b5a6fa0e8a02ec00b0b6a01740ef80b527021cda05ac00b03be078c02e81eb0b82027c2d085cb034207240d581a703a6023c07682fd060204ac05a8033270e08dc0d7813b0e6d02d605a80c080bb002c2da805c810f37bc689833080bb002c0ef87210b82168404f81e300ba06ec0e081c703d6002c2828181039e450c839813522c1017600581df03d6002c0ef85c1013e16840f681d303a207342e581b903c61c84282812b034207cc08b834306ae01740198ee30ee2021a0f9d14320e604d6128813483db002c0ef81e30b8216840d181eb80361cda0f1d2db0e6d00fe3ff803f1949024e30b80930da1077e00581d78b964c720e7c11725b20d0a0e4c047034506de023819083333d4c7f28199210505d60ba82908367178c0cc867683631bd40db41af809e0cfc4ca899a835b06a41b782d9047d028e28e80a2830b17942f18185216506a60ff81fa8257494c8b04129a136048e0918575015901ce095812900e6086a0d0d02f21b6066c8ac4195a2f615a411f4189a13e07749d885330bfd02b665380ad171d055e386871917d505360ab814c830f47448618243217504d60a58134826704cc5c7412182421cea0c1c903050a0b8413886e683034564817818f214505b625484a280fb09ec0b682b2801301f40fc82db057e00241314135868204d2055c6f509d602aa0bdc14102720dda0a9c3c507c6067a0a6c1530ae205347e5417582ea3cf40c38fe882eb06640c28f568243048479781871fb104860cc81851e9102f605e812082e743d48768ffb09f210320b7c16f21ea112c876416f889e1124877416da5323414170411d823a43820a7d35511a503de9fb80f70949052631b82b2826f3c9409b8fb282872f8c6558c93288a318a09dc53d0a7601fa09bc1991f4503ee5c780fb1956318c64980bf181904ce1d88c0c825f42a47c6818d206d04b687f8261237504863fd90de823b4b7485440b782f202da07accd11c8d03868539035031a3e2a06ccffb20be43b446b90f50f921ef47df40bf88d20e3a05ec0bd0312066c7f340bda10a063c7fd40b782fa142a056c36917c502ae04783a30305029e62b836917b5028e22c849681430cec483409b80ee4d6a00ac31b002902362d0934d1f1e0634855406180ea182a02dd0191ef20634849404382c24192020d33b02ce0bc2012c0630459006698391f0802b138c370400d8e36077a005c019001601040068015004a2e2c62f87b1235a0fbc1f385c7078a2d340468c828063499461640258ba2002c020800d002a317c6488025191a1d6c8d688a7075a322401892bd0086312c2cd85ce80872c8c38a87430d3e2e2c23284c323321a34053885710be460c430938f10121d9c25d826b058e0f3c05e8b4d24d60bb414b820f190d00c64538c890e2a46b41d68b8b18120f14090920d1699009602087751921002e020800d002a016c6418c5f1916010c018800b23164af40128c4b0e562c8a021c00d0082010c6468c8b002a317c02d8c831716018408687d10e662d34310808d16460eec6fa8c86811b4af48d68c09075a01b618a812c80c301041fb4043808600c42dd804119161dcc648405b8b8e01041fb85af0061010e020877f1915010600c806d001a0234020809b171a11a406c889b1132227c39f925f104e498402d87d116761a8c0218b950996043425c8737083e108c1b18b930d5a498c9fe861f079e0f9c5ba822116f21c7c18d834a80871f4459d88a727f62e4c0218b7480b72e5c3bf8b950f620f9c5bc93fb235a1f445ba83ad28690106046801900da00343a4809b00821f448d683ad01420f9c95e87b10ed6498c333810500b61d1423480d9113221341a68b4b18f62c8463c868100c1016e1838c9918e6016c08685250236408a050c7d10142028c06c8899113e2134930834d1696038460340a398163264639810d069a1cdc43e836310460e22050c7d10f62229c9fd83cf014204cc06c40a18402302a020c09b011a006403685d106160f0c052804107ce1ec494880a10efe31ea020c3c3014a01041f687b10efe028a020c3c3014a0de402040a598fa028464d40418e221bfc020836906263b0475e85b718e60e6c60340a39932304c1cd8cbe8137171c046c01900da026c0468b9b0d3e1c5c0518b8d0aea032c3bb841f08462e540528b928147026c0468b9b00da00640068b890e2e14943bb8b950eb6229c2cd8b93170a108c7788f70813700640468b9b0eea2e5a046c06d00321744006809b011a0c2c21780a30b0e0d34439918301561c5c3ba92af016e30541e983d5083e108c5f58b5922fa32e2055c11b0e9204f460c8cc70e8e0c54a1881051be1028e1ee8c80811b026c00c806d002a028c0468525069a02844398c9f10de1c5c3bb80ab234102366408c73180e1c5c2ba808d0eee02fa051c00d0136006403680f51f22))) (q (q (ReplayFast.packedGroup 6 0x2c2da8035004e006c8d681c8804f002c01a807d0012385c2e485b50b82172c02e850500861d3c019805900c21ccc8dc80bb04d24e7c01391ad0eb605ec0a293090ada12840ee8039079e0e5c1f1825b25ea0544228807f09b2050c0fb818502de061c92687cd11ae141c830407f9b5a2d1437b4059801601f400483cd0b6a0722021c009283601f40414035801616d402e8043006200d2021c16b244a0e0201ac009078a002c004807d0b6a172c05e80910f5a177c08e403180660de2004c00b0b6a170401880350086002495e800102d246b4016801b0e66167c9cc80de8013010c0058035006207440e681d30376017475b85b50b82172c02381070792006c1cf803302fa09fc2d0809f1b2606e47718009055243fc03285650dee13f417981488013035c45281ad0011011e2d081aa8087002c01885c100861d2495e800126564d7a021c031006a07440e9805d001616d42e085cb008600cc023881f0b42027c0dc86091dc648140628b5b16ba1dc45a840478066018498f827f02f2023c0e681d30b6a17049c380ab025a01946d680b70b4205b2021c035006207440e981bb00ba3adc00585b50b82172c9af83c9022e043c0dc82191dc6168404f812b1db2438c31991e30bc64592004c2db00120d241314035806207440e9805d001617242da85c10b960de40198035075a024c03540358016172c2da91ad263900c600585b50b82172c02e8047006600c40e281c7006a4cec8ba802501d63fe402c8749235a05a4021801b0b3e04fc25f807f07f2091c29a84a907f6129203fc6f509fa06a423d405981d60f24a128dc9037100d6018805d001616d4a3440318016011c01985b50b8201f409f80830e92000401891ad02d20eb400d856d0e66167c03f809502ea00d4034845d086612942ef84a903961b1401e93350552469201ac00b006216d40238141006601f404191ad00361d2400081690b96170403f809502ea167c399814d0ada0eb402e8721012e018c06780a3006a076c06386330cd900d60a0850503ba12fc1a8834f275e054409091c509fa09f410183fd055200d401e824500b2111422581991f2e0634820409780161ccc02e837506e6122404b8246812b002c2e085b50b3e006c399856d075a01741ba83730b92172c15782a70166127c05886790912091c04a809780ba0dd41b9800b006616d42e085cb09aa025c28b409580d218f427e91a50d7101fe00585c1008e00cc03e8083006205a42da91ad0036167c399805d06ea0dcc00087490c82028404a804d0cc601fc4c980e503fa0aca04ac00b006216d4023803300fa020c8d6801b014205d439986410b8205a42b683ad00ba0dd41b980a3012a01fc11280f08147177c21940a18062002c0238141006601f404185b5235a006c39986410b8205a42e5859f0ada0eb402e837506e6208405981dd09aa025e1e78095136627a44dd8131134102564d18981142a184451a40318016011c019807d010617242da85c10b9646b41d6806b241a00c2041c00b0b6a0f240e4407d96360172036c00b0b6a075a023c00b0b6a0174020800b0b9216d42e085cb00ba011c3a492bd00022c6c1bc8a5300c246b40b4801b0ada1ccc134817b0b3e01b403e81750866177c07d407d854e02c49a8833d0d624402036c3790b6a46b400d873304d205ec9cf8061257a1d242e485cb114e0c9405183f1067a36b40ee80b107fa03da023c00b00ba011c09c851906f24e7c3994047801617242da85cb00ba2c6c0dc8047039206dc0c483c8808f01741bc800b04320f3c58d85c90b6a17042e581c9008e027c1e4801b037a0e5c37b84d90606050a02ec05d0016172c2e085b50b9201f403681c5038e01ac0418033235a0eb41e280939dc600c2041c05d0016172c2da85c100fa01b410981c7038207140dd85c9012a024c04181830339025695e809281070a2410980ef270249dc18280950d56240c17586cb0dea3b3c290407d8e6e006c8d6406d80da020c005803300ba172c2da806b0b92170403e803105fa506a03ec07d026500c6018931080fb025c3ba807c812f2e5c1d88c148107020c00585c90b6a17042e593110a12055c90480a12686329c5cb8c9b17d631f405283130236047c2f18dd08107017400585cb0b8216d42e48093257a01ac03693110a1204448d683ad0106427c04b8101015a1dd405f8b970a66029c2618432812f17243a48e8b03ba025c1d586f3020904469c492cb003e14cc0c04093834204d203ed211183101b600585cb0b6a01ac09d83ad0b921704988807d00660f149068031806218cc0498c9f16ba2e6c0368c1881271dd460a83d516b101f600585cb0b9216d4988806b012604ec2e085090222074c0e8807d0252060203ec3ad078a01f406080308223002c2e585c90b6a4c44284806b012617040918135030215ac08892428247048c0c541a18ada05a2049c00b0b9216d42e085cb00ba01ac0498033257a385c094819d8a124c440c0c0bf064504a61f180da817f1a7c0ab8775017e2fac1938b5881b70a1493540838016172c2e485b5262200cc284869f02ae017495e85c1079e1d9c47a881d017e329c5938b8f17c6020c65040bf91e648d43ba8c9b062e31f2049c00b0b9616d4035813b075a170404980db028202fc0ee9331101502fe00585c90b6a17042e583cf07d2) (ReplayFast.packedGroup 6 0x7405580b70ac600a43338671235a1b4439a8e050562179c0638073235a34845cc877d172902ae6c680290e620874524800301462bdc0558af0819f00145d38bb7173d03360028f1d1cee0a4c6ce40c7971e32a4650888d164d031610e80a4817f00744214097812e001205ec005143e27fc2058a50803b0074053c003000a10140ea80a0814b001456b8af708162ae200ec029003a006e29c801a803b00744928028803b029c39a801d014a0014202866f103e129405b401d805202f400d80a504ce1bcc22f8671017e00041e283ab25c6007437585450ff2057c27a401d8002099c00e856b060902fe00284050cde0f3415684a50b4d02f605282670052117c00284050a82361c05bc0030141029633386d1014600a400180a5154502d609e824b25ad02b636a8aa2814f00a43988d8d0006199c36580a3014e02ac0528af68157001420287c51a8a17f46a540a780062bc4052c0090da9028e2f380288097012c11582d280df01bc52340a19c4e0012014c4090052000c54e409f8ce20ac43ea409d810a39540718e40812f24dc494840b124100a60148736812b001420294951da2362c6d980dd1d9900a601485ee81270adc33886f3024a02341d4810280bb38e41218e3c805301748d6802900fd023615b8005080a19bc25294951cce2ad4534820f14b901fe00284050cde1294020c5af0b4900a601481630e66007402e91ad0e66000c93e913f008100e673384351cfd007633380ed003900a62e8803900ba46b42f78005080a19bc25285a50ac23634390808d0ce21bcc1d491ad005100e601c873280cf3b5476e841b1bc500e602e80030cce46b4033803905561b44020c06d010500e62f7806700ba023c01c884f0ba200142b0826900061c842fb804105fa01fc9af85bb03a603cc482813d07b637942a88ee680ff017437986710169019e39085d100ba0234379807f01da19c41d491ad00061f5402082fd0b76019a046c0051c8e3b546f184071c51019e2e8800300ce2474a44407f80fe020e2dd813c80ff199c368805d235a000c036404b809601146dd407d800a11242258f0c80cf04f41f883db00cd018666b8cfa80bb1cdc02e873304d217bc2d7807d00020f1428f856b00c20c1203ec005080a19bc01e827480df001420288f0808309a49cb88af008243fc00083eb027a01b602c8aa280cf000c39080051dce37941998e2a80bb199c3688733272e1cdc02dd39f0a3e508c1e240598ede2a9a023c15d0371010e74682431ce10106954830c807b0ab41e640398cce19c436892a9237500d622d89271c3a063c6e9403199a203d46c081931c3900b62e885b502b500a615b8102803b1b44954401380d2019c8a2400f83fe0652005c76b00d50026009810c8007017400585b5000600cc1bc8029235a006c014875b0016000c019805d06f200a43a780270e664e7c03285650b8216d475b81bb0012018429b91ad073e47143c28269039a05343a8872103a214142cf8483005a4bd418782bb0d76034c1fe8031283e034c8ef800f21da05cc1fa90f0801f135c436886916ee25740078137003a43ca018c00b000600cc02e837900521ccc013939f00ca159475b81bb0012018429b91ad0f0a09a4016830f07fa07440e986c907424bd4175938b05761d3c1cf91c50e42073428281f7036607dc06991df006a00c487690f520be43c406c90c109f2222c1068410806341e42ef84b300de4182016c00b004e017475b800300660de42e085b5001200a48d6859f0ada1ccc9cf806502fa15943c284fd073e0e840e881d30b92172c01680310072067c41a86b117c632ac6318b8f1926082c63a403997c632ac6318b8f192631d418987190236376c08f403180ba002c001803300c2009c004853703763adc0fb81b300ba002c001803300c216d401381bb1d6e074c22080090a6e07441bc80290e664e7c0328565235a1e1427485cb006200d416080392732053a01cc2f916ad00d62818136806343442ef90ce805b0de406d805a8053009c004800b000600cc02e80610a6e06ec75b85b50b820f340234003804e06ec02e8eb70012002c2da85c1078a00a402e803500061cc40058009078a009c2da85cb109e46b42c24003801202441e28027039a074c0dd805d1d6e002c2e485b50b82000c014d1ad008d000e1e28d4d005a14dc427808f26be01dc031806109fa14c41718e3b0006091c30a84370da64aec0cf4027801616d402e8027006200e40198b1b0052006c0214029801601740188039163600cc01380090b6a170402081910e664e7c032859f0052191c29993068053009c005805d006200e458d80330b6a170402081910b921ccc134817b273e167c032817514a6018401e805903ba00a421986c50bbe3292014c8a70a660334014828b086e06c41d54059804e002c02e803100721d3c58d80330b6a17040048059008206442e4873304d205ec9cf859f00ca05d40ed839707c60e6403f809d09fa016c051815280b7229c21f821f04050166005805d00722c6c01980270b6a010e02081e4807300c40138009001616d42e0805d06c6010c00d91ad047600e2021c0270012002c2da85cb00ba01f41e2809103ca04bc0e391750b7a016c07086c50bbe18cc9238ca48073027c04640318016017401880358012506c0364027801616d402e832100fa)) (q (ReplayFast.packedGroup 6 0x741e991971501012e55f8adb00962c242da8ae5232e2bea018c031151100ce001800d0b3a014c0268a930066015654b8aa51532465c54f404d809a2a4a029c00d000616745548a93001a000c95e8a9709ba1d143918a7914ce296c54f871906261812026ca9701522a7a025c0a915f501265708a7f159a0a54546400180020a8a023c00111590116000882480870004a3040418002472201ec001273500ee00093ae806b000495a402980021bda006c041005200342cb8a9a801b16ec006401788462a82006c029154e00a401a8a97001a015c26e87030ada004c45385b9152a2a1c55087970e2a1e648cd88eb002e05dc5308011a41a296a006c029006a2a5c02b806d0b72229c26e87030ada2a842fa8715152a1e5c8cd80111136226439f925f110616d423485f5070613742b68a9908460b9c90f800d0a260d1429580fd053100e600b8a60806b00a4554403194f611e455d402d954e015c55440298ba216d40cb40278ba2065a012c3e514c1007654883d315050066386871715c1005e1ea8a86802701b4554400f859e003a008c7030b65001638384388003029c0008003009a014c04c8017002617dc49f893712720014491400b8ac218a2002c62503d1000600291ad0002004400b86670d9600fa002c00b0002199c338800501de1bb48f881bb1a0605845698047055a0062002c0170016009402494790002000c00880050cce1b2c17d8e5f1e2a39e47628d4b02aa093400e40258002005c00180110016001433386cb05f6009472f8f151b3e352c2b1848f156500960028dab103e51e400b82fb114637e472f8f151c6e39e46e58ec5053e011412682b88023002c00080170f8601ec8f88b4100060202005c0010022002a00ec9311081002e00b866700061b3417d801d1cbe071c005401d802e199c36682fb043a352c5784011802e3462000c5e70bd200442ce8001003a2c6c74580251ace009c07c812503a617c49834027804e028200ec0110b3a007401e80a1005a46b43788768803b167433380012596005c05d807500ee4514367821d03c100462f4801d0ac6016c008801d0062158c050401d802200745b4801700b219c437983a90059007600885d1005219c43798109075200d4030807d002e17dc2fd80391cc6010c0b8864504ce116435d804b00e63484037801d14ea29cc04284830eda00ec11c813c8087005c3338066807700ec02e81ef0fce214c26b80428077001401d805f24f221c426b8e548073005c00286670bee1b4432282fb043a3c6c6fc84f915ad00a6008802900aa018403e80170cce19c437985f70bf601e4731884f051a01fc36580831a4237744878159007229cc72f819b1bf1020e13286670d96005c1bc921d07d6021a03fc01700e63484061808280f300946c6808f002e19c49ca91ba8053004433886f3006a0ea408980170cce17ec0148e6300f201cc033c6cb00ce0bec24a88b525d21de453a4079802e359c6908a6514d6298c14a8a7280e7005c67a4029802e199c2fb86d10052191403380b1043a0eda02dc5610b490046008807e80b316ec09e8aa700af1db4552404984ca4be201ec4b7014100a600b86670bee1b4432280c48023005c0088b1b004a0ab407681b500f601e412b830e804b005c33385f70da2191410e93e88023174400b86670bee0104008881f02121b44322821d0049004601e848300c201f42e88017000a101433385f70da2191410e8cbf121e363401481bf00ae00440248a4f290a3a52008c0170bee199c3688645043a0274002803b00be21c426b8e55002249e2014c5d1004b16e42da80170bee19142fc8197087a0bec10a8ade802f00a400b8003000a101401285e903aa025a012c029004a005a014c0a700b2005c2f6805b00520dac39a40298052016400b85ed000619c42fd933904260ad410b808d25b601ca02dc01722ea031a02cc7370e66005c2a48641000a101402d81d500521d7c0018667014a057402c813c80e700a400b80030ce21bcc0e183a3013d016e02d8733002e026c2a4405b8bd2005a023c6eb00b500a60398029012a1d6c33386cb002e024c02340958cce1b2c00b80031022087455140738052006c00b86670bee0dac368931300e61d6c00b80030cce024c044815d0169024e2f5801680e7005c2f6821280b707140e084f480531ccc39b801702ce016a00ec00514da29ac2058a68802f005c0328021024e01cc5e780a3002e007400181e6802f01cc05187350052117c00e91ad000602545e78017016e059441d8092816f001420281d51a42033c08585dd1ba613ec72a401780e6028c6b8801d00060014202866f179e02dc9c1801705d102de05f809580e6028c39a802908be35c400e91ad0006199c2fb85f90ba214e42a0933d01d2089441d83430129028e0028405014607540518073179e007401491ad0e62000c05b92cb011a03343ab8259157902de039801d179e0adc01487310cce1b2c03980ed003a46b4132816b21fe48741f581b900521cc433386cb00e60994051801d235a13cc40780bc814702dc051802900e6099400284050cde4e0c39886670d960c3a051c073179e007401491ad04ca1cc40b580030cce0adc36590ff243a2a8c1f580a3100502de00e8029235a179c2d34073816e0014202807303a9031e3988a49043a02ae0018aa280e7) (q (ReplayFast.packedGroup 6 0x485c53c8015001e2a82005c5af002e0024000801315322a6c5498a9f0e02002c9344017954a1db40084013802216d40174011955200440048019155100260038009002500160018017000a17440144019849202aa000c0010155004e35d8012801f08bc055400b877a002a004c3e700321ec42dd8003001e002200cc5cb0ed61acc34787b124c600a42e3877d193231a46458cb70ae602e200bc0171539001e0088013000e0014008c011001a00ec0144011800e2a94014877b0019001e543801914c2004454e8007001900660068011153a1dc43e88aa8802316e40008a93001a2a5434485b5153200f45438a9f0be61c0400883ad012216bc54d936111360e14212820514c1004634492690eb22a6c47488e10b5a1d745548a610d3e479c0084017806e003200ac74124d90016002802c80270014009400f800a1e72006c005154d00265828005800a002a003c007002e002413b87510f6217341e785cb0b8e0694007800d07721d5454a8a9f15321a8c00c400f97c2325454d831b14ad00362e5800f001a2f7400a8a94801f1b5c351808b08d22f94643803106361c7c27187530ca500362e585cd18bd001e3b883830ea2139c15d8383001203043b889e713c62fbc00b877d0ef609dc3a08d77107220dc930920324be23b40078cbd0d3a08a438e83d1059623bc00f82cd0fa6094422380d5029618d40038701105e00341b8400f8a1217443a886a5100a003c65a84610ae64c5c0208c9e802f1df43b88cc30efa00242e68c690d462fa413b85cb0b8e322c64c857326c2227c9308d77195e1d5400c400d904e0c5434e827704521c741e882cb24a223bc00f87d3059a2bfc128836701fe0354286844720010026004877d0ba21d440dc8b950e0a0c541d9800d193217341f693fd0b9631a4931868f1916007465b400d80121d442e885c7037100263b893fb00062aa2002c00d008a000c01180171f222a4c0108aa9153a2a5c3a58005152a002423284c3154646b44538aa10e2a010c54c801b0e6618840578a9e800b008c00b8f910e962a5c549802115521d0c54e80251532136c38b8525153e0f840028315041e2a1c95e8a5a804b008c01a80ac802f008c7ca8115002e2a548d68025114e009a012c023004202b200bca9b002e3c4c54b4017804600845548a9d11361e641c2925f0192005c54c80251542229c0564025879e008c0108aa9153a1ddc55191ad00361ccc3108a9f11ba33c41108a5b0b564af401c40178d3e12b40118a9d0eee1c5c55180cb114e005a010c021004a1d6c2b68003150e2a6c18a85cd0fa22a54530827722f200ac44d889f0e7e497c930838d079e498c2e58aa105ce2a62015c5cd0f422a52012c0030b863e440118a9d152a2a4c54b85bf153246a454f40218046000c01983e70b8e173454d8a950f62172c0128aa324c62a6434b84cb002e00fc550400d800600340158aa2801b003412480470006008c54e800d0042000c14a8a7907da1ec43bf8aa2801b000c3908023001900ae390802a80130024549404780062a1a01fc71b019617542bb402b8d7601143bf802b004600fa022c003154900fe35d803f0b76021a00cc5f30031010e26d8f7108461494432403d8ada1d6c01e8c7f007a00041418a96807b00042b6875b26e100ee3be8aa2806f1dec5524035a35a229c3ad8027006d00be3b88a9c805700cc03540298b7600ca00cc74504bd002600480190d76004a00cc0090b761e72004c0090ffa16ec3c440098eb6002400c8a9c80132a7c2e88a95005246b400487330c42160c54b40298ba21b5200bc0171529009e3a4846f0d52185c01380470789009e17b8638804700643ad402180062a5a00fc71d09ed007613b802e801b2a7455487751549001e12a80068017000c53340018b6a16ec010800b0092190432188a723160864013800d0a822084000801f09a620ec05985af0da20074355801914c2008c1e682d713923f12006c001003e07c4006401f803e018c48b89391246250c49591b908a64834530400188de1aa430b803d00024e22010c021251a462c2f4800c80472a145858ae31592114c580400b8016462c01180210019008e2f4800b0092190407340218bce4a32005c0290096012410c802b0bde1cdc2cb85b500ca018c01080230c82190c278803b006a002c84f402b8052137c02880210046013c02580490c42229c8c582190a724f5c0228bad06ba5164188831d186e4d7c01585e7257e068c02186d0805725044958939126e24a44918701005500a6024918b0096190c026800d0a7203b436886a70c2e1884453821900324afc1fe8029062216bc6a98003154e2a8454c8a97058a00ac54a400d801a17ba026d18b001a13ca025c0490c82190c075804b09a6135439b404b8bd20124032804b0da203ac03892be8097012432086430962000c48e40498da6184c02484a701da012c39981470e69012e3098049094601a44254049a3160032019c5cb011100be38d802e80631d1c90c402f884617d43a384e308d2263c272936f10c60b24329402b8bea1c6c0bf8e9e803b0d94373802f005613c40144019803200342cc8003153500662dd8003001a16742b680330b6a012c0268a9709ba16e400c8a87003a015455d8aab155e14a408c919b0ec62adc1ea841f22fa298200ec01909ba00c402480d12336) (ReplayFast.packedGroup 1 0x3001a004401785af000a000454d400580262a62000c009000e002c0028a5b14ce1c1413f800100221c5c2718a931eb649a444c83ad1106)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33969 : (runProg 6 (evenMask 217) (s33969,get4 s33969 0) p33969).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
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
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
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
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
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
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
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
  have Z6216 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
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
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h90 h96 h104 h106 h111 h114 h118 h122 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33969 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3527,Z7082,(R u1 Z4 1)⟩,⟨(R u65 Z851 65),Z4502,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1703 65),Z5501,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2581,Z6178,Z2581,Z2581⟩⟩,⟨⟨Z175,Z3718,Z7298,Z175⟩,⟨(R u117 Z1059 117),(R (R Z4807 u78 78) u114 114),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1919,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1919,Z1919⟩,⟨(R u53 Z2757 53),Z6412,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3890,Z7491,(R u65 Z415 65)⟩,⟨Z1221,(R Z4896 u78 78),Z1221,Z1221⟩,⟨Z2161,(R Z5754 u106 106),Z2161,Z2161⟩,⟨(R u57 Z2951 57),(R Z6632 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4288 u90 90),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R (R Z1446 u90 90) u96 96),(R Z5337 u90 90),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨Z2358,Z5970,Z2358,Z2358⟩,⟨(R u64 Z3285 64),Z6825,(R u64 Z3285 64),(R u64 Z3285 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3569,(R Z7112 u104 104),(R u65 Z25 65)⟩,⟨Z917,(R Z4578 u106 106),Z917,Z917⟩,⟨Z1770,Z5531,Z1770,Z1770⟩,⟨Z2666,Z6238,Z2666,Z2666⟩⟩,⟨⟨Z237,Z3756,(R Z7347 u104 104),Z237⟩,⟨Z1104,(R (R (R Z4833 u32 32) u78 78) u96 96),Z1104,Z1104⟩,⟨Z1968,(R (R (R Z5632 u32 32) u96 96) u114 114),Z1968,Z1968⟩,⟨(R u53 Z2821 53),Z6462,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z464,(R Z4004 u78 78),(R Z7572 u104 104),Z464⟩,⟨(R u121 Z1277 121),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2239 u123 123),(R (R Z5774 u106 106) u114 114),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3052,Z6719,Z3052,Z3052⟩⟩,⟨⟨Z667,(R (R Z4372 u32 32) u96 96),Z667,Z667⟩,⟨Z1481,(R Z5364 u90 90),Z1481,Z1481⟩,⟨(R (R Z2397 u78 78) u106 106),Z6030,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3353,(R Z6895 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3611,Z7145,(R u68 (R u65 Z64 65) 68)⟩,⟨Z970,Z4648,Z970,Z970⟩,⟨(R u4 Z1822 4),(R Z5574 u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2709,Z6302,Z2709,Z2709⟩⟩,⟨⟨(R Z303 u15 15),Z3808,(R Z7405 u104 104),(R Z303 u15 15)⟩,⟨Z1137,(R (R Z4853 u78 78) u114 114),Z1137,Z1137⟩,⟨(R Z2026 u104 104),(R (R Z5648 u32 32) u96 96),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u64 Z2877 64),Z6515,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u79 Z538 79),(R Z4044 u78 78),Z7647,(R u79 Z538 79)⟩,⟨Z1347,Z5220,Z1347,Z1347⟩,⟨Z2287,Z5810,Z2287,Z2287⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6746,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R (R Z4443 u32 32) u96 96),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨Z1520,(R (R Z5403 u90 90) u114 114),Z1520,Z1520⟩,⟨(R u111 (R u79 Z2440 79) 111),(R Z6080 u104 104),(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,⟨Z3417,(R Z6976 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3680,Z7197,(R u68 Z159 68)⟩,⟨(R u68 Z1010 68),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1865 u104 104),(R (R Z5600 u32 32) u96 96),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u53 Z2732 53),Z6350,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3873,Z7448,(R u4 Z352 4)⟩,⟨Z1176,(R Z4873 u78 78),Z1176,Z1176⟩,⟨(R u57 Z2093 57),Z5688,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2922 57),(R Z6578 u104 104),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4214 u106 106),Z7737,(R u68 Z583 68)⟩,⟨(R Z1393 u123 123),Z5266,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u111 Z2325 111),Z5846,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3211,Z6783,Z3211,Z3211⟩⟩,⟨⟨Z771,(R (R Z4464 u32 32) u96 96),Z771,Z771⟩,⟨Z1592,(R (R Z5435 u32 32) u96 96),Z1592,Z1592⟩,⟨Z2472,Z6126,Z2472,Z2472⟩,⟨Z3469,Z7059,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3534,Z7087,(R u1 Z12 1)⟩,⟨Z873,Z4522,Z873,Z873⟩,⟨Z1726,(R (R Z5512 u32 32) u96 96),Z1726,Z1726⟩,⟨Z2622,Z6196,Z2622,Z2622⟩⟩,⟨⟨(R u1 Z186 1),Z3725,Z7303,(R u1 Z186 1)⟩,⟨(R u117 Z1067 117),(R Z4814 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1931,(R (R Z5620 u32 32) u96 96),Z1931,Z1931⟩,⟨(R u53 Z2761 53),Z6422,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3970,Z7504,(R u65 Z424 65)⟩,⟨Z1231,(R Z4902 u78 78),Z1231,Z1231⟩,⟨Z2193,(R Z5758 u106 106),Z2193,Z2193⟩,⟨(R u57 Z2955 57),Z6640,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z655,(R Z4312 u90 90),Z655,Z655⟩,⟨Z1452,(R (R (R (R Z5342 u32 32) u90 90) u96 96) u106 106),Z1452,Z1452⟩,⟨Z2362,Z5986,Z2362,Z2362⟩,⟨Z3317,Z6839,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3578,Z7119,(R u65 Z30 65)⟩,⟨Z935,(R Z4588 u106 106),Z935,Z935⟩,⟨Z1789,Z5541,Z1789,Z1789⟩,⟨Z2670,Z6254,Z2670,Z2670⟩⟩,⟨⟨Z249,Z3780,Z7357,Z249⟩,⟨Z1113,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1113,Z1113⟩,⟨(R Z1975 u118 118),(R (R Z5636 u32 32) u96 96),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u117 Z2835 117),Z6486,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R Z4012 u78 78) u106 106),(R Z7582 u104 104),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1296,(R (R (R Z5121 u32 32) u96 96) u114 114),Z1296,Z1296⟩,⟨Z2245,(R Z5787 u106 106),Z2245,Z2245⟩,⟨(R u64 Z3070 64),Z6732,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z671,(R (R Z4422 u32 32) u96 96),Z671,Z671⟩,⟨Z1498,(R (R (R Z5376 u90 90) u106 106) u114 114),Z1498,Z1498⟩,⟨(R u111 Z2428 111),Z6044,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3373,Z6910,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3633,Z7150,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z980 4),Z4656,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1831 4),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2715 u114 114),Z6312,(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R u79 Z321 79),Z3828,Z7423,(R u79 Z321 79)⟩,⟨Z1146,(R Z4857 u78 78),Z1146,Z1146⟩,⟨Z2036,(R (R Z5652 u32 32) u96 96),Z2036,Z2036⟩,⟨Z2892,Z6536,Z2892,Z2892⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4138 u32 32) u96 96),(R Z7661 u104 104),(R u4 Z551 4)⟩,⟨Z1358,(R (R Z5236 u32 32) u96 96),Z1358,Z1358⟩,⟨(R Z2292 u106 106),Z5821,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6766,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4447 u32 32) u96 96) u114 114),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R Z5408 u90 90),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R u111 (R u79 Z2445 79) 111),Z6088,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,⟨Z3424,Z7018,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3689,Z7223,(R u68 Z163 68)⟩,⟨(R u68 Z1016 68),(R (R Z4787 u78 78) u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1885 53),(R (R Z5604 u32 32) u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2743 117),Z6364,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3877,Z7457,(R u68 Z366 68)⟩,⟨Z1180,(R Z4878 u78 78),Z1180,Z1180⟩,⟨(R u121 Z2123 121),(R Z5716 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2929 57),Z6584,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4238,(R Z7782 u104 104),(R u68 Z590 68)⟩,⟨Z1398,Z5285,Z1398,Z1398⟩,⟨Z2339,(R Z5859 u114 114),Z2339,Z2339⟩,⟨(R u111 Z3257 111),Z6788,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R Z4468 u32 32) u96 96),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u79 Z1596 79),(R (R Z5439 u32 32) u96 96),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R u111 Z2484 111),Z6138,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3473,Z7063,Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3545,Z7098,(R u1 Z16 1)⟩,⟨Z885,(R Z4558 u106 106),Z885,Z885⟩,⟨Z1736,(R (R Z5516 u32 32) u96 96),Z1736,Z1736⟩,⟨Z2639,(R Z6210 u104 104),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z207 65),Z3730,Z7332,(R u65 Z207 65)⟩,⟨Z1088,(R Z4823 u78 78),Z1088,Z1088⟩,⟨Z1939,(R (R Z5624 u32 32) u96 96),Z1939,Z1939⟩,⟨(R u53 Z2807 53),Z6430,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z3986 u78 78) u90 90),Z7512,(R u65 Z431 65)⟩,⟨Z1235,(R Z5087 u90 90),Z1235,Z1235⟩,⟨(R Z2212 u47 47),(R Z5763 u106 106),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3002 57),(R Z6658 u104 104),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z659,Z4336,Z659,Z659⟩,⟨Z1471,(R (R (R (R Z5346 u32 32) u90 90) u96 96) u114 114),Z1471,Z1471⟩,⟨Z2366,Z6002,Z2366,Z2366⟩,⟨Z3327,Z6848,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3586,Z7126,(R u65 Z34 65)⟩,⟨Z956,Z4613,Z956,Z956⟩,⟨Z1805,(R Z5550 u106 106),Z1805,Z1805⟩,⟨Z2677,(R Z6270 u104 104),Z2677,Z2677⟩⟩,⟨⟨Z264,Z3787,(R Z7377 u104 104),Z264⟩,⟨(R Z1124 u118 118),(R Z4841 u78 78),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1983,(R (R (R Z5640 u32 32) u96 96) u114 114),Z1983,Z1983⟩,⟨(R u117 Z2845 117),Z6500,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4023 u78 78),Z7601,(R Z515 u15 15)⟩,⟨Z1305,(R (R Z5125 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2264,(R Z5796 u114 114),Z2264,Z2264⟩,⟨Z3098,Z6736,Z3098,Z3098⟩⟩,⟨⟨Z677,(R (R (R Z4431 u32 32) u96 96) u106 106),Z677,Z677⟩,⟨Z1506,(R Z5389 u90 90),Z1506,Z1506⟩,⟨(R u111 Z2432 111),Z6060,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3382,(R Z6940 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3644,(R Z7161 u104 104),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z987 4),(R Z4680 u114 114),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1837 4),(R (R (R Z5592 u32 32) u96 96) u114 114),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2722 53),Z6320,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3837,Z7429,(R u4 Z335 4)⟩,⟨Z1157,(R (R Z4861 u78 78) u106 106),Z1157,Z1157⟩,⟨Z2052,(R (R Z5666 u106 106) u114 114),Z2052,Z2052⟩,⟨(R (R (R Z2909 u104 104) u118 118) u128 128),(R Z6546 u104 104),(R (R (R Z2909 u104 104) u118 118) u128 128),(R (R (R Z2909 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4150 u106 106),(R Z7667 u104 104),(R u4 Z560 4)⟩,⟨Z1372,(R (R Z5240 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2300,Z5834,Z2300,Z2300⟩,⟨Z3158,Z6770,Z3158,Z3158⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R (R Z4453 u32 32) u96 96),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1564,(R Z5413 u90 90),Z1564,Z1564⟩,⟨Z2454,Z6109,Z2454,Z2454⟩,⟨Z3430,(R Z7047 u104 104),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3696,(R Z7242 u104 104),(R u68 Z167 68)⟩,⟨(R u53 Z1032 53),(R (R Z4795 u78 78) u90 90),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1903 117),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2748 117),(R Z6378 u104 104),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z384 u104 104),Z3881,(R Z7468 u104 104),(R Z384 u104 104)⟩,⟨(R Z1203 u32 32),(R Z4885 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2131 u106 106),Z5725,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2942 121),(R Z6608 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z608,(R (R (R Z4262 u32 32) u90 90) u96 96),Z7810,Z608⟩,⟨(R Z1420 u32 32),Z5296,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2350,Z5903,Z2350,Z2350⟩,⟨(R u64 Z3267 64),Z6796,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u79 Z791 79),Z4478,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1601 u96 96),Z5463,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2507,Z6149,Z2507,Z2507⟩,⟨Z3489,Z7070,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3550,Z7108,(R u65 Z21 65)⟩,⟨(R Z913 u114 114),(R Z4570 u106 106),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R Z5520 u32 32) u96 96),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R Z2660 u123 123),Z6218,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u65 Z218 65),Z3737,(R Z7337 u104 104),(R u65 Z218 65)⟩,⟨Z1098,(R (R (R Z4829 u32 32) u78 78) u96 96),Z1098,Z1098⟩,⟨Z1948,(R (R Z5628 u32 32) u96 96),Z1948,Z1948⟩,⟨(R u53 Z2817 53),Z6453,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z453,(R (R (R Z3998 u32 32) u78 78) u96 96),Z7535,Z453⟩,⟨(R u57 Z1245 57),Z5108,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u111 Z2222 111),(R Z5769 u106 106),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z3012 57),Z6674,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z663,Z4354,Z663,Z663⟩,⟨Z1475,(R (R (R Z5350 u32 32) u90 90) u96 96),Z1475,Z1475⟩,⟨Z2377,Z6010,Z2377,Z2377⟩,⟨Z3337,(R Z6869 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3594,Z7133,(R u4 (R u1 Z38 1) 4)⟩,⟨Z966,Z4634,Z966,Z966⟩,⟨Z1815,Z5565,Z1815,Z1815⟩,⟨Z2698,Z6294,Z2698,Z2698⟩⟩,⟨⟨(R Z279 u78 78),Z3801,Z7398,(R Z279 u78 78)⟩,⟨(R Z1128 u118 118),(R Z4845 u78 78),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1998 u47 47),(R (R Z5644 u32 32) u96 96),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2857,(R Z6510 u104 104),Z2857,Z2857⟩⟩,⟨⟨(R u79 Z526 79),(R Z4032 u78 78),Z7643,(R u79 Z526 79)⟩,⟨Z1313,Z5176,Z1313,Z1313⟩,⟨Z2274,Z5801,Z2274,Z2274⟩,⟨(R (R Z3102 u122 122) u123 123),Z6740,(R (R Z3102 u122 122) u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨(R u79 Z734 79),(R (R Z4438 u32 32) u96 96),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1510,(R Z5398 u90 90),Z1510,Z1510⟩,⟨(R u111 (R u79 Z2436 79) 111),Z6072,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,⟨Z3388,Z6961,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3674,(R Z7182 u104 104),(R u4 Z155 4)⟩,⟨(R u68 Z1002 68),Z4726,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1854 68),(R (R Z5596 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2726 53),Z6330,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3860,(R Z7438 u104 104),(R u4 Z345 4)⟩,⟨Z1163,(R (R Z4866 u78 78) u106 106),Z1163,Z1163⟩,⟨Z2083,Z5673,Z2083,Z2083⟩,⟨(R u57 Z2917 57),Z6554,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4178,Z7693,(R u68 Z574 68)⟩,⟨(R Z1389 u123 123),(R (R Z5244 u32 32) u96 96),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2320,(R Z5841 u114 114),Z2320,Z2320⟩,⟨Z3183,Z6775,Z3183,Z3183⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R (R Z4457 u32 32) u96 96),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨(R (R Z1574 u15 15) u32 32),Z5429,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u64 Z2468 64),Z6118,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3452,Z7055,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3712,Z7294,(R u68 Z171 68)⟩,⟨(R u53 Z1043 53),(R (R (R Z4800 u32 32) u78 78) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1911 117),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R u117 Z2752 117) u118 118),Z6394,(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩⟩,⟨⟨(R u1 Z396 1),Z3885,(R Z7477 u104 104),(R u1 Z396 1)⟩,⟨Z1209,(R (R Z4891 u78 78) u114 114),Z1209,Z1209⟩,⟨Z2151,Z5736,Z2151,Z2151⟩,⟨(R u57 Z2947 57),Z6616,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4274 u90 90) u106 106),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R (R Z5327 u32 32) u90 90) u96 96),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2354,Z5957,Z2354,Z2354⟩,⟨(R u64 Z3275 64),Z6819,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z833,(R Z4490 u114 114),Z833,Z833⟩,⟨(R u1 Z1674 1),Z5481,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6162,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3500,Z7074,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3530,Z7083,(R u1 Z8 1)⟩,⟨Z859,Z4510,Z859,Z859⟩,⟨Z1706,(R (R Z5509 u32 32) u96 96),Z1706,Z1706⟩,⟨Z2582,Z6186,Z2582,Z2582⟩⟩,⟨⟨(R u1 Z176 1),Z3719,Z7300,(R u1 Z176 1)⟩,⟨(R u117 Z1062 117),(R Z4810 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1924,(R (R Z5617 u32 32) u96 96),Z1924,Z1924⟩,⟨(R u53 Z2758 53),Z6414,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3891,Z7492,(R u65 Z418 65)⟩,⟨Z1224,(R Z4898 u78 78),Z1224,Z1224⟩,⟨Z2162,(R (R Z5755 u106 106) u114 114),Z2162,Z2162⟩,⟨(R u57 Z2952 57),Z6634,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4290 u90 90) u114 114),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1447,(R Z5339 u90 90),Z1447,Z1447⟩,⟨Z2359,Z5972,Z2359,Z2359⟩,⟨(R u64 (R Z3286 u32 32) 64),Z6827,(R u64 (R Z3286 u32 32) 64),(R u64 (R Z3286 u32 32) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3570,Z7113,(R u65 Z27 65)⟩,⟨Z924,(R Z4584 u106 106),Z924,Z924⟩,⟨Z1782,(R Z5536 u114 114),Z1782,Z1782⟩,⟨Z2667,Z6242,Z2667,Z2667⟩⟩,⟨⟨Z242,Z3763,Z7349,Z242⟩,⟨Z1105,(R (R (R Z4834 u32 32) u78 78) u96 96),Z1105,Z1105⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z5633 u32 32) u96 96),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u53 Z2822 53),Z6466,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z466,(R Z4008 u78 78),Z7574,Z466⟩,⟨(R u121 Z1279 121),(R (R Z5118 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,(R (R Z5776 u106 106) u114 114),Z2242,Z2242⟩,⟨(R u64 Z3058 64),(R Z6725 u104 104),(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨Z668,Z4396,Z668,Z668⟩,⟨Z1495,(R Z5366 u90 90),Z1495,Z1495⟩,⟨(R Z2398 u78 78),Z6034,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3355,Z6896,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3613,(R Z7146 u104 104),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z973 4),(R Z4650 u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1825 4),(R Z5576 u114 114),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2710,Z6306,Z2710,Z2710⟩⟩,⟨⟨Z304,Z3809,Z7411,Z304⟩,⟨Z1140,(R Z4854 u78 78),Z1140,Z1140⟩,⟨Z2032,(R (R Z5649 u32 32) u96 96),Z2032,Z2032⟩,⟨Z2878,Z6520,Z2878,Z2878⟩⟩,⟨⟨Z543,(R Z4048 u78 78),Z7648,Z543⟩,⟨Z1349,(R (R Z5222 u32 32) u96 96),Z1349,Z1349⟩,⟨(R Z2289 u106 106),Z5815,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6749,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z739 79),(R (R Z4444 u32 32) u96 96),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1535,(R (R Z5404 u90 90) u114 114),Z1535,Z1535⟩,⟨(R u111 Z2441 111),Z6082,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3418,Z6978,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3682,Z7198,(R u68 Z160 68)⟩,⟨(R u68 Z1012 68),(R (R Z4784 u78 78) u90 90),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1871,(R (R Z5601 u32 32) u96 96),Z1871,Z1871⟩,⟨(R u53 Z2735 53),Z6354,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3874,Z7449,(R u4 Z353 4)⟩,⟨Z1177,(R Z4874 u78 78),Z1177,Z1177⟩,⟨(R u57 Z2095 57),Z5691,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2926 57),(R Z6580 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4222,(R Z7754 u104 104),(R u68 Z586 68)⟩,⟨Z1394,(R Z5270 u106 106),Z1394,Z1394⟩,⟨Z2328,Z5848,Z2328,Z2328⟩,⟨(R u64 Z3216 64),Z6784,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z773,(R (R Z4465 u32 32) u96 96),Z773,Z773⟩,⟨(R u79 Z1593 79),(R (R Z5436 u32 32) u96 96),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u64 Z2473 64),Z6130,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3470,Z7060,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3538,Z7090,(R u1 Z13 1)⟩,⟨Z877,Z4548,Z877,Z877⟩,⟨Z1729,(R (R Z5513 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2623,Z6202,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z187 1),Z3726,Z7307,(R u1 Z187 1)⟩,⟨(R u117 Z1069 117),(R Z4815 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1933,(R (R Z5621 u32 32) u96 96),Z1933,Z1933⟩,⟨(R u53 Z2762 53),Z6424,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z3978 u78 78),(R Z7506 u104 104),(R u65 Z427 65)⟩,⟨(R Z1232 u96 96),(R Z4903 u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2198,(R Z5760 u106 106),Z2198,Z2198⟩,⟨(R u57 Z2956 57),Z6646,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z656,(R (R Z4318 u32 32) u96 96),Z656,Z656⟩,⟨Z1455,(R (R (R Z5343 u32 32) u90 90) u96 96),Z1455,Z1455⟩,⟨Z2363,Z5990,Z2363,Z2363⟩,⟨Z3319,(R Z6842 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3581,(R Z7122 u104 104),(R u65 Z31 65)⟩,⟨Z938,Z4590,Z938,Z938⟩,⟨Z1790,(R Z5544 u106 106),Z1790,Z1790⟩,⟨Z2671,Z6258,Z2671,Z2671⟩⟩,⟨⟨Z250,Z3782,Z7358,Z250⟩,⟨Z1114,(R Z4838 u78 78),Z1114,Z1114⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z5637 u32 32) u96 96),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u117 Z2836 117),Z6494,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z4016 u78 78),Z7586,(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1299,(R (R Z5122 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2246,Z5789,Z2246,Z2246⟩,⟨(R u64 Z3071 64),Z6733,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z672,(R (R Z4426 u32 32) u96 96),Z672,Z672⟩,⟨Z1499,(R (R Z5377 u90 90) u106 106),Z1499,Z1499⟩,⟨(R u111 Z2429 111),Z6050,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3375,Z6920,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3637,(R Z7152 u104 104),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z982 4),Z4665,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1833 4),(R (R Z5589 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2716 u114 114),Z6314,(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨(R u79 Z327 79),Z3830,Z7424,(R u79 Z327 79)⟩,⟨Z1151,(R Z4858 u78 78),Z1151,Z1151⟩,⟨Z2038,Z5659,Z2038,Z2038⟩,⟨(R (R (R Z2906 u104 104) u118 118) u128 128),Z6538,(R (R (R Z2906 u104 104) u118 118) u128 128),(R (R (R Z2906 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4139 u32 32) u96 96),Z7662,(R u4 Z554 4)⟩,⟨Z1363,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1363,Z1363⟩,⟨Z2293,Z5822,Z2293,Z2293⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6767,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4448 u32 32) u96 96) u114 114),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5409 u90 90),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u111 (R u79 Z2446 79) 111),Z6094,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,⟨Z3425,Z7038,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3690,Z7228,(R u68 Z164 68)⟩,⟨Z1023,(R (R (R Z4789 u78 78) u90 90) u106 106),Z1023,Z1023⟩,⟨(R u53 Z1888 53),(R (R Z5605 u32 32) u96 96),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2744 117),Z6366,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3878,Z7461,(R u68 Z371 68)⟩,⟨Z1181,(R Z4881 u78 78),Z1181,Z1181⟩,⟨(R u121 Z2125 121),Z5717,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2939 121),Z6594,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4242,Z7792,(R u68 Z592 68)⟩,⟨(R Z1415 u32 32),Z5290,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2346,(R Z5861 u114 114),Z2346,Z2346⟩,⟨(R (R Z3259 u123 123) u128 128),Z6789,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z4470,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1597,(R (R Z5440 u32 32) u96 96),Z1597,Z1597⟩,⟨(R u111 Z2487 111),Z6142,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3475,Z7064,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3546,(R Z7101 u104 104),(R u1 Z17 1)⟩,⟨Z887,(R Z4562 u106 106),Z887,Z887⟩,⟨Z1738,(R (R Z5517 u32 32) u96 96),Z1738,Z1738⟩,⟨Z2646,(R Z6212 u104 104),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z208 65),Z3732,Z7333,(R u65 Z208 65)⟩,⟨Z1093,(R (R (R Z4826 u32 32) u78 78) u96 96),Z1093,Z1093⟩,⟨Z1940,(R (R Z5625 u32 32) u96 96),Z1940,Z1940⟩,⟨(R u53 Z2808 53),Z6434,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z436,(R (R Z3987 u78 78) u90 90),Z7518,Z436⟩,⟨(R u57 Z1239 57),(R (R Z5089 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2215 u47 47),(R Z5766 u106 106),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3003 57),(R Z6660 u104 104),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z660,Z4340,Z660,Z660⟩,⟨Z1472,(R (R (R Z5347 u32 32) u90 90) u96 96),Z1472,Z1472⟩,⟨Z2367,Z6004,Z2367,Z2367⟩,⟨Z3331,(R Z6850 u104 104),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z35,Z3589,Z7128,Z35⟩,⟨Z958,Z4620,Z958,Z958⟩,⟨Z1808,Z5552,Z1808,Z1808⟩,⟨Z2691,Z6274,Z2691,Z2691⟩⟩,⟨⟨Z270,Z3789,(R Z7383 u104 104),Z270⟩,⟨(R Z1125 u118 118),(R Z4842 u78 78),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1984,(R (R (R Z5641 u32 32) u96 96) u114 114),Z1984,Z1984⟩,⟨(R u117 Z2846 117),Z6502,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z517,(R Z4024 u78 78),(R Z7621 u104 104),Z517⟩,⟨Z1308,(R (R Z5126 u32 32) u96 96),Z1308,Z1308⟩,⟨Z2266,Z5797,Z2266,Z2266⟩,⟨(R (R (R Z3099 u122 122) u123 123) u128 128),Z6737,(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z678,(R (R (R Z4432 u32 32) u96 96) u106 106),Z678,Z678⟩,⟨Z1507,(R (R Z5391 u90 90) u114 114),Z1507,Z1507⟩,⟨(R u111 Z2433 111),Z6062,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3384,Z6941,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3647,Z7163,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z989 4),(R Z4692 u114 114),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1838 4),(R (R Z5593 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2723 53),Z6324,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3839,Z7430,(R u4 Z339 4)⟩,⟨Z1158,(R (R (R Z4862 u78 78) u106 106) u114 114),Z1158,Z1158⟩,⟨Z2054,(R Z5667 u106 106),Z2054,Z2054⟩,⟨(R (R (R Z2911 u104 104) u118 118) u128 128),(R Z6548 u104 104),(R (R (R Z2911 u104 104) u118 118) u128 128),(R (R (R Z2911 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u4 Z561 4),Z4158,(R Z7674 u104 104),(R u4 Z561 4)⟩,⟨Z1373,(R (R (R Z5241 u32 32) u96 96) u114 114),Z1373,Z1373⟩,⟨(R Z2316 u47 47),Z5837,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u64 Z3169 64),Z6772,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R (R Z4454 u32 32) u96 96),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1566,(R Z5414 u90 90),Z1566,Z1566⟩,⟨Z2465,Z6110,Z2465,Z2465⟩,⟨Z3441,Z7048,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3707,Z7253,(R u68 Z168 68)⟩,⟨(R u53 Z1033 53),(R (R Z4796 u78 78) u90 90),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u117 Z1905 117),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2749 117),(R Z6380 u104 104),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z387,Z3882,Z7469,Z387⟩,⟨Z1205,(R Z4887 u78 78),Z1205,Z1205⟩,⟨Z2140,Z5731,Z2140,Z2140⟩,⟨(R u121 Z2943 121),Z6610,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z609,(R (R (R Z4263 u32 32) u90 90) u96 96),(R Z7821 u104 104),Z609⟩,⟨Z1429,(R Z5313 u90 90),Z1429,Z1429⟩,⟨Z2351,Z5927,Z2351,Z2351⟩,⟨(R u64 Z3269 64),Z6806,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨(R u79 Z793 79),Z4482,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1659,Z5474,Z1659,Z1659⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6150,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3493,Z7071,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3563,Z7109,(R u65 Z22 65)⟩,⟨(R (R Z914 u90 90) u114 114),(R Z4571 u106 106),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R (R Z1763 u106 106) u114 114),Z5521,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R Z2661 u123 123),Z6226,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u65 Z219 65),Z3738,Z7339,(R u65 Z219 65)⟩,⟨Z1100,(R (R (R Z4830 u32 32) u78 78) u96 96),Z1100,Z1100⟩,⟨Z1949,(R (R Z5629 u32 32) u96 96),Z1949,Z1949⟩,⟨(R u53 Z2818 53),Z6454,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z459,(R (R (R Z3999 u32 32) u78 78) u96 96),Z7542,Z459⟩,⟨(R u57 Z1248 57),Z5114,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2224,(R Z5770 u106 106),Z2224,Z2224⟩,⟨(R u57 Z3013 57),Z6682,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z664,Z4364,Z664,Z664⟩,⟨Z1476,(R (R (R Z5351 u32 32) u90 90) u96 96),Z1476,Z1476⟩,⟨Z2382,Z6012,Z2382,Z2382⟩,⟨Z3341,(R Z6872 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3595,Z7135,(R u4 (R u1 Z39 1) 4)⟩,⟨Z967,Z4638,Z967,Z967⟩,⟨Z1816,(R Z5566 u114 114),Z1816,Z1816⟩,⟨Z2699,Z6296,Z2699,Z2699⟩⟩,⟨⟨(R Z280 u78 78),Z3803,Z7399,(R Z280 u78 78)⟩,⟨Z1129,(R Z4846 u78 78),Z1129,Z1129⟩,⟨(R Z2001 u47 47),(R (R Z5645 u32 32) u96 96),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2859,(R Z6512 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z531 79),(R Z4034 u78 78),Z7644,(R u79 Z531 79)⟩,⟨Z1314,(R (R (R Z5195 u32 32) u90 90) u96 96),Z1314,Z1314⟩,⟨Z2276,(R Z5805 u114 114),Z2276,Z2276⟩,⟨(R (R Z3103 u123 123) u128 128),(R Z6742 u104 104),(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R (R Z4440 u32 32) u96 96),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨Z1517,(R Z5399 u90 90),Z1517,Z1517⟩,⟨(R u111 (R u79 Z2437 79) 111),Z6074,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,⟨Z3412,Z6964,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3675,Z7190,(R u4 Z156 4)⟩,⟨(R u68 Z1004 68),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1859 68),(R (R Z5597 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2728 53),Z6332,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3861,Z7440,(R u4 Z346 4)⟩,⟨Z1164,(R (R Z4867 u78 78) u106 106),Z1164,Z1164⟩,⟨(R u57 Z2086 57),Z5680,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2918 57),Z6556,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4202 u32 32) u96 96),Z7695,(R u68 Z577 68)⟩,⟨(R Z1390 u123 123),(R (R Z5245 u32 32) u96 96),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R Z2321 u47 47),(R Z5842 u114 114),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R (R (R Z3205 u118 118) u122 122) u128 128),Z6780,(R (R (R Z3205 u118 118) u122 122) u128 128),(R (R (R Z3205 u118 118) u122 122) u128 128)⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R (R Z4458 u32 32) u96 96),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨(R (R Z1576 u15 15) u32 32),(R (R Z5431 u32 32) u96 96),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2469,Z6121,Z2469,Z2469⟩,⟨Z3455,Z7056,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3713,Z7295,(R u68 Z172 68)⟩,⟨(R u117 Z1053 117),(R Z4801 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1913 117),(R (R (R Z5613 u32 32) u96 96) u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2754 53),Z6402,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3886,Z7479,(R u1 Z398 1)⟩,⟨Z1211,(R (R Z4893 u78 78) u114 114),Z1211,Z1211⟩,⟨Z2154,Z5737,Z2154,Z2154⟩,⟨(R u57 Z2948 57),Z6622,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4278 u90 90),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5328 u90 90),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2355,Z5958,Z2355,Z2355⟩,⟨(R u64 Z3276 64),Z6820,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4494,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),Z5490,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6170,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3501,(R Z7076 u104 104),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3531,Z7085,(R u1 Z9 1)⟩,⟨Z864,(R Z4514 u106 106),Z864,Z864⟩,⟨Z1712,(R (R Z5510 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2585,Z6190,Z2585,Z2585⟩⟩,⟨⟨(R u1 Z180 1),Z3721,(R Z7301 u104 104),(R u1 Z180 1)⟩,⟨(R u117 Z1064 117),(R Z4811 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1925,(R (R Z5618 u32 32) u96 96),Z1925,Z1925⟩,⟨(R u53 Z2759 53),Z6416,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3892,Z7502,(R u65 Z421 65)⟩,⟨(R Z1229 u96 96),(R Z4899 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2189,(R Z5756 u106 106),Z2189,Z2189⟩,⟨(R u57 Z2953 57),Z6636,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z653,(R Z4298 u90 90),Z653,Z653⟩,⟨Z1448,(R (R (R Z5340 u32 32) u90 90) u96 96),Z1448,Z1448⟩,⟨Z2360,Z5974,Z2360,Z2360⟩,⟨(R u64 (R Z3289 u32 32) 64),Z6830,(R u64 (R Z3289 u32 32) 64),(R u64 (R Z3289 u32 32) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3574,Z7114,(R u65 Z28 65)⟩,⟨Z926,(R Z4586 u106 106),Z926,Z926⟩,⟨Z1787,Z5538,Z1787,Z1787⟩,⟨Z2668,Z6246,Z2668,Z2668⟩⟩,⟨⟨Z243,Z3775,Z7353,Z243⟩,⟨Z1107,(R (R (R Z4835 u32 32) u78 78) u96 96),Z1107,Z1107⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z5634 u32 32) u96 96),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u117 Z2833 117),(R Z6470 u104 104),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4010 u78 78) u106 106),Z7579,(R (R Z487 u78 78) u90 90)⟩,⟨(R u121 Z1280 121),(R (R Z5119 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2243,(R (R Z5778 u106 106) u114 114),Z2243,Z2243⟩,⟨Z3062,Z6726,Z3062,Z3062⟩⟩,⟨⟨Z669,Z4406,Z669,Z669⟩,⟨Z1496,(R Z5372 u90 90),Z1496,Z1496⟩,⟨(R (R Z2399 u78 78) u106 106),Z6036,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3357,Z6897,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3620,Z7147,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z976 4),(R Z4652 u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1827 4),Z5582,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2713 u114 114),Z6308,(R Z2713 u114 114),(R Z2713 u114 114)⟩⟩,⟨⟨(R Z306 u15 15),Z3823,(R Z7417 u104 104),(R Z306 u15 15)⟩,⟨Z1141,(R Z4855 u78 78),Z1141,Z1141⟩,⟨Z2033,(R (R Z5650 u32 32) u96 96),Z2033,Z2033⟩,⟨(R u64 Z2879 64),Z6526,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z546,(R Z4126 u90 90),Z7650,Z546⟩,⟨Z1352,Z5224,Z1352,Z1352⟩,⟨(R Z2290 u106 106),Z5818,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6760,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R (R (R Z4445 u32 32) u96 96) u114 114),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R Z5405 u90 90) u114 114),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u111 (R u79 Z2442 79) 111),Z6084,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,⟨Z3420,Z6997,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3683,Z7205,(R u68 Z161 68)⟩,⟨(R u68 Z1013 68),(R (R Z4785 u78 78) u90 90),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1874 53),(R (R (R Z5602 u32 32) u96 96) u114 114),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2736 53),Z6358,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3875,(R Z7455 u104 104),(R u68 Z361 68)⟩,⟨Z1178,(R Z4875 u78 78),Z1178,Z1178⟩,⟨(R u57 Z2102 57),Z5692,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2927 57),Z6581,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4226,Z7759,(R u68 Z587 68)⟩,⟨Z1396,Z5278,Z1396,Z1396⟩,⟨(R u111 Z2334 111),Z5849,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u64 Z3218 64),Z6786,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4466 u32 32) u96 96),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1594,(R (R (R Z5437 u32 32) u96 96) u114 114),Z1594,Z1594⟩,⟨(R u64 Z2474 64),Z6134,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3471,Z7061,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3540,Z7091,(R u1 Z14 1)⟩,⟨Z879,Z4552,Z879,Z879⟩,⟨Z1734,(R (R Z5514 u32 32) u96 96),Z1734,Z1734⟩,⟨Z2634,Z6206,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z202 65),Z3727,Z7320,(R u65 Z202 65)⟩,⟨Z1076,(R Z4817 u78 78),Z1076,Z1076⟩,⟨Z1935,(R (R Z5622 u32 32) u96 96),Z1935,Z1935⟩,⟨(R u53 Z2763 53),(R Z6426 u104 104),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z3982 u78 78),Z7508,(R u65 Z428 65)⟩,⟨(R Z1233 u96 96),(R (R Z5060 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2204,(R Z5761 u106 106),Z2204,Z2204⟩,⟨(R u57 Z3000 57),(R Z6654 u104 104),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z657,(R (R Z4320 u32 32) u96 96),Z657,Z657⟩,⟨Z1469,(R (R (R Z5344 u32 32) u90 90) u96 96),Z1469,Z1469⟩,⟨Z2364,Z5994,Z2364,Z2364⟩,⟨Z3321,Z6843,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3583,Z7123,(R u65 Z32 65)⟩,⟨Z941,Z4606,Z941,Z941⟩,⟨Z1797,(R (R Z5545 u106 106) u114 114),Z1797,Z1797⟩,⟨Z2672,Z6262,Z2672,Z2672⟩⟩,⟨⟨Z251,Z3784,(R Z7364 u104 104),Z251⟩,⟨Z1116,(R (R Z4839 u78 78) u106 106),Z1116,Z1116⟩,⟨Z1977,(R (R (R Z5638 u32 32) u96 96) u114 114),Z1977,Z1977⟩,⟨(R u117 Z2843 117),Z6496,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z493,(R Z4018 u78 78),Z7593,Z493⟩,⟨Z1300,(R (R Z5123 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2248,Z5794,Z2248,Z2248⟩,⟨Z3072,Z6734,Z3072,Z3072⟩⟩,⟨⟨Z675,(R (R Z4428 u32 32) u96 96),Z675,Z675⟩,⟨Z1500,(R (R Z5379 u90 90) u106 106),Z1500,Z1500⟩,⟨(R u111 Z2430 111),Z6052,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3376,(R Z6926 u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3641,(R Z7158 u104 104),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z984 4),Z4672,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1834 4),(R (R Z5590 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2717,Z6316,Z2717,Z2717⟩⟩,⟨⟨Z330,Z3833,Z7427,Z330⟩,⟨Z1155,(R (R Z4859 u78 78) u106 106),Z1155,Z1155⟩,⟨Z2040,(R Z5664 u106 106),Z2040,Z2040⟩,⟨(R (R Z2907 u118 118) u128 128),Z6542,(R (R Z2907 u118 118) u128 128),(R (R Z2907 u118 118) u128 128)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4140 u32 32) u96 96),Z7663,(R u4 Z555 4)⟩,⟨Z1367,(R (R Z5238 u32 32) u96 96),Z1367,Z1367⟩,⟨(R Z2294 u106 106),(R Z5827 u114 114),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6768,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R (R Z4450 u32 32) u96 96),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R Z5411 u90 90),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R u111 (R u79 Z2447 79) 111),Z6102,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,⟨Z3427,Z7041,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3691,(R Z7232 u104 104),(R u68 Z165 68)⟩,⟨(R u53 Z1027 53),(R (R (R Z4793 u78 78) u90 90) u114 114),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1891 53),(R (R Z5606 u32 32) u96 96),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2745 117),Z6368,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3879,(R Z7462 u104 104),(R u68 Z372 68)⟩,⟨Z1182,(R (R Z4883 u78 78) u114 114),Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z5722,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2940 121),Z6602,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z599,Z4250,Z7799,Z599⟩,⟨Z1418,Z5293,Z1418,Z1418⟩,⟨Z2348,Z5867,Z2348,Z2348⟩,⟨(R u64 Z3265 64),Z6793,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4474 u106 106),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u79 Z1598 79),(R (R Z5441 u32 32) u96 96),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2493,(R Z6146 u104 104),Z2493,Z2493⟩,⟨Z3486,Z7068,Z3486,Z3486⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3547,Z7103,(R u1 Z18 1)⟩,⟨Z888,(R Z4564 u106 106),Z888,Z888⟩,⟨(R Z1760 u106 106),(R (R Z5518 u32 32) u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2649,Z6214,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z212 65),Z3733,Z7334,(R u65 Z212 65)⟩,⟨Z1095,(R (R (R Z4827 u32 32) u78 78) u96 96),Z1095,Z1095⟩,⟨Z1942,(R (R (R Z5626 u32 32) u96 96) u114 114),Z1942,Z1942⟩,⟨(R u53 Z2809 53),Z6442,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z440,(R (R Z3988 u78 78) u90 90),Z7522,Z440⟩,⟨(R u57 Z1242 57),Z5101,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u111 Z2216 111),(R Z5767 u106 106),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z3010 57),(R Z6666 u104 104),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z661,Z4344,Z661,Z661⟩,⟨Z1473,(R (R (R Z5348 u32 32) u90 90) u96 96),Z1473,Z1473⟩,⟨Z2368,(R Z6006 u104 104),Z2368,Z2368⟩,⟨Z3333,Z6852,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3591,(R Z7131 u104 104),(R u4 (R u1 Z36 1) 4)⟩,⟨Z961,Z4624,Z961,Z961⟩,⟨Z1813,Z5558,Z1813,Z1813⟩,⟨Z2692,Z6278,Z2692,Z2692⟩⟩,⟨⟨(R Z275 u78 78),Z3794,(R Z7384 u104 104),(R Z275 u78 78)⟩,⟨(R Z1126 u118 118),(R (R Z4843 u78 78) u114 114),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1987,(R (R (R Z5642 u32 32) u96 96) u114 114),Z1987,Z1987⟩,⟨(R u117 Z2847 117),Z6506,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4026 u78 78) u114 114),Z7633,(R Z518 u15 15)⟩,⟨Z1310,Z5147,Z1310,Z1310⟩,⟨Z2267,Z5798,Z2267,Z2267⟩,⟨(R (R (R Z3100 u122 122) u123 123) u128 128),Z6738,(R (R (R Z3100 u122 122) u123 123) u128 128),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u79 Z732 79),(R (R Z4434 u32 32) u96 96),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1508,(R Z5396 u90 90),Z1508,Z1508⟩,⟨(R u111 (R u79 Z2434 79) 111),Z6064,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,⟨Z3385,Z6942,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3651,Z7173,(R u4 Z152 4)⟩,⟨(R u4 Z990 4),Z4704,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1848 68),(R (R Z5594 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2724 53),(R Z6326 u104 104),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3840,Z7432,(R u4 Z340 4)⟩,⟨Z1160,(R (R Z4863 u78 78) u106 106),Z1160,Z1160⟩,⟨Z2055,(R Z5670 u106 106),Z2055,Z2055⟩,⟨(R u57 Z2914 57),Z6550,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4162,(R Z7676 u104 104),(R u4 Z563 4)⟩,⟨Z1375,(R (R Z5242 u32 32) u96 96),Z1375,Z1375⟩,⟨(R Z2318 u47 47),(R Z5838 u114 114),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u64 Z3173 64),(R Z6773 u104 104),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4455 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1568,(R Z5416 u90 90),Z1568,Z1568⟩,⟨(R u64 Z2466 64),Z6112,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3446,Z7049,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3708,(R Z7259 u104 104),(R u68 Z169 68)⟩,⟨(R u53 Z1036 53),(R (R Z4797 u78 78) u90 90),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u117 Z1907 117),(R (R (R Z5610 u32 32) u96 96) u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2750 117),Z6382,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3883,(R Z7474 u104 104),(R u1 Z389 1)⟩,⟨(R Z1207 u32 32),(R Z4888 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2147,Z5733,Z2147,Z2147⟩,⟨(R u121 Z2944 121),Z6612,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z620 u15 15),(R (R (R Z4264 u32 32) u90 90) u96 96),(R Z7833 u104 104),(R Z620 u15 15)⟩,⟨Z1430,(R (R (R Z5314 u32 32) u90 90) u96 96),Z1430,Z1430⟩,⟨Z2352,Z5954,Z2352,Z2352⟩,⟨(R u64 Z3270 64),Z6814,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4486,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u1 Z1663 1),Z5476,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6152,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3495,Z7072,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,Z7110,(R u65 Z23 65)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z4574 u106 106),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R (R Z1764 u106 106) u114 114),Z5525,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R Z2663 u123 123),Z6234,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z225,Z3739,Z7341,Z225⟩,⟨Z1101,(R (R (R Z4831 u32 32) u78 78) u96 96),Z1101,Z1101⟩,⟨Z1955,(R (R Z5630 u32 32) u96 96),Z1955,Z1955⟩,⟨(R u53 Z2819 53),Z6455,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z461,(R (R (R Z4000 u32 32) u78 78) u96 96),Z7544,Z461⟩,⟨(R u121 Z1274 121),(R (R Z5115 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u111 Z2226 111),(R Z5772 u106 106),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u57 Z3014 57),Z6694,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z665,Z4368,Z665,Z665⟩,⟨Z1478,(R Z5355 u90 90),Z1478,Z1478⟩,⟨Z2388,Z6014,Z2388,Z2388⟩,⟨Z3351,Z6874,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3596,(R Z7139 u104 104),(R u68 (R u65 Z62 65) 68)⟩,⟨Z968,Z4644,Z968,Z968⟩,⟨Z1817,Z5568,Z1817,Z1817⟩,⟨Z2700,Z6298,Z2700,Z2700⟩⟩,⟨⟨Z281,Z3805,Z7400,Z281⟩,⟨Z1134,(R Z4847 u78 78),Z1134,Z1134⟩,⟨(R Z2003 u47 47),(R (R Z5646 u32 32) u96 96),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2871,Z6513,Z2871,Z2871⟩⟩,⟨⟨(R u79 Z532 79),(R Z4038 u78 78),Z7645,(R u79 Z532 79)⟩,⟨Z1341,(R Z5205 u90 90),Z1341,Z1341⟩,⟨Z2278,Z5808,Z2278,Z2278⟩,⟨(R (R Z3104 u122 122) u128 128),Z6743,(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨(R u79 Z736 79),(R (R Z4441 u32 32) u96 96),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1518,(R Z5401 u90 90),Z1518,Z1518⟩,⟨(R u111 Z2438 111),Z6076,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3413,Z6967,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3677,Z7191,(R u4 Z157 4)⟩,⟨(R u68 Z1006 68),(R Z4756 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1860 68),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2729 53),Z6334,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3866,Z7444,(R u4 Z347 4)⟩,⟨Z1166,(R Z4869 u78 78),Z1166,Z1166⟩,⟨(R u57 Z2089 57),Z5685,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2920 57),Z6562,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4204 u32 32) u96 96),(R Z7699 u104 104),(R u68 Z580 68)⟩,⟨(R Z1391 u123 123),(R (R Z5246 u32 32) u96 96),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u111 Z2322 111),Z5843,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨(R (R (R Z3206 u118 118) u122 122) u128 128),Z6781,(R (R (R Z3206 u118 118) u122 122) u128 128),(R (R (R Z3206 u118 118) u122 122) u128 128)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4460 u32 32) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1590,(R (R Z5432 u32 32) u96 96),Z1590,Z1590⟩,⟨(R u64 Z2470 64),Z6122,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3456,Z7057,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3715,Z7296,(R u68 Z173 68)⟩,⟨(R u117 Z1056 117),(R Z4802 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1914 117),(R (R (R Z5614 u32 32) u96 96) u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2755 53),Z6406,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z401 1),Z3887,Z7489,(R u1 Z401 1)⟩,⟨Z1212,(R Z4894 u78 78),Z1212,Z1212⟩,⟨Z2157,Z5745,Z2157,Z2157⟩,⟨(R u57 Z2949 57),Z6623,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4282 u90 90),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R Z1444 u90 90),(R (R Z5334 u90 90) u114 114),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2356,Z5962,Z2356,Z2356⟩,⟨(R u64 Z3278 64),Z6821,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4498,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),(R Z5496 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2576,Z6174,Z2576,Z2576⟩,⟨Z3503,Z7077,Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3533,Z7086,(R u1 Z11 1)⟩,⟨Z869,Z4520,Z869,Z869⟩,⟨Z1718,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1718,Z1718⟩,⟨Z2613,Z6194,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z181 1),Z3722,Z7302,(R u1 Z181 1)⟩,⟨(R u117 Z1065 117),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1929,(R (R (R Z5619 u32 32) u96 96) u114 114),Z1929,Z1929⟩,⟨(R u53 Z2760 53),Z6418,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z3923 u32 32) u96 96),Z7503,(R u65 Z422 65)⟩,⟨(R Z1230 u96 96),(R Z4901 u78 78),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2191,(R Z5757 u106 106),Z2191,Z2191⟩,⟨(R u57 Z2954 57),Z6638,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z654,(R Z4302 u90 90),Z654,Z654⟩,⟨Z1450,(R (R (R Z5341 u32 32) u90 90) u96 96),Z1450,Z1450⟩,⟨Z2361,Z5978,Z2361,Z2361⟩,⟨(R u64 (R Z3290 u32 32) 64),(R Z6833 u104 104),(R u64 (R Z3290 u32 32) 64),(R u64 (R Z3290 u32 32) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3575,Z7116,(R u65 Z29 65)⟩,⟨Z930,(R Z4587 u106 106),Z930,Z930⟩,⟨Z1788,Z5539,Z1788,Z1788⟩,⟨Z2669,Z6250,Z2669,Z2669⟩⟩,⟨⟨Z248,Z3778,(R Z7356 u104 104),Z248⟩,⟨Z1110,(R (R (R Z4836 u32 32) u78 78) u96 96),Z1110,Z1110⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z5635 u32 32) u96 96),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u117 Z2834 117),Z6474,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4011 u78 78) u106 106),Z7580,(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1282 u90 90),(R (R Z5120 u32 32) u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2244,(R Z5785 u106 106),Z2244,Z2244⟩,⟨(R u64 Z3069 64),Z6727,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z670,Z4416,Z670,Z670⟩,⟨Z1497,(R (R Z5375 u90 90) u106 106),Z1497,Z1497⟩,⟨(R (R Z2400 u78 78) u106 106),Z6042,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3359,Z6904,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3632,Z7148,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z978 4),Z4654,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1828 4),(R (R Z5587 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2714 u114 114),Z6310,(R Z2714 u114 114),(R Z2714 u114 114)⟩⟩,⟨⟨(R u79 Z315 79),Z3827,Z7419,(R u79 Z315 79)⟩,⟨Z1143,(R Z4856 u78 78),Z1143,Z1143⟩,⟨Z2034,(R (R Z5651 u32 32) u96 96),Z2034,Z2034⟩,⟨Z2882,Z6534,Z2882,Z2882⟩⟩,⟨⟨(R u4 Z548 4),(R Z4128 u90 90),Z7656,(R u4 Z548 4)⟩,⟨Z1355,(R (R Z5235 u32 32) u96 96),Z1355,Z1355⟩,⟨(R Z2291 u106 106),Z5819,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6764,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R (R (R Z4446 u32 32) u96 96) u114 114),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5407 u90 90) u114 114),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u111 (R u79 Z2443 79) 111),Z6086,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,⟨Z3422,Z7005,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3684,(R Z7221 u104 104),(R u68 Z162 68)⟩,⟨(R u68 Z1015 68),(R (R (R (R Z4786 u32 32) u78 78) u90 90) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1879 53),(R (R Z5603 u32 32) u96 96),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2742 117),Z6362,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3876,Z7456,(R u68 Z365 68)⟩,⟨Z1179,(R Z4876 u78 78),Z1179,Z1179⟩,⟨(R u121 Z2121 121),(R Z5708 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2928 57),Z6582,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4228,Z7772,(R u68 Z589 68)⟩,⟨Z1397,Z5282,Z1397,Z1397⟩,⟨(R u111 Z2336 111),(R Z5856 u114 114),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R Z3237 u47 47),(R Z6787 u104 104),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4467 u32 32) u96 96),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u79 Z1595 79),(R (R Z5438 u32 32) u96 96),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u111 Z2481 111),Z6136,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3472,(R Z7062 u104 104),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3542,Z7095,(R u1 Z15 1)⟩,⟨Z882,(R Z4554 u106 106),Z882,Z882⟩,⟨Z1735,(R (R (R Z5515 u32 32) u96 96) u114 114),Z1735,Z1735⟩,⟨Z2635,Z6208,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z206 65),Z3729,(R Z7326 u104 104),(R u65 Z206 65)⟩,⟨Z1082,(R Z4822 u78 78),Z1082,Z1082⟩,⟨Z1937,(R (R Z5623 u32 32) u96 96),Z1937,Z1937⟩,⟨Z2806,(R Z6428 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z430 65),(R Z3984 u78 78),Z7510,(R u65 Z430 65)⟩,⟨(R Z1234 u96 96),(R (R (R Z5075 u32 32) u90 90) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2210 u47 47),(R (R Z5762 u106 106) u114 114),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3001 57),(R Z6656 u104 104),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z658,Z4328,Z658,Z658⟩,⟨Z1470,(R (R (R Z5345 u32 32) u90 90) u96 96),Z1470,Z1470⟩,⟨Z2365,Z5998,Z2365,Z2365⟩,⟨Z3323,Z6844,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3585,Z7124,(R u65 Z33 65)⟩,⟨Z954,Z4609,Z954,Z954⟩,⟨Z1803,(R Z5546 u106 106),Z1803,Z1803⟩,⟨Z2673,Z6266,Z2673,Z2673⟩⟩,⟨⟨Z254,Z3786,(R Z7371 u104 104),Z254⟩,⟨Z1119,(R Z4840 u78 78),Z1119,Z1119⟩,⟨Z1978,(R (R (R Z5639 u32 32) u96 96) u114 114),Z1978,Z1978⟩,⟨(R u117 Z2844 117),Z6497,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4022 u78 78),(R Z7599 u104 104),(R Z514 u15 15)⟩,⟨Z1302,(R (R Z5124 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2254,Z5795,Z2254,Z2254⟩,⟨Z3076,Z6735,Z3076,Z3076⟩⟩,⟨⟨Z676,(R (R (R Z4430 u32 32) u96 96) u106 106),Z676,Z676⟩,⟨Z1505,(R (R Z5381 u90 90) u106 106),Z1505,Z1505⟩,⟨(R u111 (R u79 Z2431 79) 111),Z6054,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,⟨Z3380,Z6934,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3642,(R Z7159 u104 104),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z986 4),(R Z4679 u114 114),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1836 4),(R (R Z5591 u32 32) u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2718 u114 114),Z6318,(R Z2718 u114 114),(R Z2718 u114 114)⟩⟩,⟨⟨Z334,Z3835,(R Z7428 u104 104),Z334⟩,⟨Z1156,(R (R Z4860 u78 78) u106 106),Z1156,Z1156⟩,⟨Z2044,(R Z5665 u106 106),Z2044,Z2044⟩,⟨(R (R Z2908 u104 104) u118 118),Z6544,(R (R Z2908 u104 104) u118 118),(R (R Z2908 u104 104) u118 118)⟩⟩,⟨⟨(R u4 Z557 4),Z4142,Z7665,(R u4 Z557 4)⟩,⟨Z1368,(R (R Z5239 u32 32) u96 96),Z1368,Z1368⟩,⟨Z2295,Z5831,Z2295,Z2295⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6769,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4452 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1553,(R Z5412 u90 90),Z1553,Z1553⟩,⟨(R u111 Z2448 111),Z6106,(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨Z3428,Z7042,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3692,Z7236,(R u68 Z166 68)⟩,⟨(R u53 Z1030 53),(R (R Z4794 u78 78) u90 90),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u117 Z1900 117),(R (R Z5607 u32 32) u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2747 117),Z6370,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3880,Z7463,(R u68 Z377 68)⟩,⟨Z1186,(R Z4884 u78 78),Z1186,Z1186⟩,⟨(R u121 Z2128 121),Z5724,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2941 121),(R Z6606 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z606,(R (R (R Z4261 u32 32) u90 90) u96 96),(R Z7806 u104 104),Z606⟩,⟨(R Z1419 u32 32),Z5294,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2349,Z5895,Z2349,Z2349⟩,⟨(R u64 Z3266 64),Z6794,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R Z784 u32 32),(R Z4476 u106 106),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u79 Z1599 79),(R (R Z5442 u32 32) u96 96),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z6148 u104 104),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3488,Z7069,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3548,Z7107,(R u65 Z20 65)⟩,⟨(R Z911 u90 90),(R (R Z4566 u106 106) u114 114),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R Z1761 u114 114),(R (R Z5519 u32 32) u96 96),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2658,Z6216,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z213 65),Z3735,Z7336,(R u65 Z213 65)⟩,⟨Z1097,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z1097,Z1097⟩,⟨Z1945,(R (R Z5627 u32 32) u96 96),Z1945,Z1945⟩,⟨(R u53 Z2810 53),Z6450,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z446,(R Z3992 u78 78),Z7524,Z446⟩,⟨(R u57 Z1244 57),(R (R Z5102 u32 32) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u111 Z2220 111),(R (R Z5768 u106 106) u114 114),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z3011 57),(R Z6668 u104 104),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z662,Z4352,Z662,Z662⟩,⟨Z1474,(R (R (R Z5349 u32 32) u90 90) u96 96),Z1474,Z1474⟩,⟨Z2376,(R Z6008 u104 104),Z2376,Z2376⟩,⟨Z3335,Z6856,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3593,Z7132,(R u4 (R u1 Z37 1) 4)⟩,⟨Z964,Z4630,Z964,Z964⟩,⟨Z1814,Z5564,Z1814,Z1814⟩,⟨Z2697,Z6286,Z2697,Z2697⟩⟩,⟨⟨(R Z276 u78 78),Z3799,(R Z7386 u104 104),(R Z276 u78 78)⟩,⟨(R Z1127 u118 118),(R Z4844 u78 78),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1990,(R (R Z5643 u32 32) u96 96),Z1990,Z1990⟩,⟨(R u117 Z2848 117),Z6508,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u79 Z525 79),(R (R Z4028 u78 78) u114 114),Z7639,(R u79 Z525 79)⟩,⟨Z1311,Z5164,Z1311,Z1311⟩,⟨Z2268,Z5800,Z2268,Z2268⟩,⟨(R (R (R Z3101 u122 122) u123 123) u128 128),Z6739,(R (R (R Z3101 u122 122) u123 123) u128 128),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u79 Z733 79),(R (R Z4436 u32 32) u96 96),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1509,(R (R Z5397 u90 90) u114 114),Z1509,Z1509⟩,⟨(R u111 Z2435 111),Z6070,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3386,Z6950,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3671,Z7176,(R u4 Z153 4)⟩,⟨(R u68 Z999 68),Z4708,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1853 68),(R (R Z5595 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2725 53),(R Z6328 u104 104),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3854,Z7435,(R u4 Z341 4)⟩,⟨Z1161,(R (R Z4864 u78 78) u106 106),Z1161,Z1161⟩,⟨Z2056,(R Z5671 u106 106),Z2056,Z2056⟩,⟨(R u57 Z2916 57),Z6552,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4166 u114 114),Z7683,(R u4 Z564 4)⟩,⟨Z1378,(R (R Z5243 u32 32) u96 96),Z1378,Z1378⟩,⟨(R Z2319 u47 47),(R Z5839 u114 114),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u64 Z3174 64),Z6774,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R (R Z4456 u32 32) u96 96),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨Z1571,(R (R Z5418 u32 32) u96 96),Z1571,Z1571⟩,⟨Z2467,Z6114,Z2467,Z2467⟩,⟨Z3451,Z7053,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3710,(R Z7281 u104 104),(R u68 Z170 68)⟩,⟨(R u53 Z1038 53),(R Z4799 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1909 117),(R (R (R (R Z5611 u32 32) u96 96) u106 106) u114 114),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2751 117),Z6386,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3884,(R Z7475 u104 104),(R u1 Z392 1)⟩,⟨(R Z1208 u32 32),(R (R Z4890 u78 78) u114 114),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2149,Z5734,Z2149,Z2149⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z6614,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4266 u90 90),(R Z7838 u104 104),(R Z621 u15 15)⟩,⟨(R (R Z1441 u90 90) u96 96),(R Z5325 u90 90),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨Z2353,Z5956,Z2353,Z2353⟩,⟨(R u64 Z3272 64),Z6818,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4488,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1668 1),Z5480,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6154,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3498,Z7073,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3568,Z7111,(R u65 Z24 65)⟩,⟨(R (R Z916 u90 90) u114 114),(R Z4576 u106 106),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨Z1765,Z5529,Z1765,Z1765⟩,⟨(R Z2665 u123 123),Z6236,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z228,Z3741,Z7344,Z228⟩,⟨Z1102,(R (R (R (R Z4832 u32 32) u78 78) u96 96) u114 114),Z1102,Z1102⟩,⟨Z1959,(R (R Z5631 u32 32) u96 96),Z1959,Z1959⟩,⟨(R u53 Z2820 53),Z6456,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z462,(R Z4002 u78 78),Z7568,Z462⟩,⟨(R u121 Z1276 121),(R (R Z5116 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u111 Z2233 111),(R Z5773 u106 106),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u57 Z3015 57),Z6716,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z666,(R (R Z4370 u32 32) u96 96),Z666,Z666⟩,⟨Z1479,(R Z5356 u90 90),Z1479,Z1479⟩,⟨(R (R Z2396 u78 78) u106 106),Z6022,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3352,Z6889,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3606,Z7141,(R u68 (R u65 Z63 65) 68)⟩,⟨Z969,Z4646,Z969,Z969⟩,⟨Z1818,Z5570,Z1818,Z1818⟩,⟨Z2701,Z6300,Z2701,Z2701⟩⟩,⟨⟨(R Z302 u15 15),Z3806,Z7401,(R Z302 u15 15)⟩,⟨Z1135,(R Z4848 u78 78),Z1135,Z1135⟩,⟨(R u111 Z2021 111),(R (R Z5647 u32 32) u96 96),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u64 Z2876 64),Z6514,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z535,(R Z4040 u78 78),(R Z7646 u104 104),Z535⟩,⟨Z1346,(R (R Z5209 u32 32) u96 96),Z1346,Z1346⟩,⟨Z2285,Z5809,Z2285,Z2285⟩,⟨Z3105,Z6744,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z737 79),(R (R Z4442 u32 32) u96 96),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1519,(R Z5402 u90 90),Z1519,Z1519⟩,⟨(R u111 Z2439 111),(R Z6078 u104 104),(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3415,Z6972,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3679,(R Z7196 u104 104),(R u4 Z158 4)⟩,⟨(R u68 Z1008 68),(R Z4764 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1864 68),(R (R Z5599 u32 32) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2731 53),Z6342,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3868,(R Z7447 u104 104),(R u4 Z351 4)⟩,⟨Z1172,(R Z4872 u78 78),Z1172,Z1172⟩,⟨(R u57 Z2091 57),Z5686,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2921 57),Z6570,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4206,Z7723,(R u68 Z581 68)⟩,⟨(R Z1392 u123 123),Z5261,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u111 Z2323 111),Z5845,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨(R (R Z3208 u118 118) u128 128),Z6782,(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩,⟨⟨Z758,(R (R Z4462 u32 32) u96 96),Z758,Z758⟩,⟨(R u79 Z1591 79),(R (R (R Z5433 u32 32) u96 96) u106 106),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u64 Z2471 64),Z6125,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3458,Z7058,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3716,Z7297,(R u68 Z174 68)⟩,⟨(R u117 Z1058 117),(R Z4804 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1917 117),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2756 53),Z6410,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z402 1),Z3889,Z7490,(R u1 Z402 1)⟩,⟨Z1218,(R Z4895 u78 78),Z1218,Z1218⟩,⟨Z2159,Z5751,Z2159,Z2159⟩,⟨(R u57 Z2950 57),(R Z6630 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4286 u90 90),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R Z1445 u96 96),(R Z5336 u90 90),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2357,Z5966,Z2357,Z2357⟩,⟨(R u64 Z3281 64),(R Z6823 u104 104),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4500,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),Z5500,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2579,Z6176,Z2579,Z2579⟩,⟨Z3505,Z7078,Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33969 ok33969)
