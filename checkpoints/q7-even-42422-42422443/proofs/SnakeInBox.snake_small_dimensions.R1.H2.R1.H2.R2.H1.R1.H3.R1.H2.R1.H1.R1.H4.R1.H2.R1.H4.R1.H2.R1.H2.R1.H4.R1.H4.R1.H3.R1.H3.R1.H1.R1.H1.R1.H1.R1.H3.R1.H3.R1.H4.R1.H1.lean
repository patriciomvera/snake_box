import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s41451 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162395) (lf 7674728336952530599984) (lf 90117)) (node (lf 55528894308389) (lf 113256140750876) (lf 55528894308389) (lf 55528894308389)) (node (lf 11953832472922519257092) (lf 1135019264605683788) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 130307766132933) (lf 140754334384208) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 11476787339) (lf 3342663) (lf 11476787339) (lf 11476787339)) (node (lf 11611234467) (lf 837764095133827116) (lf 11611234467) (lf 11611234467)) (node (lf 1679437) (lf 124805575901204) (lf 1679437) (lf 1679437)) (node (lf 7315693613) (lf 828744798566531092) (lf 7315693613) (lf 7315693613))) (node (node (lf 47832447049751) (lf 3383707) (lf 47832447049751) (lf 47832447049751)) (node (lf 797232803100295312) (lf 113261777895476) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16443449541) (lf 1022420480244023328) (lf 16443449541) (lf 16443449541)) (node (lf 8389566565) (lf 7010609507207108591638) (lf 8389566565) (lf 8389566565))) (node (node (lf 1302559) (lf 1026940570868416602) (lf 1302559) (lf 1302559)) (node (lf 105016045559963) (lf 7896134307331279798330) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725987057755) (lf 1022421581366280248) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007675) (lf 8117450185926272122912) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1335435) (lf 3162407) (lf 8117423177522647384120) (lf 1335435)) (node (lf 1026915284316102818) (lf 1117019159478976540) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 98531217785703672605851654) (lf 8412697199984778100822) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608413863) (lf 5682272792713718054926) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81604190059559036492267526) (lf 3391835) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318390292645) (lf 1135001672419639340) (lf 97318390292645) (lf 97318390292645)) (node (lf 14832738501) (lf 17181728788) (lf 14832738501) (lf 14832738501)) (node (lf 7449927727) (lf 990879885126008852) (lf 7449927727) (lf 7449927727))) (node (node (lf 3825410071) (lf 10604306462) (lf 3825410071) (lf 3825410071)) (node (lf 33538661720085) (lf 9150566944242804670516) (lf 33538661720085) (lf 33538661720085)) (node (lf 5839151127) (lf 140752723378208) (lf 5839151127) (lf 5839151127)) (node (lf 8121147479) (lf 6789149501329412243482) (lf 8121147479) (lf 8121147479))) (node (node (lf 4228112411) (lf 86867861291036) (lf 4228112411) (lf 4228112411)) (node (lf 68723570860085) (lf 9372080998813587701818) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510305359) (lf 1022424880169648188) (lf 6510305359) (lf 6510305359)) (node (lf 9445872513900345000124) (lf 8117396144929766834212) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1368199) (lf 3424565) (lf 1153029269363392572) (lf 1368199)) (node (lf 8486285992611741450374) (lf 837756398552432670) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973286983) (lf 9372081016405773746266) (lf 5973286983) (lf 5973286983)) (node (lf 16712016103) (lf 7010483402019495477262) (lf 16712016103) (lf 16712016103))) (node (node (lf 1187857) (lf 3211625) (lf 1187857) (lf 1187857)) (node (lf 34637904994343) (lf 119858445107246) (lf 34637904994343) (lf 34637904994343)) (node (lf 114363102478478) (lf 1022435872735952918) (lf 114363102478478) (lf 114363102478478)) (node (lf 140753327751344) (lf 972880879511109652) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 32437673631771) (lf 139647037456438) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638441930775) (lf 786486) (lf 34638441930775) (lf 34638441930775)) (node (lf 1777753) (lf 846767996055027750) (lf 1777753) (lf 1777753)) (node (lf 66527500640313) (lf 1153025968546758682) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 720663361889681550) (lf 981883680853491740) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 138551150198956) (lf 14362083414) (lf 138551150198956) (lf 138551150198956)) (node (lf 5839118367) (lf 140752723607612) (lf 5839118367) (lf 5839118367)) (node (lf 3195139) (lf 8117396146029278461990) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1384583) (lf 3522875) (lf 1153040265822011472) (lf 1384583)) (node (lf 11879653543) (lf 963857188119035934) (lf 11879653543) (lf 11879653543)) (node (lf 15638077641) (lf 846754801915494414) (lf 15638077641) (lf 15638077641)) (node (lf 811051) (lf 1153022669206519822) (lf 811051) (lf 811051))) (node (node (lf 14027202705) (lf 3252619) (lf 14027202705) (lf 14027202705)) (node (lf 855780697969082534) (lf 1035923578652721198) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 941365585509941392) (lf 1022425977399590938) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007219) (lf 6789122477532624715798) (lf 2007219) (lf 2007219))) (node (node (lf 837756402512576650) (lf 17046683653) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 136901614280857) (lf 1144034160575987766) (lf 136901614280857) (lf 136901614280857)) (node (lf 6241869851) (lf 1022420481317765168) (lf 6241869851) (lf 6241869851)) (node (lf 136905641238713) (lf 1153018272367902752) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10805821592) (lf 1135009369000722460) (lf 10805821592) (lf 10805821592)) (node (lf 140200551768223) (lf 17046683744) (lf 140200551768223) (lf 140200551768223)) (node (lf 12986944727638820388896) (lf 140752723673156) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3244303) (lf 6936804530807277813808) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548871) (lf 3490077) (lf 8117504237917893689392) (lf 548871)) (node (lf 88255274414891845003001860) (lf 1144027563506122780) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13490495683) (lf 8412679181188222074958) (lf 13490495683) (lf 13490495683)) (node (lf 9003074085041039229124) (lf 140754334449752) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 13758734475) (lf 3178833) (lf 13758734475) (lf 13758734475)) (node (lf 12550791339) (lf 11543511084) (lf 12550791339) (lf 12550791339)) (node (lf 12249124504285601153092) (lf 103360737280020) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1941733) (lf 828746997589819412) (lf 1941733) (lf 1941733))) (node (node (lf 87421443301523) (lf 3539327) (lf 87421443301523) (lf 87421443301523)) (node (lf 3557187619) (lf 125356405981236) (lf 3557187619) (lf 3557187619)) (node (lf 134155184308434) (lf 1022424878290599968) (lf 134155184308434) (lf 134155184308434)) (node (lf 16712114405) (lf 7969849206241004863510) (lf 16712114405) (lf 16712114405))) (node (node (lf 2214846491) (lf 136347495694343) (lf 2214846491) (lf 2214846491)) (node (lf 105015911276715) (lf 9371873833230728282170) (lf 105015911276715) (lf 105015911276715)) (node (lf 68725718605853) (lf 1022431476971077688) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056379) (lf 1153035864554209312) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1597603) (lf 3309863) (lf 7969930289725995352120) (lf 1597603)) (node (lf 1368103) (lf 94568603549726) (lf 1368103) (lf 1368103)) (node (lf 118211393167559) (lf 1035945568885276758) (lf 118211393167559) (lf 118211393167559)) (node (lf 1044962122311188646) (lf 7010438366023221690382) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 96217938927759) (lf 3318163) (lf 96217938927759) (lf 96217938927759)) (node (lf 12684992683) (lf 9371756733043346669614) (lf 12684992683) (lf 12684992683)) (node (lf 1695823) (lf 1130491477466808342) (lf 1695823) (lf 1695823)) (node (lf 17248919785) (lf 990882084149297172) (lf 17248919785) (lf 17248919785))) (node (node (lf 5972893717) (lf 11678048302) (lf 5972893717) (lf 5972893717)) (node (lf 101716973740197) (lf 9150611980239078457396) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748119) (lf 1022418281489170468) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800631) (lf 6936768489915630878746) (lf 8523800631) (lf 8523800631))) (node (node (lf 4228112399) (lf 11543085084) (lf 4228112399) (lf 4228112399)) (node (lf 33538661785629) (lf 136353133035596) (lf 33538661785629) (lf 33538661785629)) (node (lf 8523620439) (lf 936852083230507068) (lf 8523620439) (lf 8523620439)) (node (lf 141304358953151) (lf 8117414159328276348964) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 335879) (lf 3424567) (lf 8117540273311982485564) (lf 335879)) (node (lf 1384489) (lf 119857371365406) (lf 1384489) (lf 1384489)) (node (lf 7047028805) (lf 1144050653250650208) (lf 7047028805) (lf 7047028805)) (node (lf 16712016101) (lf 1153009475066789902) (lf 16712016101) (lf 16712016101))) (node (node (lf 3288604689) (lf 3342697) (lf 3288604689) (lf 3288604689)) (node (lf 34637770711055) (lf 136351119769646) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750412365) (lf 1022405086678351898) (lf 53331750412365) (lf 53331750412365)) (node (lf 958547) (lf 140750239547412) (lf 958547) (lf 958547))) (node (node (lf 50031738707979) (lf 1116994970222804999) (lf 50031738707979) (lf 50031738707979)) (node (lf 93696104730989123407855638) (lf 16912449590) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691900403601495359512) (lf 1130507971215212582) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 13872496543862660726840) (lf 6493992592248802672672) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 855771350710796430) (lf 1135006070465789980) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 34638576148511) (lf 138552827412566) (lf 34638576148511) (lf 34638576148511)) (node (lf 12913288357932333383710) (lf 1130517868430622782) (lf 12913288357932333383710) (lf 12913288357932333383710)) (node (lf 3416479) (lf 8117414160427787976742) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1646737) (lf 3350935) (lf 1646737) (lf 1646737)) (node (lf 12416524453) (lf 9371927861033094037534) (lf 12416524453) (lf 12416524453)) (node (lf 6107537483) (lf 1022425976594284558) (lf 6107537483) (lf 6107537483)) (node (lf 2056429) (lf 7674701296663068655630) (lf 2056429) (lf 2056429))) (node (node (lf 1812127763) (lf 3449251) (lf 1812127763) (lf 1812127763)) (node (lf 855780147877691534) (lf 837768490630168628) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1794259) (lf 1130522264061280282) (lf 1794259) (lf 1794259)) (node (lf 2023603) (lf 8117288050842128351254) (lf 2023603) (lf 2023603))) (node (node (lf 981886983751221386) (lf 963883579015348302) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1116994424494424216) (lf 139646433230902) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 104576584816600607743361050) (lf 1130507971886301232) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 141303956054201) (lf 7969822190140798730272) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1335331) (lf 14362001436) (lf 1335331) (lf 1335331)) (node (lf 139650795946142) (lf 136354877866086) (lf 139650795946142) (lf 139650795946142)) (node (lf 811075) (lf 1022435875957178438) (lf 811075) (lf 811075)) (node (lf 3178773) (lf 7010609521500759752752) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 286739) (lf 3277089) (lf 1153042462697816112) (lf 286739)) (node (lf 125905424130211) (lf 1135024762163740700) (lf 125905424130211) (lf 125905424130211)) (node (lf 13758963909) (lf 9298140911126400680014) (lf 13758963909) (lf 13758963909)) (node (lf 9003074083391570215076) (lf 140754334482524) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112161729937546) (lf 3342673) (lf 112161729937546) (lf 112161729937546)) (node (lf 6862972516324592599178) (lf 139649520484396) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121509793849541) (lf 124807723646996) (lf 121509793849541) (lf 121509793849541)) (node (lf 16980484325) (lf 990876586591076372) (lf 16980484325) (lf 16980484325))) (node (node (lf 711652314142883974) (lf 98959536390151) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12148170899) (lf 139650057355316) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 1022431475360464928) (lf 1761367) (lf 1761367)) (node (lf 2072821) (lf 1153042460952985622) (lf 2072821) (lf 2072821))) (node (node (lf 34636831121423) (lf 1035953267681312868) (lf 34636831121423) (lf 34636831121423)) (node (lf 9224227824150620029098) (lf 9371909862027747311674) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718491165) (lf 140749837197368) (lf 68725718491165) (lf 68725718491165)) (node (lf 14020088513050675216444) (lf 8117315080136474017828) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 565253) (lf 3522863) (lf 8560280143281303289912) (lf 565253)) (node (lf 88858040197222780681601030) (lf 6862999530218191224862) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023109831) (lf 9372081014206750490710) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731273498697) (lf 5903651735997144842254) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 113810124955787) (lf 3424613) (lf 113810124955787) (lf 113810124955787)) (node (lf 12685025453) (lf 95663954509870) (lf 12685025453) (lf 12685025453)) (node (lf 43435743043599) (lf 1022418280549646358) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906513073) (lf 140749299908628) (lf 15906513073) (lf 15906513073))) (node (node (lf 10805780631) (lf 1026919677798285319) (lf 10805780631) (lf 10805780631)) (node (lf 846777897163571364) (lf 981886979388424246) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 118211661586583) (lf 1022424878559035428) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114800375) (lf 6936804518712649908250) (lf 17114800375) (lf 17114800375))) (node (node (lf 88521357582479) (lf 810743593928343580) (lf 88521357582479) (lf 88521357582479)) (node (lf 11658900734476825231388) (lf 119860592590926) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 8523620383) (lf 1022435875286089788) (lf 8523620383) (lf 8523620383)) (node (lf 140754603163838) (lf 6789194543922755797030) (lf 140754603163838) (lf 140754603163838)))) (node (node (node (lf 335889) (lf 3227961) (lf 7969930293024530235454) (lf 335889)) (node (lf 7046766631) (lf 136350046027806) (lf 7046766631) (lf 7046766631)) (node (lf 13490512069) (lf 124804099375118) (lf 13490512069) (lf 13490512069)) (node (lf 16712016041) (lf 7674593210272011567118) (lf 16712016041) (lf 16712016041))) (node (node (lf 10805715087) (lf 3506539) (lf 10805715087) (lf 10805715087)) (node (lf 105015240155307) (lf 927837187193028654) (lf 105015240155307) (lf 105015240155307)) (node (lf 12396644407632502259728) (lf 1022413882771505178) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 811091) (lf 140752253059092) (lf 811091) (lf 811091))) (node (node (lf 85232590957989897477251082) (lf 14630838362) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 31339772813353) (lf 981897974504865846) (lf 31339772813353) (lf 31339772813353)) (node (lf 16711885015) (lf 1130517866820010022) (lf 16711885015) (lf 16711885015)) (node (lf 141303956299961) (lf 6789149504627947126816) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10625473221738958618640) (lf 119852807667740) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 69823216705567) (lf 126458467762266) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510321697) (lf 140752723623998) (lf 6510321697) (lf 6510321697)) (node (lf 3178761) (lf 7969849215037097885734) (lf 3178761) (lf 3178761)))) (node (node (node (lf 900812294652559494) (lf 3260741) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 15637881001) (lf 95669054717996) (lf 15637881001) (lf 15637881001)) (node (lf 14698520779) (lf 1130524462279262222) (lf 14698520779) (lf 14698520779)) (node (lf 1859755) (lf 1153029266276384782) (lf 1859755) (lf 1859755))) (node (node (lf 12013756563) (lf 3375485) (lf 12013756563) (lf 12013756563)) (node (lf 1369121227842879504) (lf 98962489393204) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14430134467) (lf 140752723329050) (lf 14430134467) (lf 14430134467)) (node (lf 1859795) (lf 8117315072439892623382) (lf 1859795) (lf 1859795))) (node (node (lf 33537051025429) (lf 1117005966346223694) (lf 33537051025429) (lf 33537051025429)) (node (lf 34638710399003) (lf 119859250413626) (lf 34638710399003) (lf 34638710399003)) (node (lf 120410684874907) (lf 1130517867491098672) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445854497302812229816) (lf 7674692299359418548256) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 11476967587) (lf 15435874332) (lf 11476967587) (lf 11476967587)) (node (lf 5570617411) (lf 139654620758136) (lf 5570617411) (lf 5570617411)) (node (lf 1859779) (lf 140754334302278) (lf 1859779) (lf 1859779)) (node (lf 3293461) (lf 7969840213335401267248) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138823) (lf 3195173) (lf 8117414170323392626744) (lf 1138823)) (node (lf 99517413531813) (lf 139646433230876) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 1135020364117311566) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 693632409685622798) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 25840603766799) (lf 3277145) (lf 25840603766799) (lf 25840603766799)) (node (lf 90673421238059478307651620) (lf 8412679162496524402732) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306155323589) (lf 124809065988116) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484269) (lf 846764694902669332) (lf 16980484269) (lf 16980484269))) (node (node (lf 963857191810515078) (lf 113258757996572) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1482805) (lf 963869282746941492) (lf 1482805) (lf 1482805)) (node (lf 5973401671) (lf 1022438072430329888) (lf 5973401671) (lf 5973401671)) (node (lf 2007221) (lf 7674566195271317061658) (lf 2007221) (lf 2007221))) (node (node (lf 34636696870935) (lf 1144040758250029158) (lf 34636696870935) (lf 34636696870935)) (node (lf 9224227823600260169882) (lf 1026922976333529146) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053766861) (lf 855787289937690684) (lf 139103053766861) (lf 139103053766861)) (node (lf 141304224719037) (lf 8117360116132747804708) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 319495) (lf 3260721) (lf 7969849227131725791292) (lf 319495)) (node (lf 127004935774371) (lf 1026907583170396190) (lf 127004935774371) (lf 127004935774371)) (node (lf 8486466157489772093574) (lf 8486529214475047567450) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108807751456828358694338600) (lf 8117261024846317568014) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7600770206283894702214) (lf 3408231) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 15906218149) (lf 8043618181331607306286) (lf 15906218149) (lf 15906218149)) (node (lf 114912858267791) (lf 1022424877619511318) (lf 114912858267791) (lf 114912858267791)) (node (lf 17248690353) (lf 990893079265738772) (lf 17248690353) (lf 17248690353))) (node (node (lf 14563942553) (lf 113258757996598) (lf 14563942553) (lf 14563942553)) (node (lf 1098981675319574692) (lf 13690830902) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1108004270019068054) (lf 1044959919126413348) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 17114783959) (lf 7674692296060883664922) (lf 17114783959) (lf 17114783959))) (node (node (lf 105014032031895) (lf 98959670804508) (lf 105014032031895) (lf 105014032031895)) (node (lf 139100905971885) (lf 136353267253326) (lf 139100905971885) (lf 139100905971885)) (node (lf 8523571279) (lf 1044938474623098940) (lf 8523571279) (lf 8523571279)) (node (lf 17249067257) (lf 8560081975002093977638) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 598057) (lf 3391803) (lf 1153040264614051902) (lf 598057)) (node (lf 3825606697) (lf 8043708244528061857822) (lf 3825606697) (lf 3825606697)) (node (lf 14027399365) (lf 1022407284896333838) (lf 14027399365) (lf 14027399365)) (node (lf 892971) (lf 1153018271159943182) (lf 892971) (lf 892971))) (node (node (lf 1450129) (lf 3391859) (lf 1450129) (lf 1450129)) (node (lf 105015240155279) (lf 9371909855430677545006) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027448521) (lf 1130506870898262042) (lf 14027448521) (lf 14027448521)) (node (lf 2023669) (lf 7010456384819777716246) (lf 2023669) (lf 2023669))) (node (node (lf 120407194820747) (lf 15436144742) (lf 120407194820747) (lf 120407194820747)) (node (lf 94300641405253634983526424) (lf 119853210615862) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 16711885001) (lf 140752723427366) (lf 16711885001) (lf 16711885001)) (node (lf 141303956283625) (lf 6789194540624220913696) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10625756950164884619280) (lf 139646432886812) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 69823216607263) (lf 15301640288) (lf 69823216607263) (lf 69823216607263)) (node (lf 53332555800657) (lf 1130517868833275972) (lf 53332555800657) (lf 53332555800657)) (node (lf 3293449) (lf 8117450189224807006246) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1269899) (lf 3211591) (lf 1269899) (lf 1269899)) (node (lf 3959791659) (lf 918828887084285996) (lf 3959791659) (lf 3959791659)) (node (lf 13893197963) (lf 124804636262420) (lf 13893197963) (lf 13893197963)) (node (lf 1126029664382959786) (lf 1153035863346249742) (lf 1126029664382959786) (lf 1126029664382959786))) (node (node (lf 10182728842672787832836) (lf 3473789) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11879702697) (lf 8043618184630142189620) (lf 11879702697) (lf 11879702697)) (node (lf 14832836819) (lf 1022408385615937568) (lf 14832836819) (lf 14832836819)) (node (lf 2007157) (lf 6936804516513626652694) (lf 2007157) (lf 2007157))) (node (node (lf 51129505521685) (lf 1035945571099918422) (lf 51129505521685) (lf 51129505521685)) (node (lf 94905178115550791936065562) (lf 136351925076026) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9224362949183415074970) (lf 140752723509296) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2056315) (lf 7674701306558673305632) (lf 2056315) (lf 2056315))) (node (node (lf 12013887651) (lf 112156629106716) (lf 12013887651) (lf 12013887651)) (node (lf 14161600707) (lf 981896875395989580) (lf 14161600707) (lf 14161600707)) (node (lf 59930162274341) (lf 1130524466708447312) (lf 59930162274341) (lf 59930162274341)) (node (lf 3227927) (lf 7674701315354766327856) (lf 3227927) (lf 3227927)))))) (node (node (node (node (node (lf 155653) (lf 3195163) (lf 8117450194722365145136) (lf 155653)) (node (lf 55528894341157) (lf 1035941170838618140) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681079912863791333380) (lf 1144026463994642508) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307766132901) (lf 1022438076188426328) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 13624270987) (lf 3440973) (lf 13624270987) (lf 13624270987)) (node (lf 12550774955) (lf 113261241024556) (lf 12550774955) (lf 12550774955)) (node (lf 100344827939109294114947140) (lf 124805710135316) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389501005) (lf 855766396733407252) (lf 8389501005) (lf 8389501005))) (node (node (lf 84022336846697872777953286) (lf 3408255) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1466419) (lf 117659824472116) (lf 1466419) (lf 1466419)) (node (lf 16443482309) (lf 1130506871300915232) (lf 16443482309) (lf 16443482309)) (node (lf 8389566517) (lf 8117414151631694954518) (lf 8389566517) (lf 8389566517))) (node (node (lf 18144022454295) (lf 1135026961925505114) (lf 18144022454295) (lf 18144022454295)) (node (lf 103916399648939) (lf 8043708259921224646714) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555816989) (lf 1130507972423172152) (lf 53332555816989) (lf 53332555816989)) (node (lf 2072827) (lf 7969930276531855818784) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1597579) (lf 3211559) (lf 1153025970560024632) (lf 1597579)) (node (lf 1026919682362613922) (lf 1144050653250650140) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 98531217821732469624815622) (lf 9298140915524447191126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805189808295) (lf 5903633721598635327502) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81605370651179753903570950) (lf 3490139) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11879686315) (lf 6862999539014284247086) (lf 11879686315) (lf 11879686315)) (node (lf 15906480325) (lf 17181925396) (lf 15906480325) (lf 15906480325)) (node (lf 8523735119) (lf 140748226035732) (lf 8523735119) (lf 8523735119))) (node (node (lf 5972893719) (lf 927828393717252126) (lf 5972893719) (lf 5972893719)) (node (lf 93091568025198314593337380) (lf 9298140896832749518900) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 47834326425623) (lf 140754333990944) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147447) (lf 7674593216869081333786) (lf 8121147447) (lf 8121147447))) (node (node (lf 34636696838159) (lf 1116979577059786780) (lf 34636696838159) (lf 34636696838159)) (node (lf 33539064438813) (lf 117661435084876) (lf 33539064438813) (lf 33539064438813)) (node (lf 8523620443) (lf 891816086956720188) (lf 8523620443) (lf 8523620443)) (node (lf 9335178535360133824700) (lf 8560118002699601379364) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1630343) (lf 3473717) (lf 1153030368875036732) (lf 1630343)) (node (lf 1035920284480454790) (lf 112160789856286) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047028807) (lf 1144039658134208608) (lf 7047028807) (lf 7047028807)) (node (lf 15638257833) (lf 7674566188674247294990) (lf 15638257833) (lf 15638257833))) (node (node (lf 2214731791) (lf 3228009) (lf 2214731791) (lf 2214731791)) (node (lf 26941189316623) (lf 11677728814) (lf 26941189316623) (lf 26941189316623)) (node (lf 114363102445710) (lf 1022438071759241238) (lf 114363102445710) (lf 114363102445710)) (node (lf 140753059315888) (lf 990895278289027092) (lf 140753059315888) (lf 140753059315888))) (node (node (lf 50029859676187) (lf 12483354682) (lf 50029859676187) (lf 50029859676187)) (node (lf 31339772698647) (lf 15301640246) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348809) (lf 1022420480646676518) (lf 53332287348809) (lf 53332287348809)) (node (lf 13872496543863466164312) (lf 8117450182627737239578) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 855771900802187414) (lf 1026919677798285340) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 138551150149804) (lf 125358687682646) (lf 138551150149804) (lf 138551150149804)) (node (lf 8523538463) (lf 140754334220348) (lf 8523538463) (lf 8523538463)) (node (lf 3260675) (lf 8560118003799113007142) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1646727) (lf 3195197) (lf 1153042464845299792) (lf 1646727)) (node (lf 12416524455) (lf 9371909846634584522782) (lf 12416524455) (lf 12416524455)) (node (lf 15638143177) (lf 1022420479036063758) (lf 15638143177) (lf 15638143177)) (node (lf 614443) (lf 7010609502809062080526) (lf 614443) (lf 614443))) (node (node (lf 1204243) (lf 3375481) (lf 1204243) (lf 1204243)) (node (lf 792729753094504590) (lf 1135002771931267118) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1728595) (lf 1022431474957811738) (lf 1728595) (lf 1728595)) (node (lf 2056439) (lf 6936696430122569564182) (lf 2056439) (lf 2056439))) (node (node (lf 981871590588432522) (lf 17046683655) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 101716906541208) (lf 125351037239350) (lf 101716906541208) (lf 101716906541208)) (node (lf 6107586635) (lf 846773495223779376) (lf 6107586635) (lf 6107586635)) (node (lf 136905641107641) (lf 6936804522011184791584) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10805821584) (lf 1144016568389681180) (lf 10805821584) (lf 10805821584)) (node (lf 105015844126878) (lf 136354743648356) (lf 105015844126878) (lf 105015844126878)) (node (lf 1859683) (lf 140754334285892) (lf 1859683) (lf 1859683)) (node (lf 3260687) (lf 8117396151526836600880) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 155659) (lf 3178785) (lf 8560226095687728234544) (lf 155659)) (node (lf 88255274414894044227608580) (lf 981902372551442460) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13758931139) (lf 9298122896727891165262) (lf 13758931139) (lf 13758931139)) (node (lf 9003074085041039229092) (lf 1044959922884509788) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 13758734481) (lf 3244369) (lf 13758734481) (lf 13758734481)) (node (lf 11745452171) (lf 125355869110316) (lf 11745452171) (lf 11745452171)) (node (lf 114912724082885) (lf 124807186710548) (lf 114912724082885) (lf 114912724082885)) (node (lf 2072813) (lf 846761396367736852) (lf 2072813) (lf 2072813))) (node (node (lf 118207768879251) (lf 125353386082309) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959873587) (lf 126455917625396) (lf 3959873587) (lf 3959873587)) (node (lf 134154915823812) (lf 1130511269347491872) (lf 134154915823812) (lf 134154915823812)) (node (lf 2040053) (lf 8117423158830949711894) (lf 2040053) (lf 2040053))) (node (node (lf 18144022421519) (lf 138547525812320) (lf 18144022421519) (lf 18144022421519)) (node (lf 105015911276699) (lf 8043744288718243676218) (lf 105015911276699) (lf 105015911276699)) (node (lf 68725987057741) (lf 1130517868027969592) (lf 68725987057741) (lf 68725987057741)) (node (lf 2072701) (lf 8117540257918819696672) (lf 2072701) (lf 2072701)))) (node (node (node (lf 873787397950750854) (lf 3326247) (lf 8117504242315940200504) (lf 873787397950750854)) (node (lf 56628540153895) (lf 6641611579735509680158) (lf 56628540153895) (lf 56628540153895)) (node (lf 118211393151171) (lf 1135024762163822678) (lf 118211393151171) (lf 118211393151171)) (node (lf 1108012517094375590) (lf 7969669057857863204878) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 113810124972175) (lf 3490145) (lf 113810124972175) (lf 113810124972175)) (node (lf 103915728511141) (lf 11677384750) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465223) (lf 1022407285433204758) (lf 5436465223) (lf 5436465223)) (node (lf 15906709713) (lf 828753594659684372) (lf 15906709713) (lf 15906709713))) (node (node (lf 3825475609) (lf 963865986829303854) (lf 3825475609) (lf 3825475609)) (node (lf 103915996995749) (lf 9150620987438333214772) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804250415303) (lf 846766896543399972) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798679) (lf 7674638252865355120666) (lf 7986798679) (lf 7986798679))) (node (node (lf 88521357615255) (lf 94564442800156) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570810925) (lf 138552156323916) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510272543) (lf 1022431477239513148) (lf 6510272543) (lf 6510272543)) (node (lf 140754603163894) (lf 1153024869706203172) (lf 140754603163894) (lf 140754603163894)))) (node (node (node (lf 598023) (lf 3473719) (lf 1153040264479834172) (lf 598023)) (node (lf 2751782949) (lf 10603986974) (lf 2751782949) (lf 2751782949)) (node (lf 5973352521) (lf 1144052852273938528) (lf 5973352521) (lf 5973352521)) (node (lf 15638241449) (lf 1153011674090078222) (lf 15638241449) (lf 15638241449))) (node (node (lf 5436088337) (lf 3359083) (lf 5436088337) (lf 5436088337)) (node (lf 61026049777679) (lf 138550143057966) (lf 61026049777679) (lf 61026049777679)) (node (lf 12396644407632502292552) (lf 1130491477735243802) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 958515) (lf 140750642249748) (lf 958515) (lf 958515))) (node (node (lf 85231410240267290920763402) (lf 13691314252) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 93696104703966975552176150) (lf 17046683702) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103972048137830297584074776) (lf 1022424878693253158) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 13872496542763149099064) (lf 6789140497428692369440) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1318945) (lf 102258474139676) (lf 1318945) (lf 1318945)) (node (lf 69823216705591) (lf 139652339056726) (lf 69823216705591) (lf 69823216705591)) (node (lf 12913288357932064948254) (lf 1022438074443595838) (lf 12913288357932064948254) (lf 12913288357932064948254)) (node (lf 3514795) (lf 8560136018197622521894) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384601) (lf 3547567) (lf 1384601) (lf 1384601)) (node (lf 15637749925) (lf 1026907583170740254) (lf 15637749925) (lf 15637749925)) (node (lf 6107553867) (lf 1022431474152505358) (lf 6107553867) (lf 6107553867)) (node (lf 1941707) (lf 7969849201842958352398) (lf 1941707) (lf 1941707))) (node (node (lf 10403111059) (lf 3473785) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 12080037940) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 1022438072027676698) (lf 1728707) (lf 1728707)) (node (lf 2056419) (lf 1153009475603660822) (lf 2056419) (lf 2056419))) (node (node (lf 18143888236565) (lf 113258758144078) (lf 18143888236565) (lf 18143888236565)) (node (lf 136351858360472) (lf 112162668904506) (lf 136351858360472) (lf 136351858360472)) (node (lf 121510733439179) (lf 1022424879364341808) (lf 121510733439179) (lf 121510733439179)) (node (lf 136904835801273) (lf 8117396142730743578656) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2617548835) (lf 14630469660) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 138553901154406) (lf 1597507) (lf 1597507)) (node (lf 811043) (lf 1022438074980466758) (lf 811043) (lf 811043)) (node (lf 3195157) (lf 7231970450385677025328) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 548883) (lf 3326241) (lf 1153049059767681072) (lf 548883)) (node (lf 99517413499043) (lf 1144031961552699420) (lf 99517413499043) (lf 99517413499043)) (node (lf 15369576645) (lf 9371927887421373104206) (lf 15369576645) (lf 15369576645)) (node (lf 1892455) (lf 140753059471464) (lf 1892455) (lf 1892455))) (node (node (lf 13691617418) (lf 3178841) (lf 13691617418) (lf 13691617418)) (node (lf 1417261) (lf 8043699245025388494892) (lf 1417261) (lf 1417261)) (node (lf 13758980293) (lf 124807857881108) (lf 13758980293) (lf 13758980293)) (node (lf 15906676941) (lf 140747823333396) (lf 15906676941) (lf 15906676941))) (node (node (lf 7895918115861830975622) (lf 9060139036) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12550824099) (lf 8486430114392524308532) (lf 12550824099) (lf 12550824099)) (node (lf 5973401683) (lf 1130517866417356832) (lf 5973401683) (lf 5973401683)) (node (lf 16980549813) (lf 6789122479731647971354) (lf 16980549813) (lf 16980549813))) (node (node (lf 2214846479) (lf 1144039658738401380) (lf 2214846479) (lf 2214846479)) (node (lf 9224227824150620029082) (lf 981886979791339578) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839366271999406604316) (lf 140752723574840) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 14020088513050138345532) (lf 6789194542823244169252) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1105927) (lf 3178801) (lf 1153042463234687032) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 98966650126366) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7896134315035445444742) (lf 1026940568519573594) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500754985) (lf 6789095451536813932558) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 113811198697611) (lf 3457381) (lf 113811198697611) (lf 113811198697611)) (node (lf 15906250925) (lf 1035923578652377134) (lf 15906250925) (lf 15906250925)) (node (lf 5302181903) (lf 846759199962005526) (lf 5302181903) (lf 5302181903)) (node (lf 17248886993) (lf 846777889042399252) (lf 17248886993) (lf 17248886993))) (node (node (lf 12416393367) (lf 1035926879402246196) (lf 12416393367) (lf 12416393367)) (node (lf 9002857885867424759972) (lf 102261024309302) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 1022425978070679588) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130791) (lf 8117396139432208695322) (lf 16712130791) (lf 16712130791))) (node (node (lf 105014166282391) (lf 11677319196) (lf 105014166282391) (lf 105014166282391)) (node (lf 103916399665325) (lf 13825212494) (lf 103916399665325) (lf 103916399665325)) (node (lf 6107619407) (lf 990895278759051324) (lf 6107619407) (lf 6107619407)) (node (lf 140204511772862) (lf 6936768496512700645414) (lf 140204511772862) (lf 140204511772862)))) (node (node (node (lf 598033) (lf 3277113) (lf 8117504245614475083838) (lf 598033)) (node (lf 3288670245) (lf 138549069316126) (lf 3288670245) (lf 3288670245)) (node (lf 14027399367) (lf 1022399588314824718) (lf 14027399367) (lf 14027399367)) (node (lf 9150634525732254580904) (lf 1153012773601722382) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11879456911) (lf 3285391) (lf 11879456911) (lf 11879456911)) (node (lf 97318524510351) (lf 8486430111093989425198) (lf 97318524510351) (lf 97318524510351)) (node (lf 12396644407632368042000) (lf 1022418280818081818) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 811059) (lf 5903651740395191353366) (lf 811059) (lf 811059))) (node (node (lf 102815008776339) (lf 786437) (lf 102815008776339) (lf 102815008776339)) (node (lf 31339772813337) (lf 113256140750902) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564384921) (lf 1022435873809694758) (lf 14564384921) (lf 14564384921)) (node (lf 136905775456473) (lf 7010510433512864399392) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 87046200935750735069642768) (lf 6442893340) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 34638307647519) (lf 136354072559706) (lf 34638307647519) (lf 34638307647519)) (node (lf 6510288977) (lf 140754334236734) (lf 6510288977) (lf 6510288977)) (node (lf 3211529) (lf 8117423167627042734118) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1138699) (lf 3293509) (lf 1138699) (lf 1138699)) (node (lf 8560118009301034123428) (lf 783720899605282860) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13758980235) (lf 1044959917650018318) (lf 13758980235) (lf 13758980235)) (node (lf 2056395) (lf 8117459183229922230286) (lf 2056395) (lf 2056395))) (node (node (lf 14161240211) (lf 3391869) (lf 14161240211) (lf 14161240211)) (node (lf 1369121227842846736) (lf 1144013269854765108) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14430134419) (lf 140754333941786) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 1153012774138593302) (lf 1859763) (lf 1859763))) (node (node (lf 51129237069845) (lf 1144027564110495822) (lf 51129237069845) (lf 51129237069845)) (node (lf 94905178124558541550665770) (lf 12483035194) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1126020867820241098) (lf 1022438073504071728) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 9187586568371679461560) (lf 7969840204539308245024) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12013838499) (lf 16643981340) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 139654889193596) (lf 13356277955) (lf 13356277955)) (node (lf 1859747) (lf 1022435876628267088) (lf 1859747) (lf 1859747)) (node (lf 3326229) (lf 8117414165925346115632) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 1153024871048380472) (lf 1204359)) (node (lf 125906229469349) (lf 1035953265466703900) (lf 125906229469349) (lf 125906229469349)) (node (lf 47834058006599) (lf 1144027563506270286) (lf 47834058006599) (lf 47834058006599)) (node (lf 108203214782563297027211302) (lf 720654007852498958) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 43432789811215) (lf 3293529) (lf 43432789811215) (lf 43432789811215)) (node (lf 11068532865974057410602) (lf 9371909854331165917228) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 14027432133) (lf 124809334456340) (lf 14027432133) (lf 14027432133)) (node (lf 15906480301) (lf 855771894291628052) (lf 15906480301) (lf 15906480301))) (node (node (lf 1253401) (lf 117656804573212) (lf 1253401) (lf 1253401)) (node (lf 33538930286629) (lf 9150548929844295155764) (lf 33538930286629) (lf 33538930286629)) (node (lf 7986683991) (lf 1130524463487221792) (lf 7986683991) (lf 7986683991)) (node (lf 2023543) (lf 7969714100451206758426) (lf 2023543) (lf 2023543))) (node (node (lf 2080595991) (lf 1144050653250650119) (lf 2080595991) (lf 2080595991)) (node (lf 1548349) (lf 1135009369001033786) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 1022421581634715708) (lf 16980353229) (lf 16980353229)) (node (lf 141304224522429) (lf 8560081973902582349860) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 581639) (lf 3309873) (lf 8117423179721670639676) (lf 581639)) (node (lf 127005338443943) (lf 102265185058846) (lf 127005338443943) (lf 127005338443943)) (node (lf 1646665) (lf 9371972930014716657754) (lf 1646665) (lf 1646665)) (node (lf 13282196222757233557544) (lf 6493974567954688507918) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 7600842263877932630150) (lf 3424615) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 15906349229) (lf 837765194645454894) (lf 15906349229) (lf 15906349229)) (node (lf 113813078204559) (lf 1022425977131155478) (lf 113813078204559) (lf 113813078204559)) (node (lf 140753327947984) (lf 140749836845076) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 14564139161) (lf 119855827861558) (lf 14564139161) (lf 14564139161)) (node (lf 1098981675520925860) (lf 13825065014) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 9076770979996205891734) (lf 140752723410980) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781975) (lf 8117414153830718210074) (lf 16577781975) (lf 16577781975))) (node (node (lf 105014032031887) (lf 837768490630152220) (lf 105014032031887) (lf 105014032031887)) (node (lf 103916332548268) (lf 138552290541646) (lf 103916332548268) (lf 103916332548268)) (node (lf 6107553823) (lf 1044959920737026108) (lf 6107553823) (lf 6107553823)) (node (lf 17249050873) (lf 1153018272770555942) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 79791760605869320014184452) (lf 3440955) (lf 1153042463637340222) (lf 79791760605869320014184452)) (node (lf 7046832169) (lf 927828391100006430) (lf 7046832169) (lf 7046832169)) (node (lf 14564270277) (lf 1022408384407977998) (lf 14564270277) (lf 14564270277)) (node (lf 909411) (lf 6936804512115580141582) (lf 909411) (lf 909411))) (node (node (lf 1712273) (lf 3424627) (lf 1712273) (lf 1712273)) (node (lf 105015105904807) (lf 981880382721572910) (lf 105015105904807) (lf 105015105904807)) (node (lf 14027448465) (lf 1022421579353014298) (lf 14027448465) (lf 14027448465)) (node (lf 2056437) (lf 8117261029244364079126) (lf 2056437) (lf 2056437))) (node (node (lf 120409073901723) (lf 16643981319) (lf 120409073901723) (lf 120409073901723)) (node (lf 11511308765289750265880) (lf 1026940568519524406) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 16711884953) (lf 140754334040102) (lf 16711884953) (lf 16711884953)) (node (lf 141303956283609) (lf 6936768493214165762080) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10625756950164750401552) (lf 12482723868) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 105015911243935) (lf 15435874400) (lf 105015911243935) (lf 105015911243935)) (node (lf 53332555800609) (lf 1022435875822960708) (lf 53332555800609) (lf 53332555800609)) (node (lf 3326217) (lf 7674737338654227218470) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1400971) (lf 3227975) (lf 1400971) (lf 1400971)) (node (lf 3154468899) (lf 981879282806997036) (lf 3154468899) (lf 3154468899)) (node (lf 14698504387) (lf 124804904730644) (lf 14698504387) (lf 14698504387)) (node (lf 1941613) (lf 1153040261392826382) (lf 1941613) (lf 1941613))) (node (node (lf 10182836929063844724740) (lf 3506557) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11879702673) (lf 837768493180338228) (lf 11879702673) (lf 11879702673)) (node (lf 14564352197) (lf 1022413883174158368) (lf 14564352197) (lf 14564352197)) (node (lf 8389599349) (lf 7010591492808599076886) (lf 8389599349) (lf 8389599349))) (node (node (lf 51131384602653) (lf 1117010364392734806) (lf 51131384602653) (lf 51131384602653)) (node (lf 94905178124557991190806554) (lf 138550948364346) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1126020317460381850) (lf 140754334122032) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1024123) (lf 7969849211738563002400) (lf 1024123) (lf 1024123))) (node (node (lf 8338730055520019054755) (lf 1026932871938015260) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 9298140910026889052236) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280644) (lf 1044959922079203408) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277079) (lf 7969849220534656024624) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 548869) (lf 3244315) (lf 1153029268558086192) (lf 548869)) (node (lf 88253503491431971867082756) (lf 1117005965339246620) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953940559313576148996) (lf 8043744299713359953998) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 134705812644005) (lf 1044959922616074328) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 11476885643) (lf 3457357) (lf 11476885643) (lf 11476885643)) (node (lf 11611234443) (lf 117659287601196) (lf 11611234443) (lf 11611234443)) (node (lf 12249052440094493458500) (lf 124806381305876) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 8389500973) (lf 990874387567788052) (lf 8389500973) (lf 8389500973))) (node (node (lf 84023517438318590189256710) (lf 3441023) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691421747) (lf 119858847760436) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269854691524) (lf 1022421579755667488) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 7852564533) (lf 1153024868766679062) (lf 7852564533) (lf 7852564533))) (node (node (lf 18144022454287) (lf 125351037239301) (lf 18144022454287) (lf 18144022454287)) (node (lf 103916399648923) (lf 927843784262795322) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718605901) (lf 1022424879901212728) (lf 68725718605901) (lf 68725718605901)) (node (lf 2089211) (lf 8117504229121800667168) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1335443) (lf 3227943) (lf 8117459206319666413624) (lf 1335443)) (node (lf 1026919682631049378) (lf 1144052852273938460) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 98531217821735768226848774) (lf 9371927891819419615318) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108013067185963206) (lf 6789077437138304417806) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 81605370723245044590043142) (lf 3342685) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 103915460059301) (lf 98967723868206) (lf 103915460059301) (lf 103915460059301)) (node (lf 15906611405) (lf 1022401787874983958) (lf 15906611405) (lf 15906611405)) (node (lf 8523735087) (lf 792723697592205332) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214797333) (lf 11543830572) (lf 2214797333) (lf 2214797333)) (node (lf 93091568025198314593337364) (lf 9371927873127721943092) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839052823) (lf 1022408385884373028) (lf 5839052823) (lf 5839052823)) (node (lf 8523800679) (lf 8117315074638915878938) (lf 8523800679) (lf 8523800679))) (node (node (lf 2080563215) (lf 810742494416699420) (lf 2080563215) (lf 2080563215)) (node (lf 68723570860077) (lf 119860458373196) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510305311) (lf 1022425979681292348) (lf 6510305311) (lf 6510305311)) (node (lf 2089087) (lf 7674692301558441803812) (lf 2089087) (lf 2089087)))) (node (node (node (lf 139271) (lf 3506485) (lf 7969930291925018607676) (lf 139271)) (node (lf 1035923583082487942) (lf 113260301500446) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5436416069) (lf 1135033558256894048) (lf 5436416069) (lf 5436416069)) (node (lf 136904835915977) (lf 7969714093854136991758) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3288473615) (lf 3260777) (lf 3288473615) (lf 3288473615)) (node (lf 34637904994319) (lf 125356003328046) (lf 34637904994319) (lf 34637904994319)) (node (lf 113813011087502) (lf 1044959918186889238) (lf 113813011087502) (lf 113813011087502)) (node (lf 974965) (lf 140750105313300) (lf 974965) (lf 974965))) (node (node (lf 50031738724379) (lf 927843786880041018) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638307581975) (lf 15435874358) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769431) (lf 1130506871703568422) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872496543863466164280) (lf 8117504225823265783834) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 855771900802187406) (lf 1035926877187244060) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1564735) (lf 126458199326806) (lf 1564735) (lf 1564735)) (node (lf 8523472927) (lf 1022424880303865918) (lf 8523472927) (lf 8523472927)) (node (lf 3293443) (lf 1153022670817132582) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1253521) (lf 3244349) (lf 1153042465382170712) (lf 1253521)) (node (lf 15637749927) (lf 981871586628550686) (lf 15637749927) (lf 15637749927)) (node (lf 1663051) (lf 1130507969604599822) (lf 1663051) (lf 1663051)) (node (lf 109412288176133264657432618) (lf 8117414147233648443406) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1543675923) (lf 3408249) (lf 1543675923) (lf 1543675923)) (node (lf 855780697969082510) (lf 1144009971320225838) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 6107619411) (lf 1130517866014703642) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 7010483406417541988374) (lf 2023651) (lf 2023651))) (node (node (lf 981886983952621714) (lf 17046757502) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 136351858458792) (lf 126450683084854) (lf 136351858458792) (lf 136351858458792)) (node (lf 6107586587) (lf 1130506872374657072) (lf 6107586587) (lf 6107586587)) (node (lf 141303956185305) (lf 7010591498306157215776) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 88521290481808) (lf 13690830876) (lf 88521290481808) (lf 88521290481808)) (node (lf 139650796044462) (lf 138553766936676) (lf 139650796044462) (lf 139650796044462)) (node (lf 827491) (lf 1022431477910601798) (lf 827491) (lf 827491)) (node (lf 3293455) (lf 8560118009296671146032) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 286731) (lf 3211553) (lf 1153035865627951152) (lf 286731)) (node (lf 95119098552483) (lf 117654187327516) (lf 95119098552483) (lf 95119098552483)) (node (lf 125907840311491) (lf 9371909873022863589454) (lf 125907840311491) (lf 125907840311491)) (node (lf 8707908163813707907236) (lf 1130531064583618652) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 11543904394) (lf 3260753) (lf 11543904394) (lf 11543904394)) (node (lf 12550758563) (lf 126455380754476) (lf 12550758563) (lf 12550758563)) (node (lf 121510062301387) (lf 124807320944660) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941709) (lf 855768595756695572) (lf 1941709) (lf 1941709))) (node (node (lf 118208171548823) (lf 126452897726469) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550840499) (lf 136351522422836) (lf 12550840499) (lf 12550840499)) (node (lf 134155184259268) (lf 1022425977802244128) (lf 134155184259268) (lf 134155184259268)) (node (lf 16712114357) (lf 1153025968278323222) (lf 16712114357) (lf 16712114357))) (node (node (lf 34636831121431) (lf 139646433230853) (lf 34636831121431) (lf 34636831121431)) (node (lf 105015911211163) (lf 963872581281824826) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332555702301) (lf 1022435875017654328) (lf 53332555702301) (lf 53332555702301)) (node (lf 14020088513050675347548) (lf 1153040262600785952) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 172037) (lf 3457325) (lf 1153035866164822072) (lf 172037)) (node (lf 56628003266595) (lf 8412499010814847860766) (lf 56628003266595) (lf 56628003266595)) (node (lf 127007486173379) (lf 1144031961552781398) (lf 127007486173379) (lf 127007486173379)) (node (lf 1908841) (lf 8117243010447808053262) (lf 1908841) (lf 1908841))) (node (node (lf 113811198713999) (lf 3514795) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879686309) (lf 963865983540707374) (lf 11879686309) (lf 11879686309)) (node (lf 44535523106831) (lf 1022408384944848918) (lf 44535523106831) (lf 44535523106831)) (node (lf 17248919761) (lf 828759092217905172) (lf 17248919761) (lf 17248919761))) (node (node (lf 5972959257) (lf 12080701492) (lf 5972959257) (lf 5972959257)) (node (lf 103916265447589) (lf 9372080995515052818484) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441649815) (lf 1022420480512458788) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798647) (lf 8117360110635189665818) (lf 7986798647) (lf 7986798647))) (node (node (lf 88521357615247) (lf 1116987273641295900) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570810909) (lf 139651667968076) (lf 68723570810909) (lf 68723570810909)) (node (lf 8523620431) (lf 1130517868296405052) (lf 8523620431) (lf 8523620431)) (node (lf 1153061709118619838) (lf 8117423166527531106340) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 204805) (lf 3522871) (lf 1153042463503122492) (lf 204805)) (node (lf 3288670247) (lf 125354929586206) (lf 3288670247) (lf 3288670247)) (node (lf 7047094345) (lf 124805710831654) (lf 7047094345) (lf 7047094345)) (node (lf 136904835899593) (lf 6789149494732342476814) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5436219409) (lf 3391851) (lf 5436219409) (lf 5436219409)) (node (lf 91277957943850287122169894) (lf 139649654702126) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 101553310987325458780586000) (lf 1022407285701640218) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974947) (lf 990906273405468692) (lf 974947) (lf 974947))) (node (node (lf 85232590831888008332066826) (lf 13825531982) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 93696104730988573316399126) (lf 112156629106742) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12691900407449987383320) (lf 1022425978204897318) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 141303956300009) (lf 6936714450018637217824) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 53328528793629) (lf 442396) (lf 53328528793629) (lf 53328528793629)) (node (lf 34638576082975) (lf 14630518874) (lf 34638576082975) (lf 34638576082975)) (node (lf 6510321753) (lf 1130524465500487742) (lf 6510321753) (lf 6510321753)) (node (lf 3547567) (lf 1153024869840420902) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646745) (lf 3178821) (lf 1646745) (lf 1646745)) (node (lf 12416589993) (lf 1144001175227203614) (lf 12416589993) (lf 12416589993)) (node (lf 13893214411) (lf 1130517865209397262) (lf 13893214411) (lf 13893214411)) (node (lf 1941675) (lf 8117423154432903200782) (lf 1941675) (lf 1941675))) (node (node (lf 12013723795) (lf 3187075) (lf 12013723795) (lf 12013723795)) (node (lf 11215841098488869093392) (lf 918833285130797108) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728659) (lf 1130524463084568602) (lf 1728659) (lf 1728659)) (node (lf 2056403) (lf 6936723451720333836310) (lf 2056403) (lf 2056403))) (node (node (lf 33537319477275) (lf 1026933973798649934) (lf 33537319477275) (lf 33537319477275)) (node (lf 1116994424494424216) (lf 113262180548666) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 121510733439131) (lf 1022425978875985968) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445854497302812360920) (lf 1153022670414479392) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 87650737709102135901454371) (lf 786460) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 4765294659) (lf 139653412798566) (lf 4765294659) (lf 4765294659)) (node (lf 1876195) (lf 1044959921408114758) (lf 1876195) (lf 1876195)) (node (lf 3227925) (lf 7305757426680649449520) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 548899) (lf 3522851) (lf 7010609525898806263864) (lf 548899)) (node (lf 125905692565667) (lf 119853210615836) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369609413) (lf 1026933971449806926) (lf 15369609413) (lf 15369609413)) (node (lf 57731273252903) (lf 140754334580840) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13691617424) (lf 3211609) (lf 13691617424) (lf 13691617424)) (node (lf 33538393350181) (lf 918828888426643500) (lf 33538393350181) (lf 33538393350181)) (node (lf 14832738507) (lf 124808529051668) (lf 14832738507) (lf 14832738507)) (node (lf 15906676909) (lf 738678302235164692) (lf 15906676909) (lf 15906676909))) (node (node (lf 963853893275631750) (lf 102263641554972) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12550824083) (lf 9298086853637220974644) (lf 12550824083) (lf 12550824083)) (node (lf 48934106587207) (lf 1022435873407041568) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007269) (lf 6936696432321592819738) (lf 2007269) (lf 2007269))) (node (node (lf 4228128799) (lf 1117019159478976519) (lf 4228128799) (lf 4228128799)) (node (lf 9224227824150619963546) (lf 9298140900131284402234) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853197) (lf 140749837393976) (lf 14832853197) (lf 14832853197)) (node (lf 114852565098911132447113276) (lf 6936768495413189017636) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 122887) (lf 3211569) (lf 7305766440476973973564) (lf 122887)) (node (lf 88859811120682653817520134) (lf 9371756724247253647390) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486430125394151096454) (lf 1135026961187078234) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500738601) (lf 6936669404126758780942) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 113811198828687) (lf 3506533) (lf 113811198828687) (lf 113811198828687)) (node (lf 12684992677) (lf 1144009971319881774) (lf 12684992677) (lf 12684992677)) (node (lf 114912858300615) (lf 1022420479572934678) (lf 114912858300615) (lf 114912858300615)) (node (lf 17248886961) (lf 855785088431357972) (lf 17248886961) (lf 17248886961))) (node (node (lf 14563877015) (lf 1116991671687872519) (lf 14563877015) (lf 14563877015)) (node (lf 1098981675520925874) (lf 1035930175722176566) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1108004270019068102) (lf 1022431475628900388) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16712130775) (lf 1153022670011826202) (lf 16712130775) (lf 16712130775))) (node (node (lf 105014166282383) (lf 927837185984806940) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100906021045) (lf 125358150811726) (lf 139100906021045) (lf 139100906021045)) (node (lf 8523571287) (lf 1022438074309378108) (lf 8523571287) (lf 8523571287)) (node (lf 141304359002361) (lf 7674638259462424887334) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 335897) (lf 3309881) (lf 1153035866567475262) (lf 335897)) (node (lf 3825541157) (lf 139648580960286) (lf 3825541157) (lf 3825541157)) (node (lf 14564270279) (lf 1022401787338113038) (lf 14564270279) (lf 14564270279)) (node (lf 909421) (lf 6936768483318561112078) (lf 909421) (lf 909421))) (node (node (lf 14026940559) (lf 3482023) (lf 14026940559) (lf 14026940559)) (node (lf 105015240155303) (lf 9371873826633658515502) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027448525) (lf 846761398985261082) (lf 14027448525) (lf 14027448525)) (node (lf 679987) (lf 6789095455934860443670) (lf 679987) (lf 679987))) (node (node (lf 120407194820755) (lf 786439) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524279136309) (lf 981902372551442486) (lf 66524279136309) (lf 66524279136309)) (node (lf 136903762043081) (lf 1022438072832983078) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905775456441) (lf 8117315077937450762272) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10625756950164884652056) (lf 126450682740764) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 69823216672815) (lf 138553095848026) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510288929) (lf 1022425980218163268) (lf 6510288929) (lf 6510288929)) (node (lf 3227913) (lf 1153025969352065062) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1812062219) (lf 3342661) (lf 1812062219) (lf 1812062219)) (node (lf 1400875) (lf 98967589650476) (lf 1400875) (lf 1400875)) (node (lf 13893198019) (lf 140752723230734) (lf 13893198019) (lf 13893198019)) (node (lf 2056363) (lf 1153030365788028942) (lf 2056363) (lf 2056363))) (node (node (lf 945853788618670227) (lf 3416479) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1369121227708629008) (lf 102266661453876) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14698569923) (lf 1022407286104293408) (lf 14698569923) (lf 14698569923)) (node (lf 1728691) (lf 6936768487716607623190) (lf 1728691) (lf 1728691))) (node (node (lf 51131384569883) (lf 117656804655190) (lf 51131384569883) (lf 51131384569883)) (node (lf 94905178124558541550665754) (lf 125356808634426) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126020867820241050) (lf 1130524464560963632) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 9445854497302006923448) (lf 8117414157129253093408) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 11476983971) (lf 16912449564) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 927853679867445324) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 1130522267685158992) (lf 1876069) (lf 1876069)) (node (lf 3162391) (lf 8560136023695180660784) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1335431) (lf 3260709) (lf 7674701319752812838968) (lf 1335431)) (node (lf 125906229502117) (lf 1135032458745249820) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687948871) (lf 9372081009808703979598) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805324288199) (lf 846754799297921038) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 43433863553039) (lf 3342681) (lf 43433863553039) (lf 43433863553039)) (node (lf 11068532865973856059428) (lf 981879283209945132) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14832771277) (lf 138003473989652) (lf 14832771277) (lf 14832771277)) (node (lf 8523735143) (lf 936836688792256532) (lf 8523735143) (lf 8523735143))) (node (node (lf 1677910037) (lf 126452897726492) (lf 1677910037) (lf 1677910037)) (node (lf 33538930286613) (lf 9371909858729212428340) (lf 33538930286613) (lf 33538930286613)) (node (lf 5973401623) (lf 1044959918857977888) (lf 5973401623) (lf 5973401623)) (node (lf 8523817079) (lf 8117288053041151606810) (lf 8523817079) (lf 8523817079))) (node (node (lf 34636696870927) (lf 1144052852877934716) (lf 34636696870927) (lf 34636696870927)) (node (lf 33539064504365) (lf 1144016568389992506) (lf 33539064504365) (lf 33539064504365)) (node (lf 138553297944780) (lf 1130507972691607612) (lf 138553297944780) (lf 138553297944780)) (node (lf 9445872513900345131228) (lf 1153018272636338212) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1171591) (lf 3375413) (lf 8560145037491505184828) (lf 1171591)) (node (lf 127005338427555) (lf 7600896314765679738910) (lf 127005338427555) (lf 127005338427555)) (node (lf 4899528773) (lf 9298276025712291807322) (lf 4899528773) (lf 4899528773)) (node (lf 15638257893) (lf 6789122473134578204686) (lf 15638257893) (lf 15638257893))) (node (node (lf 7600842271574581174406) (lf 3457383) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8707709976289488486564) (lf 113261375242286) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114363102478534) (lf 1022431474689376278) (lf 114363102478534) (lf 114363102478534)) (node (lf 140753327947952) (lf 855787287454646292) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 972878685320454294) (lf 9060483126) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 31339772796967) (lf 14362001462) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108004270018969750) (lf 1022413883576811558) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1144050661371723990) (lf 1153024869035114522) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 105014031999119) (lf 12080021532) (lf 105014031999119) (lf 105014031999119)) (node (lf 1135011022429913260) (lf 139651802185806) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 8523571231) (lf 1130531062436134972) (lf 8523571231) (lf 8523571231)) (node (lf 141304291885304) (lf 6936804525309719674918) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 1187975) (lf 3473723) (lf 8117504250012521594950) (lf 1187975)) (node (lf 7046897705) (lf 9371873817837565493278) (lf 7046897705) (lf 7046897705)) (node (lf 15638012101) (lf 1022413881966198798) (lf 15638012101) (lf 15638012101)) (node (lf 909355) (lf 7010591488410552565774) (lf 909355) (lf 909355))) (node (node (lf 11879587985) (lf 3473779) (lf 11879587985) (lf 11879587985)) (node (lf 105015105904783) (lf 9371927869829187059758) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027432137) (lf 1130507970409906202) (lf 14027432137) (lf 14027432137)) (node (lf 2007267) (lf 1153006177068728342) (lf 2007267) (lf 2007267))) (node (node (lf 120409073868947) (lf 16644104312) (lf 120409073868947) (lf 120409073868947)) (node (lf 11511308765289616048152) (lf 1035947767908483126) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1117012018962432152) (lf 1022418282294476848) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 141303956283577) (lf 7674638256163890004000) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 88521290481808) (lf 918836583665713180) (lf 88521290481808) (lf 88521290481808)) (node (lf 140200551866543) (lf 16643981408) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332555735073) (lf 1022438074846249028) (lf 53332555735073) (lf 53332555735073)) (node (lf 3162383) (lf 8117504232420335550502) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1663115) (lf 3260743) (lf 1663115) (lf 1663115)) (node (lf 3959808043) (lf 94564442882092) (lf 3959808043) (lf 3959808043)) (node (lf 14698504331) (lf 124805307432980) (lf 14698504331) (lf 14698504331)) (node (lf 8389501029) (lf 1153049057485979662) (lf 8389501029) (lf 8389501029))) (node (node (lf 10182836931263069331460) (lf 3539325) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 11879686313) (lf 9371783757939645825076) (lf 11879686313) (lf 11879686313)) (node (lf 14832836805) (lf 1022418281220735008) (lf 14832836805) (lf 14832836805)) (node (lf 8121131109) (lf 7674674279463350894614) (lf 8121131109) (lf 8121131109))) (node (node (lf 51131384569877) (lf 1135024762902249558) (lf 51131384569877) (lf 51131384569877)) (node (lf 105016045559987) (lf 139650460008506) (lf 105016045559987) (lf 105016045559987)) (node (lf 1810525) (lf 846777891659677752) (lf 1810525) (lf 1810525)) (node (lf 1040507) (lf 8117423164328507850784) (lf 1040507) (lf 1040507))) (node (node (lf 1351717) (lf 1144026463994478620) (lf 1351717) (lf 1351717)) (node (lf 8338874188302428700867) (lf 9371927886321861476428) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280612) (lf 1130531063778312272) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293463) (lf 8117423173124600873008) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 155655) (lf 3277083) (lf 1153030368069730352) (lf 155655)) (node (lf 88255274378863047984037892) (lf 1135020364117164060) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940561512800755716) (lf 963883576398102606) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 128108474179749) (lf 140752723837016) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 13624369291) (lf 3490125) (lf 13624369291) (lf 13624369291)) (node (lf 11745452195) (lf 119858310889516) (lf 11745452195) (lf 11745452195)) (node (lf 12249124504285802504266) (lf 124806918242324) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7315497005) (lf 720660604922314772) (lf 7315497005) (lf 7315497005))) (node (node (lf 84023517546404981246148614) (lf 3473791) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3959857203) (lf 12080382004) (lf 3959857203) (lf 3959857203)) (node (lf 120960776290500) (lf 1130507970812559392) (lf 120960776290500) (lf 120960776290500)) (node (lf 16980582645) (lf 7674701301061115166742) (lf 16980582645) (lf 16980582645))) (node (node (lf 34636831121435) (lf 125353386082400) (lf 34636831121435) (lf 34636831121435)) (node (lf 103916399583387) (lf 9298086856935755857978) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398229021) (lf 1022425979412856888) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056411) (lf 8560226086891635212320) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1597587) (lf 3260711) (lf 1153030368606601272) (lf 1597587)) (node (lf 1026919682631073957) (lf 6420241643651337650206) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 98531217821735768159698950) (lf 1026938369496318038) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108013067185963174) (lf 6936651389728249266190) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 81605370723245044522893318) (lf 3162463) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11611234469) (lf 810743596881182766) (lf 11611234469) (lf 11611234469)) (node (lf 8707854109071898132676) (lf 1022405086409916438) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449731119) (lf 936838887815544852) (lf 7449731119) (lf 7449731119))) (node (node (lf 3825410069) (lf 95666571755566) (lf 3825410069) (lf 3825410069)) (node (lf 103916265447603) (lf 1144013269855109172) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311441748167) (lf 1022413883442593828) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800663) (lf 6789194537325686030362) (lf 8523800663) (lf 8523800663))) (node (node (lf 4228112407) (lf 94561624227868) (lf 4228112407) (lf 4228112407)) (node (lf 68723570860061) (lf 13690994764) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510272591) (lf 1130512370738184252) (lf 6510272591) (lf 6510272591)) (node (lf 14093884496544902529086) (lf 7969840206738331500580) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 204807) (lf 3359031) (lf 1153035866433257532) (lf 204807)) (node (lf 1035923583015338118) (lf 117658348077086) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973286981) (lf 1144040757645852768) (lf 5973286981) (lf 5973286981)) (node (lf 136904835915945) (lf 8117288046444081840142) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5435957263) (lf 3309929) (lf 5435957263) (lf 5435957263)) (node (lf 25841409253391) (lf 126455514972206) (lf 25841409253391) (lf 25841409253391)) (node (lf 1712209) (lf 140754333909014) (lf 1712209) (lf 1712209)) (node (lf 958563) (lf 990896377800671252) (lf 958563) (lf 958563))) (node (node (lf 50031738740763) (lf 102263641866298) (lf 50031738740763) (lf 50031738740763)) (node (lf 93696104730989123407855654) (lf 16643981366) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691792317210438467608) (lf 1022421580158320678) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 13872496543863466033208) (lf 1153042461221421082) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 855771900802154638) (lf 1116991671687872540) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 34638576148527) (lf 136353804124246) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913153246644708950046) (lf 1022431477373730878) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 3326211) (lf 7010609516003201613862) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1384593) (lf 3277117) (lf 1384593) (lf 1384593)) (node (lf 11879653541) (lf 8412697169198452523038) (lf 11879653541) (lf 11879653541)) (node (lf 5302231115) (lf 1022424877082640398) (lf 5302231115) (lf 5302231115)) (node (lf 1941731) (lf 1153024868229808142) (lf 1941731) (lf 1941731))) (node (node (lf 1812111379) (lf 3424633) (lf 1812111379) (lf 1812111379)) (node (lf 855780697969049742) (lf 9298194936729743179822) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1761491) (lf 1022435873004388378) (lf 1761491) (lf 1761491)) (node (lf 2023635) (lf 7969714098252183502870) (lf 2023635) (lf 2023635))) (node (node (lf 981886983952621706) (lf 112159246516300) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 136351858458776) (lf 138546787385398) (lf 136351858458776) (lf 136351858458776)) (node (lf 50033349713947) (lf 1022421580829409328) (lf 50033349713947) (lf 50033349713947)) (node (lf 141303956185273) (lf 7674674284960909033504) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10805772432) (lf 13825064988) (lf 10805772432) (lf 10805772432)) (node (lf 139650796044446) (lf 139653278580836) (lf 139650796044446) (lf 139650796044446)) (node (lf 843875) (lf 1130517868967493702) (lf 843875) (lf 843875)) (node (lf 3326223) (lf 1153022671488221232) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548875) (lf 3244321) (lf 1153040263674527792) (lf 548875)) (node (lf 99517145063587) (lf 1117010363385823260) (lf 99517145063587) (lf 99517145063587)) (node (lf 15369543875) (lf 981897974907617358) (lf 15369543875) (lf 15369543875)) (node (lf 9003056068993060733092) (lf 140752723869788) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 13691388042) (lf 3293521) (lf 13691388042) (lf 13691388042)) (node (lf 12550758539) (lf 138550008840236) (lf 12550758539) (lf 12550758539)) (node (lf 14027432139) (lf 138001460477972) (lf 14027432139) (lf 14027432139)) (node (lf 1941677) (lf 936833390257324052) (lf 1941677) (lf 1941677))) (node (node (lf 118208171532435) (lf 86863432089607) (lf 118208171532435) (lf 118208171532435)) (node (lf 12148170915) (lf 138550545711156) (lf 12148170915) (lf 12148170915)) (node (lf 134155184308420) (lf 1130512368859136032) (lf 134155184308420) (lf 134155184308420)) (node (lf 16980549861) (lf 1153035863883120662) (lf 16980549861) (lf 16980549861))) (node (node (lf 2214846487) (lf 139647037456480) (lf 2214846487) (lf 2214846487)) (node (lf 102816351084699) (lf 8412679170193105797178) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725987057693) (lf 1044959920468590648) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020088513050675347516) (lf 1153042461624074272) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 303109) (lf 3457327) (lf 1153040264211398712) (lf 303109)) (node (lf 56628540203047) (lf 9297942726354516951070) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023044291) (lf 9371972927815693402198) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500755045) (lf 1153003977508569102) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 96217938911371) (lf 3391845) (lf 96217938911371) (lf 96217938911371)) (node (lf 130304007577765) (lf 981880382318624814) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465167) (lf 1022413882503069718) (lf 5436465167) (lf 5436465167)) (node (lf 17248919729) (lf 846773490995822612) (lf 17248919729) (lf 17248919729))) (node (node (lf 5973155865) (lf 927840488345157684) (lf 5973155865) (lf 5973155865)) (node (lf 134702591025317) (lf 12482723894) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415255) (lf 1022421580024102948) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986667575) (lf 1153018271965249562) (lf 7986667575) (lf 7986667575))) (node (node (lf 105014166282395) (lf 1135001672419213340) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570745373) (lf 117661569302606) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510207007) (lf 972880880249536572) (lf 6510207007) (lf 6510207007)) (node (lf 1153061709118619838) (lf 8117504231320823922724) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 204817) (lf 3178809) (lf 1153049060572987452) (lf 204817)) (node (lf 3825541159) (lf 126454441230366) (lf 3825541159) (lf 3825541159)) (node (lf 7047159881) (lf 138001326563388) (lf 7047159881) (lf 7047159881)) (node (lf 16712016073) (lf 6936723447322287325198) (lf 16712016073) (lf 16712016073))) (node (node (lf 1187983) (lf 3457387) (lf 1187983) (lf 1187983)) (node (lf 91277957943849737030778894) (lf 8043708253324154880046) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12396644407632502292496) (lf 1022408385213284378) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 974899) (lf 140751447654420) (lf 974899) (lf 974899))) (node (node (lf 85232590957989897477251090) (lf 14362402902) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (node (lf 1515577) (lf 963883575726948406) (lf 1515577) (lf 1515577)) (node (lf 14564384969) (lf 1022431475763118118) (lf 14564384969) (lf 14564384969)) (node (lf 141303956299993) (lf 8117306070738196004896) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 53328528793617) (lf 113254932594716) (lf 53328528793617) (lf 53328528793617)) (node (lf 69823216705583) (lf 125358956118106) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510321745) (lf 1044959920871243838) (lf 6510321745) (lf 6510321745)) (node (lf 3383707) (lf 7674701309857208188966) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1646761) (lf 3195205) (lf 1646761) (lf 1646761)) (node (lf 15637815465) (lf 9372062969021915398174) (lf 15637815465) (lf 15637815465)) (node (lf 13758980291) (lf 1022435872199081998) (lf 13758980291) (lf 13758980291)) (node (lf 1859787) (lf 1153025967741452302) (lf 1859787) (lf 1859787))) (node (node (lf 14161207443) (lf 3219847) (lf 14161207443) (lf 14161207443)) (node (lf 11215841098488869093392) (lf 927840484519755828) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698602707) (lf 1044959918455324698) (lf 14698602707) (lf 14698602707)) (node (lf 2056371) (lf 7674593214670058078230) (lf 2056371) (lf 2056371))) (node (node (lf 51129505521691) (lf 1117005965339246599) (lf 51129505521691) (lf 51129505521691)) (node (lf 1531963) (lf 117660227125306) (lf 1531963) (lf 1531963)) (node (lf 121510733373595) (lf 1022431476434206768) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445854497302812360888) (lf 7010609512704666730528) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 11208532131) (lf 15301640220) (lf 11208532131) (lf 11208532131)) (node (lf 5033730115) (lf 138555109113976) (lf 5033730115) (lf 5033730115)) (node (lf 1892579) (lf 140752723689542) (lf 1892579) (lf 1892579)) (node (lf 3277077) (lf 7674692308155511570480) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 7674692312553558081592) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 1144034160575987740) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026932878649893058) (lf 1035941170838765646) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 108203214782563847118798918) (lf 675618010907705358) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1171471) (lf 3227993) (lf 1171471) (lf 1171471)) (node (lf 11068316686594672508964) (lf 8043744281021662281772) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 121510062301381) (lf 138002668584980) (lf 121510062301381) (lf 121510062301381)) (node (lf 16980484301) (lf 828750296124751892) (lf 16980484301) (lf 16980484301))) (node (node (lf 963857191877664902) (lf 1105948) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 837768498751226002) (lf 8043744285419708792884) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 48934106587159) (lf 1130522264463933472) (lf 48934106587159) (lf 48934106587159)) (node (lf 16443547829) (lf 7010483408616565243930) (lf 16443547829) (lf 16443547829))) (node (node (lf 17044242358287) (lf 1135033558995271782) (lf 17044242358287) (lf 17044242358287)) (node (lf 9224218816401005428890) (lf 9371927876426256826426) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16980353243) (lf 140754334187576) (lf 16980353243) (lf 16980353243)) (node (lf 141304224719069) (lf 7674638258362913259556) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 188423) (lf 3244337) (lf 7674701321951836094524) (lf 188423)) (node (lf 88859811120685952419553286) (lf 10603642910) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8486466154191170060422) (lf 1144034160576036954) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282128667113555558440) (lf 7010456380421731205134) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 6420178585566483398790) (lf 3359079) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 130304812884133) (lf 102266258800686) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912858300559) (lf 1130507970141470742) (lf 114912858300559) (lf 114912858300559)) (node (lf 15638077617) (lf 936849882931986452) (lf 15638077617) (lf 15638077617))) (node (node (lf 12416458905) (lf 1105974) (lf 12416458905) (lf 12416458905)) (node (lf 1098979476296319140) (lf 1144016568389681206) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 972895731106496662) (lf 1022438072698765348) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 17114783975) (lf 7010609509406131847194) (lf 17114783975) (lf 17114783975))) (node (node (lf 87421577519247) (lf 1116988373152940060) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100906021037) (lf 126457662455886) (lf 139100906021037) (lf 139100906021037)) (node (lf 6107619359) (lf 1130524465366270012) (lf 6107619359) (lf 6107619359)) (node (lf 17249067261) (lf 8117360117232259432486) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 598041) (lf 3359035) (lf 8117540274411494113342) (lf 598041)) (node (lf 7046766629) (lf 7896134291938117009438) (lf 7046766629) (lf 7046766629)) (node (lf 15638012103) (lf 1022405085873045518) (lf 15638012103) (lf 15638012103)) (node (lf 893027) (lf 7674638246268285353998) (lf 893027) (lf 893027))) (node (node (lf 1319057) (lf 3359091) (lf 1319057) (lf 1319057)) (node (lf 97318524477583) (lf 8043744282121173909550) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858316945) (lf 1022420479841370138) (lf 114912858316945) (lf 114912858316945)) (node (lf 111830139851395718072385586) (lf 6936669408524805292054) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 102815008776331) (lf 1106016) (lf 102815008776331) (lf 102815008776331)) (node (lf 11511025036863824265240) (lf 117654187327542) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 136903762043033) (lf 1044959919260631078) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905775325369) (lf 1153012774809681952) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10625756950164884652048) (lf 138546787041308) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 69823216672799) (lf 139652607492186) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510223393) (lf 1022431477776384068) (lf 6510223393) (lf 6510223393)) (node (lf 3260681) (lf 7674728331454972461094) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1171595) (lf 3162439) (lf 1171595) (lf 1171595)) (node (lf 3154485291) (lf 11543167020) (lf 3154485291) (lf 3154485291)) (node (lf 14698537163) (lf 140754333843470) (lf 14698537163) (lf 14698537163)) (node (lf 1663147) (lf 8117504219226196017166) (lf 1663147) (lf 1663147))) (node (node (lf 83417800140907063963435012) (lf 3441021) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702701) (lf 7600896326860307644468) (lf 11879702701) (lf 11879702701)) (node (lf 14698569875) (lf 1130493677161185312) (lf 14698569875) (lf 14698569875)) (node (lf 9224480056518695862450) (lf 1153018271696814102) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 33537319477269) (lf 1026938371845161046) (lf 33537319477269) (lf 33537319477269)) (node (lf 94905178124558541550600218) (lf 126456320278586) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1126020867820175514) (lf 1044959919931719728) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 9445854496202495295672) (lf 1153024869437767712) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12013854883) (lf 17046683676) (lf 12013854883) (lf 12013854883)) (node (lf 13624729795) (lf 963882476886474828) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 1022438075651555408) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211543) (lf 1153024870511509552) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1204363) (lf 3309861) (lf 7969849224932702535736) (lf 1204363)) (node (lf 810742502202319010) (lf 1144039658134208540) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 98530627489893313900199942) (lf 981902372954128470) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805324288167) (lf 140747017977870) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 43433863667727) (lf 3359067) (lf 43433863667727) (lf 43433863667727)) (node (lf 11068532865974057410596) (lf 9371927868729675431980) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 15906513101) (lf 127558583386132) (lf 15906513101) (lf 15906513101)) (node (lf 7449927759) (lf 972865486348091412) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214797335) (lf 136348502523932) (lf 2214797335) (lf 2214797335)) (node (lf 31339638464533) (lf 981883681256456244) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 1130531060557086752) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147495) (lf 1153009475872096282) (lf 8121147495) (lf 8121147495))) (node (node (lf 2080595983) (lf 10603446300) (lf 2080595983) (lf 2080595983)) (node (lf 33539064504349) (lf 9372062984415078187066) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510305367) (lf 882808887701962812) (lf 6510305367) (lf 6510305367)) (node (lf 9445872513900345131196) (lf 7674674287159932289060) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1237127) (lf 3391797) (lf 1153025970828460092) (lf 1237127)) (node (lf 783718705347707014) (lf 8043618172535514284062) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5436416071) (lf 9372063002007264231514) (lf 5436416071) (lf 5436416071)) (node (lf 136904835916005) (lf 6936696425724523053070) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7600842271574514024582) (lf 3178857) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1433647) (lf 117659421818926) (lf 1433647) (lf 1433647)) (node (lf 936862535504150670) (lf 1130517865746268182) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 129757943038128) (lf 936852081955274772) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 1269787) (lf 136347495350279) (lf 1269787) (lf 1269787)) (node (lf 34638441930791) (lf 14630469686) (lf 34638441930791) (lf 34638441930791)) (node (lf 1108003719927611542) (lf 1022418281623388198) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2039929) (lf 8117423161029972967450) (lf 2039929) (lf 2039929))) (node (node (lf 7010483411371519295630) (lf 927840484519739420) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 138551150198964) (lf 119861129461846) (lf 138551150198964) (lf 138551150198964)) (node (lf 8523538511) (lf 140750105632828) (lf 8523538511) (lf 8523538511)) (node (lf 3162371) (lf 7674674288259443916838) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1253511) (lf 3506491) (lf 8117540284307098763344) (lf 1253511)) (node (lf 11342766245) (lf 8043744273325080887326) (lf 11342766245) (lf 11342766245)) (node (lf 14564335817) (lf 1022418280012775438) (lf 14564335817) (lf 14564335817)) (node (lf 811083) (lf 8117396132835138928654) (lf 811083) (lf 811083))) (node (node (lf 14027071633) (lf 3539315) (lf 14027071633) (lf 14027071633)) (node (lf 105015105872015) (lf 1026916379263762478) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432081) (lf 1022424877887946778) (lf 14027432081) (lf 14027432081)) (node (lf 2007251) (lf 6125039690877872898070) (lf 2007251) (lf 2007251))) (node (node (lf 120409073868939) (lf 16912539772) (lf 120409073868939) (lf 120409073868939)) (node (lf 136901614280873) (lf 1135026961187029046) (lf 136901614280873) (lf 136901614280873)) (node (lf 1794139) (lf 846773493613166640) (lf 1794139) (lf 1794139)) (node (lf 136905641238745) (lf 8117360113933724549152) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 88521290481808) (lf 102261024309276) (lf 88521290481808) (lf 88521290481808)) (node (lf 140200551866527) (lf 16912449632) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332287299617) (lf 1044959921273897028) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211535) (lf 1153035864956862502) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10403045515) (lf 3293511) (lf 10403045515) (lf 10403045515)) (node (lf 11745468587) (lf 102266124582956) (lf 11745468587) (lf 11745468587)) (node (lf 8043708269824413548682) (lf 137999446966292) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315693645) (lf 720658405899026452) (lf 7315693645) (lf 7315693645))) (node (node (lf 1237015) (lf 3359103) (lf 1237015) (lf 1237015)) (node (lf 11879686289) (lf 112162266251316) (lf 11879686289) (lf 11879686289)) (node (lf 16443482329) (lf 846764697520144416) (lf 16443482329) (lf 16443482329)) (node (lf 8121131061) (lf 1153022669743390742) (lf 8121131061) (lf 8121131061))) (node (node (lf 10478164998020239958042) (lf 1144031962157006934) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 105016045559979) (lf 918836585008037946) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332555817037) (lf 1022420481854636088) (lf 53332555817037) (lf 53332555817037)) (node (lf 1007707) (lf 1153025968949411872) (lf 1007707) (lf 1007707))) (node (node (lf 55528894275619) (lf 981897974504865820) (lf 55528894275619) (lf 55528894275619)) (node (lf 1613893) (lf 1026932871938179148) (lf 1613893) (lf 1613893)) (node (lf 107598678076771388835266596) (lf 140752723771472) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326231) (lf 1153025970023153712) (lf 3326231) (lf 3326231)))))))
set_option maxRecDepth 524288 in
private def p41451 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bac37187890db625b44c08c210c921af435d876f0c1609b407080712192010c313895f128625646a283a50742249410e892c9a8b36f46a286151b4d461637186db0c9e1aec8bdc45f0ed942a606f8070984325b46e18c210f122dd2610cbe5074e27ba4c0c96d0dde1e2436d89870c92370c4c08d97066a328c18e8b08930319245f286491301261e37186db0eda04ec3b74981a1520e845ba496d8dc61b6c8c28771184225b409c8d2292db308436d86e3230a1dbc327865122f61e1c3c28d2312da037c4c989810b46261a4b6c6730d82380406e8071217a00f46f884bf18ee12b44b64c218db61b8c8c2876f0ee245ec8ce91a11842468c37186db0ee21e1c2a88c330b6a309a8d1c5d71c0130863278651130e1e1c2a885a9182b168c6104987982a261a8d0c6db0dc646148cfc55b0ee146768bd878517cd26064c08070981316d42dc8c08930f261c0385189845e1e143c483e52311465e40c87d2a31309146a44c158f0e1e1426d8c15188616e46195185a3121dac8c29196a33704dc8ccc0df03cd465e36091910f0e1bb436d850b232b125c2ce51938a9a1f5e02d87d71131464637686db0a11462e8c587d4a31f112c09685df0a9a134c8c6c8972317238444551898d7a46161589184a30f0c641b151858f120f028c1c03d05d1206e470881a9327264c038517b8dd61e2436d864922f61af430582ab0779460606a8070a2ff04ec03841678aa214e20b2c167003e05928bec5b918152a2e5f28685151545ee37586e30e1a19243b7832d0c15143e17b82e48a0f141c36f850ea1f31e1c2cb90f8a2f303740f2506789d2419a8bbc13b04da0384038486190d62182425c84b117b235445e50ff8cca43fc42e50fd8f020f2c87e517586061bda47fc8ff10ae1e9e3be87a70d9e0dca8b9d09b11e145c688a8678a203179c880516f81a602e28b6c58d0d0e425a8b5c16f02f23a328b4c4d5097d459e22e8070a0d711c427485950af141a63c49069072e41ac1898315224920064768800a2cb20448b1c7d700b541a63c48677051a0a3c8345161901e2146470885090ab22a442a515f8f120f743d8515d8c42194a8adc68d0d7545664678664a2af1a3c8aac4770cf1454e39c87aaa2431e2437a8313062a44842bd48f389ea00aa3e4c7c911e51f3e3e788f10f1d45461448678a29f1e2414483dd0f661ba41cc514d88da452e05a84c0a293139c29c489f9202227a8a3c789051e057c1cb48ab80d201b40ef47cb8f9622aa8a2c0eb02c5450e0758118a2831c44284513f89d613b4015513d8f120f7c3d9513b84de0c0229ec78902b6233229bc53d0dce14da89cc6a50efa1ca41ea87a6a26f11e423a802aa26b1df43c6883122671df4392869d0f4d44c613786528c37179c30d512f8bde10c439d862aa25b11b4888510d8cde099412f910ca25717bc2f98240a2531e54465c66511e2240446551278d1e435415e82f70481228e3e588a2914323d4450512588fa4482891c08702ba448623d802aa23f11cc237802aa23b009c0b1511b8dee0fee04383fb01e600aa88cc3b70d320af288bc8bb120944562f885f30055444e47c888591aa2212888c69b21a1443e3be87a6a21b19ac38a860aa21717b438786910c15442605a828907b60b92883c28905c944162f6869521a120c687b88fe8f9b1f3441848bb91d222ea881c27d05990d9e1b38664a203107430d50ff91aa233a87ec30b06e543ee13e830b06f543e6388879ca1ef2404478482f91aa20ba87ac82f11aa241a3ebc8d30fad43ce1f984348677097c0f7822286630cc4370833aa1e303740f350ef8082098416a823ea1db0ac404650eb824a039c07b81d521d31fac477880c82a313bc2ba414f82a2002c0a750e7861a0e42872c6e90dea14d27c3c44f08963e1a871c62108ae42fa870c5ef0cf1437e0f78220a1bb0cd4198870d0e2e09ac32950db8e320cd286cc04307ee11b421950d78bda17c420b50d584c2097c15e50d39a1a10fc68850d18f120a0c33c50cf8276118c86450cd88da19e2865c2b9093e024285fc041217d3d2612d82571e914326020826300e1431e12c8356a18b1e1c046808f218709fc34d90c188e219e2855d0ab05d942fe1218029086d42f6021845700e142ee3c483e6a17317bc3c287370ded42de15a808ca16b0dac1b1870d067142ce046808f21631a6c15e50af87020582856c0d703b942ae41a881991de2062852c25f214942a61b086491611429e09b81e4a14b01040f7824290ef23b443b50a381b2023a850c46100e1427e84f879511e21f3c42b88d706e6198436b509f8cae196436b837311b623a442d50838f0e420a468c8870cca1f2c468509d82aa0564015507789de1e1c83b857b08f610d284dc90110ad42663be830b0e520dec83d87a6a12f1324233848683c7078c2bd5095885600aa849c687053942461868338a11f070c16c81c0a11b17b4304429983fa0bac14c508b85d60a6a844c78708e215e2843c45b0ed942163c384ef210711dc2b950818f0e41da83fc21d20fb17b420a8610a0f7240c42cc8f510b141e61838372a0ef11dc466c4ef0af50d9e47a88cc86cb0d9c0358364a0eb1bec341878ea0e70c2c1bc50718626090a837c90111fd41b638887a2a0d715e437a8396a0d315e40f1c4f509ee00aa0f0c1e100ca078a833c5970ae5) (q (ReplayFast.packedGroup 6 0x19c4147828d0dee481e27884f3005548167d98fe106863bd2901c027003e11fa900c69d0c3147e606a84b723f147fe25a91fd87ee10d28fdc6dd0dca1db28fcc083017147de01e804105c547d63bf8781172943d687a82cea3e71c24324876ca3cb47948f8c0430a6d467e385919ea3df0bfc8e850879cde0b0c7ea46098e12421c30451ed9d7605ac79a51eb8e6a14e436f8770a3d31cd438591e78aa21dc2573c6a50d3a2b9a4cec02308f226728f2c7350a6e14e41fc84348eef139c28547758eea1b643bb51e38272079a8f0c13502661dc28efc76d0ede04ec1b151dd88da13028edc70b23b313a437b401d80c2007411151d78032006c0b151d594a62f7c0e689f4a3a7135436051d189b61b028e7c64f09b21aea3e7c77b0f9d47362f386a10e5a08bc30c48578ef6215a8e5c7010cfa1e3e3bd878e9e4317bc79047ad8e621eb2416c8d5105947267d58ec5063e406a8e3c80102951e463bd8790a0f309f483c4f218c821ccc3134eab9e423aac0b58f50a1ef23fc11482eb059923fe32086bc90af1e3c87b88fe8f9f1f3c42b45278a4e1bda8e2c3170ded470e3c0827d078e0dca459c3231166235442151c1905e217246dc8e909c6236a8dfc2031a5946f61258d56a3770b4c16c8398a3730bdc1e151b78bda1c243248608a34b154429a518b91aa22ca8c2ca3b07ae2cba4b6c7850f120b641f24897911a234c40847d591c21f5402d47799122074c43488128ccb13448c5805a8ac725b48c285630ca219943608779112e03648cbc55b00e1365e02d9197040922c645888e911ed225e70086db0dc6250469180cb0e7e3824225812d0bbe134444588e1112e15324b6c6db0dc646142b186510cca1b043bc89410c821cfc2548e011a46032c8d287711c1204b42ef8d971c02382422584a90dda1b8c288854b112e238444584d3236e25b429d80d3026601c28dbc481086a008c85151a59c0246942ab807101a612bc63b51a59c0212a46cbc439095637c26adc2d50481331e29681c69283249446787709277224c3fac8ed0fe9233e09b88ce8ef319cc01e8043097e1de43b5893b12da250246cc8f511b21b5a4b6ce011be212b463b49418dda00fc02186e30a7625a4704851f1be124ee01f8cc68ef319cc01e8043097e00fc3c387850ef2331c49d83431b2d24ee0208d5a8ef324ec49c85b9128119964b686650ac618b48c291a50db61c0433e85e50ef21bb4285850907fe15f42fd88b111d223dc3c651b580b61f54470883705e546ce0e98c1d983a1fe28d8c34505822aaa8d7c8950fd723bc3f551ad8b0a300a8d5c89711c246a640781daa34b469426d85512311469e17980a10fcb20ec45487e4a34b1dac35b86510ab601c401e867500820b8c01f8d971af6331c63b8d5b06860b0c49351a381ca04128c4c785231246868d0859f0b42168c60651a1a342306c2d98c2ca34316d42dc8c06a3131e1c3c29189186e467660785bf183d46263c38785132e304661285a71825265e2d485ad1809260e5f08959979a16d45e046658ac6190432891850f0e1e144ac86c1132e260c37186db0ee219943c287890ab601c406a83e50dc61b6c3b886750ce60b8c8c485511821462626d84c500e2155c85f50bb8f0a42ea70ac1350221369e61a85b51855267621b84c49307260c4ce85a3131519963328dd2932f265c332c7850f1219945f94c19920a21264748848932f158c3b589590d821904328896d230a38548ce918900be0d8409989971832090c0148da70bea1bb436d84d5082e142a6d3c9971832090c0148beb0dda1b8c21a853b17921e241de8b7b151e2eec587841d073a369a8cec9590d82136c06a805d0ac61dac3208651230a1bb43718675132e0b8c1218029086a14d46084e158ac61dac4ac86c10c8219448c28e1501b646264af8070a2fb23a446dc8db0dad20fe19188f5107d385633a878900be0d8409989971832090c0f783bf057936f647088969a8b202c3eec8ed0fb9308644b8c1d91c2203a60cc7850dda1b8c33a878905c60b841f380b50a7230463c387851822310460e85b318613046608917d184530462da85bf1821265e3c287891a8925662b18651230a1e1437187890db61adc4cb87711842256403281330cca306417b8d4587ca374a60cc7890cca306418046658cca2dea60ccdd305b21bb437186730a7213044becbc90b5216fc60c49598ca21b8c61086b70f0e1bb4339895905f601c485e803f0a7625f24acc6510c8230843c48b7b12be25645f58b49079e4622610c78517e5265e2b186b70ca21e144cb8c4b0f0a1e1c62086730b42167c60e8c31097a13042ab80d3217925f661085b50b7225f4605807101a61302610c983184601c42df80d3098230424cbc5630d6e19448c287870ce6260461a89830b5a16a46088c230982155c4c3c0d300e126062d18bde92b301c417d8aca924b04e4467c0dd00e119961e58b488ac725b48c286eb0dc61b6c35e86bb0ede261c13680e10ac601c486480430c4e19944cb45638e0219f407086db0dc61dbc4c385e50ac5199670a8d5b0c2a37c22b1c6eb0dc64324313826d00e21e1c3c287790f1225944a1895112b21a74392898105ee249413c83a5126e0c2c87e885d10b6235447488cf11b619942b186d693031e144b28789128624a41e783e5126e08bc6a4496da30a) (ReplayFast.packedGroup 6 0x1c142fe52d9860a45f296bc3a111b94b56389879ea5a71c7c8be52d184fe0b92967c7170ded4b3613f8678a597080c19152c987ba1eca963c3850ded4b1689b8678906f20dc428835ca4571c5c91552c3a4120e5a960c5ef257f1cec37b52bd8e2e4232956c7030d0a4ab295dc62d23994ae603b802aa56f1a143c6524b8e06492a95ac30d072d4ace10e860aa563445c8e652af8e76189a425c84b068d4ab61d58794a557179c396917ca5530c341c952a7851e0e5283fc71520fd4a961d687030f214a8e43287ed01ed45968b281d0a5430a84198529f8faa1f8294ec6fb24314a6e1858374a53304d408b52978d26088294ac26304894a4e033806b03bd4a46316860aa2e3057c0ae838d22e14a3e0348416a2371ea488d90d0a51b01a40f2528b89ce1422944c13706d54a1e0a08374a50b0c3419a528387020592940c7390f650ade15b8678a4ff04c4088527d8fd61f4293dc21d24f31a54308527785060e4293ac30d0ded49ce14483e8a4e319f4380878ca4df020405f526d8506439a935c28d24d30a3c89f526780f60232932c2130579498e833866b21f1498639b87aaa4bf21ac445525da31617ea92dc1e11efd49660108316a4af15fc0a1921aa4ab20c43c7525383e6087a928c3f30865493e39b845508c61892926c265047d492e1d68794a493100443a805aa48f115422b876ca48b1d0c326c8b711c518263268608a4870a241745241869e0cca912c691244948fe03f80b6a47b1c1c8d384630ee148ee3e488e4a253119c894523981d648de0998110a46b1bf43178744a46709b41b1523185ca0b9c1438242a45f0a241c8522d80fe02fa915c21d066548a620a8504a44f1f043ef52258e1e4232911c07f017148860758160a43f165490ec4e90ae5486e0e6817ea433162c90bc6830f1948563498715082a4232907c27d074e1e54900d17306ed476e34b859b0f3946ee06f81dea2531dec13e83a72251469e383876ea34703ac088518f8fa620ec17a51598d06162c89a512789de15ca87dc67d0f2943ae2a28742a15f1cc43d5509f87e610da1b3c367117142663178742a0f31efc3e346658076199283bc0c5234d41ce3bd909e9ab700f4907499d80322672480c041224d23d60b590ea83c71e1c0f146098bda1822477c0cb231d23b6021907691d30f2c84c48e78bce4802470c78723b5237e3c491ba91bb1e0483c48d7806e468a46ac0411ab5233e13688ce91a704cc1b148c9878e43ea462c079215d0dde3c083768bf717942fd40f7805a03da30bc5e70c2d081e0178206841300bc1044205805e0812201c031080510060188400880b00c42024107806e041a082c0370209040e01b810281f700b407d40a1806a0282051c0350145029e01a80a6814b00d40524233807208ca11ac039046908c601c823081fb00b407e44078062101a105c02f041508de01c823681f300b407c48c38f0241ca210c03b0841108e01d8422883f00ec20f44278076109a212c03b084918662f38618915f23d445747d992021f6245bc901116d211e48088468f87234c3e1487191a621c2413c8d3104d2076469881c915b234c462483991a620e23f1c8d30fc52236469888c90fb234c43e487b91c2230a412c8e110491fe647087f88fdb23843f6486b91c221ea0f6c86b03d92136435884c910f22b44434809915a2022463c8d522b1229647488e6908323a4420486990d2229243ac86910e922a643488c8913b21a444e489190d22242440c8691101229e45488c6907722a441d4829915220a240fc8a9103d1f0647787c090df23bc437486391de218a401c8ef10051efe47687be904323b4453481591da208236bc8df0dad1f6e46e86d68fb3235c36b41ed902a07b202dc7db00b51f4e3ec805a8fa31f4c02d47c78fa2016a00bc7c7002d1f0e3e180168f8b1f1400b47c18f82005a1b9c78106e50dee3c0837a86eb1e041ba43798f020de23c6c77b0f191e563bd87948f271dec3c950758ef641d22b4c77f0ad117f62f285fc8bff17942ff51fd808647f28ffc04323fd47be34791ee9c2b00fc70a47ad8f0a1eb28b7c03d22dd484e26a91dca3a71a348e945638f06158a287c27f0a1d454e3c29152a1db0364876506d8f0641b2879c04321e544661419118a28700fc8a148cd8f0e23320a8c78702a1439e3c490e6a1bf097c86f50e384ca438a865c0db2195484603c90b6847f010411f424180820902121c0410485091e0208246886f010c21b4435808610d2219c043086510e602184388f5f1e143d747b18f0a1ec23d5c7850f551ece3c287b2848b01041225071808241c22bbc7870aed15d63c3857487331e241cc457b8f0e15ea2b9c7870ae515e63c38578a0cf1e1c83347a18f061e820fdc5f303f50ff62f883fc817700f405d40bf807a02fa315c5ef0c55044e01f8112822b00fc08a4119807e046208bc03f022d02f601e80bc816f00f405b40b9807a02e2088c03f0221182e2f6860a8c1f17b430746298bde18a2313c5ef0c4d18962f7862487231e241c843938f120e4a1cac78907290e5e3c483968c1b17b430646118bda18423d1c7830f451e7e3c1879e8f3b1e0c3ce51f9807a47e28fac77b23e941ae3c3906aa36f1a248db512b808244aa3dfc7bf002d1996066843f0cc9483e05b8081241b020c33c520b886e17c41fc86f6a413))) (q (ReplayFast.packedGroup 6 0x20aa9c9c7f5102a040c1188181057e02da9c8c45d096e19e4300c6010932105a9c7c61d0a5610da9c6c0e702d603e29c5c76b08c6194c9c58610802721bc3f5805900aa03e407e801304030804202535188ba1a349a8538b8ed64e263448652a70f115c310868d219a10d29c2c3ed08014e0e032808ea7031f4c41d82eea69b4d3440b537f80d615729bec46108be01bc036836b06c61c343b6537b80ca1572008c103002208c29bcc13703cd487e238921ea6ef1b643738508a6eb04e49b5937380d2079a9b8c3e10f614dbe34d92cca6db21d43f9536b827215729b4c06d03cd4d9e0758e14a6cb035c8f1536388861f529b0c66b0cee0af29afc6990e261e8a9aec48f093e19e29adc12901ca147c08353598aba1c2c39986f6a6af13ec28086f6a697047407281a501f24d2c0515355897202ea9a9c0f100f20e140b453518c02105a9a7c31106d14d3640a8232a6971fb43f0534981e21bda9a3c0e501f14d1637b934383e6088a9a0c60504454cfe12f823ea67b14b408a533b8c3a194a99cc76b06d14cde25c9330a66b01e40475333886a1cec29c53318c7a10d2997c81f0fe14cb61a181eb04694cae07b92f302094ca603284e0900b03a40a681050ff22012992c077019e02e23d3c7812632231c42e89070f4d4c6636686d32623443c83dd07b06e54c1e03d930181b6023a8fac4770af54256903931b0a6a043c84a514984ce088a4fcc5850b1227e2822c0dd214d2cd60f58209046a17d44b6c6130ca51b3e26a846d09821b3c3c487850e5f0f9405a83e68d9f1354346896d0d7e09c43b3932308da12f422b804309824c0433c808105ba1cbc3299045166a1b3c25380cf213e47d498d4c2789de14e2367c4d508da130434693010cf20b7425e896d0d7e1d9c13884570e5e194c8228b350d9e45241b24b358f520f92367c57d09aa1a3423684bd098225b435f876704e24c0433c80812646010c98d853903e207e436f836509aa1a3423684bd098225b435f876704e2115c98086790e5e194c82282dd04ea18b461383e5078a1edc1a7833907362fa45f586fb0f2223dc47888a521361d14367872306e62cd292ec8a50e894116021838906ca4c6438b87a92412482a397c4d508da130434693010cf212f44b686bf0ece18b402184310c7a1cbc82251f585020232822c081019e47d41b24f73a08a175c7b951f5811a0a045c7c719227e142a397c08105ba033c05b81bb0d1a0ffc25085770e5e1ef483682a901192a662d485b518652a2e37e871d0e8a23ac471918b20de17ec3a5c655221d1cbe0408275078a0d3c3db836507be1c648fa850909c61bd489f81f105020ce41cd872f17922d245f78bdf16f62f94390830b0a8a179437e87470fb2238a397ca990e5e1bec3a588e50f92472c545878e95332a64397cb79178e2f745a38be317a61604380872f061641ca54cc6fb260e2a6439085450e8a2e64475867d24b92a6654c8b8f0f1e22c42fd53078df64c1c2a28a990f1e23dc47888a521361d143678372a60f1bec5e087210e8a239442c87c906e6472c981c30b16c525b626a846d098212f4980868d0d6a09b4069930b260e25b433c8281262243bc3d48627260525b626a896ca60f135423684c1260209b4985911105b21ee41f24f5d818a030c7ae4e3b80ea028a267c0cb018e38ea265c4cb00a6133a980c46d09aa17bc2f693010ece09c4329845709794c0637286eb0bde17cc36e84d50d1a11b435f9325242600f406982d9016206f425e931b260e4c02992c46d264a1302993c44b1bf54c9606982d923bb01dc05b4c2789aa11b461384bc9aa737a46a986151c0925b64b691dca64301b4037836a989331243178c42a62f019c98b53078d1a13543dc87a906ca452498186bea293427c021827108ae194c38b9324984f010c309868d09aa309c98386bf04e2115c32993210f0a1ea41b287172292427c992d20b065218428a4d149264704cc1b5532189aa1a3498386bf0c26309c22b82712632194a98dd2070a714c6623684c10bda010c1b2836b0e2e0194099931908564c6c98fc6e90dea14e298dd31b0dc61b9c33c808105ba356c1f281bb051a4c7607a802aa63714e4376867905ba48241f2531986ca1c5c84f84370c22008c10e808ca60f309c1369307262f01941b55307984e184c34684d5260e4c0e136846d0f0a1ea426082d926160a8c03b8679016e4c0c98ac06d06d5427e228909ea60f09b426a868d08da130416c930b260e44441f253078c264c1a989c8a512094c1e37286dd260d4c4633c82d107ca4344180530f83d60812986c2ad04414c261d189bc985f30bc1ce839f135130be53f83a913b5309e3dc87670eba1d449844c15985e3054613530b85b2034c180530989aa1a3435f8613260d2a6633e868515314c1e236930105b21302982c3ad13514c06021846d07ca0fa43c49301260619e41c4837f071a4b0c90553038be21bc421b84c1037a14e2980c26d00d201b4180836307660c341568338a5ff0c34939c39724e60e4a97ec3af0d0a1e4a97dc28307294be63708396a5ef035c04a52f58262045a979c7eb0fed4bc603c8162a5df033c04a52ed8df61e42975c289073112262348488a5d348241c852e78d320edc3cf52e58d061e4a971c0eb02254b861828348a5bf1c6437b52dd8e7610c431252db8406) (q (ReplayFast.packedGroup 6 0x513e32786baa2f71b9436e846122f5491e37286dd248d512e37286f10aaa14e29ded2b30cde1bc48ce857b277a510453094478b7e296aa20c15902aa44529dec5c3272b171460352b38dca19bc378803f007a010c29f84c512ea16fc4b5515d8f4a0edc8ae83e6a3c309a4111515da566457436e86990f3a1e941db83b9045a1b0437286dd093a036c270808f0d7a1cbc73d807923c20702959c3b725654cf638285f7064546763d291a123394ace3d2827aa2bb1a6487c91e912b142fe67e8cf5063e31f2184c3b716e509ee17b83e4845b035c9bc41ff85ee1af20f6c27b045a07fc18481ec9cfb1b943d54665895a199273dc27106c5382e7058179193d39d603c91149ce3019c0f34e4b97c22f743728e1f8f6a1eaa63bc7b70f55306638b92b2931316d42d18b8c92932e2c2d48b92927f115c8ae4049806e012471749358fae151a498c66d05c9012e43e8898809331dc63a803b007239d472989490c42188c49880490eda1dbc29693bc809331d463b80391ca600ec73a89490c4624c49dc804912de39ea024c9350bea24fc01c8e53272a398463a8c77007639d44a4862312624ee43108e7d0c26012c02487410c7222b444c945328ae045249ac93f0072394c9ca8e61007639d44a486211cfa0cec7258989126a39ea4cdc1f7062d262601c8e5318ea31dc01d8e751292188c49893b912dd24c601d8e750072394c4a486211cfa188c49f8c7718ea1b843858715272a0cec7308e4b131239ec9ab8e711262387a4cac6952119252601c8e53007639d463b8c751292090c01281f7132a14c485f8114932b00ec73a80391ca62524121802512de39ec8528e4b127e1c2c38a93951cc2262473e84570ca5262638589358e8224d24b7c1352679252601c8e53214a392c01d8e7500de01ac4a48e7b0a5a10dc0138114929300e472982631cc2099473e893f0a821d043ba8935926a0c7c70f493f8072394c01d8e7501fe31dc63a871928aa513c29685311cf60c0c0fb830d12de090c132826322a639f47308741127e25244cd89950e520f2c1a68c19226525be01d8e75289e00e4729852d1cf65154310843124c239f4a2082631cc21d044b7899b0b5a2622a20c03b1cea00e472986211cfa513c38c852d1cf65154a238e492882512aa27c0391ca600ec73a9451289e04cc09a90bf1cc239ec31087411cf9514618c8007008e513ca2b8e1f112a1fac07d544fa8a21c6401c8e53007639d463b8c75289d515e023804b026204d47248e7b0baa1532a2ad4510e320c6401c8e53007639d4003804718ee31d439f8e1f01f61fcc44e945321c6513c09981350ee9514e01d8e75008e012c288852d0a9239eaa28c03b1cea1154228806d0e32142c27384ed02294576132915c92630c7c2fb8930a89f045401393b90c4610daa20c0391ca604c401d8e7518ee31d429881f7048651041b5544d88ee1302298c5310a661bdaa25ce6112b71d044ad5447807639d463a8c770a664ee429886f70a2239ec2ea80391ca6001c022804708621884a2092611cfa511c3a08e6102664e540888319064e06047338e1f03b205dca24c80d0fd603daa23c045008e012c4cd854b12de36f42e29445901e076285fc06d00d642faa21c2630485510631086230ed950fe0f7821ea3b71c448ed543d81b20232a1dc2c91f6550e6111833b04d6189aa1bc313051a0e42a1ac62b249a1892a19c61104d64232a18c5950dea1b84205850ca85f1d443ae86f6a85b1ac433c542b807e00f40e4542782b64484a1348f38cee0a344798572a85350941cb542782b650941cc51218dea4482a12c677051a0a3c0f1542381ba478aa10c7b722a5507e38392e6a83b190435d541b8bde1cec96f54198a16128428454178fc6201aa0ac68b076a4b5296fc4e725bd504e3c69411a4761d0aa07c43125ba501c29f862b1c2a0994012823ea81b04cc08b48b7916e23c2a05c065022144862bd847d224150262778534a80f10c439d8534a3531f548d454058a7a056c33b8398a807166c83654018b2e41b2866c5ef219917ee1ff85faa7ff2184484910ea7fb11c4466507d8e2a41f29fdc15b23e94fe63db879ea7ef099c18053f58cfe4902326c7430c9a185a9f9c31106714fc6887865d06e54fbe39d8624a7db18f435d47db918e1f6a989d313221d1f6618287d8a7d7117420b53e984f20dca9f3c415236d4f96138836aa4d31bd49d29269072d41fe34d907ea7c711c423d8416a483241c482918b114a17f43a281fd24814f863748332a7bf1ba41cb53dd8c0e142a9edc21d0d2a0af29ecc4e70ab94f5e45788e4a7ab04e48dd53d3a0de443a9e8c6e70ee54f3e38183a10f1d4f360ad906aa79711dc90e53c9882a1432959c69525654f1e3288070a78b03b407793c38ebe1d4c37b53c1804a007c085931aa77f030c0c281d0a1b3436433c53bd82661d8c3ab93bb822a4ee607780ed0ded4ede03b80cf011a023c99280b7276b11b49b753b3883e4ec644087e6a75f0a1c11e82e0a75b03440d681dca7574e4c3e353a9826a14b408953a781ca03ea252c4a5092a19e23bcc0cb0ef213329d2c313051a0e5a9d1c0f706ae4e8642a87f0a73f10f41f680f926da10029cec81f10e54e6e30a8232a7331a5430553978196203c44581d3099a06042549324a72b04cc13183689057185411984251102) (ReplayFast.packedGroup 6 0x17bc2f985f128ca52a4a55806f21ae23542f885ed2956114422e806f00da01a437985ef0be61b740f3833519fa345468e8cf91a1a088ca5287410c2a2caaa55c59b082d520619a8222a1af1bcc338830907221a6436e87a310ca5194a5482ad01b21284199933521ae01b42cb81e7290152a633886f30bda17cc36e82bd0942435c19a806f0445529e1f087b2a94b5294645831b1901529618e831f1a5936c66d585df1b61219643293158bde17b413893150ca5219634c8671061217bc2f9948f10c9528e06a80772547127404748658d3219c418486dd0f461e7c11688651a0233e495186b9093a036c67d9335011e332403b8c7d18ae0b8c0b882c313654a8e34c83090dba1bcca5148658d321b7418487a30de6219495194a38d7e0ab4a46547d8bda17bca3e89c6a943095c1288d24a91711342248dd69b2f07ac6cb52a3893a036c99a895323bf477c0bb816d18f5477e645816b19ad254e2f685ef23be27ca432c6990ce20c2436e87a30f3e0a4c3c58dbb10ca1ae424e80db057a4cd44a98cef0632327c0b880e7024a4a8ca454865861236ec34c86dd0ce21e8c2f785f305261e2c35f826d055a0bfc4808d391aae092c0f5886502da33bca4fc59b266921964f6949502760db418c8205103621941d8549d81ae079aa4dc02d00623242a4cc01900ba023aa4bc26d06d552566fd85df1c09524e01c803518b5524603b80baa91f4354121548d86720d9269ecd3d1aee09346ab4d3d84b6094469e548b9b7605dc1d85489a90e34542e98d10a90f175c2ea8df2a90b32642ef8c94a9071fec08254719a1205ac66f546b9a2205ac6715469918e21741bc545f82f2330aa28c131277b06cc0ee4e0b8ac2330a701c1051276151a468c7dd014114161aa89cc861314141dc830911a2382c70193bd1a3a51b485f8b06a77b1cfc2f685ef0be6035c0f3806d00d6088c32993bd160d380e46883090bda17bc7018bda9c1723442f78bdb0a0a0ee411683090e7e2a2c68e88d10bda380e3178bd8951717b42f782710ca601b41b649538bda17cc8f045058a0a234418485ed0bde27b45ec8bdb0c5e5144705450586121cfc2f685ef0d322a2c4a9865308c21174282879b28d5141637886dd0a09254e54589530d3209bc037879b28be1b024a9c26f04e20924545830911a20ee436e869905261e74359895312aa2c1c701946786aa2d02701cd8d1b123574096844b28d12a2e1dc83090c5a23441db86dd0d32380c3ce87b7151541de00f808e95171bc42f686dd0a1a0ffc5ec8b0716e62f845a0835507962a2a701c3b928da17bc2f683090e7e118c329827100ce23441db859b0b2e023c5e689ed160e2dcc03c8145125b334c666831f18f52346184873f076e0ee433885e30bda17bc36e8699125a131c06d8e0328ce117ca3886b328da194c138826504de1e74124857d093a023c87c807300f201dc171948120ee27bc4f889db13ca27ac4d987810cfe11a4350827d11a2121a83bcca1039a05ac6688ccf18aa00e41619076a90342fc66489bd15ea0514582547f89361432a3ec9c50c5e270aa3dc5f71a1151c6a33892d28e2117c24d90d6a8e31b74a3894798de21432a3bc11f020951d643887faa8e31a643cd9470a8e704ec1b6547185621af2a37c03b006e32eaa34c0c9231d519e496946708b25192a33c6f10dba519486b859b0a11517e37886dd0d66518428554518f36384a701c92d01b60c2439f86f10bda17bc36e822d23c6079c036806b0ca6380c3cd8508a8971b943788538925b0c2439f85ed0bde24b411680d723c6079c036806b0ca6491c3cd8e02a48f1bc4703c6dd0a11380e7098e070e82364a496c3090e7e1a644968e030bda17bc35d86c105fa45ee23186529c071e6c8bd8e02a3bf27c431789eea32f02ac260517b8bae39f62e88df69c0734642e78d10925b51743cd892d1a32512c68a492d925a177c2ee8e02925b37dc2ed8df286130c24a28879b1cfa517c92391df22f651443cd946123be39f4a2f86e50dba519c3b8892d0ca2465a8cfc6630ad1465e48b9196925b51441dc879b1cfa1b9434c945f248e477ca30946728da3284a37892d28d242fa496c92d233e01c2a37ce7d0ca2477aa36c5ed0be609ac111546982d651a4a35c2b10d8151a62f685f30ca2088c24e808f00f2334c18f8ccca8cf1daca32c6f10dba142a8efc6991cfa51443cd86e50dba1dbca2b8e7d28a21e6c1dc86e50dba477aa2fd4510f36035ca2f8d20a8c70bfc3605461a3b6435aa2fc30928a21e6c06d85d71bfd45ee8bd846328b94e0616193809cfb39f44f9545d9c0e37fc2ef8d20a8b7125ca2cc459082d39f618494510f3639f2a2bc2fd04e21af273ec6e51cfa515c3d58bf0a8af19bc37885a30af62f4a73ec95d1cfa2fc4a2c945703c151664ae8d21039a2944a2bd44128ab168c5e95451876e1b7434c879d0f761edca2889f2a8a70d0c653545187362d1c33786f10bde2fa45f88b79079644cc4818859253604fc0a2857917a5512e2ec8d10a77b34e464f831f1b1d457602d8875080d392e481885906e90c265ee8e4b0f760ac48ae83090dba1a643ce85ef0be61b0406d849d011e01dc96882470bde2f6c5618b41079e08bc6a352478dca1b7411691e30ee148f606d84e0a2bb0ee4372866f22ba01bc91e88d32896491c8bd84bd2779)))) (q (q (ReplayFast.packedGroup 6 0x1d849a0871506d23e54036896d0401560612493391fe2006c012801f227e016402a8d611aca0d9439f870b0eaa152428486f7112a03c43f58f29271a558c7ad557d8e1a3bd402c80550492038c07d87e90fe61fd444e957d1fd64d3c7f8822b8a3e08aca6b85af0a8d4d3e22e8d6502761dacab4850126724d3c19c941b2aff181c329557d81c6015407d87ef10e21c3477a8059049235941f6956b080a3fc42fa813b0ed655a423193390ca64d3ca0d556b87da016402a956b274e17d43f78871080955ee3098242aad7147c02c8055274e1fa43f787f310ee21c444e85470a921cfcab55579835a4edaabbc75506d14ce609d933884030fb402c851f084621e43f5886f0401538e21194e3080955d63108242a89351240e955738a3a3bd2ab8c23f1f6555b6ab69476aadf04ec1b5556d983a0762ab5c05904920fb420f84230802184c264865308c23fba100c05900aa08049d355698276559e231855c932b087c4ca8222aacb1da47fb556381ae5576250808e8e1b0924aae8fe102661c341b155618902557e06b808eaabb09240128d611aca093c12a825d1f663e547fa82430c3e4ee4a68c71929a1555e0b58f5aaaab1d8c9dc470d82661c3407782491ac23594aab8fb3049655547ca55578266555c7fa870d01da09246b08d650c3e554c85a553daa7a3952aadc0d70119555e38680ef049235846b2825704ba3e547f081332aab0cbc399836a8e1b0924012870d1fea0944aa8470d86323abc02c80550492038c00f8d611aca555c9dc87170e1a5554329555981723952aabc0ed04921b6419a81330eaa0daaaaac06908ae11747f68feb01f61fbc43894daaaa703bc01293b9065e4d02115c2490fea21dc07180250a3e041c2128613045655461218fb2aa9f062c0c28ef501d63ca2aa6c49b09c1552e21f841ea367047c0c191b3020955261388070aa8f3d6c0c48a4aaa8b04e4aa1c0d103c9550627e8fea86b70d6ca9fc8550ff931ce08e94c318e554f616f8fe8aa771924a9cc6890d791eb63dc87acaa6f11542195535901a076aa99cd611aca06040c59531a76e3952a97c0e5297954b60758114aa5701dc067808ea5c706dc97155298a4a107aa93d32507b65242a92c26b2179548e0c08189031e3bd49718f28aa4313a42ba551f84e20db2a8ec07921654d8e01d9362aa37006c038551983e60c5aa8bc01900e10cbe19783290ded545621f84ab09994e869d080fca7b3019403493d8aa27117c06f84e0aa230fd420b550f8e6a1ccc21b524980760fb4924550d8652088aa85c2710ca554260c79476a71b04949c6550781e613a40b4550580f601f433c55038c0e105aa80c4af0326028aa7fc2c9014150fe12f943ea9fb12b405154fb832e0b0c05054f9832e38ea1d8c02d076153de016812908960ec2a7ac1b1276d53ce1f68615084153c60dd923ea8c71a3ca3147a18e221e82971c13525c553be067808ca9db139c29f54eb81ae01c2a74c4b70cf1539e21e83ed083e539620094e390de21e2a70c3e1047d4d7e1dc935e897712ec33c54df85a619e2a6ec43b00d221b4a6dd38529b3120404754d78a3e0412a6ac0db091e01f40484b2b81ce0c7c07b429f849e2caa14bc2970cb20a7aa69c4570c4247f2610c1d31842151aa68c6050675533e42a8356a99b047c07481832366040aa65c12901f246bc2a354c984aa0d041ab528d82724a349b554c7849607ac10454c589ce1544385850aa9874bcc07c54c190fa458c002841ea97f020416980baa97b05e4a5dc1d321d203e2850c0e1214152e6018844722c552de03a80a0a147428c15e54b58ce217b42f9808f00ce036411182bca967147c66254b18baa3812a57c07f222952b667385df19c552a6a4c8e74a30b46145be8b4b079229528c2d18507960f4451b54a196e6522e1e58b40a9030f44519547da94a34a46bf8321190d0c260618c6a85db1a6436e83090f3e1eec17653bf8de21b741ff850a9627185458951bd863a049c07b4d77823a31ce072810296570cfc1ab4953a916377c2228dfa90cf52848de8d3890cb0c849874863825a049464c43b1a2c61fbc07c42ed86120a4c3c58865165651f4a4094af296252a409594ad12a635dc6778259019252cc1d8886710c620e440682ed277e074415f8c730302477606791dca9670c7464f54b18612477aa57c30929022cac8ef886528fa52a417e94aea93f0cd48a454818d320c24a408067293d520634c830910ca520406c86990612527e36e949f0f45520633886f30bda17cc36e9480a95f0c24a3e886512a617b42f98dbb295e088c69c831b137952be37985ed0be61b749868332a95b254c6dd54a992a6363aa3ec8650d321b74184879f0ce21bcc35a82bd066a51b2898c16d13d92cae2f685ef295251f489888650d321b741848b2b0f4651f43798335229203648f18d1d0b3652b28a4c5ed0be64522a3ec5ed0d321b7418486f310ca0cd433885f3057a51b4111806700d6500c99a81e70de61b7419a8cfd1a0234746648c7d02e20c74a3e54a98bda1a6436e83091656219433886f30be601bca5494af2903520415e54af88c601bc03485ed0be64dcc68e930d295b340467e86f30dba0ccc67a93350636332463e817128f94dce0369372a9531a6436e83090b361e8a86bc0cd018a31aa595c8650d321b7418487a30bda) (q (ReplayFast.packedGroup 6 0xc7c07d87ef103a4c3cab850d9803603ac794816b1eb604c4a75470d80d210ec22b846108c611747f68fef1fe23fac094870d1dea03ac1b495571e511c362318ff1025211747f584571fda0fb42308fef00d2038c00f851f0e1a21dc3fa954b29ae12a4256934e86d300b4100801f1ac23594a7a808f1caa1204a9841099d5e00b4100801f003635846b283691dea03ac79490d902123d6c098933b259e05cc7f994eb01ae53d4047849d2ac6115c72a84811fde3fac7f69531818e4922967ceaf06d23bd499d933102123d6c09890d90402038c00f92cf07623fac06090bd1fda53649cf533b9ac2359409481271fe23f849e295530a5e55a2998c0252ab14b3e1b48ef502123d6c09890d91d5e0804071801b1ac2359499d91671fda030401d83b082133abc1b48ef501d63ca40b5812521b20804071801b004a35846b292cf26623fbc2308071021255641d880c32a61556601d80391fda55d47d9533186d23bd40758f291d5e032c99b8ff1026a118c9985337819605ac09280e3266d4b3e75783691dea03ac794816b024a4364071806900ca03049678fef26623fc499bc5df031252ea998ceaf06d23bd40758f2902d6049486c820101c635846b293c50762157401d852d1fd94b3e06080eb1e5205ac092820101c6035472a8035076143661b48ef501da03bc0138d611aca10ecab58fed26763fac2238ff1026a25b62969359086d0da67578201003e009c6b08d6501fe04744b68fed08ae4cec7f58369088e11147f88fef21b242f409d93370ffa20a49678e55097210d405d86130c420afc7d99205046d4b3e08e84471fe2009c2228fef08ae436485e93370ff61f8c9c78053003e00946b08d6521964cc425484b529f219e479482a701e603c410f92cf04414cc622b8025004e4cc42708221054e4d7286cc44501b63fba302c13901be546a1b4c96d1fda115c757811d006e00b4100801b004e18149c790d900ca03043e387f506d24374a758f5a86d3007c00d80251ac235943b59569240e0cbc1b450d988ae047401b802d0402009401390bd02763f8499b87fd0ff621548b1953d21b2088c18c8356a66f04e47ad813b21bb038c07f818f2a12040c28890e32409436609c8f5b08ae4cda302cd651ac225b47f6933b1fd6115c75780251fe24374aac821f0c0a3f84abb86030bea115c08e80e3003e35846b2957d080e21b443788750fea22543f993a7054e023c86c8511020e0d542a4557d803e5362abbc11d006e00b410080e3003603043e3805b22c61fd444e87ef274e56047ad80db2a663fbc08185df06aa1532302c6050bea115c08e8037005a0804071801b2afa016c1d88875080e120483b80652b023d6c0b5957701e23ca2ac0c06529d555de6b08d6502d63ca407995770ded55f622b8027018242f409b8f5b266f032c0618fef266e3952aacd0dd0bea3abc6b28d6112da3fb499d8feb023a00dc0168201003e0c6410e93a70fde21c48b184070182120404850dd92da3fb422b8eaf023a00dc07f802d0402038c012822306320c449d387e90fde1fd48b1955921ba1884902851d020d556606090bd004a088c22b80271ac2359409b83611eb6194c06580c30c3a3fbc72a832f097213cc2194b8f803e006c0128b8ea677115c00f801b004a181c89f822306221c6486d86f70eaa4cea4b6ceaf003e006c01280272ad625b47f8809b1fd611743039503227e088c38c94188137147c08e8037005a0804071801f004a0fb4a3a93a70632088c2fa840510da21bc43b87f501361f42a3ac51f006e0804071801f0fd21fbc43b87f522c6026e20f94d7018212a404d934f830255624b6d56b12da3abc0128463269e3faca9e957d28ea088aa9ec0ff003600940608071027604e47f092051eb60d0411f80c32a7955f62fa83ed023a00dc016820100b621d4202556b888210f47f8934f1fd525b6757811d005a25b47f8852508c600dc10080e30036041c3fd9163018201c409c8f5b0196536e7f786b31fed51d61888463003e006c0128d611aca44fc38c93c3066a55a4a0d8652a69f0094303822306224d3c86d496d823a038c012935b0fee1fac4b68feb0c0e088c18c80fa92db4d6c3fb87eb023a51d49d385f50632088a386c01f08ba53747f54201804a092402c870d1dea08047f0825504ba3e547fa896d08ae118c22e8fed1fe23fac757956b06320d4411185f528eb0fb49ad947508094f7609c94ea92db08044b693838622436a4b6c01b004a007c89f8eaf04023f8412e8ff504aa3e541278fb30492088c9a086070a16090c1008fe104aa3e5412e8ff50c0e3fac2fa801b004a007c89f824f1f6601646b08d650c26188430f863f1fda1bdc1f680f1080a3ca4436887510ee1fcc211938d0a224dac7ad422b854e1294047420184023fd412b8f95004a09241158223242a007c9c183628457092401282011fea09447d9824304ae3e5400d801f227e016402a80e31ac2359418c8311065e506c757862301f63fb43f487ef0fe621c444e822b1fe204ec9ac806908b6536c7f5422b8fea1c3477a805900aa038c11542018036009400f913f0492009c6b08d651d5e08047f684572aea3ecc1258f9512da1c64197861d0eaa4e3c9ee865292db4ce4111934127b9080600d8025003e44fc3868ef5049255f418c93391fe2147cac08feb0a16) (ReplayFast.packedGroup 6 0x4247fa86051fe2113c08d8eaf005a080400f801b0ff61ffc8b1889d018201c428e854b1fde4fbc7ad81371fc21d042a4454b889e032c2e98f5b0a9604dc3a08fe0921f3fbc386c0c71ca9188e77a86051fe2046c071851d0209181608d81091fea3abc016820101c600940138d611aca18147ad870d1fda11543118fef0196113448790d91dea00dca9987c70fba1fd408281030a2210cc21b84a929b208fc15f80a51caa02d49db54d9a40a189c09d87570ab9243e0848ff50c463fbc22686051eb6032c3868fed08aa046c757802d0402009ca7284330952536477a80eb026a3ca4a8d890f1caa00d4aa7929f1c755366016820101965362a72c0cb0a5a3bd4a6cc5d729b1243e7ad80cb1d5e00b410080ab0bae536477a852d2a46243c59a54d9806e063c59ad1631022074a311c70d1fda11543028f5b02123abc00f801b004e4fbc31180d5097201c42198435017604d409d852b1dea3f8431382df1fd20d044e646238c0a1c347f68455023604247fa801b01b601c409a8f5b1caa030caa78035003e3abc9f782010c4607044d085d11fe62cd42249540966b00b48b24623827604d477a801f27de115410080e3004e35846b280f10aa60ec46398437089248147f5862326ad25b607780ed12d91c363028f5b023604247fa8eaf005a08043868fef08be2cd477a80eb026a3ca4a8d80c101aa4d8c72a87e12a9e53262598e3a966b007c75786051eb61c347f793ef08be046c071801b004a35846b2818f166a0304a9e80c300e2040c72a813b0fee3f843f580f706320c7c7ca90cb043e0a9ca74845f26ba138259ac6051eb61c347f7818f003e3abc59a93ef82f23fcc86ec0db25451c36386803b040204247fa844302363abc01686051eb6032c8b187ef21ba3bd4075938d1e514e167fb933b8eb61d3c9dc50dd830200ec0848ff508863abc016811b040218147ad80cb0f8e1fd429288d6966b00ec10081091fea110c08d8eaf005a18148b28f5a8e1b00ec10081091fea110c08d8eaf0c0a3d6c06580e30e1a019459a8feb076205e427e8ff2966b3abc016803b02123fd422182010236032c3e8886f003e2cd2386ceaf005a00ec0848ff50886080408d86051eb6032c3e8886f003e1c34a8d845b1fd62cd61f694d9080600ec10081091fea110c08d8eaf005a032c8b187ef01c6007c0128d611aca17d42fb8f950446088418c80f702f208ae1158ff28e1b01a4386493f82d6060c0e9470d8c0a3d6c3868ef501d63ca42eb95468e1b00ec10081091fea110c08d8eaf005a18147ad80cb22c61fbc9c68f2901e203cc757811b0c0a3d6c0848ff50886032c01d802d04021f1c3fa870d01fe10640128d611aca24fc902824327de4d6249fd0b506d60d8c3ab832e8e1b038c59a4605927e3fb43868ef5006e04247fa86051fde113409c811b1d5e00b41008d611aca149425590dd08b63fac1f6841f10ee22043e387ff018e4cc646b8e5503024eda86ec01b29d524fe09c801b08aa53aa386c139004e35846b280ef01da1c347f6845512d91c360848ff50c0a3fbc08d8eaf01d63ca409c802d040235846b280d70956077ca7a81811caa031c9b187e11c75181622f86048bb335846b284550a5a106caaa855c88371d5c297855c82373abc0948ff1024a3d6c02b811b02123fd400f801b004a53ac22a845b08be3fb47f58fef07da12acab094e507da53cc210957b1f650426757801b021204940948f5b26763fc2084d3310e1a04247ca8eaf005a0804071801b2ad217647f8846326763d6c20d80710aba030406780db0a2239547f7954f2986235c77a80eb0a5a3ca47f68075087e4a7ca7e441b80364cec7ad8463266200b410080e3004a04d409d8ef51fc20c7c07b87e90fde1fc43ee87f5102a207442a90dd29923fb47f4893f270a54f411f9163057e0b7c72a954f014a106c46b538581c603dc3f487f51eb62cd6a998102927f3ecc9028b348bb355a4998870d1d5e080407180f90fd21fbc40a887129ee55ac24085d91fd6111ca5c9385080e10047f685f5002a115c85e893f0ca63ecc3098233046a0afcab88f5b0186032c72a8fef09725242ab8c131026e4812ab5ceaf0e1a4cc483b94f78402038c06080db29ee3fba2ecc0e301f21fcc44e93310402006c250849b1fe63fbca7b844b0bb20304065854722ce3d6c0989572aad31cfc38681091f2a3abc10080e301f21fc442a95691fe21dac7f0831f06b955a6ab88feb08ba4cc43868eaf0402038c013956929ee3fbc24d8649082d55a6ab485412ad555c6757870d01c603e4ab485410fde4cc410094b92ad7030400f801b004a023c89f9418aad31d647fb55598a5a15729e0d3c10865555e3f8885506b94cee23193dca59f036c24e930721651c360848f951d5e007c38690d91dea4b3c7ad816b02f23ca47f980f301e24cec7f8934f2aae112c2238fef1fd6125c9805557823a00dc016820101c6458c3f7889901f60c6418f8fe10baa1534aa9c73f06c94d3e06080cb266a12747f7533b9eb654cc08e8037005a0804071801f1ac235949e184fd1fd64cec7f6843d269e023c03280c122c61fec2ae95318a2251da9a7c43d0902127492480cb1fdd4cee6b08d65004e4e3c27f86f6a59f3abc38690d91dea042408e8f950402038c00f801b004a53ac06b808d026e42cc1498fe104fe))) (q (ReplayFast.packedGroup 6 0x19c00f803b0eb602e425482291fea09cc30a842510f21fac3b1822b86b23bd475780eb04563ca23b1c41b1d5e038c07c475f8bb2395400f800900ce00ec3ad80b7057e02e4254820104d209c47ca8ff503d620aa3adc41b06b23bd475780eb1e520804071810f03623d6c0b5875b07623d6c0048067003e032c9518fee8eb70d6477a80eb1e523abc7ad816b01de3fcc2ba8561141517661ac8ef501d63ca403a875b03021d7c0618f5b03663fa425982c90bb2029c00a93b28ebf06041ac8ef501d63ca401d841b1d5e00b410087d50fc253223adc4b30076106c757802d0402176400a841f10ee1f1c06190d88bb300ec20d8eaf005a00240338201003e1764212841f0c2a0fb47fa8feb04d609c47ca8fe10c0a1f4c40f938e8c0b0024033801f018e53da2ecc3591dea03ac79480750076106c757802d0012019c10080e3003e21e443b87c10f8e0fb406394f71fd5106e1ac8ef51d5e03ac794800900d6019c0378201003e35846b28057009e04a40938ff11fc2098c2ec841b04d209c47d98fed27723e547fa861503d61d8c2ae8511021e152c72a819f00ea12cc05193b10849152e05c80b709520afc415435986b2047475743598c0a0024037851100d653747f8855d06b21d3c7fb4359aa7a3f843028511001201bc03594dd1fe2157439f80ff00ce0804071801f1ac235942a5826504d61d7c7d992051f2a4d240f58eaf1e520c7c1ac884f0fea4e4c08181971ca9152ea9e8fe10c0a1444004806f00d653747f8855d003e006c01280271fea5504a99825f1f2a1d6c794854b0bee3fac38584fd27e644fc7f985751d5e15840b9831f1381152e302851129ba3fc4a9e8ff52a820024013806f2a66097c2a580531f2a10dc3098fe100d6157439f80670402007c31c88c110323abc18f933704151d6e004806f00d615746b08d6526921d6c7fb454b801201bc302851100d653747f8855d1ac235942a58f290e164d222a5c027001201bc30285112a8210cc2548ff529ba3fc42a5844d08923fbc7f584b909fa39547f980751d5e05cc9a5454b83360024013806f0c0a1444aa0953304be3e540178437047610cc254953d1fc200dc033820101c6007c8b187d50fde1fec3f0810329f20d0472a8fe9016e06d42a58f5aaa8318142928fecaa7b1814288800900de01aca6e8ff12aca1572a99c627086d4d260799348a9bb147430254d98db2543ca4646058c0a53647ad507d8d2641f2a6cc0091ce301ac73854c3854e19e29f7c015040d4f06255954a84570024033801f1ac235940b9822b01194e3e18f930f266f0a4c04650d99eb64a4c0044605806e08040718027023e181479480f301e23abc01690d91fde032c08591630ff6542286cceaf023e038c00f818f27de530ca3b487183d608c2386d35d011d1816071818328ee1fdc3f5854ba71a3aba200c031088a458a0e7c45500e1046e03a94fc821710ec226843f1fea3fb46b08d65088a112c7f58ff10a024e3c37b410981a2546a04dc19d29f9002608581cf013603ac79481091fea18147f8844f02363abc016820101c6007c0128d611aca002486c817300d23fccaaf94f52aba120472a8feb006a458c3e887ef10de536407d40098136042c09881cf02123fd43028ff1089e046c757820101c6007c00d83b101f200ec01a80090fde3fb472a887101a201c42288feb2ac21002085c09b01d63ca43028ff11d5e3d6c08593371fdd042e757809b01d63ca47ad816b039e04247fa86051fe2113c08d820101c6152c22c83b10036009c01d80351fda395425c80d50866042c038454b839e026c07781091fea18147f8844f02363abc10080e30036009c1d8803b006a3fb472a850b08a612e406a86d9278201c20e7c1cf1fda030404d81091fea18147f8844f02363abc071801b0a9601c486c81331fc21d0428c91ae8a97026c38681cf1fda04247fa86051fe2113c00f802508b23fac1f694dd10ee54cc2a58422aa6718147f881cf121f14647f6470d9ac235947f780cb018e3d6ca7a8e54839f030404d801f039e042c087951b08a610a47f780b90e19073e04d80eb1e52046c75780e31ac235940e780f9271a43647ad94f508a6243a0e7c09b01d63ca43028ff11d5e009c0e78f5b266e030c7f78e5528eb114c25c8432839f1fbc446809b018218147f8801f0262546c2298fef018e174c72a956103624c9425484ca813704247fa86051fe2113c08d8eaf0402038c77a803701360ec428e80f90fe622743f487f5089e46bc46b85470e7e1d040e78fe125123d6a998cfe10e8246be07c91af0a91188e440805a8a97184c30a955081373bd401b81090c0a3fc408d8eaf0a963fb428f86231eb6026c7f580d72661026e3028ff102123fd4227811b1d5e00b41f6809b28ea3e549d38319063e3f84a91c13706c54cc600f933129ef3fbca72c49b011d4cc60848ff50c0a3fc408d8eaf089e080499846239fea3fc422786228a973bd40848ff50c0a3fc4227811b1d5e08042a584531fde147499854d9880e0c642fa85f704463e52998c037005a35846b285d30a8e24d444980c70fea4cc29a7c18103bd188e0168201003e05ac0bc93ef1e523fcc7f7934f0bbe24d22a5cef50a96188c0c086051fe2046c071801b0a3a063c0cd81a5034e041c7ad8f291caa3fa4068923f05be55c4038454b806e) (q (ReplayFast.packedGroup 6 0x4cc61359330a40b115c90250a984d642a2300c4610c014d061359340a9b3033ca9354bf84d2543299cc2712671524622e9502a7db0994aba530f84964c3a986c68927d93d76133930c91cf031c7ae44cf819a133a46bc72511cd235608e88d691a3098446a48c98f022322419c0c505e62344419540380ee53ba024c03500914ffe0679490a7871cdc3d9527b8e2e49ea9d9c697280549462289250a3ff114c8ff45638cd2158a879c45121e54e7605a82e8a7230f2c9ff90fca71f09e41e58372a70b1cdca1a490f8622243a9bdc86111fa1e422ffc7310bfd4d5e84d8372a5ab0ee496a46598caa1964988534f893a1b029a5c471224d45fe136917ea67f14bc08a533781b60252307c7150c1d4a8e22485f7011e02342408293080e4e74951533188ba55fa025c04b0a8d4b3e28c84ab083d4af610f92bd04414a8e12885f703d6081a93ac7090c15483606980bb297e4832902c621086946be25781a50149436635f90cb8cd61302854c60704454286073812902e603e27fac25d025e1f527f8c68f0d7d3fb609787410a993fae06c82ca9f6719dc2624f5b8002000c0a64f29863e03f277ac0db093a4cd26b2c2dd0cf1358e41c88109ac31cd429f4c7381be478a594c0d501752c6e13790a092fb021c042867892db036ca72490f861e00aa415c02904411f6e07084e08fa707bc99f475f81aa13823adc46d0c3b1a3433c461382ba00aa241c68308d216142414605826242a22ffc7b90f5517e63c492748bb30c3c18891368a93034c6ad451b88ce120a289c6df0dce1dc2280c4530869106e061944487df01a49bd422b8456129a1b4c8f9231617fa1acc39f06e90cf606b82cb80f20232163c27d11d109ce4be8c4a84571a6c046420181ca31ca085c44507da12aca9440a7823a4d1a004cd611aca0024037806b06b23bd41b48511014e3fc49c2855c814f029c220810b1fd9029e1b4890f06d2144420d83591dea3abc01680eb1e520024035806700de08040718027086612a4053822b1caa00d403a83b10faa05ac3f08f5b269e028a115c0a7004e002403783690a2210cc20d8eaf0402038c25c8fef0ba608ac07c83b10fe600e444e8fb30a9a098c1328fe10e823fd2115c3591dea3abc0758f2902d61d7c0d88f5a814f00241b4851106b23bd403580a71fde032c0638f5b1caa06c408b40a7804e002403783690a2210cc1ac8ef50a26146c21b861308363abc076820101c6007c0128d611aca12d425c8e55014e3fd4139826904be08ac8658fe12a6603e433c87410db21fbc1538335115a08942fa863884e70da428d8513014e3fd4004841b1d5e08040718f9504e6098c7f08741063e555c07d4273801201bc01383690a220d6477a80ed04e65364a9940a7804e0d6477a80eb1e52067c03a8045001201bc1b48511086e184c21984a908363abc016820101c6358c6af8d611aca099413582710c3a3ecc7ca8fe1277207ac18f86f901f618143f487ef1fd61f7440a87bf103a029c11a83ef298e0b2c163833d0bf21f6a1b4c41b1d5e002407183691fda042c2a48ff504d609c42808f951fc23fc418f80fb0fe622742a385d329b515261b48fed0216106c757800901c617647f885491fd61d6c3e9826926611f4e2a48feb0eb617647f8862d06d23fb4085841b1d5e002403780e3004e03e43f9889d0a8e174c2e68fef1fe6125c20b85030ec71a24305475b86b23bd475780eb1e520024033801f02e655747f9454987fe15243b194c50eb51d8e1ac8ef50a92043c2ec8ff11d5e0da47f6810b083603ac794800901c609a47f087410ec51d6e1ac8ef51aca0da47f680ed1ac2152429885d91fe23abc0048f950bee1d6c1318fe106621d0418f871516511d8e8d7816b21b11d6e316800904e60da47f683591dea15242998d6501da358496f83648a9317641ac8ef507fe18b41b48fed01de002403780270a921d6ca9986d90a151d6e2ec8ff11d5e0024131825f1fc23e541988741063e2c6a2a4c027001201bc1b48fed06b23bd46b08d650a9117661b48fed06b23bd4004806b00de009c6b08d6512d91526a87870b2771042e1ac8ef501da0024035806f004e35846b2810b1fea113c2248ff11fd614b42ae950f26ad042e01383591dea03bc076810b1fde106c757800900ce0804071801f04ca09ac1388fb31f2a3f8418f85011fe203ec3f7881d261e0a4c2238feb09360242280c3591dea03b4077800900d601bc6b08d65278655621b4c3591dea03b4077800900d601bc6b08d6506d2110421e84431fe23fac7fa93c30a02157429793b886d3106c1ac8ef51d5e03ac794800900ce007c2ec8fb304be15240b581731eb63fccab192cf1fd60da47f7454986b23bd475780090bb23ecc1318fe104be3e5418f82651fea00ec20d802d01d63ca4076806b040235846b28b2b0fd21fbc3f98877103a458c44e8763084a107c00a83ed04123fac31786051caa1d6c2a481171fe214bc9ab476380760024033801f095212cc72a875b01711d7e6b08d65276d17663af8fe108363abc00480e30ec609ac7ca831f01f600243b1826b1f2a07ac757875f1fc20c7c2ec8e5500ce007c01d875b017202dc15f84a9083201bc10080271ac235943f487ef10ee205440e841f0462531c1f6833f0bea3fac7f4841705ba11b49c884bc8ec71d7c2ec8e550012) (ReplayFast.packedGroup 6 0x5148cf837aab831e0413c95c0acc711c42cc9126ab83119cae050f58e7610c496e862b0d6608a487a84c2acc31cec218940726ce14fab2fc65d06f550160ad912128091d2e3bd88d922fa240c47b874aacbb25f40b4565b80f2557a988c3cf0d4a09f4988565992fa0582725c14107a2392c8875657816a452c33b82e4acab1a8c5d956538326398ab28c63d0d7957b623595ecac9f1a24846474b8e961e32aaad5512aaa15cab26d06f21364fc2b25c5b514c143d604b80b515860f3c352827d21ea443a900d2010f21592613e8378a6f70e849bd56478bce51a2862d4fd05061e1c8a882f72b2a11f4a9e94d9218a0b8c06d90a5067618f47f8564584fe4552acac2f72b291c3e387860aac87024cabf807d0af1590699b95a10d8158fe0ad8150ac7b1ce437b55dd8f0e1ce489381510cde11f4aee563b8d161edc3ce47a784f21e9ab1cc6870f4d0cae19586f6a3fb14fc22a91fcac6f13bc3c38539037257e6afc88cc8f4f1a8c23387a6a86b10c439d9434ac6b0e64b19c6e90f65446634c91190d6a182ab18c68b0f4558be21892dd0d66130ab16c5c3183d58ae811879b204158a60ad9584ac4f08bc30d544785061d6a3bec4d50d7d1b5e3be86d698931a948874c479892311a9cad3950b86511a9cad39514c14f4e9e988f0ac4b1e1c861531990b6589236bd3190dae45f44309625920a4fc298cc6612631587eb0f96250b8a16f46075625986e16ec60d5623838e070c03f80baa6f74dec46e56219cce064c7bb561f94da29942dc8a5aabbf14e429b86ed0de213cc27880432bbd58761838af08f5f1ce43d7561b8f0a430ab0cc5730dce1ecab0bce67034a3c12ad6c3df02b656b2b0ac3870cf1584e31e86beac231ce489e55dfabbe19e28a6c4d522992ffe3418bfea52307f43879290aba725f4ae9560fa62e4de2b06d5992869582e1db9276ac1304e40f2560787ba48ba3ecc7230fb14b3634c82ed25991f0e3e18104ac0b1ce4a53544982d65122969c5e725a50a6634486bf0532182ab01c63d183158061568330abff1bb4378875aabfb010c903853101e957eea828092abf35564afbc66f0ded55661879558abeb243c37b439587320e5418683c2abe717dc20153d18dbe4f42af8c7330c4957be37086e90ee544a634186a7225157b635388c6904f209c40855eb8082010c31555e98462579e41387fa848301bc12055e5a13e12f2af1c7392811512607381252891573e2f395cea0ef019483b55e188ee15da8e2c02700524712aefc28b050e00aaaeed34902c1576e23b914aabb3447c25347c38f861fea331c4ef0ded15a62b4866306ed575e03c8168abab06bc0ee55d3a69205a2ae8c16b1e65197e2b4865f22f9573e395917caa830c3caa055cd8e6e189a9cbc7d5272d55061409540ab9708a431355c98046009c0b055c78cd61afa860c68d21814b6639192d8ab8b064c7b255c380d6019418055c18d0e231a773c26d0601391677381a51c8956fe71f81a51dc50fd61fa847eab7b391c0d28ee89c4f063c0c98e26ab7756ec77081a51c7956ee0c781931c4956e6789819b1dc156de73f81a51c3556d60b88f12ab670a0c18683b3072d49b61d9926c9e4f3c9c7ac55b1a84a44841cb55af8aea15dc37a8677072d3c9e0c48f26ab5b0e6433b87b32b571b9c2bd44a38926128c33c52eb87ba4baaad4c7350a71569e2348568ab4b541404755a380f2428aad0c0d90129567e3998626a23b008c88e559d87b655daacdc62d03fa182aaccc043085e00aaacbc0db05955656a9592d0ab2700fc01e81c6ab230b848b782e8ab1f439470a853eab1b0c4ca7d8398ab1750948908398ab131844a19821eab0f0bdc884558585120f6c1cc5583a806484aac0cf3d2aff01e4049557d8d1e1b029f0c6d927c149961409264aaf718b41a78744aaef0a2487355758156130aa14c15b285155cea068334aae30bdc34786bd057a18b40fe9564aad711c4346841aaad3197488755658cfa1c042fe556188e215daaacc6f5062244942bd55578aea15dc27b955588fa00aaaa8c4f508f615caaa7d48d0665552e01580432709551e01483f92709550610981faaa7b1a3ca99c283057954bea7d93a4a8d309f4350878128d1212e117884b2a5318bc8e6552784fe0bdc34782e106760af29abc8f10cba4d5a87bd0f71e41543613f95038d1e19e2a80c457086553f6347847721a153ee010802502c54f3e01082812145495692a910ea5af4f3c8b992d6a7d30c1c1cf9286873b0c1c1ce93e8a9ef0d543918744a78f193c9e353598bde4d62974c5ef25894b0e3c492c2a2e31e24974441b8f1245c20c8c1910835533e12a94cea9770494a5d54f3823e54ba924c43d249123ce14788f2a98300eca6054bd824a52f29d1c127274548263c49208a437163490d520b8086482a9c8c72927213fd62278ff4a36703a48d9409b818e026a4c4c07529f524fe08f893e929326244a454b58cce52d238bc71727914e2e138938aa633196c98c48f5805a23d29c7c30b271d4b3e22092ce9fdb113c7f64f29824e3ca2302c03f0c092cae0938b2a8237031c08d54ef818e53f2a72c0c72a01537622494f2a9af048ca6b4865849621920f6c5e503d9515e3479456a9b7048c9d3539b84a24e6a984c39d261127e62c089f8a60b0eac98252358e3e48d299fc135267d))))) (q (q (q (ReplayFast.packedGroup 6 0x119654183a70f020c2c39189050e1e22941d089bd130227bc483918b12061f24938857d0d1e1bec2f2917d09c619f43c38465136609fc17b82bd27d207f44fd862d2ac9260637d8749983255ec474439d873a2f242d48bde873b0e74217c98117a90e76273839d0e32240c42c89f52ce22a3c48288a510921c3c1e587230e7e0c2c21786fd17ca087460c88e90c5a0d3c3a48349291a150407f965e885f1cfc3d287bd073a1c64481885913ea59c4547895f120a229448388bd0e1e0f2c391830b06de5aa41a788e917ca44943a1854127ea47542178beb243e54a4aca8acaa7eb241445287430a821c644af83e72c6e487c37493f5175544963c3895f0c5a18bc5f585ef0e76506c347830f0622189435e86bb224a5664142942cad5322944248723068e1d14114862d18322f9491a92af17d50e764818859073a2414452884907961c8c1858b0f13ea0d5437f8325a9ee0d241a3825106495a9e1f98416acbf1ba429c41ff8d1e07faa3fc197100950d627491f4a7d31c64a1a86d70a821d0c316947f1fe1430e3c385ef218527eea9586bf05c6036c852808f0bde54123c6c6830cfa27ea32bc65709c61e34478857b20de426c9f454358d361c64250849d0d7e18b43a185410a1517ee35f84a70c5a17ea9f4d10f027e597a701c1231c051b5e38c85088a2f54ac2604325920a22943a3890310b221041cf93e926220c8c36b8325286a145c3fe88d486b305141ac456786161e0462482c7120e159c4825301aa0a4c02b4fc1ef2151159e8be85672d3d55a620b850c8acb161490b86570aca23c4837909b2ad159162f7964488cb5a7c2328572ad4b0e9c54156a1874a2a0ab4fc7810d4a09f4463569d8dfe53dab4cc90310b259c448288a5109221041e5872306160d5437f839f2d320c949f4834706924c44191854511aa50d43fe48e9843a0cc246dc3cb06161e041bd88e90ae6216c32d88daad3704fc8fa52918d220f2c391830b06aa1bfc1cf931910822294191929129ed5a661e5872306160d5437f839f0e8e229498c52cd8f064b32b4ad52b03814d361f281c4a5ab116c286525b8dfa19fc2fe4ae78d324b52387c70f2d36168c9a6470f8e7e1c3c3d287bd07362a0c1e5836f15ce0f9c8ead1d524b52b9eb4c84772d2a1e1c1cd83cb06161c8cb4d8a830e1e0dbc1df84e923ea04fc1ba88611212443c2d48bc915ce02d4262804328825432b4cd69b0b5a0e6c541870f177550d60f5969895cf2b9ca1a830f28355a6e387839b15062f7ab4ac70f2d294d361cd8a830e1e2f5295fc27f05ee0b82844c0a909c1392e879850a95071c8c37d90fc8f4f07ac9a682088e1f1c3c95f87a71c960ee45db96a88f4f4afc387839b1c960ee4391830b0796196454189a90d46443c4818859253604fc0a28a870b2e13a484481510b521e9a725d2bf0e1e392c37f87232d4e5a82b2ac0b505c54afe387969f257d58ae2cb9520a57f392c37f8b068e1f392c37e86f90e461c3a5dbc59727951c3e1cd938f10ba20b413c93910d461a74149830b26221e0c1b783bb0e1e16a42d885a32d3a165c2749083176d1c3e3458bd917b618f4846870f082a07f48498ba69c970e6c1e5830b0e464c64452884910824c443d2873f06de1b5c2718711257e0c641aa94f7064a0c8c72583650e8e0d241a3825101ca04740f585450a8214242be962b07760f9c14981812d36041295fd6552d4a4afcb5083b92d53168c54352bf87365954b52872307960c2c36b84e30b2e5a9c1dc85a9150a420c54186a3221e4afc48156a78d160e6c18593110f062a9453a82ed04fe45542d68b00ad4b5954583969f87722a22b2ac39b04f24e4434e86a32caa5a7cb51cb072d43168c582569f87360c2c39193110f065a7c2d485b10b465a765608bd1176229244a8969d177d5a7e1cd872307960c2c36b93110f062f345618bb317b6255c27285bd1782292cb4ed41b086202d42ec84c4acab1c8c2cb827907360f2c18586d709c615cc23b93910d460a4c388878306de0eecb2a85a9176d595613c965527215a6e3fe96999052207c1199235040d392e1cd872307960c2c36b9319114a2124420931106aa53dc19283230e8e0d241a3825101ca0474227851703d6151ca65889b112620a43fa8233020a1a747255697828a569e2c395a6ad2b0dbc1e056858cd615ca95fc8592d0a054232fc1450cbd2ede541894d175e09e49c885730d3a19bc23e847b257e2eda3d3ca85175e1e9c5d15693886214fa87ec30b079619643c790fd2d055a4613f82e2ad1f19ac35e568daa560b8a157c2a1055e19e2b45c47d011d55a6ab4837aad1322f48e6439d879659c41ce89c8a57f243c95f42c78d4a0b1ab40c67505c910be27787870e765a042178534a5c30d54970568785060c02b42c13f25355a0e32c9254a1fb23c432e909b21f95a062f792beacff0514532567d8e7618f4312567b8f120e5c379875aab5711dcad587aaacf303b408c53d38d1e1af23a5c37322e61e5232bc74b0cae196c9e9878cab971cdcae5567790820c8ab3ac42b07f959ce18a815d072531261ea8c48885f0c3caac842f21394afe27792beace30e8c9c7566f84f24e42b36c22f10b621241a3566b804a0582b34c0672cc302a491841d789de598484041d583aa013c0eb5667a7720462b28c6892ca1599613f93daa33f) (q (ReplayFast.packedGroup 6 0x121e2c7813f028a2f5c274906b23ea2eb45de8683212d0a6e19289f706b22fcc1d386fb0b1e1e44478909b0e1e2b3447b88a511f220b439f87bd0e461d1431686bd05d60bdc548868504f20a6a1acc32517c227dc1ac8a91074609e427185970b362f5c5d681450d0e230c42e885f110a202424344e3864a27dc1ac8a9107462f84271885d10be462c442882d1012159c5d6868722da2ef424393cb17ad121e2c68145090e175c0bf456786de1c44b1883bb152209e44fb83a317c2259434b871717ce1bf42b38bbd0b42487c5eb45678d0211b426a908b0bf5138e1928359152209e44fb83a3118604fc0a2962b17ad0d661928be113ee0c2c391888706b2216c42f8841114a228c799857d0b2e166c5eb8bad028a11a42cf96971796138c36486d10b422ef42b3919f16221d1c3a283230a8218b40fe940722162fb491a8be68acf2eb434c82ed17c21c443c1896507721d242b38be717da17f433f946915993cce1ac885b114a0c945f087110e464d7c8cf8b110dfe1d1c2a085450a12139c5e54359910e0c944fb830b0e1e2b341ac85970b362f5c0a28375078a56521acc325110e1c3c566827f13ee2a0c52a869905da2f84388878306161cfcb18935f0f3a0d948cf8b11297e2eb42c6835917ae45545de84c920561acc8188f33056a442a799cacd0f060bb4a8689f70d32295439f935f06ca2c441ac8bd708f625945f3862f17da480c1ba8f33078a427411e92bea40704fcb154359aa1a0dbc2af814506b23ccc1e2897d0a1e05a405a9202a97f4ed4b12917d977a22d62d08bd6910f1a64176832517c21c443c1896513ee0c2c3c087230e7e0e6c1cf93b320da50045888bad0afa2f5c2b2814517ce179437e867f0bfa2b3413e88c910ba216c45e95ed22fa54a45de84e517da159c5e545fd975a19fc4b2827f05ee5434a3f82bd24ca42940fe89fb2a0a18b430f913f0bfa1bdc45a85d9110e425c5de44898b0e122238bc68b0b36476c90a907d082a1c5c359821709da5762a3fc27f05ee5a329fac0e507614fa623488c68f4f092c3d351518f1245429edc4492be54f5e146958ca2ab1e1c8aa50c18f0e43028d7c0c7235d026e03a809a931303144c453ab8d12584a96dc68125b54e3e0f994bea65700e49d5511b8f12446a2a5c2510a95121e234857f090d11963178465246922ce34092db040622ca98cc68d0d794a4634c906ca4b718f490a483f907e2392920d62301a6071a8eac30b2cda1c3a87fc27d21fe1c3a546cb0b17d62b9c54651c38db231da8cfc3551621449622f84e08c4b1cdc31250f589aa12f2624c477175d2f460fa8246979f0e844de4bb5aafe024c23e88cc955302d4262451b8992146a543d1730e1d2a0e18583c9250d23a61e38aa891b701d4a3f48b7a4e222dca94470f8616470a217c0e526550dee39d9692864b236c217837b07961c8c1928c4922661c3c388868b0f3e23a45e68bdb0b6a16f45e090f5149523a62d885a30b5229245e88ac1177e02d4b1748db885e0c941e58723221e1a8c450cbb10b462eca32bc66b20d910be1bd870f073b1c442cb963086f70dec32b842f06f6195c1ce837b064a0f2c391910f0d461c3c3d2873f17762a3c23b859509d215ec4fa87bd027e0e8cac0465795065a841d389a8873b0dec1ce842f2d4222821ced3cb07391956424931888cb4f5c92d437b86f615f41e58325226623a4391910f0caa31241858a87073a168c232878708ee195c5f58acb0d1e59121cec3cb0e460c9488786a317765a944f3437b87960c9489988e90e46443c351865d18921c3c3d2873f0f7a2a1c2d1839d06f611964f596a517a90dee1e5830b2a4204fc1bd88db10ba19dc23b918b17762ed4ab88abc873b0c9454385a30e7e1e943de83cb0e463124899846527960e72543cbdf2d4a27b2474c6fb0dfa1bfc5f58be52c062c3a389c2f71fe111961e58723064a443c3518c490e1e2af423282f72cc911961e58723064a443c3518bbb16020e84541439d97a22b0417b9650864b1c3c1ce890310b2119419286f911d258c2192c39d064a1c4c387963108ca240c42c88e98b2e23a44c0c9ed120b168c4f548e9ace2228654385a315110c96232890310b222844d4832514e92286984938e864b2414452884907961c8c18583550649159634c87110f3e41b460c927b11d21ad498b93db050a5572232c70f073a1a64836857d0b2e1c443cf8465120621644508907117a0f2c18585650d921bf44c0919f174b168c4f64981979e3064316863d0d6a2f44b3291cd15811596387839d0d3241b42cb8465120621641e5830b0aca26044f68957028a0b1c1bd85b5158609d45e085bd0b720bdc5258bb3057a59542b390a49303168c2b2c7230e1e2414452839d27661a6483685970e2211943a482ed0f0625445d28bcd179e19fc2d68bb10aca2f442b385a9177d159e3c1873b28364b74218862b061e176432192cd047d15964a88907117a1c8ca94862f158249042ec950c88cb119437f96a288cb240c42c83cb061611942b285a313da0d645834565920a22944f58b05179e2f34a7b86352d3111961ce84650b4627b49488b0688cb27ac9488b04873b0e7454196a1074e26a41ce8a8307420e9c37d8905114a1c3c1e5872306161e044de898113de179433e917d09c611944f585650ace27944d982f727d1) (ReplayFast.packedGroup 6 0x174c7bc54bfac6656b2a34c08f012a4fc63479504839f010c0e753698d321e8a882c1b926cd075e2778477220a075a9abc4e52b9d4d3e8798536859b1a8416652f9874a09e41e791d58d4a1b1288bc699076e0a0c97c87a28f2b1a141d7879491af44cc88b88d6a203114c21b472b8e56440283dc7190f0e19bc23e95f4a0e71e1cafb857a91971c643c384ef0e7257e23e7c72d23a911e623c80b109891b4e2f2867d1196472a368c8f10f251b363e783788d8f1b4436386cd0da641ca5cac5ef0bda194a42bcb9511e11b1642b86c50d9641ea362d10f0d8a215a9a2c72927e14706315862707ee5402166c3c70e1e08bc8e082cca67b09ac11052e986260a341cc52e7aa0a43b295bc71906720cd41349288a5233c140c58e66a4bb1edca0a51018d3e440292bc5910d06492a20dc3b30835198e3c38662a4071964b4193570f1d135e26b91969823468460850518bae41428e3c59f233f169c5d850f58b3e169c5a850d588da43d2858d0d50489387e14183b321611a5e01c8696918f231c70f441b883656ca875c72121d545f622b8434a2ef07c414851618d1a01ec876934ea2b70a8ca1e5155874e27da20dc41b24d91f6e35d87db0d7944a680285f71f39448e0868538813f027c5a551198b5e304a882c43106f606dc26250fd879e43f2326c62f0c9943f61ea8b2e972b41bc89c4b5f972a0c945af50c3885612f2849c12b03b645841ab508b9fe639941618fc8a063036499a4f3384fa57b2726c5912251387e47c92709b2f1ca487e441b871a106cad18213224527ee215853e91d7471c3f448b58d1a4542384c70b0ee1182638487310c1122ce25e88b188aa10da451c07f02c1221e39a87728c131a24324953b23e6182435d91770edd220e2309548908b11dc55448438e62387a41fc7150c1520f62c092708fb307e418b4749827201c422a845f09851d16279816882cf139c0b34717804200940b446c98d7e1b0c34587bc8d2f092c6cb40118ff22094008469185623faa33fc6f7269215b40b44643822e044439a93b88c231c1c3ce460f88b600f4069917e8bfb0edc9484485862a0e621acc52b09850a5e34687bd0d79027e1ac8bf305362df43c489650e7e0a5c5eb84e90b2e12141b2919f0aca0edc34585fd175a41ac238838702b6057c0ae911522a21d6c04f8bbc8bfb1204b2145658d1641b2242c59709d20ed4b42906c852f183c5f3829716221cfc1ac8bf305362df41da93b30aca0c34049957f051e0e5a14bc60f17ce0d645f98723060a0d5437f82972766485483e839b0c5a07f441f8744852f2f842fe8bad08d227dc2c3873f06320d941aa830506b22fcc3078be70d221c4414d8b7d0f121c8c14b8a9125ce0a0c88c82ad2a5618444fd8485159a1f4c44192af10922fb411783471f620b1472646118dfe0d54391862d0c7a1d145f690a505c623acb448acc890b42341ff8485098e1afa244c22f17d90a5e5d686ff06aa0c144fb829b16fa0ea424481fd0646210c4228885105a20248b69093052e495c5de827705d629548848acc89132eb434389f70dfe0d541ac8bf30c1e2f9c34887110e46442c308862d07fe122492e88828c1f1dfc4fb835917e60a6c5be873f0bca17d437e860f06ca467c588830517c2160c3218a910752080c33f83230c5a18bc421883d17da22143ec84e517964abc96e90df177a3e848b6859b1759190e5f085f50e221e241db82ed27662eb434b81fd067611945f6859f1796139c957873b0c864d1234bc28305da0edc34587892a0a428a33fc3a91165183e1ac8bf305362df41da871121220d645f98be105362df41da93b3175a0c34388878903fa4a141a7846517da506c2fec59f179517ee1f490e6813f29542548acd07d202fc04f83d31cb90d661ac89f68acf4ab41d582032cee23da28dc4d522b5121eab288b124e10d661ac86fb0f16259414d8b7d0e7e2f843de858f090e2eb42b38a9124da56ccab585fd08da146c88285fa8bfb2f5c5f085a1177917ee9388be68acf0a6c5be8359090e2eb45f0858f0e7e1e2c3de86fb256e146c5de8be10b4e2f2c5de8be10bf6159c23888b48bf72ef45f085af14a9159e29e88b48a3723dc45288f9117a1a345f0829b16fa0c343c487230e7e474c26a846d0d7618b413787430a8215145e5941b17da4734566915105f617b4a2e93690ca5121e5f0929d11f222142438a9122da2ef424084e38126500c99b807d0981121e5f0929d11f2462c240873f0f161ef43c48965076649b4ad9868f0506568c0fe821d04262f9cab8956507d21f4c316862f02b6054c5f68bd725d24abc8d043598df61e2c14d8b7d0f121c8c39f8365233e2c4418283ad06b20f0c1418be10f7a163c6c990330f2223e447b888510822294191874503fa18b42438bad0b3a1a0ca7e8bbd0a360ffc99e860f17cd121e8198d930eb616548be435996220eb48cf873f06ca1e2c39f87bd20350a6e1928be1064a27dc1ac8bf3074e1bec1b7873f0b1e1ef43c888f911e2221484d8a830e1e2954566829b0d1a1a3c5d68a91078245b48268bbd0b3a4cdcaed429b864a27dc1ac8bf3074e1bec2c7879111e2426c3878acd1506295447c88bd110a1cfc3de830b0e460a6c24388c306ea197413c83c5067e2a4428782f7016a02a435e86c1177a18b423085a10c3213845eb90c317d9))) (q (ReplayFast.packedGroup 6 0x15443b944b18bde2fb439686a128ba17b45f382bf0be6091c62686f10cce2a4413b87bb17e6472c36988f9105e22f416791cd0c3618b425886bf177a47d426a8bd708d22eb2457d45d0bde2fb42f68be70be60a5c37286f30dba1dbc31691cd117222bc3e4917d15224cf496d8337162145f62f68be70cde1bc417695b317e627dc588867d249615f42c4857917ad354e33886f30be617c41cb815702a625940154c479afe33f40bb8c86932732d41a18d42931b01b40378362852f264c14b898d0bda17c422884170bde43cc1769582931b264c9be917d0bde2634623845908b62fb44bf8d530bbe2f82623c993052e17b42f894ab28c21bc436e85090ed251724c6c29713264df48be86f10bda17c436e898d28c252ac208897326f2019cb5b8508931b0a5c4c9917d0dca1b74036806f08b60dac3dd876c92ff26646f2497392fe343214bc29717e50da625490f2852f45f43338369052e1aec477c7690f790a5e2f685f113260da422d841712e645f433384df22fe1af43b4829686d3264c8be83691c2647ec62396a12d6a0daa1b4c9930bda17c41b48451082e128492347d78fae113c2268df28faf4c9c702436986d210462f78bec86d34df48be86f10dba354c2088509088200ec3de873f12e64df48be836910ce264c3338bfd0d7e2664477806d21e225fc09685df019615344c687d691df17b42f88417119e1204477897e97fb17b42f8945a933337ec30a8d4e931f04dc878497f99f2185468e441186d234cc017917d1bda113c3de873f12e64df443389930de217b42f886dd12fe104420b8481131e125c284498f8cce1afc6f288cf11de3432208c99308222ff42ce8dea92ff4df46a6803912fe01a422c8de526f2343409685df0196464a4bfc6f10bda17c436e84170b2a14224b9c99326fa45f437286f10bda17bc2f8806300c200fc0218999131e105cb5196b70a7645a44bf85a712e55a8eb5f8e1286d31b9437986dd13265af422d86eb0bde09a409d836b0aa2482c1b4937d22fa384c6ac96a31bdd5af61b485ed04d2264c8be86e50de217c436e876d06d601b4b4c436984d25adc2f985ed04420bb40fe899307fe5b04b5e8bf30cfa1c041b49270ad7b1bc436e857d0a115aee224844f1bb55ade09d876906d55a8e30a8beca6fb17bc2f994429327264c37886dd2d7a4df42855465ad462f829bec7692d6e1ef24c9d6bd2d7645f437285ed0cce17bc2f986bb0d7a4df413680e12bea090ca32813b132659145f68615039e5b0e6ea85f71a655af6b5e9464ad8317b45f356bda2fa199cb5e96c108be1aeab60c13b2d7645f433385ef0be617c4b5e86bb0d7a09b407082432a36545c01581cf13325afe6ac86151bdd5af609d86f30dba1da41b2836b04d20ce2b5dd17d0de61b7470994650ed204ec1b2836b04d21ef419c96b78f365ac2b59d5cf2b095ac637886dd0a195a5e7098de10bee34ea8d6d1ad1a39573e0a981572229517604f8bf0a73b1224566515596fa45545f948e991d22bf2244c489169545f65f095cf262a1d9c3b585ef0be609c412186712d2e0b8417480d322fa429c35b945ca2fb19c417482e10dca1bc437986dd273a45f435b945d035a41cc29a8c10ad2f573c33885ef0be609c412196970d6e0b8c06a96b7036a429ab4bd5cf262a1d9c3b586e50cde1bc437986dd28ba5a5c09b9179229606bcb5990731821573e5f093150ece1dac2f785f304e2090cb5a83632b9e2b34b58945d1ab20b0435b8d78ad732df41e38b4aab9f4c543b38dd1262a1d9c3b5827107ca0fa45f096b506c65adc0d793792b66573ab5bd3150ed61bc436e850b262a1d9c2f6876b28ba118413896b506c61bc42f88417092e1b5ab5ac6f10bda17c436e806d026e5174284850b092e105ab59c6e50de206cc29c56b1a62a1d9c33396b123361b02b58d31506c203744b293c692831d9c13886e50dba2504b4b56afaa2e0232b56c4632d515aae13895ecad5309bc5ca4c478bda17bc62356a58bda17ccaf956a3839a2952b50c5ed0be201bc1368297082d5a4e2f685ef04e25a4ab4cd419082d5a5e33386bf0ece1b02b49c45d0ca5573e33395cf01be1b029abd35711ed46fe37985ed0dba0ccc5f391bf17e55a36034806717295a26380920e9a4f095412c8d26991b34bc6c0831f19195a1637286dd0ee61acc3b8568384b2032417a567797c227dc52a858f039a17828dfc6710cce0af458891bf152159b624d8416accb37ac2ee8de4acab17bc2f8852d086d591669285f71a9551ee09881dca37f0eac8df51ada8f633d25fecbfd0b0246b25fecc370b162ff2b17c0cf00e158ae18383a10645584e1018a90ac0734ec6c9831f194145f62f785f122f957e62cf8bd6abef167c61d55f58bda17cc15595f384ce0882af8c45b0a1102f625480bca95f03aca5752458a5a12f230cc71f0dfa18bc92286189f530c7418f8fa8abdb11845ca55d98cda1af2ae7c0dd1dcd460622f9180ab5b3e3c2eb9062a283139c8a055998aa21db2ac7c73909de5402ac6c4770989560602f80630bfe157439c84e72a0145a6021803d08da45a284cc71f213155ee39b95eaaae3452c8808aa8aaaf554484e9556aa931904af8553b88aa25bc296802708654f3e34a8215279d540601f80430a7d53de374958ea44f489c05151d9a22a1e1c38c91d89ef3) (q (ReplayFast.packedGroup 6 0x17fc9914b09857e07b41f48181191a06f40dc8d0918ce337c5848e3b0b5a5122291c1331a960f1441a85230582319c6b580d31aa607b413682bf078a3b9c1b1926d21f9354e3d69496906b352c41a8d531ad609346cd8dd7019a0bca6cdcde11a96354c6b5824d026600e401686b31bbe351c6cd87d1018203240628d0918ce06c40f24d9b824a466c6844d539bc209b40998d4b007200b435a8d531bbe5adc1288ddb02521f446cd86b91bad366e06580c71a12319c6c0c1b1215935fe06581d2932709341288d6b1326377a6b3c5110bde17c428e85251bb622c46ea4b0b8302069463380d305b253c466f818310a7429c6844231846203744298343197204c464681dc90a72c2c4c98ddf0e82214a646c1b3036237142918c669617264c1a786e50dba2d1ca11877290a7508c6ed4231869e1b9436e884f04620d0c65c88530876351c6a98ddf2d521dc435b96551bae10fc6ea485390a63782584c0c318ce06f416c8077018202da429cc8d1a120d3c4278231067e37146488d31063e1bcc36e8337024e526c12780390bda17bc5528b0916160b6463380c322c6214c1ae86b50c5e377a6a9cd470d6a377a6a3c43b2d76110c696d6551ba932361a7884f04620cfc6e2834319720374a28484f8de61b74afa949e84633244093824f1a6207ac18f8231102a213c1ab4c3f88765aa44a94bed856a500a5f3c07728792e7e03b90ec96975aa41798d6a93271ad46f048afa4163752318c24f068608c230dc3cb156d148e2f785f3057e0b241238d4a8793030c0648c5c86a7062c62a43359aa60a5e0c1818518a507b614b83c913c607b41e2861b0c620d4c5668523066a12c4a2e91bf0736199c35f84c70dca1b743b985410bda2fcc5f391cb11f61f2cb3b43c983da0f143188353159a186c19a8b4b0ce21bcc1708a5507922df48dc839086a718c430d81ed078a2b341a985238ce217bc852914905c10d4e19a861b0a462d2c0f686710bda199c2f785f313260cfc4578d2d1a86523c1a948af8c3622bc19a83be93270cd430d8523115e0a5c1df8d7e915f18c44b08acc8c632d2c0f683c50ce21bcc318461b969607b41e286710de6186c318c3c707a629545be89652b9e0e6230dcacd03da0f1433885ef0c36429417082f72d49186e14b86f30dba0cda19ac2970dca1bcc2f685f30dba0bb445789930be60bb42f6822503da2d2c45782970dca1b74a2e83530ede18b46948d39067e12c469241ed969607b456686310c360cd417b86dd052e57d437983370785278e2f785f312c70984121496192c601044b043f187e233f24b0c67107b6460c4b1463193c618c461f8961162118c619a89f713c619c48fb896314aa18c45cf838117c207840e68d471991258e37996b28c63258c3168d9b13c60cd41cd81ed052e1b942f686670dba2f9ca2e91cb0ee62f844fb88fb0a821afc2c787cb098e1784b3b83db0c61258e30d89e3066a0efc4b0c2970de61b7464683368c630a5c2f685ef1b02359c12e812b01922fb45f3896112c618c26cdc61b17e5354e653819718ad323633891f70de21bcc2f785f30be2429417182e107ce02bc0de81bb2639316e33386bc987f0c6430d833513c630fc6468c5b1a8f04fc37286f10de61b7452a89f7028641cc5eb4c8d987e04fc18c861b066a19c43798399077d316e1ed83be987f0c6419a85ed0be630fc626c2b5044930fe18c861b066a0a5c646892d17430e041df4b9f8ce20b842588dce94df09e43a549e383da2b323f2c7e505dd186e457861b05da0a5c37286f30bda17cc36e8993a8ba1dbc99e8336917306f407a461b8be60bb42f682250c360d4c697461b8c36199c36e879d115f1eeca2e461b8be60bb42f68225066a07b4333879b0c360e04566835313ee0f6c6668a55028643e45eb461b866a0bb41dd44b18bde17cc208c26504850cd60f6841109620cd46cd43539622584c5f34335852e35fc30d86710de60cd41cb95cf06a63404a3289f686a71bcc3388397052e35fc30d95cf03c10cd614b86f30dba0cd41a947c3901607421a9c353162118c631891b486a70a5c2f783531a864294a3e4353852e35fc1aa8353063217b42f98343196a22bc3e1806b04465292457c319052e35fc37285ed0bde17cc2f886dd01d6529466b946d044636ec03786151b4a10d421b9655021e42043b98a6f187e051c5cf47c3822206040dc81b3037a335c6808c63018652dc3ee880b23be074230dc03f0082264a258c4b10c351b4e36983ad073e2e82369ca250742278a30dc52305da2c4454883a913ed148e5888bf3075a27da258c2970de61b7419a4489995a331430a8cba87e3514c67c41ed8bde17cc15f824703da0f949ce8d4683db0afc33886f309620e641f483f10bde17cc1238489199e27dc2918cf901ba06d462d807503da570c0f3452382d6320a258c5ef0be60afc12389650912573c1f48d4687e30afc2f7939d096107b62f78bed0e5a1a844b089630bda2f9c2f982bf048e333c6a383e90302313414b8d3f05da56cc8be8bf3162223e447b88fd0e020c140f68353117a21241a692ab0c3603a429183f10f8512c62f78bed0e5a1a84a2e85ed17ce17cc15f82471a8e0fa46a983810736313414b86e50dba22bc25882ed2b6645f45f98b1111f223dc3808305117a21241a692ab239a186c291862d1796) (ReplayFast.packedGroup 6 0x21462c6858f17f508c660f8a0b0b1e308a105c09505da167200ac015192107963ee880b03b102f62f785f12201005637280151b0a049c0f280bd041635ac42982311a1251c4064817900f2377477a8dd70bae22bc6e287b3032a07b40ec92b3101e445442880eb06ae0d0465c48af83ca02f41188d0902ee36841058d6b019200546c29471024e22bc46280e301d632e40c78d672ad922be1058d6b0462342406480151b0a079405e9471024e06040dc81d91972202c0728d670fea5422118c20b1ad608c46e280d70ce217bc2f981e700d604c41218cb91a960b848d8423181ae082c6b580151b0a049c2f785f303c206040d781b3036a337c65c8c6701ce359c08287fb03ce1f8c03582431312352a111c1af03c1082e00a8d850bde17cc105823112c6352a105c1e5017a3424a3881770d2236820f2c0151b0a096412a8d6b109e34c205ec1e51bae00546c28127041632e4072885301ee1fbc111881d0179214e00a8d850bda17cc4c9422381ca00dc6eb80151b0a049c01685ef0be21fa43f787f522c610ec4a9843f1baa10dc2888107068612c46a5420b802a3614093803f04461fbc1058d31063e2cac07b8cdf01c639d2105c1e51bae214c10580151b0a049c4578c6704461fbc01f85f30be222e418c80f701c6039c015807919bd22e600a884f1ad600d46c28127005a17b42f9833b044a352c1499380915f088c3f7803f002a361409385ed0be622e469894af19be039c07b8319063a22ba45cc2230fde00fc00a8d85165652bc66f4853802a361406080cd018e032c6b58c671a1208c403b81b11a960b5c05b422383ca375c40e8223017b033406380bd1ad6319c6a5883984c20b5c8954223805a07946eb820b002a361409391630072352c00a8d850bda088c19d8d31063e2442111c6f30bde1b748528336841710ec225843f1a5a376a0f2c0151b0a049c01686f30bde1b74429809919be039c0f28319066e03dc42787e90fde1fc46b587dd107221541058c67006a03148b1843b06ba1cfc8528d4b13120b0c65c8b4b1a8e377a105c0d50132337c07380151b0a049c0f2831901ee1fc442a86f30dba0cdc42985ef274642946a5829f0686371465c81bd041651ec684420b8132337c07380151b0a079418c86f30dba0cdc09380f70fd62034427822283cb026466f80e7002a361409388b901ee1fac406820b1a120794111cd6b019206240e8420b8de21b741059337093a1432105c2231a62026466f80e7002a361409388b901ee1fc442a87ef103a214c2f7829304164c3c6a589c5161612c46ef4b0b802a3614093862f06b9088e06f809919be039c00a8d85024e22e407b87f110aa17b42f9884f04460cec6b5806b1a96431c1a1833f19724ef46e248b9802a36142f685f31171264e18c88b9863e0c7469888af989a3682429c25d04b2377c35b8d6a81331bc436e8ef50a19005636e86f10a1a005477a8098906b0b64a7841e58d72378200ac0152336026200acd0919be0054057c7eb2719026600a8819005a1bc437985f30be202649be8d4b007202f40578d6b049a08b4684812503ca371441a82bf0586319c01e8853019e01dc01588b9016d214e0578d6b26fa352c0168039002a206405e824d045a3424092809903ca371441a82c318ce0afc06794f0906b02648da45238f360f020f2c24d00720b048da40af815e319c136801510324df46a580bd0072026401685ed0be63d7406c8d310496079415886910602337c15f807526f2342409281850faa1f8405041e58be617b47ae8d3104da4df46a5801510321fac37986dd1b420ce41908865052650f403c8cdf01ce05c407b811d11a632e2057c0150fd600f40f28d31015e34240928077222a038c5cf8da1064205dc07b41e58bda17cc7ae40af81a609b400a881926fa352c05e80991a6207ac12581e506024c2c6e29045005a06b40d880af19be32e4073811d068a4caa0f2cd4b1a62092c0f5813704da0a4c8c38204817b375c2f685f3019a031c6b58c67173e3d745f38da11a620a4c4324099887620d200ad37d0fee00b46a580390a4632e408e8993115e1f4400a88531bad005600a8d4b0a4632e408e8993005a00e43fb88af0fa2030407281e5057e03043fb887908be114c2308ddb1baa377ca6b851f0c2a060404c8425017a319a00acd4b0a4632e408e8993005a00e43fb88af0fa2030442980151bad214e37985ed0be6033406380cb1ad6319c684826d1eba2e7c09b90b4802b1fdc29188af1972352c411887903ca117c22984611bb637546ef851f2736185400a842283cb352c2918cb9023a264c01680390fee22bc3e880e50dca1bcc37585ef0dba07946ed944b241637549ad94d7068a06046e28b0b1ad6032442941e59a96148c65c811d132600b401c87f7115e1f446b3813b01ca047446a810703020d146e28b0b03ca35aa457ccb90bde17c421d8835115e32346ef84431baa10d421b84b90a22319c0d288d4991b09c43b595ec915f10ec37286f30dd617bc36e8ddb0882512c45748358bda17bc6468dd68a47148c41a4b09826600fc03841e58192079468445238a4637140998d4b007200b42f685ef057e2c246b5824d0586319c0de8111003e02dc03480c101a203546848dd7024a1f44646c44b12a6376c3b5950a9613148c6e287df04da234c18c8b0904da)))) (q (q (ReplayFast.packedGroup 6 0x43cc228909f0952105c288848118990ef66f6803b03be00549238bfd1bf6032ca4a812d0fae327c01683bc815f00549238bfd0fae077c2f685f1180e32440578e051bf6525406584a1193e105c01684511bda00ec1dec9350fa20ef43f58993271a33ba057c015248e32440ef8c0717fa1f5c2f685f1015e36346c48c870bbe032c250802d082e11446c3803b126a1f4428f87eb19624e344c98cd2815f00549238bfd12b6324437286dd0ee6077c60387d7124e491c00a8bfd03be31bc6f98c99019627e466087d1015e52b2637d247002a2ff40ef81cb0e822f742ef9485094227e4a95946b295a0c245fdc0e70761256e3338bfb123d249e00a92470dca1b743b9803512b6249c6374cc1a48e077c00a87d100b61fac44e8fed19324e3465cc9f919cd324633885ed0cce17bc2f982491922096c12e825704a235746948d3f044257d4a474c91849217bc2f98d8f049e090c6ab4c8d83be00549238bfd290d319eb428b94932309c48b34779830a1de2486c90d19d605ac64d490d82de05e463d490b9bee05e464a4635806617b431a862f0c66242c02d4635806617b42f78991121a18d402d4c4d889613348c68546982f061408d4c0f807600e46a64c07825a04ac6c64be7849244ac433430981960c224b1cc51192632543bcc4ad0ef1247e016802f1901234633784bd27fd0ef670294b31bd9082e06881e683bf005446881de840b03a470141df83be082c00a8c57040a1ad448f89890779247e3b39692877b00540ef820b18ae081422e83bd172a1d944b143bd99fa33ec12c8d11019a31f4093802d0be2117401e85f304ca09ac67c8cf5217e00e41de8d1500ee00ac07180fb0fde1fc48b194cf21a60d0cb2a8ca6877b15044b14205931231f43338205024e04a467e8d150c1e1afa102c03d0be217cc03b802b01c6033c63e8d111a3a247c67a82570de21bcc36e8be7019a33ec41c8cf903d6301c15f82d915d252bc66488df181e0ef407b87e90fde205440e939b040a343414984512caa506497743bd98fa33d418c8321217e3404136813305620db43dd83bc981f05ccaae8d1895d3341467a883919f207ac0718077019e31f437886710de61b7465380f5068a1a449c98d0106720e443f488170642219407b83a315d1301e41c8cf9007a17c42f980770056033c63e8cf50de21bcc36e93ff016e54ac2508d19180e329c07a869129e2340419c8d05064205f41a289b8980f19bc2f7810f2bc92f9ea958d1d123e33d412b802f1a22113460387d10fd600f42f885f300ee00ac0718c7d0942491c07d90bf0c1e2f9a603c6f10bda17c436e803b006e343465384512caa5a6248fc6671312247c5fdc84f0d7d247e134891f248e249e250952a923f00f422d813b2c5d077e1058d21002a1b9436e81df124e245422e891e924f005437881df124d25062f985f1007a01dc4a0802a83bf035c09c85f30be231d401e80770056077c4a0c6f10de606c40d680f4924f2ff4703491f92321dc409b894100ba079a48cc6672d521b0248ac6670d75082e00a820b123200545fd89269227245448f832512252fee00a8bfd17f5301608e842e95a712a42d6961e923317bc25490f309663432105c015041624646868989170125fe33784c092330054468c0d7181e2d2a105c20b002a301c60b8919131219bc20c8097097e19c42f788d11b8e2f9c4f1897f1a9e0ba41648ad291a319bc04b84bf0bde17cc5f388d112fe280a5f3c6670d7d26d608e93f4900b15842928804923317b42f8845d082e106404b866f131212fc2508be7123253ac1378265136a35bc1618d4e936b17b42f8845d082e19bc33884bf094224645f389b5180a53aa60fc0df214d305e4c48d10981f17b42f884a126e6105a603c20b180d302e37885ed0be21b74af88416980f19bc20c8097098e12fc4f34c0584ca0b8a4a9c0d72c11082e00a8953041633246028d1902e631f25c0c097170130164c48d11018e00d42f685f109fa128468a896318fa105c7c381291a3a00b40b880691a02025414982b5056233ec7a4918e9803017c0f34b818cde17bc5c04bfb81be2d2a5f3c139248d2e0626090f28417254c06b820b1697478c923420b8de61b7437286f120e6005406b84a10415249e2f784a921e6249a4a9c097002a19bc2f7895300f225b426090f3124e1b944c986f10bde0054337809700f225b426090f30a7e27e406b833d05da2e045858139169607b4aea87b296971e9400a86f10cde15cc5a54b818cde025c26086f10ae61b944b48c051816162464d8df71986069446a8a570ff606bcae787e30f66372c5c091af079e07b25a5c1ed0dca1bc42f790f30a7e46844cbc99723392c2e58585190a3a32ea585cde90a4a33024a9c097002a1b9433786f10bde26242608d1121e612bc686895309fa3454a4485350a32301a4fcc5ed0be201e4250928f2ab9254e2f790f31312344433786f10ae634642e78952932700fc4c949538dca1bc44a9896b0a7e264e0758e74931317b42f884592cd9258e37885ed0be21b7422e969892a71b942f785f3180e467460b8c0f0b6e07b452d87b3294e06bc568824716a608bc67c4927895e12cc6f248c588aa595229dc6e50de200fc021853a91730d1449348af807a4ae2419c2c51065161e4fc88af0b06161c60048af93f227d2429c49d266d) (q (ReplayFast.packedGroup 6 0x2beaf4810280671fec43e841e802b032406583c91ade01dc00a90dd1ae5005606483c9015e032c6b78015031e00ca057c179190900ce00a803d00ee445407185d103aa202c3fa94770a22149405e8d6c802b3214657899319a205ac0c48015271a1fac40681d4802b1744a518d72800b00544c4803303be001427e80af052e00ca057c5d71bed00ce00a89890cce00cc35f8005002a02bc3b59692815f0bcc0ef80af024a00b40198015000a13f422d85ed0cce17bc36087652662194c030824904ca0bc48798c0f03b61fb43ea8353087e242c6c48f291a690d4e0578015000a13f40ef8deb1a66361c0bc8f2883b70bcc0ef80af024a005400284fd18161204407888b06a6134c21f8deb02f2076a1a9c2f303be02bc0928015000a13f448581da85e700cc0ef80cb019235ba178c1df015e04940198015000a13f4605848109520bc4407888b0996242c6b780c903b50bc633784bd0fda005400284fd0cde077c057812508b617bc84f96550a22130403b911501c603e4a2f87f92a12077a057c033002a001427e8c0b0902116c0ef85ef1936321406480af21e659542548c790ba2063c08f84d5192a076444b84ca815f077c00a800509fa302c649835305e602bc4c98c79023e01e42408033190a032464a843f1936177426988911026223c41d81d90302062c62880cf016e500c15f829305e10bce00a800509fa302c24081df006632140648c9306a6325421f8c9b0bba134c4488813111e20ec0ea81db00aa047c1798c79057e264c63d818511a231421a9c98900290a5e2e881de806700cc0ef85d703be00544c48033121a0012019c0330d2200544c483bd000a13f4605848103be0a5c0658df7192a338c9c687f310d215842c9429780661a4400a8989077a001427e8c0b0902077c14b8c9518f60d4c628818506d21f9c3ee88911016074c02b84cd170212b4649436983be061400a85ef182e38ec1b48c9286a717cc2f68f5d002a001414b8c81131232540198691123e0ef427e8c0b0902116c0ef86f10de600f403b88390c1e44546418c8701ea00e4125812b2caa324c21f9396852f00cc34880d9002a26241de800508b6077c33786f10de60a5c01e8077222a038c07a94bb2caa060425e80b8852f00cc34880d90be617b47ae801513120ef4002845b03be0d4c8bf8297083a10bc65285f30bda3d7400a800501b2116c8bf80330d2224b44c48ce30de61b7419b866f0bde04d4b2a8071097e09bc1308ccf19c233bc2568b12885f039c0c294ba883b077c0928015000a116c62f8c5518d6316462982552caa31a401d843f17f50a5e0ef80ff052d0d4e0ef8125007e010c20e842f052f0394a5d829706a510be00a800509fa302c24081df1976314c652843f0ef100ce06c85f30bda3d7400a8989077a001422d81df0cde1bcc36e83390c6a218c307917f061200fc02184bf006610742178cbb18a632ac65a84ad064224ba217c1df024a1f5c053441d83be0c2400a800509fa37dc6358cbd031653ca019c66f008612fc0208033007e077c1848125002a001436e86f3067213f42f79665124e34d46d58c6b197a0c840c5842f126610744974927802a001427e81df0bba10fc69b8cc31aaa092c4da486383be218c2eb892692b710fc8b1492783be005400288631312243627e8e7c90cf110c8b14863802a18d41de81df024a17cc2f68f5d28fa03f43f5880d0fe2215406c898910c6014406583091b1201dc41c81d506ae353c0c0833f016e0b646e348638c6a0ef40ef81250be617b47ae947d01fa1f5e3f595348c6b005400285f30bda3d7448f80d913120ef427e845b03be326c64a85dd019618d401f81352caa45fc0388c93190e092401d843f025646a231ac1df002a00144c48c95019613f464d85dd0be617b47ae8c81077a31e431a947d190e278c12a8c830686424a31ac1df023e00540028989192a13f464d85dd01b20ef4605848108b6183c8bf8c510086062c649843f12c50ef600a800509fa077c0578691077a326c0bd8c8a877b005400284fd03be05e40bb8db4815f005400284fd121a077a002c0150bda17c4923800508ba249a002c005077a02ba2a6c0d310690ef61de85ed0be63d749be8d3c877b4df44334005800a32640ef8863015e256c2a68015248e2ff46f980cb0fae2fec65c4005991a491c00a8bfd0fae02bc4ad85f10bda001424083bd0c6a105c03680690a9a077c09689f92a56023c00f8073133200b45fd87d5126a338462a87e10a22147ca778ca50302044a4cccc9318f631442568c17130b1f9c44884d08c6b15340ef812d002a2ff46488c95005a24d21dec01517fa077ca958308800b00549238bfd03be301c923801517fa1f5c1de895b000a18d46498bfd0956325231ad247002a2ff43eb80af12b615340ef812d005a016c448893509a632422a6d37d181d00160ef812d002a2ff42f6899918de3244266888b11221fb46de854d0c6a0014649802d271a016c670803528de52bc634400590d64d8c00284210c5e2612648c01517fa14646f24bfb82d62fea637c01517fa077c603c0c1061201dcaae4999825a151c4498877180e032c06483091bca35bc21288391331301e2a38899189a53046f2495b802a491c2f685f108a2249e2508416877b077c0968015248e2ff42f685ef0be237eca4a80cb077a) (ReplayFast.packedGroup 6 0x2e427080810c39302e2548ad32c3e16845344c0983060412217c0c3085d301e98289bc801f1f8c43e80a3001e107a5fec127063e0d5a438c253058221c25cfc3ed087a10125c0c4450062032c09587d09697064c0e94b1392da43742834ae9897202e2559d1ff28592aa62738735234929be3c4830d283529ae05a83db2485299e39d84310c562aa423c823d226e481c087853e94731d443ae934893f31c2c28449e3914a212439183552d3a0d1c31695ca936b26d4625858d144926d62c585911431266639a870b2b312626011802702d1258e06a9354927705dc8de49338dd21bd4a809675005524be09986430e320d8a469c8d326461c64321492d837248e2493c71927e5247e0918104921b0ed4848490b9c7a3d441618f5891eb038458d917f0edd2346344864924e922be094851d034a151c49d88d4912f031c25680a4912314b44b78027086d223e1a08d7691171c3c8b9907490d30f7c3d64865878e4b5a431c62d2b9920d63ce869907750b3613e82cc90471c149654817845e1caa409c71921211fc618393108fcf1a2c38387e68fdb15bc0b447e78f761e7a3ebc3cf04fa4752362c3a50d891de608a81c6877b1a2c1de464d8e6619043b646358e024862308c4e927f5183e28584e90b39121e1aa83050645075e0eb90808407080c24345938f76476a2bcc5450e421d1a280c19b1c4513367a583211ec5122636c86e70a19107639c8c2687e31a1453743c98dfa19321dec7bb0c210da6020803d0cee0ba21a9c5f727de4f6a19ac4512d4d090605d80230042020404190e1048210d2184c153062a5612179c19d296d0a7e968823e840f2b340f5c3d1156d077e3c18789077d02661519266802f077c00a8017194e030437286dd26f2079c0f091e300da01ac5ca8c6712821dc435a809883bf005c06080050bda17cc66281df197a031c0668c53195e01dc41c8f5d195a4a8c65541df802a005c653800507fe1bc436e81eb1dea127497b82ed0b3a077c28541eb802a005c65380c11695077e8fa951282930a7c0024017802e030400283ff0de21b7405ed1e30a15027615883c28133435c62e80c71add005e00a86f10de602640ef80150132332407486f10de603d400b40458b1230ca00bc0151992030400283ff0bda17cc0a48c57066a031403a8cfb1eba1adc67a91ad13c6005c02180bd08a6512c0e0917f07e228e200bc005002a34341f68d1d008a01440188cf912e607ac00b87c11102208ca6e809d046502660028015040e0264688429f87fe5ac2103c015009e014406085ed0be6031c0668c5719f605247ae883515d102661ff809883bf34440638c5701ea05262f985f1115d03de9df8004802b0054065804f018200141ff85ed0bde17cc36e8f5d02920c245cf8d35007a01dc41c8dab222a353c07181df0bee37ec103835319c60bcc17880f7192a371c3f88321030e215447a829f1b124e2ca4343538be617b47ae8d35192a21941498fea85e70524184803d052f01dc11bd1150de21bcc07a42078196052400285f3002a17b47ae8d3503be17dc6fd83091072353c0f5803d00ee44540718b9f009e030437286710de6205c40e87ef01ee32f411b8dc705b21ad4a7880bb0f560e5c39740f781ee36aa0efc0cb0be600542f68f5d029234d418488391a9e07ac01e8077222a038c5cf8dab009e077c6e38207102e20743f78237197a03de4c991df192a0c8407b4237809e014406083452725081e0f58051040e0a4ca1e41df802a0524184803d00ee445406086f10de60b6417894f101e907560f5805300a220a440f88a7046a531c1aa86388067013c02980328293005406181490d7231d20a4c1490dba3bd400283ff28f1052601e8077222a005441c86b70be617b47ae804501821b9437985ef03aa077c8b780bb057e0b6446f823705e6052414b94a71a4a34cc69781ed0c2a2ddc1e58b448293038c002866f0de217bc6528cab195a32ec24490dd03d60fb49cd8b770af2052441142f38bde17c42804297800a08dc2fb80770182077c05d801522de00f488a88390dca1bc437985ed0bde1b740879073294e02f40f682f3052e320c1a98c92852f01dc8b786e5018202eca5381ed0de61b743789073000a17dc0c0803d222a038c41c85ed0bde0a5c1908b9f1a8636941a9cc090c2a30e2179d0ed23bd0a5e02780510bda03dc3f487ef10022074a638209199e0034604814c846f005435b823683bf005435b81df046f1ae470941df8be600542f68f5d00ee075425484b9018208dc0c481de846f20e400286e50ce21bcc2f78ccf199a329467094dd03d60bc430a887f0f660e6466d8b77105207b41e7939a83bf17cc00a85ed1eba1adc03b81d5095212e437986dd0dca1bc4839883900a2030400283ff0ce217bc14b82f10f660e640ef81ed016e0afc17996450bee5b0ca6e8d2f0c2a21fc5bb8829079608da179c5ed14ce168c53542f1837a0b6405b4297800a17b42f78cab091243742fb8e0b1871077e05a8015095212e437986dd0dca1bc483986710f660e640f681df0d7237ba0efc03d00ee44540718015107217cc2f68f5d008a077c35c8d5883bf00141f685ef0c2a53745bb8879029234bc1e783cb1565052600280310bda17bc0f585f70f82052461c4033806604120edc3ed083d075603b803d222a1bc437980ff01e9))) (q (ReplayFast.packedGroup 6 0x304047849509421274046869b0686032c0648015276e06040dd8df720023cac7da82df048e4ffc3e9823f219a3e5c13282a9097a18348058fef085a17dc0b6831b0056249c4e14df7854643bca6f8f231fae4ffc07484a909763f6c29283ed00650d5e08e8341111e54fc1ab4de1a54e00aa652c315194931d6207802a94cf30bc4de400b8586002a510c1890a01283e2598c74828f276c4cf814713d51406507819f0a01283e71881a51da5274e5198b07039a26f24e8c2c5068a002a4dbc43f095631d24d6ce59095a401a489c9cd1bc2244c57387bb0f6e37da489c9ed122637ec34587e7064e47a487c89a393d2167c4f549138dd237846fd891318ee288a489c6e10d161e7c1cd8de1061a0c0c3d2891313a20a6c39489ad17ba09e49c893110d3a1a8c4db85b1144228142d489a314ce283a4e8c9d30b4643e44e84dfb8f761edc6fd89cc9c0b168c505457f93ca15fc4f54a2393b20a6c5114dfb9bc237de14d89f29be7036ca344def881600aa6f6c2bf07c537ae4e683c7136537a608a81be9bc30c344ed4ddf9f1e05cc75146098f72182247fc73311fd377689e86e52259220e09b80df1105376e4f2858b13d9375e8fe931a8d8b09e43624dd5a13641bc18583cb26890cae38c832a9b9f1a1497c4dcba56244e26e3c7b715cd371601e91809b6b139c84a81f90ded36ae0f8821e9b4b112c102409b895a026c9d88420905701fc04282e48c0f181c41594909b43128499a4d9b81b61164aa64c21825a30826c6c607271e139c37b4d8985ae48326c3c1ef0082117430390df055e447ca884d8581ca54226b7cfad20420c7c7634c379efa3b1c0b58f3e972f07dc1214a9f878e276254dc127025639fa506ca0d0b6a285254bca9b0b4616a454b4a9b953e167c54d45138a26142a5c8c3071add2c7e5c8859f172d29069a48b1e934330dc4d0967f148130de61b89df02862e4a61bc141028e2852532ca5f14ca29b461685b7186d35ce0fc8291003e0c5a6b7c305166535b6020826500e135ae2eb8ece8c8704cc3214d6783e60892592d3490dee2c7e92c81689633531419a8aa8962f2c642d185a9162d2c6658f85b516312c765938b250b3e2c72532cd672c5a29926b3c5bd2c9535861ea89b294d31cd40b34a6396a60f2c60d4a5f94be16c42d585a51849297e52f8a690b3e298a52fc5a90b46297a6acc5d70baa418255dcabb173a2da41e38ae49577356455d83d5166535661e783cb1561355e3948346981b16bc2d58c0c9aab295c52e8a6d0b4e298a52bd3950b6216b42d48a56932f46844cb4ad3804e00a418b4a5995a6168c2d88a589823545ca8d8168932f265c6088c369aa70b748fc86789a9f1c0c1d08d968fe30e7c3f84d4d861e08826a5c1f90cf1351e2778cb09a871c641da96309a7f11ec83d48bb87fe001230bc06506c5145639088bb114a4b4c30b85150e850e4e18a8153072534f635096269a6f0d5439187469a6b08fc13182650edd34ce19a850a9a63165c9af4d2f84d609c419b44bf89b60bec05684bf0d8134b62d485a31845349696a85089a3315445ee4295852a0c6c53a4aa380ee0364047940305461292474c8e907960f545514d1581b60a9c386d5050e1930761a081d9183a329a30dc397274a1bcc18a92c4832f43f430d8aaa815f19ac24a95052abd0046074819702990036016812501921f1a005c24d00221f84050800b001a02ba686c0e90a3a3022684c4af014934161ef87b08a2f11dc8428ef50a2d33e60e1872f038133ae13383328ebf114c25c875e91ff1c1c32088ff283a57ac8d3876d08be04ec47a46d58daa0dd2673c5ff17b9338e0a2858918cd33863c1868b0cf1337e0a28a0899b7136c8cb4cd1aa0a0242667c7110a15333630f90a48eff1dfc9f44cc5a27e0ff2661c13f2869330632486ba997b192460c4cbb842e4f8a65cc07902c130d613483628d2b1a5414183b32b66087483f95a28007002c00180c7253e028a469c1330366234a428c58710a230d241bc7890f0e059217ac121106e0bd223fc08708fd32d638090fa99631e14b1e48df8dde0c5418982832589152614487892b220ba4170807f01061abc46f86f30a9132be08681c699571bc437386ed0dbe599a653c1210205256e01d895a915f112c457435384ae0d4a652c6f529ed1a5e01786968c271dfc79945678e06159a217c0850c250f660b5842e83d70f640f54c9b8e0658aa428c58310a12b4e3d28ad289af11b426b47cf878e1f3a629c0e718a52ba606a8ae883b710f40ed490d8e322432448c45511210bc606982f099330f7ca5f44f189e259d264ac719250917e638c85f886671c6419943398e320ce2649c7192681152e221854a90971cb44254c918e3255ca646c73b281d3216381937a99071bfc96c4c818062492263dc46304de249263cd4e50bae35145a5495b8196256a63ac1a5023a0394292800f290522be2e988ae98df31bc7bf81a91c9131be0ca81931cdd31ae6358a550b5e2ef2635c5b10b5a2912603cc07075e0eb453a4c67874e480242bc857242d2a0e1d38a8298bf139c2a889f8897f19ac25f4945864a251262ec591242d3166021803f09de3582309c28d0c25315e17b94028a93537c2a44c5581d6502c91f4c5382e246f2628c3c107860e1419bc719066d30e60b58b2a982f01dcaaf461da3f2) (q (ReplayFast.packedGroup 6 0x2a944458afe8763049c1d84ea79cfe0c7418d8ea697f704945fd4e7f9f3e3adc19090169b5b452413382ab24a61bda4cac995268636b26a8cd511cfe048474b4ecf886e12f2740c38b0ded395e72b901d1e0e0d0c7e74e579cae3bf419f8eee9caf0d041a28fbe9c870d041a28f508f8701d43e14e218be247120ccc1991e292c760678077163a4c92019c52501d200ca704c1931c41381e2608e01898611d421b44cf8192133a6fed3c3246137e619f8ede984b30942674df583123b5265fc125197d379e07394ba9bb30df437b4c25819a30926d6c5f30ded362e12a825d1f3517de01785f7089245726c2c04104c201c2266c4cd063a0c7c7a64d79885a4e126b2c199111d35460938125023a3b8268fcd7b1af21bda68bc4450809261e01e89869a2701040384d0f9aca0f8a402c19b1009342e107833699ef44fc28680f51bdd32fe095811f1d0132a61f081c691cf00f4b1744cf91ce133c72b4c9784ce09b419b4483a226120a63fc5dd201916ee5dd85bb17a916165d38585179918fe22e83f3066a18fc21a4a9b82422a6a1aec25906b930ee3c2897d2a950d7609393a106b930960628e429847126ca484c13808611440384b8b84d20ce25c0c73b214922ee38c8b8f11764ee25b0c12503a12b5e0208ad6966f03940834b1fa4a210cc1fcc3f90a192c76a5380ba95b304cca964ad7921e00ac0f783388f87028c3ee87c294174af419b48678076219a382c1b9228519a63f58b808c1b1dcc2ad85510229101e0cb8acc82cf1e0c3c486730f0a1e1c0b38e010c1a344c68b85cf1a36167427e848118fe342c2228669195204740728a0b15ae168c2d288d50fee1fac43780f901f6101c58e86d30e0a46245328b1f1862452c0a283070cfa2b6413e86cc95af282c0b3860d1a26173c68d8d170f0e1e0c63f86691952039408e84fd1a1611142ce84811c021e143398789166e16c446a87f70fd621bc07c80fb080e2c748c48a6518462e2c8a583ad0cfa1f5c56b4b1d8f0a1e0c58e4b378f0e1e143c18c25163b15443de4a0b8c1a059c3c387831a2619cc68b8e010f0a1e2428885a90b3e23bc8c48b1f188213041d38077192e340a334c1670c1a344c2e78d1b1a2e1e1c3c184fd1a16167433986691c021e143c486db14162c7428885a90b3e46245328b1f188212f426084d7074e35c403b8e071a061d94a1990b71a3e30ec2fb8cf6963b282c0b3860d1a26173c68d8d170f0e1e0c27e8d0b0b3a12043c286730f122c742d185a129ce343c2969189163e13040a292e319952c760b3860d1a26345c3c387850ce62c74612852d097a343c2558c12963b059c3068d130b9e346c68b87870f0613f4685859d09021e1433987890b5a539c687852d231229945c584c1229606f456b83cf1a0d282e0b3860d1a26345c3c387850ce623bc58e8a17141616b429684bd13fd2c763c2878702ce18344778d131a2e19cc2d185a114124914509460d8f0e1e143c18b1d024a17542eb8b611bea167427e84811bb21834672816b01ce4e349cf87e91bce1fd44778d85197e14b450585a3142523be2d4859f142d18362eb8b610baa37d43c3878309fa37642ce8481163a059c700878902ca01e40c08169004a038c0758cbf11de362c59b860d02ee36b464bd0ed18d9183601b8125005a4e7c05382011bce1fbc306834322c6354422493ed1bf923be3c2878311dd2c762eb8c96962f2c5c58e4df18aba14446f1c8d525e6029a6b8c4550a5a337e09a855c96c3175c2e88df8966f096412e8d710d6a37f20b3d373166e059c5b08cdf0f0e1e1437686730cd21b6c3c187bd0d7e19044cb84bd1b93427c2854cdf8f0a1b8c33986db0f061ef435a8773119e00f4260918896c32cdc3c387850ce62d844cb416782ce2cdc3c387850ce6174c4cb8e0916c31304105c13904152cde0b387870f062d8466f8b370b3a120428885d31c1214b427e8df11bc612aca734cdf957243c43c187850f7a2ae437686e32a0219a435f80d7278d31b63c286690f061ef43b286be9713508c35f4b618dda1b8c5a8d3650a712cde2e78e1095731bb43718131027214e2557c5a52231059e6368b510362059c6368b51035a33940d881b51b921e1c3c2867322962abc55c8b3716c205144ec4b378f0a0f1c5664ab9955e32fc3c387850dda1e2459b8b1f068a0d041bd8d51252a362a557c7870f12168c5578b3107aa2ae2557c3cb079e2aba5a8cc6d0f0e19cc3c484c11e4606ac0d98ce51b923b3c5c485a316a20f2c5c14b898f0e1e143c48c1319be2e22794c5a10b5a2f5a791c6730982059e0b38ecf8b4216b43c2878717ad059e3c381670b462ec20b3c78523121b8c0b3945c98db1e1c3c286ed0dc619cc52f8f230a7232fc09c9543098231b452c81a51d9d3c8e098811101d63394aa187870f0a19cc2608c6d14b2067c767cc0b14b9380670085d71a4539f66648cfd18fa436c680831d02e226f268bc5d31a2d39d6256811b2762076a728ce511fc6094c7d04e5184aa09647cc42519ca2094412d824d1f8509467288fb104a23f92728c24f04ba09647dc4e1383de43ba705d36d173d381e09a81ce8c1b030404783430682030c06580c9093a18347e78ff91cd237ee16b8df784c208fa306c0c1011e12741a180c3019603246fb860d1cae43bc7284df79ae243bc6a8460d807a) (ReplayFast.packedGroup 6 0x49262c792a4a48b1a0c92a5243ab8e12f2905c1c707020702900d1d30eca1df6346877c996b336c33591d08c2732d433e861311f147f61af8070a3f70084b3551d5866e0f0a531d4a117c128d65318b84946328d4a408a309bb3077c6ec83bea38b56b42e785d11f110b461688678955f2abcade51bf833e3902843c31f1f392b465048ad09ca7421c16082c51ca50d5e7f38ef71d620d5c7ff409b887e026a8dec2712add101e0cb96b9080d31e603a8c78a3730fb421e84229c13111434b49339a9624ca0fbc1f71a69288643b84228a032884280818f1c1144ae466859c9f27500c16581c89c5f06040f04e2d91aa003c3fd425184ae0974128833b1f25341e08f81d0981303a46044c0b998e130a52ece2d199606846834a199c5e44aa50bc0eb25e1285650b8a190b7a285250bc5a50b62285a52ccc0b2c3e296452e48df8de6237a5a5c0c3169531e60658c7887931c7c1e44e279c4e56fa8c7d295231d444e0a99112944304fc5104c0d8b6230323f6c0870fd9145e28b908091ff1a2c47f4d09818e3422686c12d1a19302608f8c0897fb09545fe424b84964cb28dac11d274d2cde08e8b369b1709646c5447588ea430a303c26b0c0d02be33980ae99c317bc6704c55836e3152465d58f119513c623a84f0a2370e2c88d51b1804a57f247ac45f11e946be39d960c9c731c64b1b4e2d8312065466e4a0d993a283468d4aaf831e064c71645d98312064c71c43cd898643f426080430bb1081eb0f8a59155d07ae10381eb079a2df2752d5051d4946b60e3959301d600aa8d4d403055253a28d3cbe1176616e45e651a58192032c804457f8afe27b28d0c5d113d946764aa8b34a3370b143f2c0c50fca02928c9cfff1dee0d047f350c78f060edc86350fd898625fc29350c7a1fa05a2794c52f038d39263c492c695ab1e2456a4adda18e0f9256ac3852b9e1bda567cf292325282650485ad0b462b3a504cadd0b422b524ffce49233628242d189fea33716842d68a16a32f27dc4f385ad13d9464e4508bbc9c93286450085b91429002e7b08e49018a002a008c075002135fe2ee8d7ea1c301e416583b702d13a96752808ca16f34b46204fc38cee07ec89b4f3b9d9205cc7a04e99aa1e0fcc2444e918e2a4f2260ac2b5216e019c1104a99982a2a64afb8c429c0b4c948ee952b280611b49664d6387fe001416e84a2916717c42f7866f1165284e6b181d8941b05e40b58cec91df283450c88ef1425283650688ef1c0933de74c8f3b19ee3a840b68e9099ef33dc0ba8e869e773a6487081771f853a6679d8e9919ee3b0a79dd0e11eea05ac79d518f8fa6091c1878332a31b546418b81f90579461e7529596a307353411350b3804207d48595181a30206240c78edaa3033c740cd8ee89dbb3b7478f819b1dd5417606a923e9dbb062476e4e779cee41728bec70b0edd45e62ce916f89d215ea717c193031e38ba8aece8b1ec1452e7cb836a9eaf0f041df82b5066d05ee7ab817b1d453d5e0bc8f569e1f031c0668e589cf33c3c73c514987de4cd2895ceeb034a39226a9cd531ab520d641a8711077d20d641a83bea23304e48bc4e77896639da76ec18f1db944569dd81c09fbf0e8c1d38a8e9e1f3c3c7ef834320593abe9488f7686370c6c75750fb921e0ce20bdc17b1d893d5e0be8f7680173d8472490fb1dd6002c7ab511382ae4406189802aa1fb0bb49a450fb9eda3bac1a18f56a1c305f467b81731e29377e8708ddf1da205bc74950ef811208dc75250e983ea08fa77fc16b02ee3cf2752c69b055219e2612c11d024e3bfa190cc2520250c6e1908ead06363a92870cddf02d605e47a34ddf9bbe3c7a14bc03d052e4eda7a4c6e5094a3d22612cfbb0c2a401a267c4cf184939e68068fdf205a3c3c73c80c50242002a86bc3450686408a869cf0d1de60cfc77f4fcb849e3f2a863c99b062e07e417150bf8bba2cd22c3c5850b0d42d6031805f0ab9429e37480f49f5f0ac4ad04ed5a252404a766cfaf1daa3b32849cbfb1d6142463238070a0f70e541e04e8b9d6205ac7974cf782f205ec0b78e8a87070e0c147828d19ed4186aa8911c9f5b04847d6501580f202425cbd0a5172e0cda805c2712d6d400614780ba9bdf27ac2c089ec9a9b353486d4cc5a23e37bc662460d8e16436c188860c9bc350dc1c98de09fdf0a3c0154d4d9a9a0cc27f6c38107813f863c293492ba60f7c0b14fdb8502555a7ebc28103c53f0e0b88f1c9cfb1bcc8ef8e7c9f7f243c86d4fbda6c20af4260827f29e13ee6390871f17893ed69b084c086433abc190831d1f253ec686d83310de60ae27d6c34300153e9618783369f43267c7cfca3b074e294a7cdca3b039a2dca7cbc06f26fd14164f9850513793e56133898690a30e7c1d68b7a84570224045822a8b0f161c4f5458590a2163c2c24f8789d2554490f95689ea341acb4585769e9b0a8c15986789d7f3afc0b58f389aa30f7c0e34cbf997e354215bc2a5056d3d2e22d84169ddf05ac7774f4989461222799c0792a0d31d6a9681c6842348941088c749e571c549cc4eaf9f2a3f8418f8eae9e473be480a83451f790ae615c94c29dfb04948b24cc5998a00aa74ac7652acd13362668e951d2e0c6c74c4eef96c23a9e874938c9cff3a9c73f8ebf063e3e9276fc1352a593b5618f902a9d6f2bd45758b0f161a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50d43858787277e445406982d901753a563dd92629a2b41840ad813f003a487c2ad85590afa13f48db895717be2dcc5ec928517fe1c045618abb241d31b637886e52745083603c90c7059500769b2801d13061c2c2ad8787286a45bc90f866f27424b5c0e093bb0e9e1d4cb47401d93da15642ad9365003a1eec3f39263041a19446368cb5278e30441c0959298db2f045f08b1f8b7e2eca106c68b0f761af2045c3e5038d007600e8b1f01160834abf408b81162c7e4c193ef0d1e00742b192b3163e487468a92d4963f4acc90f815b003a158c09f857d09fa15bc8db950d17be2f645318ac316e62ffcb44420da3a6265a00ec01d041a500cabf860da426265a106c01d0117487cabf401d8e9e156c74a87690e1615649f7860d27e631b40a981572a7a1c2c64a8f330efa4f9c0458b1f003a01c41068cc49e674d6ca958c1b9836265a636c14900f23ccc0b4850d269225b463653f38ab63a549f9859c8c1b487c2ad8e950c1a48749ad95c68c1b1d3c95988e102aa056c3c393ef0ab63a543b4855926ca15bca8693f50c1a0cc41f2821911ce071a9fac68f23194fce3be8996a7df260c385855902b60efc65e93ef1f0d2cb60ad898282f705ec596904ca56707b49599440a7df0efc2ac807905520aec9f7859d26a605a40458f5700363f7a9f7c78702aa16542b794a90cf14fa606c93bca7c73ddc77f8ec4a7b731d40e253c9851a0c4c0fd53bfab2613a49d187872776070a9ded21f266a023c03e916ea74f1da43b58c7328461b0a9d1c6f3288241ca9d0d2d51d2a571a7d6c0c51f59067612c819ca73f19ac35d539d816a2aea9cdc67309814e6638c90db1fcb1ba43b74e6f9ffe3c3473790231f5a3f52498c9310d81195e2cb86569f471c443cf4d8b957640fa172d32705c909466c582511f46094c7f243f99162427c1fc53978f0e19ac23895a4a72b3c540cd8ee29da73f5c78b81a71da549f671f819f1e29314e016927d18a54e4e12782591f754e3e38c966684a3096c128531d87e652428c1c269043d3e365e48b6f07422c0a7c4c5ed0e2a4d226accf8d1ab23e227c6cd591f193806135918283e307c4af94833a74a0e24147931c833b01d40ce88329837380460d90d89c03130486c86411c0107ae0f5819714a94e0626a953928b13a0e22e8d6c8247048c0948e82a6ff2ba40119474a6f712740b384a48ec31d843aa86f6a64f19b435f4f898ba63e227ebc19b03423b923e1c1850f850046008941729f135163c384771fae540a668d3271796169c5de4ca781b23d346684c2d8682329a60dc457098529b652b8c2d14da170460d4c039a8a38ea5ffc67d17fd2dfe5bf8c03064a2d329b6c703060e1b3299bc2b91f1f036c99b926726b92e1e36d86e30ee5195e32b8576965b05ec7c781771da12bf61cf8b868da71b4c57e83a716594d8e3ac874d0ded4d6e06d9334a6ab4d542ea85cd1ef94d5682b85d11ef54d16a82943ca68345dc14881f906654c2622c845307f94be633c950522ed43a613190e8a48f19b41714d159a2a4d822b2d2470ac94b6e03c94b49f171c9c3948b569a5b34b47c548f38b5257e22b2c56511e547f6617930914e942de1e589cc98634be4618506997be27b47edc3ad160d085610a88d0952b1e1c23b8fdb2a05297e14390c0940326ac34286c50d462fd42c88a0093572a542c889aa91e723cc52f906197822f842df93cb17653dd690f8ba691e7297c7ba906902ba056c85b878718623e2c47992db24753f7e1b091fc951f301c4fa8a8f07522c3a7bad0b720c23dd453fd3411fbe29fc1d78b7aa683276c4d483a513e94cb61b0835f09bd417e85281f105ce0a427c5cf8b0baa175c82f4f8b9f16174c7c2532ba78e1db226fc4df09ba01c2994c06d26514b8e13392bca0c3297c971906902b641840af815d005650dc347921d08e2106c86283e8a5c742dc7ba92e314be555c1408f8322aa4c9e2d685a9175d4c16140802aa5c7297c90e92db88ee31aa8abc25b22c52eae2c7858d175542de52f92f90f7a13a44fc4f838f0e455a696c5cd0ba2173c7c14c319f1e17548324b178f7a413254bcbdf15120ebc4f64a5f930642dc7ba92db1a5a30c44cb8a5f0f1223bc1d683af162e2a5cad982830d1e054cad1821325891f0e06187c2a5b734b43c48997288e560a85bd2c720934b6c9714d2d93064124618cd2d1862167c85b52f98b9a17447c652e397aa160c4fa5049930641245be85a316e1412696d92e31eeb41242ea8f74a5c70e9c4fb83a712094b6e2c7858113d54b1e96389eca5b34b2c5ee4fef97be2dcc1d08b0697373fbc5cd52d781aa449296ac66b0d810f3639c871907994b4eac1859ca5972d0414d8b729a170c3c68552c7979a16245ef52b9855248f42478678973b44dc66d4b69973a0a6c5b452b1aa5601e48d65291867659f485250fda8ba2dc459f832517a5310e9ae86c094275a0c0648a129733310c5cc832516c53fbe9488c4a86b30d6487e4045a3960112349c6932b1103d607a92e91fde0e6248cc66712321aea30ec0d50c394aaea6a923b8d5a19e2620d23b1a6d30f6231845f0d7d2d7e61e8b5f18814a9e231845f0d854a8e59d835516014a7e1aa87cea5230c945b3528f8cde5104466528585f20bec038527584fa338a92cc2fd05fe01c2929cf7f0bae4152925c3df0f5d) (q (ReplayFast.packedGroup 6 0x2f7413986fb0ef62dcc5ed8bc1176616fc5a0921f0bce1a7c1f0830b174e0ddc83a8bd911f2104cae082f7151115a60ff913d0ad207fc67386fb0f66529c1e286cb96e62f3493a8ac28ad307fc139801d1932529c67387b30ad21b2c38c84e9286a06ec6e4958c8d971bec2dfcb7317b62ecc561921f0bce39345d3456984e6418461e427397be07fc39b913d04e5103618289e284e707fc2ff8bdd0df6418413985bf0d9607fc2ff8bdd0e6e418413985bf0f660f14a5388f116e6426c44f840d028a162436a85688d971e3c3c8907523961a142c48a9c8b7f1cdc9e183c50e321becabd84e91a7e42e48b7921d060604fc2be879111e2426c1ba8b7284e707fc39b90610bfe2f7437d85bf0f66529c1e282730f22161c92d80448b7f1bec0ff8737294e4f0c1e282730f1e1e44342857d2796487490f91c117fe26ac3e9863d1e5509ce47b88f1213609cc36585bf15f51b2e5c889e284e72ccc1398ab0881b2b6c3878b5886d31ba43b841ff93da07fc5f04215842a46dc206802a83ff07fc4ac815b286a2c7c5e0430992c20c241ed836922a1195e0ad86568cbb056c3c4896106120f6ca868369a5d20da232ac15b29fa1bc48fa436988fa11ec1b4802a8c3f056ca1594268c2b412c28e8f048b7f09cc55341ff96e616fc0ff89188b7f07fc5ee8325168107fe0ff868b0f7643e44c14515917a4aea139c70f11ba2bc20ffcb7303fe262c6258c2b003a2e6c5b38bdd0796369c30a85150b7e3114899890310b259c4550827f04e650d49598f828a2b13a45cd8bdd0e162d9c62583cb131600747f78515188a44cc4818859253604fca1a82728c2b2d9c1858c4b0e4e2b8c830931083ff07fc5f045bf9e42552411e8b4c8a2b1e1c79095490c821ccc11e87731c422cb44c6843288271a7c38a868911f223dc45e85150e5618b411492152c9e1afc173841321110dde37d91cb0c5e145447b41ff86ee30a40ff83c5074e16fc5ee83250df62d5c5b2921f0d3a49145bf45bf98520f141d38ae10d961c0432c964d11e21e4c2df8a9927ce161a2dfc3a7078a30a436586592c9a23c43c985910afa487c9e585be86ef07fc1e283a7003a3e2c30a8bdd064a1bec5ab921f16fe1a0c83a925511e21974351909b06ee330c5a946159f160f141d3870b0ca907fe56f87191f160e9c0ff8a630c2a2f7439e87bd0df62d5c6e98dd1240613a48ba461594c607fc56f8a73074e2b843808615153232f49f383c10b3a161c81d46159f160e9c57086cb0cb2187c65e88d10c9246dc9f383c1214a427c81e8fc7108a40d450086150f262d946ea88f08c3f1c045ec41ff95be1c647c58a73074e00742f78a6316c62f743de86fb16ae374c81f920309d20f0418192bf03fe187c37b4b638e323e2c1d386559e42190439982290ee60d3c5a0830b0caa355a5a6c71909d22cb4928850a965b2114216868695bf3e2c1d38a6315be365cb0e920295c3365c5a04adf8e062c1a539c3a71f162aec5968a7317ba0c9455887d71b9e1a0c33e8a7d16fe41fc5cc4a73874e2da45a68ab115c2365c34e87012cde2b7c65e8a72969b0e9c3eb93110d0619f41858b4d27ce2d8a5b4cf210fa6234456187d7262219f49814b2d965a0c1c1858af0965b4c449018703154d2a7654e8bf920fe30ca48ccb6917b916fe5fb85bf17e91a1e84e91f4803b00744f644a787be1d0a00ec01d094e1c4448c83ef2c76166c3c28b2d18ed11a65d3814508d21a1a61ecb73160e2d045ed929f15852cb637294688d0f2d045448ba717b62b0c18586872c8d1d0e3db87b0894f246400e83ef1f2e4d947a88b2d0e860f7c86684a7072a19b4144828f172602ec61e8cdf037d433648c874307be3d447dec2832c691d0e5968f5126ca1d0c1e093f325a633da3a1c919003a3d443c293651f7a1d0c1f790cd08aa117c86a88b328d1433685a8f970aba04d40e080b12a5608dc3ad84d505460a9c7f8907d0ca51d0e48c8fbd0a8200745ee906117822cb47a8878526ca493c2ae813503821a3ca9590cd09aa0a8c9d58ff10c5a1d0a7decb2d27e53496a34868f05623a9495c92d4894f1ecc0e186d90dce04d46b8855d21aa167469244a3812a02347c784a509461a3403e84a68e871c845ef86fb0e8623943e4804525d93d4648c801d1ea20f7c1f787b305961e141418f4926693d4648c801d07de3e5c5968717277e0f84a708f511f7a0b2a7a8c98907de22c47a893f397822f342d98bb29f7b1a3c4c487170f0a17bc9308737270a57344be8fe12a6e1acc35a871919260efc7de53bf803a3e5c76f8919165a262438b83ef26ca4f0c12188b105964afcb118f51a1aa4cd2596c01d07de4ef248cc9ed13062cb400e93651232195c3de93e3277e418248ccb2d20d63ebc596801d20d60fbca1a91250f0e3d443de92a7123251a27a8c5971ea11b1e3638e4ca7df1beca0892ec97270a24b434b2d965a007496c4b8d891a48ea5abcb8d064a2d5c5ac4b8d971a16d45c953bfa0d256cc54b4b578b6a2d5a9d1d1df1a014e8617b957c98531c9c3928c28a5af2dcc1d18a88a41f1ba49dd5115876e4bea830cbdf1e670e9c5b9401d8bfe00744c14d159fd6036499a916924b11f6e1df83c1061e084c19b401d803a4d9474a87db1a2a27b23edd21f0ab2156ca1a916f0cd63ccc3a787530fb53cce8b7847d0cde) (ReplayFast.packedGroup 6 0x33dca0184950571185e03386168e872d3c2d08b548e4b29cc54c87bd23a5197613f937a8a430174600430982b60c221cac597069320d43d042f9803a0be41a48baf072a19743db868b21f2148232ec2f919a115e6034808e881b1edc8ed4349881a0d22209c7bb11fd0d260ff82f908260d2402283948827167c5d84395872a2c0c0ff85a705f22c041cac2f9072a2ebc0ff84130a4316845df4413872a2f2417c81ff08262f1c1d6858f25da23dc4528703069232641df8b3d06ca34dc1aa921f0ba6175480b8f63094f4ca48cc44138bfe0d221cac395081b169c0ff439585f22eec17c81ff0692492447b88a50e0617fc5dc92a30af10de61ed828902b619741ca434985f233440ff42f983fe0be41a48b03176e227a1a4c3790e4a0be41a48bc7081a2afc3db9370881b2cf420684a716dd10361aa839f0e1e0f1c3e7885b081a2f121a4c3790e4a0be4209874306f20be437f81ff0a8a1c843928365078a2edc366830506aa34dc47288e3108e0d243db8d951b22148446c46cd8b3e2cfa2c1d57b0f0a11dc33c82850502078c6bc909c882707fc5db87d687530f7c89e86e92c150be60ff82f90752104c58143a98afa4f2c1d4441386f207fc39282f913560f0c5478b0d161e2bac53a858325da1c8437d88450d0a2bd4373830b04f2104c366969b160926ae3c28b0d161e2bac39086fb108a1b944d58af5074e0c2c976841311e22c1484d84770e1e543455249ab9932227e2cf8b04908b2bac89e94a715ea2a943f8c3a70e1e45cc97642f985f223222c1c37903fe326489e8a91113e1b94422859c85f31c941bc81ff05f20efc4288583178e2f2459e8b6f0b1e4a941aa88f711e22104452909b19365a7438781fd0c5a2afc79583e12a4d160e17c8851077e1c941bc81ff0f0a1fc4548889f0b3a11b48a690d50b064f0c3d9909f0db21b9c3728f4d05721df493c84570ca63e5ca0c458395220f142cf8582913f0d9480c859f11851fc690f8477077e1e14a1a92db0d1e336cad246c78dfe34da17cc3790e4a0d940ff878507be326489e8ddd05064f0c54886e90dca167417c92772a060e6c3638bc717922cf455f8bc506aa22dc1178bc31f82443412246c795221f5c2a2859f0dfe2f5459f8c410d8d1f5e2cf8bd28e4b17fc1bc458396e22f546428ac08753163c2c18b2286f307fc1d4837928ba1c944d54379976e0de232acc2f23fa2bd21bcc47719b613143c38379075207fc1e18a8f0f7a227c6e0921f286a04fc50091e3035618543eb8bca86f30de40ff8a95176e0de41d481ff0f7a19548e982f7153216a45e387f116052a668b48283225a573c158967a8cab0ea40ff87bd23de0de43478655152216747078e112b4919563c384770caa50d4262813f288216a43eb47f18e3a1fc21d4c3a906f207fc90f8a958b5226aa548c58f0b062f52539c68d22d21e24141912d2b9e186c158920101ed0ea61bc81ff0e4a0ea24f1c68919810ea61d489ab8b462efa392c1ff0b520de21eac3d5167d191eabf92f70c8d18464288af5074e2c3a1d4c78708ee13142d489ab0e0e1a2c3dd87e7160631b433c88ff178a1c9430884770f0e0ea4a8687f196de1fc455f49ab8b5211dc2628787286a04fc0ad94410faf2f245818ba316de3e343818683060e1f5c3668abf04f2543454246118776056ca1243a98506056c9fd83b70dea0e5a1bcc379135607fa1bcc1ff0c222edc5488b11075225941e18bf30daa163c5be92ad060e09e4478909b19860de2308c1ff0c222f2c5db95f88c2318444f14a6ba10e3f9a531ce651e0640647f98fad1f91131601e8043098928067bb85d726b6411a4f1c1ff179657e45be8b11060e25945f9915503da1e1c23b8f83152a54341428acd1a8a04fcb24886111fa495c2ca8bac8f271e4c5f9461183fe18444d5d5f91795260e4c18fe29317262c4d5817902de3a224d5d5d11d71262e7898f6b02e63a5a4c1cf5902f23ab24b0ceb502f23d924acd3690dc2582a48cd13b0d7523760d884c09193500c90984e28eff179c350877e91872c1459f835517a5227e32a83c30da90be61ed9587221229ac1e182f920e248ba422d213225a500a3c9c3ad16211cae38587728e4f1c0c58646d582b64484a1446c7a5da4a94590464781260254a01801f00ca37a22dfc7190b7d08e639986470472189a32fc6e70a1508ee11d86472b3d16fe7ef87708ad304cc9dd44e58e020e9c2c886c688d330645ba441391e2227c47b877b09ca162432f4377875a0e9c57b4273875a0e9c57c41ff93da00760ff801d094e00740ff87b70d16210c3d5926126e22f7436c879f073601145b987b7187a2f348ed8dc708d101163db9262803b2f7c0ff85690dd200741cd906107be49dc54b401d978200742b486d90dce07fc3988bdd0df60ddc64c8413008a23c444f88f911ee09cc64c83df0ef62d045e68bdb09ca179c6418b0724da2a2434285bf1586453c8a6813f2b4e2e9a2dfc5e7117a09dc35091cd2a521dfc3168bd9242a2e9a209c1ff06ee32649f9437783fe15a43988bdd0df61b9c36c8273003a0ddc3bd8b4116e62f345ed8bc1008a0c2c9ab40458f2215f42c3922900890dde0ff85690e622f7437d86e706ee420c2be879111e2426c37391f5027e11dc372878516e62d0446488c3158609d49b8923b2bb50dde0ff85690e62))) (q (ReplayFast.packedGroup 6 0x1b2c958810f019e1d6cb118b0126ba1044364424380f21e0c0dd83810e2e0eec567885105da1cecb4882430822019c7f8884726692b461b2898b1186517455285a311922f7488b92ca8b9f17442e78f669413139c28648e989260fd2369caf70d1602bc8364693ac7e42140c08e510d2634b46638a7511d21b4a349c693157635ba474c5d720a63b3447446d39ebe391c8cd8f7c8b732b445048adb0b722b92139c6d31fde168c1394b398dbe4a2a596d24d1fe11c3606d870c964714e436f86f525852c7ea25935d1be52bde057800905f21e5e62f87bc86b304340f3427384e62d7a057c3590b2e0d6417c80af0ade2bdc262928f02b21e1c3cb87350e1629a42a88db5036e19e491d90ca95ef0d642cb8af695f351742d68aa695ef02bc1ac815502b60be43cb873518b24a3c4d58af911c11e5e00487bc86b302bc58f82f916461e6c3cb835915ed2c965ee9467160d29062d192d886b3139c34587831dea55fca4c952b21b20bb47da84c3263a333c1ac852b11be2902332c5d7005a1992591cb1f0b3923b6277853711da14e257cc99b1e4123b639d88ec95ef002442246f98bbe3dba057cb1f00120be4057879b03be0efca4c859d0f7a2be4273928f22424d8a057cb1f2932002417c8b2516461b5457b88cd251e420423d9361015e1be4a3f920525212c8e5928b1f0b3a1e0c3dd8b23164f39c49b980d7172a51a2591cb1f0b3a1eec1b282f90f2e1e0c59286a90d6654aca4c8009165a043c73e95a52bf607145939361164655d45ce81f30a612c8e58f859d0f760d940048b22965b2c7cb4a4b27a59a43441f24b2585f22c94466847d21ba571a592cb1f05f22be43c18b2526ca557c97b80f727e12c9617c8b1f15f21eec1b2868b0f0654ac0048e7d26020d9486c8b2396462a945504b2386ca2a94264c4c902ee56d257ccaf90b392c8653487bc963f12842cd82f9001253143de431b85820c6a58ec8cd251e4e5a58acfc71fd20b0c7314b0185ce4afca0143778da63fbc2d6837695fb437424e807d225529ce5398f7295f749343e990b295f323349de80db2b8d2bde9fe8bb495e74ccc29b4af18e7610d2577c7892c292806889917091d323a457785ad15e50dde1bb8afd14012bae40881d894c70aa415d867893f700ac90389fa897714dc021931a816310ac05884bb0502298a36fc6d90dbe14e2571c4af1c7508ae88f822a95c33ff473690211e163eb47e94aa5954a230a1b1c10d06c52b7e78b81731d35149e2958526959f1e6486383ba94eb29d473b4aa5954e16e4a2e4aa3821e4cfc2948ad52bad29d625584af1ce51b2e0e381c5021e575a11bc2370d95298e9039095214e00aa499cb6d17720a6c59d46458c8a567a2abd1070fa515562ab855500e121464c4871707ca46b2422cacf234d1d167b78f3702d63af2322c64521211be69ff934c873f2c1c1cf8b728d973afc7b8469397ba2c9c578832515f513366fc8ee089933a240b68e9686370b1472742479ace07cc3494237846e05b40bb8e8e846f3c640b88e9c80130be43c287392c0a58443db85ff0f660efc1b28611001213bcac7928f046e449caab8151269619ac33b847d027e06bc0dc81bb0e8a14fc22a86cb2c8651a485193cf05fe1f4c7c386f91d6e17fc3d983c515be2ac4183837510c223f462e8bdf15961634845423785f21edc0048247046e0be4b0296110bfe1844004921f1d6d091eac7928f0e721ecc3c2908108ee06e40dd815502b2130420e86ad09fe13f4499423785f21edc004958f251e13bcb088611077e17fc39c87b32c0a1e1411b824703720554a76841d08aa13fc6a38e21133610d431386a915c1091e17c921f0e72563c9478365119a2a8453a866b08fa043c9f4809321ba46346a38aa7156213fc123946717b9091e2648f730baa3dc211bc2f92b1e4a3c0d780af1199002611b82f92c2218442ff87390f66581418d82f909ce0d941df8181099a33dc0dc81bb0e2e53b429c837b2426091c21485530b0a3f24aeb86cb1cca3c0c68a8fad001113360c08e71036a06cc909853906f61614a11824514c50c6e17c84e70e721ecc1e28365077e58143c2831b0372262438b94ed0a72115421a81492bae2c947c486f92872133457a8b05154a49d458746cba0323d8c0bc8eb2899b21442668a9120323ea476144cd8d962f7a18dc3bf063633da11bc2f90bfe1ce42be8237161e2114586431b85f21ce42738ae30f6508de17c873909ce54042ce85ff06ca58441df87b30f0a06044288aeb242611b426a81b5037606f40588aa1197e08dc4648aa3099a0a4c15c831b1cfe175c5094aeb8d1a0be427396112c0a1ce43c28aeb03722624a76853908aa13fc570843495d70be439c85ff06ca58445758a75154206f424e88c315be2a9c0a28e35095e3ce2575c2f90e72139c571c1b316a124ce4998d4695c317bc4be93490cfe46bc3f68d4a95bf2de41aa8b2e95632ea41aa8b38954f4a8c5dc4aa19e623acc0b58f62953b38740b58e34952b439437086f51c951d1639c8539083a1d1253acb1d038129ce2ea85d31ee128061bb8b14935753148798aa891ff3b0418f8fa691c714dc8f2853908ae4f4246cd1b525e635da44fc4e90a11216ea1d8e548133036404c84a4908f123c8c3483586ca3d8a3ebc5090922142a3d0c3bf07860f7c7de44cd899a) (q (ReplayFast.packedGroup 6 0x24005809d021a43c4269924b085241a40ef82ee89a7184417c800923d210a600580090aae4f8c7bb817b164a3bd43cb439da39246d21b1cb2503bf51740ce85a302b6230a0cbc0cb0801027617c800923d2002c04e839d0a42002ca118e7101ba0be40cb8b9306c610a20cbc00b073a0be400491530c22406c0ef81af207e065c17b833c873b00240058557013a0be400491530a22060406c84d30c222a3c25a82b3055a0e74ad1815b15322a92269c17b1d8a3ddc9f18f0511aa4cd46d08ef50ff612048208797208e223422280cb09a5155e17780a30d22406a1cccebd1e6e05cc81d4251873209440ba817d1d2512d6141926687333cf4762817320990dde5f78b0f06aa2d221b1c1af02ae50dc1c886e909750bbe7b681771d750836173840680170be4005800923d1077e17c819d964a51742d185ad11864204553400b80120be48a9800b03be0efc1e18283033a1484738820d035606bc0d6815b2b9e143c1778cb50e92090ca8184b50a6d0bbe5528fe720460d8c730420d833a4dcc738852100160f0c1df828305f208341cc86e90dea4d9489194ea841b06749b9800b077e002417c81b3041a13bc9fe93fb0a7a23b4a8992d4841b002c1df819d05f20f0c0ef800922a608343928b2727a50836005819d26e60be41e181df0012454c5528d9301ae34920cec00b07861a3c1df828305f2077c0049153033a2e840ad95932b9e211465a820d24265692106cc432a55067600583c30d1e0be40048ddf15fa1b02051d1ed1ed9002e00580a3067a002c05181ad035e0be400491530a1e596c8e9819d0c22065c81f419d8a1e54f40ad85570b71028e17c8009001614440c0820d151e370c80d8dc11fee3cf40ce81b3036a3c14733812101d2031403a81050ff61f8c05184af1f1e411a106c68f05f200248a9800b0a42139c4238dc32036067410682830daa186c552419d80120be40ce81b12a564d941bb420d80120be48a9800b09ce211c7fb901b04b23cf41498511030206cc0da8f051cce048407480c5020a1ff441d80d726ca0bbc9de8539057e08349bb484785f2184414192fb26ca0e5c0d9965e833b406c7fb8f3d1cce067481f400b80120be48a9800b108e2324abf921f1089211e0048a8f27c5002e17c800922a61a3c42386112a66002c93b95930c3e237c422400b85f2184400491530f2641a40c083db0fa605ec42881b903763bd465f800a90a30be4834800909922bf42d192d5119a230a423c29300120be48a981811eee406c7fb812b142617442eb8b17208e3bd49f1433f867e3c8c78083431f8d1e6677f81711e3d1e5e6b581770bae411a36fd0590ba641522fbc16d1d2510d620a87150a150dde27386df283109467688f4702e24132106c20d0fa6167483e848105f200240248afd09422bec7da825106ee399c7fb8f051d8a3eac820904f018a04742fb4273886a4032106c009030209cc106472b90a6377a369ceb11ec205e480846cb994633cc0b58d228d933c24735901f1fa23eb47fd45b98b721a4e7298fff1f760b2472c400b8016175c73c466580ca4ef22e7c68b1f4510d68038e59200a39d47974363858a16e21abc66d0d81090e86586c0841b406c7338f051f9a3eb47fb40af86ae29ac758400985f20024057820d04da0d8c1b287bb1641083605782431fd60ac410686af20da0be4004820d0f2d104612e8fca841b090c05782f900121ad47f586af041a0d663c182ed0161090e057841101ba0be41ac82f9015e090c20894231671104617c824302a202bc0048cf713163ebc158958307861eec552424385f202bc12180dd284639c4290937300e2043435c86af1572104429b442997264f7c5914411816217c42f7894112fe10d2121c0af00120be41ce803f021a10440e28243280654ac92c842921a9104600480af0d5e1ad417c84110f1202c473e879b041902c606c80b0882302bc35786b500120be41f282f7077650f473e820d0f0654121ced08f0386070412194032a562a641f24197832e517219fcf2306820cfc776424398ae4ffa106c7bd0e6a154439540b181325692057c0af05f22bdc0589663224e11f4aaf820d05f202bc0588af702a2449c23e963f210a598c27787bb06ca0024b21952b011e4d6c149850f00d21b241ce87111f0e0e6c15a863d0d26090c4b085cf1575090e57c8c3d17b9083605882f9015e05440aa91270cee58fc57b966300120f140d781bb03720f9456e82e323ee08a4aab823d03de1eec1b28cbf027e11f43379551210a13bcb21808f26b64d8403486c907361e6421a862d0cc61c6c10682430b9e4b62121d45d154e235c3518b77221e240c42c837517b64a6c183858d15d908361b28e51041a260c75c8e5f1ed640ac3329024841b29d455340b195ee1a2c057800905f2090c06b937326ca079c08686df0a6e1e8c05881ad2cb643841069213004e2bc2058c68b01ae079c08693650dbe1e8c29b85210f761e0c20881c91f26250415480b1163e4ffc580950d29a61b22208c68b01ae079c08693650dbe1e8c29b9373036a104488b837f1192556c011807d19c210d2208c7bb0d161e0c1dd83e505da0aa4b48950d163e1b24ad2846f270d090e57b87bb015e002417c86d30f322b44121959308220eeca01920b15464502208c0790f060bb486383b705521cec38b89892bae) (ReplayFast.packedGroup 6 0x17bc00b8feb10a6500c5728c3f05de51f44e189c5138e2444317801485df2b9433886f3072e07b4136947314ce0f6200bc1df0bda17cc7ae82950de60ce42be82ed0a7651f445981df0bda17cc7ae82950de60ce4176835d044a0bdc29d947d17ce17bc338890103da00141ff8c3f052600c457282ef188e40c44c989d31536120400b8af11a3a33d41a987d0852b077c06c85ed0be63d740f686e50de6199c1588853044a1aec3cd87bd07860f0419b92c91dcd08960f696ad01ed077e0ef82950cce12c411282ed085112c60ef82950ce2199c15e88530d7d077e0ef879b0cce0a54214c6bf06bb036c334429583da17b42f7829504d6194c23180f6852b0a541ae86e50de219c437986670dba0af4a8e88c920e62b942148c7713fd10a633886f306ba54741cb8667057a0254a0183390afa07b400283ff0bc61bac2f685ef0dba18fc231938b172a51f413289a51392270c4e089bb137e0b8c1d2861313610d760f6968c852b0a542f685f315f10a560ef879b0de60d74576833703da1b940ef879b0f7a1ecc3598b0f0cde1bc437986eb0dba2a2c5d083bf15ee41cc3d092c90b3a03dc8ee84b121de25fca4988c50ede10a467e8cd317f6321a0efc66714ae077c35e86670dba07b437286f10ce21bccb5595ed21b609ac15e8d3b1a3e370414a8d9283bf077c62d4669893a4ef42ce41df94ae077c176885283bf295c0f695ed04d61bcc697806b2d561b943d583bf1a42580c6c980f713a62c1c0ef9566802b36ec68e8d8f1a72327c67780150cd2095462948b383da17b42f789c9138e270c4e289b9116e0bdc4d848b181c2117c8bf484f83da22c2112c6f30bda17cc427822487b334046d883d891634dcc7388b94909f2c5c86d43d99a02322c66b83d918c517c6a4b83328a7707b41b2435da62a07b629d835d00ba478c0f643f1874a0fc229dc35d0a76010c01f88b312350d760f68afd01ee0d740f6866717110d7607b81ed0cce1d9463d86c083db0d740f685f11166213c580435d83da17cc2f7944304da03dc3b5813b0ed222cc37286dd122a038447a81cf0bde5a8c48e41ed86ba00141ff94c511661ee40f689e9107316a44f6435d98b617c407b86f30ed6436ca36835c8edf001421e84451bc917c60a485f101ee154422f85ef133917c64ca86f31072213c19b86e50dba17c43b780f70f3622cc1e185590ab6245c92c4669824a19a241cc6670be21afa334c12b190d17c607b89950eca19a42f8869101ee26543b2835d0cd3199c57d45f19166265407b8765143617bc2f88551116220e40028d211bfe34ec6508cf11b2609543348b2a9437265407b876506bb22cc39f86e50de21bcc36e8d1f1942364cb01835c932b17bc2f880f70aa222c43b58769132a22cc00283ff0bda4df4b5196971435245607b876b0ed2245241ccaff1072303a4cac00507fe1b9437886eb0bda1b74134832d13292c5e00283ff0cce17cc13492bc961f005468880cd19f52c06a3e86f321b626f248dcb0b12352bde57b8d2704a634a257fc03b006a31a257ecc7301ed295e33386c0916722cc9b280f6916705242f780f70aa222cc22f899da1ba1c7403b899c916703dc2a88a57001203dc37985ed0be622cc03c8aff15f922ce07b88b314ae1b9437886f30dba41cc5728afd132e1da489e87b51ead2bfe3b490db182a0cda57ecafd1229295e07b855101ee22cc57f8a570f7207b257fc0f7215e2bfc0f64afd81ee1d943b586f30cce2bf407b8765215e07b42a88aff9166295a57ec009066e2bee42786c095f30ad499e49698b5216b44b44af79a4e35721a9c81910de0d4a578c039006e32b2576c6f30bda17cc99e91d495cb4e8c8ef8cc902e231f256ec2b925f12b6e0758cb895a30ab49fb4acf81b61274a344ab1a62e3252552c68b27f12a8e031806117292a863e98fa5047d2a76143830095330f0483d830d2b0a40020a1c14302822dc2548ca51149615145234a6ba5e646d21b1d0d306820d8a520c68921bd284e344868d26a2516436149d18e32483a4c1d13f0a11258654892c68f2f07ac3cb49418276452a476c6ef01e2597246fc6892b11235e5198a5106aa28da3a4c78917261abc33c4725887e108492f84d083331c943a481991dc5216e7b283431ea521660108019003e0a149624145828a2922428c4530e39211e34795a501b6518a3cccfd521ae3c322fbd3e30f3217dc751483b953a38fa3cbcf7f1d9205ac7a04749831a061c76b47259ede3c040c18f368e3b127491e47078d864e24360465f88ee4ca232ac6d90cbd18fe07b84a48c3735a46328d831a923eb465b45b994d22664554845716110e566f0815700550c6e18d885a85f3139ca7681cf0a71002e38e93130e8d002617c800900160bbc534839513311326a62863f15510e560868e7a85df0d94005419d818a2742051c4c91541002e051800900160e548ed92f68147028c1ca800b0012476cabf40a3872a002417c91e90146492c17740a380120be40ce80a289a700b40188eca872b002c34c8009072a0edc7d14395872a134a2abc7350e0e479a1cac00b00120e52269c00905f2454c8f4945d148243f2214c8c3164a16845534363868a3f12177c3bb0caa4f8a04ecab115fd002e17c800923d20bbc00582f900120efc925809d021a43c41b1855685df0be400491e905f2)))) (q (q (ReplayFast.packedGroup 6 0x3b5480282ef1f3a00bc033806f00d643247dd8039202609248e99457202a322c9778f2f1cb238ec3f0886b10f61f54a6e863b023e04b4803873f1dee35c480742efa02611342248443201a40148038d9b07e60bba65ac1251d6132c67978eb11af605cc6209010995b3ac421d845f08b2114c8079005200e04a41f684b30a32107c43c87eb01f203ec653c3190011328e098949c994304c46c04c9f98ae3d82601c0c318062d2a64dc4611ad9324662981d290cf09744334c8b81864bbc72c4c87824a05ac63c41ab81d606ac93f4c83839e401a63ec9b72a2a3964240952a98db25e4aeb4c69838607049ff82dd1201318e631880c98cb032c061900d1b8a3962631c7eb014d316e1d089da98af1b4c8d090108da7072c3694c538302064c72c8d7b1235312e48d8e58988f35ec622c0db0936299a621d1dd23f226c49774a6180da35ec6208a612021310686e88530e3a2b8e347800494c338bc098857d1dee15042e6851d167207fc5304a599e1e2b8a103c20714b130fe2eb85d5205130f600489bc9877470c5524c33801227da5e7c68d08da474c4ca8b5528792b465e789f4953f036456843cf879e2a7a535c551110d040e074834502050be608882f889631bec1f840b1923a385204cc0b1013212c2411ca6b11a90eae1d58822985f00fc8f84c2b923a0462614c4e70e222a2a331c7350cc53076b0881fe982b00244f64b958f0243fa368c1af2b6502fe9378b95017d196632c8dd50da1303e39a870b09ce1bda600c6f521b52ffe0f89326902726c41f2478f8d0a1e3a112c28d044a08844094bfba7864a0421b4bf9850a4c1224cc4991c36067c74344998326062470c448b8932122c33c4bf78382070c1f080ba97eb1beca094bf386ae0b8a4ccc3b319291c1e95387068bc748b471342958bc60a52089c11313312f9e38c954e977b1a3c45945f1ab8657cc2f84bb5a26e430c0154bb18d4a01025d6c36921b52e769d089b123f2143a549c6850d062a4a5cdc72325c12e6639a92070bf12e560418678908f211cb204b919dea17da5c6c07f16512e2650c899e88ff15bc88e847e96d3572401141138b86044a4cccbcb0b822ef242cc0d524450e0e4cc91e904e20e0a002c00510b12b3e0028ace8e1b001438648ed800a23b2423c005108d274600289d096cf00145c64749800a1d2232ec0050cb92bbe0028aee8a4f00142934099800a0262058c0050161298e0028a628ad300142b44583800a160a251c00509452d960028ca696c700149bd4761800a1d825afc005271d297e0028a5e96b300149a24b57800a4d8a5aac0051e992d460028f8e969f001491d4b4d800a3e0a59dc005266d2cb6002942e95bb001456e4b27800a5962591c0051bb10b4600282d0964300149554b1f800a310a58bc00523512c3e0028ea496170014ad24b01800a354a57fc0052bf52bf600293ba95f700147f042b9800a0ae215bc005056d2be600295d295ef001461d432b800a0caa578c0051a1d2bb60028d8895cb00146c34ad7800a5972559c0051b19234e00288d2925f00144974a39800a28e2551c00515652a6e0029578916b001445a42af800a0aba30ec0050c392a2e0028cb094cf0014a344a57800a4b9a331c0050cc519fe002867e944300149624a1b800a44b24e4c0052189271e0029150938b00148d8497d800a25f24e1c0052c492706002961a937f00149da49bb800a43024d8c0052a19269600294fc933b0014906475b800a1d6a2fcc0050bf12656002950493270014a74497f800a537a4bdc00529e925e6002934892ef001499d432f800a0cba4bac005285914c6002853092e7001496f491d800a4ee248dc005276d2456002936e922300149e244a5800a1292480c00526b923d6002911a91d300146ad48e1800a2382462c005222122ce00290d08cf3001433c46f7800a1bda427c3a716f1190e00287890e1647a43218a68907735844e647a18cda1aea3b7c119022e007c03280b88de700143c287a91d010f561ea8ac08de3103c1104023804600a423d81e28dd71a2420b46078c0e0cda372d52b1075050e0a18145828a28ea049d57f01251b764f986c593b60a6c4e64395a86e0e5220dc68f083519c634486be822717145d74093aa56024c04a8501003e0194089466f94520ebc529466995ae5502333c0b90a01184e7228193031e38aa2f9c193107517be9ca8189031e3b5a14ac2951da6063c76c45ed84ca2e5a2f1c1951da516e62dc81a1032a06a471845b98b7246fc78b45b98312064c71b43d7933e0f5c4e6453b800a15b472443698dc20da2289ca53075a28ca258c2b32b4110a6a958501022e41dc08c43d9800a0ae4afd43838b7247a21aecdf716590d4e1d0936c85df4e0436142ed80ba2e72003c061000d077e08f81de854359e464842478dc2091a14ac1891fad01f603e88e883e30a840f84225870e0e0a108d5011bad07b618691d8800f08448854003800e000a0efc18d183905267f58cf681ef1b8c7a440418d0a1b1200bc70b0a25005651087c6800b052400a85210009005600281ed1546010c020803f0dca1bc42f685ef2a0242d4585897b12ea25dc4bc862f296225ca002c005002a508c07b4015800a005c33382ed10a6005200bc0050cce0d7400ac84f0d7d00160ef85ed0be63d7414a82250de60ce40f6800507fe) (q (ReplayFast.packedGroup 6 0x42c8068dc502763ac47f38051111e35dc7ff83431f760b7c05788d50a4a401a057c0d50ebe12e4346824080a3012477b8eb101ca3f9c04b8e5901aa00cc7b087f70fea1fac405893b1fee048402880af271a3cba057c049012e39640c081bb242202ba090c0491dee039404b8e5900663d840ef893f1ffe06ec797410b80663d840248ef7012e3964001818101963ac4072810b03763ffc0ef8fe70276048446a87fb111a033c63e8c828243012477b8eb100663d84065811f0a2200746318c908217012477b8eb101ca00cc7b080cb03024574a5d40499d62025c72c80331ec20124065900d00ee2c4c0198f61000604d463240498216025c72c81b71e5e00cc7b0816b0091042e0198f61012e39640db8ea71e5d025e0e5851100663d840858f2f18ae3ac40928097018606040908ef711aa1fd4405812b03a5048609081cb0a2200cc7b08c571d62025c06181810a5a13f48039005096610f4007881116c1073e3ab956e839707fc0858f2f00663d840958c56824300cc7b0900f025a025c2ea8b4b101e36f4090844b032104860198f6102163cbc0908c568323151c0a6c51103fd025e0858f2f00663d84369814d1dee06e47ff8097201e175400e851102421754096844b0a8e36f40c8409782163cbc0a68ef703723ffc01f80090e3200cc7b086d3012e3ac40bb8ef51fee40342eb84af003a14bc29487af18162b5451a414d80121c640198f610da6042c79780c3012e35ec07f814d1fce01e477a900d0396403c75881771fee0c9c90589b70bae19fc803852b0039072e0858f2f00663d843698ef5201a047c0c085df08960074288854711261fd408d414d82163cbc0a680090632060446c8eb0829b0d3c07f800900663d8436980031af60d0c8c98fbb1d622a840bb82db1fee1294abf8ae714c615bc2ce410b9d6200cc7b08125027e45743e180331ec23ac409f915d018606045b08033027e45740c080751d62039c4058801029a12a47b08c8709661584806900710a24042024c18116c100ce6518ef700060604024900f027200cc72c803d01a237140e78071201a401c22d8525200a042c44087ff023500ce024900f19463bdc00180330a4a0bba019c0970396012480781810066117c22d845504e500ce6518ef703963cbc024900f0272000c0c0803300e231cc060900d095e38ec3f087f90237235475840338396328c77b8f2f01d20604021805d200e12cc08d87fb00664de47f3411b8fc621f408d81db201a311c80241cb9d6206b472c81cb201a3c3c024900f19463bdc00189b705df401c021845527b9072e0d78fff035a3964024900f0272328c77b800301be117c68980711f760b9c16488b88093328c77b81cb1e5e06b472c80491d6222bc530900c8093072c0248f2e8397328c77b851d030204bc8068ca31dee03a448f87f70fd604fc9b98cb1014e3ac2097c51d0ba6369204ac1ef27d901260d78fff035a39646518ef70a3a15040018eb101ca22bc80680df195a01c46898c2f1f760b9c164892a8007019c03581e700923cbc04a8f6118ae0bbc758802d201e04bc0018249030217544aa81cb036e396406181d9101e20443ea8ff52972112c8099005201a0fcc24b864b27d5072e04a900f1ec217540e582ef069e464c5a041cb9d62025480780491e5e06bc0dc81bb1ec23bdc62b8e59115e048204ac06b00ce079c035806f03023ac404a8ef7039615746f883498a22002418c8822839715447b080491e5e315c0ff812b8bae048677a900c812b0124797800301d625ba024c09502420d2424e90110ba204841a4849b200a00c424e86d303963964061804905de04ac0018249030207fc59a8511088e46cc807852d1ded0d260e58e5905de04ac09f834920190ec62eb900c86933a2c63c41cb85de04ac09080030492019c0c08d7b28061a6c0e5900d06922c3c2eb91311fed0d2606584950926404436990050bba00c4222919c839701dc24789b112c5065e24e84a1201a065c802412180ce35ec5334003800602567388f608067328c77b812103021494082400387da00cc001863b2022019c04a8587222e2b9c1a4400385de04ac0e58033200e092403781811af6133c620952b0b3a403472c83b1087e26b400144cf85de04ac0e583ed1e5e00cc803803b0492019c030806f030235ec620952b163a403472c84cf03fe10fc08d85df0fc2403c3ea84fd09a50ec6019900700760bbc124806700de35ec04a8c412a562b9c80684cf001210fc1d88eb08c771b4c80882ef02560fb47978033200e00ec124806f0302157caf0923d201a31fc21f80cb10d62cd440588011eb50fb60198067266900ce0198e71193d00ce240900705de1274250900d200a00cc7b0812b019618ea019d00707da0bbc0c08ca31dee04843e8863b1e1e06b40198f2e8fa312ac803463b84923202177cfe71ce23d8431d900d019609c4177806700de01ac8648fbb007209243e8933521263cba3e8c1811fce39c47b0863b201a32d41348f9d005e092413882ef00ce01bc03590c91f7600e40659163102221ac80987d1094244a2435d0110da635fa3e8cfe704e20bbc1348f9d005e019c037806b21923eec01c8e711ec218ec80680cb049232d43e888190302531c18c800922c918ee7f3827100de18ec98c923c8c773f9c62381811ce23d84254826904e2) (ReplayFast.packedGroup 6 0x526424a8b0e87531a2c3c191d7071a0e0433c856f20d90e7e02e806308ee11c4270437b87fe120c90c43218ece4f9217cc7612a3d0bae9bb928b0a0e14d438a833485b71cb469e42cd81e244040b042afab72063c6fa4235a5ba118c89782650e7657ac273837b026a01c411a84c32aea02b4646423589ce0dec09a92dd0e7657ac231912f04ca136c038414da6e20ae417785ff11920a640a684cb16f22b245f482cd0e1e0bac42e851527a5053614c85ff05720bbc9b882350f620f143d586e70dd2454c00288c90f0a05340ff82af17560c6414982f9151a257c5e48acb0d4208bc16d854508ee15ec0aa8b4d0c32089c5f242f9a5da23c484d8321156e0be4b4d929a86434bb447c88bd0df610345bb91cd2a5218b423442af846a0e6c15790da829b0a642ff82b905de4dc411a87b1078a1eac37488c922a600143c289b3029a0d3c4f289f513b61a0c37d830b04fa376c3a5839b21b505364d983c5029a26cc11a839b06420c2c157922b13de212c4f842af8d1e515c9908be7251255bc10e950b03fe1af461882af08ee1672190c39b13ba2ddc5f381fd043a11944f7423580120d941df835d046a406a15cc299119217fc3db8c3b0752371c9309371073600244d9835d029b276c3e789f0800b00143db8320800b053486a9169119211b43c2839f0d1e001415c82a907620fcc87d43b18f0a23243478005137e11b41d890d5029a0ae41cf82a9085a2d543be84570bfe49eca858fb0899727cc4278bee885b10b4493954a829b232423688c50f0a0e7c26582a9056a0532265c0090bfe0a641aec9f306aa26f20a6c29908da484c26a88c90f0a26fc1d8835d0bfe0d942678481030212a43d290170926132c4448821029a172a267c1b511ba0cfa249d0170bae3d8a23ac59f13d90d4ea53960507c24dc405a83530e6e1ae4703806d26e64f6a1a9d281016a37f40358e7127b50c86909846d0f0a146c3d891d304de2d54985429985321ce41908bb703fe1b3459e4299853231dc5a44227844e49ea190cb4905330c8455585ff168e11d40ff83e126e2529c39b871b0dd245341a9847505de1e1459e80b50a1e2cbc14c83a514ed0a662a286fb016a143c38c878b099e23dc45290eb0e8e0d3c249859f0c5a143c26788f9105a29ec5ae8a9304f218bc5ad87630532429435c82e6892702d428784772bb650d435c8b4f078220ac82f833286a711d41778493294e0f8405a86e70a1e2cbc53b8b4104f21a142718353027e2cf48fa86cc89c700244dc44cf8df61e3c83a8a788927002419089b288eb0c84b028aaa86430bbc23a9281078a0c8424984cf00122cfc9e5857d190a26e2267cb3f0f0a1ce44b9830f09ce540494093cb1c721a1c27e84f089271ce4273950125021e14598943502b205540dc89cb13f60024187897286432cbc94083c50bfe09f45a386fb064111d65a084750b3e2cf223ac5ff16820bbc3c28475167e11dc9e594350afa05642678b471f72124c31693ef0a8a2cf2267cb2f074e2732249c6fb057e4bb447b88a5168a2cf44e690eb001218bc38c8b430ec61a2460c91770cf111d615f8b3f2786498439b878508ee50d40dd81550982563435986ad169e10b431381f515ed10365438790873f11b41cf43ed8e32243c37b43b18d360a0433c439f8d3619e2190cce313990bbe60e82ef0012584464c89a2863b2c0c59e8355178d0bbe1ef926d05de138a17ccabf0b3e2b02177c3df24da560a16dc59f17a90ad6308823593ea184462d823484e711d4215905d2b19090634782f72d2207bc15e42358c2226f2037c06900da01bc17c4227881e2fe20f4c5bd17c1077e3c1868b1441072e1da92fe8127072c0ce8a4b03c2077c0b2809326be166c34c84290b361e0c61483111236140408880651615024e0ce81df134205940f081e9081a087c3cd91530126292a10fc7112c7507a60f08a4b27664b5c0f441dfa4ba072e3db81cb23b630ec3d881e114960e041be8c29085102c6058852f2531072e52581cb0b360e7c0f0819d134205940ef81e99e2a064c37241df833a05940e5859b03be078452587390851077e3cd87aa839706740b281e1164a0d944c5419d94961c442cb81cb0bfa487c90e9521033a11dc0ef95dd2291077e5f085c51765072e2cb84e9243e590a0d1cb252b7506763888597113d065e3218a6482571c54015840f11bd04860d1819c82372cec3358b0a821705bc8d940af9c1603e204bc43f217d012616f81ef2499000e0248f6100060782024c049012e3cbc0018c531af61b4c77a891b201a396425785d70486296a04bc0031af6025c0618c4a812f314c7778eb080a31274621404998a6000c4cf40338baa292a001c051012e3964a9580af0ffe22743fd8003201e00cc7b080491dee047c01b8c57032e175402c8546815f012477b8181023501460248ef700061474807400380663d8402883b100a200cc7b080491dee025c72c80030302371409d8eb11fce03940578fff2326223c3fe87f710aa1fac5fe893b1f3a2fb47fb40af9d62025c72c80331ec206ec8ae85d1202202bc24e875e815f025c72c80d500923bdc00181811af6401c29288d5180a1ff418c831d063e20a47fb8f9d056a50fc113821f1b563eec9c9802103d20d0c11a863106420afc3018993017501460248ef7012e396400181811af6))) (q (ReplayFast.packedGroup 6 0x57e835815f286200621b9c30b06e51c6e93695b30e321e14347803f12fa106c57d46e582c2245236ac5e50cfa231a166c365262e4d7c2cd8b0a8087010c521401980320b32113c019044d0fb600c83ec8257006409541df8032077a369c01917f11b3600c8bb48d4300645cc468780322da220dc0190835008e00c8022872b00641ca4645803222c22dfc0190b7d190e00c88828c7f00644c1463b80321912318c0191401155600c85548c4f00644fd422b803208aa312c0190da9085600c82148c330064419461380324cb2304c0192655180e00c8fde8acb00642b244df8032137a2f8c0192509178e00c92588b7700647e1459980323efa2c8c0191bc1163600c8cc48a9300644c8442f803210ba295c01918f5148600c93c683db00640f6451b803234fa28ac0192b15138e00c9556899f006430444cd80322882265c0192b61131600c909c892b0064aaa448d80325012241c0192ab111a600c890e88cb00648bf4463803253aa22bc019163510d600c926a88670064934442d803244821ffc01922cd0fee00c90948763006490343ad803223d21cfc01924110d5600c83fa8697006449242258032233a0f1c019226d058600c911e81eb006489f40718032078a015c0190055018e00c807080871cfc525929d11ee22943638a9109ce018c525929d11ee2294b4e862d06aa162c5269235149e1cec02192ae80c7292c94e88f7114a5a743168841060a0d5437f87150ec607f419183ad133d010e11486ff0086150436388e50f92485c5214043860a292c5218723253a23dc424834b01fe14e201fc30d0f0a010c4b98043227a1a349648785007e1ee4031931711d2484c99085f901ea551c219862b0c4a43a43e986b51c3e128a07ac68d0bf24a5400c830d09d249ac2768679223e07ec196952e817f2d8c4808d2c80c7018c02192c9227a00fc3dc878501ea00642fc868d09d249ac2768679223e0784a7d95b31a16058400c868d0eb602fc2808a4b027a137c31f8d2c81eb010c186878512e5018e021913d061a1c643c289731855010e01f87b70f720c3438c87850dce1ce43d4873724da010cac1806301ea325419b822507de478c0588edf026a2a649ed42258d1a142c3eb843526622ffc33c40f5a4da4c5ca06813315b24de49ed8a992551018e021803f0f5249b439b87390dce1ee418687190d1a1e14031932112821f5c21a80f5116a19e4a8594370be24c9a031c03f0e721ee434686e70f52325407a83ef23c61cdc1868337214a018c9369583243e010c11290f50e85089672b85d7044a390c42d4225899a3b920e5c59f149103d600c830d0e32142c3eb840b15de03d20bdc5d520a1018e01f87a9243e1ce40ff93d703c2292c93687b7152e1cdcac186e70f721c643468063281a2504a2182950fae152457785e280c7018c01f87a9243e1ce40ff93d703c2292c93695830e361b9c186878502f61c6434687d7192a22d433c838724de16e20bdc1ff14961ee45ee87b7152e15f434685411f2e13f419b92bd0c5a4fbc2dd4063807e1ce43dc806307de12d401f87b90e721e143d4926d00c605861f784a280c71b9c36b4043807e1ea493687370e721b9c3dc878509aa137421c804300321acc186868d092e12345b383fd051e0a340158b8f1f2e5adc505404389ba1ce401f86b30f5249b437387b90f0a4854021848b0911010e00c87190a123e5c66f8224807f1a343c2803f00861eac3d8837f0cf2122c2468488808700fc1d9868d0d821aec137804301ba457c1804043a2a61a3435d804308c61b0401f83b30f620f74ae185ff0ab9010e6ac804280bb1e1439c897280871a3436086bb04de00fc1d987b107be292c8a983dd07024c2cae181170a0100fe01f91530d1a1af436084610bfe0c3438c80432172017464a84352a1501764a090da80871b9c3d5403f8bfe0c34b0380432b6600fa021c0190f621c64346878512fa55ac021873715f5010e00c87850d1a0e3433c846f12fa0c34b038719231e00fcaa082fd07f63efcab787d6807f570ca4b90da807b23842ce401b972205ea00cc521003600644ab85a312a1006601e803f0afa487448b8019007a00fc2c8858f08e2259a01ec043007a563201fc063003601740b08c59007e16b449189711272056c4a2403f808600fc29b8a4b1a3224f40ad8325128d058648b896900c1018e00d805d007a00fc557856f098a16c42e2896a8037006c4b2405f831e390202ec03d007e0ec4031401b80be01740f3801b1242245c00c9581185e006c030858f0bfe00f401f8ca91aa225744a189370fe224a2030c01d1495006e01e85ff2b0230bc01f861312ba255c2a2894e8033257c00d81cb003201840b0805d00be077401e803f00c71404490406180c2165c030805d008600f4031839f26964214270895707fe29d44a643ff922e16344a5439f922e14841de806100be018c2ae801d1a5a0e7c83343b1807e00f40e04061807a017402f80610396018c608803f0a4207020e5c91700be01840e58009076a1f9c1b6c36b1929072e1b683b50e322a943459401003600640b181ca86db017c02e806100c60db41d891d729325abc2cc83b712b10ec61b6805d00324454046436d80ba00641b687bb283e02321d4c3b7072d0db6030805f06da245c02e81dd0d161e0c01e803f0752140446b80a31316) (q (ReplayFast.packedGroup 6 0x33fc02391ab0a8d07560b589ec830f013c67f8da9005e36bc2ef80cb008e17ac2f48c89005a061c630803504de038c0758cd502d601d40c281d484df013c67f8da9005e36bc2ef81ff0231061e644804f19fe36a40178daf0bbe112c065843b1afa01dc1788d99030e045408c806d05d6368c1f9925117f60e549ce4187805a00940758dfb19aa35040b581870072093c77e4267830a267a0eac7bf1016074a017c04f19fe10ec6be8da9026a116c0178db904de03641ff402f826a032c0178d2b04ce0364031402f84ba00bc02a8edf19aa3224130932f1871013e21d8d7d0bce179422e8daf08b614ac1a580571b7210441338d411a56013c94c81b3036232246cc8c61063e0b243d3404f805e179c2f2804f00aa075443f445d81ba04c421d8d7d1b52011c2f585e7089611746c280631a8209241378267007236e46958129005e22fc454805b102a031c1198c61057e01dc0d880b688bb17a422e84511b72368c09488bf10ee4b3a21dcda9189e17a42f3813304da03642a48b09182636e422d8da3087633fc0d588d306d633546cc892f013606c4630443b991236bc6d485df019609b4584843b026617a42f3849918c212b439244998bd601dc175811723ba144416b854b1a810bae6d78da90bbe032c0c081b719aa14640b58c2081c311640708b08857b111c09342618bd6179418f82088253179c2f2874104ba113c31c41278bd21794202405784c20d2a02ac52d1b4600ec023804f0886188a027c5e90bce14442968da30886108a026c1350bd217942028d17173e10ec2248da91b4636e406f852d0a424daa023c04719fe04946444047808e06ac659811d1911011e0238d7d024e3222023ccd5009a011c62785eb0bd23224094811d01ce36bc659804f00ae22fc3df807512f63182027c11d196604a46d780e7009e01340238055189e17ac2f485e506321c640588181036606c46cc8c6100ea1f043e287df103e0bcca7f8209057e35043e98d2a80af4ce46dc805700aa179c2f295530c71068e5258a490b02294a0b6cbc10b862f820a8c1a51cb9042694988ab0262042493f40b38faa05b40bb8e8c81474a040a883a70bfe139c05982bf14961ce44f681a3057a17e40f08365164a028c8ee8079228a56ea15ec3a710f9068e1d38151250627b42ff84e7012602cc15f87390f0a07841f185f906fe0d94592898b094a16720a8c151243e145a0a8c3a70e721ecc05982bf07c6068c1d385ff277a036c06c84e7262e487ca9589ed01261ce43d981e102a202cc52585f907020f0c5918b2522de126415d84ff1e4e578c35f94d31d56242c161816b1c65068e1d385ff09ce4ef498b8065243e54ac39c81e11496068c2fc84cb164a468cadd41a3874e1ce443e87b282a30e9c2ff921f09ce02cc15f87392502420c0a8922d05d61e1439687150ae6146c33b866b243e27b40498a4b03c22e84533935b2c86019c98b82ff1fe20af48bd94d1192618ac01293a9034521f66f680b2892b3f6c5ef40b3958602cc1d3873913da4b245258ce70df6125462e887d0b123ccc976487d9eea2f3224ac8f121362d045418b7281670e9c8a980b317bd0e9e4f680092c0a1ce43c28ac3168231dcb088ce717be2dcc37d83a709ce25cc2068311061e15f424a896090d71cd48f98b1890c725f457d485d8bf20f9a307c60f0a0d216e85b89da90ab0e4c1ca41eda28e07b2427c3b52b390bae27382ea90930ee43f3483389aa1a3448c91d2900308d4a0347b5881e1ed41da880081a307240e180d101751f2e27683150ded1ed61da800913da27dc4f596110dd7167c4f4440f8e221f9c552840f255200244f6890528b9103e3da89810f961f9c2198009061a243410d840f0dd6436a3e5c7b50f96200600489808f974e9418695b3121a08843e1c26921b51ed63888aa50fce5172375d56f199d103e1868397051e10cc207859926461862363d59d182919c62d185bd149518263e18a648bc31924338406f8bc201bc5bd45e18f6e20ca26dc711100102ce3da809313d901be5b987850902136cb0287390f660f14304929d11ee2124597885516e213bc34380b30a82107407f8b9b15ea1c6446583ed11761ddc4be806f0dd502ce26d960513b63e6c42a8b710d0e13bc5978609253a23ec3e588f7114a213c39c858b0f0a16bc2f086c716da131c57a944d01660fb242ac5a5109d136e26d8b6e909f136c5b796051475182641987b916f1136e5b985a716da0d4c42d44bf89b6180a056c52109b602b425f90e317e516fe2df806d0c1120ce42a884f106614449b8885d170a2ccc52595ab0202450c4ef81e11f363baa42ed3711066216e2d58a3a90ab20cc2e093711475213e4198855109e2e0c9b885c1147d2156419884f26e216cc2db8a3c909f2dc41a988330b6e28ea425c59f149520ce8a98b6e9057021483548018b2e1cb23fec2a912011fe60be8e268fe330dc8b58ade8fab3c5c0b88e9a858f2dcc5f08b41058e2b0a3e8cc3f1ed2174c7b343fb8aaa0fea3e7c0d516011f0e00488ee867707f419d88632ac91e461ab86432bb111e61d7878e886355dc186871905121e243478bbd05ee54cc93281e306aa536437b8b8105c50bb629b8479021a043c36682ed09b2018a11ac43104691d2e33680d511d11d0e70282e28e5b1e1caa89521243a13a437b80870031) (ReplayFast.packedGroup 6 0x313c54d833d18c242b409b8d7d063e34ac1568d5f04b2031402d400d8002313c09f8075052e3182000cc89001a06ac66a80011b3e00c42f585e901ce00bc0d88c61006a01d43df886d057a01346d7402f801a04c40008d9f008e179c97a8511005e21e444a91b91b4614b46d784470a8e174c8dd8da8805f00340d58cd501ce00046cf80310bd617a42f2886f057a36bc2968da3007610f43e0840300ea120460b8c60801b003401c8cff189e175c2ea8da91b5e36fc22f813519be25dc08a400d8072003467f80011b3e17a42f385e50a22043c2ea8daf12de00ba01cc00d0002367c01c8daf088e011c093886f112a064201cc135007254b466a8cff191205ac08a80e3004e00340c080011b3e011c0258da32a7611542548c0318c206f405a8d9907262fec203404b808e179405740398002367c2f485e70bca1444296802f9b4610f4a71401581865322006ccff191200346d7936719aa05ac133400d801a32240008d9f008e111c093886f10ea22543f98547271a14448a18cd4801b00342ea8dae801b32242eb8da9009e00046cf80470bca385494c852d01c602bc6d14001800236a400a800d0bae33fa006c00d026242b200ac00d000236a40178d5f0bce179401c813125ea49fc0768015115a20740258db904b6113431b404b803e00940138c89189e01546be859904b209848548d2a802b003401c927f01da007c012802725ea04c400a8cd51912313c3f7804b1b7201546be8599215234ac59581732ac636ca02ac4f30ec20be4493832f0e764cc2025c899001a00e497a8511191200b40178d5f000236a4066804704b6113402a85471b5d00e600a8c8919aa075467f4015801a3224016802f1abe00046d480cd008e06ac91c9367228633fc6be8daf0a22177c12c844b02f2226c44c881f114e256c8b182610252368c01c8d2b1b7202546a0400d805e357c0008da9019a011c0c0800d002a06ac0db81b919fe31846cc8a73058a07946844015800236a40068daf089606040178d5f019a174c00a81b30362366463082c5095e2614684401599aa00546d180011b5200346d785d3005e33fc02581bd18c2321c644404b87e611446d4844b0302357c06680471b3216440ec880f1b7a151c28892512cae2fec55d4015800236a40068daf0ba6112c02385e9259e1464025400d802a33540068c88802b06040008da9005e357c2f480eb220a3b7c0db896f1b3214446308da3058a4f049d88896801b039c0068cff02d606040178d5f000236a406685d7297500360c080011b5200bc6af85eb0bd2179c0d581b3036233546cc8c6101360b1401a80751b4634244b787df01c608243e04001805e357c22c800119fe18140d5824919aa00340c081b30362366463082c5018a01d405087e1103620940e88d4104c6097c6be8d2b04c23222006c45925261812000c0011b5e00349b38cd519120624027899e801b00340008daf0ba213f46d9400d991200346d1802f1abe03240008daf009e011c0c081d3101a1fac4058877026a17a42f394bb271a038c66a8115036e144463084b3084d00360008daf026a1164627896f0a5a224407780ed26b100060178d5f08b2061c0068209000201640998d7d04b233fc064804703ea368c01d8519002907d60fa8c61030e33fc10480011912013c574807f19aa099e0c4899e83eb061c104800119fe32240278193133d00562f485e70882005202cccff1912013c03191a301aa33541338c60800300046dc844f005e357c12d8181001a061c67f80c908b207d46d183f30baa0164086823381b6018a02cc04728ea3224630804f006a2cd2000c18719fe00bc6af8c4f00b200046a080b71b4608240fa825904a635f4695813303de324c6668ab315f908260168c8883eb00ec0c080c9008e458c4088c89009e2d8205bc3f30c0207d2000c24d000101660c0802f1abe061c67f80c9008e313c02c84411b460fcc30085d503ea350405b81d083eb4fb431081f523fe19e20e8c5eb0bce0822006c02f1abe061c67f80c9008e17ac2f3806700d60924006818103a236e464d8d410baa07644058815041308cc16082c31b3206f463041d18302092406480470bd6179422780011a82098c12f8d7d1a5604a4460887b1032203c1048ca703a100060c080c9008e17ac2f3800118c206f46cc85d5058208cc05bc82703b1000601c85eb0bce0b0c1198815104a1f1c3f0800101410036124806b00ce061c67f8459005e357c2f585e92346044408b8cd5003e038c0768511191202dc0168d7d0a9243246dc8d41089e00e4135800d18c201d43df418788b200bc6af80470bd617a409886050356037c1248cd5030e4bd493f8511003e038c0768c89005a02dc6be8549219236e46a0844f007209ac63080c500ea41e2135c5eb15d2152c6d140b79912007c2f385e504de36e41358c9b1a56350418f87a7057e0b0c05b8c6084df322400f851119aa313c2f485e7089e04a445f88c110ee1fac21190a11b4636cc28189c4830f06ac66a8249026200bc6af85eb0bce06cc0d88d9918c2031416282f30fc2209443d82331a82098c7418d7d025236e2017c02f0d7236fa0bcc0470a8d013e0b5817919aa3bd46d9402f809e33fc01781870a2209bc644816b02f233546d980d91b410b262a38dbd288909be67f8da91b5e177c22580cb1b5e))))) (q (q (q (ReplayFast.packedGroup 6 0x4e6518f770ba241342ea904b0bae411c22f800f026a3b1409284fd09a6337c38580491b863b7c08a8afd1e7a009c4888757271a543c827901b0fde219c821400f801e412c6518f77025a14442ea80132082111c2a38dbd101e013401d904701963134240952b2c42076201dcdc301b6299c0078013093a141a009cca31eee003c82585d50a22013400984810072126c8234039825a032c62640138026410c1f98ca31eee003c825812d0baa144419a87150076411c2258547112654ac01c403b8026410c1f983350e2a328c7bb800f209604b42ea875f1cce00e4405801b169500e66518f77001e412c2ea96211496399c0618013208614cc288804d0fba208471d80a50b963cf415f87a5037218c46c5401399463ddc007904b025a1754288804d083211042a3889310ee076c8208013208e126c01c8aa917b900e600990470a22003c8258441009a328c7bb812d0baa151c4498877083e0fac0ed9041084a226401c94c10192030c7fb804b1ccd00e612486330072038482780032922094c7d540138a220134007904b0882328c7bb812d0baa151c44c888d01961342007cca31eee00ec6518f770026411c2eb80cb00b214b48218511009a370c4f693e3008e399cb10800f15d5011e0db891a8027328c7bb8dc3009e004c06480c3008d013e6518f7700770494762401380b214b4821803b0a5214bc288804d19463ddc6e1804f0ba2413427e84ff1d8a006c82084d30dee076c43c88770fd621bc3e380fd173e092400983190bea4d0c7d5404f8a5a410c2888ca300aa006c0c08135009a328c7bb804f03a6413440584fd10ee076c82040598a5a410c6518f77087e10f4823904109fa006c8d0904c80ab328c7bb8a4b03124d9c79e404f830201346518f7703a6202c40887dd1042171c2b08f3d037206dc81f8e67001e029422182c5209e115c7fb404d809a015402781fe80ab01346518f7700aa175c2d790470036267a02acca31eee292c0c491431e7901366518f77009a015482585d5149617148a98be080ab01342548dc30a5a410c25584b3208e399c22f861c809b0134027c4a919463ddc2eb85d10baa411c826904b08be1c72026c1810a22328c7bb804d2096015482384af009e399c0db85f680ab328c00d89ec809b060476284a919463ddc296804d2086399c25581b7208e3cf42fb8de71b8603240618ff71cce54ac9ff848f093e25fa027c0cb08963082026c4a9096654ec8214039a036095401c8faa80974bbc6e182a30566264c17b93fe8093370c06580c90186411c023cff71cce54aca01869b091e0a8c4c9897f27fd00e680d8dc3049e096412e8fcd1fee00e48274041830206d40d6903f1e7a0d1408195e710e100e6b4f938315c900d6220844720860fcc820403193aa27644d3869d008100be2978972801b00a43784001801a367c0008c4f18890006104803119fe0004659818f1b5200c467f8035001a367c01780cf1b4236cc2ee8c89000232cc07280cb297900be644802f007236ca017c02f1b5e003427e8d9e8073000465980e5006233fc630818b1b52032c2ee94bc806b00c467f8da9000232cc66a80e9030600e46308075006900e60188cff000232cc66a81831b52032c0068d9f008e196c330804900e6033c026804f1006012c2ee810b1afe5334288880b104200e46d19251095215842e49391029d00e66d4803119fe011c6bf880b10ee032c0068d9f005e36bc22d8001196600dc2f485e7087e025c2108249007212a44738d5f27fe04ec16c82d7067d012e006804b1b3d013e0188cff009201cc067804d000232cc0c18da901962034683404d801a01346cf4049806233fc0008cb301d200346cf80370bd617a43e0880d019e01dc024804d82de012eaae8db2809300c467f80011966060c6d480cb1a0d00c601793651b5d00be0178cff1c5e36a40188c88806b031c0068d9f000232cc01b80470bd617a43e080350fee12a425681051b46144492840358bd617a49134031800232cc072844b0a3a174c701402f800232cc0c78da90bbe032c22580011966011c28e82c8801b00342f485e5005e36e42248404805f00342f485e5080a11146d486b31b7d003601784451b52003467f88750fe60004659804700963222017cc89006221d40068cff006a00bc6d7886d0fea21dc0008cb3006e011c2f585e90bce03943df8073009a016c024803918c2357c06c804f1afa19142328da908aa368c2568420809f00046598255049e223c6958d411c263662026c00d19fe21d43f980011966011c0658da90097013c9a34049800232cc01a87f3006e011c02d80391abe01246cc854d271a3352024c0d3000232cc6bb80e5185a0d146be8d4105ae433c3e98db904ae34aa01ccc4f04b2093412d82531afa35046dc8d2b267207bca688ccd065203d437b4035800232cc01b80470306062c0c68cd518c236642a68d5f0192016c126825b04a635046dc80491a5500be436800d19fe00bc66a886f112a00e40008cb3008e36cc2ed8034807301e467f80011966011c86e8da90bbe00d628e8546805f1fd40008d0d196500364398829001a000465985e7088e1114224843d1b5e36a46dc8da30272037c64d86432a4a35046be824b1a55003643a87f3000232cc64480a70bd200c443680370bd603943df91b5063200240068cd5008e) (q (ReplayFast.packedGroup 6 0x25633a874a80ef1e243e540618dde274202dc68f139101662aa956e80af0ec41084055871a1862029ca631f61013e1b18798809b499c25140499e8205c47644047806e33b463881e11a3606140244037808e246c01b8dcd19da0684024c7870f120512023c049194228340249403008e002401b926d0e3201340ff8053280632849af952b1eae1f6c07689d102c204d40274053a8060aa4a9580f70ad1013ea0182a91a5a2d3c618404d8012012403b952b0e32282494584e7081614bc1f64049819e01dc00480370386011ca01935f24da54acab08049016a4d949bc8f570fb61ba4a5384bb132d012601b81c32806011c004926d26be033c9ff804926f23d5c37487b3080d012601b81c32806011c0c0952b0d363cfc6e68f0b162e414c9b2812f20ad011ea01803725f6011c48d8787028633b2023d403006e4bec67b804700921e142038dcc80973cfc81d81711d8d0126a9593ff08da500c00480cf26f23ec2023d52b2ac2500c004935f006e4bec06780470f0a33b46e68db703ce0dc48aa8ab91291011ea01952b0d36002402380cf0dca0024188937921b5011e93282d72a8100dea01952b00ee033c0258009036a06f4ad9804907ca012c0da8cf7008e012c0da952b037a013405a8c691ac60b6416f82bf28060a4c5f68037009e3ba40b58e84809f002418c804f1ebe3e047c28f4f088a033434b811d1d41013e0048319234a047c0278f9920123824801404f82d6002418c824d21564c3c75440379f223edc7788f551fb23f7412980c9006e047c20085d70ff607fc2888c08809b012c0da8a0c809742ec48d404780ee033ca958ced123606d40de8047009300145fb404799da246c0da8f1d037a3b6c08f803728060024ad981812a560f9467c908f05be358c6348f2d234a3c94aa08f4304563d1412680e30bae10040ff87fb2a61010637186ed0a7100ee2738a8a806b1ef43d98739022900b639a91e6801f185c0ee4003805a000c0248f76800700b401a8e67018a3fdc063904700a6000c825800f1e0a3b14072811d0c2a585c48f87ff113a00ec8268853055a263c8e48822807717342a34035805a014c001904b001e3c1476280e51b862a6c48d952b1e7a060430a891f0fee1fac850904d093a411c2e98204805b000c825802d006a174c8234035805a000c82580350076410c2e68851209900ee01d8e670006412c0078f051d8a110450740358076399c001904b001e3c1476284a9006a0104821851f2c2e38b2020c02d0006412c6e184530b9a31048264035807600b4001904b1d8a003c7828543006a016201dc003209600b42e9904700761734826800f0c2a4c9425484b9208601040ed9041092e54aa020c003001e18548258f051d8a039444087ff008e247a01dc0032096003c30a8f051d8a039408e8181123e1fdc3f594db194e03e2016c003001e185401d80032096003c7828ec501ca047401a8041005a09242a38e03112a1fac07d8319008e548c75740478302011a016c03b006a000c825800f1e0a3b1408e802d006e24d2020c03b006a000c825800f1e0a3b1408e802d006e24d480d80032096003c7828ec5023a151c44988950fea1fac59b835129b500d6001904b001e3c1476280e5023a112c223844f088200d48239041209e410c00d86432036010408387f70fd6308c1ce4041801e3c146e18343016e3f3201dc03b0006412c0078f051d8a039408e8dc3299603e46f1844b088e113c22080350fd206048239041209e410c30087f5166e02dc7e68345068640fc80d87cf0c863aba01dc003001e1852001c00f1e0a0104823804d1e7a066c025800f1e0a013479e819b0082411c76280e5023a013c7bb81390076002407c8de304021fa43f785110a4a1f743fa904308aa1574001901b185a0d0c81f8fcd036a015c52c8e66807704e40078f05009a3cf40cd8041208e3b1418c91b510461fa43f785110a4a1fd48218d7708aa1574001901b27320d0c01d404d8082411c762800f1e0a01340c0804f1eee04e40d681af1cce40fc06389b72086115402d8009063246d441187e90fde14443fa855d111e015202dcec5001e3c140209047009a013c7bb81ad1cce031c4db904308aa06bc81f81390302039408e80f9040237c43f7834100ab000c80d404f8302039406585d729760d24030404d8082411c0078f05009a3ddc0c785d714950136aa28041208e003cb0b804b9496175c4a98f76808f370c48d4003801e3c14762811d005a00dc112876b0006413c066844d22ad010622f8dc31882117c026804f209a012c9ea8139209a117c026804f1e7a003c7828ec5023a06046f88041207e06d473380750ac2201446d90430a22011a020c73f08be037c09c8063001e3c14762811d00aa19148648603186a000c7e68fab0242010473340558492003c7828ec5023a406c6b2834106b5013e6e18c4104a10136027805501be01342888ec5001e3c14b0481811bc50166b0b8de280ab01342888ec5001e3c146f18f77001e063c782404d809e173c026404f98e6006a026cef5001e3c14826804d208614944f68a110b02162c118921f174501368268047009746847bb404788be04e49b580df00c61c2c74c83f9047218ec11d8d348077438c7e64027833604ba009c1ff1495003e009800f1946370c01385f7008e5884030402793da) (ReplayFast.packedGroup 6 0x7020d0c30d0e320e7c1448283030a215464a810d0e76019438c8137291a3b9caec933109e2588a0c1c1910172325409b8133051202540c1419183420c341cb80b9282a036c3c4819102b62ce44b991950ca906460c885fa83430c341cb90e7125a32520c8c30d072e02e4035818501b61e24ace8be701c6064486d813303360b8c5518536833701fc5748536832344bc95788590d6e0b8a071c30d072e439c38c878905aa07bc85296510e7608844bc84308173019406d830d0e321e2435c86b30d5a3254099833901c606441cb8b4f12fa066cace80b905c607bc85283b12581066e3e992af03150646099806b05060a3414490e9257a4abc9a740e3861a0ce426a878901c506363c484cd051e00aa0c5d1ff0a6d06160c28361192906160c2835f1929061e4798bbf0b462f2a0c2c30d0f12303c2ff80db061a06148dd92731dea15920c2c6250bfe137c3f380db030a037c2ce8564830b1e24533418380362e220bdc26304be0cca06dc45f061a036c0b9417984da33aa0b9d0db067209a4301956e82df35640ff41618e7a1bda0afc0d7161505461e080028293216c4fb40f7907627da057c0090101026e2d28080800f02045ee809b000e025c9654007800e2f34050c5972c7e07fa003cbdd0abe1ed40ab815313da07fc04b800917c20ed46a18a6f16821b1c5ed8ac31b9644e4316862f120e2f6442288bd2216489400382db042e13f420c82ec813702045ee8bdf012e4b2c04d8ac307b60de44f6800924da2324422409b97c21bec5a0913912061f2404d8bcd02b64f345d3885720ea15f41cd95ae81372f8437d8b412272240c3e489ed001216243ca927115121a545ec4081808603dc3388a488087295402180a114a5010e0218a4501ee29242d08a4a80871e2c3c2809b01ee068c0b08a4709ce1ce494091530a6a0f143dc842b14a21bec02185f912e60fb451d830315c60fc4514404382c2291c27387392502454c04d85390a6a10ac04087b900862942040c7b90136292c3c284d50eb61b3c9098ca101021f441f688d68137292c07b8a49013619c452a409b8136028634587b723b6038204dc09b02e6291a04dc0a1149a026c52980f7149205e42678a510df61a2438a84c701ee29248a984d50d66290c1bd908c814303dc5298541149220f447b88a50b42167c2ff8a45148e294411a80a1149d026e52980f7149202bc316809b149a1c0441e88f7114a052452390eb02bd052607b8a530136293433e80af0c5a068c2a0855114a205445fa409b815e18b407b81a314a6150452484cf0c7a2944527859f0e3e291c9f784e70e72026a057c78502de05cc52384e70aa61ce40bd8a4d0e2a1a24846883f0d7e13f405785e3223205244cf417b94a605cc523855114a203dc2a08a49107a23dc45280a1149e4b740bcc5a11489057e0af8a5082e703dc0e5416f8a9e291c0b0c0f7109629220afca4b01ee29242a8859f148d053e337899e81ef03dc9e58a45029e291c2d38a4a829f487c0a785ff14a203dc90e804514a613a439c851b008503de0a7815f0bfe03da0afc59714a616545218683149615f4522816114a24a7447c8885212d010e51b80431465026e4cf815f013505862ff814e82bf17e47d0414f82c22954240816f02be053a0b7ca4514aa16b452541518e4628da007c137001d03de90f80f7029f145c52340f794a21c842888a4b1522169c2d4859f148a295452493cb08ee50d45db84e9243e15f45298a430df64a7434188f911ee23c45fa918b114a426c3168747029e05bc52680a1149e4f0c526834f14a6267c0a881730e3213fc5198ba101ee23fa0b9c3c5027e42e4379830306ea28ea0b7c7850d121c541ec860a829f0d3c3168a510f5649843d886d9149e235c3178a4d0ec6086c60c8fed029d058690f8a4282bf16a4525415187363e7c64a809a829f436c64a8d4d01e21a2405b414d9046329c6f141478e321dcc3998b96801f00240074145a47e48b482e80691d9d050eadb8193031e385a097c1c50b72292a096c7850cf1049e0bd8f791ef504960a88efa8243487c4f5411f878200fc1e140018b2a27ac0928001007e26a408f8c07137a15f495688f7108204844e689bd0e060c141ae83ab064607f483e89ee8243047c2be89bd024a27341828121099e27ba090c7310406159c316834f0f7245f2000c9ed0dd6166c09380011192281a000c59b14fe139c2cd8127135e0484512878513da000433d8681143a1c5420a907d1516091c0f9831102c216944cf960515b900064f089d708d60004094c5a5133d0006b0289b30d4e2e541e08000824f04844ed81271446049c4ed88c913da15f44d486eb0b4a267c1d281290b422812094d60513661bec20685a1139d049e2ff812593ee04864f685a30b2a27aa08fc59b13e904761e5830b0e52196208dc69b24ca045604480f50dad043e9e6815f11c1042e3d58737029904065248b3f02022efa049c0970125041e38c868b0f3904160d681e0820713d41fe40fd8dc23f9201cc5df007103ee38c85be81ef17d419d40e98dc207da072c2732101038e06d811a81c31e1442340cf8d320d62066c0b30e89032e2c188c880ab0dfc02a40c78d5e2d62061c785079902de41b8b26815f0cac6d640a78286051a00ac1890029029637f848681431bf484c409b8012144a04bc3a703fd))) (q (ReplayFast.packedGroup 6 0x7dc10fc00b1621086e374875721b5084e983870c84232cb486d41d98e6a0762107d0590baa3dfa104cc3d076a1892100c01f0da507de1e88af483e74a043de41e993860f84aca417f8e3249b41d695b2818b0f1c185827d0f9a21341679103068e0d34062825905e9050600583b503e5002e005831903d205045ee8bf102fe27ca0f5c5a50b622f5a0a0c7bb0281065e04085bd179905fe00481f6828305041de8319040200240f48597032d05061de83190402002404081e902822f842de8597179905060f48319040200243f383bb07360ef404081410b622df20a0c319001202040e681e903d615f41838141250e217c404817e83d71e0c1e28b9d03d505b60b685ab0b622f2a100d26323b60804102c55110d508064d189ec83d3210c02287a500160c645ee8bd313e600242d280428017080418c81e9001600244f48045057227ac2d989e684035084005c31903d200244f6820100162412100c319186607a20fac6990bfa0edc141859b2b45002e18c81e90012002c27786c527f6465a005c31903d2002439f86dd03ea0c640f4800913d2151439f89f70dfe056c5db85970aee279c33586a30a0a27341848d61001507d618c8c1503d31cfc100819d03ea080452581e9179907d639f820103e9080e2db8bc0840308043d280430b561694100821f0b2e50845df4201813e07de2d8808083eb024c4f641f3987a0202052c8a510825a74acd80a483e302040e68bcc803f009400f897900e1079696a83570d1604b20a8ca7f02a1077e0e0908f133907769bb8af883b3502421581d883b70c9c60741d989de42040ac83ec80df01bc55b41d7861e084c5f341d586362c520e9c295010107460048504839f0cb494a81fa836301948d141a383263c4a0d0c19f031238f20cdc90126b501f603e8a628323556c97b8021252e26520c2c6bf1fe2290492341778e320c9c37b40018002167204aca73046e02540bb81710ba63c6a0bcd3b300120c3438c878309ce149c0c286951a6505ce0bc87bb0372002418681910a6e2ac40b94191801200340dd84c307be18944cb41738a9e05ca0c2d3b32afd05ee3b490da82f35054004416197ba29f41928a808277099485e406180c2436a089cacd22662b1c5558729221e1a8c55e8ac30b52168c55f81d7158102562eb85d31d3d00ee01d809501b70034abe4095801a0254186800d00761b0c69790db2ade003401d830d0d86036c006803b06ae439c186839701721c14006803b06ae439c186839702765054360868d0d8617fc2b28d5907d200f45258755027a02b4089413b8d86190432781bb0372090c8f2816e81b71dac86d40b9861a1e246074095a82a000c6ac8a9680770c3486d8179001a1c6401d9607012a036c1b593212b861a5434780b90d7642e432940dba15e00ea04ac30d0672436c0bc800d2b6602541cb403b861a0ce486d8179001a00ecad983970512025201dc30d0672436c0bc800d007649b48739577012b570c0f889e306d500ee006803b061a436c496854d1ab2058404a403b80760c3486d81790e321e2427381cf0ded00ee06d830d0a9a05e4006817b02b600ec09d91c482f70584532413b861a436c09d836b061a436ca0a800d0eae1dac1f4939f116a00f20b0c30d0672567454f40db861a436c0068d5903fe3564496854d012b2864525403ba89a056c536400d812a5054006803b061a058406d817b072e056c2ce84d5132d05ee3c4828316a1058604080db001a061404a941502f600ec18687190f1249cc1508a1901aa4dfc42c923f029e1354abb86ab0b3a13a416f862902c1062e32b840e829f1e248fc80d5138e23a206dc03b02f6003406d8564812b003401d809503fe18940c340958d5a003401d81850f7a50045324055832200aa006c30d2c0e00fc38c8aa50076015404a8c9908360a840bd800d0f52062c82e8a19029d003602a803f012a106c18680db21ce4aa421790db06721954134800c812b061418692b700aa066c3d490e7051e19dca1b92a924da1ab4359830d2c0e1cdc373803f007606140d18095034213647d9911d086d068699481b1005606841b590da83634c24270806703222f9a0d1c2ef07262e349948778833734140bd830d2c0e00fc38c8aa50076036c150818b20ba16746188a4b0b0e2aba0c5c03b054205ec1869607007e1c6455280db072e19dc04a8501149645e4618417b830a038e18692b680ab0c3438c87890dee0154219843521ce1eac38c86ad10c5015627a87ab099610bc3568571025900ee18687190076015205cc30d0e322ef41aa82132a9d015605c806700aa068a05cc1b103a2038c06d830d01720e5c02a91a30f12506c0c540e38f1202e44ba830d072e439c02a818501b60fa48d186790336491c0bd80e317cd074618680b9072e439c02a80db037214dc2298c9503972e2c03141b1861a02e41cb90e701b61e245a781b1037214dc53791fe83631e2405c830d072e01540c286ad169e1c643de87a316ce11fc26c806302f606842dd820f03bd053e0a78002834706141b641a18f86249a0c8c00d257902e605c8c94830727bc4fa89f113e622dc4e640b9830a0154a4b866d06d609c435e8269121a1ef202ac185061a1c64035806501720644147828d05120e7c1d8873b030604340d0838d17ce2e4caec9331192a04dc02a84f11652) (q (ReplayFast.packedGroup 6 0x89433b82b50f721e1c3a8875d0ed225e427b8b2d00a22d546b940518cee19b416882d3033206fc5259185206e1be481c403384da185c3c38317165a13d4369802b05160c02008c7b90f0e1d443ae87690d5a05b433c861702460044019805102aa05649bc85650fb219fa028c4e902da15ea019c6ad02da00443c3867902b60a3c14680708023002c356816d00220ad44598a8e80231da409187b9183e15943ae87510f0e15a4356816d0cf2058435c814f230a0f9c81c8fe91ede3c040648011165a15b40a0803280230f9c8c287870abe07e418b80f10e3a01440668f3709520044731414f80161da409187b9183e15942be875d0ea21e1c2b486ad02da19e435c834f1166271c147828d029e460c1f490e911a259cc0ea802b09ea2cb4181838f033228ac5168a270ace28ba091c6170d5a1e1c0b6867902c21ee42af87510eba1da42888663281207e40b98179183e265457484b5230a0c5c1f38e63207203c40768123019a3cdc46d8f0082f3233429e8ad3098905ce00582b502e613841c7908082e7002c15a88c5151d05b60b0847708e2185c27041618ed21d7426e845902a3002c307414194ba16e40c0891a820f002c2ce40fd801643b4158807b20f503ee0058a7e815f002c5f740ad86ae01ec8ad40a180160f0a023c837008d027e357897c812749b4ad983b3035e00ea031c7850a0216e43d48b5e808b002c0a840198032011418696290f12303c0b68080808b0c343c48c0f008a0fa428a404583fe50d466840198f120c346078019030e07fa00cc789061a303c532401780f20b2c98b859880170064005873f0142005ca108093008a16842cf8bae808b002c39f80a1002e50840498045233e2efa00cc0191191005e04f8181002e002c39f8045000e168c031814121f9018e050801700161cfc04f8181000e16b402288a1030e168c004868b0f0602b44be90fd02a600343668063286d02b604f801700161cfc0c08007008a168c0c590fc813f027c00b8045032d027e02281eb0101018e0bc8172802f027c005c0af002e002c3db8bf08017005c0578bf10d16002c38c879f0f06295c00581070032214c0f240179086011400587bb002e01a403180fd132d01a639a855101f5018e0058017008a265c00c8063015a570a00bc00b0fce0ed43dd806900ce019400b884302c2074c2f8898721e20f949ed41d380161f9c42187bb0d16058402291d1132d03e60328069078a03e20b0c78303b6155a07cc4070be259a200bc5ff008a002c00b8206815f002c3d280af01f2058400bc0170fce1eec345878314ae474200bc7bb0fce00643c1816100c62f3c00b40fd8f761f9c00c806323a6005a031c7bb0d16473c30180630a421af407e8c96815b1eec3f3868b0032074c8e785f1015a1af200bc361002d074e1b08593002f156c11c87750c0e005a07cc7a5008a2114057804501f22f343dd87a503ea08140c340f9815e1eec0e981f5040a03e20fac019229a135c41941d3882626ac07cc5a303fd02be5ee804528a9002e00580af0141002e07c800b043e17fc58640f98b7a03e2050c1d30142002c4f489bd13ee244c61441d393da011448240f9808a002c58240cf81ce23ac07c40a1808a11d44f540578b42279a00cc0a10032011402b8608814f070c0e940579092015a050c84300af028402b8045003223ba050c0570016371c4de40578032011402b81ff0126299202bc05715ce1edc0228019030d015e00c804500162c1411d859f1605006602b80a700ae08ac0508045019e447403c8018819f028434c8783019e0c541898ca5116626541fb802a819f07d40408e050d32028437087a303c21ba402b87830b7214041f1891d019e09fc4cd874283eb07d4a1083b7056238140f083e725a21e5a0fac3b703c2015c3cd87b703ee0f9c3f840a1985202820f1c3df24ed028602b822b00ae002405084f3008a1e0c3888c0f0dee1cec0f188c311ae16f4a2e41e384420784022820704120edc93b81e303ea286c1f490a528fd08261b283e703ee3d92050c0570142029e0058c3c814302840f1805703c20f9c1109185008a029c78b41e385060ea2050c04525e1015e4248ae70f6e015c1dc935f0e321e0c27381e315c643740678ff101421bdc5f3873b043208741538653094a15e20f1c05715ce1edc0b0c045040d02860f08719008a1e0c37486f5061a244c42e8c6d230a033202bcae707724d7c34c80450f06212402b80a10cf24b3414282810f6e2b745678be7062223b436693ff269a39c40b041d7a62e588a0b0d37326ca118c95b8131263d028642483b926be56cc2cd8ab12669015e42483b90142213c93695b303ae054c0ab81b903c646bc0b08056833b54ac9a6416187721ba434c8783059a436a050c849008a060457387b7000e43f42d1945c808b3a540b0836f014201143d28bb70b5a24ca0b0c0a1176e002c0b08b6d0b5a01120b0c209033902860508b73048e3a540ce89ed001202840228d3102c1091e0ce89ed03fe0114a45966301421e945db83a304f23a545ee829b16fe58e45a9423b80162c1a050c0a1033908e61938368808b011474a945c833b3a540ce8081176e31ac2d585af175e1ce426d4237981a29b211ac56b0a3508c600f8679016e0a2c143807083ef002c0fb422b801626f20fbc1f71461088600589d283ef) (ReplayFast.packedGroup 6 0x9020a6c1810299040e23d810280b7270c02d420d878a0832124c1810851091e39a83fa847b1cd447142378d1a2c7a117d21f0e6a1c2c2648134843f13fc05841cb89de1cd42a887090bf2185c1c141c389ce3a420a0c21f1ede06a471f41298282070c3d687b30dd204a4099931706ca4c840e541298f661ba40a09281045e436c094422f80261eca0a0c141010108a639887391f2d087e0ca96528403298ca0141fd802644f20f1c5d71ed9013e0278ab50b522ab20cfc2371aa9065e3b591bc83174e9cb0741838cee0b8a0acc2ab066d05260b685f9014104a600480a4823f13ac276866901e9029605289e8823b176478e819f1c8d0296052883913ed03264f6812913d5029606480a513d9032e34786ad00490326064810b0246276c3c080cb13ce27344f2868308ce4dc493089b313e209f435388170bce0d9a065c0cb13d903264f680c90b4e279a065c59f024103264f687b913e61514390812313b60a641a988c9000a26cc34789e51116162c341821f17ea167c31689eb1832032c0c140c58d1e1e14100812c8063078c4f687b9031600c44ec85ad139d00c60f187b9024603240c58031018a26cc0a489ed13b605646a78197137a240c65e87c913de49c431a822513862792018c14913da276c07d8031023a162c2c089a904f20dcc4308909023e065e89985ad1405062e064812303c61ee406289b3029227b44ed818b01f600c408e857d1bde42144f480a508ee4214aa89570823b04744fb418b83c61ee406289ed03161acc0b381e30f7203140c587650d6626cc13f8b4d13da26fc0838a6701ae34b20c5c9b304fe2d3417b868f05260524389877d0afe041c38684a91b9a38346ba83e70e5e096c0c087e518e103260f187b9018a26cc32080c904fe062c96e8b4d11dd062e0f187b9018a26cc32080c90e2627fc13f868f029d05660f187b913ed053e3c3870c8193078c3dc80c513663c8411e812313ee03ec4ed89cd13da04742be8def0b62138c4cf40c582460324149873f13b627340a783a103161a94394913912120314114822f1e4227c20a7c70f10c223f448491cb2272287c9f389fd032e4b92064c14913b603ec064814f13b22ec44d3414f8e1e2184484913913ed03260648159029e1a94b3741e3808a17fc347829313b6078c4d9827d0e7e0f3c09189cd13ee1ca489c86a51a9e241c484882f018a43dc11789f083c7158c11c8044823f04844fe41018e3202c2038c0132591010e188830f08d20fcc2c64013802601c42db804302022f344d288c88203004c02180710b822eca009c0430e72004a021c0710f4a010c64c82ef238d010e2d58042814b16ac4cf407180e21ce45e0407180e21ce43988bc7014a2a1437d86e902022afcb03839b0f1e23ec40488f9110a4bac09f89e9023e2e8c8b6921b175e0d4c040410180e21ce40528a850d0a1cc45e386fb0e6e2f1459e86d904ee04041cd878f11f220b445e91cd2a5218b45e1876303fa0a72080c739014a01c40f18739167a1cdc5e2822f057e029454280710dd21ea41c88bd10202020464c82ef177e16845d7410187a604047e341e3950a000c080c3af13d1029603887390e622f1c39b8bc5167a1ba436c8283048e2afc117868f177a02940f19277072e020438287a921623bcc2d285af18920402052c39b07662c0c4f492490b1e23dc45b80a51785091e39c878507ba49b44f480091236143a038c73900e108ee05081f5000508e6347827f0e1a4e8211ac58f25f908ce39c878511922b8c5a6908125020a040aa81b90c4d04d63b980110ed9018686d8061026a57ba0f6c6d124d905de0bc800282d755f4a2b93d308c208ca02fc1a500bd02ce62f8f11016604be0c08006816704348328c310ba64664831401fa832041a008c7b900221e1c3a88177045a00443a88769003e1594277851b0ae5007e0088239045a1e1c3a8875d0ed208d400f89b103da0f94203816b025e02cc86e81268167101c1f289ed016604fc163412f93620a145718b4f27fe049c03c812e83db0c340f6416b87ca101c7b790390baa27b420383e51ede3af40b582c6847300443a8875d0ed213a444f851b0b2a55fc8b741f38cda2d94993402582da03ec539402180420094334417789d205da005c00b03e500060058000823f002c08f403d801600f20c1c00b030500d600580348457002c24a422580164122110c00b22f1087e0058ad08433002c15a421580160dda104c00b0f250816005861083f3002c3ed41f7801625820fac00b151d07ae0058f5683cb002c83d41db8016161a0eac00b1fd9074e0058584837f002c5d04199801631420cbc00b1369062e005915482f3002c3de417380162f920b6c00b078105860058aca82b3002c4d7414f8016275a091c00b13e903c60058bea8193002c512409180162eea038c00b179100463a88071002202441be88e0812301c400887510eba1da428a853b113d01c600583bf0021014600583be8067178c2f88290802300443dc87870ea21d743b487670c2e00cc03893272b8e132c0ad897900f25474165933500a208541f4943723c101c64c68617246609b43a482250266132c23d84770ade15c45798564806700cc30b87871376299a028c787137626c404840338c2e00443b3932704da014401982811539014600580110ece4c9c9198133131a)))) (q (q (ReplayFast.packedGroup 6 0x1c6437b803d066a010c188830f010a00ac204866d0f561ee432980671615010e336878509d21c6437b8311061e17e49c294a7016d00f6021882b1375009e02480028017029c005802304160722005c02314d214dc0e4800b0f5e41647a08f0d004e41543af84b927fa211201cc0150475008e011809500c6011c00080510e3200f401c808316be014204ac00100a21c6401e80470a124a2c655408f82da436a041c4e7003d018e02393770dce011c00080510e32008c00f40478002014438c803d007202c2000c039123600f401c8023008e041c10f80630002020c2738caa81070054385869b0fae22ca031c047007a020c08b8cab00ca12d40314083808e139c0318039008e00f410f808103c216e41bf8389051e49cc58980950145018e01c8023007a087c08394190dc21c6438580bb072d011e01181e1010207dc08e40398f0a008c10380390f0a008c0408a1509aa011a01cc7850ce61e2401e802302ce27b44d08ce514ca081c28884a9273612f42968ce90212332c01c8481008f041c0ed8046807b00f404081e10a02018c3c2891a80c70f9c053403d804602040f08063007a299401f85ff013a0d94157403d820e00f2031c4e714d2005403187390bf205240fa85ee80c705e476e403d83b64602011d16f00460784041806309de00f4ad4841d02f100f603181e10106008c23b803d045e0144465817880c7078404184770102023c01e876f00a216e403183e6811f07843c3808112361402011c47d004602d40288469011d02d6216808f83c211f423b808f016a033c041874f11c1033e04083ef251a199a05ac08f14d2036c0478a69119607840bc8082811f1e1c05a40838f0e020c04780b5807a0404028408f9dba0202041c0811dba020c6ac89ed0bee02d401e80ed0f0e11c423e80810492023c0f58c0f262d00f63c384710cd6132c01e83b315fd00f63c380b501de15d4076847708e2033c607803d0026067a05ac02308fa00ac23b92370232044470a806d045e02d406dc051019f132c05dc015014102d6238847d0e3211a419b8cbb02a1020e3358677029d017e0c4805f1c52064c772407380e6174c3644075880e01cc2e986c91cde05e427e8f210206513421c40739e0e3f3c7348ff91f5a407202dc1e100b60ac402d82830f12066c1c2868f002a1e244be8bbd1fe21d643a68b5712f215c40b1405b8f12246c00a87b90d1e020403a80eb00e605041c5892d21b6020c02d83e881074474a97818d040d01d60408e2700e700543dc808100ea0a0c03990e680eb05fc2d8820913ed01ce1c580150f720a0c3c483e905ee26c4120819b1fe20d545ab401581b602741b2801500e600240fe807501060054287407581ee01d2041c07303fa036c00480150c3e020c07b80b513fd020e03981fd01b600541b2809d00eb05e481140738506036c04e8365002a0584040807300ea020cae28e5c810706a40ca8e3c80eb06ac242927e80e704940d481a71c4900560d1820503420f6c00a81bd036a020c06d8365197e060404e82830f120dbc34780e701aa264c03a80bb169e01cc0678eba81cf07f406d8365013a27b40bc81e32059020e06d836503fa02740bc8f3480eb020c25b8b28802b06840d1820501b60d9404e81fd03020dbc4f681791e6a3aec73080e700ea052c40387e3002a06cc61280ce802b398479a81c11eda175400a902f1ae2409a0d0c20501b60d9404e808103c205840d04205840a06ec0b0420581b606fc0d18365013a081431281fd035e27b40bc8f6d03c6174481681d12065081604080db06ca0274141878913da0784add936703361f420d1c0db06ca02743c48009010207840d18161040a56ea0d1c081123606860d081a31c6508168d18665142d06963fc8aae82ff08ac4f641618f12246a06dc0db0d1e0ecc0b0926502fe05e20b0c0db05060ecc87382f702c20f7c0bc416185060ecc873823307d1036e1d9816103da036c8228c9481b70ecc06d4161876600ea097c0811cb6064c0d28f6324fe3be2028c12f03c20142064c8370102246c0a0405180a204bc0b08837019202041028adb1236389a0e1c081010a0b749108e268313017c0ca81a91c4505860288161043204bc04081c319b2062468141c382c204bc0408219038603220e8c49d020d070e0e1891b0be5070e0978081123649f2064c1c3025e03220e1c03113b626f4052878702c2048c1d089ed00a2070c1b2809d20322b3c24941c38afa162c9a589e482c30784097c009187a08644ed80a502c258144d9812f13990586004812313b630f44fb8d4f139904be091870310ca103433e86830afa27bc0e189e4822733dc3fe82bb042501be0378ab713822daa04ec1130a0a2c9404e85af154d0276592809d0b560c7204ecb25013a1694461409d89ce085409791f5243e04fc04e921911f6202490d8205134a301a097c6fb0e4d044e0e888d68127024c434878913660024186816111e241bc08983c5025e303c55f4161958605844d9858f001208d49388a710d2a2b12097c09310d22b342da861f1581024e04981fd1599024e049812f078a187c2d183d48127024c4d981610f4a2b2453886fb08f220c408940938f4a26cc0048179012507de0fb822513d907663c381d88467004c38d405f834e017a07ec69101f903a637480e881cb08cc0724241850e) (q (ReplayFast.packedGroup 6 0xc343c48719044212842ca8997005e1dda014c01f00524ad407d804b19ee214c026817700ae059c00084a5020d0136025804d0bee33dc00f87b900221da4083809509ce0266aff8996809b012ca018cf710a6007c01492b521b60cc4377804d27321ee4063818507ca101c066404d8c923802025c0291ce2012c06b936526f2436c6a686492bdd012e738801f00524ad407d81772c1e1e140c8833080931e2406b804c80530024011401f8cea007c0148049009633dc04c8b5124ce02b499385e100ce1d9c0118d4d0011012e02480a10092007c02587b9003205b2025c0490cea2d440564049855219dc5de80510052007c33a8cf70546014c5678361015e05aa014c01f0cee19d40118009005202dc0258049016a014a05bc2a9005102d69bc876701be3fc2058c613015f1d9c7f8404b931e4a82024c3570f2231cc5d6401f8cee19d400f8049002a012c028407b802a014433b8675056e58cc19b40498052007a01ccc97060100a606b9266803f00a400f9403038a008a00fc029003e19dc33a80151362101c01181c5040204a2014c6770cea00e4000802300121c64024828100f60aa467b85f705460744029802920163fc203dc0490046002433b86750097583c02940498072008c0fe83e1001205b4933807b262e4d0201cc1790072009c02485f701c60112024c6770cea0054409402786fe0f9413f816c803f009c0bc801f004607f4154816c803f009c0bc8049019a012c0f0960f00124a04600871926ea007a013c027015e19dc8b08220815f3cec82d404b8732012c0ba817d1d19002e1f284070015024e3498092809f0b9c349804e815314740a640a7880e0f9410740a5880e0f9477a925281371e1448a40978cea5a041708535015204ea04ac70b003d00a6083801f011203d2010c029004102469b2811a810b06940a14083845a07aa03bc01b1ab1015e96c8043812e008c0008164807b24c43b282e48063048c4f6803d0b5227a402189eb13da13bc01e805713e600c439a870b0aa2072c2fc810f026a27344de89e50c821aa438186830b16215c4f8913513660c241eb4057808627ac4f6803d0f4a1cfc37d817900721b74537812113e227948ac83c5091a0f5a021cba5007b27dc03b8001007a015c4f28077006227dc00089eb03ee02944ed805113da1dec0029605139a279c4d98deb061611ac353827d008641fc36a89ee80af01dc01889f313ee00044f580a513b627b4341929d11f216940409605136609f43bf84e713e2200402b407793ee27b400089a313ee00044f589ed2c22026a038c05111da436a001c003007607d2037c039008a075401d406d992e34bc361406380a2078400a80a11ec5012600081788087276c1128123135212c44f9403d82ca008a01ac9bb0cbe19e2000c0010e62004c39c8737006a1ea490f803d07c2042c02881ff008608a41f79375224a1c1c8e2830109fa1a3c93d917b0d75010e00080350f52487c27480430af619ac070404389d200d400087a9007a1ce40ff8043035e3bd40b740438aea06bc618403d800200d43d4873900261b643c2803d0086045c44f83e301020144343802303c215bc4d881d501f6389c45182d915e2284c5c74043807a0004009803507c6487c36c84e90f0a01b40218687004607842b7850b1362105c0ea80fb0d12070c096404380021b6444f403d8102000401a921f0f521cdc39c80130e621ba436c84e90f0a4a3494c83ef128200f49e58575243a14348929223273e4cc4add8337013900f6028802321b60cdc2b782b703a900d601a906b09d247d40008739007a1cdc39886e90db2008c2bd867708fa010c0f2959501a20124a9581c480934dd49b9960f094e04c428585e3066e4cc4ae34043a56e04a201ac00100261e1402185950ade018c01a81e1019203ec347959512fa012201ac0630f6200f400087310dd2055403780350266436a037c0010dd21cc401e80430b2a018c95b952b038d018e021856f0f0a1ec4000801314c6148a024c0130e721cdc04092212b9207840a2805e808700f400087370e72004c39886e90db21e14aa880430d12487c02484c52c32085c33b876303f62f9c325824503d205b2024c97d23f618fc1f78b0a8087000436c889f0002487caa88f4b091100f6000801300a100063d9878509d2000438a86f70d12133c01e80510a360c3c188812d044e010c14894a70461010e000868909d21e14267803d00a2146c09687150dee0214241403d89d21c5437b86890bf2005403b8313071204ac23e8678800300f43d985ff00a232640008071002a02040f081bf02ba0d9404e81f5106a04bc0c78c551df100e601c8050807b13a428d857b007a13a438c850d0a1616542ff91490f0a13a42fc851b0e321bdc01e850d0afa165428585410f66441429f84192afe1e14181830f062217fc3d983c5008604fc38c868f13620314096897d235e039413a804915922f8c5d48bb916f213940574049809205cc5ba86fb18cd012602480f101221a7c1e440498dfa319c5978b77116e01ba021c0a513b627cc4e6812313de1c8c37d878d07e22fd44d4862f0d1e26c44f8897d235d00f6274851b0af61e14274851b008600f433c404783c206bc3d9403d8d1e13a43c287190dee00f4abf404380861e1427487190dee00f428d921d1dea07ca021c78509d2) (ReplayFast.packedGroup 6 0x9c328825f2bde0cda013c00500a22e5c3208146804b0f94002805105c65a440228027004a436c35995ee80530014028871900161cd444387710d5219042f686b500520f940dc81bb0306577a014c0510e32001444387350ee21ad432080170a421aa40059669005203acaeb878709de146c56e805303320cc2014c0510e32001444380170a4219040e380ab0479008e00d8021002e00140288719001606ac11181051ce243c40f380df004607fc39a91eb110e010461386a915f1008e0c0800500a2008c86d95ef0c8217b407c8072804705b40fc850f053e101c039401ba6ca0084002801b0aa2002c00b952d02da1a3c0fc805103d64d4c15486ef0dd21bd418884cd0a3626c41f293ff038d00860f080028037006c02890db061e0c4400584e32bad006e0c0805121b60c3c18886ef002e001400587ed0aa254b400e801b020e1314010957f2a5626c404540218016005c00285512a5a15640288223020a478c63994231ce2030401e8aa100e9006e00286ef00a2086c38c800b0b2a31b200bc00500a201ac1b0801702da353486d86490ab657ba00bc68f002e001402883610e32002c00d86b50ac600843a9802f15f21bd428d80528043001400b801b0d6a01441b08369005d006e00b800500a20d8400d95ef005d006e2ad8004802f0064002805106c21c6400b86410e66156c3b940198bfe001200bc0050ab6005c001868f000a01441b0806b0016006400e801b01d606dc0dc9231080e029c09393550d661fb45c395ef00c20adc19b401b800a01441b0813c80330014028871900161cd40868c2700822be200bc00500a20d84032806b001606ac1118139020a07843d68b970302083430d9541002e08f45718246802f0014028836103021eb410686c90c361a3c00e80730b9a013c57086b327a257bc1088337054a00d45b38106800b014438c800b000a005c3c28001008e4dcc738960f0e2e1ba439c873726ea0cdc95b816d05561a3c10e82b712fa2b5c32995c7003218fa00bc00526ca05e40058005035604140f08045035e143c2038ec920b202a47864005801600140bc80570036005c77a8c30802f00140bc80570036005c02887190016008403c896d14110086002817900ae006c77a800a8037011400591c52742029200bc005128205e402280570006002c00d81f9002e1e1c0aa84e30fda26c4052401780164d4c0f540058016005c77a8051002e000400581070d1a23b402e8043000a05b4012894100e1001602880170002002c083868d11da01743c28ad701e603ac38c8af902ca0014011802102de1f5c3d4812d0136075c03d402380a2005c000800b020e1a34476805d0f0a2b5c075871915f20594002804300e219744a093172c461ea403b4017801600044c4878500a21c6400b868f12fa23b457c87390046250401085988047014438c80010f0a002c4c480170d1e0772010c94103d500660838497171d000e00183e70032002c41b80811236017a00cc00b15b6000e01080030016016c04080230032017a011c00b106e246a010c00b106e246c005838d0006016c41b801f00161294abf401f80160e040408085003301e40d8808c8007002c41b801f0032002c00f83810005007e00588370102246c637401984720fa200bc051001605b400b400b8016078400487190052006420584eb01ae02f200cc02100321a3c00f8023006e00a424886788043006400581e1001207b402584690092020c010404b8052022400c404980160784004802b26ca2e3a01bc0370052006400581e10012024401480190112002c0f080090e3207b411681f926ca18fa01bc00b03c2002400c8e71006e263c5509541284604540144037804600644d8800b03c24dcc738800903da00a4239846f08d2118c041813721b500a6005801900461a3c0af402380161e2437787870046041c0e98ced193a05c40418db680471e140058019004600a417b914d006e05e405a91890dda1b8c36d855114d6010455c81b3012d00de73893732afa31cc3028041231100a63c286ef0f12002c20383e5191e33740b880831b39002e00c8023001256cc0148037009219cc377804b009a1df48a684d519b612f469790bd02ce07fc086800a809b012401b804d02f21b2a026c049009600a401180090e3200642b180b1231229ac32089aa809701243c386730442074c50640498032008c024804b0d1e007c33c803700520024533870d2a56019496a95c705c605e419086410bd9012e02480370032008c00495b30339012601b80290032008c00495b30d1e007c33c847308de11a40248cf703d608dc05881788093007c25240378052006401180092b661a3c00f8785025a010c01b8b6300460024239846f08d20064ad9801f19ee044c05f81eb032e571a01bc01900460024ad985ff008600043c28719020e074c67b8113006e299c69693d907de030c03e850c8053006401180092b660bfc17b80290f0a299c00f80190d1e008c00495b305ee00a409685ff0f0a0bf4002847308de077c2349323005f0564b004029803209ec20380fd019900660118029005e00240b68869003100be014802f009205b2017c02902da012c3c4801f005e2c84395404b83fa008a017c02f02f2377a017d403005202840b6830d004607f490588c92b0a05e40369323066e2a7c96a802303fa))) (q (ReplayFast.packedGroup 5 0x1da419b401d800a0064008800f0036003499390e72b8e07fc2fc800b02b6055c186871901ea00743b98d2d039e22d4083401d800a002c008801b0bf207f400c800d02b61c6427c83f92486265a006c0050bf2002c00786ad001a2bbc1aa801d003e156c3b48d0b1b8a4f6a00fc7190ee6184c0a8401d800a002c00683870bf2056c0ab87190f1213ec245845907ea12fc3b9401b8dce1d3c4fc874d0ea21cd400c8005002207f4005815b0f12041c00d83870eb6265a00dc68d000a2154a1b90e7001a4f8420592e3264d0066002800b061a0e040bd800b000a00440dd81b903fa056c00c8a690c1a041a00cc011000a002c1c0800f03fa0c343c48c0f0ac9005e275802a80231c6400780050f12002c0018001002600fca7d911d12f2041c015807f003e1eca007c00b044600140058011002e003c00c80dd020a0784738800903da2e4c180830d066e0ba4852930d21bd00660088017001e0014005810503c239c44988018801f005c008800b0356001400781370316078438c830d275a056c0fe806d251219349b990f1048647944cb401781be4de400287890016006c35b86b112fa005a00dc011000a002c08281e11ce2441c00cc0091542024a008c0050f12002c00c801118e6037c35981e126f200240f6815b03fa1c641868179181e1dcc4cb9583020e4dda00cc98f0d5e002c0028789013e1ad400bc1e101ba0014005800903da054c0d6830d192a00e419b8c97070e0ba40f78054802300143c4800b03c200240ad81ad03fa0c340bc8c0f1835001600c801b000a00442b187690f0e1bb404a91908023006400d800500a21c64005801d0042009c00b933518da0364abf80112af9005e00b800500161a34011897d002226ec52f86c1289e00ca010c0190036001402880210015007600c801b000a0144005801d0043184c9ad401d8032006c010800500a21c6401380250022007433180e91e4200a40ec8a9480530064028800500360d7c0cb805901b21b0a00ec0190036001400883e5080e01441af8021002e002ca96801d0dbe062c0cb93db0d861e840698301169a4902013c0190036008400b80050ea21cd43ab875502de43c436140258032006c00580510e3225e40b4807f010e1304002835f0e2e08fc79089ab132d008e00280510e32002c56b8af914721d5435d401b800a006c011802506d21ad4af7402580a200bc0474023800a006c0138f210042008c014801d0016005c0288025006a00dc2908775170e57bc065833721b61afc0b682a5257e264c5c6403781aa03e409340358042006c0118029003a0094005801718e90096013800b03760092013c00500a2) (q (ReplayFast.packedGroup 4 0x7c405182028017003c00380090bfe000a002c005001e001c0048003002600043c4800b0d1e00544be87ad0e162bea003c005000e26640028789001e001c1d9803b061a00540058079023e2cb2003c011000a07f4003800b001e00340bc803b070e01bc00281fd0016056c3c489970eb6191a003d403001a002c0078005002207f40bc806f0076071c00385291e520522003c0050f120c3438c8011001e003400581fd02f201bc0e3853101fe32bc00b803b070e054c0ab818114de00642c681cf1a16137c0034019800a002c0ad810703a602ca003c00f02f235640034017802e3fac00540178016001400881fd02b64424422400d800a002c0088157061a1c64007800d00760e1c1c080170d4201a4016855100ce19340e782fb2cc1005e008800503fa07fc005815b030d003600280110016054c0ab8019003617e400686b9003a07fc00f8005286e005a00fc6b50d5e0014186800f003e156c2ac8769066e3e549ed401f801600142fc8aef06aa0e1c0ad8719001e1e243b98d2d06c20cb408393db279257fc576401d81720012006c005061a1e246078011000a07f40ff801b0bf2003c005815b001a1acc3b28d2d020e10d404c400d802200140ff801b0bf20064007800b02b6055c186800d01ea007479093af0fa61afc34681071a5a) (ReplayFast.packedGroup 0 0x188007000a07d4005800f000e0024001800101020d9404e8063039a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41451 : (runProg 6 (evenMask 217) (s41451,get4 s41451 0) p41451).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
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
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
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
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h32 h47 h64 h70 h74 h78 h91 h96 h106 h111 h112 h119 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u6 := (R u70 Z228 70)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u70 (R u68 (R u65 Z62 65) 68) 70)
  have good : Claims4 f s41451 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3441,Z7661,(R u1 Z4 1)⟩,⟨Z879,(R (R Z4852 u78 78) u112 112),Z879,Z879⟩,⟨(R Z1734 u42 42),(R Z5691 u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2598,(R Z6672 u64 64),Z2598,Z2598⟩⟩,⟨⟨(R u65 Z213 65),Z3651,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u117 Z1056 117),(R Z5108 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1924,(R Z6114 u74 74),Z1924,Z1924⟩,⟨(R u53 Z2760 53),(R Z7042 u74 74),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z512,Z3881,Z512,Z512⟩,⟨(R Z1229 u96 96),(R (R Z5341 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u106 Z2176 106),Z6310,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2951 57),Z7248,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z705,Z4628,Z705,Z705⟩,⟨Z1476,Z5533,Z1476,Z1476⟩,⟨Z2351,Z6498,Z2351,Z2351⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7464,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3498,Z7701,(R u65 Z29 65)⟩,⟨(R Z913 u66 66),(R Z4895 u78 78),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1788,Z5790,Z1788,Z1788⟩,⟨Z2649,Z6901,Z2649,Z2649⟩⟩,⟨⟨Z302,Z3735,Z302,Z302⟩,⟨Z1103,(R Z5176 u112 112),Z1103,Z1103⟩,⟨(R u70 Z1968 70),(R (R Z6166 u64 64) u74 74),(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R u53 Z2819 53),(R Z7078 u74 74),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4072 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1305,Z5394,Z1305,Z1305⟩,⟨(R u47 Z2202 47),(R Z6346 u64 64),(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨(R u57 Z3002 57),Z7321,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u47 Z721 47),(R (R Z4744 u78 78) u112 112),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1507,Z5586,Z1507,Z1507⟩,⟨(R u47 Z2403 47),Z6538,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3207,Z7518,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3566,(R Z7747 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z966,(R Z4972 u112 112),Z966,Z966⟩,⟨(R u4 Z1827 4),Z5837,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 Z2697 120),Z6937,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨Z334,Z3794,Z334,Z334⟩,⟨Z1134,(R (R Z5239 u32 32) u96 96),Z1134,Z1134⟩,⟨(R (R Z2027 u111 111) u119 119),Z6214,(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨(R u120 (R Z2909 u119 119) 120),(R Z7132 u74 74),(R u120 (R Z2909 u119 119) 120),(R u120 (R Z2909 u119 119) 120)⟩⟩,⟨⟨Z602,(R Z4368 u91 91),Z602,Z602⟩,⟨Z1347,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z1347,Z1347⟩,⟨Z2242,Z6409,Z2242,Z2242⟩,⟨Z3072,(R Z7369 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R Z753 u111 111),(R Z4791 u78 78),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R (R Z5618 u32 32) u96 96) u112 112),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u47 Z2419 47),(R Z6566 u64 64),(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨Z3319,Z7584,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3596,(R Z7836 u64 64),(R u68 Z162 68)⟩,⟨(R u68 Z1002 68),(R Z5022 u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1863 68),Z6061,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2732 53),(R Z6991 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3854,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1177 u119 119),(R Z5293 u112 112),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R Z2078 u112 112),Z6266,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2934 121),Z7191,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4465 u32 32) u96 96),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1436,(R Z5487 u91 91),Z1436,Z1436⟩,⟨(R u47 Z2299 47),Z6454,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨Z3093,(R Z7433 u64 64),Z3093,Z3093⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z4824 u78 78),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1599,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1599,Z1599⟩,⟨(R Z2480 u64 64),(R Z6626 u64 64),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3385,Z7633,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3456,Z7674,(R u1 Z11 1)⟩,⟨Z888,(R Z4858 u78 78),Z888,Z888⟩,⟨(R u106 Z1740 106),Z5719,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2607,(R Z6688 u64 64),Z2607,Z2607⟩⟩,⟨⟨(R u70 Z264 70),Z3689,(R u70 Z264 70),(R u70 Z264 70)⟩,⟨(R u117 Z1064 117),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1949 u6 6),(R Z6129 u74 74),(R Z1949 u6 6),(R Z1949 u6 6)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7057 u74 74),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z520,Z3886,Z520,Z520⟩,⟨(R u57 Z1244 57),(R (R Z5346 u32 32) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u106 (R Z2185 u74 74) 106),Z6318,(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R u121 Z2974 121),Z7260,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u47 Z709 47),(R Z4663 u112 112),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨Z1484,Z5541,Z1484,Z1484⟩,⟨Z2358,Z6510,Z2358,Z2358⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7478 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3505,Z7718,(R u65 Z33 65)⟩,⟨Z917,(R (R Z4908 u32 32) u96 96),Z917,Z917⟩,⟨Z1796,(R Z5797 u112 112),Z1796,Z1796⟩,⟨(R Z2662 u119 119),Z6908,(R Z2662 u119 119),(R Z2662 u119 119)⟩⟩,⟨⟨Z315,Z3756,Z315,Z315⟩,⟨(R u70 Z1110 70),Z5207,(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z1977,Z6176,Z1977,Z1977⟩,⟨(R u120 Z2896 120),(R Z7091 u74 74),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4204 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1316,Z5405,Z1316,Z1316⟩,⟨Z2219,Z6358,Z2219,Z2219⟩,⟨(R u57 Z3012 57),Z7333,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u47 Z725 47),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨Z1517,(R (R Z5595 u32 32) u96 96),Z1517,Z1517⟩,⟨(R u47 Z2407 47),Z6545,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3244,Z7527,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3575,Z7759,(R u4 Z146 4)⟩,⟨Z970,(R (R Z4983 u32 32) u96 96),Z970,Z970⟩,⟨(R u4 Z1834 4),(R Z5851 u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 Z2703 120),(R Z6945 u64 64),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u4 Z351 4),Z3800,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1146,(R (R Z5244 u32 32) u96 96),Z1146,Z1146⟩,⟨Z2032,Z6234,Z2032,Z2032⟩,⟨(R u57 Z2917 57),(R (R Z7144 u64 64) u74 74),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z619,Z4411,Z619,Z619⟩,⟨Z1364,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1364,Z1364⟩,⟨(R Z2266 u42 42),Z6416,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3077 u64 64),Z7399,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z757 u111 111),(R Z4797 u78 78),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1565,(R (R Z5623 u32 32) u96 96),Z1565,Z1565⟩,⟨(R u47 Z2425 47),Z6580,(R u47 Z2425 47),(R u47 Z2425 47)⟩,⟨Z3331,Z7593,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3613,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u68 Z1010 68),Z5035,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1879 53),Z6074,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2739 117),Z7003,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3861,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1181 u119 119),(R Z5313 u91 91),(R Z1181 u119 119),(R Z1181 u119 119)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6276,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2938 121),Z7198,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4520,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1444 u91 91),(R (R Z5493 u91 91) u112 112),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2320,Z6460,Z2320,Z2320⟩,⟨Z3097,Z7439,Z3097,Z3097⟩⟩,⟨⟨Z811,(R (R (R Z4829 u32 32) u78 78) u96 96),Z811,Z811⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5644 u32 32) u96 96),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6634,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3412,Z7643,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3472,(R Z7684 u64 64),(R u1 Z15 1)⟩,⟨Z894,(R Z4874 u78 78),Z894,Z894⟩,⟨(R u106 Z1749 106),Z5730,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2611,(R Z6700 u64 64),Z2611,Z2611⟩⟩,⟨⟨(R u70 (R Z277 u66 66) 70),Z3696,(R u70 (R Z277 u66 66) 70),(R u70 (R Z277 u66 66) 70)⟩,⟨Z1070,(R (R Z5126 u32 32) u96 96),Z1070,Z1070⟩,⟨Z1955,(R Z6138 u74 74),Z1955,Z1955⟩,⟨(R u117 Z2784 117),(R Z7064 u74 74),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z540 u91 91),(R Z3987 u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u121 Z1271 121),(R (R Z5351 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,Z6326,Z2189,Z2189⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7289 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z713,Z4676,Z713,Z713⟩,⟨Z1495,Z5558,Z1495,Z1495⟩,⟨Z2368,(R Z6529 u64 64),Z2368,Z2368⟩,⟨(R Z3181 u64 64),Z7497,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3543,Z7728,(R u4 (R u1 Z39 1) 4)⟩,⟨Z938,Z4938,Z938,Z938⟩,⟨Z1808,Z5816,Z1808,Z1808⟩,⟨Z2669,Z6917,Z2669,Z2669⟩⟩,⟨⟨Z322,Z3778,Z322,Z322⟩,⟨(R u70 Z1116 70),(R (R Z5215 u91 91) u112 112),(R u70 Z1116 70),(R u70 Z1116 70)⟩,⟨Z1990,Z6190,Z1990,Z1990⟩,⟨(R u120 Z2901 120),(R (R Z7117 u64 64) u74 74),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u68 Z577 68),Z4291,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1335 u74 74),(R Z5423 u91 91),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨Z2230,Z6370,Z2230,Z2230⟩,⟨(R u121 Z3026 121),Z7343,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z736,(R Z4768 u78 78),Z736,Z736⟩,⟨(R Z1526 u32 32),(R (R Z5600 u32 32) u96 96),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u47 Z2411 47),Z6550,(R u47 Z2411 47),(R u47 Z2411 47)⟩,⟨(R (R Z3261 u111 111) u119 119),Z7567,(R (R Z3261 u111 111) u119 119),(R (R Z3261 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3583,Z7782,(R u4 Z153 4)⟩,⟨(R u4 Z980 4),(R (R Z4988 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1848 68),(R Z6030 u74 74),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 Z2710 120),Z6965,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u68 Z365 68),Z3808,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1157,(R Z5261 u112 112),Z1157,Z1157⟩,⟨(R Z2055 u56 56),Z6246,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2926 57),(R (R Z7169 u64 64) u74 74),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z623,(R (R Z4440 u32 32) u96 96),Z623,Z623⟩,⟨Z1396,(R Z5456 u91 91),Z1396,Z1396⟩,⟨(R u106 Z2271 106),Z6428,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3085,Z7412,Z3085,Z3085⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4805 u78 78) u91 91),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1569,(R (R Z5627 u32 32) u96 96),Z1569,Z1569⟩,⟨(R u47 Z2458 47),(R Z6598 u64 64),(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨Z3351,Z7600,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),Z3637,(R u68 (R Z174 u66 66) 68),(R u68 (R Z174 u66 66) 68)⟩,⟨(R u68 Z1016 68),(R (R Z5060 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1905 117),Z6088,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2748 117),(R Z7015 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3873,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1206 u32 32) u56 56),(R (R Z5320 u91 91) u112 112),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u121 Z2123 121),(R Z6290 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2942 121),Z7223,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z658,Z4544,Z658,Z658⟩,⟨Z1450,(R (R Z5513 u32 32) u96 96),Z1450,Z1450⟩,⟨Z2339,Z6472,Z2339,Z2339⟩,⟨Z3101,Z7447,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1674 1),(R (R Z5651 u32 32) u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6652 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3418,Z7647,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3489,Z7693,(R u65 Z24 65)⟩,⟨Z901,(R (R Z4888 u78 78) u112 112),Z901,Z901⟩,⟨Z1765,(R Z5736 u112 112),Z1765,Z1765⟩,⟨Z2635,(R Z6885 u74 74),Z2635,Z2635⟩⟩,⟨⟨Z289,Z3729,Z289,Z289⟩,⟨Z1098,Z5159,Z1098,Z1098⟩,⟨Z1962,(R Z6150 u74 74),Z1962,Z1962⟩,⟨(R u117 Z2788 117),(R Z7072 u74 74),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4008 u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1288,(R Z5383 u112 112),Z1288,Z1288⟩,⟨(R u47 Z2194 47),Z6334,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7301,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z717,Z4708,Z717,Z717⟩,⟨Z1499,(R Z5566 u112 112),Z1499,Z1499⟩,⟨Z2382,Z6533,Z2382,Z2382⟩,⟨Z3197,Z7508,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3548,Z7736,(R u4 (R u1 Z91 1) 4)⟩,⟨Z947,(R Z4960 u91 91),Z947,Z947⟩,⟨Z1816,Z5823,Z1816,Z1816⟩,⟨Z2690,Z6928,Z2690,Z2690⟩⟩,⟨⟨Z329,Z3786,Z329,Z329⟩,⟨(R u70 Z1121 70),Z5227,(R u70 Z1121 70),(R u70 Z1121 70)⟩,⟨Z2010,Z6202,Z2010,Z2010⟩,⟨(R u120 Z2905 120),(R Z7124 u74 74),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4328 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1339 u74 74),(R (R (R Z5431 u32 32) u91 91) u96 96),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R Z2238 u111 111),Z6394,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z3037 121),Z7356,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z743,(R (R Z4784 u78 78) u91 91),Z743,Z743⟩,⟨Z1544,(R (R Z5605 u32 32) u96 96),Z1544,Z1544⟩,⟨(R u47 Z2415 47),Z6561,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨(R u120 Z3295 120),Z7576,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3591,(R Z7790 u64 64),(R u4 Z157 4)⟩,⟨(R u4 Z987 4),Z5004,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1857 68),Z6046,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2725 53),(R Z6981 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u70 (R u68 Z372 68) 70),Z3835,(R u70 (R u68 Z372 68) 70),(R u70 (R u68 Z372 68) 70)⟩,⟨Z1163,Z5284,Z1163,Z1163⟩,⟨(R u120 Z2062 120),Z6256,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2930 121),Z7179,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z640,(R (R Z4452 u32 32) u96 96),Z640,Z640⟩,⟨Z1418,(R (R Z5481 u91 91) u112 112),Z1418,Z1418⟩,⟨(R u106 Z2282 106),(R Z6446 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3089,Z7423,Z3089,Z3089⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4812 u78 78) u91 91),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1573,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1573,Z1573⟩,⟨Z2465,Z6608,Z2465,Z2465⟩,⟨Z3357,Z7608,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z206 65) 70),Z3644,(R u70 (R u65 Z206 65) 70),(R u70 (R u65 Z206 65) 70)⟩,⟨(R u53 Z1032 53),(R Z5090 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1913 117),(R Z6102 u74 74),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R (R u117 Z2752 117) u119 119),(R Z7026 u64 64),(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩⟩,⟨⟨(R Z462 u42 42),Z3877,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u120 Z1215 120),Z5332,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u106 Z2163 106),Z6298,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z2946,Z7238,Z2946,Z2946⟩⟩,⟨⟨Z665,Z4604,Z665,Z665⟩,⟨Z1472,(R (R Z5518 u32 32) u96 96),Z1472,Z1472⟩,⟨Z2346,(R Z6490 u64 64),Z2346,Z2346⟩,⟨Z3105,Z7455,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4842 u78 78) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1700 65),(R Z5680 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2579,Z6660,Z2579,Z2579⟩,⟨Z3425,Z7654,Z3425,Z3425⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3443,Z7663,(R u1 Z5 1)⟩,⟨Z882,(R Z4854 u78 78),Z882,Z882⟩,⟨Z1735,(R Z5692 u112 112),Z1735,Z1735⟩,⟨Z2599,Z6674,Z2599,Z2599⟩⟩,⟨⟨(R u65 Z214 65),Z3674,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u117 Z1058 117),(R (R Z5116 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1945,(R Z6118 u74 74),Z1945,Z1945⟩,⟨(R u53 Z2761 53),(R Z7044 u74 74),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z514,Z3882,Z514,Z514⟩,⟨Z1235,(R (R Z5343 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u106 Z2179 106),Z6312,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z2953 57),Z7253,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z706,Z4644,Z706,Z706⟩,⟨Z1478,Z5534,Z1478,Z1478⟩,⟨Z2352,Z6500,Z2352,Z2352⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7474,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3500,(R Z7704 u64 64),(R u65 Z30 65)⟩,⟨(R Z914 u66 66),(R Z4902 u78 78),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1789,Z5794,Z1789,Z1789⟩,⟨Z2659,Z6902,Z2659,Z2659⟩⟩,⟨⟨Z303,Z3739,Z303,Z303⟩,⟨(R u70 Z1105 70),Z5194,(R u70 Z1105 70),(R u70 Z1105 70)⟩,⟨(R u70 Z1969 70),(R (R Z6168 u64 64) u74 74),(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨(R u53 Z2820 53),(R (R Z7081 u64 64) u74 74),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4080,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1310,Z5395,Z1310,Z1310⟩,⟨Z2204,(R Z6348 u64 64),Z2204,Z2204⟩,⟨(R u57 Z3003 57),Z7326,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z722,(R Z4748 u78 78),Z722,Z722⟩,⟨Z1508,(R (R Z5589 u32 32) u96 96),Z1508,Z1508⟩,⟨(R u47 Z2404 47),Z6541,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3209,Z7520,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3568,(R Z7753 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z967 u91 91),(R (R Z4979 u32 32) u96 96),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1828 4),(R Z5842 u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 Z2699 120),Z6940,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u4 Z339 4),Z3795,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1135,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1135,Z1135⟩,⟨(R (R Z2028 u111 111) u119 119),Z6218,(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨(R u120 (R Z2910 u119 119) 120),(R Z7133 u74 74),(R u120 (R Z2910 u119 119) 120),(R u120 (R Z2910 u119 119) 120)⟩⟩,⟨⟨Z603,(R (R Z4372 u32 32) u96 96),Z603,Z603⟩,⟨Z1349,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1349,Z1349⟩,⟨Z2247,Z6410,Z2247,Z2247⟩,⟨(R Z3073 u64 64),Z7373,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z754 u111 111),(R Z4793 u78 78),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5619 u32 32) u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u47 Z2420 47),(R Z6568 u64 64),(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨Z3323,Z7586,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3599,(R Z7839 u64 64),(R u68 Z163 68)⟩,⟨(R u68 Z1004 68),Z5028,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1864 68),Z6062,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2735 53),Z6992,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z387,Z3858,Z387,Z387⟩,⟨(R Z1178 u119 119),(R Z5296 u112 112),(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨Z2083,Z6270,Z2083,Z2083⟩,⟨(R u121 Z2935 121),Z7192,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4467 u32 32) u96 96),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5488 u91 91) u112 112),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u47 Z2306 47),Z6455,(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3094,Z7434,Z3094,Z3094⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z4825 u78 78),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5640 u32 32) u96 96),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2507,(R Z6628 u64 64),Z2507,Z2507⟩,⟨Z3386,Z7639,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3469,Z7676,(R u1 Z12 1)⟩,⟨Z890,(R Z4868 u78 78),Z890,Z890⟩,⟨(R u106 Z1743 106),Z5723,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2608,Z6694,Z2608,Z2608⟩⟩,⟨⟨(R u70 Z270 70),Z3691,(R u70 Z270 70),(R u70 Z270 70)⟩,⟨(R u117 Z1065 117),(R (R Z5121 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1951,(R Z6130 u74 74),Z1951,Z1951⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7058 u74 74),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z523,Z3950,Z523,Z523⟩,⟨(R u57 Z1248 57),(R (R Z5347 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 (R Z2186 u74 74) 106),Z6320,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7261,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z710,(R Z4668 u112 112),Z710,Z710⟩,⟨Z1485,Z5551,Z1485,Z1485⟩,⟨Z2362,Z6512,Z2362,Z2362⟩,⟨Z3158,Z7479,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3506,Z7719,(R (R u65 Z34 65) u66 66)⟩,⟨Z926,Z4921,Z926,Z926⟩,⟨Z1802,(R Z5800 u112 112),Z1802,Z1802⟩,⟨(R Z2665 u119 119),Z6912,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨Z316,Z3762,Z316,Z316⟩,⟨Z1113,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1113,Z1113⟩,⟨(R u47 Z1982 47),Z6178,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u120 Z2897 120),(R Z7096 u74 74),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u4 Z563 4),Z4220,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1319,Z5409,Z1319,Z1319⟩,⟨Z2223,Z6361,Z2223,Z2223⟩,⟨(R u57 Z3013 57),Z7337,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z732,(R (R Z4761 u78 78) u112 112),Z732,Z732⟩,⟨Z1518,(R (R Z5596 u32 32) u96 96),Z1518,Z1518⟩,⟨(R u47 Z2408 47),Z6546,(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨(R (R Z3258 u111 111) u119 119),(R Z7530 u64 64),(R (R Z3258 u111 111) u119 119),(R (R Z3258 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3577,(R Z7762 u64 64),(R u4 Z147 4)⟩,⟨(R u4 Z973 4),(R (R (R Z4984 u32 32) u96 96) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1836 4),(R Z5852 u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 Z2705 120),(R Z6958 u64 64),(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u4 Z352 4),Z3801,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1148,(R (R Z5245 u32 32) u96 96),Z1148,Z1148⟩,⟨(R Z2051 u56 56),Z6236,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u57 Z2918 57),(R (R Z7151 u64 64) u74 74),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z620,(R (R Z4424 u32 32) u96 96),Z620,Z620⟩,⟨Z1365,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1365,Z1365⟩,⟨Z2267,Z6418,Z2267,Z2267⟩,⟨(R Z3078 u64 64),Z7400,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z758,(R (R Z4799 u78 78) u91 91),Z758,Z758⟩,⟨Z1566,(R (R Z5624 u32 32) u96 96),Z1566,Z1566⟩,⟨(R u47 Z2426 47),Z6586,(R u47 Z2426 47),(R u47 Z2426 47)⟩,⟨Z3337,Z7595,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3620,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u68 Z1012 68),(R Z5036 u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1885 53),Z6078,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2740 117),Z7004,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3862,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1182,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1182,Z1182⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6278,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2939 121),(R Z7201 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z653,(R Z4528 u112 112),Z653,Z653⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z5509 u32 32) u96 96),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2326,Z6462,Z2326,Z2326⟩,⟨Z3098,Z7440,Z3098,Z3098⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,(R (R Z5645 u32 32) u96 96),Z1659,Z1659⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6638,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3413,Z7644,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3475,(R Z7687 u64 64),(R u1 Z16 1)⟩,⟨Z895,(R Z4875 u78 78),Z895,Z895⟩,⟨(R u106 Z1752 106),Z5731,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2613,(R Z6710 u64 64),Z2613,Z2613⟩⟩,⟨⟨(R (R u70 (R Z279 u66 66) 70) u78 78),Z3725,(R (R u70 (R Z279 u66 66) 70) u78 78),(R (R u70 (R Z279 u66 66) 70) u78 78)⟩,⟨Z1076,Z5130,Z1076,Z1076⟩,⟨(R u70 Z1957 70),(R Z6142 u74 74),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u117 Z2785 117),(R (R Z7067 u64 64) u74 74),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z541,(R (R Z3992 u78 78) u91 91),Z541,Z541⟩,⟨(R u121 Z1279 121),Z5368,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u47 Z2190 47),Z6328,(R u47 Z2190 47),(R u47 Z2190 47)⟩,⟨(R u121 Z2979 121),Z7296,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u47 Z714 47),Z4692,(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1496,(R Z5559 u112 112),Z1496,Z1496⟩,⟨(R Z2370 u42 42),(R Z6530 u64 64),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R Z3182 u64 64),Z7501,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3545,(R Z7729 u64 64),Z88⟩,⟨Z940,(R (R Z4939 u32 32) u96 96),Z940,Z940⟩,⟨Z1813,(R Z5817 u112 112),Z1813,Z1813⟩,⟨Z2675,Z6921,Z2675,Z2675⟩⟩,⟨⟨Z323,Z3780,Z323,Z323⟩,⟨(R u70 Z1118 70),(R Z5217 u91 91),(R u70 Z1118 70),(R u70 Z1118 70)⟩,⟨(R u47 Z1995 47),Z6193,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u120 Z2902 120),(R Z7118 u74 74),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u68 Z580 68),Z4296,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1336,(R (R Z5424 u91 91) u112 112),Z1336,Z1336⟩,⟨Z2235,Z6374,Z2235,Z2235⟩,⟨(R u121 Z3027 121),Z7349,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z737,(R (R (R Z4771 u32 32) u78 78) u96 96),Z737,Z737⟩,⟨Z1531,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1531,Z1531⟩,⟨(R u47 Z2412 47),Z6553,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨(R (R Z3263 u111 111) u119 119),Z7568,(R (R Z3263 u111 111) u119 119),(R (R Z3263 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3585,Z7783,(R u4 Z154 4)⟩,⟨(R u4 Z982 4),(R (R Z4989 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1851 68),Z6034,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2716,(R Z6970 u64 64),Z2716,Z2716⟩⟩,⟨⟨(R u68 Z366 68),Z3823,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1158,Z5263,Z1158,Z1158⟩,⟨(R Z2056 u56 56),Z6250,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2927 57),Z7173,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z637,(R (R (R Z4441 u32 32) u96 96) u112 112),Z637,Z637⟩,⟨Z1397,(R (R Z5457 u91 91) u112 112),Z1397,Z1397⟩,⟨(R u106 Z2272 106),Z6430,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3086,Z7414,Z3086,Z3086⟩⟩,⟨⟨Z780,(R (R (R Z4806 u78 78) u91 91) u112 112),Z780,Z780⟩,⟨Z1570,(R (R Z5629 u32 32) u96 96),Z1570,Z1570⟩,⟨(R u47 Z2459 47),(R Z6600 u64 64),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3352,Z7601,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z175,Z3639,Z175,Z175⟩,⟨Z1018,(R Z5066 u112 112),Z1018,Z1018⟩,⟨(R u117 Z1907 117),Z6094,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2749 117),Z7018,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3874,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5326 u91 91),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u121 Z2125 121),(R Z6292 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2943 121),(R Z7226 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z659,Z4552,Z659,Z659⟩,⟨Z1469,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1469,Z1469⟩,⟨(R Z2342 u111 111),Z6478,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3102,Z7448,Z3102,Z3102⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),(R (R Z5652 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6654,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3420,Z7648,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,(R Z7696 u64 64),(R u65 Z25 65)⟩,⟨Z905,(R Z4889 u78 78),Z905,Z905⟩,⟨Z1770,(R Z5737 u112 112),Z1770,Z1770⟩,⟨Z2639,(R Z6886 u74 74),Z2639,Z2639⟩⟩,⟨⟨Z290,Z3730,Z290,Z290⟩,⟨(R Z1100 u6 6),Z5164,(R Z1100 u6 6),(R Z1100 u6 6)⟩,⟨(R u70 Z1963 70),(R Z6154 u74 74),(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨(R u117 Z2789 117),(R Z7073 u74 74),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z546,(R Z4016 u78 78),Z546,Z546⟩,⟨Z1299,Z5387,Z1299,Z1299⟩,⟨(R u47 Z2195 47),Z6336,(R u47 Z2195 47),(R u47 Z2195 47)⟩,⟨Z2999,Z7302,Z2999,Z2999⟩⟩,⟨⟨(R u47 Z718 47),Z4727,(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1500,(R Z5570 u112 112),Z1500,Z1500⟩,⟨(R u106 Z2391 106),Z6534,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3200,Z7510,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3550,Z7737,(R u4 (R u1 Z92 1) 4)⟩,⟨Z950,(R (R Z4966 u32 32) u96 96),Z950,Z950⟩,⟨Z1818,Z5827,Z1818,Z1818⟩,⟨(R Z2692 u56 56),Z6934,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨Z330,Z3787,Z330,Z330⟩,⟨(R u70 Z1122 70),(R Z5228 u112 112),(R u70 Z1122 70),(R u70 Z1122 70)⟩,⟨Z2016,Z6206,Z2016,Z2016⟩,⟨(R u120 (R Z2906 u119 119) 120),(R (R Z7127 u64 64) u74 74),(R u120 (R Z2906 u119 119) 120),(R u120 (R Z2906 u119 119) 120)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4340 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1340 u74 74),(R (R (R Z5432 u32 32) u91 91) u96 96),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2239,(R Z6398 u64 64),Z2239,Z2239⟩,⟨(R u121 Z3039 121),Z7358,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z745,(R Z4785 u78 78),Z745,Z745⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5606 u32 32) u96 96),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u47 Z2416 47),Z6562,(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨(R u120 Z3301 120),(R Z7577 u64 64),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3593,(R Z7793 u64 64),(R u4 Z158 4)⟩,⟨(R u4 Z989 4),(R Z5005 u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1859 68),Z6050,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2726 53),Z6982,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u70 (R u68 Z373 68) 70),Z3837,(R u70 (R u68 Z373 68) 70),(R u70 (R u68 Z373 68) 70)⟩,⟨Z1166,(R Z5285 u112 112),Z1166,Z1166⟩,⟨(R u120 Z2066 120),Z6258,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2931 121),Z7184,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z641,(R (R Z4459 u32 32) u96 96),Z641,Z641⟩,⟨(R Z1419 u32 32),(R Z5482 u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u106 Z2284 106),(R Z6448 u64 64),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3090,Z7424,Z3090,Z3090⟩⟩,⟨⟨(R Z784 u32 32),(R (R (R Z4813 u32 32) u78 78) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1593,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1593,Z1593⟩,⟨Z2467,Z6610,Z2467,Z2467⟩,⟨Z3359,Z7612,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z207 65) 70),Z3645,(R u70 (R u65 Z207 65) 70),(R u70 (R u65 Z207 65) 70)⟩,⟨(R u53 Z1036 53),(R Z5094 u91 91),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u117 Z1914 117),(R Z6106 u74 74),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2753,(R Z7030 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R Z464 u42 42),Z3878,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u120 Z1218 120),(R Z5333 u112 112),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u106 Z2164 106),Z6302,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2947 57),Z7239,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z668,Z4612,Z668,Z668⟩,⟨Z1473,(R (R Z5519 u32 32) u96 96),Z1473,Z1473⟩,⟨(R Z2347 u111 111),(R Z6492 u64 64),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7456,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z859,(R Z4843 u78 78),Z859,Z859⟩,⟨(R u65 Z1703 65),Z5685,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2581,Z6666,Z2581,Z2581⟩,⟨Z3427,Z7655,Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3445,(R Z7666 u64 64),(R u1 Z7 1)⟩,⟨Z885,(R Z4856 u78 78),Z885,Z885⟩,⟨(R Z1736 u42 42),Z5717,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2601,Z6682,Z2601,Z2601⟩⟩,⟨⟨(R u65 Z218 65),Z3675,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u117 Z1059 117),(R (R Z5118 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1946 u6 6),(R Z6122 u74 74),(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨(R u53 Z2762 53),(R Z7049 u74 74),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z515,Z3883,Z515,Z515⟩,⟨(R u57 Z1239 57),(R (R Z5344 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2183 106),Z6314,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z2955 57),(R Z7256 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z707,(R Z4649 u112 112),Z707,Z707⟩,⟨Z1479,(R Z5535 u112 112),Z1479,Z1479⟩,⟨Z2356,Z6502,Z2356,Z2356⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7475,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3501,Z7714,(R u65 Z31 65)⟩,⟨(R Z915 u66 66),(R Z4903 u78 78),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1790,Z5795,Z1790,Z1790⟩,⟨(R Z2660 u119 119),Z6906,(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨Z306,Z3749,Z306,Z306⟩,⟨Z1107,(R (R Z5195 u32 32) u96 96),Z1107,Z1107⟩,⟨(R u70 Z1970 70),Z6170,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨(R u53 Z2821 53),(R Z7083 u74 74),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4140 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1311,Z5396,Z1311,Z1311⟩,⟨(R u47 Z2207 47),Z6350,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 Z3010 57),Z7328,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u47 Z723 47),(R Z4752 u78 78),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1509,(R (R Z5590 u32 32) u96 96),Z1509,Z1509⟩,⟨(R u47 Z2405 47),Z6542,(R u47 Z2405 47),(R u47 Z2405 47)⟩,⟨Z3211,Z7525,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3569,Z7754,(R u4 Z144 4)⟩,⟨(R Z968 u91 91),(R (R Z4980 u32 32) u96 96),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1831 4),(R Z5845 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2700,Z6941,Z2700,Z2700⟩⟩,⟨⟨(R u4 Z340 4),Z3797,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1137,(R (R Z5241 u32 32) u96 96),Z1137,Z1137⟩,⟨(R (R Z2029 u111 111) u119 119),Z6226,(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨(R u57 Z2914 57),(R (R Z7136 u64 64) u74 74),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z609,Z4380,Z609,Z609⟩,⟨Z1358,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1358,Z1358⟩,⟨Z2248,Z6412,Z2248,Z2248⟩,⟨(R Z3074 u64 64),Z7384,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z755 u111 111),(R Z4794 u78 78),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1553,(R (R Z5620 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u47 Z2421 47),Z6570,(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨Z3325,(R Z7587 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3601,(R Z7845 u64 64),(R u68 Z168 68)⟩,⟨(R u68 Z1006 68),(R Z5029 u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1871,Z6068,Z1871,Z1871⟩,⟨(R u53 Z2736 53),Z6997,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3859,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1179 u119 119),(R Z5297 u112 112),(R Z1179 u119 119),(R Z1179 u119 119)⟩,⟨(R u57 Z2095 57),Z6272,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2936 121),Z7193,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z648 u78 78),(R (R Z4468 u32 32) u96 96),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R Z5489 u91 91) u112 112),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R u47 Z2308 47),Z6456,(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨Z3095,Z7435,Z3095,Z3095⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R (R Z4826 u32 32) u78 78) u96 96),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5641 u32 32) u96 96),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6630,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3388,Z7641,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3470,(R Z7677 u64 64),(R u1 Z13 1)⟩,⟨Z891,(R (R Z4869 u78 78) u112 112),Z891,Z891⟩,⟨Z1744,Z5724,Z1744,Z1744⟩,⟨Z2609,Z6696,Z2609,Z2609⟩⟩,⟨⟨(R (R u70 (R Z275 u66 66) 70) u78 78),Z3692,(R (R u70 (R Z275 u66 66) 70) u78 78),(R (R u70 (R Z275 u66 66) 70) u78 78)⟩,⟨(R u117 Z1067 117),(R (R Z5122 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1952,(R Z6134 u74 74),Z1952,Z1952⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7059 u74 74),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z526,Z3954,Z526,Z526⟩,⟨(R u121 Z1268 121),(R (R Z5349 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 (R Z2187 u74 74) 106),Z6322,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u121 Z2976 121),(R Z7264 u64 64),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z711,(R Z4669 u112 112),Z711,Z711⟩,⟨Z1487,(R Z5552 u112 112),Z1487,Z1487⟩,⟨Z2363,Z6514,Z2363,Z2363⟩,⟨(R Z3179 u64 64),(R Z7482 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3531,(R Z7722 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z930,Z4931,Z930,Z930⟩,⟨Z1803,(R Z5801 u112 112),Z1803,Z1803⟩,⟨Z2666,Z6913,Z2666,Z2666⟩⟩,⟨⟨Z317,Z3763,Z317,Z317⟩,⟨(R u70 Z1114 70),(R Z5213 u91 91),(R u70 Z1114 70),(R u70 Z1114 70)⟩,⟨Z1984,Z6182,Z1984,Z1984⟩,⟨(R u120 Z2899 120),(R Z7107 u74 74),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4264 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1325,Z5417,Z1325,Z1325⟩,⟨Z2224,Z6362,Z2224,Z2224⟩,⟨(R u57 Z3014 57),Z7339,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z733,(R Z4765 u78 78),Z733,Z733⟩,⟨Z1519,(R (R Z5597 u32 32) u96 96),Z1519,Z1519⟩,⟨(R u47 Z2409 47),Z6548,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨(R Z3259 u119 119),Z7535,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3579,(R Z7765 u64 64),(R u4 Z149 4)⟩,⟨(R u4 Z976 4),(R (R Z4985 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1837 4),Z5903,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2706,Z6960,Z2706,Z2706⟩⟩,⟨⟨(R u4 Z353 4),Z3803,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1151,(R (R Z5246 u32 32) u96 96),Z1151,Z1151⟩,⟨Z2052,Z6238,Z2052,Z2052⟩,⟨(R u57 Z2920 57),(R Z7159 u74 74),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z621,(R (R Z4428 u32 32) u96 96),Z621,Z621⟩,⟨Z1367,(R (R Z5447 u91 91) u112 112),Z1367,Z1367⟩,⟨(R Z2268 u42 42),Z6422,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3083,Z7401,Z3083,Z3083⟩⟩,⟨⟨Z762,(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),Z762,Z762⟩,⟨Z1567,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1567,Z1567⟩,⟨(R u47 Z2455 47),Z6588,(R u47 Z2455 47),(R u47 Z2455 47)⟩,⟨Z3339,(R Z7596 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3632,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z1013 68),(R Z5041 u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1900 117),Z6080,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2741 117),Z7005,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3866,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1203 u32 32),(R Z5315 u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6280,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2940 121),Z7217,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z655,Z4532,Z655,Z655⟩,⟨(R Z1446 u96 96),(R (R Z5510 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2328,Z6466,Z2328,Z2328⟩,⟨Z3099,(R Z7443 u64 64),Z3099,Z3099⟩⟩,⟨⟨Z833,(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112),Z833,Z833⟩,⟨(R u1 Z1663 1),(R (R Z5646 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6646,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3415,Z7645,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3486,Z7688,(R u1 Z17 1)⟩,⟨Z897,(R (R Z4876 u78 78) u112 112),Z897,Z897⟩,⟨(R u106 Z1755 106),(R Z5732 u112 112),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2623,(R Z6712 u64 64),Z2623,Z2623⟩⟩,⟨⟨(R (R u70 (R Z280 u66 66) 70) u78 78),Z3726,(R (R u70 (R Z280 u66 66) 70) u78 78),(R (R u70 (R Z280 u66 66) 70) u78 78)⟩,⟨Z1087,(R Z5131 u112 112),Z1087,Z1087⟩,⟨(R u70 Z1959 70),(R Z6146 u74 74),(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u117 Z2786 117),(R Z7068 u74 74),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z543 u91 91),(R Z3996 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u121 Z1280 121),Z5371,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2191,Z6330,Z2191,Z2191⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7297,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u47 Z715 47),Z4699,(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1497,Z5564,Z1497,Z1497⟩,⟨(R u106 Z2379 106),(R Z6531 u64 64),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3183,Z7502,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3546,Z7734,(R u4 (R u1 Z89 1) 4)⟩,⟨Z941,Z4951,Z941,Z941⟩,⟨Z1814,(R Z5821 u112 112),Z1814,Z1814⟩,⟨Z2681,Z6922,Z2681,Z2681⟩⟩,⟨⟨Z327,Z3782,Z327,Z327⟩,⟨(R u70 Z1119 70),(R Z5221 u91 91),(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨Z2004,Z6194,Z2004,Z2004⟩,⟨(R u120 Z2903 120),(R Z7119 u74 74),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u68 Z581 68),Z4303,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1337 u74 74),(R Z5426 u91 91),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R Z2236 u111 111),Z6378,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z3028 121),(R Z7352 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z739,(R Z4773 u78 78),Z739,Z739⟩,⟨Z1533,(R (R Z5602 u32 32) u96 96),Z1533,Z1533⟩,⟨(R u47 Z2413 47),Z6554,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3291,Z7572,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3586,(R Z7786 u64 64),(R u4 Z155 4)⟩,⟨(R u4 Z984 4),(R (R Z4990 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1853 68),Z6038,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2721 53),Z6972,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3830,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1160,Z5267,Z1160,Z1160⟩,⟨(R u120 Z2059 120),Z6253,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2928 57),Z7177,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z638,(R (R (R Z4443 u32 32) u96 96) u112 112),Z638,Z638⟩,⟨Z1398,(R Z5473 u91 91),Z1398,Z1398⟩,⟨Z2276,Z6434,Z2276,Z2276⟩,⟨Z3087,Z7419,Z3087,Z3087⟩⟩,⟨⟨(R Z781 u32 32),(R (R Z4808 u78 78) u91 91),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1571,(R (R Z5630 u32 32) u96 96),Z1571,Z1571⟩,⟨(R u47 Z2461 47),Z6602,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3353,(R Z7604 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3641,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1023,(R (R Z5075 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u117 Z1909 117),(R Z6098 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2750 117),(R Z7021 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z436 u74 74),Z3875,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z5327 u32 32) u96 96),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u121 Z2126 121),Z6294,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2944 121),Z7228,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z662,(R Z4596 u112 112),Z662,Z662⟩,⟨Z1470,(R (R Z5515 u32 32) u96 96),Z1470,Z1470⟩,⟨(R Z2344 u111 111),Z6480,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3103,Z7449,Z3103,Z3103⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),(R Z5656 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,Z6656,Z2560,Z2560⟩,⟨Z3422,Z7650,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3493,Z7699,(R u65 Z26 65)⟩,⟨Z908,(R Z4892 u78 78),Z908,Z908⟩,⟨Z1782,Z5752,Z1782,Z1782⟩,⟨Z2647,(R Z6891 u74 74),Z2647,Z2647⟩⟩,⟨⟨Z291,Z3732,Z291,Z291⟩,⟨(R Z1101 u6 6),(R Z5165 u112 112),(R Z1101 u6 6),(R Z1101 u6 6)⟩,⟨(R u70 Z1965 70),(R Z6156 u74 74),(R u70 Z1965 70),(R u70 Z1965 70)⟩,⟨(R u53 Z2817 53),(R Z7076 u74 74),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4032 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1300,Z5389,Z1300,Z1300⟩,⟨(R u47 Z2196 47),Z6342,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z3000 57),Z7303,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z719,Z4732,Z719,Z719⟩,⟨Z1505,(R Z5571 u112 112),Z1505,Z1505⟩,⟨(R (R Z2398 u78 78) u112 112),Z6536,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3205,(R Z7511 u64 64),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3563,Z7739,(R u68 (R u65 Z115 65) 68)⟩,⟨Z956,Z4968,Z956,Z956⟩,⟨(R u4 Z1822 4),Z5835,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 Z2693 120),Z6935,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z332,Z3789,Z332,Z332⟩,⟨Z1124,(R (R Z5236 u32 32) u96 96),Z1124,Z1124⟩,⟨(R (R Z2024 u111 111) u119 119),Z6210,(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨(R u120 (R Z2907 u119 119) 120),(R Z7128 u74 74),(R u120 (R Z2907 u119 119) 120),(R u120 (R Z2907 u119 119) 120)⟩⟩,⟨⟨(R Z595 u74 74),(R (R Z4344 u91 91) u112 112),(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1343,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1343,Z1343⟩,⟨(R Z2240 u111 111),Z6402,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3050 u91 91),(R Z7361 u64 64),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z748,(R (R (R Z4786 u32 32) u78 78) u96 96),Z748,Z748⟩,⟨(R Z1548 u96 96),(R (R Z5607 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u47 Z2417 47),Z6564,(R u47 Z2417 47),(R u47 Z2417 47)⟩,⟨(R (R Z3313 u96 96) u112 112),Z7578,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3594,Z7819,(R u68 Z160 68)⟩,⟨(R u4 Z990 4),Z5011,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1860 68),Z6054,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2729 53),Z6983,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3839,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1169,Z5291,Z1169,Z1169⟩,⟨(R u120 Z2068 120),Z6260,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2932 121),(R Z7187 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z644,(R (R Z4460 u32 32) u96 96),Z644,Z644⟩,⟨(R Z1420 u32 32),(R Z5483 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2293 u112 112),Z6450,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3091,Z7428,Z3091,Z3091⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4814 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1594,(R (R (R Z5635 u32 32) u96 96) u112 112),Z1594,Z1594⟩,⟨Z2469,Z6614,Z2469,Z2469⟩,⟨Z3382,Z7619,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z208 65) 70),Z3647,(R u70 (R u65 Z208 65) 70),(R u70 (R u65 Z208 65) 70)⟩,⟨(R u53 Z1038 53),(R (R Z5095 u91 91) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1917 117),(R Z6110 u74 74),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2758 53),(R Z7036 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z466 u42 42),Z3879,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u120 Z1221 120),Z5339,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u106 Z2173 106),Z6306,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2948 57),Z7242,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z671,Z4616,Z671,Z671⟩,⟨Z1474,(R (R Z5520 u32 32) u96 96),Z1474,Z1474⟩,⟨Z2348,Z6493,Z2348,Z2348⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7457,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z864,(R Z4848 u78 78),Z864,Z864⟩,⟨Z1706,Z5686,Z1706,Z1706⟩,⟨Z2582,Z6668,Z2582,Z2582⟩,⟨Z3428,Z7656,Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3446,(R Z7672 u64 64),(R u1 Z9 1)⟩,⟨Z887,(R Z4857 u78 78),Z887,Z887⟩,⟨(R Z1738 u42 42),(R Z5718 u112 112),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2602,(R Z6686 u64 64),Z2602,Z2602⟩⟩,⟨⟨(R u65 Z219 65),Z3677,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u117 Z1062 117),(R (R Z5119 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1948 u6 6),(R Z6126 u74 74),(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R u53 Z2763 53),(R Z7053 u74 74),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z517,Z3884,Z517,Z517⟩,⟨(R u57 Z1242 57),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 (R Z2184 u74 74) 106),Z6316,(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R u121 Z2973 121),Z7259,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z708,(R Z4652 u112 112),Z708,Z708⟩,⟨Z1481,Z5540,Z1481,Z1481⟩,⟨Z2357,Z6506,Z2357,Z2357⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7477,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3503,(R Z7717 u64 64),(R u65 Z32 65)⟩,⟨(R Z916 u66 66),Z4904,(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z1791,(R Z5796 u112 112),Z1791,Z1791⟩,⟨(R Z2661 u119 119),Z6907,(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨Z307,Z3750,Z307,Z307⟩,⟨(R u70 Z1108 70),(R Z5201 u112 112),(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨Z1971,Z6174,Z1971,Z1971⟩,⟨(R u53 Z2822 53),(R Z7089 u74 74),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4196 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1315,(R Z5402 u112 112),Z1315,Z1315⟩,⟨Z2217,Z6354,Z2217,Z2217⟩,⟨(R u57 Z3011 57),Z7332,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u47 Z724 47),(R (R Z4753 u78 78) u91 91),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1510,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1510,Z1510⟩,⟨(R u47 Z2406 47),Z6544,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨(R Z3233 u64 64),Z7526,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3572,(R Z7758 u64 64),(R u4 Z145 4)⟩,⟨(R Z969 u91 91),(R (R Z4982 u32 32) u96 96),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1833 4),(R Z5846 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2701,Z6942,Z2701,Z2701⟩⟩,⟨⟨(R u4 Z341 4),Z3799,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1141,(R (R Z5242 u32 32) u96 96),Z1141,Z1141⟩,⟨Z2030,(R Z6232 u64 64),Z2030,Z2030⟩,⟨(R u57 Z2916 57),(R Z7141 u74 74),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z615,(R Z4396 u112 112),Z615,Z615⟩,⟨Z1363,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1363,Z1363⟩,⟨(R Z2264 u42 42),Z6414,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3075 u64 64),(R Z7394 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z756 u111 111),(R Z4796 u78 78),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1564,(R (R Z5622 u32 32) u96 96),Z1564,Z1564⟩,⟨(R u47 Z2423 47),Z6578,(R u47 Z2423 47),(R u47 Z2423 47)⟩,⟨Z3327,Z7588,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3602,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u68 Z1008 68),Z5030,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1874 53),Z6070,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2738 117),(R Z7000 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3860,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1180 u119 119),Z5305,(R Z1180 u119 119),(R Z1180 u119 119)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6274,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2937 121),Z7197,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4488 u112 112),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R (R Z1443 u91 91) u96 96),(R (R Z5492 u91 91) u112 112),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2313,Z6458,Z2313,Z2313⟩,⟨Z3096,Z7438,Z3096,Z3096⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z4827 u32 32) u78 78) u96 96),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5642 u32 32) u96 96),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6632,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3390,(R Z7642 u64 64),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3471,(R Z7681 u64 64),(R u1 Z14 1)⟩,⟨Z892,(R Z4873 u78 78),Z892,Z892⟩,⟨(R u106 Z1746 106),(R Z5725 u112 112),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2610,(R Z6698 u64 64),Z2610,Z2610⟩⟩,⟨⟨(R (R u70 (R Z276 u66 66) 70) u78 78),Z3694,(R (R u70 (R Z276 u66 66) 70) u78 78),(R (R u70 (R Z276 u66 66) 70) u78 78)⟩,⟨(R u117 Z1069 117),(R (R Z5125 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u70 Z1954 70),(R Z6136 u74 74),(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z7062 u74 74),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z532,(R Z3975 u78 78),Z532,Z532⟩,⟨(R u121 Z1270 121),(R (R Z5350 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 (R Z2188 u74 74) 106),Z6324,(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R u121 Z2977 121),(R Z7282 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u47 Z712 47),(R Z4672 u112 112),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨Z1490,Z5553,Z1490,Z1490⟩,⟨Z2364,Z6526,Z2364,Z2364⟩,⟨(R Z3180 u64 64),(R Z7485 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3540,(R Z7726 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z935,Z4935,Z935,Z935⟩,⟨Z1805,Z5806,Z1805,Z1805⟩,⟨Z2668,(R Z6916 u64 64),Z2668,Z2668⟩⟩,⟨⟨Z321,Z3776,Z321,Z321⟩,⟨Z1115,(R Z5214 u91 91),Z1115,Z1115⟩,⟨(R u47 Z1986 47),Z6186,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u120 Z2900 120),(R Z7108 u74 74),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u4 Z566 4),Z4272,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1329,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1329,Z1329⟩,⟨Z2225,Z6366,Z2225,Z2225⟩,⟨(R u57 Z3015 57),(R Z7342 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z734,(R Z4766 u78 78),Z734,Z734⟩,⟨Z1520,(R (R Z5599 u32 32) u96 96),Z1520,Z1520⟩,⟨(R u47 Z2410 47),Z6549,(R u47 Z2410 47),(R u47 Z2410 47)⟩,⟨(R Z3260 u111 111),Z7553,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3581,(R Z7768 u64 64),(R u4 Z152 4)⟩,⟨(R u4 Z978 4),(R (R Z4986 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1838 4),Z5914,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 Z2709 120),Z6961,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u70 (R u68 Z361 68) 70),Z3806,(R u70 (R u68 Z361 68) 70),(R u70 (R u68 Z361 68) 70)⟩,⟨Z1155,Z5260,Z1155,Z1155⟩,⟨(R Z2054 u56 56),Z6242,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2922 57),(R (R Z7162 u64 64) u74 74),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z622,(R (R Z4436 u32 32) u96 96),Z622,Z622⟩,⟨Z1394,(R Z5455 u91 91),Z1394,Z1394⟩,⟨(R u106 Z2270 106),Z6426,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3084,Z7407,Z3084,Z3084⟩⟩,⟨⟨Z767,(R (R Z4802 u78 78) u91 91),Z767,Z767⟩,⟨Z1568,(R (R Z5626 u32 32) u96 96),Z1568,Z1568⟩,⟨(R u47 Z2456 47),Z6594,(R u47 Z2456 47),(R u47 Z2456 47)⟩,⟨Z3341,Z7599,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3633,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u68 Z1015 68),Z5055,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1903 117),Z6082,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2747 117),(R Z7008 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3868,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1205 u56 56),(R Z5316 u91 91),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2121 121),Z6286,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2941 121),Z7221,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z656,Z4543,Z656,Z656⟩,⟨Z1447,(R (R Z5512 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2330,Z6470,Z2330,Z2330⟩,⟨Z3100,Z7444,Z3100,Z3100⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1666 1),(R (R Z5650 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6650 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3417,Z7646,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3488,Z7691,(R u1 Z18 1)⟩,⟨Z899,(R Z4882 u78 78),Z899,Z899⟩,⟨(R Z1761 u66 66),(R Z5733 u112 112),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2634,(R Z6884 u74 74),Z2634,Z2634⟩⟩,⟨⟨Z281,Z3727,Z281,Z281⟩,⟨(R Z1097 u6 6),Z5157,(R Z1097 u6 6),(R Z1097 u6 6)⟩,⟨Z1961,(R Z6148 u74 74),Z1961,Z1961⟩,⟨(R u117 Z2787 117),(R Z7071 u74 74),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z544 u91 91),(R (R (R Z4000 u32 32) u78 78) u96 96),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R Z1282 u91 91),Z5382,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2193,Z6332,Z2193,Z2193⟩,⟨(R u121 Z2981 121),Z7298,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z716,Z4704,Z716,Z716⟩,⟨Z1498,Z5565,Z1498,Z1498⟩,⟨(R u106 Z2380 106),(R Z6532 u64 64),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3196,Z7506,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3547,Z7735,(R u4 (R u1 Z90 1) 4)⟩,⟨Z942,(R (R (R Z4953 u32 32) u91 91) u96 96),Z942,Z942⟩,⟨Z1815,(R Z5822 u112 112),Z1815,Z1815⟩,⟨(R Z2689 u56 56),Z6923,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z328,Z3784,Z328,Z328⟩,⟨Z1120,(R (R Z5222 u32 32) u96 96),Z1120,Z1120⟩,⟨Z2007,Z6200,Z2007,Z2007⟩,⟨(R u120 Z2904 120),(R Z7122 u74 74),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4320 u32 32) u91 91) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1338 u74 74),(R Z5430 u91 91),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R Z2237 u111 111),Z6386,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z3036 121),Z7353,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z742,(R Z4781 u78 78),Z742,Z742⟩,⟨Z1535,(R (R Z5603 u32 32) u96 96),Z1535,Z1535⟩,⟨(R u47 Z2414 47),Z6556,(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨(R u120 Z3292 120),Z7574,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3589,Z7787,(R u4 Z156 4)⟩,⟨(R u4 Z986 4),Z5003,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1854 68),Z6042,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2722 53),Z6976,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u70 (R u68 Z371 68) 70),Z3833,(R u70 (R u68 Z371 68) 70),(R u70 (R u68 Z371 68) 70)⟩,⟨Z1161,Z5277,Z1161,Z1161⟩,⟨Z2060,Z6254,Z2060,Z2060⟩,⟨(R u57 Z2929 57),Z7178,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z639,(R (R (R Z4444 u32 32) u96 96) u112 112),Z639,Z639⟩,⟨(R Z1415 u32 32),(R (R Z5474 u91 91) u112 112),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2278,Z6442,Z2278,Z2278⟩,⟨Z3088,(R Z7422 u64 64),Z3088,Z3088⟩⟩,⟨⟨(R Z782 u32 32),(R (R Z4811 u78 78) u91 91),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1572,(R (R Z5631 u32 32) u96 96),Z1572,Z1572⟩,⟨(R u47 Z2463 47),Z6606,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3355,Z7606,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z202 65) 70),Z3642,(R u70 (R u65 Z202 65) 70),(R u70 (R u65 Z202 65) 70)⟩,⟨(R u53 Z1027 53),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1911 117),(R Z6100 u64 64),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2751 117),Z7023,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z461,Z3876,Z461,Z461⟩,⟨(R u120 Z1212 120),Z5329,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2128 121),Z6296,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2945 121),(R Z7237 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z664,Z4600,Z664,Z664⟩,⟨Z1471,(R (R Z5516 u32 32) u96 96),Z1471,Z1471⟩,⟨(R Z2345 u111 111),Z6486,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3104,(R Z7452 u64 64),Z3104,Z3104⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1698 65),(R Z5673 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,Z6658,Z2576,Z2576⟩,⟨Z3424,(R Z7651 u64 64),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3495,Z7700,(R u65 Z28 65)⟩,⟨(R Z911 u66 66),(R Z4893 u78 78),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1787,(R Z5789 u112 112),Z1787,Z1787⟩,⟨Z2648,(R (R Z6900 u64 64) u74 74),Z2648,Z2648⟩⟩,⟨⟨Z301,Z3733,Z301,Z301⟩,⟨(R Z1102 u6 6),Z5171,(R Z1102 u6 6),(R Z1102 u6 6)⟩,⟨(R u70 Z1966 70),(R Z6162 u74 74),(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨(R u53 Z2818 53),(R Z7077 u74 74),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4040 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1302,(R Z5390 u112 112),Z1302,Z1302⟩,⟨Z2198,Z6344,Z2198,Z2198⟩,⟨(R u57 Z3001 57),(R Z7306 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u47 Z720 47),(R (R (R Z4738 u32 32) u78 78) u96 96),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1506,Z5585,Z1506,Z1506⟩,⟨(R u47 Z2402 47),Z6537,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3206,Z7516,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3564,(R Z7740 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z964 u91 91),Z4971,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1825 4),Z5836,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2694,Z6936,Z2694,Z2694⟩⟩,⟨⟨Z333,Z3793,Z333,Z333⟩,⟨Z1129,(R (R Z5238 u32 32) u96 96),Z1129,Z1129⟩,⟨(R Z2026 u119 119),Z6212,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u120 (R Z2908 u119 119) 120),(R Z7131 u74 74),(R u120 (R Z2908 u119 119) 120),(R u120 (R Z2908 u119 119) 120)⟩⟩,⟨⟨Z599,(R Z4359 u91 91),Z599,Z599⟩,⟨Z1346,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1346,Z1346⟩,⟨(R Z2241 u111 111),Z6406,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3052,Z7366,Z3052,Z3052⟩⟩,⟨⟨Z752,(R Z4788 u78 78),Z752,Z752⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5617 u32 32) u96 96),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u47 Z2418 47),(R Z6565 u64 64),(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3317,Z7582,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3595,Z7833,(R u68 Z161 68)⟩,⟨(R u68 Z999 68),Z5021,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1862 68),Z6058,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2731 53),Z6988,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3841,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1172,(R Z5292 u112 112),Z1172,Z1172⟩,⟨(R u120 Z2072 120),Z6262,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2933 121),Z7189,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z645,(R (R Z4464 u32 32) u96 96),Z645,Z645⟩,⟨Z1435,(R Z5486 u91 91),Z1435,Z1435⟩,⟨Z2295,Z6453,Z2295,Z2295⟩,⟨Z3092,Z7430,Z3092,Z3092⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z4819 u78 78) u112 112),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1595,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1595,Z1595⟩,⟨Z2472,Z6622,Z2472,Z2472⟩,⟨Z3384,(R Z7622 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3649,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u117 Z1053 117),(R (R Z5102 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1919,(R Z6112 u74 74),Z1919,Z1919⟩,⟨(R u53 Z2759 53),(R Z7038 u74 74),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z493,Z3880,Z493,Z493⟩,⟨(R u120 Z1224 120),(R (R Z5340 u32 32) u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u106 Z2174 106),Z6309,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z2950 57),(R Z7247 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z676 u6 6),Z4620,(R Z676 u6 6),(R Z676 u6 6)⟩,⟨Z1475,(R Z5525 u112 112),Z1475,Z1475⟩,⟨Z2350,Z6494,Z2350,Z2350⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7460 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z873,(R Z4851 u78 78),Z873,Z873⟩,⟨Z1712,(R Z5687 u112 112),Z1712,Z1712⟩,⟨Z2585,(R Z6670 u64 64),Z2585,Z2585⟩,⟨Z3430,(R Z7659 u64 64),Z3430,Z3430⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41451 ok41451)
