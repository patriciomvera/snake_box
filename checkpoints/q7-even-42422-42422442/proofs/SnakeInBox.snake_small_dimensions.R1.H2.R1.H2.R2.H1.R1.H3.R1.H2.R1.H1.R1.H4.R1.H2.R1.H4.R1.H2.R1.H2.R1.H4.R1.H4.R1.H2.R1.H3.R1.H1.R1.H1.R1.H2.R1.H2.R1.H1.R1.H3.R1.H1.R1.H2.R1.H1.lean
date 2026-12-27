import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s21471 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 810727101253779472) (lf 57349) (lf 57349)) (node (lf 57727649128457) (lf 13691617356) (lf 57727649128457) (lf 57727649128457)) (node (lf 123709085556937) (lf 11006246948) (lf 123709085556937) (lf 123709085556937)) (lf 9335178535360133824700)) (node (node (lf 110512261243017) (lf 6862900447727854010392) (lf 110512261243017) (lf 110512261243017)) (node (lf 134153036538034) (lf 9298113875234985246772) (lf 134153036538034) (lf 134153036538034)) (node (lf 2056347) (lf 1098981674178215972) (lf 2056347) (lf 2056347)) (lf 3195179)) (node (node (lf 10035389090457605750792) (lf 1008893184392282140) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1581121) (lf 15972810835) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 1062977068025610344) (lf 7047274535) (lf 7047274535)) (lf 3514795)) (node (node (lf 12550627475) (lf 11544018974) (lf 12550627475) (lf 12550627475)) (node (lf 42336231399437) (lf 801717703244398604) (lf 42336231399437) (lf 42336231399437)) (lf 7315529777) (lf 138546787147804))) (node (node (node (lf 1089541) (lf 7600770206279531741200) (lf 1089541) (lf 1089541)) (node (lf 1053936882281627786) (lf 109963242962996) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 102762089264516544363790356) (lf 15838576688) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2072769)) (node (node (lf 13624500363) (lf 102264782405656) (lf 13624500363) (lf 13624500363)) (node (lf 11585104751532957909018) (lf 8265096210403906191418) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16980353237) (lf 1098976173398310960) (lf 16980353237) (lf 16980353237)) (lf 3522875)) (node (node (lf 12013756563) (lf 13422362652) (lf 12013756563) (lf 12013756563)) (node (lf 97926681115941660810297348) (lf 8781289765007005958152) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1925227) (lf 3539313)) (node (node (lf 999903581552459926) (lf 6862999530218191224862) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8117504253868195217548) (lf 11408850964) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 68727329300533) (lf 1134996726899245086))) (node (node (node (lf 13221798021) (lf 9371756716550672252944) (lf 13221798021) (lf 13221798021)) (node (lf 3288670225) (lf 112163071557696) (lf 3288670225) (lf 3288670225)) (node (lf 103367511432038938879508502) (lf 13960183888) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3244301)) (node (node (lf 112711552835717) (lf 7822257240352062128152) (lf 112711552835717) (lf 112711552835717)) (node (lf 9224227824150620029082) (lf 9371873836529263165504) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709958095056) (lf 1071984262045827120) (lf 123709958095056) (lf 123709958095056)) (lf 3342661)) (node (node (lf 10268893331) (lf 864793387331960860) (lf 10268893331) (lf 10268893331)) (node (lf 8486430125394151096454) (lf 747672308155727880) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8389501029) (lf 3383707)) (node (node (lf 99517413531813) (lf 7822284265248361283614) (lf 99517413531813) (lf 99517413531813)) (node (lf 8781650092566125297862) (lf 1098968476816801812) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8523800691) (lf 14228676692))) (node (node (node (lf 40133852274697) (lf 711652306021744664) (lf 40133852274697) (lf 40133852274697)) (node (lf 31339638579237) (lf 139651802185806) (lf 31339638579237) (lf 31339638579237)) (node (lf 614427) (lf 8560036937906308562980) (lf 614427) (lf 614427)) (lf 3473693)) (node (node (lf 7600770206283894702214) (lf 9371873814539030609944) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1135012671898681516) (lf 1004392885984198664) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 7852630117) (lf 134153036005432) (lf 7852630117) (lf 7852630117)) (lf 3539279)) (node (node (lf 10330573028832560988168) (lf 1008916274136809500) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 128107132035209) (lf 78074720927756) (lf 128107132035209) (lf 128107132035209)) (lf 140203773485263) (lf 918841536568459288)) (node (node (lf 22542605918217) (lf 105564391079976) (lf 22542605918217) (lf 22542605918217)) (node (lf 53331750395977) (lf 114354578456596) (lf 53331750395977) (lf 53331750395977)) (lf 16846315707) (lf 1144026466477916236)))) (node (node (node (node (lf 77978150488493595035746308) (lf 927820693310242832) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447402121) (lf 16912842876) (lf 128104447402121) (lf 128104447402121)) (node (lf 1008921229322191048) (lf 104464611000356) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 14093884496544365527102)) (node (node (lf 7379454317793767399558) (lf 7600770210677578252312) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12819161239) (lf 7527136375461634375738) (lf 12819161239) (lf 12819161239)) (node (lf 8389402717) (lf 1062940778772693030) (lf 8389402717) (lf 8389402717)) (lf 3326251)) (node (node (lf 114908697059465) (lf 810740295393411100) (lf 114908697059465) (lf 114908697059465)) (node (lf 175926222979120) (lf 14965735472) (lf 175926222979120) (lf 175926222979120)) (node (lf 16040911047) (lf 8781713142954398154832) (lf 16040911047) (lf 16040911047)) (lf 3309923)) (node (node (lf 10478164980977407000588) (lf 954857689606422558) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 100344827939109294114947140) (lf 90169483231246) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1657385143260282928) (lf 10940039198))) (node (node (node (lf 4630585349) (lf 7084306408210998558736) (lf 4630585349) (lf 4630585349)) (node (lf 130303739125925) (lf 123157382692916) (lf 130303739125925) (lf 130303739125925)) (node (lf 134155184283858) (lf 12617924658) (lf 134155184283858) (lf 134155184283858)) (lf 3227907)) (node (node (lf 42333143932939) (lf 113259898847256) (lf 42333143932939) (lf 42333143932939)) (node (lf 105016045559987) (lf 9371954898024021098554) (lf 105016045559987) (lf 105016045559987)) (node (lf 1040479) (lf 130849266139184) (lf 1040479) (lf 1040479)) (lf 3350935)) (node (node (lf 46731190542357) (lf 15033171996) (lf 46731190542357) (lf 46731190542357)) (node (lf 125908377247941) (lf 1098953083653881864) (lf 125908377247941) (lf 125908377247941)) (lf 7449960491) (lf 3252619)) (node (node (lf 303139) (lf 7822230222052832739358) (lf 303139) (lf 303139)) (node (lf 8707854109071898083468) (lf 1540116) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16980549875) (lf 13087604776))) (node (node (node (lf 9597689991) (lf 9371783738148436525072) (lf 9597689991) (lf 9597689991)) (node (lf 11289920812058490978322) (lf 138551351017536) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1630359) (lf 16376103028) (lf 1630359) (lf 1630359)) (lf 3293455)) (node (node (lf 43432789811215) (lf 7379562404179991855128) (lf 43432789811215) (lf 43432789811215)) (node (lf 106115557187765) (lf 9371954901322555981888) (lf 106115557187765) (lf 106115557187765)) (node (lf 1990885) (lf 1098976173398360114) (lf 1990885) (lf 1990885)) (lf 3490121)) (node (node (lf 10671546515) (lf 1008908577555300380) (lf 10671546515) (lf 10671546515)) (node (lf 57729259970569) (lf 103363220209672) (lf 57729259970569) (lf 57729259970569)) (lf 130307900154029) (lf 3539327)) (node (node (lf 125906229469349) (lf 9371846796239801221150) (lf 125906229469349) (lf 125906229469349)) (node (lf 8781650092016033906830) (lf 97859890708500) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2056315) (lf 15033983072))) (node (node (node (lf 79791760605864921497911300) (lf 837753097467166744) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 64324987412517) (lf 138553498501216) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810643) (lf 1044925280483147812) (lf 1810643) (lf 1810643)) (lf 3408159)) (node (node (lf 927828394254614662) (lf 9298167903037351002136) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 69823350956063) (lf 14966439950) (lf 69823350956063) (lf 69823350956063)) (node (lf 15906709733) (lf 1062977062656868408) (lf 15906709733) (lf 15906709733)) (lf 3473749)) (node (node (lf 10268885128) (lf 1144026463994478620) (lf 10268885128) (lf 10268885128)) (node (lf 1044949476249731208) (lf 9395404812) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 131407344877774) (lf 107212987154460)) (node (node (lf 57727649128487) (lf 139649252048936) (lf 57727649128487) (lf 57727649128487)) (node (lf 53331750395921) (lf 114361826410516) (lf 53331750395921) (lf 53331750395921)) (lf 14020088513050675347548) (lf 1135030264486920288)))) (node (node (node (node (lf 1597573) (lf 6198817656675055681552) (lf 1597573) (lf 1597573)) (node (lf 127554691580040) (lf 1144013272942362676) (lf 127554691580040) (lf 127554691580040)) (node (lf 696403) (lf 12617826342) (lf 696403) (lf 696403)) (lf 17114816703)) (node (node (lf 2885787659) (lf 92369177608216) (lf 2885787659) (lf 2885787659)) (node (lf 12752044182) (lf 9371810782835944980538) (lf 12752044182) (lf 12752044182)) (node (lf 6241820701) (lf 801734195918815274) (lf 6241820701) (lf 6241820701)) (lf 3309875)) (node (node (lf 936828446616682632) (lf 1008898681950502940) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 614467) (lf 14966816824) (lf 614467) (lf 614467)) (lf 7047028777) (lf 3342701)) (node (node (lf 1279072873654419468) (lf 105563719991326) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 130305886871749) (lf 129751902421006) (lf 130305886871749) (lf 130305886871749)) (lf 16846332147) (lf 878304192522305566))) (node (node (node (lf 2483200005) (lf 102264245534736) (lf 2483200005) (lf 2483200005)) (node (lf 130303739076749) (lf 109963645616186) (lf 130303739076749) (lf 130303739076749)) (node (lf 974937) (lf 13153894456) (lf 974937) (lf 974937)) (lf 3318163)) (node (node (lf 9887797112474236461066) (lf 139648178307096) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 105015911276715) (lf 8265042170506912530496) (lf 105015911276715) (lf 105015911276715)) (node (lf 2089183) (lf 114361826410544) (lf 2089183) (lf 2089183)) (lf 3473729)) (node (node (lf 46732801187861) (lf 864790088797028380) (lf 46732801187861) (lf 46732801187861)) (node (lf 8412670170696942895236) (lf 114358336749576) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15906726091) (lf 3375485)) (node (node (lf 1351843) (lf 7527109338470707314718) (lf 1351843) (lf 1351843)) (node (lf 100948774286038799349235726) (lf 15570108436) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16980549845) (lf 12886237248))) (node (node (node (lf 10134610055) (lf 9371810759746200797200) (lf 10134610055) (lf 10134610055)) (node (lf 102816485367955) (lf 139651399532616) (lf 102816485367955) (lf 102816485367955)) (node (lf 5973385241) (lf 134154378182736) (lf 5973385241) (lf 5973385241)) (lf 3293461)) (node (node (lf 87420906365067) (lf 8265006119719660945432) (lf 87420906365067) (lf 87420906365067)) (node (lf 139100906021045) (lf 9372081006510169096264) (lf 139100906021045) (lf 139100906021045)) (node (lf 1892547) (lf 8707908135768241799218) (lf 1892547) (lf 1892547)) (lf 3375437)) (node (node (lf 1237127) (lf 918839882200645660) (lf 1237127) (lf 1237127)) (node (lf 99135754527527676485861384) (lf 103363220275208) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1135037413930598572) (lf 13087408144)) (node (node (lf 10847144904496058220550) (lf 9298113863140357341214) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5436465229) (lf 129749620228116) (lf 5436465229) (lf 5436465229)) (lf 8523833403) (lf 1144021519816441908))) (node (node (node (lf 92919001325703) (lf 927825091356753944) (lf 92919001325703) (lf 92919001325703)) (node (lf 64325255864341) (lf 7527109350565335220276) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827019) (lf 103365099323428) (lf 1827019) (lf 1827019)) (lf 3522847)) (node (node (lf 44531361898509) (lf 10603446300) (lf 44531361898509) (lf 44531361898509)) (node (lf 12953575611) (lf 1728560) (lf 12953575611) (lf 12953575611)) (node (lf 16443613413) (lf 882809993186279486) (lf 16443613413) (lf 16443613413)) (lf 3391835)) (node (node (lf 1946378251) (lf 1144027563506122780) (lf 1946378251) (lf 1946378251)) (node (lf 99740291179273090748661770) (lf 90169349013516) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7449976937) (lf 1597468)) (node (node (lf 31339370061861) (lf 8265006128515753967656) (lf 31339370061861) (lf 31339370061861)) (node (lf 5436416017) (lf 1098986069003108372) (lf 5436416017) (lf 5436416017)) (lf 1711436585663037532) (lf 5829855753602429288464)))) (node (node (node (node (lf 1204363) (lf 6862900443329807499280) (lf 1204363) (lf 1204363)) (node (lf 10994736881380117200906) (lf 1008922876307046484) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1728659) (lf 458800) (lf 1728659) (lf 1728659)) (lf 17114833089)) (node (node (lf 9597722763) (lf 837764098891923480) (lf 9597722763) (lf 9597722763)) (node (lf 31339638497305) (lf 9298077849736501100602) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101305045) (lf 103366038798384) (lf 15101305045) (lf 15101305045)) (lf 3227961)) (node (node (lf 1204243) (lf 139649520484380) (lf 1204243) (lf 1204243)) (node (lf 1613893) (lf 76974940848136) (lf 1613893) (lf 1613893)) (lf 15638241481) (lf 3441009)) (node (node (lf 10551960982613777399822) (lf 116558836432926) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 130306155323533) (lf 1098981672701820942) (lf 130306155323533) (lf 130306155323533)) (lf 2007157) (lf 954849988058832926))) (node (node (node (lf 11074084997) (lf 116557896908816) (lf 11074084997) (lf 11074084997)) (node (lf 1062952877763674252) (lf 123157785346106) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 778263) (lf 15972810808) (lf 778263) (lf 778263)) (lf 3227913)) (node (node (lf 112709673787531) (lf 7084387477402337886232) (lf 112709673787531) (lf 112709673787531)) (node (lf 102816351084699) (lf 9371864829330008408128) (lf 102816351084699) (lf 102816351084699)) (node (lf 12986944728738600517712) (lf 1044949469739221040) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178821)) (node (node (lf 1677910035) (lf 954862082686615580) (lf 1677910035) (lf 1677910035)) (node (lf 13893181639) (lf 6125057697579801018376) (lf 13893181639) (lf 13893181639)) (lf 16040943787) (lf 3473789)) (node (node (lf 1351717) (lf 9371783745845017919518) (lf 1351717) (lf 1351717)) (node (lf 114912858300559) (lf 90163174998036) (lf 114912858300559) (lf 114912858300559)) (lf 16443416757) (lf 13691805772))) (node (node (node (lf 13356032135) (lf 8265060158517142978576) (lf 13356032135) (lf 13356032135)) (node (lf 16308920467) (lf 139651667968076) (lf 16308920467) (lf 16308920467)) (node (lf 761931) (lf 130857722298476) (lf 761931) (lf 761931)) (lf 3522841)) (node (node (lf 113810124972175) (lf 9371846792941266337816) (lf 113810124972175) (lf 113810124972175)) (node (lf 139100905971885) (lf 9372081009808703979598) (lf 139100905971885) (lf 139100905971885)) (node (lf 1990851) (lf 104466221613112) (lf 1990851) (lf 1990851)) (lf 3359055)) (node (node (lf 48932092846101) (lf 1135012667535654940) (lf 48932092846101) (lf 48932092846101)) (node (lf 128106595147913) (lf 855787292420718600) (lf 128106595147913) (lf 128106595147913)) (lf 8523735147) (lf 13087473688)) (node (node (lf 1035920284480454790) (lf 9372080983420424912926) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535523123217) (lf 1062947375842476052) (lf 44535523123217) (lf 44535523123217)) (lf 16980598971) (lf 1135014321366990912))) (node (node (node (lf 92919001325701) (lf 1143997876691763224) (lf 92919001325701) (lf 92919001325701)) (node (lf 134702859460787) (lf 9371783757939645825076) (lf 134702859460787) (lf 134702859460787)) (node (lf 2056403) (lf 855787294299766820) (lf 2056403) (lf 2056403)) (lf 3309861)) (node (node (lf 26939175837705) (lf 900806791724777500) (lf 26939175837705) (lf 26939175837705)) (node (lf 17114325179) (lf 1540179) (lf 17114325179) (lf 17114325179)) (node (lf 16443547813) (lf 1098982775300456510) (lf 16443547813) (lf 16443547813)) (lf 3408225)) (node (node (lf 3959676955) (lf 1144037459110920220) (lf 3959676955) (lf 3959676955)) (node (lf 15772278987) (lf 114358605185036) (lf 15772278987) (lf 15772278987)) (lf 7449944113) (lf 116559171977244)) (node (node (lf 57728185999397) (lf 12081004596) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912858316945) (lf 1071984262045827092) (lf 114912858316945) (lf 114912858316945)) (lf 16980549869) (lf 9371630615761105649680))))) (node (node (node (node (node (lf 90117) (lf 837748699420655632) (lf 90117) (lf 90117)) (node (lf 57728185999369) (lf 13825835086) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912724066449) (lf 97867541135396) (lf 114912724066449) (lf 114912724066449)) (lf 2089087)) (node (node (lf 7379382255801213173892) (lf 7084261376612771282968) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 134152566751396) (lf 9371900851529957670964) (lf 134152566751396) (lf 134152566751396)) (node (lf 9224371956932425629850) (lf 91263223595046) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3244331)) (node (node (lf 10035389090457605734408) (lf 1134993975837704220) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 35738356228145) (lf 122606552743972) (lf 35738356228145) (lf 35738356228145)) (node (lf 16040927463) (lf 1071984267280367720) (lf 16040927463) (lf 16040927463)) (lf 3539297)) (node (node (lf 12550627467) (lf 810742501530304542) (lf 12550627467) (lf 12550627467)) (node (lf 44535388872717) (lf 9002812825677532119052) (lf 44535388872717) (lf 44535388872717)) (lf 7047094321) (lf 138551552344092))) (node (node (node (lf 872488965) (lf 9297870661063897497616) (lf 872488965) (lf 872488965)) (node (lf 1053944578863022218) (lf 112162266251316) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 102762974726248130400632852) (lf 15972810800) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1843393)) (node (node (lf 7453250302387237781643) (lf 105563317338136) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11585104751532957843482) (lf 9298113878533520130106) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16980353229) (lf 12616925232) (lf 16980353229) (lf 16980353229)) (lf 3162431)) (node (node (lf 945853788618670227) (lf 13690830876) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 97926681115943859833552900) (lf 801715503818244104) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7449976939) (lf 3178869)) (node (node (lf 999903581552459918) (lf 7379508364282998194206) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8707800064226900869260) (lf 393236) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 68727329169461) (lf 1134993975838007326))) (node (node (node (lf 1006706695) (lf 7084387473004291375120) (lf 1006706695) (lf 1006706695)) (node (lf 4362477585) (lf 113262583201856) (lf 4362477585) (lf 4362477585)) (node (lf 1728711) (lf 15570796648) (lf 1728711) (lf 1728711)) (lf 3293453)) (node (node (lf 918813498284261508) (lf 8264979098121896673304) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9224227824150619963546) (lf 8265096213702441074752) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106994141370981130044981282) (lf 1071986461069115440) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375433)) (node (node (lf 10671562903) (lf 900822184887795740) (lf 10671562903) (lf 10671562903)) (node (lf 1646665) (lf 747672308692598792) (lf 1646665) (lf 1646665)) (lf 7315693645) (lf 3408255)) (node (node (lf 95119098552453) (lf 8265006123018195828766) (lf 95119098552453) (lf 95119098552453)) (node (lf 8191291231262545068174) (lf 801734195516096532) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 8523800679) (lf 15033172003))) (node (node (node (lf 40134926016521) (lf 756688302966538264) (lf 40134926016521) (lf 40134926016521)) (node (lf 31339638579221) (lf 123159530176596) (lf 31339638579221) (lf 31339638579221)) (node (lf 1007643) (lf 801730896981262372) (lf 1007643) (lf 1007643)) (lf 3490077)) (node (node (lf 927820697673220230) (lf 8265096191712208519192) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1564735) (lf 122604673695752) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 1098986069003108408) (lf 7315693637) (lf 7315693637)) (lf 3375445)) (node (node (lf 10330573028832560971784) (lf 1135017065582231580) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1044949476249747652) (lf 6124958620587021942796) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 140203773452495) (lf 1008913529116033048)) (node (node (lf 57727112241189) (lf 116559507521576) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436448841) (lf 129749620293652) (lf 5436448841) (lf 5436448841)) (lf 16846250171) (lf 1144026468625399884)))) (node (node (node (node (lf 1106053) (lf 1008885487810871312) (lf 1106053) (lf 1106053)) (node (lf 128104447385737) (lf 17047060606) (lf 128104447385737) (lf 128104447385737)) (node (lf 1008921229322190992) (lf 107763145932836) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 14093884494345342271550)) (node (node (lf 7379454317793767399556) (lf 7822131139562495524888) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12752142502) (lf 7600923351756606799930) (lf 12752142502) (lf 12752142502)) (node (lf 6510321693) (lf 9002812839971183280166) (lf 6510321693) (lf 6510321693)) (lf 3211569)) (node (node (lf 114908697043081) (lf 837761893560287260) (lf 114908697043081) (lf 114908697043081)) (node (lf 12953567420) (lf 14161510448) (lf 12953567420) (lf 12953567420)) (node (lf 16040911015) (lf 8781713156148537688168) (lf 16040911015) (lf 16040911015)) (lf 3342697)) (node (node (lf 1279072873654468628) (lf 1144008873956327454) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 100344237589254090412032012) (lf 9529851918) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1657385142991847472) (lf 13087522846))) (node (node (node (lf 1409392645) (lf 11543904272) (lf 1409392645) (lf 1409392645)) (node (lf 130303739125901) (lf 138550545711156) (lf 130303739125901) (lf 130303739125901)) (node (lf 134154714497220) (lf 104465550524466) (lf 134154714497220) (lf 134154714497220)) (lf 3252619)) (node (node (lf 42333143965709) (lf 116558433779736) (lf 42333143965709) (lf 42333143965709)) (node (lf 105016045559963) (lf 9372080998813587701818) (lf 105016045559963) (lf 105016045559963)) (node (lf 778271) (lf 134148203675696) (lf 778271) (lf 778271)) (lf 3375425)) (node (node (lf 46732801155093) (lf 16912449564) (lf 46732801155093) (lf 46732801155093)) (node (lf 117111747289221) (lf 9127198728) (lf 117111747289221) (lf 117111747289221)) (lf 7181262891) (lf 3449251)) (node (node (lf 319523) (lf 8264952079822667284510) (lf 319523) (lf 319523)) (node (lf 1695823) (lf 12751192084) (lf 1695823) (lf 1695823)) (lf 16443662549) (lf 12080930868))) (node (node (node (lf 10134560903) (lf 7379562399781945344016) (lf 10134560903) (lf 10134560903)) (node (lf 12550840499) (lf 139650862661696) (lf 12550840499) (lf 12550840499)) (node (lf 122059885166742) (lf 129755123646526) (lf 122059885166742) (lf 122059885166742)) (lf 3457297)) (node (node (lf 43432789794823) (lf 7527136356769936703512) (lf 43432789794823) (lf 43432789794823)) (node (lf 106115557187757) (lf 9372081002112122585152) (lf 106115557187757) (lf 106115557187757)) (node (lf 1876163) (lf 855787295239290930) (lf 1876163) (lf 1876163)) (lf 3162443)) (node (node (lf 1237139) (lf 1135009369000722460) (lf 1237139) (lf 1237139)) (node (lf 99135754527527676485877828) (lf 1044909887320358920) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 130307497500845) (lf 107212987195422)) (node (node (lf 99517413499013) (lf 8265060166213724373022) (lf 99517413499013) (lf 99517413499013)) (node (lf 1712209) (lf 3758489620) (lf 1712209) (lf 1712209)) (lf 8523849851) (lf 16912769148))) (node (node (node (lf 84122371432583) (lf 864774695634042904) (lf 84122371432583) (lf 84122371432583)) (node (lf 64324987412501) (lf 139653010145376) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810635) (lf 1062939679261065252) (lf 1810635) (lf 1810635)) (lf 3440927)) (node (node (lf 1187857) (lf 9371954879332323426328) (lf 1187857) (lf 1187857)) (node (lf 69823216705567) (lf 14161313828) (lf 69823216705567) (lf 69823216705567)) (node (lf 16443580645) (lf 1071984262045827128) (lf 16443580645) (lf 16443580645)) (lf 3490133)) (node (node (lf 1253512) (lf 954876376337989660) (lf 1253512) (lf 1253512)) (node (lf 1663051) (lf 801717702841499660) (lf 1663051) (lf 1663051)) (lf 139654017663182) (lf 286748)) (node (node (lf 31338833174537) (lf 8264979106917989695528) (lf 31338833174537) (lf 31338833174537)) (node (lf 5436448785) (lf 130854501072916) (lf 5436448785) (lf 5436448785)) (lf 1711436586065756268) (lf 1144037463741677664)))) (node (node (node (node (lf 1138823) (lf 774706006990241808) (lf 1138823) (lf 1138823)) (node (lf 127554691563656) (lf 918836590108311610) (lf 127554691563656) (lf 127554691563656)) (node (lf 1745107) (lf 114360350015526) (lf 1745107) (lf 1745107)) (lf 17114718399)) (node (node (lf 5033271307) (lf 7822176175558769311768) (lf 5033271307) (lf 5033271307)) (node (lf 104465551376534) (lf 8265042167208377647162) (lf 104465551376534) (lf 104465551376534)) (node (lf 8389369933) (lf 9002812842170206535722) (lf 8389369933) (lf 8389369933)) (lf 3326259)) (node (node (lf 114358941237388) (lf 1409052) (lf 114358941237388) (lf 114358941237388)) (node (lf 1614019) (lf 116011631607876) (lf 1614019) (lf 1614019)) (lf 13282128667113555558440) (lf 3285391)) (node (node (lf 1302559) (lf 109961766567966) (lf 1302559) (lf 1302559)) (node (lf 130306155323589) (lf 130851414065166) (lf 130306155323589) (lf 130306155323589)) (lf 16443662515) (lf 900827138461597726))) (node (node (node (lf 4630683653) (lf 105562780467216) (lf 4630683653) (lf 4630683653)) (node (lf 846771849111306380) (lf 112162668904506) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 729111) (lf 13959299128) (lf 729111) (lf 729111)) (lf 3326211)) (node (node (lf 9887797112474035109892) (lf 7822230218754297856024) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 105015911276699) (lf 9371846814931498893376) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826975) (lf 127555966140464) (lf 1826975) (lf 1826975)) (lf 3506497)) (node (node (lf 83418980840614172431630340) (lf 900818886352863260) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8412670172895966150788) (lf 129751499767816) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906726059) (lf 3391869)) (node (node (lf 1368227) (lf 7600896314765679738910) (lf 1368227) (lf 1368227)) (node (lf 100949364644900102929465358) (lf 15838576660) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16980549813) (lf 13087801408))) (node (node (node (lf 11208351879) (lf 7527172381168909221904) (lf 11208351879) (lf 11208351879)) (node (lf 133603213615283) (lf 116561923440716) (lf 133603213615283) (lf 133603213615283)) (node (lf 6510288969) (lf 129757942218856) (lf 6510288969) (lf 6510288969)) (lf 3408153)) (node (node (lf 113809185431691) (lf 9298023787849274884120) (lf 113809185431691) (lf 113809185431691)) (node (lf 139100906021037) (lf 8265069198701746569292) (lf 139100906021037) (lf 139100906021037)) (node (lf 1990891) (lf 8781695112063214223410) (lf 1990891) (lf 1990891)) (lf 3391821)) (node (node (lf 1253401) (lf 927847081589604380) (lf 1253401) (lf 1253401)) (node (lf 128106595147973) (lf 1044909887320424456) (lf 128106595147973) (lf 128106595147973)) (lf 1135037413930401964) (lf 1144021517400522768)) (node (node (lf 11342766215) (lf 9371900839435329765406) (lf 11342766215) (lf 11342766215)) (node (lf 44535523155985) (lf 130849266073620) (lf 44535523155985) (lf 44535523155985)) (lf 17114833147) (lf 1135014320964337722))) (node (node (node (lf 84122371432581) (lf 954846689523630104) (lf 84122371432581) (lf 84122371432581)) (node (lf 64324987297813) (lf 7822257255745224917044) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056415) (lf 1044925280483213348) (lf 2056415) (lf 2056415)) (lf 3178789)) (node (node (lf 26939175854089) (lf 810734797835190300) (lf 26939175854089) (lf 26939175854089)) (node (lf 106115691405471) (lf 1826864) (lf 106115691405471) (lf 106115691405471)) (node (lf 15906676933) (lf 936853188714823742) (lf 15906676933) (lf 15906676933)) (lf 3490139)) (node (node (lf 3959660571) (lf 1008922871206674460) (lf 3959660571) (lf 3959660571)) (node (lf 13893214411) (lf 9395634188) (lf 13893214411) (lf 13893214411)) (lf 7449976913) (lf 107215269134364)) (node (node (lf 26940786647049) (lf 8265096200508301541416) (lf 26940786647049) (lf 26940786647049)) (node (lf 6510223377) (lf 1062963868517138452) (lf 6510223377) (lf 6510223377)) (lf 16980599029) (lf 83572547584016)))) (node (node (node (node (lf 1597579) (lf 7084261372214724771856) (lf 1597579) (lf 1597579)) (node (lf 102815948431499) (lf 1144030865128407124) (lf 102815948431499) (lf 102815948431499)) (node (lf 1744981) (lf 1540144) (lf 1744981) (lf 1744981)) (lf 2089185)) (node (node (lf 11476770955) (lf 954857689203769368) (lf 11476770955) (lf 11476770955)) (node (lf 35737953443865) (lf 9371864826031473524794) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101305037) (lf 1044932977064558640) (lf 15101305037) (lf 15101305037)) (lf 3359035)) (node (node (lf 1543675923) (lf 12080021532) (lf 1543675923) (lf 1543675923)) (node (lf 46734412161093) (lf 78074452492296) (lf 46734412161093) (lf 46734412161093)) (lf 15638241449) (lf 3457393)) (node (node (lf 10551960982613777367054) (lf 123155906297886) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 130306960629957) (lf 8781532962685419290638) (lf 130306960629957) (lf 130306960629957)) (lf 68727329415253) (lf 954870333990141982))) (node (node (node (lf 13221568645) (lf 123154966773776) (lf 13221568645) (lf 13221568645)) (node (lf 8707709974640019669132) (lf 138550948364346) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 974919) (lf 16375513144) (lf 974919) (lf 974919)) (lf 3293449)) (node (node (lf 112711552835723) (lf 7379535382582227583000) (lf 112711552835723) (lf 112711552835723)) (node (lf 138001260109995) (lf 7822347334334842257472) (lf 138001260109995) (lf 138001260109995)) (node (lf 1585320401457348696) (lf 1062963868517138480) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227973)) (node (node (lf 2080579607) (lf 1008905279020367900) (lf 2080579607) (lf 2080579607)) (node (lf 15503794375) (lf 738665108900970504) (lf 15503794375) (lf 15503794375)) (lf 15772246187) (lf 3506557)) (node (node (lf 10773132748219717271556) (lf 7379562407478526738462) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 131405666967751) (lf 801730896981164052) (lf 131405666967751) (lf 131405666967751)) (lf 139104664461493) (lf 13826023502))) (node (node (node (lf 7305658333200028598407) (lf 9371864802941729341456) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 133603213598867) (lf 116562057658446) (lf 133603213598867) (lf 133603213598867)) (node (lf 1007709) (lf 134156257230956) (lf 1007709) (lf 1007709)) (lf 3375389)) (node (node (lf 113810124955787) (lf 9298077831044803428376) (lf 113810124955787) (lf 113810124955787)) (node (lf 1135012671898730676) (lf 9298167936022699835476) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 8929278100447367282850) (lf 114361826410552) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408207)) (node (node (lf 10330428896601853558792) (lf 1144019866924613660) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 128107132035269) (lf 1044938476770623496) (lf 128107132035269) (lf 128107132035269)) (lf 8523735143) (lf 837753097467224088)) (node (node (lf 1384489) (lf 11544100904) (lf 1384489) (lf 1384489)) (node (lf 6510223439) (lf 1098976173398310932) (lf 6510223439) (lf 6510223439)) (lf 17114816755) (lf 1144021520621748288))) (node (node (node (lf 92919001391241) (lf 774706007527112728) (lf 92919001391241) (lf 92919001391241)) (node (lf 134702322573477) (lf 7822284277342989189172) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728667) (lf 936852087592583204) (lf 1728667) (lf 1728667)) (lf 3162407)) (node (node (lf 44533509398541) (lf 918821190502694940) (lf 44533509398541) (lf 44533509398541)) (node (lf 140200551866527) (lf 1728700) (lf 140200551866527) (lf 140200551866527)) (node (lf 15369543845) (lf 1071964476071067716) (lf 15369543845) (lf 15369543845)) (lf 3440993)) (node (node (lf 10671579283) (lf 1144052852273938460) (lf 10671579283) (lf 10671579283)) (node (lf 13893197963) (lf 129751768203276) (lf 13893197963) (lf 13893197963)) (lf 7449747505) (lf 116561319460892)) (node (node (lf 57727112224777) (lf 12483657786) (lf 57727112224777) (lf 57727112224777)) (node (lf 123709085573321) (lf 1071986461069115412) (lf 123709085573321) (lf 123709085573321)) (lf 16980549821) (lf 711647907975233552))))) (node (node (node (node (node (lf 90119) (lf 864770297587531792) (lf 90119) (lf 90119)) (node (lf 92919941079177) (lf 14228488276) (lf 92919941079177) (lf 92919941079177)) (node (lf 123709085556881) (lf 11006312484) (lf 123709085556881) (lf 123709085556881)) (lf 14093884496544902529118)) (node (node (lf 7379454313395251101828) (lf 7379409281792660979736) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 134153036538020) (lf 9298167918430513791028) (lf 134153036538020) (lf 134153036538020)) (node (lf 6510321749) (lf 103365233475622) (lf 6510321749) (lf 6510321749)) (lf 3260715)) (node (node (lf 79724190736521) (lf 1144001175226662940) (lf 79724190736521) (lf 79724190736521)) (node (lf 175926223028280) (lf 122606552809508) (lf 175926223028280) (lf 175926223028280)) (node (lf 15638257863) (lf 8707908152260916215888) (lf 15638257863) (lf 15638257863)) (lf 3162467)) (node (node (lf 837756402512576650) (lf 837764099294576670) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 59928820162573) (lf 1098955282677432332) (lf 59928820162573) (lf 59928820162573)) (lf 1657385143260479568) (lf 139651063988252))) (node (node (node (lf 1409359877) (lf 9371657637358869921808) (lf 1409359877) (lf 1409359877)) (node (lf 103915460059301) (lf 113261777895476) (lf 103915460059301) (lf 103915460059301)) (node (lf 1098999269653364932) (lf 16375513136) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 139654889996480)) (node (node (lf 1155085) (lf 109961363914776) (lf 1155085) (lf 1155085)) (node (lf 11585104749883086422042) (lf 9371900854828492554298) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 794719) (lf 127550328602672) (lf 794719) (lf 794719)) (lf 3244351)) (node (node (lf 46731190509587) (lf 13825064988) (lf 46731190509587) (lf 46731190509587)) (node (lf 117111747322053) (lf 74770548949000) (lf 117111747322053) (lf 117111747322053)) (lf 7315742795) (lf 3277173)) (node (node (lf 999903581552427150) (lf 7527082316872943042590) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8707854109071898132620) (lf 11945787412) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 13724936101522781798452) (lf 1135014319085289502))) (node (node (node (lf 2617319431) (lf 7527109330774125920272) (lf 2617319431) (lf 2617319431)) (node (lf 1369129474381381648) (lf 116561118134336) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1728663) (lf 15839232108) (lf 1728663) (lf 1728663)) (lf 3326221)) (node (node (lf 1171471) (lf 9297996766251510611992) (lf 1171471) (lf 1171471)) (node (lf 9224218816401005428890) (lf 9298113881832055013440) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1892581) (lf 882803388063350834) (lf 1892581) (lf 1892581)) (lf 3408201)) (node (node (lf 10268893319) (lf 918836583665713180) (lf 10268893319) (lf 10268893319)) (node (lf 57729796874309) (lf 8560036922513145774088) (lf 57729796874309) (lf 57729796874309)) (lf 8389501005) (lf 3473791)) (node (node (lf 125905692598437) (lf 9298023791147809767454) (lf 125905692598437) (lf 125905692598437)) (node (lf 8781650092566125297806) (lf 93462246801428) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2007273) (lf 15033720928))) (node (node (node (lf 40134926082057) (lf 10200776728) (lf 40134926082057) (lf 40134926082057)) (node (lf 64325255864371) (lf 138552693194836) (lf 64325255864371) (lf 64325255864371)) (node (lf 104576584825608356753915930) (lf 90163711967268) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3522845)) (node (node (lf 927828394321764490) (lf 9298113859841822457880) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 35738356244511) (lf 122604673761288) (lf 35738356244511) (lf 35738356244511)) (node (lf 7852564549) (lf 1071971067906097208) (lf 7852564549) (lf 7852564549)) (lf 3391829)) (node (node (lf 1253526) (lf 954875276826345500) (lf 1253526) (lf 1253526)) (node (lf 936859236700815496) (lf 846754804666581004) (lf 936859236700815496) (lf 936859236700815496)) (lf 1144045712696983758) (lf 1135014318682636312)) (node (node (lf 31339370061863) (lf 123156577386536) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535388905489) (lf 134148203675668) (lf 44535388905489) (lf 44535388905489)) (lf 9372081034555501134010) (lf 1008922877850550356)))) (node (node (node (node (lf 1138821) (lf 1134986279256293392) (lf 1138821) (lf 1138821)) (node (lf 127554691580068) (lf 837768498280611892) (lf 127554691580068) (lf 127554691580068)) (node (lf 1008921229322158224) (lf 130852890460196) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 115457101795695841518534718)) (node (node (lf 1138699) (lf 9297870665461944008728) (lf 1138699) (lf 1138699)) (node (lf 12752142486) (lf 7822284280641524072506) (lf 12752142486) (lf 12752142486)) (node (lf 6241820749) (lf 1044926379994841126) (lf 6241820749) (lf 6241820749)) (lf 3162419)) (node (node (lf 79724123619464) (lf 927833887449874460) (lf 79724123619464) (lf 79724123619464)) (node (lf 1597507) (lf 14966816816) (lf 1597507) (lf 1597507)) (lf 15503777959) (lf 3244397)) (node (node (lf 1279072873654468620) (lf 98966650126366) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 100344827939109294114947084) (lf 104463134605326) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1657384043480219696) (lf 878300893987373086))) (node (node (node (lf 2483134469) (lf 1144008873016803344) (lf 2483134469) (lf 2483134469)) (node (lf 103915460010125) (lf 139650057355316) (lf 103915460010125) (lf 103915460010125)) (node (lf 729171) (lf 1540152) (lf 729171) (lf 729171)) (lf 3285391)) (node (node (lf 9887580933094851559428) (lf 123155503644696) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103916399648923) (lf 7600959383852160712768) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843423) (lf 104466221613104) (lf 1843423) (lf 1843423)) (lf 3408193)) (node (node (lf 29139004465157) (lf 17046683676) (lf 29139004465157) (lf 29139004465157)) (node (lf 8412670172896167502018) (lf 9127264264) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040960235) (lf 3187075)) (node (node (lf 352291) (lf 7084387480700872769566) (lf 352291) (lf 352291)) (node (lf 61028331806795) (lf 13153894420) (lf 61028331806795) (lf 61028331806795)) (lf 16443662517) (lf 13087703092))) (node (node (node (lf 11208302727) (lf 8265006115321614434320) (lf 11208302727) (lf 11208302727)) (node (lf 12148170899) (lf 112163608428616) (lf 12148170899) (lf 12148170899)) (node (lf 6510288981) (lf 129756331606096) (lf 6510288981) (lf 6510288981)) (lf 3522833)) (node (node (lf 9961376916589078724614) (lf 7600923333064909127704) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 139101174472891) (lf 8265060189303468556360) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925351) (lf 9002893911361545863218) (lf 1925351) (lf 1925351)) (lf 3244363)) (node (node (lf 10671546503) (lf 1144016568389681180) (lf 10671546503) (lf 10671546503)) (node (lf 99135164195684672269221896) (lf 801715504221143048) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 139104127393965) (lf 79167186239504)) (node (node (lf 8412490009117514285188) (lf 9298086841542593069086) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535523156041) (lf 12616859668) (lf 44535523156041) (lf 44535523156041)) (lf 8389615723) (lf 16913031292))) (node (node (node (lf 92918464454791) (lf 900803493189877784) (lf 92918464454791) (lf 92918464454791)) (node (lf 31339638464533) (lf 139654889193596) (lf 31339638464533) (lf 31339638464533)) (node (lf 2056413) (lf 801730897383931940) (lf 2056413) (lf 2056413)) (lf 3473695)) (node (node (lf 9346855575561) (lf 9372080980121890029592) (lf 9346855575561) (lf 9346855575561)) (node (lf 1432213955031851066) (lf 14161330214) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 15638241477) (lf 1071986461069115448) (lf 15638241477) (lf 15638241477)) (lf 3359063)) (node (node (lf 1269787) (lf 1008919572671741980) (lf 1269787) (lf 1269787)) (node (lf 5302231115) (lf 76969572204556) (lf 5302231115) (lf 5302231115)) (lf 139654017630414) (lf 1335324)) (node (node (lf 57728185999399) (lf 9297996775047603634216) (lf 57728185999399) (lf 57728185999399)) (node (lf 6510223433) (lf 134153036005396) (lf 6510223433) (lf 6510223433)) (lf 1711436586065756252) (lf 1144052856904466556)))) (node (node (node (node (lf 1204359) (lf 86871082516496) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 1144016571477246010) (lf 1400875) (lf 1400875)) (node (lf 1728707) (lf 130853024677926) (lf 1728707) (lf 1728707)) (lf 1148555359906676926)) (node (node (lf 2885804043) (lf 9371702677753190219800) (lf 2885804043) (lf 2885804043)) (node (lf 35737953542185) (lf 9298059835337991585850) (lf 35737953542185) (lf 35737953542185)) (node (lf 6241755165) (lf 1098971775351849002) (lf 6241755165) (lf 6241755165)) (lf 3424565)) (node (node (lf 114358941237384) (lf 98967589650460) (lf 114358941237384) (lf 114358941237384)) (node (lf 1630403) (lf 950373883738456132) (lf 1630403) (lf 1630403)) (lf 15638257865) (lf 3375473)) (node (node (lf 10551960965571011592206) (lf 112160789856286) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 114912724033677) (lf 103363622862862) (lf 114912724033677) (lf 114912724033677)) (lf 16846315699) (lf 918841536971112478))) (node (node (node (lf 4630814725) (lf 109960827043856) (lf 4630814725) (lf 4630814725)) (node (lf 1062952877763674276) (lf 113262180548666) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 680007) (lf 15570108472) (lf 680007) (lf 680007)) (lf 3350935)) (node (node (lf 9887797112474236461060) (lf 8264952076524132401176) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 105015911211163) (lf 7600977398250670227520) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 129754989428784) (lf 1843297) (lf 1843297)) (lf 3522881)) (node (node (lf 83418980840616371454885892) (lf 918833285130780700) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1630279) (lf 130851011411976) (lf 1630279) (lf 1630279)) (lf 16846282987) (lf 3416479)) (node (node (lf 1400995) (lf 7822257243650597011486) (lf 1400995) (lf 1400995)) (node (lf 100949364644900102929432590) (lf 15972810772) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16443547861) (lf 13423370312))) (node (node (node (lf 13355835527) (lf 8265042144118633463824) (lf 13355835527) (lf 13355835527)) (node (lf 12550824083) (lf 123158993305676) (lf 12550824083) (lf 12550824083)) (node (lf 6510288921) (lf 130857453863016) (lf 6510288921) (lf 6510288921)) (lf 3424537)) (node (node (lf 87420906365063) (lf 9371810764144247308312) (lf 87420906365063) (lf 87420906365063)) (node (lf 106115557138605) (lf 9298167931624653324364) (lf 106115557138605) (lf 106115557138605)) (node (lf 1925315) (lf 8781713126461723738162) (lf 1925315) (lf 1925315)) (lf 3457357)) (node (node (lf 31337759301641) (lf 954868679756480540) (lf 31337759301641) (lf 31337759301641)) (node (lf 128107132035271) (lf 1062924286098341896) (lf 128107132035271) (lf 128107132035271)) (lf 1135037413527748780) (lf 89620398440472)) (node (node (lf 15503532199) (lf 9298167906335885885470) (lf 15503532199) (lf 15503532199)) (node (lf 53331750412361) (lf 134148203610132) (lf 53331750412361) (lf 53331750412361)) (lf 16980599027) (lf 954870336271843392))) (node (node (node (lf 92918464454789) (lf 1008889885857382424) (lf 92918464454789) (lf 92918464454789)) (node (lf 11363716797751741415444) (lf 8264979113515059462196) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1826971) (lf 1062939679261130788) (lf 1826971) (lf 1826971)) (lf 3227941)) (node (node (lf 44531361898505) (lf 837756396002066460) (lf 44531361898505) (lf 44531361898505)) (node (lf 12953575583) (lf 1728568) (lf 12953575583) (lf 12953575583)) (node (lf 15906676901) (lf 1044939579771912254) (lf 15906676901) (lf 15906676901)) (lf 3318163)) (node (node (lf 2080595987) (lf 1144030862041055260) (lf 2080595987) (lf 2080595987)) (node (lf 15772262603) (lf 9395699724) (lf 15772262603) (lf 15772262603)) (lf 7449976881) (lf 112155286593564)) (node (node (lf 57727649128485) (lf 9298113868637915480104) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912858317001) (lf 1098992666072973332) (lf 114912858317001) (lf 114912858317001)) (lf 16980599021) (lf 7084234350616960499728)))) (node (node (node (node (lf 1597587) (lf 7379409277394614468624) (lf 1597587) (lf 1597587)) (node (lf 129205167038635) (lf 102266661453876) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327135043605) (lf 13959299120) (lf 64327135043605) (lf 64327135043605)) (lf 2089153)) (node (node (lf 11476787339) (lf 1144008873553674264) (lf 11476787339) (lf 11476787339)) (node (lf 1405154423310975000) (lf 9298086856935755857978) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 16980386013) (lf 1062947375842476080) (lf 16980386013) (lf 16980386013)) (lf 3391803)) (node (node (lf 3422724115) (lf 12482723868) (lf 3422724115) (lf 3422724115)) (node (lf 55530505183301) (lf 6124958618387998687240) (lf 55530505183301) (lf 55530505183301)) (lf 15638012073) (lf 3482023)) (node (node (lf 86441664369572064459407374) (lf 138549069316126) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 130305886822541) (lf 8781695092272004923406) (lf 130305886822541) (lf 130305886822541)) (lf 68727329415221) (lf 1008913529518686238))) (node (node (node (lf 11074117765) (lf 138548129792016) (lf 11074117765) (lf 11074117765)) (node (lf 1062952877763625100) (lf 139650460008506) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 581655) (lf 12752224318) (lf 581655) (lf 581655)) (lf 3326217)) (node (node (lf 95117487743109) (lf 7527109335172172431384) (lf 95117487743109) (lf 95117487743109)) (node (lf 7010609527555859234970) (lf 8265069192104676802624) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1585320401457348688) (lf 1071971067906097200) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3260741)) (node (node (lf 1677910023) (lf 1135006070465789980) (lf 1677910023) (lf 1677910023)) (node (lf 15503843527) (lf 846766899026231304) (lf 15503843527) (lf 15503843527)) (lf 9224444023324234301610) (lf 3539325)) (node (node (lf 10773348921001831055364) (lf 7527136360068471586846) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131405666967695) (lf 90163711868948) (lf 131405666967695) (lf 131405666967695)) (lf 139104664330421) (lf 14227767331))) (node (node (node (lf 1122313) (lf 8265069165716397735952) (lf 1122313) (lf 1122313)) (node (lf 8929061900174174208146) (lf 123159127523406) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 761883) (lf 747687701318516772) (lf 761883) (lf 761883)) (lf 3391773)) (node (node (lf 113810124955783) (lf 9371864807339775852568) (lf 113810124955783) (lf 113810124955783)) (node (lf 1135012671898730668) (lf 9372081013107238862932) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7047258181) (lf 127555966140472) (lf 7047258181) (lf 7047258181)) (lf 3440975)) (node (node (lf 10330573011789929414664) (lf 927851479636181020) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 114912455598217) (lf 1062952875280138248) (lf 114912455598217) (lf 114912455598217)) (lf 8523735119) (lf 864780748853870616)) (node (node (lf 26940786663461) (lf 98967321215016) (lf 26940786663461) (lf 26940786663461)) (node (lf 53331750412305) (lf 12616925204) (lf 53331750412305) (lf 53331750412305)) (lf 17114816747) (lf 1144024269602144328))) (node (node (node (lf 110511187435657) (lf 86871619387416) (lf 110511187435657) (lf 110511187435657)) (node (lf 103366241173668) (lf 8265006135112823734324) (lf 103366241173668) (lf 103366241173668)) (node (lf 2056395) (lf 1044938478649671716) (lf 2056395) (lf 2056395)) (lf 3227943)) (node (node (lf 44533509398537) (lf 927828389891653660) (lf 44533509398537) (lf 44533509398537)) (node (lf 17114325151) (lf 1827004) (lf 17114325151) (lf 17114325151)) (node (lf 7986815079) (lf 1044949475376562256) (lf 7986815079) (lf 7986815079)) (lf 3473761)) (node (node (lf 10671579275) (lf 92369580261406) (lf 10671579275) (lf 10671579275)) (node (lf 8634004080183119200394) (lf 103363488645132) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7315726417) (lf 123158389325852)) (node (node (lf 31339370061833) (lf 12886310976) (lf 31339370061833) (lf 31339370061833)) (node (lf 114912858284177) (lf 1099008059235991572) (lf 114912858284177) (lf 114912858284177)) (lf 16980484285) (lf 94567663894544))))) (node (node (node (node (node (lf 155655) (lf 918813493921284112) (lf 155655) (lf 155655)) (node (lf 128104447402149) (lf 15033794656) (lf 128104447402149) (lf 128104447402149)) (node (lf 123709085524113) (lf 12617809956) (lf 123709085524113) (lf 123709085524113)) (lf 14093884496544902398014)) (node (node (lf 7379454317793297612932) (lf 7526983234382605828120) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12819259543) (lf 9371954894725486215220) (lf 12819259543) (lf 12819259543)) (node (lf 6510321741) (lf 1044926379994775590) (lf 6510321741) (lf 6510321741)) (lf 3309867)) (node (node (lf 114908697059469) (lf 11274616860) (lf 114908697059469) (lf 114908697059469)) (node (lf 175926223028272) (lf 116011094540324) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638257831) (lf 8781695128555888640080) (lf 15638257831) (lf 15638257831)) (lf 3228003)) (node (node (lf 1279038238836817932) (lf 918828892587393054) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 59928551661581) (lf 103363622633486) (lf 59928551661581) (lf 59928551661581)) (lf 1657385143260479536) (lf 878294296917508126))) (node (node (node (lf 2483101701) (lf 92368640737296) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 116560312827956) (lf 95119232770189) (lf 95119232770189)) (node (lf 120960574963908) (lf 11945836594) (lf 120960574963908) (lf 120960574963908)) (lf 3162371)) (node (node (lf 15944059559947) (lf 112160387203096) (lf 15944059559947) (lf 15944059559947)) (node (lf 94905178124557991190806554) (lf 9298167921729048674362) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 778319) (lf 129749620293680) (lf 778319) (lf 778319)) (lf 3277119)) (node (node (lf 29139004497941) (lf 14227767324) (lf 29139004497941) (lf 29139004497941)) (node (lf 117111478853765) (lf 1071931485487005704) (lf 117111478853765) (lf 117111478853765)) (lf 7315742763) (lf 3342709)) (node (node (lf 8191210140077751713934) (lf 7600869293167915466782) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8707854107422429315212) (lf 458772) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13724904574675183108148) (lf 1144021518340046878))) (node (node (node (lf 2617368583) (lf 9297996761853464100880) (lf 2617368583) (lf 2617368583)) (node (lf 1466419) (lf 123158187999296) (lf 1466419) (lf 1466419)) (node (lf 1827015) (lf 15973449838) (lf 1827015) (lf 1827015)) (lf 3162383)) (node (node (lf 17043571204103) (lf 9371783742546483036184) (lf 17043571204103) (lf 17043571204103)) (node (lf 9224227823600260169882) (lf 9371900858127027437632) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925349) (lf 1062947375842525234) (lf 1925349) (lf 1925349)) (lf 3424585)) (node (node (lf 1253527) (lf 927843783054671900) (lf 1253527) (lf 1253527)) (node (lf 44535120437257) (lf 74770549178376) (lf 44535120437257) (lf 44535120437257)) (lf 13429788191944845590604) (lf 3506559)) (node (node (lf 99517145063557) (lf 9371810767442782191646) (lf 99517145063557) (lf 99517145063557)) (node (lf 8781650092566125265038) (lf 1098971775351734292) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1999080) (lf 15033172035))) (node (node (node (lf 79790579942186610048679940) (lf 810731499300290584) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 29140480991253) (lf 139652204838996) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827037) (lf 103365099257892) (lf 1827037) (lf 1827037)) (lf 3359007)) (node (node (lf 927828394321764486) (lf 9371900836136794882072) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 69823350956091) (lf 116011094343692) (lf 69823350956091) (lf 69823350956091)) (node (lf 6778560549) (lf 1098992666072973368) (lf 6778560549) (lf 6778560549)) (lf 3424597)) (node (node (lf 10268885128) (lf 1135019264605519900) (lf 10268885128) (lf 10268885128)) (node (lf 1044949476249747592) (lf 8781289767206029213708) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 139654017663206) (lf 1144021517937393688)) (node (node (lf 26940786663433) (lf 138549740404776) (lf 26940786663433) (lf 26940786663433)) (node (lf 6510223437) (lf 104466221613076) (lf 6510223437) (lf 6510223437)) (lf 2072701) (lf 1144030866671910996)))) (node (node (node (node (lf 1204357) (lf 1143993478645252112) (lf 1204357) (lf 1204357)) (node (lf 1044928033423917192) (lf 1008905284121002036) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1008921229187940496) (lf 134151425392676) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 17114816751)) (node (node (lf 1006739467) (lf 9371657641756916432920) (lf 1006739467) (lf 1006739467)) (node (lf 11946737814) (lf 9298023806540972556346) (lf 11946737814) (lf 11946737814)) (node (lf 8389369941) (lf 1062952877293404198) (lf 8389369941) (lf 8389369941)) (lf 3227955)) (node (node (lf 936828446616682632) (lf 954855485616750620) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 565315) (lf 116012436029488) (lf 565315) (lf 565315)) (lf 1908841) (lf 3309933)) (node (node (lf 10478164980977407000588) (lf 102265185058846) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 130306155323595) (lf 114358739402766) (lf 130306155323595) (lf 130306155323595)) (lf 7852679219) (lf 837759151492251678))) (node (node (node (lf 4630618117) (lf 98965710602256) (lf 4630618117) (lf 4630618117)) (node (lf 130304812884133) (lf 105565599039546) (lf 130304812884133) (lf 130304812884133)) (node (lf 729159) (lf 12751192120) (lf 729159) (lf 729159)) (lf 3293443)) (node (node (lf 9887797105876965343236) (lf 138548666662936) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 138001394393267) (lf 7822320312737077985344) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827023) (lf 107764756545584) (lf 1827023) (lf 1827023)) (lf 3440961)) (node (node (lf 46731190509573) (lf 837768490630152220) (lf 46731190509573) (lf 46731190509573)) (node (lf 8412634141899923931268) (lf 12617580552) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16846266603) (lf 3219847)) (node (node (lf 417827) (lf 7379535385880762466334) (lf 417827) (lf 417827)) (node (lf 100949364644900102929465414) (lf 13959299092) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16980549861) (lf 13087752250))) (node (node (node (lf 13355786375) (lf 9298023783451228373008) (lf 13355786375) (lf 13355786375)) (node (lf 16308936883) (lf 123158724870216) (lf 16308936883) (lf 16308936883)) (node (lf 5973385289) (lf 130855843250256) (lf 5973385289) (lf 5973385289)) (lf 3277077)) (node (node (lf 9961593089371192508422) (lf 7822284261949826400280) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 103916399665325) (lf 7822347338732888768584) (lf 103916399665325) (lf 103916399665325)) (node (lf 1990887) (lf 9002947954557074407474) (lf 1990887) (lf 1990887)) (lf 3342667)) (node (node (lf 1302679) (lf 900825483422728220) (lf 1302679) (lf 1302679)) (node (lf 99135754527527676485877768) (lf 9002812823478508863496) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1135037413930598604) (lf 79169333723152)) (node (node (lf 8412526037914533249156) (lf 8265096195010743402526) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 53331750412365) (lf 127550328537108) (lf 53331750412365) (lf 53331750412365)) (lf 8389615675) (lf 17047249022))) (node (node (node (lf 110510650499207) (lf 918817891967795224) (lf 110510650499207) (lf 110510650499207)) (node (lf 64325255864357) (lf 7379535397975390371892) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810587) (lf 9002812838871671652388) (lf 1810587) (lf 1810587)) (lf 3490079)) (node (node (lf 26939175854093) (lf 94568603435036) (lf 26939175854093) (lf 26939175854093)) (node (lf 1432213954964701214) (lf 14966636582) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 15638241445) (lf 1099008059235991608) (lf 15638241445) (lf 15638241445)) (lf 3359067)) (node (node (lf 2080612379) (lf 1135020364117164060) (lf 2080612379) (lf 2080612379)) (node (lf 7181295691) (lf 1098955282677137420) (lf 7181295691) (lf 7181295691)) (lf 1144045712696983758) (lf 548892)) (node (node (lf 57727112241161) (lf 9371783751342576058408) (lf 57727112241161) (lf 57727112241161)) (node (lf 53331750363153) (lf 1098982770468175892) (lf 53331750363153) (lf 53331750363153)) (lf 1711436586065690716) (lf 684626310076760080)))) (node (node (node (node (lf 1597575) (lf 6641539514444890226704) (lf 1597575) (lf 1597575)) (node (lf 1342130965958639626) (lf 1144026467081896012) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 1990867) (lf 11408965674) (lf 1990867) (lf 1990867)) (lf 2089213)) (node (node (lf 5033287691) (lf 11543969816) (lf 5033287691) (lf 5033287691)) (node (lf 35737953542169) (lf 9371846811632964010042) (lf 35737953542169) (lf 35737953542169)) (node (lf 8389369885) (lf 97860293378096) (lf 8389369885) (lf 8389369885)) (lf 3178809)) (node (node (lf 114358941221000) (lf 102266124582940) (lf 114358941221000) (lf 114358941221000)) (node (lf 1663171) (lf 5239505895649074839560) (lf 1663171) (lf 1663171)) (lf 15638257833) (lf 3408241)) (node (node (lf 10551960982613777399830) (lf 113260301500446) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 130306960662733) (lf 882808890587643918) (lf 130306960662733) (lf 130306960662733)) (lf 1126034063570387122) (lf 954849988058570782))) (node (node (node (lf 9463472261) (lf 112159850332176) (lf 9463472261) (lf 9463472261)) (node (lf 1062944631225090188) (lf 116560715481146) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 974931) (lf 15838576696) (lf 974931) (lf 974931)) (lf 3547567)) (node (node (lf 95117487743115) (lf 9371756720948718764056) (lf 95117487743115) (lf 95117487743115)) (node (lf 138001528610987) (lf 9298077853035035983936) (lf 138001528610987) (lf 138001528610987)) (node (lf 12986944728738600517712) (lf 130854501072944) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3547567)) (node (node (lf 1237015) (lf 927840484519739420) (lf 1237015) (lf 1237015)) (node (lf 5302198343) (lf 134149546344456) (lf 5302198343) (lf 5302198343)) (lf 16040943819) (lf 3441021)) (node (node (lf 1466531) (lf 9297996769550045495326) (lf 1466531) (lf 1466531)) (node (lf 100949364644899552838074382) (lf 16375513108) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16443547829) (lf 13691543628))) (node (node (node (lf 11208417415) (lf 7600977371862391160848) (lf 11208417415) (lf 11208417415)) (node (lf 16308986035) (lf 138552156323916) (lf 16308986035) (lf 16308986035)) (node (lf 5973286937) (lf 134155988795496) (lf 5973286937) (lf 5973286937)) (lf 3490073)) (node (node (lf 113809185431687) (lf 8265042148516679974936) (lf 113809185431687) (lf 113809185431687)) (node (lf 139101174472885) (lf 9372081008709192351820) (lf 139101174472885) (lf 139101174472885)) (node (lf 1925283) (lf 9003074055346641010738) (lf 1925283) (lf 1925283)) (lf 3490125)) (node (node (lf 31337759285257) (lf 1008911876090232860) (lf 31337759285257) (lf 31337759285257)) (node (lf 114912455614601) (lf 1098953083654176776) (lf 114912455614601) (lf 114912455614601)) (lf 1957999) (lf 878288798956634136)) (node (node (lf 15503515783) (lf 9371954882630858309662) (lf 15503515783) (lf 15503515783)) (node (lf 5436465225) (lf 97860293378068) (lf 5436465225) (lf 5436465225)) (lf 16980599019) (lf 1008913531800387648))) (node (node (node (lf 110510650499205) (lf 1134990677302804504) (lf 110510650499205) (lf 110510650499205)) (node (lf 103915996995749) (lf 9297996781644673400884) (lf 103915996995749) (lf 103915996995749)) (node (lf 1728715) (lf 1098968476816965668) (lf 1728715) (lf 1728715)) (lf 3260709)) (node (node (lf 44533509398543) (lf 864777994168942620) (lf 44533509398543) (lf 44533509398543)) (node (lf 12819325087) (lf 1826872) (lf 12819325087) (lf 12819325087)) (node (lf 16443547845) (lf 1071961177536184382) (lf 16443547845) (lf 16443547845)) (lf 3375457)) (node (node (lf 2080595979) (lf 1135030259721961500) (lf 2080595979) (lf 2080595979)) (node (lf 13758980235) (lf 12617613324) (lf 13758980235) (lf 13758980235)) (lf 7449944145) (lf 112155286855708)) (node (node (lf 31338833158153) (lf 9371900844932887904296) (lf 31338833158153) (lf 31338833158153)) (node (lf 123709085573325) (lf 1062977062656868372) (lf 123709085573325) (lf 123709085573325)) (lf 16980598973) (lf 9297843639466133225488)))) (node (node (node (node (lf 7158066364012550996100) (lf 7526983229984559317008) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129204227498123) (lf 105565196386356) (lf 129204227498123) (lf 129204227498123)) (node (lf 102762974726248130400632900) (lf 15570108464) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2072801)) (node (node (lf 11476885643) (lf 98966247473176) (lf 11476885643) (lf 11476885643)) (node (lf 1531963) (lf 9371873833230728282170) (lf 1531963) (lf 1531963)) (node (lf 14832804045) (lf 1071954575231434800) (lf 14832804045) (lf 14832804045)) (lf 3506491)) (node (node (lf 12013723795) (lf 12885426204) (lf 12013723795) (lf 12013723795)) (node (lf 97926681079912863791333380) (lf 846754804398145544) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1049465172316979368) (lf 3506545)) (node (node (lf 999886538786652302) (lf 139648580960286) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8707854109071898132676) (lf 11006148628) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 68727329300565) (lf 1134993975837745182))) (node (node (node (lf 13221601413) (lf 139647641436176) (lf 13221601413) (lf 13221601413)) (node (lf 4362477609) (lf 109964048269376) (lf 4362477609) (lf 4362477609)) (node (lf 974871) (lf 13154877508) (lf 974871) (lf 974871)) (lf 3178765)) (node (node (lf 112711552868493) (lf 7600896311467144855576) (lf 112711552868493) (lf 112711552868493)) (node (lf 9224227824150620029098) (lf 9298086860234290741312) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1585320401457315920) (lf 1062977062656868400) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3293509)) (node (node (lf 2080563219) (lf 1144013269854748700) (lf 2080563219) (lf 2080563219)) (node (lf 13893165191) (lf 8560027915313891016712) (lf 13893165191) (lf 13893165191)) (lf 1941613) (lf 3359103)) (node (node (lf 10773348927598900822020) (lf 7600923336363444011038) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 131405532684431) (lf 103365099159572) (lf 131405532684431) (lf 131405532684431)) (lf 9298262528114529304756) (lf 14227767363))) (node (node (node (lf 22541666230281) (lf 9372080975723843518480) (lf 22541666230281) (lf 22541666230281)) (node (lf 1482805) (lf 138552290541646) (lf 1482805) (lf 1482805)) (node (lf 1007691) (lf 747687701855387684) (lf 1007691) (lf 1007691)) (lf 3440925)) (node (node (lf 711647915559436422) (lf 9298086838244058185752) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1135011022429913260) (lf 14161084424) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 7047258149) (lf 129754989428792) (lf 7047258149) (lf 7047258149)) (lf 3457359)) (node (node (lf 10330573028832560988180) (lf 954873077803057180) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 128106595131529) (lf 1071960074534895624) (lf 128106595131529) (lf 128106595131529)) (lf 69826438291535) (lf 878307490654584856)) (node (node (lf 31338833174565) (lf 102265856147496) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436465169) (lf 107756703383572) (lf 5436465169) (lf 5436465169)) (lf 17114816699) (lf 1135019269370642508))) (node (node (node (lf 110512261177481) (lf 6641539518842936737816) (lf 110512261177481) (lf 110512261177481)) (node (lf 1098981675319574692) (lf 9371864822732938641460) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1663131) (lf 1071960076413943844) (lf 1663131) (lf 1663131)) (lf 3162411)) (node (node (lf 10035389090457605750796) (lf 954849988058529820) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1144019871287689374) (lf 14966833214) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 7047274567) (lf 1071971073140834384) (lf 7047274567) (lf 7047274567)) (lf 3490145)) (node (node (lf 12550660251) (lf 9371702681051725103134) (lf 12550660251) (lf 12550660251)) (node (lf 1679437) (lf 1062926485121531916) (lf 1679437) (lf 1679437)) (lf 7315726385) (lf 138546786885660)) (node (node (lf 57728186064937) (lf 13423181896) (lf 57728186064937) (lf 57728186064937)) (node (lf 123709085573265) (lf 91270471270436) (lf 123709085573265) (lf 123709085573265)) (lf 16980353213) (lf 9663905808))))))
set_option maxRecDepth 524288 in
private def p21471 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38d6055818c9c6719743564e318d560c1a717c7150b1538b619b834e8e331cac38c4e1785a2385a6c0c1311b0138ae098818a9c5309ac0c5462f80121bd43174e2785f23862712c48b02de37be2558dee9c4704ec0af4e2185d20c12375c7010dd5193635b864c8db31d0436c46978bb20b446de4163836a1a5a0adc1630866056a70fc46308b6062a70ec15f1c3719543574429882610a2212c413084903fe05583d301fd35ae2098d6a8e371c7438d4e19849635ca70bc24b0b660a02214c5b1085138560a782909bef11446fb4d1b990e080c68d46ff8dfe1c0435983089c2704a40c54d79895635e26bbc2e502760c146bb8d949c23365c3564e0f892e049c6f88dcd02bd38361758d19895234626cec4a91b39382e259814f02fe069a704c1731be1381e224828c9c0b0dcc2414dab894a12242e58daa9c07198c380873a9a3334640cb4e0188da11bc1604da1896636826bacd75060d36de23784671b6d37fe17c8da49bfb01f40b4406b80e601ac00f4dfb8b9e363a34ec7350d391bb6208831b083d11063a086ed08811ad635b86b49bf31d1436fc71d0dbd37de094815e9b57181c6d584ba9beb12cc17d8d129be709c40ae44b788a60fb425b4df1824e062a6e4c43d02b9360e030815c9adb05bc2e582eb031635b46c14429894210a26cfc48b1b3d199e35586b30e821c0433386ff1b92065a6b1c4131ac537be6cf813b0e06065c338c6b70ce137b624d8405098137ae24584551b3e057c6f4c6fb0cab1cac32a4d799af2065a399c7350e6617ba6f3c6ab0d661d0438086670dfe065c22e84ba9aeb35d439f4db18952122c6d84dbb9b76199a6f2c3bd0ad1378e2ee85db09b536b620b85db0b2d10ae209842a8cdf19bc6d683069bc312c42ef82fb0c29377e06c83c29bbb104c24f84289bb7104c2144425864a10926ecc3f906e60e826ebc489094a1aac37b8731060e12f42c085ee9bab0dac1d34dd3882610926e8c7010dfd36c622a8db10975373e0b9818a9b9b19743294d6f82de04ec6b78196811704ec6ca40898112002c0454dcb8aae162a6e4c4330975371e633826d194537162d685b709b5370e0948d81882236026e0c24b057936fe2e785ec9b7b092c1604db5895236d26ddc7410ded360e2548d829b7312cc17a8db7829e06826dac4bb0dee1d046c1c6670e7e360a6c4c4a91b11361624b8d8482fb05f4068819e9b0f11442088d869b6734446d8c3051b5f1bfc6d6c7010d65368e2428da29b571bdc6d4c7410e7d369e0a78da584960a326d1c12b1b15368617b814f1a2536161748d849b3f115425d4d9d8c0e1cfc3a086ab060936262448d711b121ccc21887350df212ea6cdc33906cd366669185ec9b2f1cd43994d9589560b940bc81969b271cdc37384229b231be46884d8f8dd61c0439d85ec96f702ac2a28b7a8dcb1b9439a86c49b1b17b46918d108dcf1cac3734d8b882211342118d311a21362625485cb1ae2181c39987350e85361e211815f0dca1cd43294d858952172c6b887330e6a19a43a18d83832e10fc3034d8188461b9c395865f031505960a181649a47348c3994d7f828e05922d4c5a90b5e136a6bec7010cdd35ee692818a8cbb1cd432e4d79860a35de3338d758e821aaa6b9c147051935c62e585ec9adf062c3338d6d8e82196a2aac4ad0aa906f60be81a0806b00d40de4d6b893e0c942134d698a72159a32bc7010cad1a9e29c870c813f027c24146858d4e1c4c3424d678286059a6b2c129112d14a62948095042d358e24c84289ac314742e346bf8dea1afa33dc67b0ce50c86187841d0641357e04780ef01591c9e286844a8c6b18d43934d5d8306060400f4d5b89a6159a313c6270011352e0c082c08e1b140c6a5439d8e521c32199c313073a0cca191c30f09ca1074191465987360e44241463782c218dc32c4d5988fa0e92347c68f0e521a0a02ac0550895355e18983328e4b016422546bd8a06147a316c6bd0c5a1c942d34d55848227826a9c05303b135461df844a8e2318d4388467b8e5a19ea6a7c1b1008213ec0e7467d89c20c3c01783870646168c2a3462b8c5619f26a6c31500aa0efc28483409a97184c2b34d498a9e14bc29884829a8f136c00f81d7003e1cbe0a882908d031cbc34046978a660882346c68d0e5a1a5a33fc3a90c7d1946189804109f60cba318c313008213ec1984133826618c432843a98e5a19fa1d1c3a908d60e8a387c54701661c3c321c6f50c8535163208d438e521aea6a0c59304b919d639486748d7318fc35c80b302620c8a383c62b0e0e130a2aac4990981154e2a984c70aa9039e3a0866681cb039400980e69a7f027429982228adf14b42b74d3d895a101c2604d3b895a34e6209844a86a70d4c2254d378a7215a229ac5350ac934d616285e38bc6178426d4d339a2a069c29bc17d003d14d629b8535090534c637c8d2f8e6a1b92696c17d014534ae2488421031234a6373872b0cbd349e24581890972349632e8d238e6a1be221cc43f0872181a690c4af06720dcc1fa83c2878f12b41fd8339078d347e2ec86009a3b177c2ca825c9a372d045a381ed169515b629c82228ad715b4266856a9a33181c68bc66f0e021d1a15fc17305410af615f8481057934560a4817b034d344e0bf81a09a23129422684850975343e25283f308aa12fa686c1a90379) (ReplayFast.packedGroup 6 0x3c5622d84ba9e270d542254f118a0a112a787c4850845235e2268451089e235a786c3cb07813c2e18d8e369c9b39346b8422b801a08820b1c22b02c51a2e10e84da8d031a043454f0982e6125c0c64f0796c22c6c07c8b8a9e0b0fcc25e4ebd89163af2781c71306093c060408e4a8e3b049c38e4eff8caa37da77ec6630d3d364632e8d909df701741094ef99b2e19a277bc00d01053bd631189fc9de71aa432d4ef19b2e17b2777c09d003d1c1e38386cc9ddb15141c64d7b825212440b78d7b1b3d3bae6c08ee99a4a367a773c31709053b9609b828c9dc71c0c32681009dc3121425c4edf8b4636fa34bc17f0d2d3b760bc82eb0ba2346276dc52d09b53b6612585df05813a9e0648ea707653b5e230838c9dab03240ca4e9d82f23a722b0c5630ac2136a752c55d0b9636a47528609018a0b8c0d24ed382de065a768c34108953b3e2e786a881ff03fc2ba838c8d430a84350873c9d9b0ddc1d34ecb9d7a3b2669284ba9d8f374425d4ec58bbe1852761c33907813b0637c8e6d8cba365c7364ebf88be0e3275ec16f0315051639d8dd1097901c6038814502cd3aee1b686a89d7303240cc4eb7866e379a75ac485089a0f8418d8e749cf339e42114eb39d221802292c5250d513ac603d81688c67095c2cb40098c660022757c51b09b53ab627d8d569d571b7c37e4ea98aba0ed41d9843d1d4f11840ca4ea59b521b642e5855d0c0a10ec1da4ea3809a0832750c2fd03413a7e28185689d3b0bac7234e9b9c9a17a274cc3af1bf21812335c13b0192057432a866a9b9334a41a7435186a20d3c20e8dc89d2f15742b58c589d2b123c09585a308453a4e0a782fd05193a4623e83a69d1f0bf430a4e8d871a1b4c3304e8b8a3a146c1974e898baa120a743c5cb0c093a1612785968e5b117c30246dd88c6181a15dc2bb090519ae33586dd0e5915062a085e89d0716646ed4e8186720f0a73fc37509051d060a887409cfb04ec0b781949cf7122c25d816f0dee039c0ca4e6180fe14747304e799a5e1be425d4e77863638dc1c486d30dd139d671b8d2f1ce71be425c46e5891a0c6c3728e369ce3052400f4e6f8b96181a736ce1f0bd939ae39b85ec9cd3143c2e34e6386e60f021d8c461076134c625c8d31084518be31786ee9c7315c41d74df1892e36fa397c1d30e5d37ae2a285849bcf0db41d74dc38cba1b526c6c48b1ccd362e125828a8697171c18c850f069535be1c784829adb15741d74d338076109a695c151009e112a693c5990a7e17a23a0c14b003d1cd62538e388d730c3c35c472d894e398a395c4891b191ca624b8d6c8e3b12946f54713894a379a385c4ab1add1c262488dc28ccf12943334705896634ca380c4111a551bd62528d268de712146c546d5892e37c201ac4e700691ade24b8d70833312ac0cc44bf894a12fa124c1af0491085e0d68216843306b410c431f861e0c7a0dfc1a9037d0ec625383b088471044211441f8822107a25ec4a50979181e2548606833b12ac0ce4195895606520cdc4ab0335182625486088c0b12a4302460d895218321dbc4a7076d0ed625383b4875f129c1d743b3894e0eca0ddc1a903751a8635b86a088cb1c0423246638e02198a364c7010d9118a639486288c731ca431c46998e521a62369c71d0da9192e38e864a8d2b1cac34a46cb8e6a1b2a367c7350da51aa63a086ce8d371d0434d46338d5218ca378c6a90e151b0635486c08c931bd4324463b8dea18ea327c7130c9d130e39684c286e31cb41b846278e5a189a351c72d0d45191e396864689871c1426146ef8e12130a232c6f308c91b3e37784648d971bc423243718d960dc2366c6cd06e118ce3678370801318cc00446298c520022706c5d102f238320e8c501035706ac0e844b7894a12da0cbc4ab032d399e22a84b9894a12e2212c49f0849182e254860a9bdb12b46f641bd896606f2191c033064514a60d685289aa706cc6a94d3f836a34fa6a0c1b71a8134de2858d369a3b06dc68e456d836a15b20e7c1b1039d0cb6189832c86630c4c1984597882e165a091c419024507360d881cc898312b426041d983660762213c413084d0df618b837c865f0c4c19743c3895e0f0a1a0c3150681088e0da8222844306d411043c5895e0f121e0c4af07810f2625783c88c2b12c430a425d836e09720d2c4b30349067e259819e9a2712cc68941a1896606820d1c4b30345382e17b8e0a9a2b12cc68a41a78966069a732c33b0895398e0ca84610761398619c83fd06cd397e1b983a48c6f18dc3814e5d895e0ce42254e5b8b32171a72cc05d0b8e143c1a84e5784e209cc6384e558d3a19a20bec4b302f9394e1ac844a9ca30bdc0a7828c9b27168c6c946bb895a126c20084c0873b0e7435d4d81892e373a38cc5a31b011b1e2c587190d8d393e39d86d78e021b5a6c9c411092e364a726c6eb0e75392e0a381669b2717b40988d928dcb1b941a54d9f894a367a06ac0d101aa007a6c0c4971b0139260a18df48977129425d4e47895604ec0cb4e45892204a46e745d58bae175426d4e4388de12043004d298e561b1a210c4110252373c69484209c8337a40ad4e3f88ae058271ec7031b9e199635b86648e7f1d04254873f0c0d38ee24585d11b6b05cc1758d199b6a10cc2188d189c7316141d7853f1ba9377e259833907fa377a71bc4110841)) (q (ReplayFast.packedGroup 6 0x172c2e78a909f971664140477986da1de27e4c23f13c93ee61828d790d5a118c399405b803e1d040e9806d01ae0cfc02d4ead807a3eb2350c6a11b7d341e2628fb89673136426a83171a0d0a9e268831509aa0c5c59c41af80823ab20d6c1ad035e0a9a7e3c1c105093f160ec80570519028605082229f8706c40da82329a8f06dc12a8d469f83091c1524fbf838208f27abcf57039d3ef627a81ce9f7714cc2a74fb9899a153a7dbc53304452cce61b8bb302ae2cca0a5c28b0522052c12e4ce9994e33a42bc8cec9f6b0a1c2254fb38992134c2a74ecf89563b3a7d8c21b05853ebe29f82389f5b13e40e74fab94d60bac51c4fa99a4636fa7d3c1cb04793a8e7a081c11d46020a7d2c3391c713e8e79f8f1b0a9d3e860d8827c9e3b124c78e8f9f9c220c1a005c00b001a037a6cdc3fb1b353e7611f89da9f370ba46bc84631b393afe2f7845b1d7d3e6619e8d3a9f2f15142f54f95890e12da091c2510282048a42ec1b703660a3a3bdc3eb07ce0f4442e47798822123436545438ef21dec00f431d87c6150c18e83889d9f05e47674f93828e3ac23d0c7a10f4a007a740c3fd1d013e461ff84c09e1712347854f5f83663d7a6c3c5a31b0d3e3e2498f1c9c6b125471a472b8b461caa636c48518d932061388c809db30be476c437186220dc2366c3110d9936160b78d849a5b12c47c4437b86f634b2750c14f1d411a5e17b86969d2b114474a4035835200d273ac44d090a39d27c6c2531b593e2e12382a5042a08e413b82369e5b157479686089efb04c47c54d7d8b960ba468c469f85421a7c34e8d7d0e863df2757c66f0331072612581c9038e3aba6c9c3d5066e0eba38cc71908c6364a0bec17f033d01ae0a1816902fa01aa7c5c485089a3b2a7c4c415062a112a7c3c5d10e8d3e16679830319b5363e2d18d8e9eff0c5c26a831509a20ffc7bf4f8386260c5c24d8405073d3e062018f749a0f17942414d059a0a32e42ba8d069eff159c1e04bc183222f941308bc09673159c1e441e1967207827bec1791ef70bac7bcc6071eef10fc0cb42b5856a120a75cc2eb1d713dd6189831500fa0d927b9c415062a3d9e0a3844a9c1336346928e089e8307041094eaf8516074c0ea8d5d0bc60b0274dc2cf038209fa71cc0d306f60f0a372c337092a115c18d81291c6e1b9437186d91c7136ee2478e9b084531be24c84268e13145c75745f188a21c222f5c5eb08b617c2586c4bd1b760662199c03f09e60cca584cf5105a227f257ec00b001a03a23e5c7cb0f9a136a0b1c09b02c52b9601e8c6e85a30c041688aff15ca2bf2582c1791c8d2b9625884ad09662b9431242d1961a2c141688f66960b0c047a04b038c7619e2572c2d105fd2b8e1b685cb0e8d2b865728ae1160607dc5714ae183fa07c45704ae596122c140f98ae49ee30d840424aef95de2bca347c68f04913dbe29382169eb73d9c7ad4f6d94da3dae2ae8a5e95ef15744924aef95de079457b4f699322290c06488329ecf12c42598f67147a0ba44c74f67896212cc17282e7133d36f66de88f09ecb23c44968dbd9dba247223ac47508e636f27b1c04d03b13d8602686758a0e07620ddc67503752c461a18408961b2c445864f199e3202b27afc1d9002e136a0ebc1d7051d3d762428edc9eb712c42598a2f13220bac5254f5985fe0a326dac4970b9e36d27abc4c704453d5628581d89ea712c425982fe9ea32bf416c82d51e813d3e02480e896230c0c58841d18a92136a023c04703a13d3604e856c9e9705bc24581889e9315743044f4787e612fa62cc5b918b13b862268ee09e8b092c162468180920382122c68104893d0e2858d52837700b40dd4f41896212b43124c8184da32026f2c52d0a163792340c681042d318e136826318c53cfe296854e894312842d88dd29a5b036c6964e8989463a2279ec35f09da00ec1984c599bba31642154f3b88a60f5425c4f2f88a63cba79cc453097d3b661678ed89ce7053c17a81a48e8f0f6c2ae87470c0a10c421d84b91a633aac1d747478e8a1d1c36f8dd1075e10bc25c4cc98a36171a62cc1470b8e059c62ac03b09da0d7c1974bdb98b2308c2bf8c54967f088c11941e183c231cc63081eb167d07860f081df03ee2d120f0cb5303c232325a0c71b0df92cee25084a31aad2ce659d81f503d2080459c4b3b967607ec0f18b4096772f6c59d4c6f89ea0732636c44d1a6130be32e8e7297b707bc62e4bd79dd238225ddcc2f04c230220c8c19117ae31bc1388bba97af09bc1368bda832333245eb827318d9061e0c3845d03213cde1d9845909713cd624384b89e67134426a85689e63131c2b44f2f891212e2796c45f075d14de6218579188d053668a814d034e1c1423f833f07850536224814d07860dec00f40d59e4e03540d1cf27034a068c0a685369e5701d4036801e9ddb0fac7764f2988aa12ea33dc47d073d06ae26f8d0d0cf606aa72ace5505413c9e0bd814903411bce2d186f29cf3121473c4f258df2367a791c3cf06da0eca6c3c12b1b0d39de2ae860a9ce305347384d6d87c60db419b8d6c9c730f8c1b68e391ced3c8629f85ee9e3f05bc7234f1d8a8a173c2f7437d86fa120a232c4650e75361e2478d868cd70cdc3354d8f9b1e108a78dc5dd0c293c6633a86409bf7114424785a31bf63a5278bc2331a7e08f2335c0610cd5) (q (ReplayFast.packedGroup 6 0x3cd234fc5d102f20bac34f4ec7824e3baa15fc5cf057d169e763830689870a5c26185a69cff37c4349c2470c6b1664141411b8b9e0b940bc8d850e52125c34f8f7b023609ac844858f0e621a4c831863509c2169a624c24b03011c4e73f84da8dbb0fdc1e246bf80b20762350c2951fc519de2e786a08ce73e7437b464f8d561c4c3338da908621b7205dc0bb0182007a1e9c3cf1e6a0f4c37b462da036177c161872f1ab9189e61e901d185914662838d5286432ea4624827118590c3e28c8614837f107431683208353149c10c4135980e306c0ee8c1081e303c45b940a984e606a427281bf083a0c3c33986770cf2189c32786bf026a02a419150898b1e092201ac029006a01a204ac0950a52033c3248686a10f0ba43854d6d828605a4035810902f705ec0cf47338a8a125c2e58d6d0e661b6a1dbc3ff076d2c0e0068b02a10b15747ce4965890a121c2458964960702747de4035960600d268fc2350c02347c2eb822295ab125424b8ad4961b05bc58650839a4a3602840c73b1ba23b8283fc03920fb13bc0e74c2f892602ac6178f08a09b027411150238092020c00680e2887b10cc21e834e82ab115c21e8155069d072617881c88e7f172c174816f032e0c1c21f873e9f3b1b646d483b29a2f0ba42e586091a2e391a7c8c48f20e93b4624b8d97204636fa74bc731204637c26fcc08f015d31ce6328c7303d2317a5decbbd04d631da396c1f918311b863938ed08c1b049c38543ef890e0fa425e43d3894e121c75d43b587de41321d9c3b5076610ec39643b781b23e44235846f078611240cf419b8336066421e843f08c2118c1db8df90c1903fe1b683d301921254055816f032a1b84334866d0d9e192c07f46b989c60e1c35c4a0381d6212c1f88ab093ff05bc0cb45539402187c50485530a8a3a5c62683e307a227fc5018e611f3a308274bca010a8a282c83d83ff1d2e280a83dc5e7140220ac2a985450486308237fc2430dfe3c12611c82b07ee090c501856b0aba308a83cc2e9052e0c1283bc48b097541d6094870aa0d70ba48355073828e2172636c5a318d9146628c85151bc541ae6d480e720d5414e2ae8a909e6f1b640739052885f19b479b86df085e0ed2838c48909790ca62da83289e1f0a5c6bb4f0b889a3c3a20fc44d083d14ee2278f0a814314ec050435188ae0d420e4c1b103911ae601786b89afb12246be46e587a21b92837c3750a793ea62448fa91fd5164e2c985bea0a312248284f7b82f236a407385d11ef541b6174855d0c1535a62858d689eef0ba453346e181921b841d94ea781920f747bb84bd05c61bdc30a80e70db2155c7535003a0061c0a1d8c3dd076141ae0cc819b08c610e27bbc3dd097a0ec437b433b86760d8a78ac3db09793bc677886ac8e7f1cfc355460b81ce36a4304860b08c63dda389c2e90d561acc3898da91ba23c5421c4fbd84723ef4119506981e212f2833c4f10b7d419638485c69a8f095c6a350638b9617ba6f9cdf302c1169626185a4a08f0fb482343b18db2039c064819b033210f41d850618276066a82fc4551fd536be6d784be9f4b0ff47d2505d838209f282dc37701453b9e20a8ee690970fb41f9884aa0b30e9c1d1837308193d660a38f58a0af12246b84fa1836e3e821e2c373078941562a68600a0a3348c2f7441f890a107a702c4af1c090cae19584269d5303247544ea7a0a20f74753505381923a9c828c43d0769413e1b983f51d85413603081009ccf0654753845d0db21bdc7334f378cda039c36f86f71e6d412e22f8d92a0931c6c6e54ecb89163b2a764c48b1d923d2a823c3db1559411619e844aa08715744a950418252108a81fc1291d7940f616c8fc6a07701fc7fb50398caa388a815d02b060940de123828e9e730fb479c50358cce0c1a819c3ed097d3ce637b8f389fa30b947e84ec79d8e1aca818c2e505d22532817c4a3017e1534802502d85d224b2149c1b703660a4a815c6ad2053197470f50278cce0c12812c2e505d22a5a811c5991ac54086097862ea03f15ec619501d8606306a80dc1b7036a0af27fbc4031fed40660958932a02f1be480ac65d1d79404e27984f11ba51b8637086710329404670185eea01f1664215500d9dd23c22567c3ed07b62b3a6c7c48f1b1d37be2448deea0170c1c719818c8e0302ac18d87009fa72a547e98a988303166474d41238302048a804c2431079279e11f89e68e4710142aa44c389861c8a803c247054138e61fc8e389ffb05e434f4133823a04ca194c3291ba5046e08d811d1ff940161b983f907493e7e1218f9ea0071ad4183500184860c1a162c21b058904ce09986909d7305e475c4fff85ca3fd275fc45f0bd919be39986ac832f19bc0cb4eb78a8a125c05583eb031a198433286d30e7a3afa110ced904420b1a1e6c3cd1d6d3ff672a8d949ff702fc1d14ff9891e36fa7fbc0bf022d3fd62e78f9f0bd93fce12180c91d5d3fc61728a1c9fdf0fdc2604fed880e15527f5c489097534c619b83d51a613fa61728a3a8713124c2f7845f07113f9e701818c9fcb090c3f94fe3847e0c22746c0ab1d1a38d27f0c91b1fbf04a444f4d339a66059a7eec2f91d8918ae31586409fb723047eb889a9fb3090c1844fd784963a6a78ec2e51e393f5610e8d349fa70c6c5514fd185d228f27e7c3ff0aa9363e0958d8e9f9b) (ReplayFast.packedGroup 6 0x1a9609386a50fa11f5e1898317080a126c1d047d59b861be2217c13b01920f742178e668f4b1be432e879d8916384a3c1c39f0742154605f85508efb38cc7ec47639dd239123b0c4971b02199439e8dbe8e971744173855d1ae911962e784a706da1192134ceb90ce21d243b2411b9afe1d2c3dd87610236150c13487670fd61e141ed8d8d1c121be43e8865d0d4a360431087ec8d4b0c4c0948f330fcd09a630e811a83231a940c8826504d22ef208dc76102361f6c6bf811b0ebe1d2c3eb87731b3e1be432e8d970ec6185c3ec4763862636046f881290b3210ac3ea47618ec21d8c17581791c8e19c43a487830f751d9617587828ec735fc3ac455f84da309a2a1c5430efa125c248855e8a8712242a147618c521e2a3a5c11b0c461eca372c7850fce1b943ee472ba1b61f52168c61b0fb5046e08d872b0e960b4430f87648e971cac3a5811b0f760b442f384ad053e105400e801b0ec61d8424d81850f391d8e24990c50c361d9a33fc5cf092e3c246c085ef00560244057867f1edd1cae08d872b0ec60b463a58301053e136420a801d062a39cc168479d8c362ce23cac5750bdd1cae3dd874b0f3a1cac18987950f4a12843cd8d110dee36a43d086170f4d1e8617387828f2b1d2c3ce872b0f4234b409b8d9501ce1bdc3ca47a186020a7c26c801d05a33dcc168825d1eb11cae2e784890fca1cac17281791a32199c3d0830508663fac37b86f91ee61a6c6cb82d1054236fc13287d08e571f942e783130f4e0b9c6c485991ee6119c1688dd30f1a1cac3cd47e5862a105473947a18b9e0b946ca80e71bad1e7608d87588f2b1e542a1c48b090a150a3cacf150f751d2e08d8759061b12cc0a18f8882371f943dd830d05ca022c33887490f2a1c2c08d87830e95046e38590df0236436c3f34795861a022c338874905ca1e143c1c5d11e910c36314830c8e970c4c3f384a10fd9157e1898782861b1e54189830d0022007400d80170e961da43d387a102e6174417384a10f36114424885f11c8a3bcc32d865f0cba0dbc34d8da90dce1ab41508609060a163c2af85a5852e16923cac7950c521da43f4879b0df2436c6cf879c8f2b1dc42e7907f091e104426c829f09aa179c2f284a702e6391432d865d0d521be41b68d9f0c521e52773c55d17691e563c687950f3a0b4424d8ee68fcb18a43f287690c2e1e943f486f91b3e186c3ce47e9862619746cb8e451be2403c3cd47e586260b94870861b21ba150c71287838fd212843f245438626004400e801b002e150c2508782a1bb022c07386f70e164372870c61b21bf05e41728def011619a46cb865d06261df47228df1201e1f9286ecd110ef93f8e14d8fe2a1b70c4c637507f88a2363a799c5b9085531de7998fdc97830b547df46a583222f04131826718ed1a162568f888c93082c83f46298966053c7c442198c521a92066c2ed0d0a0862000c6430c9202bc00080cc9d83367c0938ec0a10312248408ede963303bc58c438b8da60e2a86cc6230c4229a286bc127174d3f2e1238fca859b0b3418550d589463812869c1431d6143462ae8de68ce70f6c2ae86729b670a5c6d94e2f8aba38ba0efc1df1949433e2e88ffc8b4b410485284e50b490eee1dd856aa19b17446ba50bba1760fba865c0ab07de34940c350c9897610cc6ca50c787be431a615c5b91ac52eee5dd8c2aa18f0ba40cd50c587a215142e590630aba379c398446588ca3e3a0cdc55d076603240cd46d78a8a0fac36b4d759aea1822861c2e7060d43061648fb081ff04ec07f50bf852e04ac7114d8388ae360a392c4911c251b8639286e0a17b05bc2f850bb9a4a38d285cc2091ec142de6e6815ca16b0a5c5d350b3899e097414650b1991a07d46414e3f80ca38fa773c01b003a06147735075892241d2707c16f0276383a2dfc4d30b7d16561388c18855f0d0c0414277855e09dc2ca825c8e3b0a5c38e50af82de122c81a50ad8c8602ba305c2e90c150ece33887490cda1b7c064855d076510e63a186690ba210e46ca43cd879a14ea747cea109023a3a855c24317451c2e248812905ca1c2a718c2e91ef638c2854c5d10c1119ce3398ee0a14f05bc0cb8307087e1aac3568da90cba387c30350a5825238da851c2e91c491b8e021813d02b90f3637186d90799393e72785ee85770ae415d504189224102735c6e708c639aa70dce1b02b542862dc8ddc8313124409481889de712a4248841102e639142e88ef29afb05bc6be4e039c061ada0bec14302f9427e16c8280a13b1a0c34c829ca1373f9c6b8407980f2059a84cc5b91bb5425e788851ea12b166482b509385ca37ba848c1791bdd423e37c8d2f1d293ace251854d1d6542360db81b30515422e0bf85df05f60b0a5cecb9d17360d24590507b89d2153a346c2650d19390672084ba9f630bc418540ed81da05727b3c41704b93bd65b980ed165539ce2588f6686af0d5c02783409b4f154c5034c2385d205bc2e58d9d087e35e217bc2f71b4d154e2a9849b0c36188c2608ded1416308c4fe45538c363bd430f8a090aa641ea72bc0d91ce533865ee8e5719c13cde00f8d5d1f6138ae2488e2a9daf0f7c79b425384a6165a346c29d0d1a422236bc4970156418c39d86630dae3b5c0c64de78db236a46f3901d887618127f7c49b1fdd3cd61f384bc9dd716fc2e34d239a46)))) (q (q (ReplayFast.packedGroup 6 0x1e1e2e381670f0719240be47738b6a33223b8cef11fb1172624b85c908da365c74185ec8ecf184466c475f88323d9a3accea51c5d18ae2ba8748888b111414641e9853e34fa023c1e90c56011a3a8ccc909b51bb616789fc8c9f166473444d5840a3d8a268c3430a3d132e09488c4882b13e42e3440f8a06105c20a84e91db50f262968568878305f41548190876b113c37642fb85f60fac1f3885485f7214c1f98acc859b05bc75742b5950226a449c873f150505f66708c81177e09bc5f6411ba0b2103a06fc2b70569030e31285c50c01020e121883a8037414425f4017981230041818c048023004430d80168023005c0648011062e135418a801b09a2132c2b386a507821d441fb87b90c3e1f342a780c30ee1005e064831709aa0c5426887c9002e020c3d980df0ace0a9c3e783c1018a03641fe878b0f6a41ac79c40df8c2e1f3404187b3002e132c26a87c901920c5c18a80df0f1603646ef83c907861ed42ab83cb07f21d9c2298f2f0f72153c37c86fb0dfa1b3c6cb86550e363e3c2c285890f5e05fc0be82fb0c9e069c3ac8c4b069204dc181816081bf020c3d980170f92032418b831501be1ed41f682cd0f720fe408d83c30ee21ebc06282e509710b3626584d50f921f3400b80830f66037c3da83ed1e5e1bf438d86fb0caa1be46cb86cf08a603242578317062a0dfc7c785450a9e1ebc62682cd0792155c2c285890a221ea43278349076a01ec7c48759026e184c0b083031895193e2a28388876b0c54064831707921ecc3098c4b06062d52166c0c9077a3f7206fc0c9062e0b32041c0170f92032418b80830f16037c166c3fd1d023dd4062875908aa04ec73d877081bf020c3c5801709a213543e480c9062e0c5430e85670f9e0f041fc87b9090e037c76e87af05e20b3206fc4d109aa1f243da80c9002e0c5418b861d0ace0f041fc87b91f2a1be46cb84870f9e1f342a290628107005c72b80c8802f032418b84d5062a13443278783002e1ee420783c10ebe159a00bc64f01be134426a87830f0e03143c985670f921d443da86330e0619343b886fb0caa34a437c8d2f07e6004400b83b50ee61d6404187d900c21f0409486e5164e15e41a843b582020ed402e8d670eb11e4e30e864e81bf193c00d801701be1e1e30e82a68f07193c0648317062a006c00b862901be0f241538d210f721d7e30c87cd0a8a1d7a327c0c9095e3dcc32787830f821dc43ac878582522e8a3c1c31309421f343a8801109aa006c26587710fb21ee42a780c381862dea3b9c0c9095e3dca3b4c49f1ba5046e0648317062a134426584d50f920f042b383130f9a1e0c3b8846f093e1f04226871902361eb23b3c0c907f215143dc475f8aae1d443e483f309121d7c37e871b0b121874327475f897a1f22327c7b304861d42054c2e90c9d00c601880a881330264581475387d230ba110c44d04411d2624b906285a3115c168472b88a24292372c45120811b4e2458ad4854f0a9c06446a59efe0322342c23115c90ca624f83288ce30f7c754466d891e3b7a319c45320650cae24a832b08c2117c8088e3486571254055838d1d1a1b4c23187390bdd0ab60bc84892069080645b8129127d07c62f0863283df09e415681211a8107b624f832a837f13940df41df83be07b468d81ff03fa2d120f6c1df1686320c1008c8c83bf077c0f681e703d22d4a0f6c1df168e07bc65241df83ca07b40f58b4a83bb077c0ee8c7303ca07b463441df83be42c40f881f9190d077e62f8c5d03fe31820eec1dd03c6077a2dfc4c70b7d068e0da800d003602740d1466b999e2fd41318ce68c8f2d5c5948263169d157e5b68b6f04ca2daa2a8cbdb0aa215d42bc8c528aa330842b88c1e8a87099c2af44d98c8e18fa25cc48b16190f662458ec085a30f643354221825239e208dc2f90bbe092c26a801b04410326314878b0236032426c84b905a1136630180c902361eec26a84d1097215942568f730aba1cac3af877302522ed225cc6230235032626c811b095a3dcc31487bb09aa006c26580170972150c07087530c3e03241ef87ed0aa21f8c2a78545172115463a987670022005c5c784010fba020c0308b1a8a87135426585430fc63e0c3eb861f0aa1150e3b383d10a86101c86d86e48a870dfc3b384d50996187c3f6854f0f0a15143528bf289b31eec86387510f760ba408d8685026e13641748ed30ee113662ae866d0ce21b7c3a48e770c1210ec2e58f2d07a2187c6f687de83370f7c0cd419982de066225cc61b02350ece1ef83b2861b0c34184442f8926431208dc11b0f910c3677f86ae823718a418687b902361ebc63b87bb0f1610bc1e78487097a1bdc3d9906d0f9d10be3e784d90996135426887bb076218843e543dd82de1b521eac4b50c490ec62438ae2861b0f543a883b10f760c341ee801707aa006c0708ae91ee50f76064878a87631d6431487930f761f641d887690f3604a463b8786876311541ee84b50a8612e437b80e7085e04ec1d88ed50aae0b8c0b7855d1d8a1e121eac3d50f27046c3d743d59afe1eec25a854307aa1dc478a86f90cba1f640b787c10f3a1d621eac4b51b4231dc2a187bb0ed20f543ab87d90f3604a43c3c7a70f76135426885651dcd0f567c08e4b1f261e4c02e878708a60f5479d86fb1a521f6e2888e2c8fb30c4c3e8c49f084d) (q (ReplayFast.packedGroup 6 0x2ed609485451c3e006a5c8c5451f2e3af45bdc41d07112dbe450903f131d2db673f82be96d705bc172900a96af1be432e8a3716ab05cc0c64b539b3e1bdc36c8f2314b52d46167905c96970a44598820919712b762d08a4494f704ec4ff453d86f214f22d0cd7f0b41276e20383d1189d2596533855d14b51efe01c82328b43188c49386210b410cae2a283eb065516863df8da10b4222aa467c47d08fe0b022d0ca630b42276c3dfca371156298c31087bf14ca11543ca8a528f7f188c3df47ed842a3eba3dfc37f14c604e449341439ef61bdc7a384330862383206ac2fd02860a4c06a81a501b203223dec5c702ce42e414840d585fa1fb406a479989163c1209ccd7f0271148e2918f048f2f11b423e83a0897305cc24582e50cce0c1c3cb818d01f603bc25c47978cb6197407386f921911e1e71d8ac68d230fe41d141cb83961d0230ccf8b050516768568690898703e460c4219a00e0a0209cc13914a6167410c88ab0902367c37b80e7148a289c0458999029e0bf430b8a65140a0a342e78d9f0df2365c24585ef0a7e19740b9818d014a1bdc34d8f8a843322ac6cf86f70e0636a435a8a450f7a1efc53382e70f42130c8008a5b14ca0864502459d827205cc245859d0c3222ac53284811b3e173c51386f70df21a6c32e8d971e1217b42f780a50b3214fc50282d51f160a0208ec6f70df21a6c32e8d97023916764558a670ba238ec4cc814f05ea367c37c8d970cba1bdc34d8481144e05cc2458621051a299478485ef014a14fc7c58a04882b03047d343e985a6233a1eec4ef082904f66cb813c843340bc41c415f94ce35f453241399afe04e209ecd710b321e1a09cc927146e3684455896502722d2c5228a671fba0be46c5850b211a367c37e871b133200445748e2502be0c0c2ce85c71b8a14e409e8dc082bf30b409ec2cf140904e64b288ab07d211545a58add05f2367c37c865d07ba289c6cf86fb0caa1be432e84550916049c14b8bab030e057c7208e2303160bbc0118139027a1e643cb817104310f765628a7b07ba270256ecac713a62a0c56e82971c1d0fa66d08e170c2e2d2c56383e915052d2e52290a313312b3e1ed8f9c92cb28dc6d0896513b70bc4846824b05920af46d2824b0022281410d8741039609f24b2c8ab0c42168651389991b3e1be432e816f0daa29922cec5570a1e171428d851d0b163e342b08ace872b0e5411e45238486400a08ec173057e125c6f88d811e1238a408e44e182760ba42e590790b3a168414b86ab0d5a1abc6ce8d7901ce182c6cb86550862170c0ba817720c2418c6f98e230a46010c012862e8987172c24484551b123fac6d586f70df21c0c2e085c31b52365c35a860920c60c142708523098507ee0fd8b5090d721ac4ed823d20263eea144c2890dc1109e3288426906b368441a47db88ae01943ed486b8466276a3d4c03d20f918463d4861110d512364b284ba84a309446a5422b845607321dac48d07692d1e7d5899a8ef3129c3bc4a1199462f341318c98941f09c46074a0d93f627e448988970902369a48aca0f142224545068e3b13052d167f08a2696872d0c5e28c9504d632425a1cb43178e098c6494b4384e209945e14b3985d641d2594c5d102f20bac72a8e9c964f07f463a4b1b8e4e3c440ee426796362c9c5e58267192d2c9e136826117912c6e6328c6317712c361f98ee31a1d2c0e24d84c095cb2b941454ae99b163f741258ae58a163f12571c14f05223a3c7a181a495ab1c9c7b1427b949a09ec6168c2904c62ea2566c4cf1ab529366168c0704da2ea2467c5d910ab128c82a427b86423504007827a90a705cc33b48359e4e053c0d28e152166354a3f6c07302d51fae201854d074505162448f8f07ce05123f4c68d1f511f9e197842a8b9b0fac2a2838c8a8f0bd4185452587ce37aa1cec5cd0a4a17ba163c5df058d03f627180fd073a151a3f2c48b1c7a34423efc17905ca409a3eec4971cd909ee13d8fac81fb138c017831e81eb03d407b80fd163503d659580f517151f5e60e8b3101f22de23e7ca5105d2264a3e6c4df03f634323e5c3e710e90e9625183a48f9342fc51447c1893e38121f4c29721ad0f861f083ed14990f861f083e910690e3623084631c9e0e323ddc1731d6d1ee60b984971fce37c23dac0bf07491eb631f80ae8b930fcc2e4401d8c3a00723cac3e71a463e3a2e4c497097a172437c401d9afe00723b3cf8f0cfd17760ea8290803b186c3ca87ad0ece177400e8a471d8e228a3d9c5c91e491ebe6c8879c8f5b007450f47a98262049c4674795803a18742ef8a2e8f170fb484047678c3a007448f4611825625522eec5d3003a1874524448189162f5a23cc1471bf904ce6cb8794823b047401581332111007623c801d0bbe12047f8898c8903120475045db996632c42bb8cb688f3174c2ef830105b6184461e414b848620ba00ec5d30bbe0c0416d878b0f5a06dc68e801d023e176c2ee85df08f212c4308876702962f9c138826d19f231e427c87a88f5b174c2ef830105b61e2c30786110ece33dc665826519f2171467a857919591ea639384da8f4f360477e82be8f1712047508d7f0ba6177c18082db17521e2c09385df10fa0b94450478b860212047508d7f0ba6177c16d878b0f370a5c6164793825621d23c5c86905ca21823c1c7830b8d) (ReplayFast.packedGroup 6 0x1f4e17380eb09220f3411f868d10fa0edc6f687d28d1b0b9c2e584911b0a308c1778ffd024a1a32448c0eb16de12440949087131e1d261db8a351bda43145194421891a0c3401484910e922aac476870b08a2276421083b715b237b452c831b07a22b442b58f6d16d91d26186848d005222c451e8e450cca1cf47c78ded14b11a462028ffa891b0c34448848d115e29a468886f90cba391451d448d81d61a443a48d110dee1be434d865d1b2e22842e5817305ce12323a4c8ad0d23172c075849102522dbc51c8d110df219746978d970f3a061c395874908c2029418c853f0a8a1d1c519869114692dbe2e58e4505ce196c33283cd132f36a439e862b0c112246014830d0ec729ac458876314791f4e45390c511510c366bf830d005229b444887d2858b05443a08d5d058922461749075115d1f4e6d0830d13391a960b784510fa50c366bf802916a21a941868b7a8f133934211430d861a0ba46c2873f1f2216642d1823f112e22447eb889e861b172c6d0887d08a2363c4c687890de625f414d8309061a1aac09b843f1b5236941718e6e8f13172c6d084511b1e2634094878909222dbc4ca8545218a418c4cb873b1cc21bac29d899296df12d424d840516de14fc6d382cf038202fc11e4b7b80522e445da88b102de1244094845103162dec4f44bb5805222c422890bd0e321664516824b1d36282a5c8cda1133d2dbe2288129092217bc6dd873b0b32198c37581f10b8e061c3958709014a0c645b74b7b8cbe0a6c81c4b6f86ea0e825b6c407189d2d460148a93860218924f6c5a31b0927ae1678a089357168c3ee4813818a0662380c44f0e011f6e6e486ae8de31a7437841d18a9607423e9d0bf1b9a38aa3e4c14f1bfd1f1617e8e148cc3106c3304767897222823a9cd991fd506de0db81b105051d4678986e082e3133c0b846f3847e25f230cc0a50a7e1862378cd9716d900a66bf80288d9b0fc408046998d3a365c5da439d88de067a004c39d0d3605bc24884110b9e3c7476781ad0622002233fc2ef147115a60b987670b9e0a9227ec2e5079b173c0b983070d561ab434d865d1b2e123214ec1310de500a630d8029079a0a747f288ad0c2e11343f9887d115e225c38c90af0972227c17188a104962d44574429d879a00a44568fe5029e0bf47508da1034a06f430b816d061e0eac57181db089a124425d87030d6a1be46cb865d0dee129420883091c56063414e8699114222bc3f985cf0ea60e7405386cd0d510f360148617079a13f46cf86f90cba39145b78d9f0df219746bd812908a212440c5816d2156208c38c88171db2204a27ec4fd13361c2c51c44fd933605bc7ee855705f204a424890bd0316166427e865b0f8a004441d81f11dae2ba452e8cc90ac105566c183f102a90f36258814f05fa3a3c75081a5037a11ec6a8830f81c6014c14840298c3600a2163ca9d152a0f3454c417189a615a2014c171005109262d9903c82e30b1c0b886f104920c3a2cec2470cfe0a92124c617115e113424884bb0df2365c32e86f70d36129407584110e321d44092812f114205cc5aa8ff90b9e166c3b386a9054a024c2ce82488ea3113424884bb0df219743a8818a8de305c4163830f089a124425d86f90c2e0f9c3788b7b115d1bc6226849109761be4697865d1b9e38dc5c888c4861f22b4163c2c702e20c3c3788d9f0df219743ce875182da3a82378c2fd0c2e053c2488a391c8a05cc32d86650be21a6c39e8a6909fa173c2f78da7051a14fc05f8f8a8c6b0f5c3ed430f94aa367c37c865d1c8a28ca163c17106fe04a422882fd0c2e053c149841b058e367c11083e70df21bf42cc8e750cba1c6c7228b910fa63f4c6b089ed047e171c2878dcb061d0b1e30b8a391c8a199439e8f8f14d105c617e814f1a2500a630b861b005205c443e82c70c6919860988b448c6b22b4289cf7d113d0b1e16388ad115e113483b86f91b2e197437b869b02de03ac45082e50b9e12363b382a285df0b940b7818b0ec21e9c32d865d01ce1ab46ca8305060e04fc11f868c858f0be47ee908d1b16142c5748011091a14e46e082cf112d05c630d8301058e04a422880eb0c06124428986351b3e1be432e8d2f1c8a1cac5d4817105b618fc17c86a305de2eaa0b8c18b030e05c431ec02f015d18d64ea87191355144e163899b1b3e088437c85990cba39145b784ff85f2092c6c58ae90b8e081c14142c79af6186c163816f02521144248818b0cbe19543e444fd9452168c53442c78e1628e417c8fdd1b4a092c6c5908d02a2142c0088ae9091a14e41638d5d217a071c31a448d9b8a07c43a840298c2e1234014861b133500a64f5848d00522a4a220c5991f2d00a6014861b14d100a609d812908a205bc25580eb092210447c890bd03160b8c2cf865b0cbe198476280e70caa1b9c38d85571cfa388c0ae872b0a761b8c14d8303005201a431e86f1088215142c344418a2613f427f844093d712344f5887d1772199439e899d1f1e263a5dcce45131d2ed60e08b6c93d727ac549c61b115927ae0b7849108a204a4385818b0be2197c2cc86550dce388c29d829b0c3627ac6b08a929723387c0c3838700352dee6cb86cf0a8a2dea246c3e708360dfc226848d0df219745c8887d176a26725c8c41b06fe113424686f91b2e1b3c32e903f172222ba5bdcb7b1f2d))) (q (ReplayFast.packedGroup 6 0x29544568a69147205cc7c7873b0cc6110636a8a288683110429a4293882612cc2dc814f05fa3e24149844b0f8a0a342e3850d00b21afc1278d610a36378c1a085610c29163e1f384bd0df21b3c6cb88af0ab73e5c2cc852a81930f0c064453587ce14ae2a28389063210aa253c39d0012129c529852302ca14ac6cf86f91b2e29947c78a368a5723940a288c08a47002453144a794a639246f0855714c6382c06280d916a622aa1cecded07390fde458812714590e76004839d08520fda1ceca9306fe12cc1ce84130fb20ca4850801d029e0bf414986151bba16ac6b58561094d144e2cc8ddc8a13152459f439d80120e72253c6e10f89113e8508a2c87ef0dfc1cec13914c508661ce84c083af129c75d41ad843a086c26d81d7003d061e008801e8053396c11040098012187c6bf80288297052c8618a1c814f05cc2e882e70431024e0a387bc8053029c0d68029115a144c43e4029835a029c014818707ee344438186b51af604a44c682971b62024c18443f794521a944cd4201852e0c220d6c009035a00a44588e170a4506b60538201035a34446bd86f90cba2ee20d6c0290012029c100844f0359080670b800883431afc147418794d635ec4cf40a79b42068405388ad1a221be432e84911142080444f40a7805206846d087630012179c0538d110df2197472282210b32124450e8297030e1bfc41841a180520fdc3b185230a12113c2488d110df21974722814f02520684418444f889e148e00485b3115a344437b869b114205cc2e882e70542225c123909e8a1300a400483f70ec6113c2d981878922344437c8d2f0e560c6432e8e450e061ad40948e1f0316061c7f18461014a277c3a38d61146a28c40978eb51465113e00485e7014f28e43e387c3014d068678286f90cba148c0c582e302da0682210c0bf1d650fde34b8008879b1b0c71642cd8a1214d2100c1311b9d06b60d68d110df219741008e451af626e20d6c1ad11d508ee4d7831b1361080668886f90cba113424888c7111e373c1728f7d0402169c2d9823f113a40f444a41ad93ae1c2c554412f89463762053c1731c8a3bcc17385d10be2196c32f865d0d3636a437386ad0546163c150409386062e9a004c23b16a2024c01484910012402451d817314da0b9c41e90cd20163dac0558fef14ad002611d8b51001204bc121873f014e263c0d68165114106b612180a70e7e263c0a786d7146612b409484510a5610844ef85990b8e35842878a3100c20fc40d683f70eb228d20d6cb0f1696112c17183350fb60c1a053c6d70486172c2548491082205cc17390cd1fea402c18385590ab615742cd859f014e1aac34d86a9035a0c44383412f801208ec049812f10620b9c0a983cd047e1a340b28814825f20c45b787f2818f172c32d8665132d002611d8b5100521b94063844f02a628f4004899e818f0594063812f116214ac4f440c7892228f4063812f825222c2063cdcf0ec222c432f865d0b3234a432a86ad1ac2171c7ec8a510a1e0552004c1730486124420884ab05de0b945b5812f024a0c1c1668ff3014e1aac35680c71b2e0022227c0290922169422781730f761dc41218dcf0cba1ab418382e5111e14ac4bf45a5892216940b987bb0bd61dc6094888f11ba0b947f98fef11c117ae1218dcf0ec2197c32e85991a5219543568d610b8e3f64183850f05ca223c0aa89c88b4b124446389b9025210840b78f910276062c2cc865f1ac219546c19024889f231c4f781290a550d462878350847708ec0498029107a090c536844f1b42267451582e90262429a227c09316a2169411d883d048612b4227814704960a3c57886be889f12b42a982cf028e41cc7b9824b00f20a3c74d81d503a616dc6e28d5d1fa90c361fb8e62847716945a880930052124411d85cb061a090c39f85eb1b4226342d1844f0ee20a544be430d861a059440a89ed105d0c366d0824b102a361439f8599047e209c74d882a847716945a884ad096a00a424881470dca090c11d8a2d061a113c35686a113d1113e6d0830d0e321ab422783071e021f3a11dc2430496369414782e31b4e0b3c11d8b0b0d7f112c39386be8dcb024c014883e8bd7090c2a982cf18351696014809316a21694457802901262d442d28491025229b46d09087133916962d285eb0fe61b5c121873f0dca227c4538719061a10c42278743114a3a1c2ab855d209e22a2372c2f710f917ae2e5849102521144843907f0f1216642f5852b0dca36844c646e585ee092c2a98e9b12f917ae2e5907f092204a4843882f05ee20522d2c5a51161108624884208b4b20fc12187848a570a6c02f8e1b1fb112366d48e868477070416783070d5a365c142827d0b320ac42f585ed0a7e118c11d80a5201510862f88e6b0dc90c3609889aa858f0b9c51d42178d5a4002049cd7f084212a4246830d092210443e982c7118a05cc17385d10b4a22347bd84390d56196c34e86cb060e0c145aa8e2b054608fc049852b213a085a2d2c5d1076e237c6f687a10ef2236a163c30d091a10843e982c702e6391417385d11de617c432d865f0cba0c4434d8da90dce1ab415182a1035a163e295858f08a2124430383050b861692163c129061a123421087d3005212441639087136d0b1e1db8f6b153a37b42b582c713b62a623e9c8910fa622823bcc7790e85) (q (ReplayFast.packedGroup 6 0xefc4ef42ef8916054c75e82ef0cba28cc37c8d6b0c6628c2200c30108021892149c48b052510064ce8289028e12c424584131f261bcc35f8291051e0b8c12383070b4e1aac35984530d36374415f84bd135e0f9c6b589b087df07b46ae407380e62a4a063c271018e062a039ca6902be035400d810f13360a240a3830105b6054c51483ef1d62059c7e480730f063eb46e343ef892e19fa144c4b10826051c17c82911f261afa0afc3010c4a0354087801b07de10040af8289089f22bc09d8e250e3a0b9453b428981aa006c08783ef0802057c18082db02de122c1a082890b3230b4450889f05ca1732144c01b021e03541f7840102be0a246ee851a868304ec712871d1fe1057e0af88af02761c74515415f89160d0422785990b5616d417c8fdd0aae057c8468011114e15846b588a9094e2292227c341051211066ee88a68513122c14443418916007409d8d9f1c4a1c7437b86f905c61b643678d970c2a0d042ab8a230fb20ca46ee8d6b0b3216ac2f6845f211a15845128d93144110061f7899d0882113c2cc84fd110205147d48401110d13f62458d9f1d821be44d08d971b7d113e2278881028a3774443444f9b3e1be43678d970a6a37744d884811349110624582f91fba155c22085990b5616d40af908d089e1d5c44385611ad6222444284a78c661bdc37c86d91b2e3afc6c9444f8aae122c6cf8ec10dee1be43c689a50db2365c2b08d6b0bda269c82589a28883377443e8d9f0df21b3c6cb8535132910066b5845311090fbe4cd83ef080223a45538f0f1509100624b830105b611041728c3d0c2610042cc85c50a6e3ffa200cddd14aa3c747e48d610801110653a879b11850fbe534899b02de0fbc2cc844f14aa3e5c39d8663088222b2227cd6b080322b45148a4f052e115c70743ef9fba155c17c8ddd14aa15141f78fc9080239a42c34401892e05bc38b87210cba365c35a818b1f2e0c241388a2887df33247d18c3718960c0c610410f80363164087428987ce12f437c86cf1b2e14aa087c3010c4a0354144801b07de0c3c08788af1fd23892087c01b01aa0a242dc85c707de10040b7848b08aa04ec6cf8e250f6639ec37c82e31d0a1854062865d211a06340528ddd08560c4c2768c550ac2043c1ad84088803122c2c790a1114d0fbe187899d073b0e7444081452142221a1cecd9f0df2365c36785b90a6a42844ca430f8b7213fa144c01b042e3164180862514d20a2407588ad14720b9404584fd0cd2281c37881c11f910a262dc824b05f23f745728fd7140d085e06a899a8303239c19d8a82823b0a24147401b8012060406a85230272006c10b811d0276389438e82e514e5006e09c848b0036051c1878a8107ce12f438186b50d423ac44fa430f8272057e245830107ce12f437c86fd1b2e1c6c7cb85990b8e18942878fdd0aae149200dc1390916006c1f384bd0df2057c32e88e51502049c75e415f861e057a19dc13b0e390c3e7ee85570272122c1f38545097a1be437e8d970e363e5c3278584803704e44e889a911160f9c2a284551b3e049c00d90290df10b1e1728e248303002406a8181058e04e410b830f023b299451b813909160b9408e8f34842f085c4e8430f9b3e1bdc073808b146d0b1e004818101aa273c56d8aa1058e35fc47142c785ca2c146bb829b0cd227cc37881c11431060618086250012298c1258fdd1c4e0be45728a65115604e46cf86f91b2e3e5c0c08a04842f05144da40d5861e187c0b2830f1b420cec06a814b115e0b1c61584a71455052e30d8a6c81ab0c3c19d80d51b42052c1ce821711420c0461582db0f3628721cec61b073a3b4435688b104861eec1848a59052e113a1cec61b1479052e30d883f10620b9c76886ad060e0c147f282971856052a10bc2e71da2085a19dc00914ca002406a8839061e368430d833b14ce1b5c7f78a528677259441c8a670b96090c1ce8d74864b100419284250b56171419d868c861f03540048da1061e10a4369848b107204e40558b5707dd1b4e2148a628cef10a441c44a7852e049c25345cd8ec2098c33b430f8b9a0c3c54943bf84e219da187c0d5082612cc0a7844b05fa3a3c0d281bd077e0c3a2e6cda10012035441c8523027202ac24583ef0df219745aa818d0b9a2a8a352cf110d1b104c194849f0bc61c4a2f5ce05208a178a193c3270855169609c82498156173475b40d58602035430182490c3e0edc6d085a5093242642f5856b05b61a322d2c00901aa09246f683b70c3e1692346cf6b188d17ae25983b71fda104c0a786e1092e1d241738e970d3640dc15f45a594a6299424a90c514b5156e2378dda8493002406a82490852180c54944a7a056075a124c24902ca22aa124cda114c6367c12487030d6a0e741828297144d09265318d9f0e061ad437c8d97027236841ce8305053628dc7c78a0514ca09244f1439d85ce28da0ebcd9d060a10fc2188e1c81ab0c041ce80d50c3e0edc30d84a714b212546d0855b05b62be42d28a3d02e63a5c2e781d714c116961db856b1eda311a2adc0d51856129a286c41320263522253c0d50012186c53340d580120354253842914cd129e06a8a9285270f9c25e86f90d9e365c2ad40d58c2e0e7436984a71b420a4c06a850d0a36163c6cf86f91b2e1b3c1a08a3b090228aa28dc8a714ae28cc7638a228a1b) (ReplayFast.packedGroup 6 0x38c44b8413382f204ca11dc23b1369027e29980a1013e088a2d2d031123d163e7c78ef90115161e2499062889f26f42a289c4884f109c565440188022ae41728a9a884f0bac1748a8e88030ba41758a8887ef002424a8497156d0efe1db8ded157e2adc19fc36d0aba0f4419f439d951610041bcc3d11bcd06e60dc828e831f04a42088173092e3e3c398873b0d52198c375818f07020a2219fc4a90d961b6c3a1901d075d047600489ad10862a3c08e8a8a8653125c84d43258aba2972134cf7b1085006e134801b0c4628a200dc01b21b209a200dc39d003609a4192862302de125c2e584a70daa1684332873d0d6e17bc2cc85451bba2952192c2690c4629aa134c39d00360efc1f78009143e09a4192861f09710c9600484a7148909a6004861f149212640b786d50cca1cf474186b68037369c6bf839d00360c9453588b5089e230c13488e8864b020c192426985d609a2192c01b07dd09a63948f7b219e1cc413586b68037187c00d413d951a09a455d408385963ec200dc39d0c4610e41df83570972006c0b78009084e291200dc1930012006c0418325027a125c004853704922a22192c1930106002441981471a7612642099073095a3dcc08e83251f320cfc6b185b50b56178c26d8379090634cc6ae4325892e00241248ab4823b05bc1d9401b8036047209ec537108504760048537145d006e2568f7320e6006c171811d092e051c00483f7027a155c29a866910261b72155cf7b1519047624d8147095a104c00d832905560aa419285eb023914de7bd8e96884f168c7018e2a87670ecc2ae8ed50ce210fc36f87451d0d0e761ce8621084e0e7229ac55d148510068298a8a873b0e74311840114510ab62f182ac8a4704a46ee85a088030e743118a6908020e743118523133514ae05287ec8a4729ac2e5907f0b420bd4185814f05ea146e1468db91b6e07bc6ed44ff853230b21cec401073a10e40938ba909fb368416d44bd8012291225cc0091491129e228871888bf095c728444f8012188446844278c3e0fba200c401115a05944cd4401884e100221cc009143d109e311800902ca2642200c62306ad0fde2e58497028e12b4209801b05c618243a18d971ae216640f8855b0d4a171a00dc1471a76104c256828d0522095c393805900350fbe0048a46877f0024525439d801226421abc00911450d0651e848114590cee3788742861f157456742ad8d160b0a0afc37302be3a220dfc2e5055900ce01981be85df16dc66442c785fa2b8a15ac0bf0fd50a4e01387cc84a71784129428989221caa13ac5a112a9085e17c862c83930b240e441b9895a1aec7f786e083433c1c77a80f3163106062cc855a82b70a5c0ad415f895e41120a5c2431c6104ce172819681ab16f481e40839fda3f3c6f684990c361554209861f095a051c7258f93010634ec0d0810b084e0a441ab82ff16360aa443540c79bba1f9a004cd7f0011020e24c8413095a34f47e786e0803712b4063400981aa006c004808302de057c09985b90b62052c17488af00e628aa0a5c5b10295057e06a801b0012020c09985990b72361430d83f71b0a125c0b7818b0cca1cf47cb88b114b228b414b8e0f08ae35ac52841338012358c00d410f82a2074c14740839afe020a063c3ef0d19029e24b88528107020c30d8c2b1ac616642e280a710fa049c4c640a78fba1ab4329899f0d6e21f44c687371fc60a5c34a897d04ea056c0dc8efa8107187c4ce40098036187c004801b01aa35fc4cc84b50c363ddc53280c7010608fc053810f1182224c473889b0d3210e2087c23f02de391c3348d97021e18ac68b410f93ee286c34c8aa4814f031c0538082818f1cfc4ff813b11cd029e11f8a6713c6369c6248d848107125c04182b50e7e18344734083892e05bc04188b311ce308c0638d84810701cc7238a830cd2172c0998d168037006c06a80090852020c53189990c2e35fc0538180810710a436986170916020c4cc8e17021e3b7451b410f8272122c4fb83e7047e12f438186b5154a0b9418340a7a14622aa041c6d31afe185c24581390b660f9c25e86f70d36039c04180a71dba428c7ed40a791ce286c0458fd71549020e2d989d313120b647eb80a71369006e06a801b0012020c0af83010c4a0a4c0b7810f042e20f46bf848b003a3a9c2278fdd0aae0be41218f0507e61bf438d908d0b16143c2e385ab0b6a00442b08a5e842f0b1c10b8d7f09720d0445042179afe122c00e8ea702de3f7417c82890a1e42342e385ab0b6a00442b088a9042e2892163cd7f0fe60cec4174293902a35fc24586ff131a0a5c43e415f94d20354041899b02be35fc0b78a29115a085e14b877d0da9057e00d883a8107035400d800901060c04312815f02de043c62c830f042e0a4c25c8a3a85271fdc1638846842f16e42e3850f061e05bc10b87671bde0b8c144c48b04863c141f985c90dfa412430a4217861e05bc3f990931061043e087883882bf085c62c815f13a1085e4ce815f061e0e720afc48b0b4a20e2041c3010c4a35fc10b80090036298c1878a39010622b41728a7a821f42ec09c407382760a5c6bc401b8602189406a801b021e057c039840109620a240b7848b052628ec1728667060e3e4c4f3429382de122c0a3841305260bbc75886bf05220a3c17182470cce42bc182823f13ba))))) (q (q (q (ReplayFast.packedGroup 6 0x187c0b08a490c4601840ce816109fa186c04a81610936053c25a801b09821aec7f783cb02b2171c2878c2b02a905662cc82790ec206e40ab8ade82ab0554094815902ae2abc55d8ea5079905566c0865b0cbe3a94694865502aa2ab20cecd6702c2228a030c62302c2247c03085288337256c4a085a51ef6066c398895302ee3fbc4a840618c460674030826882d705bc5658427151e066c7bd8abf0cb63fbc21b40618c4605840308832827b14dc59c883880c3125c311816b02c204f4124861b137a271c35d8fef137626fc030855d0ad62cd2151c5110d8e18d209ec62302c21bb40b5862302c2186c08ec5e70656100435d8fef027a0474548413d82de0a8c09d8657185604f4563465788a204a485b8d8082d709a430d862302c2125c0b588d511061fd4124816f11960ecc7f788cc8a6b14d452544c3965a130c5ba462f85d626422c3c9c105d62a3204ac0950aa7058418e4095812a14a625a84658c36006a21bce35156d10d621a84371d310efe6f683f702e617441df4095812a09a2217c6230c3e29221bccc2b158909a630f862302c2292204ac623012a37b40b082690557392c45142a380c22acc1d98aac84d302540b0867f0d761b4c596419d82c2247a04ac37902c2188c30d82ab012a392c46540958556247c04a8e4b11a902560bb873101ce1a6c6d4826913fa03ac12f82cf000e392c45c40078b9605bc1758765057e39bc30482a3087e17040ce80950a52001c347426982ee1cc424b89fd059e092413442ab85562902200cab908022a2483a853714a50aae2498545123e1bb409d8fcd0bde1cc439d86571bee30ac1558ac686f30de40b086230c3611942178e4b110510be6b383b711aa232c21788cc88cb188c0b0831d092e11944de82491035119624b8d67119609243fa437982c2188c30d855306f211944c844bd937a172c254818f18562702232c6ed073b30ac5208fcd076e125c2a285ef0e6211941ce8a9088cb0edc24b8173097a2b04563841108c912f6254818f09790de647b895112b60edc2a285870b96254c2f583790e61154e3118161063a13f65208497049219fa18ec623123d0c361678552832f23ec7c788f482c3065c6f6816080e70024478891b0ed61dbc039430980120c0417f891d10ca23c45948179048e345c70385570aba0c3449241618c361b540b08043032e002418085bd0611058602181610602179c27e41618c361b54021861b032e058418e82cf076a138600482430ff90ed6004830991e20ba4184431d8086186c0cb8009060217842de83098b9600247f78af71ae9058617b8d6700120c042f0886500120c042de85cb0ffe40046ba86b10aae15743258925209e1b740b08920832f186c0218009032e0ed4184892d09c20c7431744e1801219bc249800911e2246c3b5876f09c10ed618486db076a0024337ce4b10c90ed61da85cd859e0f1e0048912876b0024478858f12390c26004892d03af1b6c1db8009085e24920cbc61b0086065c0eb800912460024725838910c1075e0048d6710c9065e0eb861b008600241848197120a25a42c7894d059e24620cbc0090ffe002412186d7032e38c42a98545059e2512184c61b0daa075c30d804300121ffc17b80091246090c00481770e7a1ad42e6830683af010c30d83010bce0b6c6d080090612075c31785450cde1cec39c873d0dd61c6c35a83c7120a23cc3fd88ff085e090c1f585a311fa16341da850f1b3623e2337c00902ee3e5c49f85a312e918be0048e4b10dd075e00486db11e2075c35683c780120c041e385bd060d0f1e004902c83af00246cb81d702ee0fac40741d78a8a075a1c4c00910f21fbc0bb82e91f3d0c26004831d09261514317813b07120a5c1e381970612361c4ba43098aaa0f2c184462f8012241447987fb02ee0a5c7088fd8861315142498389052e0f1c1218308878f0024407874f0e9a13821c4c009127e065c400430986121ab40ebc1d718dd0c7600489690eee1dd447d807312690c162ae8d16832f172c12182e90276065c800845d0cdd075e18c86cf1b2e0e22039c2e900e505de2a2858682eb15146cb858682c3031403086cc80e7138422e8072829700240a5880c8087187c359402585d204ec00487810efe3e6c6bc8305086217042e1845d08c2118c0ba81770d561ab435781d701ce41b430586cf0caa41844b785570ab205840628043004a0f1c36e862f12c60c744b346db8012248a099c13b02651b5e00488f08dab002449646d380c228fa359c00912551a9600488648d43002448346998012248218bc26d19b50c565a28661025621920bdc039039d05260a4817a81930c5418b80c88d2b004c77b468d840e080e33a805904051a2e0308b2e8cff20cc338c0090ffd199e01c8fac8ccb11b46ac465388da3a42197ca4705f70024494420380ae112a0fdc3f105f507e60fc8c7d167a080c63841f983f607dc0fc8b5a83f707ec66e41a78a723a7a070c013001a021a05ace71034d02c63a0828e80ab00f402083a6800702c400180b480a3038402a805101c108261a1832e809b013410480368c9f009c78c82928c5b0d6c3284037806e042c7b8462b800a01a2306c1db0a3117b622890be89c313846b88e1120f117ae821895a8bc3247c2e6c91d05ce24b22dec91f04861ffa2dacaf712590c961928a6a8b4f) (ReplayFast.packedGroup 6 0x92213cc5b9049321ec22a87950316148c4c341d7827e0b5448982f505aa36dc84c85a1089a35940c541bf81161b5404581bf03ae09241648a148493022c52541d785aa0b3c54841bf9afe022c09f82d502f305e448c41b982de3ca437c865d0e4a428409c419d8b32148a0c5d0831fd505e644e8173091211546cf87951f521be450b85990cba148c0c5413f8116028e00386248117022c08e80a28117028c1e380a30012022c0ce892b059e002436b891d02a612243ef81bf02f20b942e78dd7047e039c34d8d95054210cc09f87e88117028c18081b9014600240ce892b059e002448e86a5001211547f586f701ce022c47841b98b9a0b720dbc7cb10dd067625882fd029e3a4c74782c71d42069413c8d611a9a11ec22540a39afe028a0cdc1b51dde1c12051c61d000e028c523413d89121d4a051c0a3027a28bc0acc2f915d1028e52488a3027a066c14f82dd02b211542e784890962104c2dc818d09761be432e8d97123e3c242f7855b014a1ecc21590a1036e376c0b5831309da11ac0ce8515064e0d4c26d8741026e087c05180c51cf6113a0cec4ed0962194428f86bd05063c441438614833704f4163419988261afa0acc91f08aa367c37c865d0f2a05620cbc0110e1106362dc85c682b3056409c416b8b5a3a1209ec61d000e291c30e813c82b305cc3ce41558022378a09ec13d13f9052e1a58768827b0b5448f82d514920b3c16a8a2f027a228c0b98d9f0df219743928a44827b0b541678a2f0b7235840e082d502e6173c245813d0dee1be434d865d1b2e3c2430c85ee827b367c7f584531191047600382fa8207104424786ca8113001c49440738dd211841c54061828e0a3a027c9c50012240a021c6c30d8a1b6469783af08b2108a019c04b009e34ea003c61f0c3600cc02180070d661b5c36a8ded03ad00ce019861f0c46001c02183cd05b500ce30f861b1856010c2e680430d66188c0038043011201cc03086d5004a040c0a784ad0ce20aac228848f05ce0d0c2e5825f00ba090c8008ff51aea1aac35686af0b32166c6d48d970caa171c737906306be0d841ac843f0ae6112c0ae80331629040e004805d0bc20aac48e80090b7a1ffc247800920023fd435789210b3234a432a83f106a2171a044c009120624140b088f504860b9c1bc8fef032d01ce6bf86a5008710bc18e84b508ca188c37680730086186c2f380070c4637b41ce819c80e7186c31184fd1afe018403986bb011101ce3118a2f0c46292c31185e705ba07047e68d7f00c201cc0a786bb1fde408c29a81a505c60cec30440738d763fbc34a868105fe3da43178b8c808735fc08e402580122472003c61b000e010c09e8025027a001c021800900e624b2012c61f001224f44bd8297004901ce0c980728087001c3118061020604f4021814b0b9a04ec004805d0b4a05542e58159128a151424981771f721cc439d873d053636a430586c90d6a242c303830700fe10c421d857b0af20d3c4a141598012163c4914155801225342c789688087010c003414b800e17340038009125a001c0c98d7f061104f60038009026735fc4324103800e00246bf861f027a040c099897b029627ac4a54133800e188c18680090b4a055480082430d5a04cc6cb894d02ee25120aac0090492163c40341038c3e001c0048fef020625ec40690c712dd040e003806100ba188c6bf80090326187c09e849b0d763fbc26083cb02060b3c27083b51259040e00485a502b2040c4bd814b1295040e0048155020605e44a141598012202412184268207115c004815508ba118c0bc8103100505560048ff3060a203a09ec00910ee21e43f78389218e21bc7f78870823b188c45140078c3e0edc00386230dd9001e311891f0c4635fc16d811d0c36188c16d8d7f00c201740038acb11aa2a4409d86570319001e3118d7f027a0b6c12f815902aa234c46588b902ee1cc4073869b1b52001a0aac3f70372064c200815502ed056631182dd05b635fc05f81590372234a0acc405032635fc3118061092e06647e681550d6e17bc2cc853f074630ac79e85c6827b09244278851027a1fd208ec11d069a186c0cd411d8c36056407581931596047446a415982de03ac0c9860302d60ecc08e88cd1fde0562213c0090b4e251a1e6cda10dad0efe004891a876f188c294891e86f3002448288f50e9623f21a6c61f12b10aae004892684d3188c30d86d51495040e19b8243060e1aac35686af0d621b646cb8d290c9617bc1a68e2d020614fc18c8571014a37541d741979c620c1c70881968493210c004880282c3206c00487fa82b322e446a88d302b2220a030c1610c46018448f418d98562b1a0aac16f0e621cec07386631e3e062c0948c2b0b0e2b1a030c62302c212d430d801b0dda01846f6861f0c3605543118161031a0edc1248acb151e2adc55f83bf0ba215741b683d108690926030862302aa06346f684b50c36006c0b0839c831b187c6f684b50c36006c0b0819d031a2b2c0dcca8f16720de20c6c16f0c3e37b41fb861b02c23f3420085450bde1cc439d80e70cc639f40c680c5014a04320cec4b50036271c4e284bd1359066645c8ded02b33dec465873102ed05563118161055502560b78199032a0b8c77240618aa6188c33f84b50c36006c31181610dda188c0b08a2f0c46186c0b08a4b0c46)) (q (ReplayFast.packedGroup 6 0x6240ae80c51c3e029402e86a902220e041fc8a9a819f168404b8001019627ec68886fb0caa1be469786f701ce0eac2268411091612942e588a102520a24081816f1cfa3b2435486e3011e00bc1c080ce8207036c68886f91a5e0b644508289063204a437d8655095e11343c8810306fe08ec19c8fa507fa0d9403b805d00de007c0ae8419026e112a081c0db1a221be469788a105120c642e58d97091626c41fc80bf1e420e8a065c0db0206344437c865d0196036c0eb4103824a34440818178824b036c71d8d110492040e37b86f90d3619746cb830c8003168422680db024a344437c86fd1a5e1c6c0818001079e04fc4db88c505422aac0b782ab0512157437a83871cd2161209fc0db1a221be432e844d08220ec44dc88c702de04a470f83d28207036c68886f91a5e113425282f3117e2a7c4d98a9d02520a240b785cb07ce1bd41c08102824b1684226841101b605cc16480011a220f4c37c85d10b9e1974065c9d9207e23b204bc83101b6025c3fb882310be0bac712409781b604fc3f88db50ff100062d080971466344418786f70df21a6c32e8d97061a000456b40978b42036c24582210196025c0dc40cb81b6344437c8d2f0cba1bdc07380091372231c0b78e251cfa0a240c4802f1bf218fc35182ec812f172c68886f91b2e197437b8da9091615741ed86730e8e3a1c04b846106220dbc2e185c1063a1ebc06d875b1102032c3778643024a3d2c31e8e74863b167c2a041b9936e06e4462422181b6122c68886f70df21a6c32e8d97061e0c3400089d9037223b2000cd110df234bc32e86f71b5205cc06d848b1c761744446879f0f461d1c110828903121574339836f09ca181400085c30b821bba186c08b09160c32187cd110df2365c32e86f70d3628240b985cf1be216642ce828085e7113406d8d110dee1be437d80e71a5e195416488bf136604a41448e7d1d92023c371802f019f02bc26c80ce8593344437b80db059204fc4448f7b11c10b264e68f7b15b104960929020854b022c20a42558df21e620ccc5b3050905de2b88cbc81b7059406d8da102ee0664004833a8333036c1ab41778696036e30e862101b5037602f82411619036e0bb8a6d054a05dc16483271456367c50486f71c1603141878a5f01ba036c193814f00220bcc165901b051a066412a82910b42007c110859902fa070c33a85c682ef0a941938177063a0cac09383d9094e432c2cc85a11bba1f8c3f08199142d0cae18e82c914590c760bb82a5064e0c7409383d9094e432c2cc85a11bba00443db819914010c7618e82c900221eac4fc81998596104c179817f0966053c148845f03321c9c195431d864e0b242d089f905960fcc6cf86f90252365c37b848b1c1603141878a2520c62fa41de8bcd0aea2faa0bbc3271b3e1be46cb865d063a0b2424581771082049c1ec84a71c3e17bc2cc85a11bba151442d4177864e0d4425385a1063a0f642cc8ddd1b3e1be46cb8177106d0d4618e82c9105d0cae3b982ac854b0c9c152848106a20d6455583d9094e0cac2cc85a11bba2a6a1acc2a5064e120451d82a5064e129c2d083d90b32367c37c8d9702ee12046ee8a32854b0bd4164832706b2168451582c9064e053c14682471b3e1be46cb865d0dee1a6c2458a0d06f20a9450e4379829e146a1acca2b027e28721a8c3271b3e1be46cb831d059220bc2408849108e0f6425381770b3216846ee8844869f104c3e043278c3a18844578327069e0a742d087990df2365c19588b10d6e1664220434f863a1fca098c1310fc90d3634d865d1b2e15a218ecda106390d2e1648438864f0b2444f431d85920c741938009143e0cee2408a2e864f0024451831d859212cc17a814f1cae36e42a381ef851a11ec70a883503de358437042c985921a5c16487c9064d0c560458fbe85930cec1648009085228bc18a8617063a0b242d9808b0012292c0048a450ba2367c37c8d2f0cba05cc24584a5001210440c482890d96029418c83811d66290219dc2c900120c7451783150592002452481731b3e1be46cb86f70d36122c2e7900d1be202942cc85ef0a7e3e2c140432785920f5218ec2c906ad0c5600482c913f90c4e127828c861b0c346f842bf8d3a365c15f430d854a0c262cc824705010a960b98f090b9e17bc29582a4860f0f44868414d88360c52064c0c9029907ee07581fa860b022c00d42e981163f1a173c08b1b810b8604584748503022c140428581160a1213fc08b04fd0b7e04582de85bb022c17042db81160b6a16cc08b1f4106b60da81ac85af022c7a2427d811609f2167c45d07190006047800081fb0e1c07e427b84be09ea129c25320c90afe04582cf057d0b560458129050a16e42d042cf9f9635c2164c2f5058f022c18542ab8b3216e411085a08117022c16c83c701160b5c16c89fc81530ba405442a18996252a147c9050012271a141c87d027f113409f41bf93860024480408b81160224003808b07de0b540458da681531aac05480e71b52117422d8f788117022c0df8279897224aa0ebce3b133906fe04582d5141104fe094818a811735fc09f81bf0116001c31282c905aa245c24481d71132367c37c8d9702ee284c0dc898483af0bd46dc8db702da42642d08d110f4a226209fcd7f037e122476e81d7027e0b54477824984f216842268fa90b32) (q (ReplayFast.packedGroup 6 0x3fdc201819d022602747a6904f1e9d04de4a6887921222412099c1fb039904c628b821081db24fc06d8a86805318840144083803621d2014c623010600a412a892a81bb006c4bb40298c4600a2053c8cf02620af200fc5e31aba007c160825b055900a607680830206037405381330c3a053c17a885d0bba08ec04581c1062604dc01485990b6e28e43dc862909b6050c0528533046500a67a08d6100523a8a0d2c5c5050904ce05380ed0106040c06e861d168e08ec0e081331471029e0768083020603740b2861d168e029c11d413382660b5445641438b9e05cc0e0808b178208d405282150f723c242cc865b04fe1a6c7e041338f4e1a4c3b040a783820ba413e8599048e029c51c40ed92521ffc30e80830286053c17a80dd0e5e0a340b284890bba4234496801110ca172c68786f91a5e365c0d281c10626093417485990bd203b42a2819b0266248a0d2c86508aa24740d28fa90f2a16842cc8ddd1245050e3ff892911e224b40a1891c834b246c74a886483130c246f8413383a20a92080c49f0b8a376a071c7c51fba3d0c70540dd81ba020c48386230455037631180dd01c6040c30e830503ae306a071cd7f01ba0b2c07190c109fe062451440e3831222b206ec623010604cc30e826f05ea053c0d280c50ffe038c06e897681c70bd40a78291034a36e423f81bd1252017c22a848909761c0c32680531e8603140e58d5301c6040419e8f0c846308c4497426f925209bc406890312f6050c4a5426f89123d9212ac10314d10946729909682a327540a88902800327644eb8001120909266208583188508ee081801a846324fc76e88f28457040c4f2422181b6006a0f6c47f08de0e84118839e83af090441d41cd87c220ea0e5c2410ffd06e61c98394833b1efc7de418b891224aa0c4c0830205060680d8f3682f3115409d86371e5104c61cf816307410496178824b05160b8420985b9031a1a3413f41038c3a025a065c3e70a4a2d048384097819628ec6bf81030196025c0b78125118e072453c41258262032c04b816f020604940bac3e720e205d437c412594e2072445e410382a2032c04b8c59024a0b1a065c1031c76032c53641038206032e09880cb1c7606040c48d7f02f1062622a84810f2a29fa0c0ce3b0b9e05cc0a8848b0b7231640c6818102f3051446e40cb8262032c0b990bb01b62652065c1310312062c240817901b6032c22987951329032e06d819d019620920cec14702a2104c06d899308f2397440f83b11041062e06d89a5102e1e542298455134611e443f418982a216e42e78173091631640c68179030311546cf900d03161bdc37c80a505aa1a6c6cb842b050213bc2f78651008214fc6b08f8b039905e606d8145110d04c630e8130829705bc24585cb20ae0ca409e87310e7610cc0738dd120d20652098c131147605446b58151026205e40a58a3d02de172c1d98a310b9228d4229834f030204f20aecc0304c63012098c15d026205e606d898f01b626740aec14b02a209546cb85131be1052e30e8d7f029605e40a8818902de06745558849118e02fc22a813b1b3e072473d86fb14f2031432a85b9084a1da42918a9702ba0174032811113de0e4c18a419d94da05446b5819d11b2114c2898fa88313036c4dc89d9033a223a0a5cd7f029638ec51d814b0312054471d816f093e072c6b581b88397122c25b86f91b2e054484a8dda8373072c537414b82f2054406d848b037220644db814b1ad626bc22984b707da1be437d8d971a52075c82b414b817e036c0a8849f110211546cf86fb1a5207b44d085b9084a26bc1f6814a83db036c4408d9f0df2365c2e5848b0392418c230853f0e8e40144d9414b8b7207b47a887910f1e052c19a83371a7226cc71c8740837335fc0dc41d78b321da418c8e591c9506e606d899d02a2036c24581891ad6067443f888508a612dc0c58fa90dee1be4135834c833b11540c5819d1f5105e60dc8a1502a206e416f80db096a20b450490a102f224547c9827a837306e471d89fa839722ec54a81c98faa367a0dcc0db1301062685081518c4204fa000c5a1053a000209fc5a100023df42d08001053a040a09bc5c505d100066bf8000826338ec30e8a6c81db022c1428d27046900062d0844d000204c468880ed026e430444f41378b42113400081311a2203b430e88b11c762282076c6fb0caa1be432e86f701ce05bc094813b1cfa03b40c441318262036c860898c8263168406d898f05062672000c1310b423df42d08131000235fc68886f91fbe4052098c6210b42000408180db053a263204ac08b04a100a601c8284800316840148d1100020b6437b80e70c3a022c12582f11b160af404a827d1b4a03141ee8151054e07240ec84cd026208aa014c0010116168406d824b05e2423415e8da51c3209f409b82f1049611141708d8b0d1a00a209bc75710f604c610d81ca824b0b8c71288a08207036c4ce40018c3a0002067c26f173d032e23c89c8800335fc06580010b42033c68886f90cba40fc45040cf81b6344437c8d2f1102268474a8621136d032e6bf80010b42032c71d8131068222da065c5a101b604c44c6409781b6263a000cd7f0c4216840658a3b0b42036c00080cb1a221bec32a86f91a5e197437b80e7012e1134208848b094a033c4dc88c702de04ec73e81290512) (ReplayFast.packedGroup 6 0x70c4864103819e128c250812f0b1a162c29f81030ca618042cc85b300d608542ae893710e2368c4b5421581da21e46d18974829304dc38a8da90292255c4bc896d0f4242144a480c51c15052638f8dd10e2a1b64770897512d6257c2ae84b708b2364a09ec13712da25844888103054504de09b896d07ae258209bc3ed07b62572098c0cf01720104144410392f215744b640b9819e02e420184a3036212cc1368289051604f409b847706ea093473283530aca0262067cded0c4902e606781b10966128c250810304da02fc14580b9074e0e8c329847706d60dd41bb824d048e18047d682150e4e04c412a81090291091e0d8827b04420ad412385e1065e249c4328db302850ad6155894112ae256c4a984851f0d024e04984be833f024c6d740b98946022c2d986011c8605443298107017209340cf42ab84ea036c561410384da0aaa067c6310e4618942d88ddc8133040c04c857f019d07ae0f58c84855b0b9c10d8238827b1ed409e4083810604f2008c01102790aae348813c83db07b409e42a79e2e04f205dc0bb027906e60dc813c8303060409e42a585d204f206ac0d5027906b60d6813c83a3074409e42a19fae04f214ec4210279096e12d813c851740bc09e4289856a04f2143d03d02790a0e759813c84ff347c09e427d8a9204f20e1c1c3027908b6116813c84f70b4c09e4227844e04f2060c0c1027908a6114813c844b089409e421d843a04f210fc21f027907060e0813c847b08f409e4237846e04f2139c54b027907160e2813c846708cc09e40b7816e04f205ec0bd0279086e10d813c83133dec34f8731031109be42a813c84db153409e40bf817e04f2133c7931275098629c81f0803f08e414840118022007a05dc011017506060088180833700440cd42538022094a058c011016102d600880b480d70044035415f8022057a0d6c0110359074600881d084b70044162425580223caa126c0111ce1085e0088216848f00446b6405b8022016a11dc0111a8d08e60088740846b00446ae423180221582117c0110ba908ae0088dc4842b00442d441fb802234d20f8c01109b507be2fe80168397097c00d41bda08e2ac41eb8abc802f00440de84f1002e000416e822f031616ac0e5852d09b6140c28581dd041a04920e5c001000e18940008fdd05b506f600b800105ba08bc16d80070782377421584f30395005e00881bd0116007400082db0316005c15481fb0b8e07c430a4089811207bc1368a0e83df30ec1398c04802f005c6b9800103de06f20aec22b0a86057200bc1bd00020b7411782db042a08ac30882f9002d08ae5d28ba704c22e7a00bcbbb04ce005c1818543174d085616e822f05b6022c15481fb042907c627485030a5a07c426d42158112184400b827304da30ea044c089176d07ee278859283df0be416d41d78516075457241cd9096280c42641cb9f4618920dec007036f0004312419d833a06dc663826b19dd06de0ce827104c6335a0cecbfd17b209945f141958ef606541ed83df10b106563bd885707e62b4a0c6cd111bd217b20c5c18b00121db20c5c0010f6105ee7e1813c82ef08d409e417587d204f20adc4c51e610546236867a829700440da8eee828710e448d4001800204f2095c12b02b504fe11c813c815302a4710413d9b4e244c004802913f9026604c80ce826f02e41bb83a4825b068433f41258d422782081c0e1197232fc2b98cc081c303842be8577198503860bb8cba819f34142bd85811a1502662bc85831a1102260678ba6805318840008a090052179c09f808881271154229886c805300a406d8088805300a40008089012602640b789f90392225a04cc0930052022430e80010131024e014861d011204942f3810305e2024c0008a0b0b9627e407086b7027a156439884310919024e2cc8092824b00044c040e182de122425285cb065205d40a59057027a1cc439d8433085a10c40738da91ba2198c0ca86a91d0e41c475e808f075a0dc409687ac8133260c4c5887b07b205d42cc8ddd130d022600089128053104c2dc818d005212cc17a814f05221a3414240298bce049404c40018c4200a430e8001060a0224014c0e10002022c01484b305ea053c6dc8e5703dd038600082cb01331874081809881130224000c547000103761e883070aba1c542c2409983163d9204bc5b90ed1020e284823c80030c2c30e80011f62020c04b801b1ea242842dc842b05020a143288413031a0a1c1a940839afe3ec4185861d0c4624a4171892b09120372000cfb1010635fc04c85a106160b8c30e862301c204dc0008a69095212442e58a39057e19a44568f1f031e272a09bc6230c3a0c2c171892901c31684081848502a203766de8136813335fc0418fb106160b8c30e8623013200a42d08929000229a424885cb14720afc33487430c12155c19283f9078a204c4cd40018b4223ac83a8000813335fc7d885a106161874311810302a20b8c09b84851b79020e7d885a1005218743118d7f0106040c0a880dd0286038481d8098828712140a141518b421214081894b02a23b744bd40dd890a03740a1c231211e3ca206ec86910ce1e2c436408381ba006c04189491bf624ea070c86910ce06dc8404099817e050c070810d022e3c5c04c83f915fa3d5c7de40e181c206741118533098e05ec11e4143817e)))) (q (q (ReplayFast.packedGroup 6 0xdf2011c01b045a033c112808b0c9200040498007040e070c015851d0b8a18942ff85f704f6008c6ed86310086017408d8baf186609c46284043800e18942ff851d022e043417f813101a63b34204402381161d7c259814f0442112c04586490316001c6ed863100ce0eec01182590236010c204837b00b5019e00383a3022e04cc3eb80288057070c00d82250002072c01586130b8a185c16d829f0a3a180c103818b0126095c3e282910262051c0cb808d0a42031c0778611175603345d0402b803605840df401b845a033c1128093015a040c2f385fb032606745a180910036002421480f91ede1a0c34383a90c72190c015806681f3024c1168193019e06741128b430122149c08e81a301f206a628e8630823b00bc08e41a38126033c0ce82251686149c11681930122022c6a7907d004203e408ec4e3070e1c3a07ccce317be09ac66240238316001c28e819720de14f4204401b815a040c30b80010116047405681030bf6008c0458001000e185c214801b01f223dc4ad8f5d04e903e6049817301f227046888d251c5503e60498f7d0f0d02b614f85c5004708b40678225011619240498193033a2d0c048852703521a0c34386890752350c31c86430e2200ac0338b2517ca2f2c01180f90cfa02bc5ef837f070a18b45f040678126033c0ce82251686149c11681930122022c32481a300ce099459181fd004603e405640678c8e008c07c80af06fe0e141c3866b0c5a2fc2015c093044a2d0c11681930122033c0ce808b0c921ae401581cd034609c41318b4f199a07f407c81571a9e019c103804519150736049822d032600ac067819d044a2d0c2938091011619240e686471956338c07c80af06fe0e14316866a839b00ac048808b0c92024c1358c97198a2d346a780f903b602b605680090489064e0c9855e839713ac27781bc838f022c11080e3037f185c08141bd8112024a059c387016503762e5854501b9068e0d1827104c632820d1cbd504ca2f220c9c1931706098c5c2419384e209ac5c0416185523b12014c029101d005e0d08193002e0582039c0ab092a1c0429d831b00e500d60028034833f17cc2f2401b8036255a0c9c02910a10586014882481472d240f58ca28053064c0498671033e036c014800102c2213c7be86768053064c30185e70052028a0cfc671000220120c9c0070c060c14405418d800209e20bcc23f123d057e0be813c8297344c0d1824c82930efc4984143853638fa09ec001028504ee2438f34827325cc21489768263423400f40fb836a04c207bc4af02bd03d6060813881e301240a540a9815203c45b080fb171503c607b80f081e703d460e8b8f01e62cc209cc1c3047904de13683a28263140c130404f9afe03bc00085fb123e001c19785991146024c1ec81271b3e405c027412f97622ecc2bf8ba2825704ac0978ca7193a098c5e8412f825e04c41318bd30ae22f3a098cca50ae232a2097cc9f0ae2326a095c12b0aea15fc5fc8cd304c633aa095cce90256098c5fb857917f504ae668857919a904967ad8afe823b088448f40ef801203ba043c343010d03b60aa861481cb03b407281a08207000416d40ed81da2042080cf191a19017600381cd002e01740df40ef802e23c2076c0171051033e0f78092816700bc0008323083a1b0432280b3001204e456140b9872e35ba054cc1d16f203bc5c7405d87e60fb440e401780ba005c14f83010c2e0b6a02ec009125a005c14f830105b6064c17f811d05ca024c054869f04ca098c2fd8bee802f35fc00b8009124e04740048093031a219200bc0b9000e0bec3528093019e417c38186b504020a5c244817900ba179c04982970012005c59985450afe248c0808c34819f09ec35940b986020b6c05c86171fa102e600480b910d2024c22a813b052e3c0a05cc009000e2522049c08b0126000450f40938602022c0a1406b80020492021c001019e187c09880cf01720104250803d025e003c25181b100d6010c04585fd04420e8c1d383cb06d6040c12a809310ea070c09e40938442024c38186b5051203b44368201126503b611086f70e061b6435a8d930aba03b2081c2ab12ae254c4a785eb1a623b82021c1b10172003c0358131019e0104250803d025e040c00480db037a0aac4688ac915622af446b8129066e157409589f10c6a010c2cc829c825700240e381cb14f9040e06780b902620104250803d025e04dc08182ab12ae256c4a9894f1dc219cc19b86f7018a1b646d48f2d1c161782081c1030a1e033c05c8041007a04bc2508131029206c4007806b04aa091c0cf812b0b66171a095c28b025e04dc10a887910e221cc2ae812a851724cc2888908842b04dc14e8599042a368c4b5895f121e1574151419f808200f4097813721a6071c145893910e6067c100428b826e3b8438186b5025603b42ae828990e2080449b40ed81da080443c412b9dc21bec32a86f91a5e1bdc36c84a30b1214fc1d3865306d618042cc8f0b083e04ac80c886c8257364c1a48871025624da123c0cf017201042508103026225cc4b085111222434c0e3887504ce24ec14b8bdc8207033c05c8041007a04bc2508131029204dc00781b10206091c4ab823f03862442123c041007a04bc1238149026e128c12a82ab129e17ac77083371d561cd212ac23f03860492123c953047e) (q (ReplayFast.packedGroup 6 0x2ca16fc2df01650afe15f80b280ef01dc059407f80fe02ca037c06f016501f603e80b2817f02fc05942ff880a02ca17dc3f901650b361ff80b2820f041c0594109821202ca085c10b016501d603a80b280db01b40594105820a02ca06bc0d70165036606c80b281a3034405940b7816e02ca05ec0bd0165034e06980b284770ac411d4267888e0b320e7c205039d01460c58050833f198413341598b22067a0a5c1b50295049606d81588003000409242f584da0e92042c34301090bce1a1840c85e30d0c19642ed86860cc2145c36705150bae1b1828a85d30d9414542e786b60a2a170c35d05150b7e201828a857f0ff4145407780ee0a2a03fc07f051508f61aa828a83f70d7c14541c986c20a2a037c06f0515063e15f80090ea904b62e7818e81ef04b407b40a7847a029a0acc1fb085205bc25a81b7001206340ac813d03920af66bf829c83f7002414d41d5846a07540fd42b78a3a0a2a155c1cb051f184c0db41af8516101c059407b80f602ca0cec1af0b6206bc02084fb1676376a088c1110165033e067819c801700ec155828f0852355c27b800a851f0aac01d828f1aae16ec14242ab835e0a3e62a85b10b8d094e2fa8664825b06c40da812c83af0adc1ed82a882b30be48468fdd04960b9c29c81d704a6056212cc3fb0515091e01c801904b202c2008c247002103fe004828f055603fc15e420d842607e403541ad841a06b2148c92500120a42162c5b500120b1215ac2b5001225b216ec60f036d0b1e12182c684430244049834904410b660a682d90309078e04584f105a902a608980a90165068630a81b6821b04340d080b2835714040f181aa85b707f407242d986920892100c179030a0d1411241eb83d608041a481cc85ab022c7dd80f885a70ce4145421f8052087c82642cb87960f8c0ee423b843a086c11d42538456094a0e7c03909aa2b5426282c1039d0b2636d82a2800300047a9412580020492163c0011aa905260008148851f000414742c5800214d2161c0010bc1030e00080c28583000458442bf80021d7215ec00115710ade0008952856b000455e42ad80022b1a155c00111a90aa60008956854f000417f42a38002290214ec00111450a6e0008990830300045254095812a0602039c3e500e507860f08299841e01aa148c001148501f603e828a851b0da4145408181020a2a12dc6bb05150776761828a835b0774035402580020094517405d800201720cdc19b001a00a20b5c28d04960adc0b5825b03590a361568da485171a640008a3e80e704a4039428980022922141c001065d09fe000891e80a3065c2e34007800e014213dc0070bb50926003824884f3001c52640a3800e028a07ac00701e909de003828284df001c1374275800e1a2a0bdc00702f5020e00380828023001c00840a7800e029a138c007054d06e600381b88303001c0c041f9800e07e2135c0071c85096e003825a84cb001c50840c3800e030a131c007211509860038320842f001c10b4135800e04d212ac00704fd09360038626848f001c80d4245800e3e1211ec0071c0107ee00381fa8467001c5734231800e31f2117c007172d08b60038cf0844b001c6574221800e30fa10ac0071625081e00386008403001c67d41ef800e33fa0f5c00716bd07360038d028397001c62341c7800e2c1a0dfc00718fd06f60038bcc8353001c67941a3800e2e1a0cec00717d1066600382c2832b001c5ac4193800e2d6a0c2c007196505f60038c6682f3001c6584177800e2dda0b0c00718f5057e0038c1082af001c5be414d800e2d2209fc007173104ce0038b648263001c58f412f800e2e52096c199020504760038cfc823705040c34103800e05dc003813d0bf205f2080c007188103f600380f9073205da07cc007046503be6728ceb0afa33b2072c0071859038e0038afa819f001c63d8007062d033611c828c815f001c65a81db015e2d7466f81ff03ca34047b08c8e815f001c0578cb4818f001c0bb40b3800219fa057c1fd19bd02b60038c448127001c6214091800e2cba045c0070479019e003813e80bb05e4483405b805a0402028c4cf099208bc137404f83c63222021c04303e62c9a021cca703ee31aa015c0071835008e142800b82be001e000800b0126033c003812f004616546124023805609c4011402b98ae15fc62d4007800e013a014c2230ada3c6a011cc350afe30da010cc250b2a2e8a003c14f000e00843128df5020500862fd800b0b8d006e0a68926802f06a46a7400b8b8a06f404586491c96171404580231a9e41f4215800b01d6008411682250c9200040678093000e005c5d38c1716ea30dc6188c3b012202ca00bc017176e2cdc612861103fa055c0048862802f09c45b48ba117662eb40488527070e02bc32086451a861c4433e400b8116008c83e8d4f003608b406782250c9200040e5818b0126005c2e2861708560b6c0b086bd068600a407182570462002c07280ef03420a643fa40298986305c5ba8c37186230ec41c85270b4603f200bc08b0046353c83e800f003608b406786490002072c00386250bfe09ec3af825d099e147c00b84b3029e071c7898e5d00520e8c0ca87d6802f003c045825d09a61d7c13b800d0c92001c0c2802b008601541fa847100a2005a021c40b095e120c1dc812c80570e8c1b284470672) (ReplayFast.packedGroup 6 0x28a02dc1c1006d0026004805a8037002400d405d80120172039c0090c9d018e00482c280c300246af40038012000a028c00910c90136004892c80970024493401f801223c200cc27b023a15e40f7401580120062007c3ed0569001e007861f0bce007c21480070b5e0054026805100fe012a028c009029204041f982a9027221d40cf90b4809b013413680eb01ea0bb2026c3f10201005600f80070b5e003c30f8617094609b40c5807100a211dc238847d08fe0dcc1bb80c3002a128c13681c3030e050402640518852128c13682f5073e030405d82ed028202040b3404d8896099c04c401f801201ac0a4800f0c3e185c251826d003e04dc1298e5f1a9e030c2b580cf03ae0a5416280ee803f003c13680151d5a353c0a8826e802b00240a4800f0c2e09b408180890b8a02646b481ac801f0024136800f002a01340a4801f00d6014433386170b8a04ac6b481de80a3002402840558a22061200fc009003e01460a4800f02b9007e0048149009a0054007826d003e0bec02885c5042234dc0954051803e0b7c0e1804d09f200541138205009a003c251826d031616c41768ecd0161013600a8007009a089c6a78276809b002400781910291001e0c5800704de175c0284033801209fa00ac015003f003c004814904ca0066121827e802b09b405f8066801f003c251826d0316005423f81211a82060c15c82b3020601547d6823503a6007a00ac00f002a17642eb85d302b10056071800f0b8a185c13690d50ad61542007c18b000e05d412e811f04de11cc3af800f089608f42e3400f894609b46ed818b000e05d412e811f001e1d7c135861f002a03dc1768277022e02fa00ac0090292003c00c8015006613bc04440338066071427d806b04ee02fc04280630a22064a019c26f0bae05d4111810280130024294804c801300cc004829b009a017c01b807300ee013430d8009053a06040a3807905de06240128123049605ac030810f03a901de839818e80e701dc0a9807d06fe02540438072812b01dc03e80ab092a0dfc0198153009a0254148861b0c3e0db40c680ff1dda172c18386d0812b09641f5810080fb00cc026800900fa0b247f782910536013403b861f031a186c004816f05a20ecc0948c2b055901f6026800904b60a8a03bc04d00ee0bfc00482a3009a01dc0d782cd009a186c04b407780660134004855501360a6c1518add095603540c680a9015e0bcc03b807d00de11b414e8f91025a0b8c04a802481ab013424e82f3015f0f8c08040a9806e07040d2821281372c0c02640978522013400481810e66017a048c4c108d603641e18449043101ce004829d15ba01cc15140879856013202fc61f031900ce026808700be187c0c682f7004a05cc0b287bb009a002414e82a30122171c0198097050a2b740e08129058e06f2043c2f7004a013430f818d0c360594004829d030212a404382ff0135021e00481810952063402685551606021a02fc165001202bc035829d0152090402f814c81530024026861b0c3e063417b8025030212a40b280a9053902be026861b0c3e063417b802502ca00240e0829d0302084c25482b704ea02a6184809b854630ac0968adc812300242cc85b90be22b72043cadd025a0a8a02cc46b08fa081a026c009009a0af202bc07b1c95013601b82831b3e1be432e845501b6002414d8ecb207e049c56e813d024a009406a82891f521664152404b85be0c12021c4f50726067479f403d80fe02ca01bc06b000300ac16d804301ca076c048804d007a031c03384ef0002042c01b824100962bc41284001800200f40574001800200ac2c08c1303ca30ca01ec1db007a1a1402b404d80022bba01ec02b01ca024402180f90c9205ec274803d0a0614b411581f1049e016201ec001009a0394048804301f219241608039010e00f40e44087810e079460a857b1825021e80f8c38809b0134576405982f613a4281852d03e236b4566404380860244000815f03ce00aa021c04300af000409a40438002010c5768af1009b079457a404381ca19241608039008600f66bf81db0079010e07286490072089c0e480a901e2010c08f85c50501010e0728649058213bc07281db04a100f669580868003039402680e50a0e076c6a980e5021a03cc000805703b61ea4277803d0a0e134412082bf016e0b040d9804280af03940008af115e61a32026c50703b63d8a000c0e50a0e076c0008c01183207dc7b18b2a8003039428381db000201347b180f2809b1834072400181ca000406384e901f2076c28381b3009a134412082bf016e02f45708043808608e43a8404395be07f457a400181ca141c0ed85190002043405481fb0391000602181db01ca141c7b181d90002015c02c844b15be07cc575404381ca087428381db01360764120811509d6015c0b1804304aa119c23486be808706340ed80e50a0e3d8c0b180bf059215140218090822b141c0ed8f631ebe105c570820281e703cc08a40e5805603940ff809283f7022c27484d082870b4c15f82e880cb019431983ed0a221bec6948655087a050a075c0bf026d00ce01d8f3d03f600cc075430985fe0c1605f80b2860702fc17a430189ee0bb2179c1af09810a2e15b82d305150abe16983c281d703ac157408581d6021208bc0eb05e502ce08b80b28227044c0594115822a))) (q (ReplayFast.packedGroup 6 0x42c0e4808701f1007601980290bce151405680130076093417184d70796000c08680a5016e02f401b82cf003e00346f78050800b00a42e385991f2e1cec6e88004802700a42a280ad002313c427a8022800700a42a280ad0066179c001802b004e0044024856f058a072a008c61b00070a0c2f384b5036e00a40a28011003a004c2ab80290a8a032c00180ac802300cc01483e7092615141218f050dfa051438d8010806304ec014402f8c2e010a008c0110b1100b615f8143020a0aba010c603004242a2013c2cd012100462ab8012801700a41f183d100e20a42004c2bf03b9001609d82828007002c26f805d03ea000c002816302ed00160478008800701742bc8003004e04245c980270006017400581f500d601d40368109007e137c0b18229036a00440428187023204cc11780090072001409f803103450046013800300ba002c0fa84df0212058c5b08009011a0042013c003007e00bc013802d069208ba016c003005e04c2013c16300ba15e400581f5000600fc017803509be0afc69b8027162e2c740168009000a06aa013c4df0526009c33c863b00c601a40228b62806b143c5908b9b173a2d9c01a8072805f00fc02e800b03ea15e4114850f013a011c035820f03d207ac02982bf00b603a2001c0030201002e001800b04520582005c05d0af208a4606804f0a66002c1148c0b00c201740b1822900de2ffc0178b7080df08a40278109171101866b48613049a00ca023cde5053100be017804700c10176114817d00ba058c5b9405d800605e402e84df0452143c01f81f9029a0b6411280350011017626f805d011e1cb4004405d800604bc0848178807317e402e40038b06000c01c853300de002c112406f8072013e2878229041900e62be80ac800700e403c857d0b0613741a2800316fe089c63583cb01c2143c18c828d00de01fc0358f55009d01e60b1858309ba0d140ab800380720e0c017831f1a8a000a038c2d305d5002e00584f30075018e315800880af12b402b90670b8d00ae121802a80030004588400b8002002a02ec00103c5016600082d480af00042864055800241ea024c0011a0d010e0008fa2808300047d9403d80023cfa01dc0010a9d00e61f5802980020b22012c2a10049008614f8062803b098c012401585ae0092009cde10049004614f856c801f0a7c153400d82d201c408d40018002001e00a802a80030004007800105fe06dc009800105fe0b7c003801105f603f40218393073208841cb81db09620dfc0108fb7011a003404f801d04be00a403e8176805308c40be857905ba06fa006c1c7042a00341194021836a12c42ef821b000201b403a8235030e106405c4013800e000400982de8023001c00082df0022004e02e805500d500460e080110002070c0e281b1000e0bec009849f0aa205c47754013817e000401f8067074e01e40504011827a015c0c6800105fe0f2c1c987d10506012c00d8c6c801b139c004400780020bec003853f0a1e0bfc1e582df04da063404a800d05063cbc37e871b0b0a0b1425886f91b2e017405f817b04fa13a41c78397007e145c0cb841701da05542e2803d0172165c3b480fd0566012c0e080250cda04f2006c00d0319001e000803f017e194c17f82fb05be022c03384ef034e001c16081c109a214142e2826f0502068415880a1074e11a47da400780020bec05f803f0ca60bfc003813d00ce069c0d085c5055602b42ba8020801f00fc05f82770b66001a006c58d0e3e374479782828003000458180588003004417e80bf0022003c000800d0052005c07c827101063454009814f033500a625885df02fe0204139865908260bb2006c0bf001e003401d804100f6020a007c0bf007203e40078049001a00a404c807a809302fc0bd803901f21e5c00786150022012410f80c9012634dc0d64049801e02fc01c80f90296004201cc00f017e07b41d18229002205ec18280390092416c05a4049809203447938186802302fc000800f0022044403d802504e2005c019801f05ca06540d48347045901ee04082730bbe3b1403d80a7011207b41148198811303e4106825701f501ee2ef817b010209cc76284b107360e4400b80f9041a103c07d82bb0b8a165a008c0bf010209cc0078001002203e400b81ed0f2e066430a8025011200cc00b820100ba070403d8051003e3c3c09e4011817e0204139800f0226087c024809d1d8a3d3c2b18011013301d401b400f8c360264000800f0201026605f80810c260f1404c8fdd1a7d026605f808102f6398c19e81d1088611241e280d301ae03e40598039039e091c0c3403d81be027a000c0bf000200f4035409785060f6c1484059836e0c0c003826d0b66016204ac5030791024e0ad81710a0603ec1e480930745020604083a28127005c11b400f87ae003a044c503010f082c26840858436009203ec0030376190202dcda1004900fe01f801705ce0b84106403f802e06e403e803f002e022c279805b08520bc203ec01704f204f403e82848103005c045407d8b720c0202dc209007e0b52021c08b018e15440858d3703c1006600c827b0b0615ec0e640178086010402d8d4f0b8e005c745404380861714124802a80f3085c10d823b05f20332021c05b00f21714049802b0afe15e40568043039501e6130813c802f377400b4077847e) (q (ReplayFast.packedGroup 4 0x1bdc6d4800f058a0084026400b80020054080803f0942005c0098d7f027a002c00d8ba6802f00042d98025006d00561e58005012d004e6bf805080230afc002400f8c2e0002006c06500650006000818c80170a5c019400980520a0c025801b1d69001601b8005000e01fc1454005815e00a2001c05f000300a40008003079615542f38545015a001400b84f306660162002c0330002000c126802907c60fac179846b07960f44148800b001200b438686a70a5a019a001c0290a8a02b42f38049000614b4002856680070044014800302da11bc00380010926186c260804d059a172c14882c516020cfa002c61b0001000e00285e70076179c299852f00820004001801500ae171c24c85be800700cc00080030c36003c12640058066040401580290a1e0004166829101ba09a2000c0290a8a179c0568001001a00142748055007a14c40bc802907ce0f441658a5c801b00a401980010a8a02b42f3800d00320a3c01e824509e6002a006c001020200cc014823f07c60f9c15b89e4800300cc0158283005200cc0028545015a179c009803b0a660124011801d000201ac6a98076800300a42a280ad0bce004c01d853300920014011801d020e03e40db802f05c6031426b80030926070c15b8001096e034c37b800d01ce0144830801e8047) (ReplayFast.packedGroup 1 0x600046bf8013000e0a0c0058005002200fc00684a100d6002400085b3050d002e00582830062))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21471 : (runProg 6 (evenMask 217) (s21471,get4 s21471 0) p21471).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h23 h27 h30 h56 h64 h74 h78 h80 h87 h88 h91 h92 h108 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u123 := (R u124 (R u107 (R u91 Z3035 91) 107) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s21471 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4755 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1008,(R (R (R Z5423 u22 22) u23 23) u87 87),Z1008,Z1008⟩,⟨Z2086,(R (R (R Z7295 u16 16) u80 80) u88 88),Z2086,Z2086⟩,Z3209⟩,⟨⟨Z187,Z4926,Z187,Z187⟩,⟨(R (R Z1356 u74 74) u92 92),Z5641,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u109 Z2327 109),(R Z7459 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3519⟩,⟨⟨(R Z378 u16 16),(R Z5068 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1625,(R (R Z6281 u16 16) u80 80),Z1625,Z1625⟩,⟨(R u49 Z2579 49),(R Z7787 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3763⟩,⟨⟨(R u109 Z663 109),(R (R (R Z5208 u22 22) u23 23) u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1950,(R Z6982 u92 92),Z1950,Z1950⟩,(R u56 Z2856 56),(R Z4183 u78 78)⟩⟩,⟨⟨⟨Z35,Z4777,Z35,Z35⟩,⟨(R Z1091 u87 87),(R (R Z5512 u23 23) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2177,(R (R (R Z7339 u16 16) u80 80) u88 88),Z2177,Z2177⟩,(R u128 (R u124 Z3303 124) 128)⟩,⟨⟨(R u65 Z239 65),(R (R Z4968 u23 23) u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1489 u30 30),Z5738,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2361 109),(R Z7641 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3596⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5106 u23 23) u78 78) u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1755,Z6745,Z1755,Z1755⟩,Z2681,Z3832⟩,⟨⟨(R Z773 u80 80),Z5236,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1991,(R (R (R Z7175 u16 16) u74 74) u80 80),Z1991,Z1991⟩,Z2964,Z4246⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4837,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u56 Z1220 56),(R (R Z5543 u23 23) u87 87),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u43 Z2225 43),(R (R (R Z7364 u16 16) u30 30) u80 80),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3375⟩,⟨⟨Z292,Z5006,Z292,Z292⟩,⟨Z1515,Z5773,Z1515,Z1515⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7679 u88 88),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3641⟩,⟨⟨(R u107 Z542 107),(R Z5138 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1833,(R Z6794 u88 88),Z1833,Z1833⟩,(R u56 Z2745 56),Z3881⟩,⟨⟨Z920,Z5271,Z920,Z920⟩,⟨Z2043,(R Z7200 u74 74),Z2043,Z2043⟩,(R u43 Z3011 43),(R (R Z4400 u23 23) u87 87)⟩⟩,⟨⟨⟨Z159,(R Z4904 u78 78),Z159,Z159⟩,⟨Z1309,(R (R Z5571 u23 23) u87 87),Z1309,Z1309⟩,⟨(R u45 Z2310 45),Z7406,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3455⟩,⟨⟨Z348,Z5041,Z348,Z348⟩,⟨(R Z1571 u78 78),Z5972,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u49 Z2527 49),(R (R Z7739 u30 30) u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3688⟩,⟨⟨(R Z590 u16 16),(R Z5160 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1882,(R (R Z6885 u16 16) u80 80),Z1882,Z1882⟩,Z2827,Z4092⟩,⟨⟨Z992,(R (R Z5330 u23 23) u87 87),Z992,Z992⟩,⟨Z2060,(R (R Z7251 u74 74) u92 92),Z2060,Z2060⟩,(R u109 Z3150 109),Z4646⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4761 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1025,(R (R (R Z5429 u22 22) u23 23) u87 87),Z1025,Z1025⟩,⟨(R Z2096 u120 120),(R (R Z7299 u16 16) u80 80),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R Z3235 u64 64)⟩,⟨⟨Z192,Z4930,Z192,Z192⟩,⟨(R u91 Z1403 91),Z5709,(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u45 Z2332 45),(R Z7508 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3525⟩,⟨⟨Z386,(R Z5075 u78 78),Z386,Z386⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z6456 u88 88) u92 92),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2613 113),Z7837,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3773⟩,⟨⟨(R Z693 u16 16),(R Z5216 u22 22),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1964,(R (R Z7053 u16 16) u80 80),Z1964,Z1964⟩,(R (R u56 Z2864 56) u64 64),(R (R Z4198 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4789,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1128,(R (R Z5516 u23 23) u87 87),Z1128,Z1128⟩,⟨(R (R Z2204 u74 74) u108 108),(R (R (R Z7344 u16 16) u30 30) u80 80),(R (R Z2204 u74 74) u108 108),(R (R Z2204 u74 74) u108 108)⟩,Z3321⟩,⟨⟨Z256,(R (R Z4972 u23 23) u87 87),Z256,Z256⟩,⟨Z1493,Z5746,Z1493,Z1493⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7649 u88 88) u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3613⟩,⟨⟨Z472,(R (R (R Z5110 u23 23) u78 78) u87 87),Z472,Z472⟩,⟨Z1774,(R Z6762 u74 74),Z1774,Z1774⟩,(R u49 Z2694 49),Z3854⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5241,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1995,(R (R (R (R Z7179 u16 16) u30 30) u74 74) u80 80),Z1995,Z1995⟩,(R u124 Z2973 124),(R (R Z4260 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4858,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1278 u27 27),(R (R Z5549 u23 23) u87 87),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u107 Z2239 107),(R (R (R Z7368 u16 16) u30 30) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3388⟩,⟨⟨Z309,Z5012,Z309,Z309⟩,⟨Z1546,Z5782,Z1546,Z1546⟩,⟨(R u113 Z2508 113),(R Z7695 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3658⟩,⟨⟨(R u107 Z551 107),(R Z5143 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1853,(R (R Z6820 u30 30) u88 88),Z1853,Z1853⟩,Z2770,Z3886⟩,⟨⟨Z924,Z5284,Z924,Z924⟩,⟨Z2048,(R (R Z7227 u74 74) u88 88),Z2048,Z2048⟩,Z3105,(R (R Z4404 u23 23) u87 87)⟩⟩,⟨⟨⟨Z164,(R Z4910 u78 78),Z164,Z164⟩,⟨Z1316,(R (R Z5579 u23 23) u87 87),Z1316,Z1316⟩,⟨(R u109 Z2314 109),(R Z7429 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3462⟩,⟨⟨(R Z352 u87 87),Z5049,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1582,(R (R Z6108 u16 16) u80 80),Z1582,Z1582⟩,⟨(R u113 Z2549 113),(R Z7759 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3712⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R Z5171 u78 78),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R Z1889 u108 108),(R (R (R Z6901 u16 16) u74 74) u80 80),(R Z1889 u108 108),(R Z1889 u108 108)⟩,(R (R Z2836 u87 87) u120 120),(R Z4124 u78 78)⟩,⟨⟨Z996,(R (R Z5339 u23 23) u87 87),Z996,Z996⟩,⟨Z2064,(R (R Z7259 u30 30) u74 74),Z2064,Z2064⟩,(R Z3179 u64 64),Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4768,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5442 u22 22),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z7311 u16 16) u30 30) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u128 Z3241 128)⟩,⟨⟨(R u1 Z200 1),(R (R Z4938 u23 23) u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R u91 Z1411 91) u92 92) u123 123),Z5716,(R (R (R u91 Z1411 91) u92 92) u123 123),(R (R (R u91 Z1411 91) u92 92) u123 123)⟩,⟨(R u45 Z2336 45),(R Z7578 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3560⟩,⟨⟨(R Z402 u88 88),(R Z5083 u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z6536 u30 30) u92 92),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u56 Z2647 56),Z3817⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z5225 u23 23) u87 87),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1975,(R (R Z7064 u16 16) u80 80),Z1975,Z1975⟩,(R u113 Z2924 113),Z4212⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4815 u23 23) u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1140,(R (R Z5533 u23 23) u87 87),Z1140,Z1140⟩,⟨(R u43 Z2213 43),(R (R (R Z7355 u16 16) u80 80) u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3326⟩,⟨⟨(R Z271 u22 22),(R (R Z4978 u23 23) u87 87),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1503,Z5756,Z1503,Z1503⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7654 u30 30) u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3617⟩,⟨⟨Z478,(R Z5117 u78 78),Z478,Z478⟩,⟨Z1781,(R (R Z6773 u16 16) u80 80),Z1781,Z1781⟩,(R u113 Z2713 113),Z3873⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5260,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2018,(R (R (R Z7183 u16 16) u74 74) u80 80),Z2018,Z2018⟩,(R u124 Z2984 124),(R (R Z4382 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4867,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1286,(R (R Z5558 u23 23) u87 87),Z1286,Z1286⟩,⟨(R u43 Z2246 43),(R (R Z7386 u16 16) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3418⟩,⟨⟨Z328,Z5016,Z328,Z328⟩,⟨Z1552,Z5816,Z1552,Z1552⟩,⟨(R u113 Z2513 113),Z7723,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3671⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R Z5149 u78 78),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1863,(R (R Z6839 u30 30) u92 92),Z1863,Z1863⟩,(R Z2782 u120 120),(R (R Z3996 u23 23) u87 87)⟩,⟨⟨(R Z960 u27 27),Z5301,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u56 Z2052 56),(R (R Z7234 u74 74) u88 88),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u45 Z3121 45),Z4468⟩⟩,⟨⟨⟨Z175,(R Z4914 u78 78),Z175,Z175⟩,⟨Z1323,Z5600,Z1323,Z1323⟩,⟨(R u109 Z2319 109),(R (R Z7444 u30 30) u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3467⟩,⟨⟨Z357,(R (R (R Z5059 u23 23) u78 78) u87 87),Z357,Z357⟩,⟨(R u91 Z1599 91),(R (R (R Z6246 u16 16) u80 80) u88 88),(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u113 Z2553 113),(R Z7769 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3735⟩,⟨⟨(R u45 Z627 45),(R Z5177 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1913,(R (R Z6917 u16 16) u80 80),Z1913,Z1913⟩,(R u56 Z2841 56),(R (R (R Z4136 u23 23) u78 78) u87 87)⟩,⟨⟨Z1000,Z5377,Z1000,Z1000⟩,⟨(R u56 Z2068 56),(R Z7276 u74 74),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R (R Z3184 u30 30) u64 64),Z4734⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4773,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1068 u23 23),(R Z5494 u22 22),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R (R Z7333 u16 16) u80 80) u88 88) u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u128 Z3294 128)⟩,⟨⟨(R u65 Z221 65),(R Z4955 u22 22),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1427,Z5730,Z1427,Z1427⟩,⟨(R u109 Z2356 109),(R (R Z7634 u30 30) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3583⟩,⟨⟨Z406,(R (R Z5101 u22 22) u78 78),Z406,Z406⟩,⟨Z1731,(R (R Z6715 u16 16) u80 80),Z1731,Z1731⟩,(R u124 Z2668 124),Z3828⟩,⟨⟨(R Z748 u16 16),(R (R Z5229 u23 23) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1985,(R Z7143 u30 30),Z1985,Z1985⟩,Z2946,Z4231⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4820 u23 23) u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1145 u88 88),(R (R Z5537 u23 23) u87 87),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u43 Z2221 43),(R (R (R Z7359 u16 16) u80 80) u92 92),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3353⟩,⟨⟨Z277,Z5002,Z277,Z277⟩,⟨Z1509,Z5767,Z1509,Z1509⟩,⟨(R Z2457 u16 16),(R Z7673 u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3632⟩,⟨⟨(R u43 Z516 43),(R Z5121 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u107 Z1815 107),Z6779,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2720 113),Z3877⟩,⟨⟨Z883,Z5267,Z883,Z883⟩,⟨Z2026,(R (R Z7190 u74 74) u88 88),Z2026,Z2026⟩,(R u124 Z2988 124),(R (R Z4392 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4878,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1296 91),(R (R Z5565 u23 23) u87 87),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R u45 Z2299 45),(R (R Z7392 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3439⟩,⟨⟨Z335,Z5028,Z335,Z335⟩,⟨Z1563,Z5852,Z1563,Z1563⟩,⟨(R u113 Z2518 113),(R (R Z7733 u30 30) u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3680⟩,⟨⟨Z581,(R Z5155 u78 78),Z581,Z581⟩,⟨Z1873,(R Z6848 u30 30),Z1873,Z1873⟩,(R u56 Z2789 56),(R (R Z4068 u23 23) u87 87)⟩,⟨⟨(R Z985 u87 87),Z5312,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2056,(R Z7244 u74 74),Z2056,Z2056⟩,(R u109 Z3141 109),Z4584⟩⟩,⟨⟨⟨Z181,(R Z4920 u78 78),Z181,Z181⟩,⟨Z1340,Z5607,Z1340,Z1340⟩,⟨(R u109 Z2323 109),(R Z7453 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3495⟩,⟨⟨Z365,(R Z5064 u78 78),Z365,Z365⟩,⟨(R u91 Z1611 91),(R (R (R Z6257 u16 16) u30 30) u80 80),(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u113 Z2557 113),(R Z7774 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3759⟩,⟨⟨(R u45 Z634 45),(R Z5186 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u109 Z1930 109),(R (R Z6926 u16 16) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u56 Z2847 56),(R Z4166 u78 78)⟩,⟨⟨Z1004,(R (R (R Z5418 u22 22) u23 23) u87 87),Z1004,Z1004⟩,⟨Z2079,(R Z7284 u74 74),Z2079,Z2079⟩,(R u128 Z3195 128),Z4750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4757 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1009,(R (R (R Z5424 u22 22) u23 23) u87 87),Z1009,Z1009⟩,⟨Z2088,(R (R Z7296 u16 16) u80 80),Z2088,Z2088⟩,Z3211⟩,⟨⟨Z189,Z4927,Z189,Z189⟩,⟨(R (R Z1357 u74 74) u92 92),Z5642,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u109 Z2328 109),(R (R Z7502 u88 88) u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3521⟩,⟨⟨(R Z379 u16 16),(R Z5071 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1630,(R Z6304 u88 88),Z1630,Z1630⟩,⟨(R u113 Z2602 113),(R Z7788 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3764⟩,⟨⟨(R u109 Z664 109),(R Z5209 u22 22),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1956,Z6990,Z1956,Z1956⟩,(R u56 Z2859 56),(R Z4184 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4782,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1094 u87 87),(R (R Z5513 u23 23) u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2178,(R (R (R Z7340 u16 16) u80 80) u88 88),Z2178,Z2178⟩,(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨Z244,(R (R Z4969 u23 23) u87 87),Z244,Z244⟩,⟨(R Z1490 u30 30),Z5741,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2363 109),(R (R (R Z7643 u30 30) u88 88) u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3606⟩,⟨⟨(R Z455 u74 74),(R (R (R Z5107 u23 23) u78 78) u87 87),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1756,(R Z6753 u74 74),Z1756,Z1756⟩,(R u49 Z2682 49),Z3842⟩,⟨⟨(R Z774 u80 80),Z5238,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1992,(R (R (R (R Z7176 u16 16) u74 74) u80 80) u88 88),Z1992,Z1992⟩,Z2965,Z4247⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4849,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u56 Z1221 56),(R (R Z5544 u23 23) u87 87),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u107 Z2232 107),(R (R (R Z7365 u16 16) u30 30) u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3378⟩,⟨⟨(R Z295 u78 78),Z5007,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1516,Z5774,Z1516,Z1516⟩,⟨(R u49 Z2505 49),(R Z7682 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3652⟩,⟨⟨(R u107 Z545 107),(R Z5139 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1837,(R Z6796 u92 92),Z1837,Z1837⟩,(R u56 Z2746 56),Z3882⟩,⟨⟨Z921,Z5272,Z921,Z921⟩,⟨Z2044,(R Z7216 u74 74),Z2044,Z2044⟩,(R u43 Z3016 43),(R (R Z4401 u23 23) u87 87)⟩⟩,⟨⟨⟨Z160,(R Z4905 u78 78),Z160,Z160⟩,⟨Z1310,(R (R Z5572 u23 23) u87 87),Z1310,Z1310⟩,⟨(R u45 Z2311 45),(R Z7423 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3456⟩,⟨⟨(R Z349 u87 87),Z5042,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1572,(R Z5984 u88 88),Z1572,Z1572⟩,⟨(R u49 Z2528 49),(R Z7752 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3707⟩,⟨⟨(R Z591 u16 16),(R Z5163 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1884 u108 108),Z6887,(R Z1884 u108 108),(R Z1884 u108 108)⟩,Z2830,Z4104⟩,⟨⟨Z993,(R (R Z5334 u23 23) u87 87),Z993,Z993⟩,⟨(R u56 Z2061 56),(R (R Z7253 u74 74) u92 92),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u109 Z3151 109),Z4648⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4763 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1031,(R (R (R Z5430 u22 22) u23 23) u87 87),Z1031,Z1031⟩,⟨(R Z2099 u120 120),(R (R Z7300 u16 16) u80 80),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R Z3236 u64 64)⟩,⟨⟨Z193,Z4931,Z193,Z193⟩,⟨(R (R (R u91 Z1408 91) u92 92) u123 123),Z5710,(R (R (R u91 Z1408 91) u92 92) u123 123),(R (R (R u91 Z1408 91) u92 92) u123 123)⟩,⟨(R u45 Z2333 45),Z7520,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3546⟩,⟨⟨Z392,(R Z5077 u78 78),Z392,Z392⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R Z6458 u30 30) u88 88),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2614 113),Z7843,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3800⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5221 u22 22),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1965,(R (R (R Z7056 u16 16) u80 80) u88 88),Z1965,Z1965⟩,(R (R u56 Z2865 56) u64 64),(R (R Z4200 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4799 u22 22) u23 23) u87 87),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1131,(R (R Z5519 u23 23) u87 87),Z1131,Z1131⟩,⟨(R (R Z2205 u74 74) u108 108),(R (R Z7345 u16 16) u80 80),(R (R Z2205 u74 74) u108 108),(R (R Z2205 u74 74) u108 108)⟩,Z3322⟩,⟨⟨Z262,(R (R Z4973 u23 23) u87 87),Z262,Z262⟩,⟨Z1495,Z5752,Z1495,Z1495⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7650 u88 88) u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3614⟩,⟨⟨Z475,(R (R (R Z5113 u23 23) u78 78) u87 87),Z475,Z475⟩,⟨Z1775,(R (R (R Z6767 u16 16) u80 80) u88 88),Z1775,Z1775⟩,(R u49 Z2700 49),Z3861⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5242,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1996,(R (R (R Z7180 u16 16) u74 74) u80 80),Z1996,Z1996⟩,(R u124 Z2975 124),(R (R Z4370 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4859,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1281 91),(R (R Z5550 u23 23) u87 87),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨(R (R (R u107 Z2241 107) u108 108) u123 123),(R (R Z7373 u16 16) u80 80),(R (R (R u107 Z2241 107) u108 108) u123 123),(R (R (R u107 Z2241 107) u108 108) u123 123)⟩,Z3395⟩,⟨⟨Z318,Z5013,Z318,Z318⟩,⟨Z1547,Z5788,Z1547,Z1547⟩,⟨(R u113 Z2509 113),(R Z7697 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3661⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R Z5146 u78 78),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1858,(R Z6824 u88 88),Z1858,Z1858⟩,Z2779,Z3906⟩,⟨⟨Z926,Z5287,Z926,Z926⟩,⟨Z2049,(R (R (R Z7228 u74 74) u88 88) u92 92),Z2049,Z2049⟩,(R u45 Z3108 45),(R (R Z4414 u23 23) u87 87)⟩⟩,⟨⟨⟨Z172,(R Z4911 u78 78),Z172,Z172⟩,⟨Z1317,(R (R Z5580 u23 23) u87 87),Z1317,Z1317⟩,⟨(R u109 Z2315 109),(R Z7430 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3463⟩,⟨⟨Z353,Z5050,Z353,Z353⟩,⟨Z1588,(R (R Z6234 u16 16) u80 80),Z1588,Z1588⟩,⟨(R u113 Z2550 113),(R Z7760 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3713⟩,⟨⟨(R (R (R (R Z617 u74 74) u80 80) u92 92) u108 108),(R Z5172 u78 78),(R (R (R (R Z617 u74 74) u80 80) u92 92) u108 108),(R (R (R (R Z617 u74 74) u80 80) u92 92) u108 108)⟩,⟨Z1890,(R Z6906 u74 74),Z1890,Z1890⟩,(R (R Z2837 u87 87) u120 120),(R (R (R Z4133 u23 23) u78 78) u87 87)⟩,⟨⟨Z997,Z5368,Z997,Z997⟩,⟨(R u56 Z2065 56),(R (R Z7262 u30 30) u74 74),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R (R Z3180 u30 30) u64 64),Z4708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4769 u22 22),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5456 u22 22),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7314 u16 16) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u1 Z201 1),Z4946,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R u91 Z1412 91) u123 123),Z5720,(R (R u91 Z1412 91) u123 123),(R (R u91 Z1412 91) u123 123)⟩,⟨(R u45 Z2337 45),Z7586,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3561⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R (R (R Z5088 u22 22) u23 23) u78 78) u87 87),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6574 u30 30),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R Z2652 u60 60),Z3823⟩,⟨⟨Z724,(R (R Z5226 u23 23) u87 87),Z724,Z724⟩,⟨Z1981,(R (R Z7065 u16 16) u80 80),Z1981,Z1981⟩,(R u113 Z2928 113),Z4220⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4816 u23 23) u87 87),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1142 u88 88),(R (R Z5534 u23 23) u87 87),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u43 Z2214 43),(R (R (R Z7356 u16 16) u80 80) u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3327⟩,⟨⟨(R Z272 u22 22),Z4985,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1504,Z5760,Z1504,Z1504⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7655 u30 30) u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3618⟩,⟨⟨Z483,(R Z5118 u78 78),Z483,Z483⟩,⟨Z1782,(R (R Z6775 u16 16) u80 80),Z1782,Z1782⟩,(R u113 Z2714 113),Z3874⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5261,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2020,(R (R (R Z7184 u16 16) u74 74) u80 80),Z2020,Z2020⟩,(R u124 Z2985 124),(R (R Z4384 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4868,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1287,(R (R Z5560 u23 23) u87 87),Z1287,Z1287⟩,⟨(R u43 Z2247 43),(R (R Z7388 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3433⟩,⟨⟨Z330,Z5019,Z330,Z330⟩,⟨Z1554,Z5818,Z1554,Z1554⟩,⟨(R u113 Z2515 113),Z7724,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3672⟩,⟨⟨Z565,(R Z5150 u78 78),Z565,Z565⟩,⟨Z1866,(R Z6843 u92 92),Z1866,Z1866⟩,(R Z2784 u120 120),Z4048⟩,⟨⟨(R u91 Z970 91),Z5302,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z2053,(R (R Z7235 u74 74) u88 88),Z2053,Z2053⟩,(R u109 Z3134 109),Z4548⟩⟩,⟨⟨⟨Z178,(R Z4915 u78 78),Z178,Z178⟩,⟨Z1327,Z5602,Z1327,Z1327⟩,⟨(R u109 Z2320 109),(R Z7448 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3488⟩,⟨⟨Z359,(R Z5060 u78 78),Z359,Z359⟩,⟨Z1601,(R (R (R Z6248 u16 16) u80 80) u88 88),Z1601,Z1601⟩,⟨(R u113 Z2554 113),(R Z7770 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3739⟩,⟨⟨(R u45 Z628 45),(R Z5178 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u109 Z1918 109),(R (R (R Z6920 u16 16) u80 80) u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u56 Z2843 56),(R Z4152 u78 78)⟩,⟨⟨Z1001,Z5403,Z1001,Z1001⟩,⟨(R u56 Z2069 56),(R Z7279 u74 74),(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R u128 Z3185 128),(R (R Z4737 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4774,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1076,(R Z5498 u22 22),Z1076,Z1076⟩,⟨Z2155,(R (R (R (R Z7334 u16 16) u30 30) u80 80) u88 88),Z2155,Z2155⟩,(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨(R u65 Z226 65),(R Z4960 u22 22),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1430,Z5731,Z1430,Z1430⟩,⟨(R u109 Z2357 109),(R Z7638 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3589⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5102 u23 23) u78 78) u87 87),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1742,(R (R Z6732 u16 16) u80 80),Z1742,Z1742⟩,(R u124 Z2669 124),Z3829⟩,⟨⟨(R Z749 u16 16),(R (R Z5230 u23 23) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1986,Z7155,Z1986,Z1986⟩,Z2952,Z4232⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4821 u23 23) u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1146,(R (R Z5540 u23 23) u87 87),Z1146,Z1146⟩,⟨(R u43 Z2222 43),(R (R (R Z7360 u16 16) u80 80) u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3357⟩,⟨⟨Z283,Z5003,Z283,Z283⟩,⟨Z1510,Z5768,Z1510,Z1510⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7674 u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3635⟩,⟨⟨(R u43 Z519 43),(R Z5122 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u107 Z1818 107),(R Z6781 u88 88),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2726 113),Z3878⟩,⟨⟨(R Z904 u22 22),Z5268,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z2028,(R Z7191 u74 74),Z2028,Z2028⟩,Z2990,(R (R Z4396 u23 23) u87 87)⟩⟩,⟨⟨⟨Z139,Z4882,Z139,Z139⟩,⟨Z1299,(R (R Z5566 u23 23) u87 87),Z1299,Z1299⟩,⟨(R u45 Z2300 45),(R (R Z7393 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3451⟩,⟨⟨Z341,Z5034,Z341,Z341⟩,⟨(R Z1568 u78 78),Z5855,(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u113 Z2521 113),(R (R Z7735 u30 30) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3682⟩,⟨⟨(R Z586 u16 16),(R Z5156 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1875,(R Z6851 u30 30),Z1875,Z1875⟩,(R u56 Z2792 56),Z4077⟩,⟨⟨Z989,(R (R (R Z5313 u22 22) u23 23) u87 87),Z989,Z989⟩,⟨(R u56 Z2057 56),(R Z7246 u74 74),(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u109 Z3143 109),Z4588⟩⟩,⟨⟨⟨Z184,(R Z4922 u22 22),Z184,Z184⟩,⟨Z1342,Z5611,Z1342,Z1342⟩,⟨(R u109 Z2324 109),(R Z7455 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3498⟩,⟨⟨Z369,(R Z5065 u78 78),Z369,Z369⟩,⟨Z1614,(R (R (R Z6258 u16 16) u30 30) u80 80),Z1614,Z1614⟩,⟨(R u113 Z2558 113),(R Z7779 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3760⟩,⟨⟨(R u109 Z657 109),(R Z5192 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u109 Z1931 109),(R (R Z6928 u16 16) u80 80),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u56 Z2850 56),(R Z4168 u78 78)⟩,⟨⟨Z1005,(R (R (R Z5420 u22 22) u23 23) u87 87),Z1005,Z1005⟩,⟨Z2080,(R Z7287 u74 74),Z2080,Z2080⟩,(R u128 Z3197 128),(R Z4751 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4758 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1018,(R (R (R Z5425 u22 22) u23 23) u87 87),Z1018,Z1018⟩,⟨Z2090,(R (R (R Z7297 u16 16) u80 80) u92 92),Z2090,Z2090⟩,(R Z3232 u64 64)⟩,⟨⟨Z190,Z4928,Z190,Z190⟩,⟨(R (R Z1359 u74 74) u92 92),Z5645,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u45 Z2330 45),(R (R Z7503 u30 30) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3522⟩,⟨⟨Z380,(R Z5072 u78 78),Z380,Z380⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z6312 u92 92),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2604 113),Z7833,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3765⟩,⟨⟨(R Z665 u78 78),(R Z5211 u22 22),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1959,(R Z6999 u92 92),Z1959,Z1959⟩,(R (R u56 Z2861 56) u64 64),(R Z4188 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4783,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1126,(R (R Z5514 u23 23) u87 87),Z1126,Z1126⟩,⟨(R Z2202 u108 108),(R (R (R Z7341 u16 16) u80 80) u88 88),(R Z2202 u108 108),(R Z2202 u108 108)⟩,(R u128 (R Z3314 u120 120) 128)⟩,⟨⟨Z247,(R (R Z4970 u23 23) u87 87),Z247,Z247⟩,⟨(R Z1491 u30 30),Z5742,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7647 u88 88) u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3609⟩,⟨⟨Z466,(R (R (R Z5108 u23 23) u78 78) u87 87),Z466,Z466⟩,⟨Z1768,(R (R Z6754 u74 74) u92 92),Z1768,Z1768⟩,(R u49 Z2687 49),Z3847⟩,⟨⟨(R Z775 u80 80),Z5239,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1993,(R (R (R Z7177 u16 16) u74 74) u80 80),Z1993,Z1993⟩,(R Z2968 u60 60),Z4248⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4851,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1222 u22 22) u23 23),(R (R Z5545 u23 23) u87 87),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨(R u107 Z2234 107),(R (R (R Z7366 u16 16) u30 30) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3380⟩,⟨⟨Z300,Z5010,Z300,Z300⟩,⟨Z1517,Z5777,Z1517,Z1517⟩,⟨(R u113 Z2506 113),(R Z7690 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3653⟩,⟨⟨(R u107 Z547 107),(R Z5140 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1849,Z6801,Z1849,Z1849⟩,(R u56 Z2748 56),Z3884⟩,⟨⟨Z922,Z5275,Z922,Z922⟩,⟨Z2046,(R (R Z7217 u74 74) u92 92),Z2046,Z2046⟩,(R u128 (R u124 Z3089 124) 128),(R (R Z4402 u23 23) u87 87)⟩⟩,⟨⟨⟨Z161,(R (R (R Z4907 u23 23) u78 78) u87 87),Z161,Z161⟩,⟨Z1311,(R (R Z5575 u23 23) u87 87),Z1311,Z1311⟩,⟨(R u45 Z2312 45),(R (R Z7424 u88 88) u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3458⟩,⟨⟨(R Z350 u87 87),Z5045,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1575,(R Z5992 u92 92),Z1575,Z1575⟩,⟨(R u49 Z2530 49),(R Z7756 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3708⟩,⟨⟨(R (R (R (R Z614 u74 74) u80 80) u92 92) u108 108),(R Z5166 u78 78),(R (R (R (R Z614 u74 74) u80 80) u92 92) u108 108),(R (R (R (R Z614 u74 74) u80 80) u92 92) u108 108)⟩,⟨(R Z1885 u108 108),(R Z6892 u30 30),(R Z1885 u108 108),(R Z1885 u108 108)⟩,(R Z2834 u120 120),Z4116⟩,⟨⟨Z994,(R (R Z5335 u23 23) u87 87),Z994,Z994⟩,⟨Z2062,(R (R Z7255 u74 74) u92 92),Z2062,Z2062⟩,Z3153,Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4766 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5432 u22 22),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R Z2100 u120 120),(R (R Z7304 u16 16) u80 80),(R Z2100 u120 120),(R Z2100 u120 120)⟩,Z3237⟩,⟨⟨Z194,Z4935,Z194,Z194⟩,⟨(R (R (R u91 Z1409 91) u92 92) u123 123),Z5711,(R (R (R u91 Z1409 91) u92 92) u123 123),(R (R (R u91 Z1409 91) u92 92) u123 123)⟩,⟨(R u45 Z2334 45),(R Z7526 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3553⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z5081 u78 78),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1678,(R (R Z6460 u30 30) u88 88),Z1678,Z1678⟩,(R u113 Z2617 113),Z3813⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z5222 u23 23) u87 87),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1967,(R (R Z7060 u16 16) u80 80),Z1967,Z1967⟩,(R (R u56 Z2866 56) u64 64),Z4204⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4812 u22 22),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1138,(R (R Z5520 u23 23) u87 87),Z1138,Z1138⟩,⟨(R u43 Z2210 43),(R (R (R (R Z7353 u16 16) u30 30) u80 80) u92 92),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3324⟩,⟨⟨(R Z268 u22 22),(R (R Z4974 u23 23) u87 87),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1498,Z5754,Z1498,Z1498⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7652 u30 30) u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3615⟩,⟨⟨Z476,(R (R (R Z5114 u23 23) u78 78) u87 87),Z476,Z476⟩,⟨Z1778,(R (R (R Z6769 u16 16) u80 80) u92 92),Z1778,Z1778⟩,(R u113 Z2708 113),Z3866⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5258,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1999,(R (R (R Z7181 u16 16) u74 74) u80 80),Z1999,Z1999⟩,(R u124 Z2976 124),(R (R Z4372 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4863,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1283 91),(R (R Z5551 u23 23) u87 87),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨(R u43 Z2243 43),(R (R Z7384 u16 16) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3399⟩,⟨⟨(R Z321 u23 23),Z5014,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1549,Z5791,Z1549,Z1549⟩,⟨(R u113 Z2511 113),Z7716,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3665⟩,⟨⟨(R u107 Z556 107),(R Z5147 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1859,(R Z6829 u92 92),Z1859,Z1859⟩,Z2780,(R Z3977 u78 78)⟩,⟨⟨Z932,Z5296,Z932,Z932⟩,⟨Z2050,(R (R (R Z7229 u30 30) u74 74) u88 88),Z2050,Z2050⟩,(R u45 Z3113 45),(R (R Z4416 u23 23) u87 87)⟩⟩,⟨⟨⟨Z173,(R Z4912 u78 78),Z173,Z173⟩,⟨Z1321,(R (R Z5586 u23 23) u87 87),Z1321,Z1321⟩,⟨(R u109 Z2316 109),(R Z7434 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3464⟩,⟨⟨Z354,Z5056,Z354,Z354⟩,⟨(R (R Z1594 u23 23) u27 27),(R (R Z6238 u16 16) u80 80),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u113 Z2551 113),(R Z7763 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3716⟩,⟨⟨Z618,(R Z5173 u78 78),Z618,Z618⟩,⟨(R u45 Z1892 45),(R (R Z6907 u74 74) u92 92),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R (R Z2838 u87 87) u120 120),(R (R (R Z4134 u23 23) u78 78) u87 87)⟩,⟨⟨Z998,Z5371,Z998,Z998⟩,⟨(R u56 Z2066 56),(R (R Z7263 u30 30) u74 74),(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R (R Z3181 u30 30) u64 64),Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4770 u23 23) u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1042,(R Z5463 u22 22),Z1042,Z1042⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7317 u16 16) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z3263 u123 123)⟩,⟨⟨(R u1 Z206 1),Z4951,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1424,Z5723,Z1424,Z1424⟩,⟨(R u45 Z2338 45),(R Z7595 u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3566⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z5089 u22 22) u78 78),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6630,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u124 Z2662 124),Z3826⟩,⟨⟨(R Z746 u16 16),(R (R Z5227 u23 23) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1982,(R (R Z7109 u30 30) u88 88),Z1982,Z1982⟩,(R u113 Z2937 113),Z4224⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4817 u23 23) u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1143 u88 88),(R (R Z5535 u23 23) u87 87),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u43 Z2216 43),(R (R (R Z7357 u16 16) u80 80) u92 92),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3328⟩,⟨⟨(R Z273 u22 22),Z4986,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1506,Z5761,Z1506,Z1506⟩,⟨Z2435,(R (R Z7656 u30 30) u88 88),Z2435,Z2435⟩,Z3619⟩,⟨⟨Z484,(R Z5119 u78 78),Z484,Z484⟩,⟨Z1784,(R (R Z6776 u16 16) u80 80),Z1784,Z1784⟩,(R u113 Z2718 113),Z3875⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5262,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2021,(R (R (R Z7185 u16 16) u74 74) u80 80),Z2021,Z2021⟩,(R u124 Z2986 124),(R (R Z4388 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4871,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1292 91),(R (R Z5561 u23 23) u87 87),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u43 Z2249 43),(R (R Z7389 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3434⟩,⟨⟨Z331,Z5020,Z331,Z331⟩,⟨Z1556,Z5830,Z1556,Z1556⟩,⟨(R u113 Z2516 113),Z7727,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3675⟩,⟨⟨Z573,(R Z5151 u78 78),Z573,Z573⟩,⟨Z1869,(R Z6844 u92 92),Z1869,Z1869⟩,(R Z2786 u120 120),(R Z4050 u78 78)⟩,⟨⟨(R u91 Z971 91),Z5305,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2054,(R (R Z7236 u74 74) u88 88),Z2054,Z2054⟩,(R u109 Z3137 109),Z4568⟩⟩,⟨⟨⟨Z179,(R Z4916 u78 78),Z179,Z179⟩,⟨(R Z1333 u30 30),Z5603,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u109 Z2321 109),(R Z7449 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3491⟩,⟨⟨Z360,(R Z5062 u78 78),Z360,Z360⟩,⟨(R u91 Z1604 91),(R (R (R Z6254 u16 16) u80 80) u92 92),(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u113 Z2555 113),(R Z7771 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3756⟩,⟨⟨(R u45 Z631 45),(R Z5182 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u109 Z1924 109),(R (R (R Z6922 u16 16) u80 80) u92 92),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u56 Z2844 56),(R Z4157 u78 78)⟩,⟨⟨Z1002,Z5406,Z1002,Z1002⟩,⟨Z2076,(R Z7281 u74 74),Z2076,Z2076⟩,(R u128 Z3186 128),Z4741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4775,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1077,(R (R Z5510 u23 23) u87 87),Z1077,Z1077⟩,⟨Z2175,(R (R (R Z7337 u16 16) u80 80) u88 88),Z2175,Z2175⟩,(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨(R u65 Z232 65),(R Z4965 u22 22),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1437 u27 27) u60 60),Z5736,(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R u109 Z2358 109),(R Z7639 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3591⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5104 u23 23) u78 78) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1743,Z6734,Z1743,Z1743⟩,(R u124 Z2674 124),Z3830⟩,⟨⟨Z750,(R (R Z5233 u23 23) u87 87),Z750,Z750⟩,⟨Z1988,Z7164,Z1988,Z1988⟩,Z2953,Z4236⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4824 u23 23) u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1147 u88 88),(R (R Z5541 u23 23) u87 87),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u43 Z2223 43),(R (R (R Z7362 u16 16) u30 30) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3359⟩,⟨⟨Z285,Z5004,Z285,Z285⟩,⟨Z1513,Z5769,Z1513,Z1513⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7675 u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3637⟩,⟨⟨(R u43 Z521 43),(R Z5125 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u107 Z1827 107),(R Z6784 u30 30),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2731,Z3879⟩,⟨⟨(R Z906 u22 22),Z5269,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z2032,(R (R Z7192 u74 74) u92 92),Z2032,Z2032⟩,Z2991,(R (R Z4397 u23 23) u87 87)⟩⟩,⟨⟨⟨Z141,Z4884,Z141,Z141⟩,⟨Z1305,(R (R Z5567 u23 23) u87 87),Z1305,Z1305⟩,⟨(R u45 Z2301 45),(R Z7399 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3452⟩,⟨⟨Z344,Z5035,Z344,Z344⟩,⟨(R Z1569 u78 78),Z5862,(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u49 Z2525 49),(R (R Z7736 u30 30) u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3683⟩,⟨⟨(R Z587 u16 16),(R Z5158 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1876,(R Z6852 u30 30),Z1876,Z1876⟩,(R u56 Z2795 56),Z4082⟩,⟨⟨Z990,(R (R Z5327 u23 23) u87 87),Z990,Z990⟩,⟨Z2058,(R (R (R Z7248 u30 30) u74 74) u92 92),Z2058,Z2058⟩,(R u109 Z3145 109),Z4620⟩⟩,⟨⟨⟨Z185,(R (R Z4923 u23 23) u87 87),Z185,Z185⟩,⟨(R (R Z1354 u74 74) u92 92),Z5612,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u109 Z2325 109),(R Z7456 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3501⟩,⟨⟨Z372,(R Z5066 u78 78),Z372,Z372⟩,⟨(R u91 Z1617 91),(R (R (R Z6260 u16 16) u30 30) u80 80),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u49 Z2577 49),(R Z7782 u30 30),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3761⟩,⟨⟨(R u109 Z659 109),(R (R Z5194 u23 23) u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1939,(R (R Z6973 u30 30) u88 88),Z1939,Z1939⟩,(R u56 Z2852 56),(R Z4172 u78 78)⟩,⟨⟨Z1006,(R (R (R Z5421 u22 22) u23 23) u87 87),Z1006,Z1006⟩,⟨Z2082,(R Z7288 u74 74),Z2082,Z2082⟩,(R u128 Z3199 128),(R (R Z4753 u22 22) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4760 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1019,(R (R (R Z5426 u22 22) u23 23) u87 87),Z1019,Z1019⟩,⟨Z2093,(R (R (R Z7298 u16 16) u30 30) u80 80),Z2093,Z2093⟩,(R Z3234 u64 64)⟩,⟨⟨Z191,Z4929,Z191,Z191⟩,⟨(R u91 Z1398 91),Z5646,(R u91 Z1398 91),(R u91 Z1398 91)⟩,⟨(R u45 Z2331 45),(R Z7507 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3524⟩,⟨⟨Z383,(R (R (R Z5074 u23 23) u78 78) u87 87),Z383,Z383⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z6314 u30 30),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2605 113),Z7834,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3769⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5214 u22 22),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1962,(R (R Z7044 u30 30) u74 74),Z1962,Z1962⟩,(R (R u56 Z2862 56) u64 64),Z4192⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4785 u23 23) u87 87),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1127,(R (R Z5515 u23 23) u87 87),Z1127,Z1127⟩,⟨(R (R Z2203 u74 74) u108 108),(R (R (R Z7343 u16 16) u80 80) u92 92),(R (R Z2203 u74 74) u108 108),(R (R Z2203 u74 74) u108 108)⟩,Z3317⟩,⟨⟨Z249,(R (R Z4971 u23 23) u87 87),Z249,Z249⟩,⟨Z1492,Z5745,Z1492,Z1492⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7648 u88 88) u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3610⟩,⟨⟨Z471,(R (R (R Z5109 u23 23) u78 78) u87 87),Z471,Z471⟩,⟨Z1772,(R Z6761 u74 74),Z1772,Z1772⟩,(R u49 Z2688 49),Z3849⟩,⟨⟨Z776,Z5240,Z776,Z776⟩,⟨Z1994,(R (R (R (R Z7178 u16 16) u74 74) u80 80) u92 92),Z1994,Z1994⟩,(R Z2970 u60 60),Z4252⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4857,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1254,(R (R Z5546 u23 23) u87 87),Z1254,Z1254⟩,⟨(R u107 Z2235 107),(R (R (R Z7367 u16 16) u30 30) u80 80),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3382⟩,⟨⟨Z305,Z5011,Z305,Z305⟩,⟨Z1518,Z5778,Z1518,Z1518⟩,⟨(R u113 Z2507 113),(R Z7693 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3654⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R Z5141 u78 78),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨Z1850,(R (R Z6819 u88 88) u92 92),Z1850,Z1850⟩,(R Z2759 u22 22),Z3885⟩,⟨⟨Z923,Z5276,Z923,Z923⟩,⟨Z2047,(R Z7225 u74 74),Z2047,Z2047⟩,(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124),(R (R Z4403 u23 23) u87 87)⟩⟩,⟨⟨⟨Z162,(R Z4908 u78 78),Z162,Z162⟩,⟨Z1315,(R (R Z5576 u23 23) u87 87),Z1315,Z1315⟩,⟨(R u109 Z2313 109),(R (R Z7425 u30 30) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3460⟩,⟨⟨(R Z351 u87 87),Z5046,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1576,(R Z6066 u30 30),Z1576,Z1576⟩,⟨(R u49 Z2532 49),(R Z7757 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3710⟩,⟨⟨(R (R (R Z615 u74 74) u92 92) u108 108),(R Z5170 u78 78),(R (R (R Z615 u74 74) u92 92) u108 108),(R (R (R Z615 u74 74) u92 92) u108 108)⟩,⟨(R Z1888 u108 108),Z6898,(R Z1888 u108 108),(R Z1888 u108 108)⟩,(R (R Z2835 u87 87) u120 120),Z4120⟩,⟨⟨Z995,(R (R Z5338 u23 23) u87 87),Z995,Z995⟩,⟨(R u56 Z2063 56),(R (R Z7257 u30 30) u74 74),(R u56 Z2063 56),(R u56 Z2063 56)⟩,Z3158,Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4767 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1038 u88 88),(R Z5438 u22 22),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z2101 u120 120),(R (R Z7305 u16 16) u80 80),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u128 Z3239 128)⟩,⟨⟨(R u1 Z195 1),Z4936,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R u91 Z1410 91) u92 92) u123 123),Z5715,(R (R (R u91 Z1410 91) u92 92) u123 123),(R (R (R u91 Z1410 91) u92 92) u123 123)⟩,⟨(R u45 Z2335 45),(R Z7535 u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3557⟩,⟨⟨(R Z401 u80 80),(R Z5082 u78 78),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6470 u88 88),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2628,Z3816⟩,⟨⟨(R Z696 u30 30),(R (R Z5224 u23 23) u87 87),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1972,(R (R Z7062 u16 16) u80 80),Z1972,Z1972⟩,(R u49 Z2902 49),Z4210⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4813 u23 23) u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1139,(R (R Z5532 u23 23) u87 87),Z1139,Z1139⟩,⟨(R u43 Z2212 43),(R (R (R Z7354 u16 16) u80 80) u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3325⟩,⟨⟨(R Z270 u22 22),(R (R Z4977 u23 23) u87 87),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1499,Z5755,Z1499,Z1499⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7653 u30 30) u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3616⟩,⟨⟨Z477,(R Z5116 u78 78),Z477,Z477⟩,⟨Z1780,(R (R (R Z6770 u16 16) u30 30) u80 80),Z1780,Z1780⟩,(R u113 Z2712 113),Z3868⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5259,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2017,(R (R (R Z7182 u16 16) u74 74) u80 80),Z2017,Z2017⟩,(R u124 Z2983 124),(R (R Z4380 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4866,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1284 91),(R (R Z5554 u23 23) u87 87),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R u43 Z2244 43),(R (R Z7385 u16 16) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3417⟩,⟨⟨(R Z323 u23 23),Z5015,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1550,Z5796,Z1550,Z1550⟩,⟨(R u113 Z2512 113),Z7721,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3670⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z5148 u78 78),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1862,Z6837,Z1862,Z1862⟩,(R Z2781 u120 120),(R Z3979 u78 78)⟩,⟨⟨Z933,Z5298,Z933,Z933⟩,⟨Z2051,(R (R Z7233 u74 74) u88 88),Z2051,Z2051⟩,(R u45 Z3115 45),(R (R Z4420 u23 23) u87 87)⟩⟩,⟨⟨⟨Z174,(R Z4913 u78 78),Z174,Z174⟩,⟨Z1322,Z5599,Z1322,Z1322⟩,⟨(R u109 Z2317 109),Z7442,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3465⟩,⟨⟨Z356,(R (R Z5058 u22 22) u78 78),Z356,Z356⟩,⟨(R (R Z1598 u23 23) u27 27),(R (R Z6240 u16 16) u80 80),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u113 Z2552 113),(R Z7764 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3733⟩,⟨⟨(R u45 Z622 45),(R Z5176 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u45 Z1904 45),(R Z6915 u74 74),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R Z2839 u87 87),(R (R (R Z4135 u23 23) u78 78) u87 87)⟩,⟨⟨Z999,Z5372,Z999,Z999⟩,⟨Z2067,(R Z7270 u74 74),Z2067,Z2067⟩,(R (R Z3182 u30 30) u64 64),(R Z4733 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4771,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z5487 u22 22),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z7322 u16 16) u80 80) u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨(R u1 Z207 1),(R (R (R Z4952 u22 22) u23 23) u87 87),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1425,Z5724,Z1425,Z1425⟩,⟨(R u45 Z2339 45),(R (R Z7633 u88 88) u92 92),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3581⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z5091 u22 22) u78 78),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6713,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u124 Z2663 124),Z3827⟩,⟨⟨(R Z747 u16 16),(R (R Z5228 u23 23) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1983,(R Z7138 u30 30),Z1983,Z1983⟩,(R Z2942 u123 123),Z4229⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4818 u23 23) u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1144 u88 88),(R (R Z5536 u23 23) u87 87),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u43 Z2217 43),(R (R (R Z7358 u16 16) u80 80) u92 92),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3339⟩,⟨⟨Z276,Z4990,Z276,Z276⟩,⟨Z1507,Z5766,Z1507,Z1507⟩,⟨(R Z2456 u64 64),(R (R Z7657 u30 30) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3620⟩,⟨⟨Z512,(R Z5120 u78 78),Z512,Z512⟩,⟨(R u43 Z1789 43),(R (R Z6777 u16 16) u80 80),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2719 113),Z3876⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5266,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2022,(R (R (R Z7186 u16 16) u74 74) u80 80),Z2022,Z2022⟩,(R u124 Z2987 124),(R (R Z4390 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4876,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u91 Z1293 91),(R (R Z5564 u23 23) u87 87),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u43 Z2251 43),(R (R Z7390 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3437⟩,⟨⟨Z333,Z5024,Z333,Z333⟩,⟨Z1558,Z5837,Z1558,Z1558⟩,⟨(R u113 Z2517 113),Z7728,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3677⟩,⟨⟨Z579,(R Z5152 u78 78),Z579,Z579⟩,⟨Z1870,(R Z6846 u92 92),Z1870,Z1870⟩,Z2787,Z4056⟩,⟨⟨(R u91 Z982 91),Z5306,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u56 Z2055 56),(R (R Z7238 u74 74) u92 92),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u109 Z3139 109),Z4572⟩⟩,⟨⟨⟨Z180,(R Z4919 u78 78),Z180,Z180⟩,⟨Z1338,Z5606,Z1338,Z1338⟩,⟨(R u109 Z2322 109),(R Z7451 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3493⟩,⟨⟨Z363,(R Z5063 u78 78),Z363,Z363⟩,⟨(R u91 Z1610 91),(R (R (R Z6256 u16 16) u80 80) u92 92),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u113 Z2556 113),(R Z7773 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3758⟩,⟨⟨(R u45 Z633 45),(R Z5185 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u109 Z1925 109),(R (R (R Z6923 u16 16) u30 30) u80 80),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u56 Z2846 56),(R Z4159 u78 78)⟩,⟨⟨Z1003,Z5407,Z1003,Z1003⟩,⟨Z2077,(R Z7283 u74 74),Z2077,Z2077⟩,(R u128 Z3188 128),Z4749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4776,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1078,(R (R Z5511 u23 23) u87 87),Z1078,Z1078⟩,⟨Z2176,(R (R (R Z7338 u16 16) u80 80) u88 88),Z2176,Z2176⟩,(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨(R u65 Z237 65),(R (R Z4966 u23 23) u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1466,Z5737,Z1466,Z1466⟩,⟨(R u109 Z2360 109),(R Z7640 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3595⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5105 u23 23) u78 78) u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1754,(R Z6739 u30 30),Z1754,Z1754⟩,(R Z2677 u120 120),Z3831⟩,⟨⟨(R Z772 u80 80),(R (R Z5234 u23 23) u87 87),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1990,(R (R (R Z7173 u16 16) u74 74) u80 80),Z1990,Z1990⟩,Z2963,Z4245⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4825 u23 23) u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u56 Z1219 56),(R (R Z5542 u23 23) u87 87),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u43 Z2224 43),(R (R (R Z7363 u16 16) u30 30) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3372⟩,⟨⟨Z289,Z5005,Z289,Z289⟩,⟨Z1514,Z5772,Z1514,Z1514⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7678 u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3639⟩,⟨⟨(R u43 Z525 43),(R Z5126 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u107 Z1828 107),Z6788,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2734,Z3880⟩,⟨⟨(R Z908 u22 22),Z5270,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z2041,(R (R Z7193 u30 30) u74 74),Z2041,Z2041⟩,Z2997,(R (R Z4399 u23 23) u87 87)⟩⟩,⟨⟨⟨Z158,Z4903,Z158,Z158⟩,⟨Z1307,(R (R Z5570 u23 23) u87 87),Z1307,Z1307⟩,⟨(R u45 Z2309 45),(R Z7401 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3454⟩,⟨⟨(R Z347 u87 87),Z5040,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R Z1570 u78 78),(R (R Z5966 u16 16) u80 80),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u49 Z2526 49),(R (R Z7737 u30 30) u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3684⟩,⟨⟨(R Z588 u16 16),(R Z5159 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1879,(R Z6853 u30 30),Z1879,Z1879⟩,Z2804,Z4084⟩,⟨⟨Z991,(R (R Z5329 u23 23) u87 87),Z991,Z991⟩,⟨(R u56 Z2059 56),(R (R Z7250 u74 74) u92 92),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u109 Z3147 109),Z4644⟩⟩,⟨⟨⟨Z186,Z4924,Z186,Z186⟩,⟨(R Z1355 u92 92),Z5631,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2326 109),(R Z7458 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3517⟩,⟨⟨(R Z377 u16 16),(R Z5067 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1622 u87 87),(R (R Z6264 u16 16) u80 80),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u49 Z2578 49),(R Z7784 u30 30),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3762⟩,⟨⟨(R u109 Z660 109),Z5207,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1943,(R Z6978 u88 88),Z1943,Z1943⟩,(R u56 Z2853 56),(R Z4181 u78 78)⟩,⟨⟨Z1007,(R (R (R Z5422 u22 22) u23 23) u87 87),Z1007,Z1007⟩,⟨Z2084,(R (R Z7293 u16 16) u80 80),Z2084,Z2084⟩,(R u128 Z3200 128),(R (R (R Z4754 u23 23) u78 78) u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21471 ok21471)
