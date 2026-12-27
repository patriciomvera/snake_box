import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s36633 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2023663) (lf 1044938479454978096) (lf 57349)) (node (lf 2080595987) (lf 878307491728326696) (lf 2080595987) (lf 2080595987)) (node (lf 105565532881048) (lf 7084324430306089467934) (lf 105565532881048) (lf 105565532881048)) (node (lf 1777815) (lf 846773496364531724) (lf 1777815) (lf 1777815))) (node (node (lf 79791760605869319544422404) (lf 3506485) (lf 1071986466303623276) (lf 79791760605869319544422404)) (node (lf 1384489) (lf 927851487487967304) (lf 1384489) (lf 1384489)) (node (lf 106115691421881) (lf 7379562415175108132908) (lf 106115691421881) (lf 106115691421881)) (node (lf 1925315) (lf 828755799856988180) (lf 1925315) (lf 1925315))) (node (node (lf 7527046280383705464964) (lf 3285391) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292645) (lf 7822284257551779889168) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311039013061) (lf 950357387305697292) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040943787) (lf 12617924658) (lf 16040943787) (lf 16040943787))) (node (node (lf 10403111059) (lf 918841536568459288) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766673) (lf 774706000279355420) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912858267791) (lf 93467615510536) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389566549) (lf 1098981674178215972) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 7158066364012550996100) (lf 3211529) (lf 9003074054247129382960) (lf 7158066364012550996100)) (node (lf 1302559) (lf 927848737165393964) (lf 1302559) (lf 1302559)) (node (lf 103916399583387) (lf 7822257243650597011486) (lf 103916399583387) (lf 103916399583387)) (node (lf 1007699) (lf 1062952875548573708) (lf 1007699) (lf 1007699))) (node (node (lf 110511187435657) (lf 3522881) (lf 110511187435657) (lf 110511187435657)) (node (lf 101716705222823) (lf 7084234350616960499728) (lf 101716705222823) (lf 101716705222823)) (node (lf 1663171) (lf 7379562419573154644020) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 1044938477575929876) (lf 15638241477) (lf 15638241477))) (node (node (lf 87420906365063) (lf 3506553) (lf 87420906365063) (lf 87420906365063)) (node (lf 130304812884109) (lf 1134990677302804504) (lf 130304812884109) (lf 130304812884109)) (node (lf 5167996939) (lf 14161428530) (lf 5167996939) (lf 5167996939)) (node (lf 110016824868412175078228012) (lf 15839232108) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 83418980840616371454885892) (lf 102258473984028) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 837768498751226002) (lf 1134999473395925020) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 663631) (lf 846770197561163784) (lf 663631) (lf 663631)) (node (lf 1103514964915290292) (lf 103366442401830) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 10000375941) (lf 3293461) (lf 127555966795880) (lf 10000375941)) (node (lf 417827) (lf 918841538447507508) (lf 417827) (lf 417827)) (node (lf 139100906021045) (lf 7822194198753371848744) (lf 139100906021045) (lf 139100906021045)) (node (lf 1126020867216195738) (lf 130851414065166) (lf 1126020867216195738) (lf 1126020867216195738))) (node (node (lf 13624254603) (lf 3359055) (lf 13624254603) (lf 13624254603)) (node (lf 8560118009301034123428) (lf 6346391609265000529936) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8412670172896167502018) (lf 7527136375461634375738) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577847527) (lf 129753378816036) (lf 16577847527) (lf 16577847527))) (node (node (lf 44531361898505) (lf 756683904920084496) (lf 44531361898505) (lf 44531361898505)) (node (lf 4228210727) (lf 9297915701458217795608) (lf 4228210727) (lf 4228210727)) (node (lf 100344827885064449117683724) (lf 1044951123167608870) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 909419) (lf 130857722298476) (lf 909419) (lf 909419))) (node (node (lf 204823) (lf 116561319460892) (lf 204823) (lf 204823)) (node (lf 134702591025331) (lf 864793387331960860) (lf 134702591025331) (lf 134702591025331)) (node (lf 114912791199888) (lf 846754804666581004) (lf 114912791199888) (lf 114912791199888)) (node (lf 8255266875) (lf 8560090984400371990570) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 11208351879) (lf 3178789) (lf 1071984267011932264) (lf 11208351879)) (node (lf 99517413499013) (lf 1135009371618508858) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592287) (lf 9298023796645367906344) (lf 4362592287) (lf 4362592287)) (node (lf 23623073872) (lf 882808890587643918) (lf 23623073872) (lf 23623073872))) (node (node (lf 24740957888517) (lf 3318163) (lf 24740957888517) (lf 24740957888517)) (node (lf 1053936882281627786) (lf 7822194185559232315408) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8486430125394151096454) (lf 7822338327135587500096) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108474212521) (lf 104465013653546) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 114908697043081) (lf 1135014318145765392) (lf 114908697043081) (lf 114908697043081)) (node (lf 3288702993) (lf 7527109335172172431384) (lf 3288702993) (lf 3288702993)) (node (lf 130306960629901) (lf 127557510332520) (lf 130306960629901) (lf 130306960629901)) (node (lf 1657385143260479568) (lf 8560081973902582349860) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 153933305774088) (lf 878307491057238046) (lf 153933305774088) (lf 153933305774088)) (node (lf 6936804533563976614036) (lf 954875276826345500) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311307415701) (lf 127552744914956) (lf 119311307415701) (lf 119311307415701)) (node (lf 1711436585663037532) (lf 9003074050948594499626) (lf 1711436585663037532) (lf 1711436585663037532))))) (node (node (node (node (lf 1204357) (lf 2072769) (lf 7674701315354766327856) (lf 1204357)) (node (lf 10671579283) (lf 927833893154439208) (lf 10671579283) (lf 10671579283)) (node (lf 1531963) (lf 9297933719155262193694) (lf 1531963) (lf 1531963)) (node (lf 2023623) (lf 846774595876175884) (lf 2023623) (lf 2023623))) (node (node (lf 92918464454791) (lf 3424567) (lf 8707800059272789360708) (lf 92918464454791)) (node (lf 26940786663433) (lf 954875284275494988) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953575609) (lf 9298023798844391161900) (lf 12953575609) (lf 12953575609)) (node (lf 8929278100447367282850) (lf 828759098391920660) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1171471) (lf 3457393) (lf 1171471) (lf 1171471)) (node (lf 103915460059301) (lf 9298077826646756917264) (lf 103915460059301) (lf 103915460059301)) (node (lf 119310502109321) (lf 14161133582) (lf 119310502109321) (lf 119310502109321)) (node (lf 1941613) (lf 1540280) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 1135014318682636312) (lf 1220629) (lf 1220629)) (node (lf 97318323159184) (lf 900806791724777500) (lf 97318323159184) (lf 97318323159184)) (node (lf 131405532684431) (lf 104462731952136) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852433461) (lf 8781587017975575740452) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 2483101701) (lf 3195149) (lf 1044936280565940274) (lf 2483101701)) (node (lf 1288063580368977934) (lf 1135001675037114412) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 102816351084699) (lf 7600923336363444011038) (lf 102816351084699) (lf 102816351084699)) (node (lf 1007643) (lf 7674512145478718750734) (lf 1007643) (lf 1007643))) (node (node (lf 7379382255801213173892) (lf 3260741) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447402121) (lf 711647907975233552) (lf 128104447402121) (lf 128104447402121)) (node (lf 97926681079912863791333380) (lf 9298023803242437673012) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 9003056024455457079316) (lf 15906676901) (lf 15906676901))) (node (node (lf 113810124955783) (lf 3375485) (lf 113810124955783) (lf 113810124955783)) (node (lf 8707709976289488486540) (lf 6862900447727854010392) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893214411) (lf 13154017348) (lf 13893214411) (lf 13893214411)) (node (lf 139104127590605) (lf 127556100358206) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 99516071190661) (lf 105557411520540) (lf 99516071190661) (lf 99516071190661)) (node (lf 1089973376418857106) (lf 900814488306286620) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 663629) (lf 846774595607740424) (lf 663629) (lf 663629)) (node (lf 2023655) (lf 855787294433984550) (lf 2023655) (lf 2023655)))) (node (node (node (lf 13221666949) (lf 3490073) (lf 936853188446388286) (lf 13221666949)) (node (lf 1466531) (lf 954862087988478004) (lf 1466531) (lf 1466531)) (node (lf 139101174472877) (lf 7379508369780556333096) (lf 139101174472877) (lf 139101174472877)) (node (lf 1024093) (lf 7674584203072756809742) (lf 1024093) (lf 1024093))) (node (node (lf 11476885643) (lf 3490127) (lf 11476885643) (lf 11476885643)) (node (lf 8560118009301034107016) (lf 7379409277394614468624) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8412670172895966150788) (lf 7600959380553625829434) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15503777959) (lf 96768163708966) (lf 15503777959) (lf 15503777959))) (node (node (lf 44533509398541) (lf 810737552788455440) (lf 44533509398541) (lf 44533509398541)) (node (lf 7449600043) (lf 7527046284777389129752) (lf 7449600043) (lf 7449600043)) (node (lf 114912724082829) (lf 950367285326413872) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911055) (lf 846768000416923684) (lf 16040911055) (lf 16040911055))) (node (node (lf 253975) (lf 756694358199435294) (lf 253975) (lf 253975)) (node (lf 134702322573477) (lf 954865381221548060) (lf 134702322573477) (lf 134702322573477)) (node (lf 680003) (lf 7674512144379207122956) (lf 680003) (lf 680003)) (node (lf 16980598971) (lf 1062950678538584106) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 7305658333200028598407) (lf 3457321) (lf 882809993186279486) (lf 7305658333200028598407)) (node (lf 8412526037914533249156) (lf 900825483422752832) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 516127) (lf 9298113868637915480104) (lf 516127) (lf 516127)) (node (lf 2883664) (lf 9003056021156922195982) (lf 2883664) (lf 2883664))) (node (node (lf 81000833945388945089052676) (lf 3473761) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 7379508356586416799760) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120437257) (lf 9298113881832055013440) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108407095464) (lf 129753781469226) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 936828446616682632) (lf 756694357796782104) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4362477585) (lf 7527136356769936703512) (lf 4362477585) (lf 4362477585)) (node (lf 8707854109071898132620) (lf 1062965523690389572) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7852679219) (lf 846774597486788644) (lf 7852679219) (lf 7852679219))) (node (node (lf 101715094446217) (lf 1134993975837745182) (lf 101715094446217) (lf 101715094446217)) (node (lf 9002857884217955877012) (lf 1135023662652096540) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470204565) (lf 6272631652368769122316) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549869) (lf 8707664940288851722288) (lf 16980549869) (lf 16980549869))))) (node (node (node (node (lf 1204359) (lf 3227907) (lf 8781532981377116962864) (lf 1204359)) (node (lf 12550627467) (lf 954870334661230632) (lf 12550627467) (lf 12550627467)) (node (lf 11585104751532957909034) (lf 7527082316872943042590) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14564368585) (lf 936849886958714892) (lf 14564368585) (lf 14564368585))) (node (node (lf 110512261111943) (lf 3506491) (lf 8781713142954398154832) (lf 110512261111943)) (node (lf 57727649128485) (lf 1135023665269669972) (lf 57727649128485) (lf 57727649128485)) (node (lf 12953559217) (lf 9298086849239174463532) (lf 12953559217) (lf 12953559217)) (node (lf 7852630117) (lf 828760197903564820) (lf 7852630117) (lf 7852630117))) (node (node (lf 2080514063) (lf 3277173) (lf 2080514063) (lf 2080514063)) (node (lf 130303739125901) (lf 774702701744455704) (lf 130303739125901) (lf 130303739125901)) (node (lf 7969930299079227113608) (lf 14161182740) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68726792478797) (lf 15570763880) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 15944596496389) (lf 92369915805724) (lf 15944596496389) (lf 15944596496389)) (node (lf 1466419) (lf 1134993975837704220) (lf 1466419) (lf 1466419)) (node (lf 1071971074416623758) (lf 6493992579054663139336) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 139104664576181) (lf 846773498109362214) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 4630618117) (lf 3375377) (lf 1062952878098710578) (lf 4630618117)) (node (lf 87421510402190) (lf 837768497676632116) (lf 87421510402190) (lf 87421510402190)) (node (lf 9224227824150620029082) (lf 9298059819944828796958) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2056413) (lf 96766553096206) (lf 2056413) (lf 2056413))) (node (node (lf 7379454317793767399556) (lf 3211591) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 101716168319113) (lf 837748699420655632) (lf 101716168319113) (lf 101716168319113)) (node (lf 125907840344261) (lf 9298059832039456702516) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041038983332) (lf 96768029491236) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 927828394321764490) (lf 3473789) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4228259883) (lf 9297870665461944008728) (lf 4228259883) (lf 4228259883)) (node (lf 13893197963) (lf 15839420524) (lf 13893197963) (lf 13893197963)) (node (lf 1135037413930598604) (lf 114362363281476) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 810731505810817156) (lf 109962102112284) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64324987412501) (lf 1135001672419213340) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436416017) (lf 1044936277747367944) (lf 5436416017) (lf 5436416017)) (node (lf 25233883240) (lf 828759099868315690) (lf 25233883240) (lf 25233883240)))) (node (node (node (lf 1006706695) (lf 3490077) (lf 1098982775032021054) (lf 1006706695)) (node (lf 88255274378863047984037892) (lf 1135014320561684532) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1135011022429913260) (lf 7084387486198430908456) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6241820701) (lf 828759097989267470) (lf 6241820701) (lf 6241820701))) (node (node (lf 15944059559947) (lf 3490133) (lf 15944059559947) (lf 15944059559947)) (node (lf 58827831877675) (lf 7084306408210998558736) (lf 58827831877675) (lf 58827831877675)) (node (lf 5302181895) (lf 9298077849736501100602) (lf 5302181895) (lf 5302181895)) (node (lf 7047274569) (lf 114360350015526) (lf 7047274569) (lf 7047274569))) (node (node (lf 10035389090457605734408) (lf 878304191582781456) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 7449403407) (lf 7084360455804573614104) (lf 7449403407) (lf 7449403407)) (node (lf 121510062301381) (lf 1098994319367241776) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449976881) (lf 846770199440212004) (lf 7449976881) (lf 7449976881))) (node (node (lf 10268893319) (lf 810737553727979550) (lf 10268893319) (lf 10268893319)) (node (lf 134702859493557) (lf 927847081589604380) (lf 134702859493557) (lf 134702859493557)) (node (lf 1990867) (lf 93467883945996) (lf 1990867) (lf 1990867)) (node (lf 16846315707) (lf 1044938479052324906) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 40134925950983) (lf 3326251) (lf 1044942878306795588) (lf 40134925950983)) (node (lf 319495) (lf 927847087293972544) (lf 319495) (lf 319495)) (node (lf 12819325087) (lf 7527082324569524437036) (lf 12819325087) (lf 12819325087)) (node (lf 1990885) (lf 12349243412) (lf 1990885) (lf 1990885))) (node (node (lf 112709673787531) (lf 3162467) (lf 112709673787531) (lf 112709673787531)) (node (lf 59926403964965) (lf 7084387473004291375120) (lf 59926403964965) (lf 59926403964965)) (node (lf 12101424440460528091144) (lf 9298113888429124780108) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7315742763) (lf 12617908272) (lf 7315742763) (lf 7315742763))) (node (node (lf 936845489248239752) (lf 810737553325326360) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 35737416605713) (lf 7600959361861928157208) (lf 35737416605713) (lf 35737416605713)) (node (lf 61028331806735) (lf 76974940848136) (lf 61028331806735) (lf 61028331806735)) (node (lf 16577880243) (lf 936849888569327652) (lf 16577880243) (lf 16577880243))) (node (node (lf 972861642219094152) (lf 774711505823563816) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 170428463464470) (lf 7084306415907579953182) (lf 170428463464470) (lf 170428463464470)) (node (lf 9002984002601856041108) (lf 7674584201973245181964) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16980484285) (lf 936849889374634032) (lf 16980484285) (lf 16980484285))))) (node (node (node (node (lf 1335435) (lf 3326211) (lf 8707908134668730171440) (lf 1335435)) (node (lf 1279072873654468628) (lf 837764099630121004) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 105016045559987) (lf 7084387480700872769566) (lf 105016045559987) (lf 105016045559987)) (node (lf 761931) (lf 855787292689154060) (lf 761931) (lf 761931))) (node (node (lf 92919001325701) (lf 3408193) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318121824421) (lf 6198790635077291409424) (lf 97318121824421) (lf 97318121824421)) (node (lf 581699) (lf 7527109350565335220276) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 936849887495585812) (lf 7852564517) (lf 7852564517))) (node (node (lf 2080497671) (lf 3408249) (lf 2080497671) (lf 2080497671)) (node (lf 103915728511117) (lf 900803493189877784) (lf 103915728511117) (lf 103915728511117)) (node (lf 8560262142083443753096) (lf 14161313828) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8389501005) (lf 12752224318) (lf 8389501005) (lf 8389501005))) (node (node (lf 46731190509573) (lf 98959536447516) (lf 46731190509573) (lf 46731190509573)) (node (lf 7717937171) (lf 864783491727163420) (lf 7717937171) (lf 7717937171)) (node (lf 5436465229) (lf 6494001586253917896712) (lf 5436465229) (lf 5436465229)) (node (lf 134705544077493) (lf 828760199111524390) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 9463472261) (lf 3358995) (lf 8560145031993947045938) (lf 9463472261)) (node (lf 855771350710796430) (lf 864790088998453300) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115557187765) (lf 6641602578033813061672) (lf 106115557187765) (lf 106115557187765)) (node (lf 1728667) (lf 107761669537806) (lf 1728667) (lf 1728667))) (node (node (lf 2885804043) (lf 3457353) (lf 2885804043) (lf 2885804043)) (node (lf 128105521225897) (lf 927820693310242832) (lf 128105521225897) (lf 128105521225897)) (node (lf 125908377247941) (lf 7822347327737772490804) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040927463) (lf 104464611000356) (lf 16040927463) (lf 16040927463))) (node (node (lf 9346855575561) (lf 734170311808974864) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288653839) (lf 7084306412609045069848) (lf 3288653839) (lf 3288653839)) (node (lf 59928820162573) (lf 116011094540324) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298226494919463764140) (lf 134154378182736) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 954862087049461892) (lf 113260637044764) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1387172460461703188) (lf 918833285130780700) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 114912858316945) (lf 1044938476770623496) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389615731) (lf 9002803834970951778346) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 10134560903) (lf 3440927) (lf 1062963873617641552) (lf 10134560903)) (node (lf 95119098552453) (lf 927843788759089210) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592315) (lf 9297996775047603634216) (lf 4362592315) (lf 4362592315)) (node (lf 14832804045) (lf 855785093800116238) (lf 14832804045) (lf 14832804045))) (node (node (lf 15944059559941) (lf 3424599) (lf 15944059559941) (lf 15944059559941)) (node (lf 102815948431499) (lf 6862963493724590800912) (lf 102815948431499) (lf 102815948431499)) (node (lf 13490512007) (lf 7600959383852160712768) (lf 13490512007) (lf 13490512007)) (node (lf 860201) (lf 96768432144426) (lf 860201) (lf 860201))) (node (node (lf 97316511015049) (lf 918841536031588368) (lf 97316511015049) (lf 97316511015049)) (node (lf 11142328850567661928462) (lf 7822230218754297856024) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 121510062301325) (lf 14161510584) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315726417) (lf 6567833613938326896676) (lf 7315726417) (lf 7315726417))) (node (node (lf 1253401) (lf 878304192522305566) (lf 1253401) (lf 1253401)) (node (lf 103915996881045) (lf 927851479636181020) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308438262509879364) (lf 12617613324) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 14020088513050675347548) (lf 8560226092389193351210) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 40134926016521) (lf 3359023) (lf 1071971073140834384) (lf 40134926016521)) (node (lf 126455112851618) (lf 954868679756505152) (lf 126455112851618) (lf 126455112851618)) (node (lf 21475369022) (lf 7527109346167288709164) (lf 21475369022) (lf 21475369022)) (node (lf 1990887) (lf 6493992585651732906004) (lf 1990887) (lf 1990887))) (node (node (lf 112711552868493) (lf 3342691) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926672416781) (lf 9297996761853464100880) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595147973) (lf 116011094310920) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726091) (lf 127555160834096) (lf 15906726091) (lf 15906726091))) (node (node (lf 82814444134824463330082835) (lf 864780748853870616) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288670225) (lf 9298077831044803428376) (lf 3288670225) (lf 3288670225)) (node (lf 12322920481182758518798) (lf 6493893499862860808200) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8389566579) (lf 936852087592583204) (lf 8389566579) (lf 8389566579))) (node (node (lf 972878684850651272) (lf 878304193193394216) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115288703129) (lf 7822176178857304195102) (lf 106115288703129) (lf 106115288703129)) (node (lf 188021991850006) (lf 828755799320117260) (lf 188021991850006) (lf 188021991850006)) (node (lf 9335178535360133824700) (lf 1098979475960266800) (lf 9335178535360133824700) (lf 9335178535360133824700)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 2023615) (lf 1062952877964492848) (lf 77978150488493595035746308)) (node (lf 2080595979) (lf 900827139132686376) (lf 2080595979) (lf 2080595979)) (node (lf 101716906541208) (lf 7379472335485979164702) (lf 101716906541208) (lf 101716906541208)) (node (lf 1728711) (lf 7674638245168773726220) (lf 1728711) (lf 1728711))) (node (node (lf 79791760605869320014209030) (lf 3522869) (lf 1099008064067895404) (lf 79791760605869320014209030)) (node (lf 26940786663461) (lf 954873085252239432) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115691421873) (lf 7527136367765052981292) (lf 106115691421873) (lf 106115691421873)) (node (lf 1925283) (lf 846770198366470164) (lf 1925283) (lf 1925283))) (node (node (lf 918828891648401546) (lf 3375473) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 103915728511147) (lf 9298023783451228373008) (lf 103915728511147) (lf 103915728511147)) (node (lf 128107132035269) (lf 116010825908236) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846250155) (lf 104465550524466) (lf 16846250155) (lf 16846250155))) (node (node (lf 12013723795) (lf 927848735823216664) (lf 12013723795) (lf 12013723795)) (node (lf 106114751733905) (lf 810734797835190300) (lf 106114751733905) (lf 106114751733905)) (node (lf 131405666967695) (lf 96766150443016) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389566517) (lf 7674701308757696561188) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1089541) (lf 3293449) (lf 103366442500146) (lf 1089541)) (node (lf 1288046537603203086) (lf 954857689941966892) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 105015911276715) (lf 9297996769550045495326) (lf 105015911276715) (lf 105015911276715)) (node (lf 679963) (lf 1071960074803331084) (lf 679963) (lf 679963))) (node (node (lf 110512261177481) (lf 3547567) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318121824393) (lf 7526956208386795044880) (lf 97318121824393) (lf 97318121824393)) (node (lf 1613893) (lf 7527136372163099492404) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 1098981673104474132) (lf 15638241445) (lf 15638241445))) (node (node (lf 113809185431687) (lf 3539321) (lf 113809185431687) (lf 113809185431687)) (node (lf 6936768500368374268044) (lf 6198817661073102192664) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7181295691) (lf 1507411) (lf 7181295691) (lf 7181295691)) (node (lf 139104127639757) (lf 15973449838) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 99516071190675) (lf 102265520603164) (lf 99516071190675) (lf 99516071190675)) (node (lf 1089973376486105250) (lf 810742494416699420) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 5436465169) (lf 828759097586614280) (lf 5436465169) (lf 5436465169)) (node (lf 9298262528114529304756) (lf 855785095410728998) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 11074117765) (lf 3375385) (lf 129754990051436) (lf 11074117765)) (node (lf 1351843) (lf 927840490224205876) (lf 1351843) (lf 1351843)) (node (lf 139100906021037) (lf 9297933724652820332584) (lf 139100906021037) (lf 139100906021037)) (node (lf 1810525) (lf 134149948997646) (lf 1810525) (lf 1810525))) (node (node (lf 10403045515) (lf 3408207) (lf 10403045515) (lf 10403045515)) (node (lf 8560081976655523119240) (lf 6641539514444890226704) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7822338331541218279556) (lf 7600923351756606799930) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911047) (lf 130852890460196) (lf 16040911047) (lf 16040911047))) (node (node (lf 44533509398543) (lf 756683906732064784) (lf 44533509398543) (lf 44533509398543)) (node (lf 2886000655) (lf 6641602569237720039448) (lf 2886000655) (lf 2886000655)) (node (lf 100344827939109294114947084) (lf 950357389721616432) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 909415) (lf 134156257230956) (lf 909415) (lf 909415))) (node (node (lf 2080563219) (lf 138549404860444) (lf 2080563219) (lf 2080563219)) (node (lf 103915996995749) (lf 900822184887795740) (lf 103915996995749) (lf 103915996995749)) (node (lf 114912791167120) (lf 7674485122781442850828) (lf 114912791167120) (lf 114912791167120)) (node (lf 2072827) (lf 8707664936990316838954) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13355835527) (lf 3227941) (lf 1099005864776204392) (lf 13355835527)) (node (lf 6641602578041397330052) (lf 1135014320964337722) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 516155) (lf 7822320299542938452008) (lf 516155) (lf 516155)) (node (lf 23623073872) (lf 1044938477173276686) (lf 23623073872) (lf 23623073872))) (node (node (lf 42333143932933) (lf 3375457) (lf 42333143932933) (lf 42333143932933)) (node (lf 8633913990596238000266) (lf 9297933711458680799248) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1646665) (lf 9298077853035035983936) (lf 1646665) (lf 1646665)) (node (lf 128108541542600) (lf 107763548586026) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 114910844559501) (lf 89620398440472) (lf 114910844559501) (lf 114910844559501)) (node (lf 401453) (lf 7822257240352062128152) (lf 401453) (lf 401453)) (node (lf 8707854109071898132676) (lf 129756533588076) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1657385143260282928) (lf 8707655926492527198244) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 84122774184073) (lf 900827138461597726) (lf 84122774184073) (lf 84122774184073)) (node (lf 9002857885867424759972) (lf 1135019264605519900) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704738771093) (lf 129751768203276) (lf 134704738771093) (lf 134704738771093)) (node (lf 16980599029) (lf 828760199782613040) (lf 16980599029) (lf 16980599029))))) (node (node (node (node (lf 1335429) (lf 2064576) (lf 8781505959779352690736) (lf 1335429)) (node (lf 10671579275) (lf 927848736896958504) (lf 10671579275) (lf 10671579275)) (node (lf 34638576115755) (lf 6862999530218191224862) (lf 34638576115755) (lf 34638576115755)) (node (lf 1630359) (lf 8560090967907697573900) (lf 1630359) (lf 1630359))) (node (node (lf 110510650499207) (lf 3506487) (lf 8707908152260916215888) (lf 110510650499207)) (node (lf 57727649128487) (lf 1135019269370642508) (lf 57727649128487) (lf 57727649128487)) (node (lf 12953575601) (lf 9298059827641410191404) (lf 12953575601) (lf 12953575601)) (node (lf 7852597349) (lf 846773496901402644) (lf 7852597349) (lf 7852597349))) (node (node (lf 1140973579) (lf 3482023) (lf 1140973579) (lf 1140973579)) (node (lf 95119232770189) (lf 9298113855443775946768) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595131529) (lf 116010825924622) (lf 128106595131529) (lf 128106595131529)) (node (lf 8389501035) (lf 12752191550) (lf 8389501035) (lf 8389501035))) (node (node (lf 15944596496403) (lf 89620801110044) (lf 15944596496403) (lf 15944596496403)) (node (lf 105564995944592) (lf 918821190502694940) (lf 105564995944592) (lf 105564995944592)) (node (lf 1071971074416656582) (lf 114358336749576) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 68727329169461) (lf 9003074047650059616292) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 4630585349) (lf 3244301) (lf 1062950679075455026) (lf 4630585349)) (node (lf 10551816850382935736334) (lf 1135001672419401772) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 138001260109995) (lf 7822284265248361283614) (lf 138001260109995) (lf 138001260109995)) (node (lf 12765696388744587329562) (lf 90169483231246) (lf 12765696388744587329562) (lf 12765696388744587329562))) (node (node (lf 7379454313395251101828) (lf 3293509) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716705222821) (lf 756683904920027152) (lf 101716705222821) (lf 101716705222821)) (node (lf 97926681115941660810297348) (lf 7527172400960118521908) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 9003074038853966594068) (lf 16443547845) (lf 16443547845))) (node (node (lf 711647915559436422) (lf 3391869) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8707709974640019669132) (lf 7084261376612771282968) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772262603) (lf 14161576004) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590573) (lf 129755123646526) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117108257235077) (lf 105564055535644) (lf 117108257235077) (lf 117108257235077)) (node (lf 1482805) (lf 918828887084204060) (lf 1482805) (lf 1482805)) (node (lf 5436448785) (lf 7010564463514253410312) (lf 5436448785) (lf 5436448785)) (node (lf 25233883240) (lf 882808892198256678) (lf 25233883240) (lf 25233883240)))) (node (node (node (lf 13221798021) (lf 3391773) (lf 1044939579503476798) (lf 13221798021)) (node (lf 1351717) (lf 954862082686738484) (lf 1351717) (lf 1351717)) (node (lf 139100905971885) (lf 7527082322370501181480) (lf 139100905971885) (lf 139100905971885)) (node (lf 761885) (lf 846767998940528654) (lf 761885) (lf 761885))) (node (node (lf 13624500363) (lf 3375445) (lf 13624500363) (lf 13624500363)) (node (lf 1400875) (lf 7822131135164449013776) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 7822320309438543102010) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 12349390886) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44533509398537) (lf 810727102260609040) (lf 44533509398537) (lf 44533509398537)) (node (lf 7449436175) (lf 7822194189957278826520) (lf 7449436175) (lf 7449436175)) (node (lf 130305886871749) (lf 936845485086998576) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407344877774) (lf 8560036937906308562980) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 188423) (lf 756691603313459230) (lf 188423) (lf 188423)) (node (lf 134702322573461) (lf 1135009369000722460) (lf 134702322573461) (lf 134702322573461)) (node (lf 679955) (lf 8707529812508821061644) (lf 679955) (lf 679955)) (node (lf 2056435) (lf 1098979475557613610) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1122313) (lf 3162411) (lf 1062953978281427006) (lf 1122313)) (node (lf 8412526040113556504708) (lf 900827140743299136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691405471) (lf 6862999537914772619308) (lf 106115691405471) (lf 106115691405471)) (node (lf 106994141370981130044981282) (lf 90169885884436) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 81000834017446539126980612) (lf 3490145) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 7527082309176361648144) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259970569) (lf 7600977402648716738632) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 130853293113386) (lf 1925227) (lf 1925227))) (node (node (lf 7674638247921714299016) (lf 878294296514854936) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 532529) (lf 7600923333064909127704) (lf 532529) (lf 532529)) (node (lf 8707854107422429315212) (lf 1071984268823871592) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577896691) (lf 103366442385444) (lf 16577896691) (lf 16577896691))) (node (node (lf 119309428007061) (lf 1134996726899245086) (lf 119309428007061) (lf 119309428007061)) (node (lf 9002857885867424645268) (lf 6346436652957855711262) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834406084) (lf 6493992581253686394892) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16980549853) (lf 9002812845468741419056) (lf 16980549853) (lf 16980549853))))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 8560226095687728234544) (lf 1335431)) (node (lf 837756402512576650) (lf 1134999476013858856) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11585104751532957909018) (lf 7600869293167915466782) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14564368537) (lf 1044936278015803404) (lf 14564368537) (lf 14564368537))) (node (node (lf 84122371432581) (lf 3522875) (lf 8781713156148537688168) (lf 84122371432581)) (node (lf 57727112224777) (lf 1135023667417153620) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953526449) (lf 9298113870836938735660) (lf 12953526449) (lf 12953526449)) (node (lf 7315693637) (lf 846774596413046804) (lf 7315693637) (lf 7315693637))) (node (node (lf 43432789811215) (lf 3309941) (lf 43432789811215) (lf 43432789811215)) (node (lf 103915728511141) (lf 810731499300290584) (lf 103915728511141) (lf 103915728511141)) (node (lf 8560226109437932765320) (lf 950356288330924052) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8389501029) (lf 15839199340) (lf 8389501029) (lf 8389501029))) (node (node (lf 29139004497941) (lf 107213658325020) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959857203) (lf 774711497837576220) (lf 3959857203) (lf 3959857203)) (node (lf 1071970524325265550) (lf 828752500516749320) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 139104664461525) (lf 7010555472807673069606) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 2483200005) (lf 3440913) (lf 1071960077353467954) (lf 2483200005)) (node (lf 104464276209814) (lf 878304193998700596) (lf 104464276209814) (lf 104464276209814)) (node (lf 9224227824150619963546) (lf 9298077834343338311710) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810587) (lf 12349194254) (lf 1810587) (lf 1810587))) (node (node (lf 1138699) (lf 3293511) (lf 1138699) (lf 1138699)) (node (lf 128105521160357) (lf 864770297587531792) (lf 128105521160357) (lf 128105521160357)) (node (lf 112713432342661) (lf 7600977391653600460852) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 97867541135396) (lf 1892455) (lf 1892455))) (node (node (lf 927828394321764486) (lf 3506557) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3288686607) (lf 6346436649659320827928) (lf 3288686607) (lf 3288686607)) (node (lf 8634004080183119200394) (lf 15973638254) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1135037413930598572) (lf 129755526299716) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 954846693886673028) (lf 109964249595932) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 64324987297813) (lf 837768490630152220) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436416017) (lf 1098979473275912200) (lf 5436416017) (lf 5436416017)) (node (lf 3080296) (lf 846773498377797674) (lf 3080296) (lf 3080296)))) (node (node (node (lf 2617319431) (lf 3522845) (lf 936856486981271620) (lf 2617319431)) (node (lf 88255274414891845003001860) (lf 864793393975787578) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1135012671898681516) (lf 7379535391378320605224) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 8389369933) (lf 846773496498749454) (lf 8389369933) (lf 8389369933))) (node (node (lf 42332338626571) (lf 3539285) (lf 42332338626571) (lf 42332338626571)) (node (lf 3959775243) (lf 7379454313390888255504) (lf 3959775243) (lf 3959775243)) (node (lf 98531217785703672605851654) (lf 7822347331036307374138) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274537) (lf 127554489745446) (lf 7047274537) (lf 7047274537))) (node (node (lf 79724190736521) (lf 864780748316999696) (lf 79724190736521) (lf 79724190736521)) (node (lf 7449600015) (lf 7379508360984463310872) (lf 7449600015) (lf 7449600015)) (node (lf 130306155323589) (lf 101167015813170) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449944145) (lf 7674611236765148987428) (lf 7449944145) (lf 7449944145))) (node (node (lf 10671546515) (lf 810734798842003486) (lf 10671546515) (lf 10671546515)) (node (lf 101716973625493) (lf 954868679756480540) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728659) (lf 96766418878476) (lf 1728659) (lf 1728659)) (node (lf 16846250171) (lf 1062952877561839658) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13745036271621) (lf 3375405) (lf 1071964476071067716) (lf 13745036271621)) (node (lf 843815) (lf 927848738507571264) (lf 843815) (lf 843815)) (node (lf 105565935583390) (lf 7822230229749414133804) (lf 105565935583390) (lf 105565935583390)) (node (lf 1876163) (lf 12617678868) (lf 1876163) (lf 1876163))) (node (node (lf 112711552835723) (lf 3195235) (lf 112711552835723) (lf 112711552835723)) (node (lf 59926403964941) (lf 7379535378184181071888) (lf 59926403964941) (lf 59926403964941)) (node (lf 12101532530700077023240) (lf 9298113889528636407886) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 109412288176133265261412394) (lf 104465416306736) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1204243) (lf 878300893584719896) (lf 1204243) (lf 1204243)) (node (lf 4362477613) (lf 7822320290746845429784) (lf 4362477613) (lf 4362477613)) (node (lf 12322920481182758551622) (lf 6493884492663606050824) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16846315699) (lf 1044936279626416164) (lf 16846315699) (lf 16846315699))) (node (node (lf 972878684850667668) (lf 878296496611885096) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 170427658059798) (lf 7379454321087469649950) (lf 170427658059798) (lf 170427658059798)) (node (lf 9003002017000365523092) (lf 8707601870102859120652) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980353213) (lf 1044936280431722544) (lf 16980353213) (lf 16980353213))))) (node (node (node (node (lf 1597579) (lf 3350935) (lf 8781695110963702595632) (lf 1597579)) (node (lf 1279072873654468620) (lf 837764093187670060) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 105016045559979) (lf 7379535385880762466334) (lf 105016045559979) (lf 105016045559979)) (node (lf 1007709) (lf 882808890453426188) (lf 1007709) (lf 1007709))) (node (node (lf 110511187370117) (lf 3440961) (lf 110511187370117) (lf 110511187370117)) (node (lf 101716168335525) (lf 6346364587667236257808) (lf 101716168335525) (lf 101716168335525)) (node (lf 614467) (lf 7600896326860307644468) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 1044936278552674324) (lf 6778560549) (lf 6778560549))) (node (node (lf 5301854223) (lf 3424633) (lf 5301854223) (lf 5301854223)) (node (lf 130304007577741) (lf 918817891967795224) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663051) (lf 11409186858) (lf 1663051) (lf 1663051)) (node (lf 8389500973) (lf 13154877508) (lf 8389500973) (lf 8389500973))) (node (node (lf 46732801187861) (lf 98966985670684) (lf 46732801187861) (lf 46732801187861)) (node (lf 92487031319405306755432466) (lf 900812289282998300) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5436465229) (lf 828753600028393480) (lf 5436465229) (lf 5436465229)) (node (lf 1135041812513980628) (lf 846774597621006374) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 10000343173) (lf 3424531) (lf 9003056040948131495986) (lf 10000343173)) (node (lf 303139) (lf 900818886352863267) (lf 303139) (lf 303139)) (node (lf 106115557187757) (lf 6862963506918730334248) (lf 106115557187757) (lf 106115557187757)) (node (lf 2056395) (lf 114358739402766) (lf 2056395) (lf 2056395))) (node (node (lf 9597722763) (lf 3391821) (lf 9597722763) (lf 9597722763)) (node (lf 128104984289417) (lf 954842291477118992) (lf 128104984289417) (lf 128104984289417)) (node (lf 117111747289221) (lf 9298086853637220974644) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577798375) (lf 107763145932836) (lf 16577798375) (lf 16577798375))) (node (node (lf 26939175854093) (lf 878285499884830736) (lf 26939175854093) (lf 26939175854093)) (node (lf 7449485351) (lf 7527028270378879615000) (lf 7449485351) (lf 7449485351)) (node (lf 59928551661581) (lf 1062965521542905892) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413527748780) (lf 129757942218856) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 954862087250813060) (lf 113262784528412) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 103916265447603) (lf 927840484519739420) (lf 103916265447603) (lf 103916265447603)) (node (lf 114912858284177) (lf 78074720927756) (lf 114912858284177) (lf 114912858284177)) (node (lf 8389615723) (lf 828760199379959850) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 11208302727) (lf 3473695) (lf 1071971072872398928) (lf 11208302727)) (node (lf 125905692598437) (lf 927848738104918074) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356244511) (lf 7379562412976084877352) (lf 35738356244511) (lf 35738356244511)) (node (lf 16980353237) (lf 936849887092932622) (lf 16980353237) (lf 16980353237))) (node (node (lf 24740957921293) (lf 3490135) (lf 24740957921293) (lf 24740957921293)) (node (lf 129205167038635) (lf 7084324422609508073488) (lf 129205167038635) (lf 129205167038635)) (node (lf 15503843527) (lf 7822320312737077985344) (lf 15503843527) (lf 15503843527)) (node (lf 7047028777) (lf 97867943788586) (lf 7047028777) (lf 7047028777))) (node (node (lf 114908697059465) (lf 927848735286345744) (lf 114908697059465) (lf 114908697059465)) (node (lf 1450033) (lf 9297969744653746339864) (lf 1450033) (lf 1450033)) (node (lf 130306155323533) (lf 129756533555308) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315726385) (lf 828759099465662500) (lf 7315726385) (lf 7315726385))) (node (node (lf 1261021641035644936) (lf 864777994168983582) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 134702859460773) (lf 954873077803057180) (lf 134702859460773) (lf 134702859460773)) (node (lf 12544200348022960848916) (lf 104463000387596) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1711436586065756268) (lf 8707800044979138199594) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 40134926082057) (lf 3457327) (lf 1062977068025610344) (lf 40134926082057)) (node (lf 1035920284480454790) (lf 954870336271843392) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 175926223028272) (lf 7600896322462261133356) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892547) (lf 828752501322055700) (lf 1892547) (lf 1892547))) (node (node (lf 112711552835717) (lf 3391851) (lf 112711552835717) (lf 112711552835717)) (node (lf 59926403915789) (lf 7379562399781945344016) (lf 59926403915789) (lf 59926403915789)) (node (lf 110514274869385) (lf 950340894631034892) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726059) (lf 129754184122416) (lf 15906726059) (lf 15906726059))) (node (node (lf 10134659219) (lf 864774695835664408) (lf 10134659219) (lf 10134659219)) (node (lf 4362477585) (lf 7822347312344609701912) (lf 4362477585) (lf 4362477585)) (node (lf 131405666967755) (lf 828743704423596040) (lf 131405666967755) (lf 131405666967755)) (node (lf 7852679253) (lf 1044938478649671716) (lf 7852679253) (lf 7852679253))) (node (node (lf 1269787) (lf 864783491727163427) (lf 1269787) (lf 1269787)) (node (lf 101716973658265) (lf 9297915704756752678942) (lf 101716973658265) (lf 101716973658265)) (node (lf 1777875) (lf 846770197829599244) (lf 1777875) (lf 1777875)) (node (lf 2056439) (lf 855787295105073200) (lf 2056439) (lf 2056439)))))) (node (node (node (node (node (lf 1106053) (lf 1958079) (lf 1071960077219250224) (lf 1106053)) (node (lf 3959676955) (lf 918826693899681832) (lf 3959676955) (lf 3959676955)) (node (lf 105565532782744) (lf 7527046288075924013086) (lf 105565532782744) (lf 105565532782744)) (node (lf 2023635) (lf 8707655913298387664908) (lf 2023635) (lf 2023635))) (node (node (lf 79791760605869320014209028) (lf 3359031) (lf 9002947961154144174142) (lf 79791760605869320014209028)) (node (lf 22542605918217) (lf 1135017070347386952) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953575613) (lf 7600923344060025405484) (lf 12953575613) (lf 12953575613)) (node (lf 1990851) (lf 8707628896098669903892) (lf 1990851) (lf 1990851))) (node (node (lf 918828891447050372) (lf 3408241) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318390292621) (lf 7527172381168909221904) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455598217) (lf 116011094343692) (lf 114912455598217) (lf 114912455598217)) (node (lf 15772246187) (lf 129754318340146) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013756563) (lf 954870333587488792) (lf 12013756563) (lf 12013756563)) (node (lf 864788446778294416) (lf 837756396002066460) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 113813078204559) (lf 12349145096) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852564565) (lf 7674728330355460833316) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 872488965) (lf 3326217) (lf 855785096216035378) (lf 872488965)) (node (lf 1288063580369010710) (lf 954870334929666092) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 105015911211163) (lf 7379562407478526738462) (lf 105015911211163) (lf 105015911211163)) (node (lf 1007691) (lf 1098981672567603212) (lf 1007691) (lf 1007691))) (node (node (lf 110512261243017) (lf 3178821) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289447) (lf 7822104113566684741648) (lf 128104984289447) (lf 128104984289447)) (node (lf 46734412161093) (lf 7600923348458071916596) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 8560145015501272629268) (lf 16443613413) (lf 16443613413))) (node (node (lf 113810124972175) (lf 3187075) (lf 113810124972175) (lf 113810124972175)) (node (lf 8707709976289488486564) (lf 6346391613663047041048) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5302214667) (lf 1728696) (lf 5302214667) (lf 5302214667)) (node (lf 139104127639725) (lf 16376103028) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117108257235091) (lf 102259078152220) (lf 117108257235091) (lf 117108257235091)) (node (lf 1089970077883973778) (lf 837764092583575580) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 5436465169) (lf 8560081958509419560968) (lf 5436465169) (lf 5436465169)) (node (lf 1135041811574325428) (lf 936849888703545382) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 13221601413) (lf 3408153) (lf 130854501679214) (lf 13221601413)) (node (lf 1368227) (lf 927848737702264884) (lf 1368227) (lf 1368227)) (node (lf 106115557138605) (lf 6862999535715749363752) (lf 106115557138605) (lf 106115557138605)) (node (lf 761941) (lf 828752500919402510) (lf 761941) (lf 761941))) (node (node (lf 11476787339) (lf 3440975) (lf 11476787339) (lf 11476787339)) (node (lf 8560118005452542083208) (lf 6862900443329807499280) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8412634141899923931268) (lf 7822284280641524072506) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 134151425392676) (lf 16040911015) (lf 16040911015))) (node (node (lf 26939175837705) (lf 878294295977984016) (lf 26939175837705) (lf 26939175837705)) (node (lf 7449436199) (lf 6862963498122637312024) (lf 7449436199) (lf 7449436199)) (node (lf 100344827939109294114897932) (lf 116010826203184) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 909391) (lf 6494001601647080685604) (lf 909391) (lf 909391))) (node (node (lf 188435) (lf 138551552344092) (lf 188435) (lf 188435)) (node (lf 103915996995733) (lf 918836583665713180) (lf 103915996995733) (lf 103915996995733)) (node (lf 114912656949392) (lf 828743704692031500) (lf 114912656949392) (lf 114912656949392)) (node (lf 16980599027) (lf 103366442434602) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 11208417415) (lf 3309861) (lf 1071986466035187820) (lf 11208417415)) (node (lf 8412526040113757855906) (lf 900825483422728227) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228341791) (lf 9298059825442386935848) (lf 4228341791) (lf 4228341791)) (node (lf 2883676) (lf 1098981672701820942) (lf 2883676) (lf 2883676))) (node (node (lf 42334217805837) (lf 3408225) (lf 42334217805837) (lf 42334217805837)) (node (lf 1053944578863022218) (lf 6862999522521609830416) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 57729259986953) (lf 7822347334334842257472) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108541542568) (lf 114360618450986) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 114910844559497) (lf 107212584484888) (lf 114910844559497) (lf 114910844559497)) (node (lf 4362477609) (lf 9297996766251510611992) (lf 4362477609) (lf 4362477609)) (node (lf 8117504253868195217548) (lf 130856045215854) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1657385142991847472) (lf 9002803831672416895012) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 101715094462613) (lf 918841536971112478) (lf 101715094462613) (lf 101715094462613)) (node (lf 9002857885867424759956) (lf 954876376337989660) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134705007206597) (lf 130851279847436) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980599021) (lf 846774598292095024) (lf 16980599021) (lf 16980599021))))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 9002866888664269963312) (lf 1597573)) (node (lf 12550660251) (lf 954855490918711336) (lf 12550660251) (lf 12550660251)) (node (lf 67624193450035) (lf 7084360459103108497438) (lf 67624193450035) (lf 67624193450035)) (node (lf 2023575) (lf 8707664920497642422284) (lf 2023575) (lf 2023575))) (node (node (lf 92919001325703) (lf 3359035) (lf 8781695128555888640080) (lf 92919001325703)) (node (lf 57727112241161) (lf 954876383787122766) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115557171377) (lf 7822338316140471222316) (lf 106115557171377) (lf 106115557171377)) (node (lf 7047258181) (lf 8707655917696434176020) (lf 7047258181) (lf 7047258181))) (node (node (lf 43431850270731) (lf 3506545) (lf 43431850270731) (lf 43431850270731)) (node (lf 130303739125925) (lf 711652306021744664) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668971721) (lf 116011094360078) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315742797) (lf 13154844740) (lf 7315742797) (lf 7315742797))) (node (node (lf 46730922074131) (lf 107212987154460) (lf 46730922074131) (lf 46730922074131)) (node (lf 105564995911824) (lf 927828389891653660) (lf 105564995911824) (lf 105564995911824)) (node (lf 936862535504150670) (lf 127552476479496) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 112434676543674628493180980) (lf 846770199574429734) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 1409392645) (lf 3293453) (lf 1071957878330212402) (lf 1409392645)) (node (lf 105014032031887) (lf 1135014320024813612) (lf 105014032031887) (lf 105014032031887)) (node (lf 7010609527555859234970) (lf 9298023791147809767454) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810643) (lf 91268994875406) (lf 1810643) (lf 1810643))) (node (node (lf 7379454317793297612932) (lf 3342661) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318121808009) (lf 774698303697944592) (lf 97318121808009) (lf 97318121808009)) (node (lf 97926681115943859833552900) (lf 7600959377255090946100) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547813) (lf 91270471270436) (lf 16443547813) (lf 16443547813))) (node (node (lf 7600770206283894702214) (lf 3416479) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8707709976289488437388) (lf 7379409281792660979736) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980235) (lf 14161674320) (lf 13758980235) (lf 13758980235)) (node (lf 130307497500845) (lf 130854635290686) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117110136316053) (lf 105557613084700) (lf 117110136316053) (lf 117110136316053)) (node (lf 29140480991253) (lf 927836086473162780) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436448785) (lf 8781451894593591590920) (lf 5436448785) (lf 5436448785)) (node (lf 25233883240) (lf 1098981674312433702) (lf 25233883240) (lf 25233883240)))) (node (node (node (lf 7231862348606289805445) (lf 3440925) (lf 1062953978012991550) (lf 7231862348606289805445)) (node (lf 29140078370853) (lf 954870335466537012) (lf 29140078370853) (lf 29140078370853)) (node (lf 864795044787683500) (lf 7822230227550390878248) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 6241820749) (lf 846770197963816974) (lf 6241820749) (lf 6241820749))) (node (node (lf 7453250302387237781643) (lf 3391829) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959791659) (lf 9297870661063897497616) (lf 3959791659) (lf 3959791659)) (node (lf 5302198343) (lf 9298059835337991585850) (lf 5302198343) (lf 5302198343)) (node (lf 1908841) (lf 12617826342) (lf 1908841) (lf 1908841))) (node (node (lf 10035389090457605750796) (lf 878300893047848976) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 4228177935) (lf 9297933715856727310360) (lf 4228177935) (lf 4228177935)) (node (lf 112713566560397) (lf 950373882396278832) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976937) (lf 6494019616045590200356) (lf 7449976937) (lf 7449976937))) (node (node (lf 10268893331) (lf 878294296917508126) (lf 10268893331) (lf 10268893331)) (node (lf 103916265447589) (lf 900825483422728220) (lf 103916265447589) (lf 103916265447589)) (node (lf 1745107) (lf 90169349013516) (lf 1745107) (lf 1745107)) (node (lf 2056427) (lf 855787294702420010) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13745036271623) (lf 3244331) (lf 1098982775300456510) (lf 13745036271623)) (node (lf 1368103) (lf 918839888039215168) (lf 1368103) (lf 1368103)) (node (lf 12953575611) (lf 7084360466799689891884) (lf 12953575611) (lf 12953575611)) (node (lf 1892581) (lf 93468420816916) (lf 1892581) (lf 1892581))) (node (node (lf 81000834017453136196747268) (lf 3514795) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 59926672416811) (lf 7822230214356251344912) (lf 59926672416811) (lf 59926672416811)) (node (lf 57729796874249) (lf 9298077857433082495048) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976939) (lf 134151828045866) (lf 7449976939) (lf 7449976939))) (node (node (lf 936845489248256140) (lf 774708756306296856) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 401425) (lf 7822284261949826400280) (lf 401425) (lf 401425)) (node (lf 8707854109071898083468) (lf 1099008065611399276) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16846332147) (lf 855785095276511268) (lf 16846332147) (lf 16846332147))) (node (node (lf 119309428007049) (lf 1134993975838007326) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228276263) (lf 6641584558137745408030) (lf 4228276263) (lf 4228276263)) (node (lf 8117540287063797563540) (lf 828752500785184780) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16980549821) (lf 103366442483760) (lf 16980549821) (lf 16980549821))))) (node (node (node (node (lf 1597575) (lf 3293443) (lf 8707800048277673082928) (lf 1597575)) (node (lf 1279038238836817932) (lf 1135014319756378152) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11585104751532957843482) (lf 7822230222052832739358) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14564270233) (lf 1062950676525318156) (lf 14564270233) (lf 14564270233))) (node (node (lf 92918464454789) (lf 3350935) (lf 92918464454789) (lf 92918464454789)) (node (lf 57727649128457) (lf 684626310076760080) (lf 57727649128457) (lf 57727649128457)) (node (lf 869299194305118384) (lf 7084387492795500675124) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315693605) (lf 103366442254356) (lf 7315693605) (lf 7315693605))) (node (node (lf 5301739535) (lf 3252619) (lf 5301739535) (lf 5301739535)) (node (lf 97318390243469) (lf 837753097467166744) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560262138234951729288) (lf 116011094409236) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315693645) (lf 15973417070) (lf 7315693645) (lf 7315693645))) (node (node (lf 46731190542357) (lf 94568939094044) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959840787) (lf 810740295393411100) (lf 3959840787) (lf 3959840787)) (node (lf 1712209) (lf 846766899026231304) (lf 1712209) (lf 1712209)) (node (lf 139104664461493) (lf 8560081975002093977638) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 4630683653) (lf 3457297) (lf 1098981675117740082) (lf 4630683653)) (node (lf 104464276209806) (lf 864790088797028387) (lf 104464276209806) (lf 104464276209806)) (node (lf 9224218816401005428890) (lf 9298086841542593069086) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1728715) (lf 12617629710) (lf 1728715) (lf 1728715))) (node (node (lf 1006739467) (lf 3342663) (lf 1006739467) (lf 1006739467)) (node (lf 128104447385737) (lf 900799095143366672) (lf 128104447385737) (lf 128104447385737)) (node (lf 125908377215173) (lf 7822338320538517733428) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047274567) (lf 12349374500) (lf 7047274567) (lf 7047274567))) (node (node (lf 927828394254614662) (lf 3539325) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7449485355) (lf 6641584554839210524696) (lf 7449485355) (lf 7449485355)) (node (lf 1679437) (lf 16376291444) (lf 1679437) (lf 1679437)) (node (lf 1067481769849749676) (lf 127557308317776) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 954862087250813074) (lf 112161125400604) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1387137825643986964) (lf 864790088797028380) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 663569) (lf 882808890184990728) (lf 663569) (lf 663569)) (node (lf 25233883240) (lf 7010555475006696325162) (lf 25233883240) (lf 25233883240)))) (node (node (node (lf 4764803079) (lf 3359007) (lf 1098986073566904388) (lf 4764803079)) (node (lf 88255274414894044026257412) (lf 878307492936286266) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564735) (lf 7527109343968265453608) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 7010555459613533536270) (lf 6241755165) (lf 6241755165))) (node (node (lf 24740957888523) (lf 3359063) (lf 24740957888523) (lf 24740957888523)) (node (lf 7181131819) (lf 7822176171160722800656) (lf 7181131819) (lf 7181131819)) (node (lf 13893181639) (lf 9298113878533520130106) (lf 13893181639) (lf 13893181639)) (node (lf 860261) (lf 129753513033766) (lf 860261) (lf 860261))) (node (node (lf 97316511015053) (lf 878307490117713936) (lf 97316511015053) (lf 97316511015053)) (node (lf 11142328850567661961254) (lf 7527082313574408159256) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 114912724033677) (lf 116011094655026) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449944113) (lf 8707628904894762926116) (lf 7449944113) (lf 7449944113))) (node (node (lf 10671546503) (lf 878300893987373086) (lf 10671546503) (lf 10671546503)) (node (lf 134702591025317) (lf 1135012667535654940) (lf 134702591025317) (lf 134702591025317)) (node (lf 1744981) (lf 97865930522636) (lf 1744981) (lf 1744981)) (node (lf 2072701) (lf 1071960076816597034) (lf 2072701) (lf 2072701)))) (node (node (node (lf 22541666230281) (lf 3391789) (lf 1044949475376562256) (lf 22541666230281)) (node (lf 127004935774343) (lf 954868679756480547) (lf 127004935774343) (lf 127004935774343)) (node (lf 1581121) (lf 9297969755648862617644) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 129752305074196) (lf 1876131) (lf 1876131))) (node (node (lf 95117487743109) (lf 3228003) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055082509) (lf 7527109330774125920272) (lf 26941055082509) (lf 26941055082509)) (node (lf 12101532530700077006856) (lf 950356287525617672) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16040960235) (lf 107763951239216) (lf 16040960235) (lf 16040960235))) (node (node (lf 1812111379) (lf 878304192119652376) (lf 1812111379) (lf 1812111379)) (node (lf 3288702993) (lf 9298059816646293913624) (lf 3288702993) (lf 3288702993)) (node (lf 12322785372643846045710) (lf 846753704886501384) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 9224480056519836713138) (lf 1062950678135930916) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7969822186296669536392) (lf 810740302842593320) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 170428463366166) (lf 7527028273677414498334) (lf 170428463366166) (lf 170428463366166)) (node (lf 680007) (lf 846767998806310924) (lf 680007) (lf 680007)) (node (lf 139104664527069) (lf 1062950678941237296) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 1335443) (lf 3514795) (lf 9003056039848619868208) (lf 1335443)) (node (lf 10478164980977407000588) (lf 878304193461829676) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 103916399648939) (lf 7527109338470707314718) (lf 103916399648939) (lf 103916399648939)) (node (lf 761883) (lf 936852085981970444) (lf 761883) (lf 761883))) (node (node (lf 110512261111941) (lf 3473729) (lf 110512261111941) (lf 110512261111941)) (node (lf 92919941079177) (lf 6641512492847125954576) (lf 92919941079177) (lf 92919941079177)) (node (lf 1614019) (lf 7822257255745224917044) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 1062950677062189076) (lf 15906709733) (lf 15906709733))) (node (node (lf 87420906365067) (lf 3449251) (lf 87420906365067) (lf 87420906365067)) (node (lf 103915460010125) (lf 927825091356753944) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302231115) (lf 14161362986) (lf 5302231115) (lf 5302231115)) (node (lf 7315497005) (lf 13960183888) (lf 7315497005) (lf 7315497005))) (node (node (lf 83418980732527781374738436) (lf 98960543219740) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 102816485367955) (lf 918826688060915740) (lf 102816485367955) (lf 102816485367955)) (node (lf 44535523155985) (lf 8560036922513145774088) (lf 44535523155985) (lf 44535523155985)) (node (lf 1135041812513980596) (lf 7010564480006927826982) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 11074084997) (lf 3178773) (lf 104466222612542) (lf 11074084997)) (node (lf 319523) (lf 900818886352986164) (lf 319523) (lf 319523)) (node (lf 139101174472891) (lf 7084324435803647606824) (lf 139101174472891) (lf 139101174472891)) (node (lf 1663131) (lf 127552879132686) (lf 1663131) (lf 1663131))) (node (node (lf 10403029131) (lf 3457357) (lf 10403029131) (lf 10403029131)) (node (lf 128105521160329) (lf 1134986279256293392) (lf 128105521160329) (lf 128105521160329)) (node (lf 125907840311429) (lf 9298113875234985246772) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638257863) (lf 114360215797796) (lf 15638257863) (lf 15638257863))) (node (node (lf 44531361898509) (lf 89619861569552) (lf 44531361898509) (lf 44531361898509)) (node (lf 4228259855) (lf 7600815246673852039192) (lf 4228259855) (lf 4228259855)) (node (lf 100344827939109294114947140) (lf 116010826121254) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 130857453863016) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 116553869975580) (lf 1237015) (lf 1237015)) (node (lf 101716973740197) (lf 954862082686615580) (lf 101716973740197) (lf 101716973740197)) (node (lf 114912724066449) (lf 6493893502061884063756) (lf 114912724066449) (lf 114912724066449)) (node (lf 8389615675) (lf 846774597889441834) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13355786375) (lf 3490079) (lf 1098992670636671056) (lf 13355786375)) (node (lf 99517145063557) (lf 954865386523361338) (lf 99517145063557) (lf 99517145063557)) (node (lf 532543) (lf 7527136365566029725736) (lf 532543) (lf 532543)) (node (lf 16980353229) (lf 1044936278150021134) (lf 16980353229) (lf 16980353229))) (node (node (lf 42333143965709) (lf 3359067) (lf 42333143965709) (lf 42333143965709)) (node (lf 837764100167843978) (lf 7379472327789397770256) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13893165191) (lf 9298059838636526469184) (lf 13893165191) (lf 13893165191)) (node (lf 7047028777) (lf 12349423658) (lf 7047028777) (lf 7047028777))) (node (node (lf 114910844559503) (lf 954842291477176336) (lf 114910844559503) (lf 114910844559503)) (node (lf 3288703017) (lf 7084387477402337886232) (lf 3288703017) (lf 3288703017)) (node (lf 130306960629957) (lf 116011631607876) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315529777) (lf 846773497975144484) (lf 7315529777) (lf 7315529777))) (node (node (lf 153933305790484) (lf 864780749256523806) (lf 153933305790484) (lf 153933305790484)) (node (lf 134702859460757) (lf 1135017065582231580) (lf 134702859460757) (lf 134702859460757)) (node (lf 12544308438262509879316) (lf 107761535320076) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1711436586065756252) (lf 8781587021274110623786) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 79791760533807327459983364) (lf 3162419) (lf 1071984267280367720) (lf 79791760533807327459983364)) (node (lf 1035920284480454790) (lf 1135012670153392192) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 175926223028272) (lf 7822257251347178405932) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892515) (lf 846766899831537684) (lf 1892515) (lf 1892515))) (node (node (lf 774698310208405636) (lf 3244397) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11068532859376786292748) (lf 7527136352371890192400) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 128107132035271) (lf 14161117196) (lf 128107132035271) (lf 128107132035271)) (node (lf 16846282987) (lf 130853695766576) (lf 16846282987) (lf 16846282987))) (node (node (lf 10403094675) (lf 878307490654584856) (lf 10403094675) (lf 10403094675)) (node (lf 106114751766697) (lf 9298113859841822457880) (lf 106114751766697) (lf 106114751766697)) (node (lf 114912858300559) (lf 90169080578056) (lf 114912858300559) (lf 114912858300559)) (node (lf 7852679221) (lf 1062952877159186468) (lf 7852679221) (lf 7852679221))) (node (node (lf 2080612379) (lf 864783498371137576) (lf 2080612379) (lf 2080612379)) (node (lf 106115288604825) (lf 6641602572536254922782) (lf 106115288604825) (lf 106115288604825)) (node (lf 1777863) (lf 8707628891700623392780) (lf 1777863) (lf 1777863)) (node (lf 2056431) (lf 882808892869345328) (lf 2056431) (lf 2056431)))))) (node (node (node (node (node (lf 1138821) (lf 137455464202430) (lf 1098981674983522352) (lf 1138821)) (node (lf 3959644179) (lf 918841537642201128) (lf 3959644179) (lf 3959644179)) (node (lf 864792845361676440) (lf 7822194193255813709854) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1728663) (lf 828760197366693900) (lf 1728663) (lf 1728663))) (node (node (lf 84122371432583) (lf 3408183) (lf 9003056047545201262654) (lf 84122371432583)) (node (lf 57727112241189) (lf 927853686511222860) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115691389105) (lf 7822284272944942678060) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990819) (lf 6567833605142233874452) (lf 1990819) (lf 1990819))) (node (node (lf 918828891648401540) (lf 3441009) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130304007577771) (lf 9298059812248247402512) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107668906181) (lf 1098994316951322636) (lf 128107668906181) (lf 128107668906181)) (node (lf 9224444023324234301610) (lf 134152364916786) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7748434236364146507923) (lf 1134996726496591896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105564995944616) (lf 864777994168942620) (lf 105564995944616) (lf 105564995944616)) (node (lf 131405532717199) (lf 12617580552) (lf 131405532717199) (lf 131405532717199)) (node (lf 7852564533) (lf 8707800041680603316260) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1409359877) (lf 3178765) (lf 882806693980307506) (lf 1409359877)) (node (lf 1288063580369010702) (lf 1135001672419213347) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 138001528610987) (lf 7527136360068471586846) (lf 138001528610987) (lf 138001528610987)) (node (lf 614427) (lf 9003074034455920082956) (lf 614427) (lf 614427))) (node (node (lf 6198790635083801870468) (lf 3227973) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521160359) (lf 9297843639466133225488) (lf 128105521160359) (lf 128105521160359)) (node (lf 55531042086981) (lf 7822284277342989189172) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676933) (lf 8781587009179482718228) (lf 15906676933) (lf 15906676933))) (node (node (lf 113810124955787) (lf 3219847) (lf 113810124955787) (lf 113810124955787)) (node (lf 8707655931444491223180) (lf 6641539518842936737816) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7181262859) (lf 1728700) (lf 7181262859) (lf 7181262859)) (node (lf 130307900154029) (lf 114361960628286) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117110136283283) (lf 107214866432028) (lf 117110136283283) (lf 117110136283283)) (node (lf 8929061900174174208146) (lf 864785690750451740) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5436448841) (lf 8781442887394336833544) (lf 5436448841) (lf 5436448841)) (node (lf 2023667) (lf 1044936279760633894) (lf 2023667) (lf 2023667)))) (node (node (node (lf 11074183301) (lf 3424537) (lf 134153036562548) (lf 11074183301)) (node (lf 1400995) (lf 954862082686615587) (lf 1400995) (lf 1400995)) (node (lf 139101174472885) (lf 7084360464600666636328) (lf 139101174472885) (lf 139101174472885)) (node (lf 761933) (lf 846766899428884494) (lf 761933) (lf 761933))) (node (node (lf 13624270987) (lf 3457359) (lf 13624270987) (lf 13624270987)) (node (lf 8560118009301034123400) (lf 7084261372214724771856) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8412670170696942895236) (lf 9298023806540972556346) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781927) (lf 93469628776486) (lf 16577781927) (lf 16577781927))) (node (node (lf 44531361882121) (lf 810727101253836816) (lf 44531361882121) (lf 44531361882121)) (node (lf 4228210703) (lf 7084324427007554584600) (lf 4228210703) (lf 4228210703)) (node (lf 114912724082885) (lf 116011094638640) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943823) (lf 828753601907441700) (lf 16040943823) (lf 16040943823))) (node (node (lf 2080563207) (lf 756691601501478942) (lf 2080563207) (lf 2080563207)) (node (lf 99517816152213) (lf 927843783054671900) (lf 99517816152213) (lf 99517816152213)) (node (lf 696403) (lf 846758103201513484) (lf 696403) (lf 696403)) (node (lf 16980599019) (lf 936849888971980842) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13356032135) (lf 3326245) (lf 1099008063799459948) (lf 13356032135)) (node (lf 8412490009117514285188) (lf 900825489529700416) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228341791) (lf 7822338313941447966760) (lf 4228341791) (lf 4228341791)) (node (lf 23623073872) (lf 8707800029585975410702) (lf 23623073872) (lf 23623073872))) (node (node (lf 80999653353768227677749252) (lf 3440993) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 7084360451406527102992) (lf 1417261) (lf 1417261)) (node (lf 57729796874309) (lf 9298086860234290741312) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108541313192) (lf 127554758180906) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 792713258540826760) (lf 878288798956634136) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 401449) (lf 7379562404179991855128) (lf 401449) (lf 401449)) (node (lf 8707800064226900869260) (lf 134154580099188) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1657384043480219696) (lf 828760198977306660) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 101715094462601) (lf 954870333990141982) (lf 101715094462601) (lf 101715094462601)) (node (lf 9002839869819446395028) (lf 1135020364117164060) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510330671253) (lf 134149814779916) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980598973) (lf 7010564485504485965872) (lf 16980598973) (lf 16980598973))))) (node (node (node (node (lf 1138823) (lf 3195139) (lf 8707746005082144538672) (lf 1138823)) (node (lf 12550627475) (lf 954855485616971816) (lf 12550627475) (lf 12550627475)) (node (lf 11584834533905444192282) (lf 7379508364282998194206) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1108004269683425430) (lf 103366442188812) (lf 1108004269683425430) (lf 1108004269683425430))) (node (node (lf 110511187370119) (lf 3391803) (lf 9003056057440805912656) (lf 110511187370119)) (node (lf 26940786647049) (lf 1135020368882270286) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953559225) (lf 9298077842039919706156) (lf 12953559225) (lf 12953559225)) (node (lf 7047258149) (lf 9002803822876323872788) (lf 7047258149) (lf 7047258149))) (node (node (lf 1140973575) (lf 3178869) (lf 1140973575) (lf 1140973575)) (node (lf 103915460059277) (lf 756688302966538264) (lf 103915460059277) (lf 103915460059277)) (node (lf 8560262142083443769540) (lf 1098994317085540366) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315742765) (lf 13960151120) (lf 7315742765) (lf 7315742765))) (node (node (lf 46731190509587) (lf 92361661374492) (lf 46731190509587) (lf 46731190509587)) (node (lf 864788446778294416) (lf 954849988058529820) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1071971074416656526) (lf 6125057697579801018376) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 139104664576213) (lf 828759099599880230) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 2483134469) (lf 3326221) (lf 1098979476094484530) (lf 2483134469)) (node (lf 105014031999119) (lf 837768490630152227) (lf 105014031999119) (lf 105014031999119)) (node (lf 9224227824150620029098) (lf 7600959365160463040542) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810635) (lf 93468018163726) (lf 1810635) (lf 1810635))) (node (node (lf 7379454317793767399558) (lf 3162439) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128104984289445) (lf 810727101253779472) (lf 128104984289445) (lf 128104984289445)) (node (lf 117111747322053) (lf 7822320306140008218676) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369543845) (lf 93469494558756) (lf 15369543845) (lf 15369543845))) (node (node (lf 927820697673220230) (lf 3441021) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3288686631) (lf 7822131139562495524888) (lf 3288686631) (lf 3288686631)) (node (lf 15772278987) (lf 15570985064) (lf 15772278987) (lf 15772278987)) (node (lf 139104127393965) (lf 134153170223166) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117110136283269) (lf 107215269134364) (lf 117110136283269) (lf 117110136283269)) (node (lf 64324987412517) (lf 954857684640038940) (lf 64324987412517) (lf 64324987412517)) (node (lf 663625) (lf 103366442156040) (lf 663625) (lf 663625)) (node (lf 3080308) (lf 8560145025396877279270) (lf 3080308) (lf 3080308)))) (node (node (node (lf 1105927) (lf 3473693) (lf 1071961177267748926) (lf 1105927)) (node (lf 88255274414894044227608610) (lf 1135006073083625524) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1135012671898730676) (lf 9297969753449839362088) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 8389369941) (lf 7674611224670521081870) (lf 8389369941) (lf 8389369941))) (node (node (lf 1155085) (lf 3424597) (lf 1155085) (lf 1155085)) (node (lf 3020251147) (lf 6862945479326081286160) (lf 3020251147) (lf 3020251147)) (node (lf 6912860231) (lf 7822338323837052616762) (lf 6912860231) (lf 6912860231)) (node (lf 860263) (lf 104464745218086) (lf 860263) (lf 860263))) (node (node (lf 10035389090457605750792) (lf 837759150552727568) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 7449600039) (lf 6862999526919656341528) (lf 7449600039) (lf 7449600039)) (node (lf 130305886871693) (lf 1044951123838697520) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449976913) (lf 828755800930730020) (lf 7449976913) (lf 7449976913))) (node (node (lf 10671562903) (lf 810734797835231262) (lf 10671562903) (lf 10671562903)) (node (lf 103916265447573) (lf 918839882200645660) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728707) (lf 91268860657676) (lf 1728707) (lf 1728707)) (node (lf 2056379) (lf 936852087995236394) (lf 2056379) (lf 2056379)))) (node (node (node (lf 40133852209159) (lf 3309867) (lf 936856487249707076) (lf 40133852209159)) (node (lf 335911) (lf 918841539252813888) (lf 335911) (lf 335911)) (node (lf 12953575583) (lf 7379508371979579588652) (lf 12953575583) (lf 12953575583)) (node (lf 1925349) (lf 97866467393556) (lf 1925349) (lf 1925349))) (node (node (lf 95117487743115) (lf 3539297) (lf 95117487743115) (lf 95117487743115)) (node (lf 24741897609229) (lf 9297969740255699828752) (lf 24741897609229) (lf 24741897609229)) (node (lf 12101532530700077023300) (lf 9298113886230101524552) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7315742795) (lf 12349472816) (lf 7315742795) (lf 7315742795))) (node (node (lf 936845489248256136) (lf 878296495538143256) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 3288703017) (lf 9298023787849274884120) (lf 3288703017) (lf 3288703017)) (node (lf 1695823) (lf 5239505895649074839560) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 882806693040783396) (lf 16443662515) (lf 16443662515))) (node (node (lf 828746454143238280) (lf 1135014319085289502) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 170428463464486) (lf 6862945487022662680606) (lf 170428463464486) (lf 170428463464486)) (node (lf 9003002018649834406036) (lf 846766899294666764) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16980484317) (lf 855785096081817648) (lf 16980484317) (lf 16980484317))))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 8781587024572645507120) (lf 1204363)) (node (lf 10478164980977407000588) (lf 837764092583575587) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11585104749883086422042) (lf 9297969747952281223198) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 119311240331416) (lf 1098979473544347660) (lf 119311240331416) (lf 119311240331416))) (node (node (lf 110510650499205) (lf 3375425) (lf 110510650499205) (lf 110510650499205)) (node (lf 10920940892388331929636) (lf 5829855753602429288464) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 565315) (lf 7379535397975390371892) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 882806691967041556) (lf 7852564549) (lf 7852564549))) (node (node (lf 5301723147) (lf 3375481) (lf 5301723147) (lf 5301723147)) (node (lf 130304007577765) (lf 864774695634042904) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262142083443769480) (lf 1062965520469164052) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315693613) (lf 16376070260) (lf 7315693613) (lf 7315693613))) (node (node (lf 46732801155093) (lf 107213926793244) (lf 46732801155093) (lf 46732801155093)) (node (lf 7718002739) (lf 837761893560287260) (lf 7718002739) (lf 7718002739)) (node (lf 44535523156041) (lf 8560027915313891016712) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104664330421) (lf 8707655927592038826022) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 4630814725) (lf 3522833) (lf 7674701316454277955634) (lf 4630814725)) (node (lf 104464276177038) (lf 864790095440904244) (lf 104464276177038) (lf 104464276177038)) (node (lf 9224227823600260169882) (lf 9298113863140357341214) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056403) (lf 104463134605326) (lf 2056403) (lf 2056403))) (node (node (lf 2885787659) (lf 3424585) (lf 2885787659) (lf 2885787659)) (node (lf 101716705222793) (lf 918813493921284112) (lf 101716705222793) (lf 101716705222793)) (node (lf 117111478853765) (lf 9298077846437966217268) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274535) (lf 12617809956) (lf 7047274535) (lf 7047274535))) (node (node (lf 1187857) (lf 3383707) (lf 1187857) (lf 1187857)) (node (lf 4228259879) (lf 6862945483724127797272) (lf 4228259879) (lf 4228259879)) (node (lf 59928820162629) (lf 950356289404665892) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135037413930401964) (lf 129756331606096) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 7822230218758660702340) (lf 112163272884252) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1387172460461703204) (lf 900818886352863260) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 114912858317001) (lf 936852085713534984) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056315) (lf 8707655929791062081578) (lf 2056315) (lf 2056315)))) (node (node (node (lf 9597689991) (lf 3408159) (lf 1044949475108126800) (lf 9597689991)) (node (lf 99517413531813) (lf 900827140340645946) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592315) (lf 7822257249148155150376) (lf 4362592315) (lf 4362592315)) (node (lf 8389369885) (lf 7674638246268285353998) (lf 8389369885) (lf 8389369885))) (node (node (lf 42333143932939) (lf 3408215) (lf 42333143932939) (lf 42333143932939)) (node (lf 90068884532266470469812234) (lf 9297915697060171284496) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15503794375) (lf 7527172407557188288576) (lf 15503794375) (lf 15503794375)) (node (lf 860233) (lf 130853024677926) (lf 860233) (lf 860233))) (node (node (lf 114908697059469) (lf 900827137522073616) (lf 114908697059469) (lf 114908697059469)) (node (lf 11142328850567661961230) (lf 7600869289869380583448) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 130306960662733) (lf 1062965522482430002) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449747505) (lf 9002776810074652622884) (lf 7449747505) (lf 7449747505))) (node (node (lf 711652314142883974) (lf 837759151492251678) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 134702591025301) (lf 918844280247222300) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135043605) (lf 12349177868) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727732084845) (lf 1098981674580869162) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 40133852274697) (lf 3506477) (lf 1062963873886077008) (lf 40133852274697)) (node (lf 92370185240710) (lf 954868685058244672) (lf 92370185240710) (lf 92370185240710)) (node (lf 175926223028272) (lf 7379535393577343860780) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925351) (lf 134150351650836) (lf 1925351) (lf 1925351))) (node (node (lf 112709673787525) (lf 3309923) (lf 112709673787525) (lf 112709673787525)) (node (lf 59926672416805) (lf 7822257235954015617040) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912455614661) (lf 116010825875464) (lf 114912455614661) (lf 114912455614661)) (node (lf 16846266603) (lf 114361021104176) (lf 16846266603) (lf 16846266603))) (node (node (lf 3422724115) (lf 864774695634100248) (lf 3422724115) (lf 3422724115)) (node (lf 4362477609) (lf 7600977376260437671960) (lf 4362477609) (lf 4362477609)) (node (lf 12322920481182758551566) (lf 78074452492296) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2007157) (lf 1098979475154960420) (lf 2007157) (lf 2007157))) (node (node (lf 972878684850667656) (lf 837761900606865448) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115288703145) (lf 7600815249972386922526) (lf 106115288703145) (lf 106115288703145)) (node (lf 581655) (lf 6494019602851450667020) (lf 581655) (lf 581655)) (node (lf 139104664527037) (lf 1071957878195994672) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1597587) (lf 3178761) (lf 8781713125362212110384) (lf 1597587)) (node (lf 1279072873654419468) (lf 918841537910636588) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 103916399648923) (lf 7600896314765679738910) (lf 103916399648923) (lf 103916399648923)) (node (lf 680011) (lf 1044938477039058956) (lf 680011) (lf 680011))) (node (node (lf 92919001391241) (lf 3506497) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104447402149) (lf 6862873421732043227152) (lf 128104447402149) (lf 128104447402149)) (node (lf 1630403) (lf 9297996781644673400884) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 1098979474081218580) (lf 16443580645) (lf 16443580645))) (node (node (lf 113809185431691) (lf 3473785) (lf 113809185431691) (lf 113809185431691)) (node (lf 130303739076749) (lf 954846689523630104) (lf 130303739076749) (lf 130303739076749)) (node (lf 7181279307) (lf 14161412144) (lf 7181279307) (lf 7181279307)) (node (lf 68726792233005) (lf 15570796648) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 83418980840614172431630340) (lf 107214463729692) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 133603213615283) (lf 954855485616750620) (lf 133603213615283) (lf 133603213615283)) (node (lf 5436465225) (lf 8707610875103090622472) (lf 5436465225) (lf 5436465225)) (node (lf 1135041812513849524) (lf 9002812839971183280166) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 13221568645) (lf 3277077) (lf 114361827262544) (lf 13221568645)) (node (lf 352291) (lf 918833290969448500) (lf 352291) (lf 352291)) (node (lf 103916399665325) (lf 7527046293573482151976) (lf 103916399665325) (lf 103916399665325)) (node (lf 2056347) (lf 129751902421006) (lf 2056347) (lf 2056347))) (node (node (lf 11476770955) (lf 3490125) (lf 11476770955) (lf 11476770955)) (node (lf 6789194545579406164104) (lf 6198817656675055681552) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 125908377182341) (lf 7379562422871689527354) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638257831) (lf 127554355527716) (lf 15638257831) (lf 15638257831))) (node (node (lf 26939175854089) (lf 107212047613968) (lf 26939175854089) (lf 26939175854089)) (node (lf 7449485327) (lf 7822176175558769311768) (lf 7449485327) (lf 7449485327)) (node (lf 100344237589254090412032012) (lf 116011094556710) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449960527) (lf 134155988795496) (lf 7449960527) (lf 7449960527))) (node (node (lf 2080579607) (lf 116559171977244) (lf 2080579607) (lf 2080579607)) (node (lf 101716973740181) (lf 1135006070465789980) (lf 101716973740181) (lf 101716973740181)) (node (lf 114912791199944) (lf 828740406157099020) (lf 114912791199944) (lf 114912791199944)) (node (lf 8255332411) (lf 7010564482205951082538) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 10134610055) (lf 3522847) (lf 1062977067757174888) (lf 10134610055)) (node (lf 125906229469349) (lf 954870335869190202) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592287) (lf 7822284270745919422504) (lf 4362592287) (lf 4362592287)) (node (lf 138553297895628) (lf 855787292823371790) (lf 138553297895628) (lf 138553297895628))) (node (node (lf 42334217707533) (lf 3391835) (lf 42334217707533) (lf 42334217707533)) (node (lf 1053944578930204834) (lf 7527046280379342618640) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 15503777927) (lf 7600977398250670227520) (lf 15503777927) (lf 15503777927)) (node (lf 128108608430249) (lf 12617859114) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 97316510998665) (lf 954842291477438480) (lf 97316510998665) (lf 97316510998665)) (node (lf 4362477613) (lf 7379535382582227583000) (lf 4362477613) (lf 4362477613)) (node (lf 130305886822541) (lf 116012436914256) (lf 130305886822541) (lf 130305886822541)) (node (lf 7047094321) (lf 7231916400593078714404) (lf 7047094321) (lf 7047094321))) (node (node (lf 153933305790472) (lf 864777994370547742) (lf 153933305790472) (lf 153933305790472)) (node (lf 134702322458773) (lf 927853678659469340) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771141) (lf 114358605185036) (lf 134704738771141) (lf 134704738771141)) (node (lf 1711436586065690716) (lf 8707908131370195288106) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 79791760605864921497911300) (lf 3391797) (lf 1099005865044639848) (lf 79791760605864921497911300)) (node (lf 126455045701766) (lf 918844288233209928) (lf 126455045701766) (lf 126455045701766)) (node (lf 21475369008) (lf 9297996777246626889772) (lf 21475369008) (lf 21475369008)) (node (lf 1990891) (lf 828753600833699860) (lf 1990891) (lf 1990891))) (node (node (lf 918813498284261508) (lf 3342701) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11068532859376786243596) (lf 7600923328666862616592) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 114912455614601) (lf 950349690724188172) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943819) (lf 12349489202) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013707411) (lf 900827138058944536) (lf 12013707411) (lf 12013707411)) (node (lf 97318390276241) (lf 756691601501437980) (lf 97318390276241) (lf 97318390276241)) (node (lf 131405666967751) (lf 91268592222216) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389566565) (lf 1071960076413943844) (lf 8389566565) (lf 8389566565))) (node (node (lf 3959660571) (lf 864783491928686632) (lf 3959660571) (lf 3959660571)) (node (lf 105565532881064) (lf 6862963501421172195358) (lf 105565532881064) (lf 105565532881064)) (node (lf 2023641) (lf 828759097855049740) (lf 2023641) (lf 2023641)) (node (lf 2056383) (lf 936852088397889584) (lf 2056383) (lf 2056383)))))))
set_option maxRecDepth 524288 in
private def p36633 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x115c23c520ba41648928fbc1890eee1e048fb520b839e10149055227872610ba912c4712161488e0d685eea4431b5c3d9521f8b5e198290ec1252189486e84d8020a433064c10c52178d46099290ac5b10cc5484e306921188d642c2907c64b0cc9483644f88ed11d61992905cc3d070e0dac77752098346008242fc665037e23bc11288a310bd222648e8888a40f192c902c66524070774900c8e7108f24744235191a32208928ffc92d12561f7a8fbd1f7187d47f644b889f126e23b442a88eb044a187433251fb838211948fd51c9840a198c4718937037e119c8e451cba39621528fdc20523af475c11251f9808206c400b8104a37f17443e5877490bb21748df847aa3ef47c462051f58f9e11c440351f3824a16328f8c5cd0cb217ba8f7c5cd0bdd47b625785eaa3d716e42948564a3d33bf476c83451d91479e34e8732a3cb146c2b551e3819e059a8f0c36b08fd477e2e685eaa3bb23b447551db82fe0e828ecc1ff0431475e85d81dc8163075426c860e815f02bc00280b0a3ab0da423d51d3822208a28e8c73d0ec9473e0ca884d8b8e21328e6c7bd0fb9472e49b88e2a393215411251c78416047411848cd8b8e23328e2d0a5238711e48e0c8eb237f23b444f51bd8272085a8ddc20d216210c40e983a4a34b066c8d251b98f7a46de0e4839308ca104c447892d10ae08928dac36b08f546ce26a8516a36324b449551af91ca42928d6c8d111da24cc3ee51ab8e6e037438c8de2a353433485251a78726104a8d2c6512347171c8d0c5dd119f437485248cd8bba0774422c8cd125a2112426c5dd119e24744268218a33f1f7433290cda19a24aa8cec8ed10b9466e8678218a33324b4425519780d6053a8cac7af232723ac4768920a15b117c856919188f2215449b8896a31f073c858518d841608ca128c03704a1462e32c84af0bd91b2636486c70c1d019e12286c900cd462633f8683030a0e9a8c3c0410209212649088ed1091461634e86e4a3071a7c37251818d3a1cd28bfc247017e0c3c171517d82aa03f28bdc6fb017e0c4417151438d7e450a083c0c90c81040e0818007020d45e637d82dea2ef1a7435f82a50dc945be350916ea2eb1aac3ce51738fda202a8b8c12b00be183a8b7c5070dc545b606282e0a2d70ae41c651698c82426c2a68104a2cf09241e0876f074922ae47088aaa2cb1a7488d5163820a45862a785610c81457e26b8516a2bb05fc8adc041036145662a68640a2af1bc43904487890e0e328aac4d90041454e05b80eca2a319e433886e4a29f125c2eb84aaa29b092433b867f04fe00441d4514b8492003c00b827f0cf20ea2073c0b50276039a8a4c6110c1d09f602485e90371019e033827c8dff012437f51478dea1cca8a2c211041e00828a1c06104fd20a64938828a28324dc48b480d901a000a89fc20f0861203e4078002a27b1aa4399513b8e06190247ec91511f9132624e855f099144e624b86970bae12b289bc243008e0f6413551358c2217ba899c55d0a96190243ec92510f944c631d8568a25f1e340d08913902e244a896c0630c1d44ae24e84c8a253019c3075127892e12b43c688a91223240448851258486010c18e8262a247018413d512184ee09e4007867705c923fe3f687a29037206c47f511f8486012c3578268a23b1a4424b80310a7612b43c58720a2371ae437248f98cd6206c47c5119893e018c2c486c309c11bde37b86f90c81445e00b82d9074d44563f6879ca2271afc37251118df60b82435c49d00961abc2624841893a012c35784c6902f205c420456d924a21aa2b3c56d0c5e159a416c8e11059443e48a88a6a21b1dbc1d3510b8486012c3578266a21323f4431c91510c5441e34a803304a923d638280cb05c5209e41388a501da066c2564813902623d43355105818a1cee38082e08e6f1cdc337873aa20720c4880c93710a943fe35c90b682671a8437141318262003c09950fd8ede0f243d050fb87821002676cced0f0632aa750cf7b07663a8287cc2c7057e1a8c37150f78196190287ac76f0d3e1e6a879c0c50df60b92878c47d1236247444d50ef8dae1b645f948b9921622e2374c6d7181d1b9e374866d0dcd365e14582831b2d43b6294858c8a0f141c27c860ea1d71c043a550e98e060b82873d0e70ebe1d7482f50e79fe61d647fa50e5886a1f463e987d10d11438e85c82390a33082c01045138a3217f428946ff893a17a435584c88dfb1bfc37e8640a1c318540fa50df8c2a07da86ec8e521b724b446650d98416033286bc217119e247442650d58c96434e10b90d18cc6433e42590cd925a2392865c51d0a7d3aee75d82ab1de943266e682ab1ba5431e12182450589232630787fb0c81207640e88c8a18b135429485b70b19164626a8590a1871f243fc50c18e020b9285fc6790cfe1dcc85ec74b100d42ee42a8937108510be0ff841283f31c1432041ef83f218040f7442d885e18fc21650b983a6082411c425b84b61b8416050b78d3e1b8a85ac7230e521a22856c1fd215942ce392872b0d1142c61068232a15f0e4c1f843b987260ee2856c45f214542ae3a9874f20f542a60f881f3013e0ffa853c3fb03e942963228664a147072411250a18c8e16ac29f509f8b6a19a284ec6470b56198284dc0bd0182190284cc6830cde011c135509782fe0e9284ac23b04a1) (ReplayFast.packedGroup 6 0x8ec12948939146224a441c8a3110522ce47688b29023245440848d7924e235a407c927101d22f648588bc906b242c41a4869921621a22fcc91d0bf105e648e81789177247448d46f3925a1bca45ac92d1169225649688ba90ff24b443f4875925a21d2315c9370c55206649b8818911b24dc4464879926e21e241cc895107122b644a88ac91632384458482391c2208a41fc901107d19ae492866a89a72494269480d924a2032379c8fb0de519ae478866a91b323dc33548d791e619aa315c8dd0c5522d646f862a8bf323642fc48b391b617e2457c8d70bf1134e45784d2916322cc269483b9162134a41cc8b509a505e641d8178903320e40bc40039032000a408c8110005445634f9114a61f0f04986c76f2617060c1d251ed8c2219648f65309839e08ca2f5c65b0bd54b0630a92c0a3b709248ed5139806a44e28a1c245228545b6123916ca247091489150f3848e43ca87ec6ad21f94436124910ca60f1b1487550e9848e43a2860c247218109ae121826a84d3090c13444c1893a1302263c49d098d1dd62e88774830f174c0c3426584860992133c24304cd098e121826284ff091413f42dd848e0b7213dc24504f509e6122827884ef091413b45f38b9a17ca2f6c5cd0bd917c62e685f08a67128429944c3893a130a262c49d0989138624f84e085cb091c17242df848e0b7a171c24705c50b8612382e0874f09241d343a984920ea21d2c24907490e8612483a0874709241d150978492425a8dfc7a7237d45ee123917a91eb091c47a5305839a07c2981c03f014d4c0611192ff8c4e15d297ec4d50b76145a95cc5a125724a9a97dc71925f3147429e52f7838219860ef92010cc14bd62948568a5e7471c01052f183820fd22f5c5cd0f2617aa977c4d50c1d4bb61d98f6a90af223c42b52eb83e607dc0d29232a5d3146c067856891fb175c6a848a791fa229a973c65723b14b9649988bf91da22fa971c8d1126548d633288eb91d623b449092dc8f6348d43d852e1823a048401052dfa44a3002920c65724814b7636e87b2a5b7144c288869f0d7a1b9242ac855122d4b666008b3383fa2cca96bc60b0a2d4b563de922e909321243d952d3837e0892968c59f255d4b3e2d78764a42f090c90b52cd88b211ea965c18923dd4b263e387c50d114b1e2dc8562a58b18cc31f87f8916f247445b52c3a4020782429c8a310a54b060e780a103e14afe8c987b2a57b03746ef52bb86ce3fca8f2c7610ae61c248f251f389aa16ec8f952b9824a3212911c61324454ade0678542a56b03dc01045db8b8e176a959c89b2563247448d87b2a55f133427952578caa495a956c7671236247448352ab8fd2159a426c19b10994aa60cd8218a54f16a42d785a1190632048628c84a54b11e444d92a3923a246c93952a18eee17ba40ac00311c2205294fc64b03fa217a911c79724451cee123873aa53b06fc0ee45ef8b9a196c2f7529b8326077294cc2110a5a190294bc07503bd4a562e381890bb94a4e32592918cca4a3e47588ed12424a36939884aa5170ffc0f752898c2a02840b8816f0176041402280410a224a1e30581f0a4f749ec48f48d191da234241bc8a3106d230649b88c0a50b00e407e5111848e4442941c6290c360862940c5c703361e2432885dca3db17348f6518b8b9a462a93fc04501f949f6450847ea4f71d94484c90b121149e647588ed113e11fa93bd20f24eb23ac476892124e517ae25a85eaa4e71b643d951358b9a196c3cb9134a4e311c48c7526f84de3e4a936c88511c5488e2e6865b244549ae0e7823103ee07cc08e81a3246549a613783f4a4cf47dc907487b921621ea932c1c107e60a340ef5263832a08628c8c461232149362e692229257493449551a18cae171c0ca87812341498691a87aea483171c0ca9240a4bf06bc0d38020a4bb083411c525b8f0648ba90cc1ff2431496632d87f8a4af037410b52558a521902929c63d0ad5494685287892329493e0ee88490f5d48b6495892d24594936496891890a321444768932919b19440ca81bf1199492e3de87830fb949263738f1ea48f184c0f952458c6218cc21852438b8e49063c085dca39f195c3c091ce90bb2174112523fa41e30fe47588ed113e30fa91ec189043148ee06e821aa47323ac476889f08c211e28cdd19b241d48de05090dea46b436c48c52338126021c01052318f121eba917c649233d223e496888e910b24dc442522d92321eba915c393204945068a0888491ab24dc46a85f8a4171e9c3d48688a3ef470423e45ef8c2617ba882c7770f5d310e36b8f109143228c45048c79216231a620d0a10c4e086a61fc37b08fd2fae22e8b93a386483a425c84b17262faa61ec19503b92e4e5c98c3b83fa192c3328c3991c6215649b8855166711a485149f387f207ba4f8c7830f5d212e5c98b330c0217fc2fd89f113e6192c61e9211187607fc2378233046e463440486330c7a18fc10486651886201c47287bd125a212c495821904361f743ef8189019e1ddc3c087090e32310461f85f30c2215a425d8583004204842e14b339726482c3258b3318761994472892d109624ac0ff880918861ef43ef87dd04321c648fb4b3388de27c43e7820d2422484c8c78235037a47d45999207032630e421c91050865482e5c98c3d987a192c33288eb11da227c9058c3b2453)) (q (ReplayFast.packedGroup 6 0x502e0628020a81323e40368002a27b1bec89e5407a19e483aa02d10111c6483aa01c19703b950063bb88bb0f5d4ffe05f82e0a7fb128432053fb8d5a1e6a9fcc11b04454fde9f38664a7eb45e48c990a4a7e7191433153f1a39642929f7d39126714fb61b68111029d4fae294856aa7d3183411c51d388d2474a9f3c465040a238c88090a2a7cb1c1406582e0a7c708149f0c467044d4f7e35493dd808609aa9edc6df0dc21a2241cc839000522ae46c88ab09514f6637084b10a1d4f5e3e78430a637044c98d8576a7ab044c11153d391ce211c4718885038207740ef818900d60f94163839127a309b41f953cf840a119c96952f780ea4bda12ac255279b22b443353cb8e921d1c34453c98d4e13129e2c20b024e08c29dfc1fd04494dd63d885d8a5bf0fec0fb529380ae04ba459c8b3124132169ba822299071a7c85b89358cf21e72449c89312693206296856a98db4ebc600d0cf0cc91db63b6879c974f02ec07e4adb8f9e201a279cba70c96199447388bb220a2e9c325866511ce320427993bf03122e9c325866511ca466494980a515b6437c0e793af18012b6e40584f318da4efc5d39293014a196c91181890c961994472861323be4f1464185a90946239c45d8895233207943d986cd15b61c243e192df0ff12b6e2a2853d01ba147456d92fd19094b7e5d3864b089a4ebc96f53c789aa162a9e2cc6d174e192c33288e723da32066cb8c80a787471c47b53bf89e631b4405865b0c2647bc3bb93bf190216bc9d8c6d7220f4ec488353c1811a07440f853bf901631b432d84f30c2647bc3bb918b19064ef62d486472777465433147b58db21ed29dcc8e5266b46648d89334a76f47c49dac7770f554ece3128542a76322ec3d553af83fa08629d6c51d0c554eae2ff860d03e14ea630681f2a74f18f42b453a58d56131a9d1c4cd126d243632285a7094a24329d0c12300414e7e26386a70ad14e76030827ea7374dc43fc53998f9211043fc46ef8dde18aa643c7090ecd31b66438c6d19024e5e3229395a43e4e4e6cb88e6a723472c331538f813e07ba9c6c579027e1d929c5c5fd0c1607d28e8c109027e47442c9538991764d0a3d2c4cd0f494e1e357912aa70b3cd476882871d7943d61f090f507d54e0630681f6918f231c4745377839e07da9bac5f70ae94d862cc8936a5b31ec42ee4c6d89e618546438645174e4a4c052866511c6239488090db250231b41fd81f7039e4b6299cc465040a428a98dc62704454a9e26a85c0a357144425185da968f1bd439a484980ee1b5c424492da40224b2279d381190e2d1c9538adb174e16d449688e7117622dc42384f30cb64ddc9c08c8709e6196c5a38ba7254e2b6c2da892d11ca46643258611263646ac64180dd043d46ae5d392a715b616d48d54c8981ba4d82279cb47174e4a9c56d85b5125a239c42388b711764e046438c890cb24e1464080770dae13cc2fb937526714e165d391ab925a239c45d9381190e44148f64c8999124a9c56d8ba71906040c8d5538386da1d8a9c0cb47174e4a9c56d85b5125a4dfe473884726fb070461e537b894614fa9bcc6b90e954dde640807703b54dd63d5818909e14dce02284c4a6034b8c3ec4845908a1772278c7770be6128c98084f0a6e318ec2b5536f819e15aa9b6c543109f22f4427536b80ae02a29b4c0110361216e463885aa6cf4b2432053658ab6040294ac77725294d8e1b68764a4ff158c05d927ea6c319548cc8895042e189c29f535f808203f2930d2810f1249829aed0b526b714ac2b15359813a12dc28848af8b8e145c28984cb094622bc86d85d8909321249a35357802e06c29aac6790f354d4e062873aa60317dc0ef41db8dae13d427984a30bee076c3d5818926014d463848762a69f128c2b352cb8eee4b2a9a6c6fd0b0e14ca9a5c4d50b194d262968564a68f07040ef5345807e130a9a1c781222d4d063528732a62b14ac32052aba3da12bc95552b98c8a1e0485290dd0bb14a9e5a39315254e4ae40848c01037e2e9c99fc64b0cca07f4471910104454cf6322878926454cee13682c2921b176c86d88e50cc5207640e890ca673480c5a35315968e07045a38ba7262a202a99bc1d300414cd694187dca6671c643b153318e8a4792997c6ab09894cb6294858a8f4b1d142bc479f8f4a19c43cf532b8cc64ca64738847264f07040ee53258c8a1e04991c66321ba1772990c1d3030d4c7e37e874aa63b17cc43583eaa63706240c991ef0f2e31b298ac92d11ce211c61e81dd262a321a98cc81511b14c5e27288d4a62b196c0c481931b2e31b464087970c2247ba989c6572399211642281daa62302fc08253018eee17ca975c80d107945e63c087aea24f012c357826aa243464c33451178dae1ed2883c8e70cd142fe47186689b2f22ec91049378a3a15ca496c64b0cc5249e8ef91ef035e1312492c6a109812476266811b2601203e4078820923713542874915831247c2485c03b007e17b2480c05d0c1d23ee3bb81890be1209e24b882691ef184c975484d8ca22132479c697224d23c63b890be91db19148d142518d360942470c2472241237e123917891bb0a246cb48db8032445a451c23b220d0e6e120839a85af08fc16b44a9892e12a2255c497095512b624b84ac849f08ec1274255847609522eec5c70bb917662e385d884a7) (q (ReplayFast.packedGroup 6 0x8cc31f8807289e1ae437194bd8cde1d2aa58c46f046618fc31985f30bda17fc30890ff100d4b8623782330c7e08dc0908ced024a18f431992110706000c1fe83f70c4650c404a85f904060b0c0ab804704b217b430888090b7e4b842b55431a91a1c440d8849d133e17cc99dc777294533b613f87a90d8a201a311c2431462266c231920f2676239a2fcc3830006025424cc4bb008a12dc2df817084070254161804302e1080601392d30452188c0fe8203040201442fc81a109324baa42cc5950cd10896249848900060fdc0e48225224250c442c880919da184412094b10cca238c47288e7110a225445d8847047a1ebc3d981dd03be1ddc36a86cf0ebe1d6c0c4806b0be2128ca5e85450a7a033c0a286270936139411187790212059c57754bd96662ee2a58c6490c8e32da676c859224207242ea8a3d147632c4324866511c6239447388bb108e1ebc3d981dd03be1ddc3bf87790d9e0624035851f19da2edc32c81fd0be6088c084813f15d205bc2aa8166a86311a4779518b9176211ca5851218b5e448491042418c2247b48c58777031250c211ec23d04820fcaa5dc9090ec552e6a5c871b0e3231c2a5cccb70e3a31d2112c493091e12241fe83f708d207247798859267208945a781fb0c3a1994471888507e20e449eb485990b2440445d88e30f661d7c3345449a8922392a5bc6d100dd52d63248662a9670924123842d146152c63d792cb03b9519e352879ca84f477ca1391eea8a319642f95447a3de477c0bf9427809206c29c1c6310c6610ca970c6a90e661cdc33f90990cb2154c3ce85f29a974b243b64c3d8b8623642e0492da17224b411c90e30c7a13742c6492d8c1607542c6853100412366308918a91631be4299483b86723b5a40bc6770dc5205631982328faf010402285ec8e23523497085248beb059c04a8525a91a08dc11a81d50a31022604a80890041134e021944682eb24b461e410d8b625142001c10d1012519c1fb94b12966000a086d3f500072024a3383f7197a192433294b107ee519c0e08809197a292c523828111c6239447388e91176211c48492210f5e1ecc65787790efe1b3c0ef81dd004e147c65a810d0a36187c46a84cb00aa000c65c84d3107616dc2c5881f11ae1cf403f870b0b6a4e0a001c055004e292c52385230a4a23e43eb8002821b0fdca3394b1148e292c4048cbd0382238c47288e7117648843d787790efe1ecc3678847236232bc0ef81dd0a3e32d401391991182192414087110cd6236446b881f107a17d446a8055107601fc2d0810d23fe18a40ba87d783162ef20bac1a1102a034410d410d8fae1d3445a857702ea043440a45f587ee519c4048cbd0c4217d43ef871b0e9a1d643ad8c730ae60df465c85b71a951c461fb9467101232f48d886490f761c2c3ef451f804e46c444a86490e3216a4272853d0956229433587bb0fbd139630f851d0a3e235446c8055116101be2d386490cc2077401384e500de13ac46a861f0b9614fc29e871111b2205ca1354b38382505c5df54b187ee2024a3383fd16b24fd45ad54afa43e16a42da85a116a62d5454e921d16ad52b631d8562a95711ac1068430a953083411a54a78c02182c28a54a58b7a144a9f8d3f12145528e3d794a1a326483aa4fc4dd02461632a4ecc110b32304a99dc1c1108e22240ef83f500d64ceaa4dc3f50d9a4ceaa4cc6ab0a29519e9289466a92f19fc3d048398d6a20e2a4acf011ce60eb475b54679012519ca49c783292319248cad1950cc9519ea338be8a91f123c780548d8412074c119548b8f1623b2a44d3cd09514c861049320a37308148dc548788ca0724a32820511164674115548583a64842a41c7af12561f82a40c1bf2825504606c9410a8cf519c1fe83f7091e5204404879f285a3c92a40c1931ce50ee6940819b077151fe472920ea8fb0824320547b8b061702a3cc1c1240d51de01c80fea8eb1664a39c51d0aed51c63bb924ea8d35194a349338a8df04441b6814ca66f075499b48b391661ecaa36c7190f7a1f7aa35c077268d51960e49464a8d34674445546787fa0fdc0da546588ca42baa31c649285146b63278781235a1772a30c7cd100d3efe1c98fbe90c7218c415545f8e3e1f7aa17c32321e60cb21dcd42f07713efe23182cd1f7d50a63c19428a8b35164a30945f1f65518617482f51bf5517e1778e00a8b33d74a2c8f50a8bb0ba417b8fd2a8b70bc4801545985d637baa2bc6790f415156356826aa3af06fc8eb5453809244aaa28c0770cc1513e28684fd0c1d513635e86bb0c1d512e32285dca89322542a15439a8723c92a23c6a9063e09aaa22c1c1215d480e901909ca887122478c54418f1219348d1543f8f122bbaa1ed1dd0cc543a621890e9085950ee00382e0a8733c041d78eb6a86f0c44888543586fa0cb2a19c2db0d1150c60e0924e9107220c491542f91a22202a16c7890f062df2a15c601046550a6916924aa84f068406b8814a84b07fca11c657043550866dd8d77028a38c2a0fc5b50ccd507622f81c923fa11e2a0dc64b18d9474e0e491d2837746648d741b5837600240da54198b56037486a5417832a481aa0ac8c70af146f635f827e9197001c0544845837e07f40ca8651108a177446588d32202214c8de8222a827064c903541181ba0344254940f915a000aa06c04301f9) (ReplayFast.packedGroup 6 0x1c9c3445539817604b2a9bc0c5218154d60fe864b042d54ce3629122aa6303140308134a5771b6495d552f80524252a96c6fb060e45b2a95c02f212954a643584c5007e0b22a93c50510d554964568824aa471d142d08576aa431dbc1d254318072054ca18551f9eea0eb48154ceb8b5216842d78ceaaa3b1bd439850d9824e43629b3c65d26cd546e2cf8662aa3305f40618020aa2f2d9c8f68b68aa2b018467655138c26024c0d581f0aa2338047ae82fb2005543e16f82e5017e0cb2a86c03f0d42142c262550ba0b23fc43ad90569e833d04a84cefd0eb63cf2a83c30b00860412a82c6d71365540e36c826f1f4d54067b98db1050a3e9aa5dd4bb0cd153fe48488e8a97752ec47454fd8cb6197489554fb8db2318a7a2c6d9173536668908c629b231b5c6244d8f9b220a4414582951b1d36466c88293050e36626c8cf451b2153e635683d50f4153de00480fea9eb3f447bd82e9200153ce7bd8e1f05ea4002a78cd8d1da60a1475f54ef9ef20bbc70e54ed87d653ae0bf83a8a9a753aca698dfb05e237baa69c2f329a553ae7108f7d05de3f4aa74c15502c61632a73c005002206caa72c28705163d72a71c01b001a0412a70d06b1f9a0bcc70c54df8026005490554dd807a536e3548266a9b320dc47754d781ba05427d7c26f0db23ebaa6ac6ad04c9534e17d8f50a9a3010c13154cf8006100aa66c06f0805532e9c882229cff0ec473f4f8ba19e086a7abcf571f160bb47b254c98e020b7aa63c099011a00827a2c28d1e89531636c92bf0cc9530ea039218a96f0ab413154af802e06e27b3d09b0fae03f2748d02f1d220ecc7b3539d824a1d2a9acc6a904c9273e02081b8933b1954072821c843f1b149ce4215842a187410f49998f062d923b6c5b50b522a8a112c50f057a1442037c489044a0ff41fb806f164e52344b98971000620245ad86490eda147c31886330cb2238c473823504662d5446088bb02121804305860d03aa16a4910880716a61cf4a398b57024e160c9ac80208edb192428f88e511ce225445d87af24421ddc5a9861123da477c5aa84a30b521c6429e85450a3614745ab91f3153a0374589451fa95e198a101c18911b101be4e7849d00de089400185d507ee080c5c1899b133a2664557884903821db45db88e311ca239c3088241096e221445d884723162ee43d787b3268e0774319865b00e601b45df87790a3e0fcc1fa817708aa0684a468235046620f402f880d016600824e7c06f00060fdc4e78137109207043b68bb711ce184445d88470f5e23ec0ee49cf80de273aa58c6470cc5274e3f18640929711bc38846d18c8e16a4331406f800617541fb920f0406238c47288e7112a22ec42389d3128e252c0e094a30f66481c3bb868b031252c42f885f30c22196432d8ae915d62bbc368877900dd52c690788e704060fdc4e98003296218446cb8ae8a963080c1fb89d30382481c0c494a3241e239c45d87b30d161ddc423894b128e089456188e5112a238c00185d523e2462c57586330cb62bbc3bc94b715d212dc90788e7108e4d1c03588bb0f661b344a689490912523429282330c16075428b8021024e1702a11c129024e00824e9d20f11ce211c0e081df00ee481c0c488e52332089400183f729461ddc4e98809296217c4300942293a7528c90788e7108e07040ef8077240e062447288952332303c308824113a63042a58d4a30eee07049038189241e239c42381df00060fdca58860123e2530c06d80dd028a31c41be848f1de1530ea518777000607049038189296218048f7863323e2074c0ea83f7241e239c42381df00ee127445d87b30d9a01ac47288952332080c2448493046a17d4a5f8ddb1ba6531425b94c3004153163bb91f113a632aaa61c0c506623742a5fc045286152c61fb8003241e239c42381c103be01dc40494a30eee481c0c488e52332508c8f78633091208caa18c0bb01fd508e90886111962325c0ff9423028a123c97dc4931de1310605f80fe93a7037432587770be2128c620451f8d161adc28f49cf87ee080c557476da41e19943348aaf0c8e16c45dc8241176d17d612282430585080e0e082028933011c2f94203844a000c1fb82031706192ca51920f240e238c47288e70312225445d88470f664d1c03586e90c22462c34586cd0eee273c4e985d50cb2196c24c8c11182e17c43bc84a3296e303c97e8c13293a4bea24cc6110dd1080e1c1800307fa0fdc237948d09321804305860d03aa20242fa820325c250c404a8623058609fc676866d0eda47bc02491de8c47011c02585ec84071804305860d0bea0754237838300060fdc31886330cb2201c11a848f024a080c2fc8711049210c431145f98cf61a043a5420399da0e0c04a85f90406529c2df45f588de000c36685f50c6218cc3218807046a1ae4092874b0cde1a0c34086e30e224d642ca90bda57e198a2fac46f1012523400183fd07ee4b84a1885f50d3e12fc8ef45f580060034237880907060fdca5880490082477c2fa879d0eda049433c867f217952c640491ef0bda1e7425b86790dc54b8633a800b0d0e06c43ce91ee893311bc1c1800307fa0fdc119863325c21b3415e84992862266ca50d4a10f6512662378237024a12642378237024a08cc31985cd296201040b894bf0bfe1e9c8ef869f298320243ce54bf88de)))) (q (q (ReplayFast.packedGroup 6 0x5a1e28e95ccac07194cb0156858eee1ed2b41c7810fb95a063d48806acfb59f423c567f8f261cac3fc567d912e226c44288bb108e0fc43d783b103b916462dd859090b7166c08d92ac8457166c08d822b10b64ab2b3dc6750d0e1e72b3cc1710b06059ab3bc0432c1d24d633689348dbb1b7478856758ce61a143ce56738c6a164a26dc27f09b61b142c956378d9209ea755c66d2c6d3aa67478eab0eb63aa2b38c6750cfa1b8ab37c6730cf61b8ab36d44d0dc5450e15f9143059159ae33a867d0dc959a633a867d048a090c37182c0a70f012c9c3566785ca599633786770dc9598e1e99661808e09a2b2fc71d0ecd597626e8020acb7028c163565986c63beab2bc0472c31595612b83eaa9db53b41f156538db23c42b28c17f074d593ea269184ac9b09dc13c80650d91592e8338ff90eb6418ab24c75120b5591e06582e4ac8b13648a445458486091c19145418a8218642a2531d8f2e4c7285bc2c9057e1afc85b564388da1252a1ac2572869364636c8d90ac8305fc1df83a4ac7f05fc21850659fea41943ab9058ac7b1aa4134563b8df61cc2b1cc69f126a1b92b1bc6770e6158d637d82e4ac6713640488514ac6319bc33f879cac5f015c053562d911a104ab15c66f0cfe1e6ab14c6ad062a5592b13cff520be1d5483255f3858257cc16456258d4a1a9c2f956238ce219fc398562186da3bbab0fc4d90a2d58763c19194ac371664a5856198d5209aab0bc12302dd585605f8100a743047c9d0561385b210cab08d11f0a25583e3568268ac1b44048e9560b917622243d783f10eee0e441f2560989ba164ab03c1df09da3c3ab02c63d0b19580e3de945eac0319b413f52038382480aaffc12504694a9e28a92a70a2557f60848592abf7132428955f98d4e514aac3c4d52b0d57de2c7859309aa1712a8ec6a528c35474a308730abeb1f3c87b8432a63b47bc308931cabe7016c13f54978cde525aaf8c06f058d57be0ef87b300d61b3416355ed859a1052900d2010cc957ae48581f0abd30dac22c874508ee1d94484889ca66716b43a292ad103a4cca956c74528e50dde95687b286bf0ddc1af555d840a116c42e53b38c364eca46bc7150e1a235a85dc45b037e557485d81deabcf579c3c18781194d579e654878919d141ae8358fd3081640c2af2c2e30cde09aaaf1c49f0b9e183aaf0c71d0ec5577e323921eabbb173432d87c321354c1607780f50041421e30981a5260940e68c2869d2aa13a9681c8ea50762421aaedc2b30a060132aecc39d030d3ee62fd860703e13d5e7ab8fb905ee0ba47f04fb9a0420bc47dc4187839a061a9d4c5fb0c0e07ca803c5ff27513ff60e880689d173ff480385d71d154a1e2fe9286abaf136403455d5814256bcad155d38a2e1444ae8c6a12255573e30a81f103e602941ff4d0b9a16183aae6c5c70c9a22d27a2c9bf13820082042c6d71e89020e0d695ca8003020c0008084ab970fec9c755c987d60f843b783a8ab8f27ac4f78020ab8b074404781f0ab870294ae0c3fb03dd4d2e2dd934aab7f0dcc23b550b8f4e0e92a20c1972881439e873950aa8db194ca3651b7840a46da91dc65524754a6e0e0929aab231becac8558f87ee563aa2dc69f22354c8e322932283a7074c11853af85d2516a2e5c64b275d05e62e581789033172c40c44118d56104286cc53121b1541e05f9506a96f00f4a5b4251818a0b7211dc23b04a156f60e792108bd718442f555bb873e46faadcd21f0b5e23a44848766a29317348a445738b3e13342b9534d8c82031c9a6557daafa0faaadbc20d0f92197432055b5841a08c2ad9c1cf03ee471c91955b18b76565aad2c49d093e19ec33986112b4956aead58a2d0e3a2a2aad6d5ad149a1e0452855af8cf619cc37255ad8f121e0c549543da87a24caad5c7190e36287aad4c3f90929569e22a8494ab4b143c28880a30dc94c062de9596a11b127434286730c2617b48ef81ad0f39422e97187da9e971e049804da5814a568a6ced08b20261d448464d8f855a099a4bfc6d712fd274e24e84a10b9e196c4e991de91bb363c6d288dd1e960a3c6ce55a3893a127c30a8514ab43529c86f54efa9de3f3aacfc4250c815676acd8fc905ee3ec2acdc2e905e23fd2accd50f0649565e24e849f1f2b028430a85109ec337fc70a82ed1bf136966c78da51ec20a147ca55958c8a3e2c9f95593855e559aac8c3070e69563e12b837d059139be1c98f009cd739bc1d78e6aab1b0d8c7db558ba2825192ac4c43f04ae0f8aac3c11f0a621632980c64f26021772999c5ad266510462f484c6881f1044314840eab0b0dd4ac247db8fb6186c3f055858e361d8aac1c1c90445560633391cb044d55fe1f586a52afb0f843b7879a8993011435384c8aaf701ac0a85579878e10c2abbc2dd05be001cab555758492091c21a5437817e50daab9c15f07090d7e1af884aaae3002c082556f8d46099aab6c04329b555ae3378266aad302fc16e55678d4655960218266aac749e485255618d7e09e21cdc7690735557e50a8a132465557610292d2aab31a8caac555b905203aaaacc2b52aaf00f4133555580fe554e4118864aaa319dc39a554f8d7e4612aa6c6c504f1552e1de8430aa93018413b554780b609eaaa2c05b04ed550e1fb8494aa83138c2df553f8cde0b92a9ec137026154ee09b80fe8e4f) (ReplayFast.packedGroup 6 0x4dd62d08cd8a6bb185405083ff251648dc30581cd0a2212cc0dc48af8c2a2ed45e98789039219148d188af03121b349ba409987f6026296dd1650c9a507440586132ec6028498085bd23da12bc96d87770a224d7426a8a711356168432593baaec7507461d8bcca437181c0e8921a8c9b4484326571ba726198ab86d44d0dc9216e02485108c9b202c3269165283a216c04f80a119ae191cb86976290b7507442d8c3b179d31b632287892e35216e42d97510c9a191c2d4866311ce22eca0e8bb524622f4a42dd41d22ca31b4323880b2e1a5d9c0c4885b03fa199447188e522024664a9a80cf01ca13cc1bf81672ed30424ac1485ba2ca184c323941d0b52198c47188e7118222ec3d986cd25fa216abb3d16510165d9632d86132eb247bab86c6130cb6191cba193bd0cc61ddc47291ef23325d6c5e64c6da2ca19341ff81ef0312191ca0e8c6d0c8e5c32bb1cca118b6336cba187892ec3198c8c987b4ae0f5c1c471575f918e198a9c0c5ff2701193661d864d22ca202c911941d2ebe572c5e785a72962239c45d92dd17315d7e0c48bcf121a2f4a326cc3b0c995d760e681a303e15d6e0c485ca8c9b4594405941d2eae171c5e78bcd0c9a16a4a5888e311ca239c86d88bb0392235426587b30c2a028436697110a2a572c25181890bb55d663bb93bcaeaf488c5e9574d8ca25d3242ac1fd10aa4882b80c72f01f2112cb80575588ce4a7aba9c00b003a06c2b2ac44b2ca95d4632a974d8cca238c8808b32ae97511c8df5165987645928e4d393241d4596a0e91c9162e4594405974b17a6494485288e311ce22ec9109101176a06fc5e685bd279e2f04220974d17a2168478e574f81460dfc98e574da18a04242348228ae97202ca0e89af13564d74ba4d12117994d7632e85bd014647b4257878f0a261b7c9ae93daa88347bc2f9861110d54726405941d179e2c5c2d491c92e922f4ca0e86d111ce22eca208bb5101611049108bcd0b52238c4608f1d0b76216e42d8bd0ae931b4447381bf0cb6365c5e68611231547265e7864723922f02ba3c4bb0be55d162689318ae3b0ae4b8e57438b5e16a466b5741ace2431ab97c6a722554596a0e972f2e222e64203880b2e822f3c32e8f110dce16f478785a117a2135499685290e9245942b184b10dc95cbea0e8b9910165d04b978bd30c8a5312b97cbcf2e221e5c8f6972f17995d0632394c4ae7f0bc476f573d808e06e2b9dc695049d4ace23092b2a8cb4c140b35141a8ca4504910441180921042b9cc2fb1df548062d78668a3af475c94e861d24014b3e36b92ceae6f06248ec5735899a19a447188c126c14ace9598478ae67197407c872f2d995cc60238262ae5f16bcb96d2bf0cd157660d195d8adb30fecb6c572b82ce05c42dd8134823f574c08f90c4ae53062486a404d8c2a06ac0265727a47a47ba8acc65b0b9a1f243f6841f22b2477ab92d4ff0ec95c8e36c90f0ae430dfc0b7571f900a3c9ab5dc249048e10b298ec5bd2d7549663cb9258a473196c98e5191837e48e4332861d23215c76084816eae371b6496c571980d606240f74c3998725ae2b8bd49f22894dd694393750a215b6612b96d8ae2b1b64b89c7b3122e221493457118db22e62b87d08700415c362d48b992e1749d43315269839211a49345709808206cab83c8c110b55c163538732ae03095c1bf832c909f5c04b6b884f27655c0632b9700ae0723641eb91ecae031c7cb6b96ff90a21f7a876c5b921d95bf63bb85f0ad235a44471537b8a3a4deab7dc46510bd5be6a039424999316bc2d08cc8adef5bc449056dd8cea090c34396dcadeb1c6c84156f392665bc68ee96b8addf447c2b556ed8e123d8417982f91f615bae3a28356add316f42578564adcf24cc8ee921e90bf192442f56e587021252b71c3632b715b8602b8020adbf193c3c0892b8f5e24ac8e656dd8f360f9ab6dc0dd1bad576610795d8a73f4e7c2b256d9813e0dfc0fb82c9057e07448de4099813221760d481ee88bf117c0e4885cadaf1954072821aaad7010c05f830b2ad60b82b6ac0f102d1440e8818226ada7193c3c091ccada319cc01056cf8b6205423ccc799097217cab66c5290b7215a29bac4a326e95b2e5888257161d20763a2881cad93036c10d56c786e611fab62c71b0fb55b0e030812aad831b6478f53a38fae03fa026c4b712161f5c311804c8b2f165c9d156bf8312490e3279242a94b12bc05094a4ad7b12bc308915501161442878d0f10f5940760ae901cad7703e40b851e5899a4792b5cc6490cc95ade32493ba903b1d9440e8578ad6b0ae4373527da4fa248ab59c74b15b545d62f6917523dd5ac632987df0c4a14f2b57d1b128d921363c4884ca6db03749b6923a909b07f442656ad88aa11f2a7dc6d729f55aae36c86d718b55aa641b88d2ad4f0fecb2a56a584ae0cb2b51c7af1246228423c564583a25912b0ad69b0c8152661859614a717185405283fb04ae4e2cabe83eb21ea5262afec51b2bf9574e26a85bb2ba55a868aa8514a8bf194ca2f569f8f2a1e4434452b7864a0c8c38492b6ad3b43c43d7569b8f9e57d421996998e0a14ca2cec59d21955a5e1ad8166ad2b095c2025155893e4552b49c6d719415a4688093ce905320a441040df8b5a037cb47c71d0a85440e881814cad1b128c29e568b8dae0ddab44c69d0dc5)) (q (ReplayFast.packedGroup 6 0x593c46e46bf81421854288851502ae1b9435f8ffcaabf02844f954498e3251243335525a13a4eaea6c814ca73b5ecc75a535d8d1a13ac0009525095117e6b1e832904c516260e7846f101208cc31c85890bfe17e45288a4f2fa620240378c4f2c9a118c137849325df0d9c7c945f98bf2195c2c492ef26ba01bca6289f4a6bb195c80381890cca4bfe86792e6a5df16242ff81cf08de08cc319948d10124bbcbe99007001a42340dc52ef8f7a073c23782330c662024917878125de423452652ef8bf21624037846f0cae073c11981fb231a523433288e511ce466445d82190f6606246c893ab229a026c01045f98b1217fc0e7846f046620244cd899f177e5f4c324806f172a49cc49091dd0cc616d42d08aaf024a2eea2c4c1cf08de08cc31c88090b1217e45df8bbd0c921e045218bb70c2a4bbc5dd91938b424eea521c6d7243e28fe8c987aa8bf311bc0e782330c7e201c10f873d0c7a4634a4688090bf22944527864b147e239c47488bb121249cc627806f2fa6185465885af0dae1d941ad836306da31d4577955f26ba1c4251fc663243e16d42d08cb115de47cc65d4949917645e22fcc9490b1211bc0e782330c7e201c39e81fb021228fc52181250bf21c4401186570f7a4b543bc877f0f02292c5238cb92f12118c33188e3111a230420a84130af20b541698395099e5d12521c7bd15da1e049174a3f8cae16244048109026e4b5497f878111ca23bc2da94c5233220dc62692e700de06240f7836d232d2526bea8589839e11bc119863f100e18e4319918d291a202430995eb0c1e162488c86c322aa19d434186871336293c521879d273a16848f689492cc228fabead6df14915f4e0fb81f300ae00eca8c56d184865b4413457d1807a5f3e3518268af9b4e3c04f9137057d5f2e2e985cd037157ae30981ab2bd55f263b783a2af8f201477e56618ca60374868942487bf0f7cb3057c580a2009409c807eaa2350bc023963d04d20ca433788d3818a0b92429d2810336234c42982149bdf54446f757c388e20834b0ac7cf2c295f0610687cf23ea4d4c219557987b255e2bdfcced2a2a075411c524d8c264932bdec70305c53ef61668fbcaf77433498957b98b16163c26e812aaf6f0f54b0757b59eb63dcc1458f469cf739ec1d88f76aa235ed4a8882f51c415ed617d82f71c0137be7be8def2a215ece77782911e214bae38182de833b4bac0ce57b1839e437a48dc5b712354eb632393acaf5f05f40d857ad88ea047a5c9c4591725591e2d5979ca99b533420050bf8b46591c85f57a5839e08dab3ec009000e107418482e30cfe0e9a413c6930a76209aad9c4eb0951557677792d389223c22935d26b041256ca85dc1c12cf9116e22d820521764b4caae9101029642fab2fd33923965ae29fdd3fb07c94fc622a93f0a35746ac113564791824404b2f42298452238cbd255c58c925da2a67d4cf08014ab62cd92aca29b1854ae241d38412074a382c7052c8d452e211914b229a0b929c6c5a5271947460a091d09ecf17347b352e1803a4b82413c031104d557e04f955ea3775aec8dd5705ae0a1592bd5c52b0e0d5ea6324976eaf4b168c334531b8226168cbd2866708aa238c403910111821cf498d57a78b6219a2bd2c5a30cce08a447157a38c221452bd0c6db2b715e7e194963d064537be17c8deeaf3b4e448e9579b8d465e66023826aaf0f17a4bc34e57894212742b54dc39b86051472b57958ba617441d248439086211c88088e72f2958262949608a6eb16bc9ba57978b6a4bda8ced1dd233a5e56332861d25a55e1e9a0856aa5ff5ae4bc34229918244040898229044e17dc97f5793814a5e32bc8d1c10cd15d5e1fd9756af1f16ecac3549980865262bc6c615294e07d2bc5c64924952dc62e688d90c8214a45b857898b4232e2066c52d01994ff62e793fcaabb06fcaae5787a14a19a42da8b0aa7f74fec1f0557b819e55eabc2c5af0b6a2beabc1c6c30e955e0636b8760aeff15ac2b385290b855df633986850f415dee2e887a0aef32c0c9118b00aeef023c87057758b7214a42c757738e5e1fe2bb8d49f00415dbe86687deaedb20fc45445d98c8a1762bb5c5d30ba20ea2bb4c7bd2ecf1c6c3ef5757814a4382b8ec6110a1d321646091010c5218946425711897617b2a38c8d923da0624a3856d5a3da2dd2b2fc113263558361ba965ea7c301acac753518a5216dc99885690e7a4d429ecc1110e8a4c6e98d85f70af14d7612c82be9167081445953318a5216dc9e352dbac1a238a8d5c61d0cc522ce08893e08f631e243d89280823f448408f48af899a4cc2326c6d72b71088e3258c012a69047e08f864d2ec616f48b280a125b65074457935d03fa192c33288e311ca44048cc975b0c2a0284ae7938f250e06f428b971d0445047e08f81fd22ca5d8c050864d0b7a192c33288e311ca44048cc88b3031254d4067976902d122ce05086152eba16f498095cb2b8a07c494381bd0a2e1444111966b09660424b6a8020823f4594bb180a10c2a5d74405864d0b7a4c0496d941d2eae26ac32281c9023e06240d488b307f648dc303860b03a2145c9ec80210dbe14b40789367018605a2459c5c717325c4493988b31232132c86d91aa823f26ac05086152eba16f498095cb2b8a4a1c5cc851124e612cc490802123ba047c9f985a117a1) (q (ReplayFast.packedGroup 6 0x7440908230809b028430a8659095e23642de804d0a2206948aa80f126911206240840094130bc48ab491382ee175c3b4819f12261e32256c19f2eda12b2502c3cb212d274e29785929393004400b812e9193001400881b922991fd61d091db030607c23f0c3230a6758d419644fd82fa084a212ceab230908ae11580a10c2a109400190df03de073427e80f52db206e227ec42501420e04115800321be07440e697b103de1854b6c972b000e06e2212c0a107024c7411584252baa13f40e881cd260a1afc0e781bd101214ca35fc6450c8e192c5f04533870205c42ca866311ce22ec29986bf0f8b49cc5fd46bf82e2165433188e7117649cc33188e523622fe460f87810fc114ce1c0816702124cfc47388bb0a66239c45d927322f22e7a299d273174113f605083810c2a48dc0f884fd01ea011c299848f065914ce91b848f014218540f884fd000a011c1c080f5000e0c8c37d80a12e5656f417244fd8f8a13f435f866f01420e0498e86150456574c0f88189246e0fe4aea84250372005c2e9817d13a614cc1c0931d0fea1f5432f86410f6e1f3c8d68bbd171e46e45e447f59012512495147c5814208ac21295d5246e18540f883f90d7e19bc27e81b913a60e0498e95d3002e19b4008827b03121fd446e911f1012144c2ca89c90f891fd60508381263a08ac91b86bf09fa1854ae9866f07f207c40dc80170a661094aea89d302fa174c0c488c9223e2024289865f0b2a19043fa87b7019e059c0848a05183e2822502c64b03fa199c47191012b0523260508381263a08ac91b86bf09fa1854ae9866f07f207c40dc80170a661094aea89d317ee00440be85d31012197c3cf86b1140a13dc4644c1f97f61c645fa4bf78cda0fe430a81f10372004413d817d0ba6192c0c487090e565cbcb1e97450cbe144c32085950f6e5abc504cbfb1e962fe24e9c17d07025214388823113a61204a8881572bf5274e0be80170702521438882310902544417281572c220c9227ed23707f2028430a81f10d7e19bc1c0931d0456574caea84250372004400b853313a613f4502c16f129604d24e9c61503e205f440489d293eb191c85e49d38ba6197c46446bfa46e0fe4050861503e208ac1c0931d28a61afc26b8515289a174c0dc46bfa46e0fe40508381263a18540f8822b2ba606e400880170d7e1124240948d13a51e2e3c583b893a702841c0931d045648dc30a81f128a6062437285130b2a1fd44e4c0cf2e551fd61fc87f48d7f48dc1fc80a107024c7430a81f10456514c0dc80170ba605f40bf86bf2ba6033c0508381263a18540f8822b28a6062491b83f90dca144c2ca8157046220243fad2a30f8b192ca9a92748d7f09a40508381263a185411595d32baa1094196979f0dca1bec28a85330d121cc430487c50eea1fd43204425845602841c0931d0c2a19d433e800b003a109489586bf07f227240dc81f09393028437294a68d7f028437295a0884b090c12283fd057d08ae11586830486091433e8675049202841c0931d0c2a109496095bd2f6206b41fe86e525fa2374504874b13ea28144fb864728520e4c3a28a13089240ca212c22b0486091433e8675049202841c0931d0c2a10941fc83fd0dca4bf446e8a0913ea28142cd864727761ddc3c18a13089250e2212c243048a19f433a861521be07bc15f860b03121b9428b88dd0b2a2724bd98990845702848438381263a185435f80150cf6006c34095972b465754ad885950d9a0ff486f81ef2f624e040de8189084a4234bc4863111865cac3a580cf100e1154a9a89a7040a08aa461d6b713dd109624e801b0892196c24a91df08aa274c3f481fb0426109419480cf21aa08ae4c689b7045626ea35fc0a1210e17341c0931d0c2a230c07a80ef260a45548a681d1035a48dc1fe963917ee11242f5865b0d7e1bfc3e3964d03a248dc1fe80a10b9a1854aeb81572c9e145a3e3c3250ff2430c3e382e497ef02841c0908711864c140e8923707fa45340d68189019e4c745fb8c1f2a6a4a8aa4ec6cd2179307e050908711864c1430a80f501de45540e8923707fa165428b8511096a307aa24cbe30b322f9a60fc5cd2e192fde0508381210e230c98296170c2a45340d680f501de45540e8923707fa033c2e6931d299651242ca816f0a2e144403086cd0dfe5274bb086490f061eb448c91b124962fdc2cc8bf52fb230725fbcbf7183e5f66137843b1f595d8661a859918655126050961728915ade32490bcac2f16ecb0b5449a4ea191c325864917c549d693a8c1117ea5adc6195275a4ea512428e8c1317ee5ade3c19760a4eb49d45fd55358c964344a9a54cb824259347fe48c38142421c1c0931d0c2a059c40488c307f20ff4a65848f2d6d5f5e5f68bfb28c62fbab5bd79f018a4554b1c832d0df61cc425a8eab230a1452b1cd11f04d21a8c28a52a3a5462f8c5d09275a4ea52c2951c6492d6e198c3c188e725462e52a65c0a10c2a12dca8981ab0be258e4a53548783fa192ca6548c3901202841c081710b7616540b38109263a437c0f797b1037a06240d6978911865ecca438bcb2faa2ecaa43c205290e118c5dc822b17755ece32596afa1a2172a461c8c32fae30d2461d7d52f66304460596af11855f5e5c88c330c965d7c95657d58f065adabd9cc11255a304aac0c1fd2b015e2621d9642ae8b) (ReplayFast.packedGroup 6 0x14ec77385d71db6604c146827b1d8d604e62591ed1899453e01a914eb0233b74c028eaf00960b9c357826b079a3b7abfed8051d5e6084bfe9821300a3abc38482e730223b9c570956730256046c028eaf05ce6044023826307a63b72c08d8151b02601475782e722163b8c27587091cda608cbfc8dd10a76605c004981129aa099477686710bae609476dc3b1074a3b6ac12ccaf1956196424c58238086098cc088edeb0436014757870905ce5fa4bf380431dbe605cc028eaf1db2607476e581f8d464f72c0ec2b330331d6c7735815b00a3abc38482e7007a6054bf48ed92fce3b7cc0c829d1d8e0ce4717981b82a62e9ac0cc2e7007a605ec088262b02b601475782e7007a1c24a5b82ad1ed2604ebfc9811879a3b727b4c15f1ed10e1615b8384b01f003c07e4f699ed203f2c02c24b300a601ac06c491071d601617b82f11db21c24b9f848d05ce6014c05c2b9070d601638498050e120bdc1788ed92e7e123417d8dd105ce1d64772980982c60e2a1cdc177073545f605d917cb00f3ad41788edcaff70b9ca6a86ad27ba601cbf482ab2ff5601ebf382ab1bad5fe6bfc8dd8b00b3b9c1788f3aae7f5cfc7904d8f807a363ac01c03f2791600676f82ef1d6d1e8e33f87a2afff0f541559358affb0aac76e57fb9e260bcc76e57f99e420bcc76f57f785d63b7abfac2e70e6d5fce1e68eeeafe30f6c3ce57ef85ce040abf6c4e301515fae1ed9454a25f05dc3b483b1225d23ce2eb80350ed20ec447957e9afd20be41798ed8afd33ba41758efaafcf374c6f182ed1ba15f9644d91e090a32144973518b8382462a7c5c64b03fe036c7c58666a79b1a6c25593cd0475502603994088933012c24c57e39de6124478c57e1a66e183abefc383013e059ab74c015003604ba6b5c7510eb635aa1b0c3612dd1499e1b49266afbb06542ed57db8f0223b2972d2e50fbd517eb6b862928bd587632b961cafb3083432057b38f1e1f2484b84308b3b00e4054800f01fd13c632a80dd0b390786278818903c15ec632d8640af4b06240678222af3f10b4219820f2a415e0e9d58666aedb1f5440542c184ae0b02b74c0db02a102c60588020ad9f01dcb67485790ae5abab5ed7610c7a18cc2de88d92dd201340be97af01e25af492f57618c7a18cc2de84b301ee15929cdc65d0e5e4e6ab86cf6d1f460a0c7f754bf8aaa52fab6cc6a32e190f7e35683deab671a34ad95681841a1f3c2388432ac7309e4aa696809133195c3de81ff08ae48a444b8899111a466420a82f3043558ae1fd9613814a437a961d2c30cc951762e091ed0b854aa60098019025d444e9549112a87f09241238436a80b17441d353af8a7a1d3427753418dce0ae415d81eea5db073c118481d822a20721afc35f09e60dbc1ba8ad0a227444c60b52e3818e04ba954c7830f1230da90dcdd30272360a03ec8ad104a01f2889c781182942ae401860e9e9b0bcc7a65089ac564d027c3cf870d6913fe27f805d09c1420630786fd2f0541f60e6921a9f0f1e04a1f4f7d9efa42ac83a874d20ed3df683c907d0eb242027a8cf5128ba4ebc7d94f519eba3df41768f509f0b1e049898e95a5c6490a585c20b04612c06081865d2135095601b825509512bb65768e9495ef3dac1d7902295db4bb48234ae1855e485a160c37d2b1e0b0402d8cec8137023c04d8021228a584a56ac6e104be0b12565c65125512aee1559112954b10741d3495f92be3e1c3498f8492bf1a6c34a908892bb195cbb346b5ac722c0457b86b52b7a2b2c61d8aba8d6b1ad455281c1240e2aea35ad639160220245858abb0cae2a940c9920f11ce22ec42386b515aa2b8235acaa51576483c47388bb0f66070442381df11ca46c48cc88e329461de43bf8657031606444ae895f2ece195c31486210f76086c46a80d50d6a015498c4ad58382077c03587b30d9a58e45808aed2b1e531456a4af795ee58e4580880916161924a028ae12de65da2a02d6391602202458596b92c722c04b6c844511ce22eca02837d2ec1501647388bb280a58e4580849500065d869398ad4ae8b0d6c2228494ac072234b575405ac722c042378acb08aa2aec0e49405277d169e2d39603219b4334a5856fb840a5beab78c19323355b6657b8aed2c722c04404946316155ade0ff95ecad5f1ef4af6442f8f7a10bab27c48f090a12447f75639ac7256c433256398c962aea906d20d08f55896989818907221ddc1f35315a62a1a22ad1d5a31245584619483d9064d57eebd297d30465574e91496f1113d56c647795a391424782acbc1d1011e437a23cd79108f14fa69f48806ab07477490750a78c0e17ec853551181e603ec01053ad8b3252c49d688e29157125c4555373ac4a17cc8f7855f0c224dcaa65c6a1098d14de29b84e90951513e28184c08e6b0b9c39a544da89e1b9aa24c48d070d3b161d683b11d89102e78c840b1dbd50a61738386a2270c4c1e6826485af1bc416b50358d46444a41dd0351dfa20ec7205035a06a0cfc1a88ec8a06b38c419d8e2c9f0303f405e82309ed3003c00380aa9d473adc77882831d993a4e7498e7d1f020ec47b44e93a06a3a4c1d78ea2a06b0ecc1d69034a547003c00380a6a4eb00d425646998ed61dc41f4419f82ee067a019c699076600cc12951578c2a4554010808f0a213d2e10482309d5739c48ed8efe97ef))))) (q (q (q (ReplayFast.packedGroup 6 0x324c1208611191e191c84e85ab2406238c47290bd0cc24eec0c4889500e601b43bb85f109462ec406e84f1031614fc30f8521107223523fac6d3169a0704a0b8bb08da71fd46048edb09e6073c47586d315c628b451490a511ce23a445d890908de4c2411b863f246231d41fc97d30bfe18544038c8b0b6a1cf436b936299231c249b748eb8da62b8c7378c0911d635dc64748eb9cde302464988eb19162ec40fe864b11b206940d581890cb212bc3698ae3145a28a477386672a6a238c06791011e1a16dc6488f6983924f52773c6d30b6a2b8a737cc9311d6322c5d88ee72b7a31fc7b48c8f11b206b48ed8c7508a239ba7b4c1ff0da62b8c6c0cd8121393c369a491569ddb037484e90cf04293b9e2798edb8da62b8c91f8bb091d71b4c57197a711ca46643698ae317621fd460488eb10963b6c91f84f29db7073c32586132b7a0ff463f973703e53abe0d685f08feb1b4c76d8ae28da72ec43698c0903921fd46458eaf09e6483c99f88e7021222ec96e884b07fa4e3cbd297de8feb1b4c6048eaf09e607243fa81891762528499f82230db2042406797df10953b8e3c488ec8feb028475784f303de0ff4425927717611b4e75784f3145a28a40e795bd18fe11bc4a580931dc6322c30a92c1246e06a41fe848d0fea1b4c4254ee3839e3abc279846f046e04946488bb10c9628b4514894b2a26324c08493090c7e167c266951b11c6239446090db0af24a0439e8c75100e0fe40d490069d5f3abc5d84edb97623b260e48eba9d87302461d8bb09d77044499f4eaf88ea047c6049271241e23bc450922918fd3ab6a098bb09cdb0374a374e3188e252a26f2c781290537863c194829bbb188ca2a4dd1ad52535a454c1fd022222a26e7c5d328f936ee07b94ca9b03433c91d41f983f210da502c76f140935fe1ed94d4910f21fc44343b98f120ee26bbc6472c8d244e3d383a292230e0cb2d48a986da03748814899802a007c0eb95e291133e9c1488f8e90fb0624aaf483f8b7a15a2419cf911ca60d0c7d9476984de118c7d446d398ea0eee13783ba8a6f070494b44ad83d60794307448d84f2552413b867b000a14921ddc39308c63e721ccc41907760e8a1c2c22d01865ee409842a3808a45a20d0c1a10546601a0d0c2a303423c341518d8105da3bbc17382f307323c3c1c28dd687330b9c88582af0eb23c421c2c16307090a8e0d08d8105e60bb4c0282e705463adc78d8ef10556442a151c2a307323774864910a87330f349ee91250d5e3aea151ceb1054637321c2c55502050a8e151848d07150a8e0aa8e2b06863ab415094488343360417982ed300a0b9c0d082a3070a0e641e684ad1ba6607c77c44ad879a0aac57091251bc10e667588ebf091a602a1c2c385300d01f6028802b0d2613a429b814100f902e611f80b900a220321c2c2a3070a3c42167c5d70d260b3a1c2cd8105e60bb46eb82e72ace0abc77742cf82ee244c38f84ac854706846c082f305da601417382a309d6139c1cc82cf079a0e148928263007a35c21c2c2ab0562360a167ceb11b9a35f424682cf0709120e30991de873360146c083990546068427384eb05e6373417382ed1d620b3c41f4399854613ac2718d8105e60bb41738d851dde375c156803d1ed10b3e0af81631b150a8e0d08d8105e60bb4c0282a3059e3ac46e997f322490b3e15181a11b020e6417982e70906010c892826707b20f0c1e6866d301a0b3c3498497047e057c0aa81631c660d0c765827b009e36147878e711dfe00ac29b8177281d120e3698ddb09060e1a369c34106920d1c6e78de52a6636ea1cdced1068638ea1cccd81300a0a8c1798dcd07323ab41cd81631d7a1d3caa68ec287370b9c0d082a330190e666c082f30de20bb411f98050d6e0e6c3698d7d051a0d0c167834107311b4ec028d8105e637340af82f31b9a00e41738832873760146c082f31b9a0b9c011802b10f90a8e6c082f3300a0b9c369802300561da4151839b1b9a21f66be815f10672e9c1a18e2a87371da415182f305da0ab41a1839a8ed30bcc1768eb11b060a743b483431d911b4e6c082ed300a1b4c35b88890da61adc41946d39b020bb4c0286d311121b4c419c833300a21f40d08d8105e60b9c6e68e2b02aa20fa43ec1a11b020bb4c0283430d260b9c38e84a9115a209443e88899d623b2414d8eee90fb0a04151805100fe04dc41fc491071520ce15582991d950a8e1518d7f053235f2151c2a3055a3ab23b4c2e71d62374c718803d30351b4e14081a11b020bcc37882ed047e601417382cf06860d141a0839907361b4c1568dcd1d72057c241838a8da75f1c779439b85ce35f46c18d711aee010c8be439980a61a4c24b87590e3a56cc45588a5115a2034412808100fe07041cc814d07e2222441941a19b020bb4c028eb71de206841558f0883431c24c028eb72ff2010c6c082ed1de21a4c378823f05ce098cab3962907563c7c7928dd11ce63c241de8f010342138c8a788a510fa0b341cd41a18ed205dc78480350bae1a4c24b82e7092639b48a788a5115221f4335883f12220e6c36981a10f1a226462d4e6d89d655cc6c34dd185ce010c13183d31e11360676f8edd30223b8cbfe98051d5e1c2417383cd2ff63604155981d1db1360677683cd04c6449413280050012011c01e8dd10cda19c43518e6d1b02) (ReplayFast.packedGroup 6 0x34a43088a152d0a17c24f2c37d09291b4e32585a10cc623948cc81ff0da626244f282189507168433188e7116e59bc54286d7246a4b449f08a1493cb4c5c8908a848da719640ff87bd26dd12969a4864b0b4e05d42d0866311ce22ec4719101094a14d452286d3267249cc4f289e7039e36a24f3ca152dbe2842369c5a702ea16849a484a50da62914b3785c31e6a1b5c54296df15051b4e3428673148a1e6c980966f0da6280c79f95ad07f23c42369c67b002a0ff404f838304fe0b1a252d3490b4e05d436984a52692192c2d385a10cc623948d8919915191b4e9a486d30c96169c0ba85a10cc623948d8919913ce2a362e0938d275d279e30986730d021cc47909391045656aa369d3490c96169c0ba85a10cc623948cc81ff093a1a143398a8d1e7208640c484a50c264e442f8955f0f39129632585a10cc6239424e84a513ce4ff2252c64b0b42198c472919903fe2a2c54984a52dae2a1411586d29e732914980966f0d0a19cc3cd864b0b42198c47388b711ca46c48cc81ff04323ce4bb493130da61114ad64f39950a2a4c26686d709de175c79f4a8da692192c2d381750b42198c472919903fe3ce42e08a45043206245468f8b0da61114ad692d515260ee45284f398c96198c47291b1233207fc9c693af148a1a14339879b093a1a0410d80cf0ace1ccc22295ad1e714ebe0ff93af211a4ee491d8a8b27fb5b7c54453b992c251b44ac53af8cbe184c9c8c64b03fe127410c81890be21ddc96a8a4315094e3630a849d093e143c28880a52b5d4dbe9078c9111c921460c4877710a14d2640481749923195c24e84a1233246c410d8c910fbd4c5e0c4819511b22a4a96bc64b11ca466490c91b108121274340801b151629043de92d52dbe509497387770fbe2a2406781890be21c243088a7f246a281c0378d2905c65bb450f4d29888a5a924f3d1b12332192c0ff87bd284a4eb43ef853b1a51231e308865b093a003400f88c70bd927964f289ef148a5b7c4f346d38da65b7c5124e2d9c5a38be71783451c814abe237930894071b5c36c8a02a48f044c2758956a47f26143c08988a40b0accb3152038e8a39020bac1750b4e168422b84789f3f1b344fa4f77839e48da748c4572d3939ee3668da490a3214498948c79926477a2cbc6d1118e165a252c5a127e6239c45b88e5112a1914266851d094a4ebcb9a4c938f2e06c2547c75b08ed2a3624e896125aa5b7c3bb94510d6929ce22c95ec948b19648464a018c26196c2f6417582ea28042d385a1148a5c2a0bac5a702ea25f42d08a8d14e52a060ca8f8482eb05d42d385a114e7291485e417594e625542d3849d093e1b3436b8a6b014614542d0861114f607040ba89ae94e7169c2d289af14e625f45408a8d8d9a1b5c6d28a6a9503192c85e4a73935e169c2d2864b0cc6239c42388bb026e127424f94a328d64df43d9877714d629ec366945d2e39296e2d286d7099a324a522c64b135d28867bb8e91075e39ea505d391277d26ee3e4895a8b4f169c5398beb1375260e30985ec92b708349fe45a7951e296c47388471176169c24e8a21151a1ebc3bb8783148a10e475789831f3e1844540884925ba1ecc4ad8a0b0d9a01bc1c193d29f3f127475789830be22a1e0c4932694b7483c4dd4a2193762526907894911cd169e54789bb0c963e7c5228a5b093a1ef4b5c92d52dbe23943bb8a8d233246c497394250fbe062406787090be217cc308865915022a1c91a85a714162884817c44528692a3e4048a8e9d5f184c7574f9f94b63e7c54686850ce60eaca60902ea33707fc325919aa05f0eac24e800d003e40bc32d91df0be6184c0d8502fa8c62a3a7cfc01f0d0a0eac1d38a5b0cf600542ea87892efa0e4c8178003141609ec1378f9e9eef3a4474f83ad1eed45a633d801522d10ad615a97d0a37b5cfc75b5169870609ea8a7c7e90e6137e607b809702e137b66f68df905e238526bfc3131afd432632d91dea00f10f421d87369f3b0394aca4f9b808e0f641314f0da1be185496b4ee781465c8276dd20f03264ee2761c30907861074af24ead8602363a737c2b12f6d36a61fe96129ae316d47c54c93a71a4aba647c13b1ae1322e0e0920498ff0fe463ac1ad248d30260f491db1b523f941448f9a9763547c74e4887910e0ed2571c67f074928b6571884b04de11bc2468ecf109611bc571848d04de28b47654a2b8db228aa516c463109611bc247880900da28b4a548ba50cae5312516c80900da049451692132f812b8e237884b048609145d88a190ed212445714bb1848e09241068b4d8f9e10da571c4630ed2123cb864a2d974a31ec36c86571457168485e4a29901201b2513c2bf237a0b22475c3832a8522a632e92549073546c26694148feb08c431e91f28c3f16b445445218c7a158a039c00704d501b676186d3169a01b463a81c11d5901b65d8806d145a28a42908711241e23bc450807309e648a42388c7e8a431b4c5a6852109e62ec40e0920f11c6239c47788851176211c45081df00d6117423e835b06ca212c3d9825d293514862908bb1241e238c0d7864b241e239c45d88470c3e322c30884b7267617c230fc6d3169a0eac91a861f109601bc691461f83821ecc98b93468a432ec43698b4d0382505c6494073945a28a44a5406d8da62d3457181c11456289c4248c8b0fea)) (q (ReplayFast.packedGroup 6 0x3cfa44cc68109e210e4006801f03661a14339879b00060fac12b873310762624b7a896e9077233454444f1ab5a13c45038a93149a192c76d44f1930a49844b9422984ae43d2054c0a72b5e000c23086850ce61e6c0ba80a92c8610e4ad68f16815356bc00192d2814f11840ba849d001a1284340849f003608a4054861115160eac21c80a72b5e01bcb21837d057603f428885c1187a517432c9786814f05d42308611151610e41d5849d001a1284340849f0036005428a850f014e170461e945d00de1964b21837d01fa5e1a054c4a50442005400d812d0b4e127400680a92cde170c2788d8b1e6a38ec9238f3089e316842d3422982ea289421c846d045223acad74229894a088424e849f0cf6005411486112b4a260428a8165014609ec44c8801107508a60ba8a2508da08a427885ff151925fe0c588108453169c252857504521ddc2ba8a3f241d08a6114897e944b05d42368461151617fc27845758b4e15d425289b7123b5c1cb0d457588c227140ba84a50b4e12842e7857512ca5ae40df88e32202247449f8a2527aa19640fd87cf0c8124762d385a108c212942ba82210b4e006c00a891d136616f409a811b1c7524764e296b911c623048808965037e24722bac461138a192425285a7001a1a1400f801b0ce60054522879b1e8a1e0451293011366167ca8d88e311ca23048d8811b136613342bc85750c4a1f64a82966f0ea2423c80e8e68944b11844e280150036007c0068f450f021a14339879b094a08842d3812d127e044c7214461901212942d3811f08c226bc4aa8a1f8226072499f4461901212941108681023e005400d812d0b4e19ec2308113143d118625285a708c224fa4bac0db0299256e3a290be92b31b641b78764845306fc08d933e82eb05d42d384a5045220244ac8975134e168453186490cc629044714959934e168453186490cc623948d888e3220225644a8895b023632124adc1fd14c6496c4ae8a33143a0fe42228381092a115485149598b42192433188e3118244049ec4229894a047c0ba8a55094a169c4a885a3045111862d0864b02361184ac048c3900608ca252c8c312b605d425295bd255e269c32586330b4e2024531908d14be1e048c944a582ea169c252895914ae20242cf8a630c925c6a4f1c1c111a92566235921309e31a0433d96b2894b278c2358a7f0eee1294908860112b22a34278495988d652a490886011302083433d867312b210e447586e49303127424f850f02b614524acc685003e2562252ca7f13c611ac1068685003e12942788959ab5a1f2421e8a5089e327343088a8a894b129453f87770b4e1274278861123da17c48ef81890c864cac2d1859912b113c62d385a113c6129453f800d003e006c00a84f11e8a24fc33488e7108e127425085cf0c8a1e044e292f7264e56dc4c985d70006170482944f193c6129490788e7108e13c49be86b489e3483c47388471176192c21c800d00364df497b87b3268e2844366806b0006563c51280fd01b6383a252ca7f13c6169c00684a10b9e007c00d893b0b4634a44c2878127e6262447295b7112a260407f81b312ca13c406e85d7094934a63bb849d0c2247b42f88965130206247764a7f93c629fc4e68611151610e4308846b041a1274340801f003652a4b748a8d1a5217b49c1924505c2459cb724d2988720f2c1eb96e521d12a3621c849d0d02006c2f891df2706491417083bf2dc92a2e24e800d003e06c4b3a85f094ff169c53f8a89a946270253fc6452325278e0ba89e31515281e0ca88ec93c705d44f1817514be1e044048a6293c725d424e8611134e483c47388bb108e23ea4adc8c302ea169c24e849f12b6278c4ba8a0714fe01ac544866511ce2a3452f86110a2a1b349584a8d92b605d44ba8a890cca239c423937d134d2a2e8ca8a898c96269a53fc9a7093a192c90792c311ce06240ca88bb14be1844b7e87ae940f295c36b859f2e59278e461895b02ea269c90788e711761ecc36686d913f236948908a56939b196c4dd48fb8f5e23ec993495b90161f3c4ad84a10b9e56dc32d89cd136e2a2490788e71176211c9be927324421ecc4c08a071cf629fa4e6c7cf08e20834340867b139a1d2c9f449cd8b4e586c47188c10b320424a39873d12cf47d43069224918726342d385a10d0205d44ec867b0c96198c47388bb108e2a2c405846d1186259c3a5849d093e2b6c2ff87b3268e4884366806b0a2a278a461ca8b0b4e168446186d713c61b3436c8da513992a2e40489e10b4e168432595b10cc52a168f091c10da12a0e05090e0845311841144a51874a10c2520d10113cd287e3a5920293cf06fc0fe93f8894b17046e4417582ea10242d384a50b4220244e286490cc6239447391b111765da4bc58997133e1114342927313260fdc12b910529d912960ba880909491b4e3259262894b129432585a702ea168433188e52362466433d86730da6287c3de97692f164c4c3c087df144a29343848445284a033ca1a86e52d82279a50fc64b03fe26249318a928da7169c0ba84a50c96168433188e523621a0433d86730da61cc452897692f1651b450f8a411302111496b838106fa1d2c2e086e51ef9294633986810da61cc432585a10cc6239c45d88e5233207fc24e8989151648645288219043648ecb6b8189019e258403683811506) (q (ReplayFast.packedGroup 6 0x46643e587c30c7618c496181890446033c8e48c97258606241158ae524ae32648f684af0f3a1a942b549e78f9e46dc033810d0c7e2d3c90788e511ce436c9208c9d13ce302c237942b0c62462a4f3c7cf236e04340338b4f241e239486d9241193a239c42387cb0f8618c43fe89e722ea062494e49e7837e4cfc084920f11c644043e7863b0bfa164c4f38c9a821b019c3e787b7021a496c5d9410d821a518c0334f0d8cc623948d8978a821b019c31f924f021a2c4c9578b830c92267c4cd87cb0f9a4cac0379333176e4f6c0528f0d0b2a4fba999d24f00ce18fc0868b13255e2e0c32493e7243d4cae5ca86d90c7e493c0868b13255e5c4c5c152639e825ae2927c10d00ce282c3e7863f17822ed458b87ff23724c245c3506da0a2123c836523f832e2f4a086c06714161f3c0868bc128c62ed2086c067236e1f3c5d996fb170607040ec810d0f961f0c31f863108de302411987770c0245d40c4924ea36f524c0334c098c7e18c4119948d0c02509a086c7c30f3e019c0868bbd0f025ae447388bb1e2e01bc3da8b94821b019c3e7946324a22f22033c7c3021a019c3e787cb07462f2c1c987ff08c63c0a565d4691721019e9318067039e18fc91f4067821a1f0c3e78acb1846282c616864b24c61ff43e5863107720e4c61b861300ce4b0a3fdc6a10d3e477a033c7c30f9e1f2c1d186370ff646dc1fe848f09260794beb860f00ce30228dbd02d204612447f187550eae42f2565d263021a501c3e587c30f9e1edc31881fd0b962b2c0c492c3236e3352931c10d24c64b5e90788e7108e4a6a931c10d0c96498c4728664a4c71f0c3e78b650f6e223c2319226843f192ca61410d8f862efc3ff92d7182e087c3e18aef0c7e4c245ad864b0f9618c40e087fd24c604344238cb111ce42743318cb70b464cc465d5263a8d64c9c9be92631961087e3e187ff141632a431f92d7182e1f3c64f87cd046a234c2318f191dc211441c08ef3066a0cbc796821f1d9d4c5e7a09214a603119c30f52d78f862efc3e187cf193e4b469f3920ea4c7062465e861122e94856325921494171f3c3e18475089e117493146c98d92282a965d23303e115fe3e1880a89c315fc27052c38c2645d23eec6570f6e18c48cc91b104324b2c3ee52638ffe3c62923d7050e6d48fe3ff8232a4331004784512f804e44ba901c5d3280946ae38c8c04a32b0fac3f4957ea2d31a84a2751678a0a4d1289ec645277535a668b8d6d0bae35a267bd4dd19ed448e31a85cd0c5a4e1c42085030ad1173e12385d10b9e1bec354868899ef33dc1e68cf8a1d3138c37348ff8ba2173435683db11fd438630385fb03ed42fe15997cea14717342e9973ca12b00fcb97508f8d421442639c78118e5414e02097caa08f00ec76d501d8072173c2e980bb2dc13d862e997089eab17ec3204e01a00638041798fb29bfb5bb47b082eb1f9137ceb768ff49bd337a417a82f905d63d526f4cde91be60ba46fe4de985da0bdc6f44d3b85ea0be469d4f8f85ce0e2a1c2c58b070a16127b4c0bb2d853d1e576841914413d068e588b29e7f185405291b28b0b180c2c2864095ef2bdc8234f3d8022005c0954f3b8d3e1e8279cd77f0b893cc6aa980809e53206c3904427884e567a76dc17f03653b4ebd486689d8f08349eb497586ea25d2761c4eb095539ee23897c09cdf00ac9ae4a518b565982501c36d14a100de01b8a029bf316f46fc4e69806e4f32721c08b2c2d282634a8a089b930c3489e43c387863b0a6d4c157297d0f0e1e1967c9b4b00f47374da3862a564a694c31f2ad93216065969896e3448c33b916c89cb126c2724a8d8cb22dc2544c1c12c1529fe317969a94af125ca084a51822a4cca526c2bd2bb529162d6960c94830844afa4a338eca53fc9f94a0b84fe019489442a98552551a498c64b1415215e2338856917b16aca9248358caa20d431386252dfe48ea41ac65501ba150c9b688bd0c5224c43ef4831906220d488088e9235528960e795130e21287e01c8ba694071a6ca44823a9313011c1e98262930b1a5484a49819ee60a347a3496185ee0be46e648898cb25c42145c28b1b363e3c14a8fa685172224144828b1b6122266d1828d1fe50a0e44482832f6922264448f4685070a0c1438ff28f4719bc3d14957848e001c00d80c50a49253613282630cde001c171457584a215d247bc25d07cd233634a952e9133181c320483b9e8220ec3a887551e7520ee77d85a78e9a3be22bac23504160b72278c3ad1dfd0cee19d8ed7066a3b1a19dc33b065e3baa252cc2d0f0230aa230c46b024a52a20bac1b90042074447b40a98ca203640cc8216814f118440580a702ea1a0433d867308da02a4252843907f2590c47591692baa1b94501874b1e7a3b4c1a78f28894b029c2ba920f11ce22ec47291990c9612940fe8461093a59d43d795ad0c2648f42f840a98aea483c47388bb11c6440405384a503fa11842d380a909e2287c4f8896089e33da44a640a9a41e239c45d88e32202192c0fe8f69093a2584a6289450152290c3d58e7b12ad02a63bb87811d5e1ad2053c4a50aea11840ba85a70d0a19cc053879b09e210e441d923f037e168490794871132239c0898003108e4df435a838301524f4a44cc64b241e239c423937d298a284241dc6850ce61e6c44c883b0ce619ec372896b0db2) (ReplayFast.packedGroup 6 0x53fe2229598a5c70d8cb27458580c6180c320858525c553ee1d283a12f2a1dccbec54f7a8b20c8c425523f80865f3a639c78318e53e6612482431d25282e505923f162d39fe73f8f98a9bb1afc3324ef3a93e14a4a614ded9de63f246f682ef1ee95356a3f89ce9fd70ecc7f554cb87fa4e3a713d5492a8a059a706ce2707623832a63c27b298700140078104a9831f2421a54bf9d6e52be76f82e91de1410e7f68e0f05f2410a89fc39d227d52861c98efea9371f2497542e3817e0b8aa44d43b04cd521e7b58fc505d23fb27e9cf8d05d23e42700c0192ae137ee7008dfb1fa60bac7104fd39fa637ee17c82ed1bf551fe00b8009020951f619c8f8ca8d71734bd85411801600740dc4f5ba8223d6aa28c011000a06e286bc19b0ca2435c940522b88c648aa6e9c3752ab91126248848f0fe210f4224844728a2374c8cf5451aad2068478953d9814e1c427add3d91eb5513e020804314413d363098f4ca893501427e4f81834250d47c08efaa86b06847744f8185d23b026e9c0732ad225866e989611d820bd46f14dd39d625ce46e94de98072287c7c04a899bd22a22a15c2dd04a2505606482309e9b196c8938ddd21913a0632d85f29bfb3a047e583b11f7501ce16f82dd0cde01ca6f9cdfd1be537de6ee91de9bd706141094a89951237ac17d8f4c9bd737ac1788df6a8235674a085163801206148b154119e9e0bb47ba4bb185ee2ec270ac2f71c29503e7ad8e89075a3f8a600cc010435501600394aea7fb02fc8c34d4585f2351289bc6a3226d4fe635693dca7df00f413153d9ab363ec29ebce891d3a0bb474053d586b6052c09f8dc2a6ab19b49aa53cd88da3c642478f0aa7731d6cbf153af88da1b9488d87a915b54eae35186e4844f16d42338226a7233b2c78882871d694e0ea788287051a35f29b7c1f3039a57229b6c07717e54da62da93ab213d3bae2da87669daf06b40f7405780ae04c4097820b26124a8a716ced706a238b23e5c7cb0ed6201a76bceeb1dae0d0c720535d8dae31929abc01729ed4d263e493358cba5dca999c63d0c660c54b77532b89264b4a113c111040a089c8e5866898c70744bbb4a0d839e0fe463a846f046e4abc104820b0f7a318c9bb81f3031246b401d8057142228340104c63839e0fe463a865708de4abc31f85ff0c2a201c39e92d50f02318ca7d921f0b5e239447491b1121257143b297451095313e99589c68bbb066c2ee49cb88c65aba4e3cbef16fe19243de87d5138e2c8c62796df2d724b545fc88e50eee184c0d691b123e2307c3ef49c7838207fc32487bd138e272cb5c92d511c6239447387790efe481c442888d233246c445d884703160644a1287df0f664d1c231841507ea02dc37892f2a657597c5cb8c3983fa30e2979c0530d6e4c62627cc4f29263164a348bfa989f2fb4627965f18894b9632c8c80a58f185497e508f8dce185405092372702182c40386b90dca19bc84785bb0e9548ee04f83832f9a0afc35182c6a39f18f431980f70b7204942b2803f02d1473629492c69f6f0ff4a6381ee8ddf1eec37787de9ec7239484e4a899bd23d8c7db82ef1c092a1e4238a8715110cd632b85ad01ba1c6419a923a914f1b5c2d987648d271a4c25488a70e413aae7558eb5075e3c5a8dbc2e127ca0b7c1088640a33f5fa4bf350d182fa13f422081b89e5b1174231846918313bce6f682f305f63d3a763d09b230d290616f8a4105c132e69a682389813497c46c4a4b8cae4cd2524c4711d8d12a634980310951291e062812e93a33bdc6c581451bbd217e1778d388fbb001489547cd8cda55423dbc65d0ad11ace0d08de31dd20bbc76046a58cb2495228fc6a3055e1b92258c64b21a2085219ac6270c524b942a1414f88de57fa086d4270369019e3ee814f0afe043403386a503fe195c8db897108c6217c90789d111ca11bc8cc91b10da6473452487771811053e8db83350fba1a94033810d0cae1f2c3e6863b0f6e18c4779814f16b21e04bdd851e829f07fc32b920f219a239447388ef239e46648d888bb106e324410c821b0da647343ef818b019e1a443bc87090e1615ac2b4814f244232ba0a7c595148e292c2de84b10b6e1ad43448cb906da034435981152812053a779c3350afe11bc08680670d4a07fc31f942b233d1ff68908ae8866b1ffc97987dd0d4a1f343e78ef3164e1ff419a4ef38ffe4bcc08680670d4a1f343e787b70ffa0cd454090cd245e3054608877723da0cfe8908c0e866b119c7798f2d066a0cfc77088d31c6d4bce2bf84910afe124c78451cf996a473c5aa508fa11e1b9a205c40b1e014b0e0029368a4b75b7c5ac524fa33248f28e4c5b90b151f7603386a528c6019c08686a50afe1ffc3ee84670c6218fc95781ff0f86493c92d92d50eee477c8668c11095e303c2d791c8a19b16a4866946ca4b75b7c60a524f8cae18543098c0f2226493a3eec7fd0c7e4abc3e181ff2cbe1edc91797e31e5a444c3ab87dca4af5da4b018928a49f5b9c98947dd8c26195c33387dd11c947263db8669245e23943ee9112a33f1f74a3f4c9983761b4a505c19b03262db24f3c00726ad1e765fb92f28d4b019c086865714161f3c3db86a5192a1e0c8cf46a580ce043432b87cf0f6e46dc4f3920f11ca46c4352968319391a963e7863f255e302c0fe920f0f6e23948d8895d18d6)))) (q (q (ReplayFast.packedGroup 6 0x4634a46880903fe192c5488a930d6a2cbc3de920f28c623942c4919919221bac9738a23031253147db8a0c965f35c40364a93839e11bc11b88090c9610241288a5d241e1ef459788e5034247fa548c1cf08de08dc8c6948d101207fc54894630b120fe42228f089523192c5488a93298a483c63488e5249e3eda597c1cf08de08dc09280a7144628b4a31894b0132162252ec06d08c60b341b18fcd138f12447da47a599e61e94677489183be2024ac18933112229741d5920f11c623948809199138d26f6ac18891241e238c88089bc90ab560c4998a5d07f2192c1158381088a125440288550f7a3bc479187510fbd215661b885519dd2976968897e921f3d04907478d828a3bba375c1ff2d91149e1b3955c8167077c0ff864b165e301c1d58a5d241e070447188e511ce221444691b11176211c5c98a7514f2118ca5187b3268e4c9c1f883f50daa1b3c013818b072e09c4059878d0f7a1f7c20a870b05a64c62059c1ff0c961024487866b101a1bac16a87c10166149c1728d1b0c552cbe597920f11c6440447388bb11ca46c48cc888d043e192c2318809138e11bc5a58b7316b21ef43ef93b90f652d665ac92e300d92dce231952496b32a1ca62800318d12d2ea678f0a938f4ce4325840916e626f460a87bd284a1f7ca6280cf0e1240bc4e34b2f83fe192c2318b59165e11bc4048b7d24ae54945a54b2f8c964fdc5974b5996b2518c62bc80916f9224e44989ca980f297410f8b93194d29765c98b6c9397118cb5b49bda67207fc5b989cb180d077e0ef89bd14b9279636686d70db22f6c4f28b9e94bb2f2452e8bd3283a49c45c74a5dab7a2e3c52e86b514bf474c8e5909e94bb56f45c78469101211b43e78a5d07f210e44758b9f2c72423c7d74a5d97d22ef43cf878320d926f64de81df17c230ec6108a5d198a0dac670864b24f2199a52ecc3b1842192c670866311ce23a445d8909039e297c52e927318ae202423792af0006584c66a82370c7e332c4f897d30dae32742ff8099100e252c39e93630d6933862da85af0b421ad4665921d19a53136ac78c56937b077c4de8c3b17d649c46154b7b88864d2259fc0f90e5a0c9a4dec9bd03bd283e1b680db2f0527962db8f3e937b30ecade8809186e11b432589bd0d6a5ae4a4988e5182a46648d88439298a2fe44f28a11180d27961fc89e4937b56f43e7846d137a0fe421c88eb17f258e48479502937b56f4404897f986e524c60a4911832225fa0efcbe119c224440ef880a8a6f03c495a43cd858e0b0c1e6954a83bf2cfc4de8bc91876308490788e7108e22ec0ef80030f664d1c366806b2b1e31f41b1955c83bf11bc0e08a5f14ba315c29b826f03be1ad403d894b199612346fc84931d9526f659f8a0f17d20806b5c8201171e11ac474890911ce211c45d88e3110a070421c87cf14920e443d9926507e60fc43668b9f069e000c47582c10d6a2ebc2da95848403239c42388e3220226f40e083ab03ba4d1c2348200941f2cfc61c846b041a483c47388471176238c442843916f6283c3e7968114925efc626896712ae1cea678c1c12bdd2846b64862912b9283e90788e7117610e4939920f11ce211c9a3806b11761ecc36681c103ba062c4718885047a528c3bf877908d65aec5078a111b321b3c524839107e60fc41a6834f066e33c435a87110b7a12cc2894cf1a41e23a448485b526d21d8c068870b281132be6fc871098e715541964b7b887229241c887b324ca2dec6344c39a41e238c8808b330c9610e4a628bf916f7000c7844b73966630da59fcb1f16fa2d8c59f8b6d16f611741b5926708f61ad444f91dd16e52dee58f8b6d215a2cba59fcb7d18722deca5a88e510ea11ac1068439163e192c5be87cf2d022924bdf82cb298a2cfc47586b506da31345a5871b01b60bf2626c00306fa095c16090f5208e0afa5bdc5b50b421ad42308b7a98732c7c5be8c39165d24466708911177a524c5f4491199e2338490788e7108e4a6c65e891117d6329a488d20f11ce211c94d8c9d1176239443a864b08da1f3ca6794a3244253143d99347195e3134366806b1876305410697bf12220b1416386b504960d6c1be8c730e36036c17f4cf199c233c25b9d4b5240216845b9921d16f533c65ac949316f933865f0880919c233c473d8bd3179211040e091e108ba225c8fe8885171e0fc41c88a489cf7483c47788a10cba39ec66296c718fa1cbc22587c326761fe273dd20f11de22848f084410cba29dc53d93cd08e25a04a51877727324d243948723241639ec52094dd8c0e49729e6d20f11c644045998c2a99e32c7c5b18b6d0c96110433288e711de22ec45087af2d8e1ddc9a48b4a99c320245f08ce119e22f4c8c88b8f22422f6c8e085b50b421ad48ead21d17c9470622e847899e32024670920f11de22844738847253647846534ce1963e2fac5b64ccf99aa2f24b0e8c9c996b11a49e64c6786de56e25f0d4dd199e319c6708b9317c1323684f91c123a9319e5f094dd199e202467887bd0c92483c4729199236250943ef80cf0e12518c65a8649298a5da4633902f191953765f09533101233c4b0e8cb50872537447388bb24e6319c1fb8f08aa672fac6705525888a3c62a8fc37501b63812963c0a1258d116e23a845b023e1ad26cdd07b1ef60bec70f4287850e366aa8dd5691bdd) (q (ReplayFast.packedGroup 6 0x23260929774917f049487648938db61d9243bc65f269915ce3a2857290ab16a43b14653a78a04a40104577885e589497342fd97d60bf219ac12100d10bf619a820103be16a436888ef106e15dc17e86b506da03740a6810910aa38c466242fd839e077c36888e7117616a41008a7b14ee49c466282fd24e613cc62f809f06fe194c6728125046e08c40b3863d04124c1426e88050b25194e1bf809f039e077c36888e31182080453d8a770e8a4ab42cb810919b608c40b3962b1192082498245778da223bc41b85a9185615dc73686b48aef047c615434fa4f61eb219ac335150a077a19ac20116da070419a81df0c96483c2d494a3298a504c89092070cc242f429a88e311ca23a43bb8c5f194e336c0c4806b0d9a22148cc89090ca63314220834f0aee11c4b408967244a52a430081d528f646cc523457784024f321a7c4410f9208040ef85a916da07042bb820d08e229241c883f307e209b41e6835b06fe13cc1a795e08ca72704279844b04ae0fa41c8846307e115de100916518550e5e3a285a5022a1d8c2bb814d0e124ba219ac80b04030cd41008653171e56f41cb8bc88a5f14bc383465390120cd45f4889317c2080432983f9177a19563c193bc8ca70cd45f4865511262f8435a865308b521ce2488e048cab195419a820110e62fa44498be10e3211b43e7849507060e045cf908f0e6e1b6482f4873866a2fa44498be10e3210e421d9007177a1e7c5d7878309220d8c8104655866a2f2419a89e517d10cd6404833486b31954b64862701bd0cd610083592b7a224c5f088730d6a03742d5909d11ca23bc8cc883728de0cd461b487386b20804ade889317c219544398c3b186e1c6461b9113290521ceade8655187616a421c846d11d65c2c5fc485d98820c923d2c1d103ed0d664498be10f4a0d6410085a9039e1954237823702121b4447188c110ba1ad406e836d2f0521760848125255a334a3d2c89317c21e9435a885583fe36023d2c80904020d644498be108de16a40e782370212049442a822b0da2238c47288c1236251b43d24855a856433452e461f81260fe442e435990120d6217ec0e50e3a0b341b182fd10e621dc44688bf2766272a1acc89317c2215435a83590c3e30821accbe114a20d6242ac8551876308242ac20110aa26f24bfcef71e6e1d6c79a461f88d2187a1acd301186d0806404897f17d22c7c1ac889317c21b4447388bb13e208045de48bd81ba22f24bfc80911260d6432f897f08d60834a5482330c0e1f3c9a68966906b1c642d6883494eb18ec31e8430937f46c48cc945e92ff483c4719101137e2ccc4bf49bf98720d664df835910123352506c0e52d1d0d664df8a0d06b220245be821f197928364df8359137e315c4df889317c2483c47291991382239c42388bb101201b43d99273268e1b349f08c68938307fcb6b49bf937e27945e449bf91262f844e089e516c6483c4738847117623948cc889317c2194c4df96d718fa1ecc9a394c50d9a01ac62649e5912643345f049c18faa433466749bf8c5216a438c8ed2912714d40ef48918aea068241ec48b1de120763de889312b92036a218f088e271b5c266836d10391c2e969849484e71c2481741df97c2077c05982730e162f4cad191e10f66227c4f291dd17ca1684334470b86b209cc1cb8b8f044e1ad44df89c10c92518c5de870b243e198c5ed85a10c2a0284aaf8be52eba06a49d090c48e17238c47288e7220246c445d93e32ed249cc0848baf173e03e4bef445b8b6a5e721cbc9bf1382073c404846f261208dc5f4864928c62ef41fc97d30c2a4e545ed4273963e09cc5c7839708b62f4a1cbcb1f04e62e3cb7d835990122fa2139c35917a6115c8e1909f240219a413986b486b326fc4e0880908de2fa432483590d6a252c1cb90bd0b5e16845ed8be52ec2053a1cbc9bf13821b5c36c8bdb173e0e0c6574359a8c62ef432481c10b6a427c97b90bd0cc223945cf86cd00d646c4ac79769175d09ce2d091d517b50366050931c8167283444880b303be2f8406c8b93039e07fc325840914ee29ec53a8a7909e635c435a91c7169650ac2318363059a09cc653866311c6239447388e9111a466445d89091396103c93987bf0f820e5462f95cb2c5602640c481a319b6087401086d72b72038406a804f0eca1c5c3a1931884e70b3420483ab072611347de8fb31f9e0e840ae8f4a81b3077c4488a0d01662f845c980d8833f201479140d983b207fc3258a7514f22cbc35a8a9311c6239443c888d233246c45488ce9043608643de87df01b20344389870b0f7a118c1b6842f244e0e5c1ca819f107a19ac406874304e6043c1ac4a91965e1ad40e78a9091ab18843e093190396134446a4a918c96531462f865d152623a448488e7117623948cc81ff0436086406781891522329c1fd97572caa336c3bb8a4295230db42da8a91244233949a88cda965f07fc32580f9165e33a43de846328c6329c5a5866311c62394473888d236222ec20a87df24e60b2c3848c5f06fe5844ae54b4b8b5e168466d921d19c92cbeb998ce50b42198c47388bb24e6317cba7922119b52a4e325941e95230e4c23185a3022a198c4718885111a230485783ef081e17dc1a28578941b077c4488b9325a230aa448c0b303be2f845068890944706247db4a0d839e11bc11b92af0c66) (ReplayFast.packedGroup 6 0x3682723c6fb061a1aa4a444d95834e44d26bace4d05de391a346cd951ae900ae015868c9b6f060c1d04da1a0ea36dc275906e8eeb4b243ba90b29b2b36841778d94aa6700f41344cd3893e128466953658df64d9446f48cb801e232a9b2c7c9236d02ee18f80bb26c9217e68e885f1a0954ae7bd8e1f05de3f4281ad8011bb107b614f903480b7016c0f381ed2c6d24064808d8691a75edc02583d507be234aa92c005301d540e17382e0826712bc0995443817e0c2ca0653d98d724f62480cdd9027238d202cc059120120cea218832a9f300f4b07548b85ce03f20c3c1872465148631985209403556c410405380a62802a1dd11f0f2e4e1a9d3c26504c619bca1d51318c6244c29b8c63126e145c65058b509f4318cc9d34f8d8b8658242e24f6bafc245c26dacfa11b5e0a147b544e989d241c42768db49cbf3e3472f44e989ce13a46dc4fa982be02ba7c6cf8d1c960d047264f8d869a0d1c7c64e5f9cbe3ea41a18fcca90b3dac82082931b5d41de13c82770cda00141334f79a0ee3de417d8e1ca6f31c049bc547d8e0243acbc782e486d3003c00380ac86cb0da41b28aaaa8eb1a8c88d5465a66e08e2a21d4431c9a0cbc7255443866651f23b9c42b0ee60ea2896cc4f174104b609694432259517e2e185629403009403f48d3a9f22804203457d8afa109c469544380be04b2a10cd671aba175c68a507b85ee41eaa0fc4e30989505609b812aa8270ae4a04d32b0719454e380882890c7454c431952aa2a700bc8a94829860a4ffa154c6b9055103a601280b52f8a20a407453fd8a0621aa582c5b516094fde35483171b1d4f8e9d08322960b16a42d78b04a7c30dac5e953df86da2b1a9ecc58321d54f361668b10a7734ee45e0438f85ce0e3a9b6c45d08c62f02596c36d06d62aca03cc70311a501d603a8b2d00f22c8a03ac07526d94f169e2811102362bfa9e2cac7022a30a29dcc2cd09e54e8e088811b15714e8637d8705020e0b92616cc270e3230b289dc705227545fe47a85630ad20114263866f22fd4e66338867f0e654e0e08f8c18a6ef33143c08cc6a6d32fac56380dd184d4d8e35c82c6a6bb0b9c86187f92f7a3d429a7c1b12f5e58fa9a4c1a11e414cee17a8eb69f8b383c7b582ef1f89332e7908ccb1d6d4c7617081a0a62b159c2b2863d199d4c0617c8dd6a5ef4fbc131804703dd4ba6173844908a14b96b1882e09bbb184c8938ddd09054b4e3bb92cb831217ba95ac5b90a525c5c92a52958e3a21ce06d837510e5379e38d871d16f137566e68de70d660ebc20e8dd4a4fb05fc4e7527b9efe388c1778fd49c43027c1c1817090e721cc7105279891e5572063c0c728d5499e1a08fb2a4af0ec41f8502f8b9a40ba426c84d05f9493e784848908d23c6291fd211290a180498794269d871f447614c9d800a096464e5227825e074a90dc17b284d481e309908d2fa547fe3bb8797140e0bf28fec7770f02493417e4fbd8a5216e4a4f8fbca067138c2e250318fda1fa48198751206147ae06e93b2859f00d416751d5aa265c3a8e5c2e705d20bac75b93df1bb1470e1ec82c49ecf040c32c8f66a2074b040d29154a1db1964926506d821222f2372c7fb0dc91cb6396891685ab1f0416a841487eb033c36692e52d4109c63f6906c839709c40e583f4a15f1ddc856c1af0cb25d1a854cc972c263112389c5a50e25428693e87aea13b1b64af44ec3a86610ca277d34f09dd29fe31e8a7e8d1b1a347614ed382ba51ea1e2c3c51da510de3e78436943f0c3c9fe44a98a7612a20a9c153143d423e18b97fe8ca31944bee4bd384022f4a702c6131c090b061fb82c081375aec04d506d8f2e5eca6f2c64f1bc929fe31a8a7ea0bf1ab4bf8448d848a1232828c6d926b9323e8c5889a827f508490d813f191d0f4692683d118e9411e8aa85168227044c881502fa1364e8a1eec8d907ba47b2812d1992d9108962578224a00f462cbf24f299e52219a7e7c1af11113ef629b816a8b0316043074faf839e471c9654f6d865e3b327a5c1cf21513d0622590b324b13cfe1bf94649e5f1f440fc86889e0741447b683af20493ae67978eb9075e3c0a769c41923b539ee73d86b4922b1ddc48a4e7b9b0202ca736c04d189538160d588888e4f1964bd587271bb936664e490b89a3702bc6c34cf381ba42746c088e50c4e22548504cef8fa24c52674c5992ebe51d2672c0410be1338625b85f099ab18cc0fd972699a7163405344b5896a17c242ac71910a9214646c885123d9333e37b873298fb0fec04f937696972d2c1f1443f887e31f2665c2fb1bb132f631686350ad532be31c8238993b02545134c918cba47aa63ec2572b122d2e94a83e0911f13547ca472d910a22345a544bd8cba42d425e85628aef466444785768e4f1cb43934c698f2256ea62bc73d180d207e335881e989b04949ec4c418fe2202a61cce731e36175c7924c07980e47d261bc6b9297a446a2bfc57f100d308621f9680980f11c4306925c886f11c4106843697f30754aeb4be9a18254dca0a4b93a7063b325bec5490ab219024dec325247e0ca244ec3252cee0ca243dc679137915de8d8857686af0d5c43d889c96e7408c7d083ed20792d668848a0896970fbc197840e965f11748e24a918c7208c2542c1650acd29e66278bfa94bb066ca4549e5822a548a4dec67f0e95))) (q (ReplayFast.packedGroup 6 0x46421c86210c3e06bc5318a611296308c08d94c52b9631620d7c1190c42020c38f81ff0c3e192c1fc8445087212440d794cb013e06241ec91432fbe05bc067859521a506be24281af039e08dc2ba8125014e252c0ed8a12835f29e423181ae8e3f046431080830236557cae590510dce12441b18ef88c43020c08c84390c421c7c95781cf0c6607ec1e882010f322be406d85b52b291e6608c84390106188438f81cf088a50ac23782cd06c6118c4e34621a5a2188238fcacd1ae2308a310c1fd0c962be42e5c0db180106be1b78fee823706240d685cb03760802041c11b023210e458486490e3606bc5588621040206b4041955f172e1c7c5e146218c921e043ed893323ba234490f924310fa2f0a0d7c71b0c9216d433188e5112a46c43ef87db0c4a1e040d7820087b743b4100411b82320fe421c83db0c3e188408d846f039e08dc7bb8c75024a08040538cc90e221e64992411b8872046c1ed81190c42195c38d87b9040206b4041955f17de43bc6338c1a8f731e043ed8a431266306c46896bf2abd188608c83db0c3e0fe43de862108de073c11b8c75024a080405391ad0e221e660c482492db918863de811907b6046c32b8621040206b4041955f21de1ecc48c91b12ecd1c7e1b7864c8c431e04916968287b7046c32b811907f210e440e83db08de4abc0e782370c6607ec8fe835d12a2253cbe9861514862bca1aec65706ba5ae21edcdd315890d7681288e483b70b341ae8fb08237088408c84390236483c47288e7233222ec2e581892b9649cc627411b83fa195c08c8439241e23948cc91b1137e5b2440e8af50e361f6c8fe87810cb2080208cc4450232046c0368b11088a192421c8ba5132e26548668bab03b62e041ed8aad129624ac233c7770f0242b410043db888a10e45d290cd17561ef484f922f11ce1e0410083dd0cb201dc5d441db888a10e4b7d8ba48237046408d81db172211bc21c8bcb088a2c1a0edc11b023210e40ed8b0d162a1924ae290cd12662c6c8ee8663243e16d42d08b19152a487458e41db82322c240ed43478c2233820edc4390e3619244d089a52d722b7447188e511ce188431287b90f7622548d888bb108e1f6c3c0877f040201540d7c43906ea037c3268bc503230f745e1411b823210e408d8b21162a0814b5c88e3111a056e23396ae8237046408d843917965a443689201214a2f8c5ee83dd0401046e08d81370232056c21c96b911ce211c45d88e52362238c32489a1134a1c6c56e87db00ff18843dc87bb0efe0156a6287b324424d1c99389e30d9e009c02a881f00fd056e1028857279d046e08c843902362f2c1138abc823706fc08c84392df62ac4b5c88e7108e4a5c5cb83f71ba5046622281db0e3e01b408c844512de25b421c8b45219a2d2408d8b2512965b7c96a90af0401046e22284392cbe2d1208cc71f03b60464222806d0cae10e48d082010b9a046c50e8a1917fe252c2378575035e1244247819107ba19643cc80f71f9e12ec63b8601262a17cc91a823702b60f6c85b884a832301b439b8c790e32064208dc44500da468410086570f7a2b7408d846f091e0cf62318f0a83233cac77d83311dd1046e38c8c0507ba44846014119888a1c7c03681db088a06fc99f81fd0cae483c4729199043602d42e5819111d2242494f81370872119c50d8a1706a6046408d833d068e244463d92cf105631dc075978f0b7616a416e8ee4960f15d416683630922123c7d84adf824a22fc305823695bb5dbcb5c4873a44230c238fc36324f1076e222843903b61c7c036920f11ca46c441a946d15b11c7e43981db08721c7c57c8aa38da2433c4e04873888a076c29a873702064a5238fc44503b614d439b80e502061c7c6f144b58c2212d23ccc6590f31076e2228873154601b4222843903b62b64b6f820107ba448456e41db891e0db4aae40778b6601dc45d88b7108e076a551c87308722c1c56f8aa3154d2b7e21c8adf1423195c54988e5233246c45084b078872422c58386570e364b9a583c43915f2483c0ff88e523321b4c10083dd22422c1a973d20f11ca46c4bb487db0f0208041ee912115e5422e1ba927883c35ae496a85b100ee239c45b884703c12b7e6b88b6495472c2454f4873888a10e4081873710e608045518491091e422c56f8c792d7216d496a88e50eee466497381892a3e171430885f10a0a1e32a8fc36d1ded422e38d951f15ea2c26b7995c495472c240364873888a1cdc08184392b0a2c2438d887321162a8aac2c06d16922a0463c4b09961235c46685581a64e2d42a2bc66d28ad55fe3c48bd2aae71ef40ff862aa2e317545f5819522e155c61028bc097cf2f9c5f58ce6aadb3fbc826875b209551969b59464991f323c23f508b8f02422a190c563064215924daca6d17d626d2615cc2b17d62e3aab4caf117d62ac2aadcac717d62aa2783cc2517d62e2257dcafb17d62ad2762c5370acd3ace08f8b2a9d2b062474a87da9c6707f460c4dd79d8a3c1c1d98eb2902f19bc40b4d839b063be41498eb09b0b36146eb81391c651e366c2878d1bad554e9a994a8a117422c9205551823e2e1a6f2c71b1bc9552e49a874aaa872fac1b9837b15590d965f583649b7b22548d896b09adf050c0a48d6e828f051c6de553585fa2f4a837c64f2d053d4e1a58f529b4316a457e44e989d2) (q (ReplayFast.packedGroup 6 0x473c01041918a5216dc862927f25e903560418191244603545f5844b08820b445d28bc906e6558a168c2d10322020c91180d5236a03545f580830896225c44f888d23ba42941e742d188b203520c8c083088e110406a8beb26da112c1b5847b112e227c44691dd07ba483432382d1178a48040c842d18106111c22080d517d64db4225836b08f6225c446889f23ba0f74906861b0c3a196c44d82d1082a18448c593cc87bb42945f58bc9214a2fac1e7cbaf109e1992168c36b17d64b3444b889f111a4774332884f24022ea206ac08301aa0f749118bd30c8a111c1688ab308822f042da866311c644041e788b3170d0f9e08a96ea87bb020c06a8447162e0b445598441178216d41e786210cd10f3e041844701aa112c27982d115660dd422084f32772226421c42d181060354168922317a619142208447178219944719101079e4ce45c343cf85a2020c91180d5088e0f3c50b42d181aa020c22382d1179e2c5c3238083088e03542d4866311ce211c45d88e5112a238c22584f30e3a26a40e09327268e48843d787b303122f3436786d5226a2f4c2eb877b06ab139429e42d181aa020c223896f0106111c06a82d107ba5d22168c083088e035458b813708822f044d489ad089613cc5e985c70c8a429447188e511ce22ec42389e30f5e132c3bd8785117e01545e8870f0e7e1f0429182d10de5035606a864b0106111c22584f308820d541f38c192ad207f42e543e781aa020c2238355089613cc3ea8d712ab60f9c2b4977887cf020c223835501aa556c22584f32eaa288a1aac35501aa020c223844127050d560418447089613cc06a81ff06aa488c1f3849b05fa15a69f390a48937309c61585a91f390f9e0418355244614d405990a511c6440499c81ff0c96020c1aa92230a6a02cc85288e52332086c067865d01aa111c1f38c290fe25b321f3c5a103fe192c04192230a6a02cc85288e5233208640c488e912120354223844b09e6110416683630e8a081450c89590d9a185405085bd17e2145c305975686ab03540418447089613cc1aa8aa312d90d56041853501aa111c759920f11ca466432b83dd22ca448461240d5810603549118441088e0d54662864b089613cc1f3956901b616d41ba95950cc65e0c0fd862711ca239c4779199112a22ec41b821501be05440c48cc100d619743e1811524e6330c62890a724a90f9e04184470882073c22584f3079e32fc36b89112dc50d561aa81ff01aa020c911864b088e112c2798e7b214a238c47288e7111a466445d86eb1382086c10c8afd019e0624041844718821fb432e81cf2446112c27982cd08c649cc2078ad107220fecbab88f707ce5dfc12f84c686ab0d5406a40e1943616bc65f40d58106111c22080d516ba483c47388bb244232fc423808326fa0bf432d8611231503560418447089613cc22080d507160b341b188991db1035689081ff0c96020c2238441089608e490788e5233208640c484f31382195c32d879723de17f489a818b0436035407088e7108e22ec471888d110a29945348cd706c622fc9ba8cd90e8a52ec38b870f08c6272c3df849a847307fc32584f3059a0d8c90788e311ca23a446091991212270410d8b69019e197411c8b67138e19345b587092d9908e636984f306c625e44be85bd26a22dac3a294bb0e1215a47d085670a3623d429684b32a463f7499b8109100a08e2511cd71154128760c4913505f9286e2d085a919864874660471f8da21c7a50cc4f306c6309436b85af0c9a0814384871d1852309c2dc85290cba45fc97a85631b763f6250bcbd3272e2f321aac08324460bf43258447089613cc0e791c7079e0d540928231272a08245358a671546335c45f91cf2cb90d560418447079e4dd49f988e7117648841aa49c786c61d149674355879e020c223937527e6239c45d88e310f2112c27982cd19b20d8c93984630e8a081462d83550d9a0fec9c7809f04da470a44cc7c311ea50ac16e80c90fe622620eec1dd268e429489749c39722065459849a5839e57ea4d0c35d15e925be8b28b8692db459461349518f022d8a448c2e711212446173891082f30e540bc492b8c66494a488d42b034121f697f96b88e3f2da438f8b6690af073c63f484f8c3a186c539481f8c3a186cb1647db86ce08123ddc71b0f321f6c8d480b28f730924123843714a5188647191010c411e6638d80e50b52213a369c5af0b421b4c5b3471f9526198c55085a10da748745b542058b421d14519415b840a056a32bc577016518869e78b868b931c6cac6457783fe1b4a16ac57711c90b4e23188e311ce221444688bb108e0b5420a82d309350f3e96083cf1eed126e3d9934725e64bc2232c49b0b9255ca222c235046e180466a443985ce0e2c76c43dba83a2e3a0d7c6492b8a1684a1e4119937e3d8a041c80b0872111408c808300da06bc5d283d98f7a43345d5922f07a31ddc3c083da835f06bc32b84450872483c1e888e5143a28645ff919908de4abc0e7918d291a53140fd884b144608621e8c7bd0cae4b54b6f8add23fa08043198659255e46aa0d7c445035e046c90795cb251d076e0c481ad1f0a08020d7c657088a10e4b2f845b15b1020e04181af138a270c08c83f903b62e4423792af039e08dc31997d307a21854100939717b9076e21c8bcb08ca4b8a0d7c64b0106) (ReplayFast.packedGroup 6 0x505c3bb88851176211c0c482fd0f664d1c366806b022e0e441f883f324ca09b46288257058648841ad837f197e2bc4120834d117a330208bc3e92d2a0f92085c23901aa042c90788e7108e0f743e18117264e4df4a51818905fa1ddc89a9335160a171478e411787ba1f0c085920f11ce211c45d88e3110a08e403f80d5021e0bf43cb865b266a070499387b3268e0624366806b154651041f4840507220dfc9e882c2821f4dfc907410b83fe08e403f80d517d60f743e181171542042c3cb865b14c64cd43b68b6902f2506406e8ddf031244d42e2410b85fa01fc5f58117154207fc325823907ba483c47288e711761114a0c818f233202a4477883712f625dca62922101030db445e82d5021e042c4078080888b1f0c06a8b69266a1ddc21cc5b52775045e1ee87c300fe2fac0ff823901aa192c20a88e7117649cc59c82572e020dfc5b485a9022e2db42e687970cb6298c9f18179819e5ca49b9411780fe2fac11c83dd0c96105447388bb24e62ce4b808b6906fe095c472889511c607fc9108b670872192c11c80d50b52189495b87bf118201fc5f5897b12ee07fc38291f316d61d149569361022e17dc2678179088a1c2438a832d11aa033c0cc90d4888b1efc31293b30a7a038c25388d482f3063c0bc4439ab9a5a1c28d91f316d5105690f871e847308e406a8471153508e61ee87c300fe08e490788e52332105490788e7108e22ec5f59221197e4df450e9326882b2fac27980d50aee0b3417e8a6311be3b7a11cc3dd17d601fc2798b5d0472288a1eec07f10150d4e90a94d92d9d0d1e08a85a30c96283a16ac5ab29ad0b4e237837d153509ce1b6844118ae10e211ec4411ff60d4c729418ba84a1ef43ef80cf04e501fe03f818b01aa0db497d418b80fe0db499580d51fd902c606a8f0880ff01fc16a80b107ee0df410140b185aa01fc1ee920f11ce211c45d846f01aa192c0c5870f2d76308452482db05b20e74a62937d264e528c910894505fa06243bb8ad30b9a12d41a38611241602c20c5c2d500fe0f7490788e7108e22ec47188851012192c0ff81c1268e531499394a30f66009c11e8ad71286062c36a87bd0ef20b4a1eed20f11ce211c45d846f1012035432588eb07025b94a4683dd298a4df499394a324420bf40c48777088a27dc4fc841518a51116b5d8c21149211844b392252952484c16c83bd014e43ac300805f266e19b47e7930528c20cb21eec46f241e239c42388bb1012192c1ee94c526fa4c9ca5192211426285417e81890eee105463243dda41e23948d891990c962a043de931305fa1f7c7788777088a1d6c3a881251e3e30dc7914203a41e528c3bb8a1680ff0b54237880901aa01fc1fb88eb07ba2a6c101446786c63fb2101d20f11ca46c486d91990c962b6457c83630e36257492089bf0c9a18a494182fd1342080c57943dda41e239c231896e80ff0b5490788e7108e22ec47291b111c6202432583dd298a2b5c42589411286528c03f895c87bb483c47388bb11ca11bc40480d515360f7493b884b18b24fd44df81c124420bf462a947118a510561a3894a87bb11bc06a8a9b0aea523490788e523322fac205824907521dbc338868511e2252c0a791cf024a18cc31e823723e6180449385772a690b5640e846f01aa0b5420a83f704ae23ac49d8939153e483c1068c210f9e29241ee88e705b60b64160839f11764f6c36687ab0eee0fac01d9464882b207416a864b11221b4c06a8a49073a308416c82db08de1054b5d88090c960e04b72846112ce4894a5483bd014e1d2c02f93370cda4c141968ea30e622d0459e846723250b56237880912d20fdc12b88eb154e118c16a920e92d311bc246846f01aa25a43b48a9892d3202459b896912d62d044a587bd219a48bc2338b3a966f0e04237836708c649ba40ec46f01aa192c40e8b3711d62a6c54f4b3788de2a6c448d4c5166d2076237880901aa192c204881d11d652342ba9291081622441d493991e412a6e4b395532d012076553881d1535285e47388bb0f661b3450b43e786da0f9a56ec64915b9016e1fe805a81d304e40744b1d8baa50b2584c0d529d90b3e1d882ce960f0354ae4492d99a624b20bcc20702f102ee0ab80ba95eb0354974483d890a20f2567c0d52d4d2a96779952491d70354475448181aa1202551c0d524712a1e1008c2a94e7488c7a64a6381aa4962529c0d515491a6606a86989467035488a43e981aa0fa21f2c0d507c90fae06a83ea87c703541f143e181aa0f82228c0d508a1114e06a8452889b0354226444f81aa113a50dc0d520a5286606a91248e4f19dc3934a1781aa4f4a1cbc36d072d05d60ba81b093970eac75544bd8cda12f24e3c01722c525be06a8a86870b0e142c7422981aa08a2041c08327151f4e06a8b4a83f31f4c0fc496d99ee4d624acc0d52329244604193fa91ef020c87a48f5810655f244cc64719d1213e7e98f488e7f0c5c99946938a761a4a38bc3fd24751c3ea628ace8de753145a046d3a98a2a62310cb6514222d122e5c36d1dd5126e2db92f488b316d422c447b89263be222cc36d0871112e1b68aa6888f0e041c18a2c87bb11ac12b837d144e450c1ee44418212465c8a144398eca1d8c3668709059255ec1964415aa9209dc1eec1d524b90f3e32580db0b6a5e0a168c5290b72527c92a820b0412)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19c676833d106a33c4625433d867a327a190c067046608dc3198321100e51ec78741bd81ae4ca40c488e5233212440de43218bfe1e9c8ba41bd8cb201fc237880900ce06f4300860d151645d444492e1100e19e433f93370a4a049c3a541bd91b219642da85cd00fe11bc404806700aa192c119823703f618f410d80cf037a58c449a8c8307da200488c874b0c1e160c2ef832087db20ec3e59466837b236432c91f10be617fc25d880726d627442c1945c82e7483c47291b1233205cc0368c6b262651b43bb8c7123da196490788e52332239c0b9807718dd05ce3258a110dd6327a071c0e315dd042e89382c881c7483c47291b115ca51b45408aeb040221443fe40d781ae083403f80671012015432580e302e606f41f6949308961bcc97d810a87db035c2358a9a87bb173435241bd8b6a0f7454988ef106e239444a9199087606bc50880db12ea0d64258811516f244840c48a8c835f524c036417381c6035c03f88090c962d6ca668a11298a0db45a18b350876042e1be8fec81c701fc4048055154e524c54e40d79012035c071949316c9038e0ff80d700aa20240b98d8101c6192c0858b790b6a4eec89087772da905cea318aa68217518c06b40e38402066c58e88ec81af015403f8b4f153a035c100806708de20245ad92d52d721ddc47288e711d221f45289199116e24240c48b55284a47c432c88510bfe17cc5a98807094616c439e92cf0dae051427a40d780fe2d3c40496df16b501560d792d700fe01540d78beb24c22db406b847101c6049492e90b90c02182c45f880b16d2196c08540e380aa2fac5b580d7041a06bc9308b6d00fe019c32593950b422d9cbea93bb0c222dbc3bb865b28d6511c8f68c85086d035e02a8beb035e49845b6897d12f201fc3258b5d28c62dbc32d80d7024a10549ca88e716ce22ec30885eb0b221ebc9e587772e95035e02a8beb16ba2dac02a8beb035e49845b6946316de196c1c981ff12f625dc03f84010c9610549ca85a111c623945b390bd27762254308868b0d9e1ddc3be90c9288e509ca8b84a31aa605cc28e93ad0a7e035c07188d4835f01fc02a8beb16a2192c90788e511ce225445d88472b02528c9a387b326fa06243bb806b0d9a329cb4981af0c224bf465241afad2616848f68611194647bc2f8851d0cb6128c29e87191951053e3d9937d03121ddc6538beb2d2647b43088ca323de51b432d8ca880ab06bc96b807f08de53340d7948d1012019c90788e311ce230445d884700aa08344b3922508c252a4a1f873d0c0206f430380a70212252c0a786250f6623ec25b8ceb0b7e12f4b038cac829f505c100405580fe11bc0d7880900aa053c09286330c7a08dc8f98601241e239c45d83ed244232c21f6d20f11ca436c47392412316080202ac05500fe11bca4683a1035e483c47294cd101211141f694cd0c96327c65b81ff0a3a3bfc7858d23081a22d21f6c809088a1684237948d0742483c473884711ca436c0338f0f0b7e4904a51932704021ddc0c48eff1e1618448f783ed0c665efc765405588de2b7c03f81af241e239c45d94cd1012015465d92210b423c3c2de8cb080ab11bc56f84cd0b4201542de8f0e80ab483c4738847117623948d888e3026e192ca5192210efe1de464b8a3d1476348c02a81ff0ddd133629a920f11ce22ec47291991936070432b922128e232b2222c445197512f644c8579099a32aa222cc9b219a32ca0d7c1af00fe11bca46880900ce192c2ee84bd041a259c9128461295250fc30086070c16029c222894b10ee133c25b8097294e144435c93d90e962b8c21b44cfafaa4e545ba44bd8bba06bc03f846f291a202426785cd097a053c09286330c7a082c11b86010c161834545942725c25f842c9951d0fae188c485967921821244a698446897b01fc40481af099e177432580a7088a15dc25e86d313324ef2369c07f0c961844237948d101243344c3894b096e025c85e93bb0d9a1ddca538815284d17760d7807f08de52344048adf0bba08344b392250c02181c26786258cb21bf4aa594268bbb11bc56f80a7035e01fca468809099e15dc8f688d9095e18442de967b036200ec28896bd0c1608ca2bbc809035e192c2bb899914862d7a2bbc1af1012192c9ca946316e9133e10081b50f3e533c0cd8b1d1d3d12f65b08f0d16f10f7610083dd21ba4fca222c5a90b422dda0d7c07f08de20245ad864b035e259c23094a90e7a2d5c08485a10cc6238c47288e7118246c445d92ad2a4615e49398b550c4a133459a895d16a65d3c5a141af80fe20245ad846f12e225cc4a58005291a019c3258b4f219a2d5429b96df0402173425d865905a22d5c2d081af0cc6111c47188e91bf223044848b530dae22ba1eec64b04022c742ee43cd8cb6462a11cc65d117e180c92a410baeb2509a03fc10b07ba08e403f91ff16f60f3408782fc879b31a4238820d01aa1f24aba89cd28d63d0453f87a90e9247d20bcc49d266e12fc9e5407f821608e403f80d517d625e44be817915420f74b408e3118d2259c91282d90212017c52385870b064f2c99b84bd06da22f45b4417980fe2fac4be89790216083411c80d50c960f743e4847114925a04bdf839d05b2105447388bb24e62ce4b80837f01122da41e685a92939042e11c807f17d6042c5ae920f0382528c47188e728f2) (ReplayFast.packedGroup 6 0x365c5328a6914d6299c6508021144a1ebc3be87870726013c22a821d076a0fc420983ef081e1ecc01781c50f821adc05b9318870f16549ba97430b5e14a45358a672ee10d7e00b80570c962fac2ea835f0cc6239447390db11764a049108ca086bf015c02a8beb0b2a4dd4ba185af024a14a42c788bf14d6299c2fe84e0829f015c3258beb2d5615dc85e4017829e01540ff844b2446005c0c481ba867b254c2d08199067a2bfc09490c4802f0154225922305fa053c00b84e301aa07fc02b81cf03b2192c5f5975706be35c454985b509e623944779199106e02a41c386d913f627fc9dd87c30eee4cd462e8081a832063c0404387a57e2a4a1afd4c515a10cf62ca85b50b4206649c68aff0042049c86241998b6a36820a7c055002e185406a8057039e2fac9608f77096231f40c481ad0352068c1eb82fd1f0a06640a741bd837a13920ccc1cf0962029c05091c70c2a066436686d913fa455401085170a2a2fdc2de972f258906660e784b1014e02848e38615037a13944fe87db14e1053e3258beb18c228ac673401780aa005c0d68189029e07fc0dd414f80aa06641fd809f089603540e7814f06fe095c1e6414f88961f0c02a8199013e0fec14081cf238e04dc00b81ad05fa068c0d4818901aa07fc204805703b2192c5f584f305ba15e433188e511d2466486d8909133a0874a2585db019e1ddc0a78e6f1b5d053e63e85fd07f6027cba081cf238e03541af8a6f0042053c1668bf704ea0cf47e8435f8cba22fc3fc80a70e1200843b381212d2d066602a8beb0c96015c06a8017031206b417e96ab0dce202c0cc835f0eee4b621afc0d52d561f0c99a9743217906665f584f3070e0d8c800401780aa112c91182fd0b8e1f0c1af83fb0502192c5f580570b225e1433188e71176239486d889511c607fc204838b0eee512c2ec81990b7e3e2c279825707c22c1cbb58017001208242ee862b0a361fac32045dd892e2fac3df87c10f5a1b3c36b86d514ca19ac45588610a6a03749d989850b8a03fc6f845bf8c96290c57d438b80aa112c91182fd06be0fec5f580570b22035456783eb108213cc1c583631d150d7e3258beb00ae1644bc2866311d2242447388bb01aa1b9cb55880b0f864ed41af85c520e90d7e32e93350ff20d7c643459181aa015c02a8beb2b965aac92445798b2a4dd409282370462201431e858e8aef16549ba9743024a14a42c7853f900a2b7a29ec24904860f8a28cc85d065906ee3258219037639ea272c02122aa0cd2270c1cf238e1b0c88c8231041248cc7d789cf28a213840b444bda43e16bc36d9724896304943fa444b9016015e25e880900aa56f4325844b096249841008057129e2984267c5b52fa9015e0e792af0c6657ac404908d0c2611bc11b820b041218e4ade92070ca600841fe805700c6183c3d486e5099a5f5485e86d918b113362ca8517199112c625e8055101256f40e784b114620fe463a80e2896312f402a81cf08de08dc9578633101256f432584b1193e5ae4a6288e7188a22ec1fe920721524d0c10044b180aa11bc1fc80d50e15112e25e8055039e11bc11b88092b7a192c09280a70962112c9308201144a298452c85a12fa9112eade8a31089512c61fc84b08897073c11b8125014e56f42258a25193e326c10085a1264a1e040c48a432582325a25ec055039e11bc11b84bd07f21624957863d041218cca7d8393291d12f602a81cf08de08dc95786331012192c05885890772080430992072cf6501c66a44b1839e31d4071844a881b3ddc373840d082a0a0a1f6c1cf046e04940538f77013e4e3cb3483ec8897073c11b861f1899111663a81ef0156004458395570ce20ea4488433b867647a220ac03d2da110360e791c71eee07dc0f786e70c260a2ca08827707e70014008817487db08dc3888047228502ae0f986150156002401e8b0682e7073c0b943cd944e450c16490b7057e09d4118833dad124b12169c74d202d06f6aa48a912c9905ce1188ffd0a31053e93585fd039e471c0f783352411038e124867504861a1c3cd83e281af41dc13c807f8cf24d54584405581c64b5c03f80d70802019c071805517d6524c5b78beb1542192c907926111ce2db445d865b0b6a48849dd8b670eee1844a8b91ed205e5b6a071c07f01ae2fac5a8920f11ce038c9128601029e0f34405414f97d62d440e09417194d038e03f80d717d62d4490788e7108e22ec47291b1192a56040a787ae81af035c96b81bd00fe035c90788e7108e22ec404805501c605cc0e087b326fa4d1c366820100d651c430892a7196e128c67940e381ae483c47290db248208040de807f299a239c42380550b6a4c9c0c4832101ae01fc03380e3241e06f447290db2482080450881c10c96239c423846f298a533445d88e3110a08341ee97bf067a29241c883f107e60b4c625836d069a22f2169c2d319e10cf621d883518e10c8661e8f0e837b01fc06b920f11ce211c45d88e5112a238c40480550c962bbc3d793471f0e01ac3d787790f661a2c36681c1128e48843678ae90482184457592a70e3216a4272968c81c7035c96b807f299a038c995846f092905ce4248cb081c701fc06b920f10120154071810f040205cc0de849100fe015406b880901c616d4325846f241e4ca40c4810f04025334a62832103aa483c47388471176)) (q (ReplayFast.packedGroup 6 0x192c33288e52362035c86d9243029d035e00b89c3032a5b4c59440559012035c02a82011f0e469402a80d71f0e524457740d784025d34404820101ae066c02a80170c96444c8d140d780aa202400b8201021e192c88980d7148603841158de517f9043e9308017021e2c9a19ed21f18610156100974d00a9087611482c080ab080402a821d067a0fe423687cf101246bc86d80170c962b343c08a431592035492185d90312128c6318ced24ee2afc0528ad501065e4c47a8ac10dbe147c233433dae9a005c0878a96852f192c8bc88090de5087602a82012e9a08741fc80d5052e0e0cb214297843a576430f83f90402005c3258297101227ac5fd89ef04de11b43e786d906ce58e485e9395040a3e9c2ca8c31186a4ebc350958722ad0a5e1fc80d5002e192c3c0964314860e04a62878117e6212caaf871b1d29087610081db08da23aa0edc1db1012053a0edc0170c961e0450381da8433035489f41dba98a2c8a0a7c017029d071676d83ea81af498460b40558402015406b974d002e4984605418f802e302c52e8c2281af080402a80d70332063a0dec7ab0d9a5e4a0ccd74d0401063e00b8ac51012187c00b89d913ae0fe43258c230f02290c60d80a12abe1854acb92370312068c010860b264a4b64bc786cd0999035e40480d70402015485288e521b606640c79241153d063e10090a511ce211c0c7864b07ee22440ca929c831f07f410093f1031d06660878b64831f080406a8c9916ca25443dd96e51689035e1008055002e2ca40ca97db1012308a02ac2010ad2015406b880903fe080400b9113031e2b3460b819b18da435c99e8bfb019e1654710418f802e192c3c59313158624cc8ee88d10cc6487c2ec85950b42303c251888f1825015606b820110120ee402a925b16b5053600b8b31043e305a06bc18f10120534100801701ae5b7c56640d7802e192c0cc80d7045606ee9ca8c3081af005c03680d706c620f206bc3f901aa23ac53c80d70ed1066610087bd002e076c83794cb2abe24bc87792b0829b05340c7c56904010536404814c829f270ca3c8b30829b080400b96df00aa2cc2070d261181d015e25387850bb101560ff8c98802f0154938801700ae01545f580e115e216d454988e511ce22ec0a68613031e32fc0a78c9513e21ebc66387770bde43248f6818909463224660418f802e015c5f580e115e24e4c549414f835a053a0a6c01700ae2fac0708af11526239c45d88e521b629543dc8055198a4a0464a814d031e32fc0a781890352068ca1190c51dda33020c7c01700ae2fac0708af1029a0db422587c31526239486d8cc52502325406a88e91212192c967864d0e7a1c2452187770ff218bc32e8cc120da57da0a6c44b0faa005c02b8beb01c22bc454988e521b633149408c9511ce22ec02a864b1986063c271814f0312176c54988ef106e238c46085b506da27943a28115068e148ca5d86930299063e00b805717d6330c0708af10e2632fa0a7c1cf2eae49cc62840e1802e015c5f587b900aa073c32591c701c2198c47288e7112a22ec0a786132a2649cc91090bd18a232fc366809f009a440c10c84b10a2a3304067937b1985053e325801700ae2fac070866311d2242447388bb11ca436c02a8a550f7233149408c9501aa00bc65f92dd0dae31443d58c7d2b9602643bb93770bfa06240d1890d0156330496288bf0e12330c3a2978081a309bc14b40ab839e1e72054d18d252608da040c0ab03dd013ea2c94db1bf500be05092c10c2a073c8e3962b0352068c0de401783fe015c02a864b17d600bc0a780810332198c47288e7233246c445d8017249602a40278d8123b2338c0c492a10f5d013e02b81ff005e053c040864b17d601540cc866311ca466447388bb002e46c49258b03009e1eba054c64b247a236200bc64b17d6015402b802f029e02040cc866311ce22ec4729199002e07fc5738d7124e613cc62380a50152328c528941919520624bb240a997d628dc30a81ff11b212bc8f68e0510a206240d287771952085c3d5872f07e902060a7802f09c6005c0ff805700aa07645f582fd038a2a4c1dc88e511ce23bc51c8a35233222ec41b9273015203440408ca281a300bc00b82fd00ae053c0e28beb07725b7c654865d1ae213cc39781ff152623948cc80a911ce22ec51a8a3911c616d42e3864b0f5e42f43bd87850d9e06ec10d818f019e034410e849b1949087644288d50c56148c23181cb263107165f5926115cd06662da819911b238140d2833c829f00bc00b81ff00ae01540e7864b17d64b047bb80a1096206241ff814f05fa071433188e511ce466445d93bb0f661ddc36691ed043a033c10c85f514da0dfc4ce84f284334b040d281cf2a2612c405380a11eee471c8ea84e502420a840b341c58b521684538804d19bd053e00b802f00aa4b040c481cf0962028430a80570c962fac0a785a10cc64cf447188e511ce230486d88bb0bb61ecc25186cd0a2a144c26585bd0e8a4d84651414f97d64984652402f805e053c3258beb00ae5e14b8d414f8c962fac02b97850cc6239c45d88e52362436c8cc801700aa328492592810f5e337417e877725964762027d2d3043100be00b81ff00ae01540e7864b17d6471c0a7809f06be0bf43099513210e3d2c0c483870cc6238c47288e7110a22348cc887f1176) (q (ReplayFast.packedGroup 6 0x46ec23088f0829f10ec927414d90120ff40378c3b002e4b5ca498b308237046c25f804501c1046e07f85190d4e0382085c6e7275e19b408540b180ea11b403a80b107ee03543e79639101a4bec19b8ecc821f07f4325821b0926478a085d3af230612d2070c323065a0b6c39840dd8ac650dc2b2407581ba07fc06d8075002e192c0708c330da2239c45d87c5021e0ff408d8d810f664e5456686cd18620e0c04f822b0216568208dc01701b6038403a8c330da2239c45d87c5021e0ff4472919901ba026c32581ad138201b412b8acf160e1ddc0e68a432eae30c2087c01701b6038403a8c330da2239c45d87c511ca466406e814d16620fdc4e0820306fa01b2070d2d101bb036c00b8c2300ea5d4466840db81ba036c3de8c3b00ea005ca318add0e32304206ec0db187601d486680170f7a2b7438d96b911ce22ec47291b12332192c602927303162fd206dcc3b00ea005c60e80db002e195460540db802e30ec03a8c1d2d7223944738895236226fc45d8bff0136005c32585a90e3249cc5f783f706fa080c59481ad159e532c3bb8ac523d61f62041c1890be2128c6de407580ea3b24041407580ea005c06d8c232926302a06dc075002e037404d864b029a184c90788e5233247640c488d923e21ddc06d40dd81ba038404d40dd80ea020c04d8659002e2144a318c0f03c22c9a03bc07711cd01d603a809b0cb2037492681ad0eee2364087811b1999043e325801700ea026c06e8659249a1ddc0d688d925a2036e61880db0679037603a8083002e03745b2810f1845037603a8083121e005c04d86591662483c4738077048230c203ac0830136196403a8613249a06b43bb88d901ba3b2400b8c1b0237483c06dc6d7147d01d6041807501b6043c06a864b112216d431081c907ee0df4ad38930821f06fc75d40db802e020c04d86591652483c47380770482306a03ad65f0136020c4288017026e035432580db241e23948cc91b1031601d468d40db802e483cb7c88e701b622ec9108c02810730ec0878083002e2b1461180170136275c0268c1b0c26192c90f86d711ca239c45d93b7031206b460587831495043e968809b0106005c325810f159a27ac02681ba821f026c04180e18c260372041cc3b002e020c90788e71176026c59482412442306a041d2d10136005c0418b31241e239c45d824110e5020e04d801701c2020ca318851067d038600b885122422b22041c0d50f7a07fc04d86590a6a005c325920f10a24b5443e8add11ca1ddc0c487092332086c06796cd01060e441f283f70dce43bc78f408390fa07fc325920f11ca466410d802d11d224244718465111a4b543bc877f0f7a2b7400b842f082e08fc05b82f30de203ac41583490662204c96786cf185e168404140df81aa56a206ec87d122a4b5206bc2f91ffd026e404805481075c9433240558402498402a864b0106005c04d845b182d026e0cc82010c96015407080830cca23a448488e5112a035c09b801713aa28441b68bfd087611b43e7879f22264ae40e184a3181e185406f84d501ba304486285b71e7a026c28840df802e04dc6098131022a3992041c0550106192c08d408381c2035c3e7846d01060fe402a80170c960db433294c511ca23bc5fd9199112a20dc0a78c3502a230c4087837d01be01b2087c0170106038423687cf01ae192c02a94c517f6053c61a815118621354100866511de20dc47290db112a46641b685b513de0354b5d83f901be01b4160843f04ae1b8436f839f08821a249e589d281bf005c02a864b021e0f3c313810901be431461941518402192c02a866511d22424041801701c253145fd836d13da27a423680d50dae290c967864d0f0a1dec39e87410e8623e456d88670c120544036973b04ae0df47ae41518c961994474890911de20dc1b685b5002e0d8438e83cf23a214a4619414f80aa0db41008347040a01b436682c0821f16d432580db02a25c6410b4083821e08043258055002e038433288e91212239c45d88e5112a035c1fc81c70c2a053c1b6818f09aa0374bed8781257249cc0c484a30f56020c366891b17e9063e3e7846d2bb20fe406a80a701365f6c3c092b90312128c0c787aa829f192c33288e71176053cbed87812572062425181bc838f015450882010c96005c33288e711761f3c23681c726865f6c9398189043a2fca0e3d3431805070e9c488e6831f1b34bc6414f8c96199447388bb14224a3206ec5b50c96037438c8855117a150c39e95fc81c3015400b864b0cca238c88080e1029e327c4598c16829f070c0c780e1145e080432580550cca23bc41b88e7117604440a7933e8387192c02a866511c64404459818f81c20804325866511ca46c400b818f22264c4a070c0e10c96015408dc66501ae0fe447788370b6a4fb4035811b03dd053e0e381c30b6a1e0495c93430f5651bc36a8a56821f035c10080550c96199447288ef106e436c2da93ed00d65afc4f940e181c20154100864b0cca23948cc801718461bac03690db01ae0fe4474890911ce22ec9398a7904ae1f4c12b807f06fa57cc36688f70b9653ac384867f29fd03864a4820081af066406b8017040203845939113140d0386100864b00aa199447290db029e035447388bb01c2043c1fb9241052d043eb21837d03b5038686d9241002e284459240d78402) (ReplayFast.packedGroup 6 0x530203ac80900fe087421d80d5012a11bc03a948d0742020c5e5922b177d01fe0ea821d0876035403f83810106025c04a846f291a32740d8807500fe02b44cf899b129502b6237807f291a0e8404182171296090cb3d8a20812b087421d8075012a087421d80d50405025e0ea80df08de1234115846f00fe123410e80d500ce10ec1c0808300ea071c0a6828305b60a2c04b803d015a00543884097a91a022c04b841500361c4216dd47527561aec4034283843a10ec03f838101060a0cad784251296001c07a9667064d08ae237807f15be029c10e843b01aa0e040418075029a252c6fc86e7038e0b6c145414d848659ac141899081bf0874242821d0876075406a806700fe0e04b1c8075029a025406f8b8283ab01fc115821d01aa0e0404181d52996027cb34833d063a03bc513801507e5075610e848500fe087406a806708760e04041963903aa073c8c6948d046e049419f41d580fe08ac10e80d5087601d40ea8202867f029c090840d038d0cf603f822b01aa019c1c08083013e5f7c9c08485100e54549b190f8866f1964241433186ce224a160c0a32e550a5e2dd95a484e714a48e4426f8b5e5e02101c07f00ea2efc5c18bb30c925bec589822b040507560ea9463172245045ee40ff822204545c640198032002c07f85448333005c55b411b8c26447c311960f090501fe404811b00fe020c0cc837d2c422af212dd13b05c908f63ac900084532bdc8ed8aec81bb29d406e842c844b0244b0f421b811a1e9203fc07f023706641be811b00e907861f5817f07c506f64739401142d037e04a96fb176501fe06f807f08de06f42da864903320df4041866311ce22ec4f881e104ae03542da86490cc623a448488ef106e0db411e845883c32ecc1b684631fdd06f606f819900fe11bc1be8083087608343e795bd2f7e089447388ef11d222ec4238837121216d414082e7292633c458996cb04e5037e03f864908de06641be808301be2a549ca8ab503c22ac40de84632d7225bc47341e1927e11bc0cc837d010610ec10687cf2f7e524c12d8aaf052e1b7c16040dfab7a037c5589463155d01fe0cc837d01060cc403f81e12c42086a03fc199010609bc5c294631706035412b807f0c2608a2137c26f2cbe2ac203fc2010c9e01fa137d2db2d7108a60d6936e80ff095c1be8083040201fc3c095f30d9a09bc114433183320df408d42db807a0a0a14bc46b2d761f44761839f295509be0c492d8844b16d4a5a421d81063c2210dcab115525bec55e41e1952a2c545909263161906660f0932b0106046c0cc846f092a03540e3c075038d0786041852683b711bc4d241bd83c22aba0ccc0752259046e0419788812b076ca318aca8107202404180750106046c03781bd0006085c1fb83fd033211bc2478094842f269ca3189c4812b0254a4680f50362252cb3d8f98833306640ed4095870215144a5948d000a096404a942f1e7d07565e18bcb0c924e520dfc75f1e3d046e404808300ea06f41c081d501aa085c041811b132626444a5800704c203d429994f68237085c08d81bd070211bc041846304de0d9c0df421783aa020c896811b07f2086c231826f042e4bc210dd7151619085e442891724e50756201808303aa046c10b81cf255e11bc11b86330c7a082424681bb29f60eea10bc11b010607540de822b042e2efc5ee8b912b164b7210bc64928c6080e9ca8bb68237020c5e58b970406020c06a89a7134606f41c0811b08de1c44003826101ea1f8208dcb8502365ae2101c08317962ecc5cb87832dee1ed20edd4931795070e0ed83f707f22c3a0dec809010601d404181bd01b6070c1fb8aab131e2e84b5c86490b6a07049fa88e311ca4eec85e86611092080444a877f0ef21b3404286cf00d65c0c30892a7173a128c38c83548387020c0de81c7038601bc00181990726020c244848f291a0e847804199a8d206620f0cabd28c62ac206dc1e107ee0fe45a080db161d078603a81db83aa2c845899463162907561fe81c7972e2e84a318b9483872ac45e584cf176506fe7c988e12a9a55247da900b069639520dec48f06ce4bea0ddc5891765063e8a88f3a81c3360c0708d7d052a3afa0c5c3d32881020e404808282f3154c639414d961e053458641518ce20e920a7c7712c81046e936926881c3360c148828f1b19020e041811b01c2053c3668201257e4292085c5a10b6a2ae2070c20101364fd45d04083887611b4b5d87cf0236020cade8a492d020b642018219073e0f041df83bd01c211b490894a912ce18040ea85f102f2291a070c43b2d020b6c23696bb070211849088967014e1d2c30081d50cda47c498280e0810710ec08d80830c26042c65a83f90236053c5fd949317d9042e236915102164ebcb2092450ff5053e36c836708f5020e65a811b029e020c5bf8b910c925312041d1210c9651e4a51920f298a1ddc4728bfb17e647b43088c1f17ea16a4041414f961a49dc591414d88d209bc977411b800610ec0a6820d08d6046c32d87c9031d046e0a68003087629243e7818b0cb25a0416c846b2d7617341be83f7244a484ca5491bb02a21804305930f0d0a588c7b5825902363394196414d9012053c001806f029a06665c887830c925f5452193bd0b2a16845c48b8b171a184426a8224831f10c40c5c3fd07ee48fc00141518f9e)))) (q (q (ReplayFast.packedGroup 6 0x49cc1b7824d123e21a40684055801a1854ade89a303b5013e00f81cf2b7a01d4036846f046e52340dd83a104a23efa00fc3f9039e007c91b8014803f56f403a81cf2856007c1fc885701aa01b400a838721be0e246f4804e8037112422840158036005200fc005039e56f41fc80990352187c040401b839e56f403a880900360fe404c81a90c3e111200dc00d039e4abc31995eb040211bc11b80752b7a202422880090016001c1d081bb0f3e3b8c0c48e931f6e010c4a6935925ee124c1dd4015802a073cade807500da0764404846f255e11448c68237291a18cc0dd83a10036184c6ee801f07fa070c04286e7049a3dea00fc00d134a59ec114401b801a01d40dc879f1f323a4c7db8262802b00340e795bd00ea01b406a885707f20804404846f255e038c8c685250e2215d4a4684950c6618f45d386530712170c0858fb7273e062439b932529c2118c5e5400d801a202400d801517d6005c4f0401580360154006865b014e127c4c689bb134e007c45f8015136e26cc20b95de803f007c02a80b10019007e1c58055001a196c4d7849d09061ddc850401b8036047c5f5800d00aa196c24e83ed003e120c3bb80778c9610e200fc055001a196c46383f500ee29aa00dc9af00360e2c00f40b1918e44844d9401f8942003402a87c328d607ec22f401b935e0054a8292b2802b015414b80a6801b202c006801f0036005405889c5002e30ecae340b180ea01b402a849d0d02127c33980b101fa040439c89b70da2239c45d89f124e6267c4c980d507ee0f343d990430d9a541415697a2820301543408673020103f602a80a7093a0034340801b0ce603f2058c07500aa029c24e800d0d02006c33980b101fb538c07e86590e664732058c07500aa1a0433980b1020319641e740b180ea003434086730e720404058826a820301d41e680958922100a02ac415101601d403684250e36015403a86810ce61054399800d00360b8404a83d10706124420940958d0201d400d8055082a19cc39982e100da1a143cd80a7001a128424f94e9012a3d5c13580d52105025602a84a1093e029ca74868100ea006c20a86730e660b84212806d001a19ec00a95ad01aa0d8c2e48f5104fe099c7cb88eb068a201480f405580ea1a0433984150e66109402a806d001a006c08080fd0c92029c24e85670b6e24fc04a89b2820301d400d800d02021a0433984150e660f6403a86810ce61054399801b001a0404036849105c25fe2212c055082a271202ac41500a9105e47788a1245226ba20ac809082a007c00a800d00363d1485288ef114247844d7441590122fac53d8beb002e5d344f0441384ce0f32206c53b17c1100e03a896100d90fd64be8beb12c90fb649f8beb12a90f6617083d180ea01b4006867307762a2406a826a879f1ccc72b43cd8d02006c170832a877737ec194c32900d90ee67ac8f65076239e21cfc07506c601b21c5c9af06f624fa1c0c31126210df60d08f211dbe472c778432b8656534c03641d587261e24918872d2d39064622b92290726225c44f888d23ba064433241af8382500a054c7ed292901de03b97a680db0754036801706fa2ff405481ae86fb30ec03641d580da2fac279880917d602c427940a997d60df2036c0a909e6117403640a981520e04234806d873e2e040ea838b00d9075640481d487170e2c58881d5077211b45d291b907b22e8a1dcc1d5101201b41dc971510950ee6324838b16220754054838307fa23ac5d187832faa520c3ae8fee873f0e2c58881d5015228b422383fd08de0fb21c5c1d501520e2c1c0cb81070228b4404846f00da23acbea8ba2871707048ce884323ae4d1c490888b24e61ecc3d792f100d6212c366925704da0e0caf841d583aa13cca0e8b81070302a42d085a90b5e2eb45d5921d1751075623c84f28323187430d841281532ab40548bab0b5652c447191010322474c5c04191832213cc55680a9175616aca5888e71176202403689f1174649cc42583f701aa1c6439b846f15362e94231904c83232ab40548bab0b5656c4a5840a983aa2ab40548ba927265e9a054c47501522ab4998873d101619740c887090b6a550ca5d41d583aa2ea41be806d0c9202a48628aad132e26542da94b511ce116c45d8b8113e2049c0948ba3181245e41c0437d901213ca0eac4f3155a16c44248b11145213cc32494b511ce22ec4f88ba307a2290a054cbad01520e2c55685a3162219a447388bb09e60704404806d109245e45018ba903aa0df2054cbad155a02a44ad8b8081532eb41c58aad175a073c27995bd174a168c404846f00da02a4a3194b51746239463f83f921b60e04b5f81ee87172ab41b685a32f2211fa055c0ab045a1c421c3c0032c250e0610084f286fb08042798beb175d05261ad8149042d0d8627d85090c1d0d7e5f58bde86ab196c3c987fb09721ac21a4c65b2cfd0d1e00b89aa867f28dc5f5899a867b27f45f5899085b7091ca1942d381e214b43db428397e22fac5bf422b861e4ffa10ec21d202640643a7901a843b08743ac8753203d08761699014842f36743ab875d212505263aa875f212104ee0a4813b028638420a4ce5b029236fa101c3af1d690756a388baa838f093475b414da6622f1a06fd09905c102b6a8d8f50812f449c6fb40958e360dd43264083839e4f0a03fc21105b2) (ReplayFast.packedGroup 6 0x11ae395806c86470c8c036446785ce1cca228c2e708a1114e1738452889b0b9c226437f86fe01b2077c0ef00d903d607a806c85b30b640364465a66a01b2230c72f00d903e607c806c88bf2c2c010445b85fa1b5c5ed42e99a3a351c1748d3888b3057c942444b81ee0e1a00dc01b1e9d111e00b8aaa888b52341d04253aaaa094a17bcf211d6e0bdc77840ab8e020202006c00d01550b6e00682da810700340414441801a544221fc00d284505ce0068172887b0034272402f801a00ba168c00d05a110ee00687748873003495a442f801a5f82215c00d23a910960068fbc882f00346774415801a1c9a209c00d1e5d100e0068f4087fb003429b4175801a05d2044c00d01110fe6006969e87eb003499b43f3801a41f21f6c00d22ad0f66006930487a300349b343cf801a54621e6c00d22890e2e0068d4a870f00343884383801a1492170c00d27b50b7e00693ca849b00349644211801a48ca0e3c00d24bd061e006920a821f003487140e1801a439206dc00d2169029e00690b2810300343444021801a008202dcbb9002e304202ac05507fa037a02ac80903b2015406f83f900b6036cade808117f6072499f920f224204244728c6523320284087408183b2015406f83f900b6026c06d95bd024601d4036808117da07f489087991cda3122040c7832d8a560c499405b80ea01b45d08b950e3619246f040558102029c140807500aa187c1fc805b2ac255bc6da405b8db201541fc80a72081015602d849300aa0204053828100ea4bdc070948480ab016c05380810926015403a828129a209dc6da40e185021b9cb32915100b601d45708081014e01b4249848b03de48dc84b860701c2534c8b693e505be0b840b4934b042249142de961481c301d440491e68103016c249805b0102038405082810dcd03869fb82812a8a4e42040c07500da029c02d815f19960034140805b00ea363c33695470d5a442ca5b8eaf0cde020424580930486056404380a71cbe55dc8a288090cbe1f3c52095792751029e248805a8103057c542405b81be123c140807500b61b9c0508081070e40e42de8170810301d404080df07f20a0402d921700da37bc05f966505c1016e04080df07f20a0403a93a7001a020406f83f902460a0403a806d030e02fc05380e1014248cc2e9805b038e364412694e51e91071e7bd907b2001061e04080df07f20a0403a806d29e6061c46e8b7102cd061e14080a1038e3642053c00d0102037c1fc812300ea45ec05f80a7010e024c91991450ba6061c21589c6814f0a0403a88dd16e205bc2ad87cd298d0206140807500da020403a806d0502037c1fc80a728b206a41c18387a30a40e437384d70abe156c7ca43838502037c1fc8075014e01b442794e529e90dbe0068ec4810355140404187801a07a40c340ad80ea02b4036433f88e63cb475c43258e760caa15fcc2717d62e2a114d41d16fd077673884f11d69065e7388eb507663c5a081d48d074a10da06fc39f2ab9013e6a488fd1a25006e7e583af1f75000e24882bf00ea035400d912700da0cfc0019099226e037c0cb8de707fa013c0d0810303ba0294ad041dd960a17147f882f91c21065e15f807500da035400d8003064a011c21e95e50341037e03a82bf00da0684001801b03b203544f3807501bd01ce9808eee800706ec0398201067e000c24882bf045201d400d81dd00da065c6f381ef014a532c14bcb050b8a3c3a0cbc19727ae541c14b4073892201cc15f822900ea035400d912700da3a0422881a12a0e10742478347852e3bfc1d88f16867f01d406a801b04c6001c132866f057e4c740364073803601d406a833f00e601d403681a1057d0cfe00d80752fd6001c06a93f903ba01b421e8491091e4b946f94325a80a29cc4f342f59d3a40ac1d89066857f07742478f12820701d48b697de809f006c03a8f9b01aa040ca6191f9009e1c5a14bcdc505f23a2200dc01b04530774247807500da035422494b91e25006e24784910036077403a806d1eb63ad420e822884a30ecc74e41bb80ea06ea114c229143e09447fa82fb1bfd094617a8e1484532ec4a0741fb9a6e34ec67f401b80ea006c03641dd80ea1cdc0ddc44900d900ee01d885a8247048c0dd8a3703ba25e44d58017290227720eec12303760d1c0dd812313ba077453e8a37135649849078a7711ca239c8cc88bb220a5d6c2f741dd824606eca498a3683b72fac4c541c3987e427a0ddc1bb0246064419f41bb97d6091c12489a3086e50744c541a9864a3d4403641238246124403a806d048e090c7c08683024619d403a806d08921cca091c1bb02460924122849316e5048e123824300ea01b4a2c8f510cea1a0c40487390abe048c3439467035106ee404812300ea01b43438247048609242458f510912519c57b41a99f325d4c19b94108247202409194b300ea01b434182470cea092452787330e3641aa091c07500da091c121848b0912521a080cb7b00d903f633694bc81c718c4a5640d1801a091ca0540b189ba048c7fe40a7a6b2098c04cc0430775020613b8e2720ee0184a618f510ab605ba027c245009e09da02ac013010e01540f7404f80ea0ff41c194cb013e01540278a272c025e6202ac00d001e0fca027c2c72f360afa00fc1c103b9005600f95bd00ea01b40278bb3002a01541fe8b970db2)) (q (ReplayFast.packedGroup 6 0x3fc20a0cb87150e1ec4606410f821e362c30581411af1051e12c832c821f043c0a3467b9de24cec6ec465988c2159a32ac0171731194e1e684348c17182c9ea8d8a80e701cc32945f19a9e1902039c48f01aa176c2f880728ca71fb4229407380e63c4a314cd031a8a356a305d3d51add17c63fb868720bd02ae35c80aa8bb30ac432a45cb88e21ada114cbeb0451113e22785f08843005c55941f9884207e2227c65b0ca50ee60fe864b2de201520a5c14b1fea3fcc3a68ff68297589c3a8875b20c1050e03a844e8283050c09e8d72821f050408741479b86052c0a343ad87720eb474383af1d1d0eb61d68fea8933375c7358e76889701d462042039e2e080c77f40ed806244e42eb88ad105e02cc076444981aa107c0c283a0884b42147c183af206d0dbe5e8941d17190d762d485a106be090219ac5b50b422bfa130d37517d6085a120c5a90b42337a115c5a11851088668c8d11075a348208cc0d509e219bc115409ba4c22e1a04bc189139502560d2802080ab015402dc48f01bd015602a80d500b630ec5da405580aa005c02d80d51769016e02d80d517d62efcad896b880b703545f5805b165e2ef202dc09508ea035402d825d08e2110c5f5865b06e6448423f8bb7231e226c308918b1625016e04a822117d6035422b9229238a226c44f8bbd117647743d786650eee191c02d91ed24422eda04ad41d00ab035419a80d506de112460b8055164e04641308ac310924fd460782411829015606a833501aa015404d8b8280ab046406a805515860dbc2248c170c26196404b842518161f3c5c1867b06ba0254314870915b910961b7840915e90dbe06a836e8233035408c836f80ea0cd208cc0d518220dbc2248c171706098408c8ac286df035419acc0d17d62e0a130c0d500aa2c9c03a8b832d72026c47288e7137e22ec02d82410dd21eca12ecbb317d63252087d3d51b8604e47014103821e201412e833502060984b408017084a1c2c269936d06de0aac3754425821e201412e833502065a0400b8425046d0dbeb40836e884b073c200836fa6da40f2081c10f0206114a19ac493092a133492e860b0c0e2924adb845284bb201408780d504ba124c387865d1015097606a88050486098412e838684c3043c4028261048650a419a836f077642e4344842501f90cd623c9681002e1aa437787e904ce19742ec8499008e30e45cf8be517a62f242d0909c84c3090c01e838684670fd419a8020821f043c1308232821f043c1bf831701f2447c2e5856702ba201411a432986d62f42087c10f04b208ce12186f2821f201440585d910f6112c230865d01f2005c61b810f01aa447c2b5863d0466073c203936d2ad9043e2ec887b089611843e1865d01f2090c194870b021d112e3e184710202110c225460ba4ba42e430583a5117e21ea081c8050bb221ec32e80d500ce11341068103217249741d28607086e07e60fc85c88207124c081470f8e021254a6e85a2821f4304382800f000e082c3208607021d1c2ea9b836e889729241e491ba86df0484121844b070e523402583bb02ba0dba379c805070d176629485b9293e19743e1823904161762377c6a90d850876a9094c0842f16bc2d08bd8829308740a4875b042d0f4633b852b07a11bae7fd8e1905d63f322eccdcf048600841fe804b0ac9116646785d885cf0b9c22c42e385ce0b8a192c2e706491b96173949a8da70b9cc0446c385ce451a03fc2e729a101b603f806c86930d2403642db85b601b206cc0d900d9025e1738096803300640364441888201b228cc51900d905e60bc806c80eb01d40364117822e01b235bc2e715351ac61739284887710ec03646a585ce4d92349c2e72aad1a2617395648d0f0b9c9cc468585ce5cc2340c2e726bd19ee1738f668ceb2b3c0364403880601b2339c2e7199d19ae17391108cc30b9ca44465f937a01b232bc89d00d9195617393ee8ca70b9ca6a464f85ce51fa318c2e71c0118ae1738aa48c4b0b9ca614621967e01b230fc2e70f9917ce1738b008be30b9c76345dd85ce44da2edc2e727f11756173940c8b971cfc03645c985ce46da0a9c2e702a516feb99806c8b570b9c4e345a385ce29022bac2e70ae9164617391e68b1f0b9c4b6458985ce491a2bcc2e7131115de1738f9a8ad30b9c90b45459dce01b229bc2e7230114ce173917c8a4f0b9c5a342a385ce0a8a292c2e7224d148e95b806c8a3f4e6c036451b85ce2b82279c2e7211113c617393dc89cb0b9cbde44e185ce4baa267c7c700d9133617393e4897f0b9ca2a44b9ae9e01b225ac2e72c31129e173965689430b9c46f43d987b201b224fc2e720711276173955889370b9cab3449585ce5322249c2e726a51246173873a891b0b9ca5b448b85ce4d62242c2e7251111ee173918688f30b9c885446f91b601b2053c0a700d911b6392806c863f0c7c0364317862e01b212cc25900d90986130806c84d70b9c1354313862601b218ec31d00d9110e221806c86170c2c036430f861e01b218ac31500d90c6618c806c86370c6c0364311862201b207dc0fb00d90c36186806c86130c240364301860201b2183c30700d90c16182806c86070c0c03640f381e601b212bc25700d90996173826484cf0b9c133426385ce098a1c4c2e707110b7617382dc820b0b9c082432d865a01b2193c32700d9) (q (ReplayFast.packedGroup 6 0xbbc712432386464e84196402980523cc4a9742f38486091c0d442e387d21a641d442cf9fae0d147d6429d8b4a16cc66c420188422b1c0e48ab3053a4efc88088e304010a762108469158d08069078ab2828711440a1419d8f9213920bbc4df1ff9056e7068dca81bf019c81740b9a78a2fac9d1407b82ee037c54b80b9154e01ec54f815b111a24a405c8aa72b8a2a7a03dca9700f632d455040b9901202e20bbc0171529037e03a80b9954201ee5f58a94803f117400f4071855e50a2015c02b1a4900d62ed8314805701c41558a19062a010c69485331ac601c418a82ab0086099c3378a1900fe0ef403d82e31a3a15e4b148da30b9a000c42094211ace355468a8d611a1a05dc6ae82cf005607647d48cf88057125c01a802b0172229203dc6390c6e20a421a4071855601c403d80df00aa0c4c6bf86850402067411fc0550ba2174c1d28364840317442e983a50665067606f82ab00e20c4c1318007157619bc17995031a39037e03885cd0ba60674b9e80de833b17442e6849a81bf0aac03880df00f7122c18b4071855617340018841075603541e983bd07aa037c18b8e471a3a01c45f58d671aba50846828d551a2a163c34b820118be03940bb8cdb00f649d2038c6a904ce008c2e68003108208fc6ae94211a0a355468a858f092e2f6c5cf80b702ee01c403d819c81bf18b42e68003108218d42b580de8007000c69380d5223e0a7414d8d24853b129c2e985cd1a4e0354001804b0a4a0a740dc85d108860e9c18e844b0612347489180550d5e1e84199875b1ad620146a083411d49129e2e985cd1a4e0354001804b0a4a0a740dc85d108860e9c18980551a26350c1d887ed1aa10a760018d2701aa14943ba41b7a6563e3a076c5cd1a3a1ba4264877880071d5c00140df9ac6173406f942117c1037e682853b1ab9000e0db829d000600f406f84b50bb218a206fc1b701be0c2468e844b11fe428c076449b8d5a1e8206fc003007a037cb1e82b11ab1037e00182b51ac20a746a3875b1a61000e0018075094d000e2fd86030a221454851829d036e037c001849a894f428c0db84a708960c2468e80ed0bf6180c28a86a30ed1129e8518fb90bf6180c28a8d590566101a24dc5fb0c0614543518511214606dc1358569149a3562246c4431015000e351826b0ad22934314800318810d9667d8d0707623402199cd171ada0ec46ab429d8c0617ec14e85150a360c4c693429d855a123430185fb056a143c0b28075071903b667e8d311a5614ec07641b78c0617ec0db8da3062a123428a41b781be180c2fd81b700ea01fc27886a30a2a028cbf741b78086180c2fd81b70a2a1a8c85f84f1063a3c220dbc0df0486180c2fd82b5203a143c0b094991a3a06dc158829d0c06181430385fb1a160d0c69e41b78c0617ec15a850f02c2037cbf7831d29323474121901d1a8e134c18e96770c6e18b43fc83330b9a06da199c3331a1d06de1b295e681bf090c2e685d30c0617ec2b285bd0ee2126c06f804309a6176c03f84f10d461454b19848d014a00840db80bf1a3a129c1008220894f35a4176804e81bf126c3b88565048618d42e886030c5a17ec2b584b5094e122c01e8515149a0b8439180df1015126e3b885650b7a18d4301862d0bf6035424d856b0b9e14549fb87791a3a3724404876c8b9f03542e782af0711173e35487791a3a173c37d86df0cc1126e06a87710aca16f42ad877f09360abca2186e88eff15942ad804301aa1dc42de82430ba6180c2fd85150f061ba405f877f00411e0e15683888eff58ccab547799a0a0bac6a340ed8b9a33f46958d351a2202dc07647718c6a18b43b8856b08c21dd603a880a8ee30c74693476d848600f43b6877128860c5480e8d1d1a3e0ccc68447718c6a18b42b5844b1a4d1db631a862d044215ac69380d50969159631a86030c5a17ec2b185650a22143c24e831e8ed31734bbd47438e3e2d42110c2210e86134c3abc0d51a4d088668c8d2700aa286c22684530442344420e83b3034234d43fb8d308e87510c0d08d308e833a0c1778e7c8e7f16a42da8ab687cb06140be83e48def01d440497f48ce7158437b86730e6a1f948b045618fde1584bfa4383a91a10fc1c1473b9a5a34bc3a98d328e7342c44ab83f48c17181c30185d30c151cde2fe860100d11cce6ba8dc08e5f5fbca458561017a426c270c7e50ce5109e354804704cd041e2668427099a138408382dc8e5b1c7c5da472b8402329a0a8c26304ca00240a84727a4ce3fea2ccc59925f1007e0e08beb08fa5a7444b889b113e221445d884723ba0fc43d996b90d16007a392cc85116206a238fcbeb0e3e070c557471f97d61c7cbd68b828e3f2fac8e085a90b6a16bc2d08bb9155e2edc90e8bba84db09b471643d18cde0f4238cc2ef10c51c5e40488d28bf317e43874715aa1e06a200ac01700290d5639483548717048c1c540ab848e02aa058c087016101b6221806c8177010c05d471395120c9a388d50300e91c3ea2c83228a7b14f4091470b84921dbc04044158d061052379cdd500a90f6e5f583da82eb048c0ba44cfa6ba133a21dc46b087516ae2e985aa865b37bc19646eb99b22fac5ec46e99a3a351c1768d628d6f06cc1f4468985fa2f220a3c0fb028d1a1e1ce84008c1701a4010413d9a3a358c1788d38827704ec6ff8e51027a) (ReplayFast.packedGroup 6 0x5d220a0c1890812050c3f987f1089a006c02a80d502460e4c8fd840123b62e1c8df902b20521d6c36b874d0db23f8c5e6902d0caa17ac1c7880505be0dfc6cc40b180aa115c85d40ab802e2c5a04ac09503fe38ca04ad571170d01f60d580948077010c351826a804b4624172401b807602c402d801b01aa202c0338025088601f416b8399090236dc1e286792b9e1b8a03ec03b00b6202c01284430162006c35c86e301aa10048ed8db72b9d009602d880b0fe60354620803b0162009400d844d083a107c20c80ab0282048c56d807d0f4e1ea4a858713082e193a0a0c03b00b6113420f80d500ce202c3f9801b004a02c462080ab0c82107411086b922364c7c15c82bd0b0e15ec0b740ab889a107420c86050afe446c15c8f808077016c00d80d5074600ec620880b00ce1fcc0a0844d044202ac20d8adb0c0a07e20a0c1e5002e006c02d80d5016200ec033916b03ca05041ff82a7057a073c40584430fe63104101802502460154596936d075a06240f582e72bd617340d28483068e59b428184f90a0e00840b9880302520cd4804433fa3da037a0f2c05b1016110c0f24241978251a45c341e580b601540128203067d050602d80d5080202c201dc0b100b60354200805b188202c4012801b01aa0e9c0f581e507860ae401d86e3102e59b435c86bb0b9a286c2bf94050e26106c172403b8162016c40583a707860a9c15c81e503d607a43f980d50406009402a86cd087a0f6c0a085cd034a120c8f6803b0a0e140c24282411006110c796842487b7062406a812307b60cdc1d4443d8312202c3f980d502462faca0e82a324e212c422684b907b60d7435f90bc87b7471caf581a508790a8e15191ed00e627d45c543c381aa0ffa1d3c0d500b602c41ff805b1016080c2f780b1004a015415c83ad24a20e9617e93e08283035408f8140874746fc101c05b22e502c610180b10ede28ca058c05b1016080c06a979507460e9484b91db083a110c33c817f0fce1fc4012801b01aa1b8c05883a70e2649f48ac844e874f035405891510af20a9401d43a5804a01021d1c20301aa00941d191db00810e8e02d80250fe2080c221841d1f1e3d6a1a3d09b068d0e3e058810c868f122c193429782fa273a101c2970fda0094101429780b6202a058c6150c2206d2039c5a9057d00eebc784d50b76048c01d81b101620082012c297004a01cc02d80d52f9e00248a8848d074d0806aad941d04010bd6a0e91c5150d0a5e039830906260a7c159829685af244c403402580e6035401280472f9e0a7c00d920506260c2414bceef1dba0cbc76540eb80aa2f041c987b311060ed2012c05b01aa009415983fe804b01cc07581430fda0094a50805481d701cc02d848c804b0c4c18e844b0612035415a8055052e0bd46fe80b70de20b5c436886f10e215b4887882d10360d1c6bd8e9f1d1200940a2911d01d63a5c29a853927fa3a621a3c055061237f418e8297016e112c17a882700aa0c7414b802d08960bd41848dfd016e0c4c06a82b5068e36cc7fc9055028a03ac29a853927fa41721a3c31301aa01541d88fe3204e447c14f832f1cfd01ce02d801b00aa0354272851b08a6177413584f100e61fc40038df307860d1c17a42978aca3712128c5110a1d006e00d86a10d3e1a8c338805501aa1b34128848f07fe1004370880b0fe6120c1c7829705fa2f6c5e985af07b61ecc85e9271122e187430d8bc926da22348d342979016015406a8645052e114485288ef11420e941d1836b075911469ca8bcc874b5b1c221438f81aa10040c4845101aa501433782fd17b62f4c25385af07b642f493886bf089a0b9431042978f620152128c69f0d4619c406a838f0d461a7c020c19700a9006e350869f0d3a1a8c338866f01aa4cac2c7801b101601f412886e126821fcc241932b01aa425ca02829706fe1134a818b4d231e43440208dec852f0354a0282972efe1a0418c425181aa01f434f858f2656202c35186710dce09441c7d0970407080c02a42e7866e14ca128c05501aa28841d183a50886060c541838e8037173c2c7869f0d4619c406a807d0b4a062400d82512656113406a807d066e0b9c1bf853388a2129a173c6e71eee0e32128d32b08e5006e06a801b00fb4cac15c83fe803703542e786710d461a7c2d2940500aa106c20c801b0b1e0764350869d0bb2110c1288ded05e20b9c340944f0a66058c7228f6f1b2601f47b845d9a656202a2e7c58f26561a8434f86132192202a2d2c05501aa3d1c1d18a208b1f163c995869f0d4619c433780d502460154170880b080e17ac0da81968b1f1a7c35180552d6a065c101932b0d3a1a8c33880d502fe59448ae8a530d66123219ac10b17d60cd22bcd1bf083223c22b4cca50b4a2b9a2b2ce170762381a29dd0211d1a0ec47f444e5856615a2175c05505d60be42724511909a0152287c055170e498454344e59fc2143c742857709ca3f22287c3ab07623f247e1815109cb0aacac642219f1e114c22687c9233e3e0411085f30ba9129e5e981c30d69126e03985db0775125e010848b819243da228cee300a90ea602a8ee317a50cde02a926105f90a8e02a8ee3150d09463e4805501aa356c7ba87ed0fe6419c12883af205610740bf841f1bda0a8c22789cf066e456a0fcc41b083a07e21b2c2490016007435b43339fae))))) (q (q (q (ReplayFast.packedGroup 6 0x2c2006c001001a013c18e844303761fb402a80d50802025c020402d809e06ec22187e70fe61fb40f5803c801b000402781bb01aa048c006809900ce03d41c3400d837601540e180830401000601680010fe2013c0068326807b01545f58b1503ca4944344400d97d6013c22181bb0fce1fcc3f68055001a07ac58a8ee303ca01ba006c00d0386026a006c04f037603540918055010600341c3803d008e0964945409b8376019c100402d80021fc402783270496110c0dd87f30fda00b40a08055002e192c0a6941b01362a1c1c98483272a0ed47838881095e47743688c26829b506c60c4141849603ae027844303762f043f987ed00aa0ea424180eb07261b5c1da8bcd110212bc8ee86d1179d00b600087f1009e110c0dd87ed003603540168bc1162e05040da81191d51051602781bb162e110c5e087ed00aa02de0a092512a6900b60278443037600b45ae801701630ee460c402d80021fc40278327049606ec06a801b005a02c402a84550726221ca2240b18802118cab6402d837602aca0d8b2a80031fc40278327088606ec3f987ed00aa0624000802d1416510429a80b1032602ac5958b5d2a2e459498b807a81631fb4027844303762f040a08b16805b00b40dd87f10fda006c02a80d50f121004b25402d97d6013c22181bb0fce1fcc3f6802d016205cc344402d83761fcc0b78b1e800300043f8804f064e1fb40c485ef0496013c22181bb00aa01fc0cd802d178204649188393123221fc1db402d80aa062403f819b0376013c221941d016e2e149b6802c816f50740dd8457005a019c646955a805b073c0dd81890fda17bc3f887f300360354ae78841005a201404c8f39029100b602a9309089200b203fc7ed0bde0bf403f8bd2805b0624752875b201a0ec47f340018fda062405b85ef0fe2013c19381bb01aa00040e78f43028a3ccc2eb807f00590516ae78840823355fc02a402d802e2f4a000c7ed031202dc2f787f1009e0c9c22181bb0fce1fcc00d80551bc63d0c77d802d07623c1478980011e66175c03f8a8717a6025408f8e7a816f1fc40278327037603547748efb1e26101c14d832f1da902660dd800c80ff013c221806f97d601540c88bc88003035488f829b05620a04221920303b217bc42093870892138c0008fdf0c82151c3af8fda800314d405b8001065e367a000c14514020002033c06700a9013e0dd844d023201fc03787f10fe61fb404c804f00563462027c6350b9a03540fd85250ad6428c11f82f9009e10346a4409981321f9c3f981f882873c1ca0e8bcc823306ec22687f30fce01bc03f81a1023234640fc411980de04640d04099834201ba03fc06f05e206ec3f8844d013201bc17887f1286a01fc0dd844d0fce1fcc3f6824b00aa126450d81f881331074a1a407f8376113403782fb04961fc43f686f280df01bc0dd87f10fce1fcc3f6805501aa3d0c6988ec107660ebc73a8f0501321acc84d927d00fe11ec22685e122b102660dd841d089901fe06a927d09064572037c7f100de3c4c155965880df03540a881bb0fe21fb402a80d50aee01fc0ad82650cde098c003950305d650a429d4015802a070c5e0401581322ac42da8a5f170a202400a8bcb162a1924a5a979729262e5c5d9806f015b4cac0de409980ea268c404932b02862f2c1b1871b0c9219345e1814d091206642ba83871bf21bdc04c80ac829b01d41b188091796192438d864d1786050c9958ff50dee12842de94871fe21bbc2d0814c833319245c286652926238c037888524d22e5a072c3ab02462fac9109395122e190c30e861b0c32191c322888d1182469c5e28bc90ae617341688bc680cf507403391211e0d019e5f5880b283a0eac03381230142185422e9251150e196c02681ab00e60afc32386d1277a42f447287770d9a225486487f925fa128c38485991719020e0e1808322422bea041c80b03861854041819124a255a435a8471041a196c86482711305020e1d580670246073c0c892512ad21ad4238820d0b9a196c2f584af1972066440393bd0f4e1ea43bb8413212e17ba006c80310161fb400d80830bde0394938844d0019039640587f30fda020c24184a3026e201422a81d9003601540d59551023e277c4ed864b272a3c1c96394a5014208ac61482bf217a4eec3318a2b0d9e1df44728283112a432c2cc80e50e9a1d6c46b837f1b4e208400041ab90161fcc3f68483094617bc0c4801b17d650748908f07258e5294151836f057e191c36888e511de22544508a8f0b31020e22a808305ea020c12880d980aa49445e9408381aa073c19b808317a60ea432281892b9e1142041c33724e2115402a808317921e24b51408388aa0cdc938844d00aa4a94041835b06fe5a743c48b9e810701541c9845524e211344028c41003605242ca80830f6642f440f89168107015404181d508b5020e02a92c101b2062435f8ee30cc60e948fb400d8356069430985cd01aa048c0e78083001a0ffc0f486c906fe059c18e82c282df2c5c40587ed0fce05bc58a81eb832201520b7d41d161a1734221820d0c8205bc06a9447099a10da0f2c1d902e7070c8908173178618448034173a83a173406a844303f25b1c44f91dd0da219a40b9861123da511c21b807282e73c1c57d8bd7042e083411c416f8c0248920a0c40902861fcc0a091ef0c22) (ReplayFast.packedGroup 6 0x2b9c6068ca50ad207f408940598002118419580f900ea04040fd811100b21ddc08c82012a425252100c72d0e861c7c57382fd108a3032088c001020207ec230832b0246110408c80752a420444631861527820ffa088c10101f2033c03a80a902210166000810108c20cac09184410f9204640d4835b01f2033c03a85cd11b25484bcf82010c264f041ff880300b1080605482008407000481f42018e5a1d0c38f8ae706a632820fdc001041a087208cc00103f6118403a8119065608040ff80fb0372456c091844101f2020c03a861306aa048c21080010b6a005c03a87c308ca1ddc3c787af042a4eec48b8bd10c3223044f241fb80020464100818908c206a41ad832b01f603cc07c807504721ddc3cb87950f220f2c52481fb0882085419a8203002e4c8c5e9421582520b7cb04420397d623b47488bc883f7004c00b88ed1e8904660008221000211841958201042e110403a80f901f606a40fd8203037209f41c680010f1e184c07d97cb00ea03e40798461007a590404682a1057258cc10a85c309ba12b47fe8119100610b2115c00108aa10b479642158002038c29083dd0429044638f8ae72f0a3034a378469022220c2101c00108c20cac07d820103f6085c22080f90cba0f5c3ca87910796565c2088203043602342fe822b21fe0b14362824d010214ac075945e845700042308075065603e41158f8d1ed208f678a8edd00020d1476641198cba1f8c08c422b800214849968215a982085210fc00107fe3c2210bc00108c20cac10082170b2a048c009818901f603cc11581ad04721ddc991821e84730004110422b800203ec0fd82218f86119210fc2fd1e89085e230812b8002004c03a832b01f203cc09581db83b616bc19a85b5218a2bea0edc24507363b9205cd3c50172076a101c00100ea118419580f9071a06a2100c00102fa05fca6085d30022118419580f301f21f0c45482012a72080a10acf2d08e60984793420380ea080c03a87c308e633b2101cf2d08e638dc77083431d9d0806008922683ff005c39641fb992606ca0fcc17b03660fcc0f1974083d7142c373402b80561aa4352809a83cb005c9b641d9800220ca0e5c0010e4e3e420dfc4e3082106f65f58bd6837700040b09527065906ae0008f20815b000416683631f661284801407b80f606ac4048abd0c925ae4a4994c5155e2aac1fb80ac835701ec55981ab2322556a0d5c00117d611d4718968112ce0424165873d08ba2cb41ab91e0834300042e183351e39066e020880a833300046868d6506a234fa0c9c15502be1cda0b9c0011e3d00ee000803b1e3d05be0008d8682b700049a44151800252fa02cc1d100b207d20a6c0011995051600082f682874caca1441418c261f5c1f941199e7a04c4109925481d71d1c29740d9aa0203641438d9281b30a4c4c040d586fe0b2205bc3f52b6902c61589532804b032401240ab808e42fa038c071062d026e37d846681330bf4543941d17a5025e3768fdc812b0e74010407f8f1e1e4c040406f80de1d7411e406fa0ea1d6c7ff406787d2048a02ac0430d521cba020d32b073e01540338041286e3bec05f80752a0e175438887011dfa20ec3a788170b7a3bda020d32b00aa019c03a80010081019e02a932b00ea00049a486f70ab63bc4a578eb71dbe34a40008f1d1eda000414f81be80ab4cac03a800100aa016e6ec97f71de1015600080752656349c027867b1b9201d43f786a4809f3c8477882f91bb10106a1b82f6807b01f4309821a8003016c000402d8eb21d3482d401b9c7a39043a68e3e801b1ffc2c24001901600b402781bb001a000405584430fda015400d80b71781006e00b800c8003003400b802d009e00340dd81d900020c64181835b08861fb400d805501aa2f041c9803d05020dfc9b684210b6a025c2f7818923b603ac02086d50dae2f3405291ed179e1b444718885111a0fbc0e5840f068a00a46d688051b55010670583771f8242f481d86910c8e1c6201ec1bb005a013c02a844317820e4c00083130fda006c06a8b9907fe1b647b9906320520ecc8ed8e9a805b06ec01e802d001a020c02a403d805a0034000804f06fe2fac189844303761fb402a80d501324db41ff84451e050036027800106320d6c0dd87f10fe61fb40068beb283a558c23f8a87113e477433286690c8e165415f91ed25ea050c2cf836e801b01040a2804f088606ec02a803d0376013c2218041001a02543f68eb300f6483c6c088e71b2e545a020c1bb0082013c2218066808301540dd804f08860902000c04f088606ec02a804100de09040378041009e0004187844303761fc43f987ed003650740e1955b00aa20ec9289537150e059c0b691210286184428291de80df0104037802d028901be027800108861fc400d81cf17d220ea020c0170376013c000806f06121fb406a807f0802010203fc04f00020c243f987f10fce06ec00685cd068e110c27e870528d501be02784430376019e3f6800d0bde0624a0d8beb23363062006cbeb04a100060008067001a033c02a885300fe0624a038214801b019c006800103761fcc3f680d500de03648908613067e2f32037c06f0376003402784430482015204bcbd3023244f2037c04f00ce0354091800101ea02641c34067801a0004067804f088606ec0a280170c960254600403d843e)) (q (ReplayFast.packedGroup 6 0xb3a076c00101d90cce000833287c30004a9541478002051a09ec00102790f6e00086e887af000439243cb80021a321e2c0010ca50ba600082e8878700047074019800200621e0c0010a3d0eee0008464864b000419243b980023de20cfc001033d0d26000834881bb000406e43b7800214620bcc00102f10ed6000979e876300042e543af8002217a1d6c00112010ea6000934e874f0004a1043a580024b121d1c00114e90e7e000865e873b000432b439b8002366a1ccc0010b450e3e00085f8871b00041dd43878002102a1c2c00130010df6000852286ef0004b40436f80023a8a1b2c0011ef90d5e00097c286ab000426743538002430a196c00106590d1e00094ee868b0004a70433f80021c5219bc00129290cd6000870e865f0004a1c432b800246ea193c00124890c760008ea081c300040704319800237d2189c0011c3d0c3e0008d608613000471243038002386217cc0011c350bde0008e6085eb000483442f180023c6a175c00120e10b9e0008faa85af00046ae42cd80021fe215ec00120e50a9e00090788547000480242878002388a141c001208909f60008f2284e300047bf426b80020caa132c0011d6d06a600081a884c700046e3425d800239ca128c0011c11093e0008d5e84930004811424580023c62120c0011a4d08fe0008cf8846700042194227800210c2110c0011fc908760009074842f00046dc420f800241fa100c001208107fe0008f2483fb00047c841fb80023d720fcc0011ffd07860008dd883b7000472541b380023b320d1c0011de106860008e62832700046e04175800210d20a8c001085904c60008fd482570004726411980023b7a08ac0011fad04460008fb281af000471a40b980023fb203bc0011ca5019e0d5800101ae387200ec041001b02e43948011001a04443f487e5003a01dc2ad855f01ee03c4033811523da144c050808b06ca008208ac001017201dc088855b022a046478e40678ba6019c3394119823e16bc78341158ab603a4130853f119102a600b8bcc803b000405480b90fd20444008800d022a5a248c282b90a7a00747e24115801a02a408a9428803b16f48bb872901ee03c40af8155003a182c33941158d7a19f433c80b9015245dc3f287e902221c8c008865d05720b8415d81e107d601dc2af83fd000a05540c9806923be07e200ec7e901ee00743f2806707fa18ac2af872323da0454b84895907d21014045915505c20a9c634823308e623c2033c17d00cd04561f681a300cf16ac1f4401d803a59acb3880670a7a5c0c1fd81b2822300040068f8f297d03a60008f1c817300048de800c8023202400840a982a20032008c011001a00041be401180ee0004008800d285202a404f91bd002202a43e180b901ee03c40f790e102ea05f48b040b980020034008942905420ae4054809f0f86048c32e903501e203dc0b181550a9e157c1f98f1d0c16144c8b082610c5610e4a7482d10856512494340a98002486203bc015001901d600087330d1a03a41a88df4802b000481a40119f1e0036000846106560464008800d0f861194054879500ea03e403b85d3003a02e4079865d002a0f846f58b7d24aa0f440c388071e5a0cd4b8f407781f201d4583801580021ddc1e0840b2ad201dc00a40b98002523458383c1081655a400b8014815300043e18465001a004408c80750172523405481fe817300043e1846500220464230832b01f201d405c871f15ce09741138c0c80cf09240334101a4460ffa04bcc5117d62e5a00dc6ed1e51003600080110232118419580f9035201d432e85350faa04041d581110f8620141c68281001a0f84583976b041222a43208b7d1392153419a801b1c52399c7278e4916b2228a00dc95f00363d4c7c4401b849e219c40d801b1fb60d2c848401b9412025c390400d800204043e184650f221e543bb807508c20cac07c81a90222201422a811906b619741e09321001a14a499883850b2a006c10a8440803707ec334400d8002118419580f900ea04040d48111071a0fec08c87c308ca0f0499082a1056e504c40297ab14c6200c07d80f30cba00340958bf90882005c00d89b9022a24f2095c12f2552136436583f8801b201440185c3274a185c290873b02560034954842e825708c40ed83f4822301d4008847282030004008811908c206a4195810101f2033c000845506b601d440287c308ca1ddc08897c929290446396871f02224cc43258a43194104060088119020102a688680a88203000403a87c303fe119405cd7c90151004600080110202118419580f90352044c1e0842d01720fec24340b9800211840d480110202044c1e0842d100a5304106832b041e1e5c09585fd0c02185c998800100ea10b440280f9090e0adc15082b9026201a405c844082570004080801102260f04230832b01f210b40d48487000211843e497ab0022040408983c12982083419580f900ea10b422a877703520d6c07d82b91006068409580b90b6e21640fdc8e711de22ec450911708fa299a0d0c001298218e43e4865300b20fe205cc1310172006a02cc4df0c1e0194365401180021f2408c8461065603ec32e812300b200442e9820f0ca649540c181fb00020cac07c80752b9e06820fdc0010f9201640918461065603ec0088653020201d487d811380023c22088c72d0e3e) (q (ReplayFast.packedGroup 6 0x56441e583e109c61a3c149803304c608fc09b815d07fa1fa402883330766094a019c3e107965fd4271811907da0bbc01987e9022900ce17782930066219441197c5025605740db40758232072c03a8143033a1a9c2ae80bb0a963d540fe80bb048e1beca8184a103b24a6203ac2490c721a9c0e5855d017601d439185c9003901d60ce81190d4e072c124825f218a14d4271809b0d860d1c1fe83f70ae21d4c23e83e1050a0a0415284f3059e01d43c082fc850b050c08c425faa5a00740cd42498d4e072c259826702320aac089423f836e046205dc637017507f612483af2265076630185d105c2145a0e5c19d0d4e046429387352b224e1c37c8347278e0d720cec0450abe1a9c2648631020a02f406097f50c3e0934a3541578a2a007a08cc3630345044632e82cc817718fc2704077847e0b5c275830e808719740ce82cc8077010c01d81b70629010e01d804304c20c2c18f81ab050a01dc40281ca80ef00ec0218261063e0a240d5404384c2010c03d8375017606ac14288050926072a021d44303b100ee0b1815702320b0c1638077022200ec1e9825f07aa010c2ac855b033603b63e182cc80870dcc0219507020a02f40fe81ab0ac219cc9b980ed074e54d20fec2ed303100ee02184b500761d6c0d5411182c6068a03bc30b063e06ac14481fd02220d0c03b42898eb605ca142c4192a1107b60b7817309d60bc20c5c3d50315041e083839882cf068427582f6827f059c09f807a82bf07e43a882a6823300bc0af81a3023234a4148954f06dd04660af81a3035607b40b781610eba03a206bc0d7069604620f6c15f034600bc1478295051209940b981ed0365057e0af816f005e11d40d5816301d21d640b98da304ca0a14ab081b288eb34a41328293050a05ccaa781b288e7073c139440f81ca2a1a02ec1d301de058401c83d907ea022c02e82312c0a103a174c2e90fca426a22fc7e903350a46132829102e510663a885a68003144c000801e84e7074c22f4205a812050c017835b01f2081400f84730db61cf43a285af086e16fc139841909961924a5a97a111ce1c2445b84ee840b50240a180f9005e0d6c0cd85bf086e4aac5e986d9040911ce00f8085097a10dc32485bf0831108600f82bb083f1b5c0b941919c6e04e46ed413d8516095c200410b865a58ec19a40ad85ca09aa054c5d3085d020e26a801e80f7020c20f807b241e238c8808b3308e5020e03d941d08e501ee2108beb015211d403d80ad0d6a042c041871e821710845f580a908ea01ec911819a815b2cbc21040a988422fac0cd87c3081224f4054848f02161cfc0c893310e921d1c32e871f07f20b3409e87090159123e8e08420891b47b400f40ad836e02b221cc5a90b6a10e2219c43317d62e32244c77703120e4408b443196362fac21841e58352057c135404180820792080c041020108ae020822a843f010410f4073808201ca038c04100e1020e0208082853b010414e448780821d0a210c0410841121602086868903010439642bf80820afa194c0410651040e020810286bb01041ae447f80821b4a08bc041022d11f60208be688f701048b84475808255a2239c0412ab511c602089b488cf01049ef4465808230b2231c04126d1116e020936c88a701042524451808215fa227c041141511360208f2c8897010494543ff80820ffa224c0411355111e02089dc888b01044bc440180821002221c04119bd10f60208ca28873010457e443780822f4221ac041194910ce0208c28886301045b4442d80822f02215c041198110960208bce883f0104559441d80822c5a20cc04117a9103602089ac880f01044d444058082101a19ec041170d0cc60208c0c85a30104595428b80821012130c8dd058600ba12ec17d2e11092689982298b9a000c42041ff83fe09941d9825c8443028400f4211851600ba0eac0a5003d04f63e19331081a0eea08fc59f10710396020811e81b7095c16440d5a442007a054d121003d02163a2859f066212f44818619118215ca02cc367005d007e020801f15f6070c054401f8082007cbb18f06803f02a400f81250451007e054836b01aa021438f8beb1362117400f8b1924e2073c9768bc303a6471c11b86330c7207541c9969d254a08441d08bdb0eee00bc1108249237e184caf5842b21920e9440188050572016406d93c881ab02a45f5813d17b9021602080a917d61f0c4d8808504c206f432e88bf0c060b42042c04101522fac4d8833d01ca04940e98419163249c491181cf03ca2f6c8e3864527e6084485e88ef0d9a021445083fb2b7e035220cc41b01510cf6054856f0451035612b80d4815301045e680a918763c1a114d5b1081e19a209ec0412ed9039602086ea812f426c05f8003027900be0178229083100be020841917d61074587845d191a111c93880972ba62e843e1802f172a0ffc0728f77173500be020841917d60cf4911802f173e4e5c5cd441d8832106e1b5801e883301045cc865518762fc2054c0410151104ea8693fd02e110460e89128837b0104ba185a90b5e06f2207c04104c100360208243048e0032206c7470e920fe2205c04108e505dea2b817700f9000600084e880df0004037405b8002016a027c001009d0ff6000873287ef000493d42f380020bca191c00106450fbe0008b9287db00043a042cf8002) (ReplayFast.packedGroup 6 0x66015803f000611ac84a980329fa173401c913500aa0efc02d80190516024415b81c700da1f0caee83228033004c00c82b72605016e051828a80ab4254c0180390a0a54343cb853d226a0154051808b005e071c36c978f06ba415a02ac0bb040500e6c0184fb007e000c23594fd212a1fa4001846b0c2211b409185cd0072061c3074039a43647ba015d50d007e000c3578229270e549ca7e803900aa00ac058805a80cf486ca20405b80f6000c18b831f027602ec82b8ff10fca1fa43aa944120b65ebc9a6402b80f60c7c18b802a80ab000c01c830d063e0c5c4359387007e1abca7e952704865434051808b28760e3ca2081c7005e1b64bc7835d1e6900e643593870d5e090c01f800300aa00e402d80a3011609a46ca83d880b721ac02d938700aa00e4308803f0d5e53f43f1902e80b700fc03a4055807e1abca7e82ad009f50ec076403990d64e1c01f86af29fa549ca868039014609a40c590e6807300fc35794fd2a4e4e1ca86803880871c040a44039800600e405890e6807301ec015c18b04ae58bc09d400381ae000c0278039017e000401586b08073000c06b83db000200ac03387c321361ac2001c09701ae016ca1b8001005601ec06b80670072003400e855b0abe153c02a849d0c06000c80e858d003e010c1b8829d049d010e31c86371a92353427385f080735fbc015c02b02b600ac03b803901ae02da01cc02b00ee035c0788039028a022402180c187aa044a044c02b02b500e603b80d701ee00ac07880890072010a044c0770056035c03381a90936149416680e302c2000201cc4bf028900ae03b803901e219ac01c80770e5203c40008115003a34a4269802b0112174c3f483e50ce500e603b8001007204141c081190d5234a405180d7093a00aca948111017a0304312864f02a6045403387e50fd2426ca3586072e1209cc1d3840e8233035c03382e8822b0034318407781ae013c06b806700ee016a088c09f0d25041e0c88d888207154cb9740e58c0e32ba06bc001028606dc051842081330d7c22140678cba019c0de80990cba019c317835d23e6005204cc7ef0cb6197404c938700ce165403d97ef0b62007c0278389055a0abc28940bb88722fac39f40b3a6960d7204cc0990fde051204cc7ef00ce197431781b70b2a0d740de93c726965e3c0aa832480cf026406787ef029a019c059800102ca1e0a059c099019e02ca033c7ef0132033c03383b900020ab40a140b7aa0e051204dc01727e6088c86a88e5057e189c44a8a0c8133197404c97ef013602ce3f7804e813706dc04cc1e10132058c074409983c21fbc0a2865d2a0e056a038c18706c1017626c8ffd0801014e33188e521b64a040598d77150d00ce30a801e80570ac46944023865a0584011802b065a051407c943105e60174019402b82be3cda011c32d028a03e4a188161035202fc07a82f3004600cc79b8e3b1dee1d6c79a82a9005500ce196814501f20052015c3391da1008e1fa80b717d1005607280728003005408c80230056368c000402b8232008c02991530056056c34e803280a704640db80530232008ca1b827d0356058c3a780e880a709f408c81b7004604640aa80d6805700540118119000311fc00040238232050c11f802300560054029800100e25fd404bc7ef00ef09043524053804600ac08c823f0cd6128437d8053002a164429b82a50fde1b94648937903324a62038c6fb002a155c2de801f00ee041a029c02b023254b4011c1e100460e12019c527003a1b0a015c14d0047008c00a811900560be411f803300020abc28d842704c60f0c84783bd0612127c0cd82510a6a1f5447940338b2a04641ad824b00461c2401582ff10ea2414019831902ba064c1a88762805704640b78033004600ac038801502320004029823f02ba059a029c6a9003e06dc0ae85bd03b656442938e2e805705bc01186a90066005409c807b0056014c0008097003e16f429381b306a20d0c0984097802a07b2029c02300e20462015c023023237243f7802a804705bc0198015004604640d5800103da014c17382eb036e05743a682f7069a0af440282f480a706dc09b815d012e12a44568825013206840ed828d00a5026625488ad104a5f141408142812f064c18983190e9a0d3414388050605008e01181188067046414c814280470abc0a14015847e04640118163002a00cc6d1836522a6056a019c19b0232008c0aa8163008a005425187c300661ddc3f5809705a60074248950305ba091c1b28677016e04cc22c8098812f011400a8105012e4cba019c04502220b34082865b29fa5744261866d0cde0d94bc7874a804700540d5871d0066066c04d826b0f860444166862f0cb602ec1cd874d0046125407283b1057d02eeae89169124a001c1dc84f9064a162c1ae409b809601d635794fd01d900ce0cd86ab002a0464019852508f2012c15783c90f2e53f49d2912b0b7a20fc1b28805099a040c1158344806700540a64023850e0bec1384015833a00cc00a86a700460464293803308f20a64155823c8047066c01980230d4e046425784bb003a099c157841f003d00ce01186a701361fbc2e686a48047067435380231082131c26080070aa615742a5866b003e0d1c00e83cb09da162440b83e08047067435380750aa6140cb9795f9270e008c13297f50232)))) (q (q (ReplayFast.packedGroup 6 0x3b92011c28117d6119c15f86d111de20dc03d82d5117a014423188e7108e22ec4728895233201cc32584e300ae0cc43d7805306b24a6c0cd90bd0eee1a2c30890c900520b4432d802301be373202bc4e3050201440358463057e2fac36888e7108e22ec47290db112a01cc325806705a20fecae18ed703122a1c02b809b0052095c75a4067857e2fac993937d03122a1c30888fb226a128c2328540809f0afc5f58073009e0b440cd864b00ce01bea62802e80cf1f0c0018beb0da2239c423929b066222ec472889511c62304325837f04ae019c00f80a300de10cc28e92ad06fa042409f831114c64df4543406f803e0dfc140978f0b76390c1608ef71d7a4df43d980cf0eb639a42a04067a7261b42027c2bf0da2239c45d80d5057e2fac36888e71176239444a88e3118201cc32586150142013c219874526c214742658a0d298a00bc1bf80670a2a1b343d940678946432c2cc80cf0e121194011832c809f4b1c36682bf257e1b42021d62b003d00ae001824d0055005600a8023000604f2015c0a70599006603781aa802b4e1c435861100961abca7e82290486000c02193fd09f200aca1d878f0f2e1b7c14f80a701020e2c00c830b002a183c0278243009621ac021802b28760a7c36f8003270e1e3c05386af01021e5c1c58019061653f49fe801504521bf4297806700060c2c1ae8fa51f8e0d048244067a70e21ac30884f9045242aa027c63d10021c1a00ac6af07160c2c1218081002a0ed498580e10c7a201438340158452426c025824307ea18349c3886b0c22013c37e852f00ce04b400a8f0e80cf102c226904f1cb20d447d1404f8096090c1fa8181042500669c3802b10d6010ca1d86af0dbe1e5c02594fd0716013c00c938710d6184420980748057010c02586af29fa21ac12180030056447c36f824d059a11b40c3804b10d61abc9c394fd0046184411480670a0d00ae9c3804b0d5e53f4a20804327fa013c43586110452006400187c3059a0c7c038800304ae090cb6c805f0056071a02dc75d0e9e3fda021c2430d5e4e1c02594fd10d6184402782290032016ca1d87e90fc601dc8af807f0086184484d9047044a46cc00181490dfa082481781350a89010e021838c80ef0064027805b28760b1c9c382430d5e012ca7e886b045213dc03b80790fd21b1403f87010dfa45241c680bd0302019401040798fd2052a03bc7e91002052a03ac07b205e1e3202dc2430d5e012ca7e804f0032016c03a82cd049a1b1c163821080eb090c001846d030d016e00c804b270e21ac35794fd0046510407687e500b6000c308824322be10ec1e3944680e3043c036c16b00f5016e9c3804b0d5e53f4a20824310d613dc8a4817b00b6017c015802080b7000c18f804f003204fa027c003062e012c35794fd009e000c18b938710d6012c35794fd00b61bfc076405b80060dfc157829906020c5c12194410fc602ec190878f01d60b7c02d807e80bb3c44789874d1e29016e26b87a90d95008e00c804b270e21ac35794fd0046016c308922302365104121914d210e07c40f782ab00ba1f8c0a0405d871a034409f405b8fd2510201cc7a90c1d00ae1e780c680474e1c0d286ff2446012c35794fd023621ac30882430032000c011800f043602ac14d82ab00ba411c6d4802b059a11b4a6f96448057184410d922300ba1f2403c87e50719008e121938700fa1bfc02586af29fa006400180230f860b3418b813f0186031a011d3870486577403e4019807e006401186af270e21aca7e9223014a046a011c019007e00ac99787e90006008a016c5cd0282073424b826a805700640159223212a00b43168637059900b600c802b005a079c0f183ea805b006401f802b2446130c05280a10a12023c8b3950d005e02ecb1b9384805700640018123005611b42359095300617342f781e300e1008e05083b70142008a015c019007e000c01580a1005900ae01f8003005600b626293450f860d22015c003007e0edc00c8023814a502200cd50d007e01ac251800300560064011802d2256130c8b3866d0cde19c435581b500b601b403d83b725460d6c01c81970902121c38f872b087a19442d68dd080db06d40f2978f05b211bc24c84810e3e51f4395843d086a11ec2cd87451d4d016e03680a3005e016c051802f03ca0564172954706a618bc059938480db01eca3b81ff09021c7c05d807480b710149ce402d805a008ca868055805e1014b29402d8cb617340118123003200aca86803f000601541db82b700b6141428484fb0bd6024403687c906a60f3481786ff0f1e190413580cb05b6008405d80770306183c82c90570d8200b203bc07b03ba120438f8075a57a10f2036c019007e00ac02a865b00b614140488509004601b4135902f26ae1f8ca13406d8cb61734091806d00ea008412d8209089a102c05d8f2680eb196c2e687e3091501b632d85cd074a47bc4f3825a80b70064015803f098a4cbc2ce88cb0cde0d4c05640558032543400180a306fe06ec0de897e80470064015803f00060154262932f268a0d241d285cd0cb61f2402d806d06fe008a036c59d1196096c135405b807e13143378369015e0b940f24055803200ac01f800300aa196ca7e879500b600e41454055807e006402a912b0f2a03b202dc1c507c5015600c87c314c500e605182b7076d) (q (ReplayFast.packedGroup 6 0x2ec02e8035004a03540a88113217e018a02ec0810cba03542b585290185011e00e85cd00ba17fc3008047289a0acc089404780521e3c01d801d004a011c38b86dd005d018e402883a80bb00a406a865d032a00ec00e80250006048cb07805d012203cc2aa85ed00c61f8c091807d01aa19740ca801d2c1e173413a807f01f61042031c01700c6007402e80030246009401d80d50cba0654b07809101e615542f6807d011a1f8c0e880810eee01a40bb84dd00fe01c439e86d71b2e1eb44628907123e229c45c837b14b610da031c5cd003a01740018123004a00ec06a865d032a583c04880f30aaa17b403e81d10102018c076842f0b0254f2076c65d003a01740918025007603540ca960f012200d400180f30aaa17b403e80610fc603b403f80fb900201c2076c6c10675024600e80d5071a0aac15682af0dae035432e81950fc607dc0e881cf078a08ac205904a80bb007406a865d032a583c040803b00ba17b42aa838d05560abc621408181aa000c07c81190719017606a865d032a5ebc4f392c300760074b07805d0bd21b5c0409371071a0f7415582af025e39746d881391c25020601d801d006a005c0d1884906f6107202ec01d01aa000c156838d01f24b0c09b403b804a00ec04480ab21921e3c00e86ad0cba052c06a81950b9a017404480ab21921f8c00e865d02960f7c2e680d50006048c0ea81a500ee01fc038852b100215ac0aa844080ef01dc04b815680bb048c0d897af02a205ec076880302be020201dc02900760244051802501aa000c02381350739011e00e80d502a2201441d82ab00b900ee058801d01aa00ec02380290d5a0f7c3e187a128ae1da43b580b90c1e13fc0da81b902fa2df41c682ab03ed02e60bd81b8807700a4051801d01aa000c01d80fb04b204d41c6403b8246525c00e86ad0146061c3d087e301621654b07803b05560ab443d8017100e11542408c8d002e2f4c21b8645267a4c6c227833d039e07d201dc017014600742ca865d01aa048c1c6848101720a6c85f82b1007502e600b80b906f62f4c99e844f07e60602012c1b7016200a43b7865d01aa000c0c285fb0bfe022404787a121fa004423780250ad618f412d80fd0339009601481b7030a022487e80110bf61f8c0128b7c830b00a43f18197030a5e545be419780524c3406a865d032e15ac2958635037a0cb40088029036e02c405181c50c121c1431e86350846420456d41c58246183c0c381350d3e055c15b8112832f00a40db876f0156065a0dec1b70052197406a81c5037a15ac05590fc837b00a432e8547037a43f20e2c0290fc615240c2946b21f906160c29520837b28142f641bb88460caa0dbc029036716543bb93b08343005c39e876523ca0ca20cec42308a1066618e820e832f1aac3d041958c461f5c13540db87f6075406d4193850204d20c8c02f031704d402c41838c5e18ec166418183aa07d20aac1d102a905fe33687dc82e3154ca0f416f86da068a0b6c1ff02fe0cba0b5c09d00f505a600b842482cf005c240416581aa066a0b1c02f00b3068c1408058817f02fca9d4151870e054403a4161800603e4075415f80ee183a03ac01700ea10b20aec00301f203820adc10f04e5056635580ba82ab01e43074153806604ac0f8402383e207cc01183fe828b196c0e795eb2446184c2e685ef0906476c3e18029237e0374a0f8145005501d6020819b06d611dcb4e889f0eee477401486d100e905360cf82448297022405585ec828b01dc01c41438106163209bc1372fd904f609b9032818704dc061413b826e1702097c137025d04d609b940880f705c403d413182d201ea096c16d00f5028e051807a8143028403d409d813a01ea045c08b00f504ae110807a81f303e403d41258b7201ea090c15d00f504760b1807a8237059403d411986fe01ea08ac12100f50446092807a821f047403d40ef81de01ea07ac0f500f5021e043807a8127024c03d410582b201ea042c3670109004e00982148083010422640f78c8e1662078c2470e7103b634183d0804b10a401240eb80061962071c0030781038606a87b6814f000c05340df80060eea06ec0030691035e001846c81ab000c23040c7800611aa061c4e30b8502f627184c08177138c26340b789c6130a00fc517003d02ce25b801e816316dc00f40af8a06007a056c505003d02ae257801e814b12cc00f40a38b7a007a050c5bb003d027e27b801e813b028c00f409b813a007a04bc6df003d0246286801e811f140400f408b8116007a044c611003d01e626c801e80ef135c00f407588562fac5e24073888a2fac4b140718cfe1052037c32701b9019e256840480af000c20140538c0659ca011c09f00f5005e00b8c3b0045013e0cd8029800608e2011cbeb0c96008c014920f05a2239c64594a3117606543bb9221091a2a1a014c0230052013c028c0030335013e0cd864b0b2a198c47388bb0cba11843e19105059900a6325802300de2fac014807b08ce16d45498ef711c623bc474819b036e230441b89090cba11841cb843325ea01361828315003900a65f58447013e000407c837f02d6483c47388bb24421ecc3d7801f0d9a013430a92fd044a114c09a846105a5008e325806f057e2fac027846700f622f423186d111d224240398023003e171445386d71dee377c1a58a45060a) (ReplayFast.packedGroup 6 0xb0c050808f009204fc02a86a70992013e8f794fd033501266d48061066a0cb406880c5090a58d2010c02b005202b4057801502320b0c02480211b52018419a832d01a2069c0814021805202b400a80af02320b2401583bf01b60b0c2fa80a1014604fc07783d70092066c8df87c3004251ac7b0804e804305f412e802104ea015a027c0490c8251aca7e94e72c0100ae01480ad002a02bc08c82c905860284051809f02ce00ac02781fe80ab018c0d4404f82ce0cbc02297cb22ba00fe0a784ac80570cd4196813f190a1a9c879953100c2042c3e4820d04fe51ac33c945303761262014c06f00d200ac014941f016e19bc172819b0f920372014c02900571b5c2ca802b009e1ddc883402b807e011400286d70056005409e805d065a046401790e900aa06640cd81670f86298c0384055a1d21aac05e819b007e1e5c225805480bb550401f804500de00ac00a86a7060e1bec05e805d027e173432d85830afa1fa432d91ef0bfe1142037c0690b2a0054037804504d60cd4384835b2d1501be03781a904d604742aa953a80e302f4336827b29e101a600a800700de01a4077826b019603240cd80290f8651ac05b4069800e04f4014c19b00d200a2015c02b037e013a015c071005601240378015016e173409e80ef04d6122c03bc7c3033501c602485510bce02da015c1bf009201bc0158353033500ae00a804900de00ac09e855504d6091c17290c10cde1c0c05d85cd018649540be84fd004210fcb044067802a05e4033402b809201bc00a802b0aaa0474a0f953f035100ae024806f037e0054135824705ca19bc33b867f0056066a037c6a702e101a63558159283e1e5c0094067865a06a402280be80c74c1c41d405da83e0114085404b8b0604ea00ac04b0336004c00a404b809600540cd404b80ba019c180804b081601a2025c0670602018c07c804b048601bc1fa820b021e0332037c06300ce03e418b819b01820e9406f8231024244c2035c00f02b5018e031816e80d305441de811280bb0174033c25702c5017602e806384ae04d202ec0630f9e012c357805d0aa6019c051405d81f20174098406384ae00bc031812100b1018e02e80f900c63e8418b807a80c7017407c87cf00c608a4899823302ea0ef478980e90e9e067a031c30100f5017612b802f00ba041402c405d84521f3c12b80f900ba018c89981eb00961abc121806900d63ab416c81490042201410c406b878a033404a4069845244cc02586af0116019e05d8a630335018e07c8fa1062e04b202ec11b02c50136018804c802f005c102405b802e03fa026c01701cd011e00b8448807b005c21b403b802e107201cc0170819009600b8406803b005c19e401981520082009c0d50026009400c80250022004c32e80d5026a00d407092f50a56060c00e82ab0072515c3a58364807303ac05586d70b66415a00ec0d5002600d4070818301d60094008801d28ae02ac36b85b304390076008801d05960354009803501c2060c3bb852d0a560b947d0913101d61aac385822708aa197497a805d0e9600f2012c01700221204009865d01aa048c0128039006a0abc15c80eb01c23e8400e86a10c6a14ac296818305ca00ec04b80ab014a1c2c20b81dd0ed602e48b7403b8b66080a01cc02500720accb10801080730354008836d00260cb401c85b303f100e600b800301e6197406a83550d3e1da43bb801d059600940a386cd002212040098123012e093401c94970f420cfc385876b007645bc05c83f30802077201dc56300de14a403b40398cba035403f813326b5009600880130cba0354001813521d20e7c01c80f32ad60d5434f818f2306516c3b4814b0d7a1aec03380248073004c06a80eb223e0cb201ac00300990096832805b2c923fc2008c0170026058406a815d03061aac3bb84a30a56000c07c803500d600e41ad8119005e447c10286d90f6a0044012891f28ae22e405585af09e900e61968da5056a439a01ac013000603e403d80170026058406a815d03061aac295863500060d6c08c802f223e0814008802528ae02ac2ef90e92c9a03640808404804b00bc3bb87b512462284382870b2d5a0e8a009c21f007600a43bb80350596165432e80d500061f8c00983050232009402380b1007206ac03180690e7a01c403bc45500b901c605880350cba201c2ff860d0c0a122c03881f7258604bc6c24071806a197406a80ad013607542b583a90e0901a61ad834e80c71b343a6828301fa4c1c38088050ed20b14245809b03aa0ea4172403980520094001803500260c1408c877700760d6c02380b10502165406a853505720adc01c803d21d6515c05585e300ed00f60d5874d04f900e63d6891f12121d9c3b286ed1d7e000c3ea8695042e1c8488488cc8027004c012c017007612040128336802719740128029007603541968003028e03e40798549007a05e43f1803502465f2c32082972f5e1e3c3c985e300fa05040f487770596000c00982db09be00e2009c01709fa116c00980c300f2055c366805d8f5a245c43c805d06f643c202ec01707ce10da01ec0170fc6120409181dd2f96190414b803d2f5d011e32e80d5018606fc9f5403b805200ec0d980a2807700d4001830102dd00d6014803b003a00d41ef94f9005e1b6c22590e9080a080201ac01d00761ab4023800304b2))) (q (ReplayFast.packedGroup 6 0xbc3848001007a147447288950a8603dc01888e91212238c460804701ae031c0c387c30006004c0028039004a201c39e87ef126e51cc2cb87610ec617dc2688109009a02d436686d501ca20ac00a8019221e204401d84ab031a081c1ca88188003001c2d48647000a011c000800d0e7a199c0cd88e711d2000c45d890924e600bc007800b0e121d8c137835b06da0274050892d01ea01b2005c007033616a4323866711ce22ec882800f0002002c002400f900a003600380130002164c31d80050c7a4fa40168029006e014c2d486470cce238c4428803001a00ec13692f0801b004c00281cf0c1e44840194001800e16a43238005008e0034000801703361e9c3d480a7074a1ddc9dd400d800e16a42c180e880030014088836d00260034000858b000e191c326819b14861c243bb8182801b001403b80110222003400740118c1a08bc403400f800e16a4007400d800e16a4323819b0cce239c42388bb11c622140018037001a02240199535007648c40e087af264e01041f8400d800a04440cd80030252049c46180070b52191c33388e7117649cc0178013008e003404d949d0021005e31f822d100d004e00384cb0da2238c4608017007a00249b04005800a004c01e8017a242020a009c01d123a001a002c0070b52191c00e8667298a066c47188e7005e000c44288bb108e448400980150076322c3d780e903121ddc0028e812a6a005c0d78166802f072408b839108d20fc200ac03303aa0042009c0070b523e7a008c01f000a055a003c011038600d40cd801b083600540e78007002e04540098613244601f40114013806a005c08880130e8a011420d80150212073c0ef802b27e6047c473812b1176008200bc035083600540e7801b25da18f400b81df0092239c45d803f08e6024c010403f810e008691892732442059c017803325bd005e01a841b002a073c010845703a608dc00d819b2446059c00b8393007e20143bb90312d3901260ef802b27e6487c2ca8048806b507401a4007800e073c035404982860112020c48902cd003e07480490082160c0074001800204f2024c00102750116000835c806b000415f402b80021afa00dc00108e10066000802a802b0004218401380020262008c00102d1003600c94148003003400085b501d10036006802f03160002006c19b001a0db4000400d80220144009855b01e6095c2ac803506aa00543c883ab001a1f541408045000214d402480c305be006c0fd869b0476219c40d81ab0e421bb4151401ba01e3d7c808973b0d2a006a024c01300a2095c0088035075600442ad8051008a14d47588efb1dea1a5412a404580a20012020ce3100e900fe2048144806f1024020402d980e01d2015c35700e900a62048704804356d403a401788120e8200ac795002500460cd80010322014400280d5197a4dc449588a90002030c32e856b1902004c140825704d61c1400892251c62017c097401180a2001400085352a7a016c71580371c71000600a8001024a028c2ca819b0006004400680d50cba03e4002856b01c614ac3bb83f90f521b5c010835b023200bc00b87b5122e247c49188c1121222840d096ad08a10086196825707aa4aec0174017810a00f200ac16500a2005408c800121d2028a00ac00100a203e4051832d002a00440cd401584ae43a2000c017002a0004010802f0db616bc10e402180a20462000c0150042046415d8000804343a400b40158042066c00180d50029005e010801700b205ac017401780a205940cd8119002e00bc1ad815d03061ddc22e97228043014407c40158ace0054196400f92ce01d2004c74500790016010800500ce00a40048245001e00ac52f801c80570104a54837712ce3b4c05280f0801f002422e824480170e9411a4009800a00a4057845502e606ac3a6814c800b00a404780210aa600b400480b3001617340078005013e0e0c0b7830721b2200c217400b86da0122004c5532bf21a9c00a800902ce07fc8a787e90f45002622f800f005202b401085532bf205bc18381030012001404f808f002a0fa41bb82e300825dac307800b08a208bc1d6400b809620140834005805200b42a986a70056008404f80ad011e0054017816f060e00fc08195f9000a001c0058009282a01548a781ff02ce061cae081d70c1e174416f8052807f02bc04f80ad011e02cc01f86a708be013a01fc5530336173437f85e7007e06b40d386a701ae011486382c5030e183c03281d6808b035c37f836d0d4e0a8402483bf02a246fc0c388050d96029a01fc16702da0cbc089803f0219003e0168553004200a405780ad002a011418d800e80ab1bd44e940498d4e1a0c09180470e62488ca7e8c8f00e5003e1308da92a76003c29884da805b154c09d80208057008401480af015a0054140802b0042064c00a8029015a02bc1408021011e0de4b268d4f1a6e0a4c67a402b826a2372010c02b005202b4057801500420fbc017402b805200ac2e68021011e5932015c0210052028c13b817f04f1008601480a3015e02b40478015023217d416480210d561bfc015912b0bca01240cd87970fc610040a993c10059012622f80208057011422f832c804300a40568015015e0464161802b00420fa402480050012011419a8773229633b2024c015005600841f48029015a02bc08c82c901b6) (q (ReplayFast.packedGroup 3 0x16a432380030cce239c45d9273005e000400287770f56290c3668014800b001c0028001039e00242d486470cce239c45d9273005e1f0c00182cd0cb654d491881670cea062448680428003001c00485a90c8e199c47388bb24e600bc42388e5112a238c3e18003000200f401c802500761ecc3d79327268e1b3c36a8777004e0b3432d9535089e171c3bd85d7031a059c4f180f72196095c268870d019e0cb498c80d30231002600387090006000401e851d002616a4323866711c6239c4748885118222ec4849273005e002c22a8009255a15cc3b0876306721b3497880150075002e00385a90c8e199c47388bb24e6) (ReplayFast.packedGroup 1 0x6001433388ef1142478400040058c8e001a001c5a9000d00060cd80070026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36633 : (runProg 6 (evenMask 217) (s36633,get4 s36633 0) p36633).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1910 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6241 := (m.poolC false [15, 20] [40] 0 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6493 := (m.poolC false [24, 27] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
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
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h27 h28 h30 h48 h56 h60 h64 h78 h80 h87 h91 h112 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u44 := (R u60 (R u48 (R u43 Z2248 43) 48) 60)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s36633 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 (R u127 Z3242 127) 128),(R Z7655 u30 30),(R u1 Z3 1)⟩,⟨(R u45 Z631 45),Z4276,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R Z1462 u91 91) u124 124),Z5212,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u107 Z2230 107),(R Z6973 u30 30),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z165,Z3569,(R Z7791 u30 30),Z165⟩,⟨Z989,Z4596,Z989,Z989⟩,⟨Z1652,Z5464,Z1652,Z1652⟩,⟨(R u113 Z2516 113),(R Z7217 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z296,Z3823,Z296,Z296⟩,⟨Z1122,Z4862,Z1122,Z1122⟩,⟨Z1874,Z6058,Z1874,Z1874⟩,⟨(R u113 Z2720 113),(R (R (R Z7344 u16 16) u30 30) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z443 65),Z4092,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1241,(R Z5058 u78 78),Z1241,Z1241⟩,⟨Z2029,(R (R Z6766 u16 16) u80 80),Z2029,Z2029⟩,⟨(R u60 Z2958 60),(R Z7459 u30 30),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3352,Z7683,(R u65 Z34 65)⟩,⟨Z724,Z4344,Z724,Z724⟩,⟨Z1500,Z5262,Z1500,Z1500⟩,⟨(R u45 Z2307 45),(R Z7005 u30 30),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z185,Z3619,Z185,Z185⟩,⟨Z1020,Z4741,Z1020,Z1020⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5608,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2551 113),(R Z7260 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z331,Z3863,Z331,Z331⟩,⟨Z1141,(R Z4919 u78 78),Z1141,Z1141⟩,⟨(R u45 Z1899 45),(R (R Z6250 u16 16) u80 80),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2759,(R (R (R Z7366 u16 16) u30 30) u80 80),Z2759,Z2759⟩⟩,⟨⟨Z484,(R Z4145 u78 78),Z484,Z484⟩,⟨(R Z1301 u91 91),(R Z5086 u78 78),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u56 (R u48 Z2057 48) 56),(R Z6809 u30 30),(R u56 (R u48 Z2057 48) 56),(R u56 (R u48 Z2057 48) 56)⟩,⟨(R Z2996 u124 124),(R (R Z7522 u28 28) u30 30),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3418,(R (R Z7736 u28 28) u30 30),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4440,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1552,Z5321,Z1552,Z1552⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R Z7065 u16 16) u80 80),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨(R u65 Z227 65),Z3680,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1037,Z4769,Z1037,Z1037⟩,⟨Z1778,Z5709,Z1778,Z1778⟩,⟨(R u113 Z2612 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z360,Z3985,Z360,Z360⟩,⟨(R u23 Z1159 23),Z4950,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1966,Z6382,Z1966,Z1966⟩,⟨(R u56 (R u23 Z2791 23) 56),(R (R Z7392 u16 16) u80 80),(R u56 (R u23 Z2791 23) 56),(R u56 (R u23 Z2791 23) 56)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z4168 u78 78),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1337,(R Z5138 u78 78),Z1337,Z1337⟩,⟨(R (R Z2099 u112 112) u120 120),(R Z6892 u30 30),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨(R u45 Z3125 45),Z7583,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3488,(R Z7760 u28 28),(R u65 Z126 65)⟩,⟨Z926,Z4546,Z926,Z926⟩,⟨(R u23 Z1580 23),Z5380,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64),(R Z7138 u30 30),(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64),(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64)⟩⟩,⟨⟨Z264,Z3756,Z264,Z264⟩,⟨(R Z1091 u87 87),Z4807,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1833,Z5762,Z1833,Z1833⟩,⟨Z2670,(R (R Z7324 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z392,Z4044,Z392,Z392⟩,⟨(R u23 Z1204 23),Z5004,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z1989,(R Z6582 u30 30),Z1989,Z1989⟩,⟨(R (R u56 Z2861 56) u64 64),Z7429,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4216,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨Z1354,(R Z5166 u78 78),Z1354,Z1354⟩,⟨Z2196,(R (R Z6927 u16 16) u80 80),Z2196,Z2196⟩,⟨(R (R Z3184 u30 30) u64 64),Z7628,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 (R u127 Z3294 127) 128),Z7661,(R u65 Z21 65)⟩,⟨(R u109 Z657 109),Z4286,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1466,Z5220,Z1466,Z1466⟩,⟨(R u107 Z2238 107),(R Z6983 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z173,Z3575,Z7819,Z173⟩,⟨Z995,Z4628,Z995,Z995⟩,⟨(R u128 Z1658 128),Z5471,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u113 Z2521 113),(R Z7228 u28 28),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z300,Z3829,Z300,Z300⟩,⟨Z1126,Z4881,Z1126,Z1126⟩,⟨Z1878,(R (R Z6106 u16 16) u80 80),Z1878,Z1878⟩,⟨Z2734,(R (R (R (R Z7353 u16 16) u28 28) u30 30) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z459,Z4116,Z459,Z459⟩,⟨(R (R Z1250 u87 87) u120 120),(R Z5064 u78 78),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2041,(R (R Z6771 u16 16) u80 80),Z2041,Z2041⟩,⟨(R u60 Z2962 60),Z7476,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3373,(R Z7692 u28 28),(R u1 Z38 1)⟩,⟨(R (R Z749 u16 16) u47 47),Z4362,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1509,Z5270,Z1509,Z1509⟩,⟨(R u45 Z2311 45),Z7047,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z189,Z3637,Z189,Z189⟩,⟨Z1025,(R Z4751 u78 78),Z1025,Z1025⟩,⟨Z1754,Z5615,Z1754,Z1754⟩,⟨(R u113 Z2555 113),Z7285,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z344,Z3873,Z344,Z344⟩,⟨Z1145,Z4926,Z1145,Z1145⟩,⟨(R u109 Z1918 109),(R (R Z6265 u16 16) u80 80),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2777,(R (R Z7372 u16 16) u80 80),Z2777,Z2777⟩⟩,⟨⟨Z499,(R Z4149 u78 78),Z499,Z499⟩,⟨(R Z1306 u91 91),(R Z5093 u78 78),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u56 (R u48 Z2063 48) 56),(R Z6830 u30 30),(R u56 (R u48 Z2063 48) 56),(R u56 (R u48 Z2063 48) 56)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z7531 u30 30),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3437,(R Z7742 u28 28),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4446,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1560,Z5343,Z1560,Z1560⟩,⟨(R u48 (R u45 Z2332 45) 48),Z7076,(R u48 (R u45 Z2332 45) 48),(R u48 (R u45 Z2332 45) 48)⟩⟩,⟨⟨(R u65 Z237 65),Z3686,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1041,Z4775,Z1041,Z1041⟩,⟨Z1782,Z5718,Z1782,Z1782⟩,⟨(R u113 Z2617 113),(R (R Z7308 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z369,Z3998,Z369,Z369⟩,⟨(R u23 Z1163 23),Z4958,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1973,Z6466,Z1973,Z1973⟩,⟨(R u127 Z2830 127),(R Z7402 u30 30),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4190,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1342,(R Z5142 u78 78),Z1342,Z1342⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6911,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u109 Z3141 109),(R Z7593 u28 28),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨Z139,Z3512,(R Z7769 u30 30),Z139⟩,⟨Z933,Z4555,Z933,Z933⟩,⟨(R u27 (R u23 Z1589 23) 27),Z5406,(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,⟨(R (R u48 (R (R (R Z2460 u16 16) u44 44) u47 47) 48) u64 64),Z7165,(R (R u48 (R (R (R Z2460 u16 16) u44 44) u47 47) 48) u64 64),(R (R u48 (R (R (R Z2460 u16 16) u44 44) u47 47) 48) u64 64)⟩⟩,⟨⟨Z269,Z3761,Z269,Z269⟩,⟨Z1096,Z4829,Z1096,Z1096⟩,⟨Z1850,Z5777,Z1850,Z1850⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z7328 u16 16) u80 80),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R Z401 u80 80),Z4058,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u23 Z1209 23),Z5013,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z1993,Z6638,Z1993,Z1993⟩,⟨(R u49 Z2902 49),(R Z7435 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z605,Z4245,Z605,Z605⟩,⟨Z1358,(R Z5181 u78 78),Z1358,Z1358⟩,⟨Z2201,Z6933,Z2201,Z2201⟩,⟨(R u128 Z3195 128),Z7639,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3321,Z7670,(R u65 Z25 65)⟩,⟨(R u109 Z664 109),Z4292,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1488 u30 30),Z5239,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u107 Z2270 107),(R Z6995 u28 28),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z177,Z3595,Z7837,Z177⟩,⟨Z1002,Z4686,Z1002,Z1002⟩,⟨(R u128 Z1666 128),Z5492,(R u128 Z1666 128),(R u128 Z1666 128)⟩,⟨(R u49 Z2527 49),(R Z7238 u28 28),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u23 Z308 23),Z3847,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1131,(R Z4906 u78 78),Z1131,Z1131⟩,⟨Z1885,(R (R Z6170 u16 16) u80 80),Z1885,Z1885⟩,⟨Z2742,(R (R (R Z7357 u16 16) u28 28) u80 80),Z2742,Z2742⟩⟩,⟨⟨Z470,(R Z4126 u78 78),Z470,Z470⟩,⟨Z1254,(R Z5071 u78 78),Z1254,Z1254⟩,⟨(R Z2047 u111 111),Z6781,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2979,(R Z7503 u30 30),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3392,(R Z7701 u30 30),(R u1 Z42 1)⟩,⟨(R (R Z772 u80 80) u111 111),Z4426,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1515,Z5283,Z1515,Z1515⟩,⟨(R u109 Z2316 109),(R (R Z7056 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z193,Z3644,Z193,Z193⟩,⟨Z1029,(R Z4757 u78 78),Z1029,Z1029⟩,⟨Z1769,Z5623,Z1769,Z1769⟩,⟨Z2574,(R (R Z7295 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R Z350 u87 87),Z3877,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1150 23),Z4935,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u109 Z1931 109),(R (R Z6278 u16 16) u80 80),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2781 u120 120),(R (R Z7377 u16 16) u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4154 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1317,(R Z5100 u78 78),Z1317,Z1317⟩,⟨(R u48 Z2067 48),(R Z6843 u28 28),(R u48 Z2067 48),(R u48 Z2067 48)⟩,⟨(R u60 (R (R (R Z3076 u28 28) u44 44) u59 59) 60),(R Z7568 u28 28),(R u60 (R (R (R Z3076 u28 28) u44 44) u59 59) 60),(R u60 (R (R (R Z3076 u28 28) u44 44) u59 59) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3456,(R Z7746 u28 28),(R u1 Z89 1)⟩,⟨Z906,Z4464,Z906,Z906⟩,⟨(R Z1570 u78 78),Z5363,(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u45 Z2336 45),(R Z7108 u28 28),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z249,Z3713,Z249,Z249⟩,⟨Z1051,Z4789,Z1051,Z1051⟩,⟨(R u43 Z1802 43),Z5730,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u60 Z2636 60),(R (R Z7314 u16 16) u80 80),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R Z379 u16 16),Z4008,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u23 Z1167 23),Z4981,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1980,Z6486,Z1980,Z1980⟩,⟨(R u56 Z2844 56),(R Z7414 u30 30),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u107 Z547 107),Z4202,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1346,(R Z5150 u78 78),Z1346,Z1346⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6919 u16 16) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u109 Z3150 109),(R Z7600 u30 30),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨Z151,Z3525,(R Z7777 u30 30),Z151⟩,⟨(R u27 (R u23 Z953 23) 27),Z4562,(R u27 (R u23 Z953 23) 27),(R u27 (R u23 Z953 23) 27)⟩,⟨(R u127 Z1614 127),Z5435,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u113 Z2508 113),(R (R (R Z7178 u16 16) u28 28) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z277,Z3765,Z277,Z277⟩,⟨Z1102,Z4849,Z1102,Z1102⟩,⟨(R Z1859 u44 44),Z5826,(R Z1859 u44 44),(R Z1859 u44 44)⟩,⟨(R u49 Z2688 49),(R (R (R Z7334 u16 16) u30 30) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z405 u80 80),Z4070,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1215,Z5022,Z1215,Z1215⟩,⟨Z2006,(R (R Z6715 u16 16) u80 80),Z2006,Z2006⟩,⟨(R u113 Z2934 113),(R Z7447 u28 28),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z613 u80 80),Z4254,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R (R u27 Z1383 27) u28 28) u59 59),Z5198,(R (R (R u27 Z1383 27) u28 28) u59 59),(R (R (R u27 Z1383 27) u28 28) u59 59)⟩,⟨Z2205,Z6940,Z2205,Z2205⟩,⟨(R u128 Z3199 128),(R Z7646 u28 28),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3327,Z7678,(R u65 Z29 65)⟩,⟨(R (R Z694 u16 16) u30 30),Z4326,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1493,Z5258,Z1493,Z1493⟩,⟨(R u45 Z2299 45),(R Z7001 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z181,Z3615,Z181,Z181⟩,⟨Z1016,Z4735,Z1016,Z1016⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5600,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2531 49),(R Z7251 u28 28),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u23 Z317 23),Z3859,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1135,(R Z4912 u78 78),Z1135,Z1135⟩,⟨Z1889,(R (R Z6234 u16 16) u80 80),Z1889,Z1889⟩,⟨(R u56 Z2748 56),(R (R (R Z7362 u16 16) u30 30) u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z477,(R Z4137 u78 78),Z477,Z477⟩,⟨(R u27 Z1270 27),(R Z5078 u78 78),(R u27 Z1270 27),(R u27 Z1270 27)⟩,⟨(R u48 Z2051 48),Z6794,(R u48 Z2051 48),(R u48 Z2051 48)⟩,⟨Z2992,(R Z7512 u28 28),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3401,Z7707,(R u65 Z62 65)⟩,⟨(R Z776 u111 111),Z4431,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1546,Z5314,Z1546,Z1546⟩,⟨(R u109 Z2324 109),(R (R Z7061 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3656,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1033,(R Z4761 u78 78),Z1033,Z1033⟩,⟨Z1774,Z5632,Z1774,Z1774⟩,⟨(R u113 Z2602 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z354,Z3974,Z354,Z354⟩,⟨(R u23 Z1154 23),Z4942,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1959,(R Z6314 u30 30),Z1959,Z1959⟩,⟨Z2785,(R (R Z7386 u16 16) u80 80),Z2785,Z2785⟩⟩,⟨⟨(R Z510 u78 78),(R Z4162 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1330 u28 28) u30 30),(R Z5119 u78 78),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨Z2079,(R Z6851 u30 30),Z2079,Z2079⟩,⟨(R u45 Z3111 45),Z7576,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3463,(R Z7755 u28 28),(R u65 Z116 65)⟩,⟨Z921,Z4526,Z921,Z921⟩,⟨(R u23 Z1574 23),Z5371,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u109 Z2360 109),(R Z7129 u28 28),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z258,Z3719,Z258,Z258⟩,⟨Z1076,Z4802,Z1076,Z1076⟩,⟨(R u107 Z1819 107),Z5754,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R Z7320 u16 16) u80 80),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z385,Z4020,Z385,Z385⟩,⟨(R u23 Z1173 23),Z4985,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z1984,(R (R Z6534 u28 28) u30 30),Z1984,Z1984⟩,⟨(R u56 Z2852 56),Z7423,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z565,Z4212,Z565,Z565⟩,⟨Z1350,(R Z5158 u78 78),Z1350,Z1350⟩,⟨(R Z2176 u44 44),(R (R (R Z6923 u16 16) u30 30) u80 80),(R Z2176 u44 44),(R Z2176 u44 44)⟩,⟨(R Z3179 u64 64),Z7618,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨Z160,Z3536,(R Z7784 u30 30),Z160⟩,⟨(R (R Z984 u87 87) u91 91),Z4567,(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z5456,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2512 113),Z7190,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z289,Z3774,Z289,Z289⟩,⟨Z1111,Z4857,Z1111,Z1111⟩,⟨Z1866,(R Z5994 u30 30),Z1866,Z1866⟩,⟨(R u113 Z2713 113),(R (R Z7338 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z429,Z4082,Z429,Z429⟩,⟨(R u56 Z1220 56),Z5034,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R Z2021 u47 47),Z6736,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u60 Z2947 60),(R Z7455 u30 30),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z617 u80 80),Z4272,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1451,Z5202,Z1451,Z1451⟩,⟨(R (R (R (R u43 Z2225 43) u44 44) u47 47) u59 59),(R Z6961 u28 28),(R (R (R (R u43 Z2225 43) u44 44) u47 47) u59 59),(R (R (R (R u43 Z2225 43) u44 44) u47 47) u59 59)⟩,⟨Z3209,(R Z7650 u28 28),Z3209,Z3209⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u128 (R u127 Z3244 127) 128),(R Z7656 u30 30),(R u1 Z18 1)⟩,⟨(R u45 Z633 45),Z4280,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1463 u91 91) u124 124),Z5213,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u107 Z2232 107),Z6976,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z166,Z3570,(R Z7792 u30 30),Z166⟩,⟨Z990,Z4600,Z990,Z990⟩,⟨Z1653,Z5465,Z1653,Z1653⟩,⟨(R u113 Z2517 113),(R Z7218 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3826,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1123,Z4866,Z1123,Z1123⟩,⟨Z1875,(R Z6062 u28 28),Z1875,Z1875⟩,⟨(R u113 Z2725 113),(R (R Z7345 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4096,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1244,(R Z5060 u78 78),Z1244,Z1244⟩,⟨Z2032,(R (R Z6767 u16 16) u80 80),Z2032,Z2032⟩,⟨(R u60 Z2959 60),Z7462,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨Z35,Z3357,(R (R Z7688 u28 28) u30 30),Z35⟩,⟨(R (R Z746 u16 16) u47 47),Z4346,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1503,Z5266,Z1503,Z1503⟩,⟨(R u45 Z2308 45),(R Z7006 u30 30),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z186,Z3620,Z186,Z186⟩,⟨Z1021,Z4743,Z1021,Z1021⟩,⟨Z1731,Z5609,Z1731,Z1731⟩,⟨(R u113 Z2552 113),(R Z7263 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z333,Z3864,Z333,Z333⟩,⟨Z1142,Z4921,Z1142,Z1142⟩,⟨(R u45 Z1904 45),(R (R (R Z6253 u16 16) u28 28) u80 80),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2768,(R (R (R Z7367 u16 16) u30 30) u80 80),Z2768,Z2768⟩⟩,⟨⟨Z488,(R Z4146 u78 78),Z488,Z488⟩,⟨(R Z1302 u91 91),(R Z5089 u78 78),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u48 Z2058 48),(R Z6819 u28 28),(R u48 Z2058 48),(R u48 Z2058 48)⟩,⟨Z2997,(R Z7523 u28 28),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3432,(R (R Z7737 u28 28) u30 30),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4442,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1554,Z5325,Z1554,Z1554⟩,⟨Z2329,(R (R Z7066 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨(R u65 Z231 65),Z3682,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1038,Z4771,Z1038,Z1038⟩,⟨Z1779,Z5710,Z1779,Z1779⟩,⟨(R u113 Z2613 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z363,Z3987,Z363,Z363⟩,⟨(R u23 Z1160 23),Z4953,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1967,Z6450,Z1967,Z1967⟩,⟨(R u56 (R u23 Z2794 23) 56),(R (R Z7393 u16 16) u80 80),(R u56 (R u23 Z2794 23) 56),(R u56 (R u23 Z2794 23) 56)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4182 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1338,(R Z5139 u78 78),Z1338,Z1338⟩,⟨(R (R Z2100 u112 112) u120 120),Z6895,(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨(R u127 (R u109 Z3134 109) 127),Z7584,(R u127 (R u109 Z3134 109) 127),(R u127 (R u109 Z3134 109) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3491,(R Z7761 u28 28),(R u65 Z127 65)⟩,⟨Z930,Z4548,Z930,Z930⟩,⟨(R u27 (R u23 Z1583 23) 27),Z5384,(R u27 (R u23 Z1583 23) 27),(R u27 (R u23 Z1583 23) 27)⟩,⟨(R u48 (R (R (R Z2457 u16 16) u44 44) u47 47) 48),(R Z7140 u30 30),(R u48 (R (R (R Z2457 u16 16) u44 44) u47 47) 48),(R u48 (R (R (R Z2457 u16 16) u44 44) u47 47) 48)⟩⟩,⟨⟨Z265,Z3758,Z265,Z265⟩,⟨Z1093,Z4811,Z1093,Z1093⟩,⟨Z1837,Z5766,Z1837,Z1837⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7325 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z395,(R Z4050 u78 78),Z395,Z395⟩,⟨(R u56 (R u23 Z1205 23) 56),Z5006,(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨Z1990,(R Z6586 u30 30),Z1990,Z1990⟩,⟨(R (R u56 Z2864 56) u64 64),Z7430,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z593,Z4220,Z593,Z593⟩,⟨Z1355,(R Z5170 u78 78),Z1355,Z1355⟩,⟨Z2197,(R (R Z6928 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u128 Z3185 128),(R Z7633 u28 28),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 (R (R (R Z3316 u112 112) u120 120) u124 124) 128),Z7664,(R u65 Z22 65)⟩,⟨(R u109 Z659 109),Z4288,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1477,Z5236,Z1477,Z1477⟩,⟨(R u107 Z2239 107),Z6987,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z174,Z3578,Z7833,Z174⟩,⟨Z996,Z4644,Z996,Z996⟩,⟨(R u128 Z1660 128),Z5479,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u49 Z2524 49),(R Z7229 u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u23 Z303 23),Z3830,(R u23 Z303 23),(R u23 Z303 23)⟩,⟨Z1127,Z4892,Z1127,Z1127⟩,⟨Z1879,(R Z6130 u28 28),Z1879,Z1879⟩,⟨(R u56 Z2736 56),(R (R (R Z7354 u16 16) u28 28) u80 80),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z460,(R Z4122 u78 78),Z460,Z460⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z5065 u78 78),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R Z2043 u111 111),(R (R Z6773 u16 16) u80 80),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2965,Z7484,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3375,(R Z7693 u28 28),(R u1 Z39 1)⟩,⟨(R Z750 u47 47),Z4363,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1510,Z5271,Z1510,Z1510⟩,⟨(R (R u45 Z2312 45) u47 47),(R (R Z7053 u16 16) u80 80),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩⟩,⟨⟨Z190,Z3639,Z190,Z190⟩,⟨Z1026,(R Z4752 u78 78),Z1026,Z1026⟩,⟨Z1755,Z5617,Z1755,Z1755⟩,⟨(R u113 Z2556 113),Z7288,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3874,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1146,Z4927,Z1146,Z1146⟩,⟨(R u109 Z1924 109),(R (R Z6266 u16 16) u80 80),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2778,(R (R Z7373 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z500,(R Z4150 u78 78),Z500,Z500⟩,⟨Z1307,(R Z5094 u78 78),Z1307,Z1307⟩,⟨(R u48 Z2064 48),Z6831,(R u48 Z2064 48),(R u48 Z2064 48)⟩,⟨(R (R u60 (R (R Z3073 u44 44) u59 59) 60) u64 64),(R Z7532 u30 30),(R (R u60 (R (R Z3073 u44 44) u59 59) 60) u64 64),(R (R u60 (R (R Z3073 u44 44) u59 59) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3452,(R Z7743 u28 28),(R u65 Z71 65)⟩,⟨Z883,Z4447,Z883,Z883⟩,⟨Z1563,Z5344,Z1563,Z1563⟩,⟨(R u48 (R u45 Z2333 45) 48),(R Z7086 u30 30),(R u48 (R u45 Z2333 45) 48),(R u48 (R u45 Z2333 45) 48)⟩⟩,⟨⟨(R u65 Z239 65),Z3707,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1042,Z4778,Z1042,Z1042⟩,⟨Z1784,Z5719,Z1784,Z1784⟩,⟨Z2626,(R (R (R Z7310 u16 16) u28 28) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z372,Z3999,Z372,Z372⟩,⟨(R u23 Z1164 23),Z4960,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1975,Z6469,Z1975,Z1975⟩,⟨(R (R Z2836 u87 87) u120 120),Z7406,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4191,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨Z1343,(R Z5146 u78 78),Z1343,Z1343⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6913,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u127 (R u109 Z3143 109) 127),(R Z7595 u28 28),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩⟩,⟨⟨⟨Z141,Z3517,(R Z7772 u30 30),Z141⟩,⟨Z934,Z4556,Z934,Z934⟩,⟨Z1601,Z5432,Z1601,Z1601⟩,⟨(R u49 Z2505 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z270,Z3762,Z270,Z270⟩,⟨Z1098,Z4830,Z1098,Z1098⟩,⟨Z1853,Z5789,Z1853,Z1853⟩,⟨Z2681,(R (R Z7329 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z402,Z4060,Z402,Z402⟩,⟨(R u56 (R u23 Z1210 23) 56),Z5014,(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨Z1994,Z6678,Z1994,Z1994⟩,⟨(R u113 Z2921 113),(R (R Z7444 u28 28) u30 30),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z607,Z4246,Z607,Z607⟩,⟨Z1359,Z5193,Z1359,Z1359⟩,⟨Z2202,Z6934,Z2202,Z2202⟩,⟨(R u128 Z3196 128),Z7641,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3322,Z7673,(R u65 Z26 65)⟩,⟨(R Z665 u78 78),Z4306,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1489 u30 30),Z5240,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2272 107),(R Z6996 u28 28),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z178,Z3596,Z7843,Z178⟩,⟨Z1005,Z4688,Z1005,Z1005⟩,⟨(R u128 Z1669 128),Z5497,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u49 Z2528 49),(R Z7239 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z309,Z3848,Z309,Z309⟩,⟨Z1132,(R Z4908 u78 78),Z1132,Z1132⟩,⟨Z1886,Z6186,Z1886,Z1886⟩,⟨(R u56 Z2745 56),(R (R (R Z7358 u16 16) u28 28) u80 80),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z471,(R Z4128 u78 78),Z471,Z471⟩,⟨(R u27 Z1255 27),(R Z5073 u78 78),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨(R Z2048 u111 111),(R Z6783 u28 28),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2989,Z7504,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3394,(R Z7702 u30 30),(R u1 Z43 1)⟩,⟨(R (R Z773 u80 80) u111 111),Z4428,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1516,Z5290,Z1516,Z1516⟩,⟨(R u109 Z2317 109),(R (R (R Z7058 u16 16) u28 28) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z194,Z3649,Z194,Z194⟩,⟨Z1030,(R Z4758 u78 78),Z1030,Z1030⟩,⟨Z1770,Z5625,Z1770,Z1770⟩,⟨Z2575,(R (R Z7296 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R Z351 u87 87),Z3878,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1151 23),Z4937,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1939,(R (R Z6282 u16 16) u80 80),Z1939,Z1939⟩,⟨(R Z2782 u120 120),(R (R Z7379 u16 16) u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4156 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1327,(R Z5116 u78 78),Z1327,Z1327⟩,⟨(R u56 Z2068 56),(R Z6846 u28 28),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R (R u60 (R (R (R Z3077 u28 28) u44 44) u59 59) 60) u64 64),(R Z7569 u30 30),(R (R u60 (R (R (R Z3077 u28 28) u44 44) u59 59) 60) u64 64),(R (R u60 (R (R (R Z3077 u28 28) u44 44) u59 59) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3458,(R Z7748 u28 28),(R u1 Z91 1)⟩,⟨Z907,Z4514,Z907,Z907⟩,⟨(R Z1571 u78 78),Z5364,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u45 Z2337 45),(R Z7109 u30 30),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z251,Z3715,Z251,Z251⟩,⟨(R u23 Z1056 23),Z4790,(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z1807,Z5732,Z1807,Z1807⟩,⟨(R u60 Z2637 60),(R (R Z7315 u16 16) u80 80),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z380,Z4010,Z380,Z380⟩,⟨(R u23 Z1168 23),Z4982,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1981,(R Z6493 u28 28),Z1981,Z1981⟩,⟨(R u56 Z2846 56),Z7417,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u107 Z551 107),Z4203,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1347,(R Z5151 u78 78),Z1347,Z1347⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6920 u16 16) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u109 Z3151 109),(R Z7601 u30 30),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨Z152,Z3527,(R Z7779 u30 30),Z152⟩,⟨(R u27 (R u23 Z954 23) 27),Z4564,(R u27 (R u23 Z954 23) 27),(R u27 (R u23 Z954 23) 27)⟩,⟨(R (R Z1619 u87 87) u91 91),Z5437,(R (R Z1619 u87 87) u91 91),(R (R Z1619 u87 87) u91 91)⟩,⟨(R u113 Z2509 113),(R (R (R Z7179 u16 16) u30 30) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z283,Z3767,Z283,Z283⟩,⟨Z1105,Z4850,Z1105,Z1105⟩,⟨(R Z1862 u44 44),Z5841,(R Z1862 u44 44),(R Z1862 u44 44)⟩,⟨Z2705,(R (R Z7335 u16 16) u80 80),Z2705,Z2705⟩⟩,⟨⟨Z406,Z4072,Z406,Z406⟩,⟨(R u56 Z1216 56),Z5023,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z2017 u47 47),Z6719,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u113 Z2937 113),(R Z7448 u28 28),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z614 u80 80),Z4256,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R (R u27 Z1384 27) u28 28) u59 59),Z5199,(R (R (R u27 Z1384 27) u28 28) u59 59),(R (R (R u27 Z1384 27) u28 28) u59 59)⟩,⟨Z2206,Z6942,Z2206,Z2206⟩,⟨(R u128 Z3200 128),(R Z7647 u28 28),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3328,Z7679,(R u65 Z30 65)⟩,⟨(R (R Z695 u16 16) u30 30),Z4327,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1494,Z5259,Z1494,Z1494⟩,⟨(R u45 Z2300 45),(R Z7002 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z182,Z3616,Z182,Z182⟩,⟨Z1017,Z4736,Z1017,Z1017⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5601,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2532 49),(R Z7252 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u23 Z320 23),Z3860,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1137,(R Z4913 u78 78),Z1137,Z1137⟩,⟨Z1890,(R (R Z6241 u16 16) u80 80),Z1890,Z1890⟩,⟨(R u56 Z2749 56),(R (R (R Z7363 u16 16) u30 30) u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z478,(R Z4138 u78 78),Z478,Z478⟩,⟨Z1279,(R Z5079 u78 78),Z1279,Z1279⟩,⟨(R u56 Z2052 56),(R Z6796 u28 28),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R Z2993 u124 124),(R Z7513 u30 30),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3405,Z7725,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4433,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1547,Z5316,Z1547,Z1547⟩,⟨(R u109 Z2325 109),(R (R Z7062 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3672,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1034,(R Z4762 u78 78),Z1034,Z1034⟩,⟨Z1775,Z5636,Z1775,Z1775⟩,⟨(R u113 Z2603 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z356,Z3976,Z356,Z356⟩,⟨(R u23 Z1155 23),Z4944,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1962,Z6334,Z1962,Z1962⟩,⟨(R Z2786 u120 120),(R (R Z7388 u16 16) u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4164 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1334,(R Z5120 u78 78),Z1334,Z1334⟩,⟨Z2082,(R (R Z6885 u16 16) u80 80),Z2082,Z2082⟩,⟨(R u45 Z3113 45),(R Z7578 u28 28),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3464,(R Z7756 u28 28),(R u65 Z117 65)⟩,⟨Z922,Z4528,Z922,Z922⟩,⟨Z1575,Z5373,Z1575,Z1575⟩,⟨(R u109 Z2361 109),(R Z7131 u28 28),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z261,Z3722,Z261,Z261⟩,⟨Z1077,Z4803,Z1077,Z1077⟩,⟨(R u107 Z1827 107),Z5755,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u56 Z2647 56),(R (R Z7321 u16 16) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z386,Z4024,Z386,Z386⟩,⟨Z1201,Z4989,Z1201,Z1201⟩,⟨Z1985,(R Z6554 u28 28),Z1985,Z1985⟩,⟨(R u56 Z2853 56),(R Z7424 u28 28),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4213,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1351,(R Z5159 u78 78),Z1351,Z1351⟩,⟨(R Z2177 u44 44),(R (R Z6924 u16 16) u80 80),(R Z2177 u44 44),(R Z2177 u44 44)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7619,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z161,Z3540,(R Z7787 u30 30),Z161⟩,⟨(R Z985 u87 87),Z4568,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5457,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2513 113),(R Z7192 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z292,Z3803,Z292,Z292⟩,⟨Z1114,Z4859,Z1114,Z1114⟩,⟨Z1867,Z6034,Z1867,Z1867⟩,⟨(R u113 Z2714 113),(R (R Z7339 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4083,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u56 Z1221 56),Z5036,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2025,(R Z6754 u28 28),Z2025,Z2025⟩,⟨(R u60 Z2949 60),(R Z7456 u30 30),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z618,Z4273,Z618,Z618⟩,⟨Z1453,Z5206,Z1453,Z1453⟩,⟨(R u107 Z2226 107),(R Z6962 u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u128 (R u127 Z3238 127) 128),(R Z7652 u30 30),(R u128 (R u127 Z3238 127) 128),(R u128 (R u127 Z3238 127) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u128 (R u127 Z3246 127) 128),(R Z7657 u30 30),(R u65 Z19 65)⟩,⟨(R u45 Z634 45),Z4282,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1464 u91 91) u124 124),Z5214,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u107 Z2233 107),Z6978,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z167,Z3572,Z7806,Z167⟩,⟨Z992,Z4616,Z992,Z992⟩,⟨(R u128 Z1655 128),Z5466,(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R u113 Z2518 113),Z7223,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3827,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1124,Z4868,Z1124,Z1124⟩,⟨Z1876,(R Z6066 u30 30),Z1876,Z1876⟩,⟨(R u113 Z2726 113),(R (R Z7349 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4100,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1248 u87 87),(R Z5062 u78 78),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2035,(R (R (R Z6769 u16 16) u28 28) u80 80),Z2035,Z2035⟩,⟨(R u60 Z2960 60),Z7468,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3359,(R Z7689 u28 28),(R u1 Z36 1)⟩,⟨(R (R Z747 u16 16) u47 47),Z4348,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1506,Z5268,Z1506,Z1506⟩,⟨(R u45 Z2309 45),(R Z7007 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z187,Z3632,Z187,Z187⟩,⟨Z1022,Z4745,Z1022,Z1022⟩,⟨Z1742,Z5610,Z1742,Z1742⟩,⟨(R u113 Z2553 113),Z7267,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z335,Z3866,Z335,Z335⟩,⟨Z1143,Z4922,Z1143,Z1143⟩,⟨(R u45 Z1905 45),(R (R (R Z6254 u16 16) u28 28) u80 80),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2769,(R (R (R Z7368 u16 16) u30 30) u80 80),Z2769,Z2769⟩⟩,⟨⟨Z489,(R Z4147 u78 78),Z489,Z489⟩,⟨(R Z1304 u91 91),(R Z5091 u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u56 Z2059 56),Z6824,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R Z2998 u124 124),(R Z7525 u28 28),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3433,(R (R Z7738 u28 28) u30 30),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4444,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1556,Z5341,Z1556,Z1556⟩,⟨(R u48 (R u45 Z2330 45) 48),(R Z7072 u28 28),(R u48 (R u45 Z2330 45) 48),(R u48 (R u45 Z2330 45) 48)⟩⟩,⟨⟨(R u65 Z232 65),Z3683,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1039,Z4773,Z1039,Z1039⟩,⟨Z1780,Z5711,Z1780,Z1780⟩,⟨(R u113 Z2614 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z365,Z3988,Z365,Z365⟩,⟨(R u23 Z1161 23),Z4955,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1969,(R Z6454 u28 28),Z1969,Z1969⟩,⟨(R u56 (R u23 Z2797 23) 56),Z7399,(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),(R Z4184 u78 78),(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨Z1339,(R Z5140 u78 78),Z1339,Z1339⟩,⟨(R (R Z2101 u112 112) u120 120),(R Z6907 u28 28),(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨(R u109 Z3137 109),(R (R Z7588 u28 28) u30 30),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3495,(R Z7763 u28 28),(R u65 Z128 65)⟩,⟨Z931,Z4553,Z931,Z931⟩,⟨(R u27 Z1584 27),Z5388,(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R (R u48 (R (R (R Z2458 u16 16) u44 44) u47 47) 48) u64 64),(R Z7143 u30 30),(R (R u48 (R (R (R Z2458 u16 16) u44 44) u47 47) 48) u64 64),(R (R u48 (R (R (R Z2458 u16 16) u44 44) u47 47) 48) u64 64)⟩⟩,⟨⟨Z267,Z3759,Z267,Z267⟩,⟨(R Z1094 u87 87),Z4827,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1847,Z5768,Z1847,Z1847⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7326 u16 16) u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z398,(R Z4052 u78 78),Z398,Z398⟩,⟨(R u23 Z1206 23),Z5010,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z1991,(R Z6590 u30 30),Z1991,Z1991⟩,⟨(R (R u56 Z2865 56) u64 64),Z7432,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z594,Z4224,Z594,Z594⟩,⟨Z1356,(R Z5172 u78 78),Z1356,Z1356⟩,⟨Z2198,(R (R Z6929 u16 16) u80 80),Z2198,Z2198⟩,⟨(R u128 Z3186 128),(R Z7634 u30 30),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,Z7665,(R u65 Z23 65)⟩,⟨(R u109 Z660 109),Z4290,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1479,Z5237,Z1479,Z1479⟩,⟨(R u107 Z2240 107),Z6988,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z175,Z3589,Z7834,Z175⟩,⟨Z999,Z4652,Z999,Z999⟩,⟨Z1662,Z5482,Z1662,Z1662⟩,⟨(R u49 Z2525 49),Z7234,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z304,Z3831,Z304,Z304⟩,⟨Z1128,(R Z4904 u78 78),Z1128,Z1128⟩,⟨Z1880,(R Z6134 u30 30),Z1880,Z1880⟩,⟨(R u56 Z2737 56),(R (R (R Z7355 u16 16) u28 28) u80 80),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z463,(R Z4124 u78 78),Z463,Z463⟩,⟨(R (R Z1252 u87 87) u120 120),(R Z5066 u78 78),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R Z2044 u111 111),(R (R Z6774 u16 16) u80 80),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2971,(R Z7492 u30 30),Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3378,(R Z7694 u28 28),(R u1 Z40 1)⟩,⟨Z764,Z4364,Z764,Z764⟩,⟨Z1513,Z5275,Z1513,Z1513⟩,⟨(R u109 Z2314 109),(R (R Z7054 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z191,Z3641,Z191,Z191⟩,⟨Z1027,(R Z4753 u78 78),Z1027,Z1027⟩,⟨Z1756,Z5618,Z1756,Z1756⟩,⟨(R u113 Z2557 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z348,Z3875,Z348,Z348⟩,⟨Z1147,Z4928,Z1147,Z1147⟩,⟨(R u109 Z1925 109),(R (R Z6270 u16 16) u80 80),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2779,(R (R Z7374 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z501,(R Z4151 u78 78),Z501,Z501⟩,⟨Z1315,(R Z5095 u78 78),Z1315,Z1315⟩,⟨(R u56 Z2065 56),Z6836,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R Z7537 u30 30),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3454,(R Z7744 u28 28),Z87⟩,⟨Z894,Z4448,Z894,Z894⟩,⟨(R Z1566 u78 78),Z5346,(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u45 Z2334 45),(R Z7098 u30 30),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z244,Z3708,Z244,Z244⟩,⟨(R u23 Z1044 23),Z4782,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R u43 Z1789 43),Z5723,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2628,(R (R (R Z7311 u16 16) u30 30) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R Z377 u16 16),Z4000,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u23 Z1165 23),Z4964,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1976,Z6470,Z1976,Z1976⟩,⟨(R u56 Z2841 56),Z7411,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u107 Z542 107),Z4192,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1344,(R Z5148 u78 78),Z1344,Z1344⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6917 u16 16) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u127 (R u109 Z3145 109) 127),(R Z7597 u30 30),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩⟩,⟨⟨⟨Z146,Z3521,(R Z7774 u30 30),Z146⟩,⟨Z936,Z4558,Z936,Z936⟩,⟨(R u127 Z1602 127),Z5433,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u113 Z2506 113),(R (R Z7175 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z272,Z3763,Z272,Z272⟩,⟨Z1099,Z4832,Z1099,Z1099⟩,⟨Z1856,Z5794,Z1856,Z1856⟩,⟨(R u49 Z2682 49),(R (R Z7330 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z403 u80 80),Z4062,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u56 (R u23 Z1211 23) 56),Z5015,(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨Z1995,Z6694,Z1995,Z1995⟩,⟨(R u113 Z2924 113),(R Z7445 u28 28),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z611,Z4247,Z611,Z611⟩,⟨(R u27 Z1371 27),Z5195,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2203,(R Z6936 u28 28),Z2203,Z2203⟩,⟨(R u128 Z3197 128),(R (R Z7643 u28 28) u30 30),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3325,Z7674,(R u65 Z27 65)⟩,⟨(R (R Z692 u16 16) u30 30),Z4308,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R Z1490 u30 30),Z5241,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2277 107),(R Z6997 u28 28),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z179,Z3613,Z179,Z179⟩,⟨Z1008,(R Z4733 u78 78),Z1008,Z1008⟩,⟨(R Z1672 u80 80),Z5598,(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u49 Z2529 49),(R (R Z7248 u28 28) u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u23 Z310 23),Z3854,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1133,(R Z4910 u78 78),Z1133,Z1133⟩,⟨Z1887,(R Z6198 u30 30),Z1887,Z1887⟩,⟨(R u56 Z2746 56),(R (R (R Z7359 u16 16) u28 28) u80 80),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z472,(R Z4130 u78 78),Z472,Z472⟩,⟨(R u27 Z1266 27),(R Z5075 u78 78),(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨Z2049,(R Z6784 u30 30),Z2049,Z2049⟩,⟨Z2990,Z7507,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3395,(R Z7703 u30 30),(R u1 Z44 1)⟩,⟨(R (R Z774 u80 80) u111 111),Z4429,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1517,Z5296,Z1517,Z1517⟩,⟨(R u109 Z2322 109),(R (R (R Z7059 u16 16) u30 30) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3651,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1031,(R Z4759 u78 78),Z1031,Z1031⟩,⟨Z1771,Z5626,Z1771,Z1771⟩,⟨(R u49 Z2578 49),(R (R (R Z7297 u16 16) u28 28) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z352 u87 87),Z3879,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1152 23),Z4939,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1943,(R (R Z6286 u16 16) u80 80),Z1943,Z1943⟩,⟨(R Z2783 u120 120),(R (R Z7383 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4158 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R Z1328 u28 28) u30 30),(R Z5117 u78 78),(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨(R u56 (R u48 Z2069 48) 56),(R Z6849 u30 30),(R u56 (R u48 Z2069 48) 56),(R u56 (R u48 Z2069 48) 56)⟩,⟨(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64),Z7570,(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64),(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3460,(R Z7752 u28 28),(R u1 Z92 1)⟩,⟨Z908,Z4516,Z908,Z908⟩,⟨Z1572,Z5365,Z1572,Z1572⟩,⟨(R u45 Z2338 45),Z7110,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z255,Z3716,Z255,Z255⟩,⟨(R u23 Z1057 23),Z4793,(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨(R u107 Z1815 107),Z5741,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R Z7316 u16 16) u80 80),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z382,Z4012,Z382,Z382⟩,⟨(R u23 Z1170 23),Z4983,(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z1982,(R Z6498 u30 30),Z1982,Z1982⟩,⟨(R u56 Z2847 56),Z7419,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u107 Z556 107),Z4204,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1348,(R Z5155 u78 78),Z1348,Z1348⟩,⟨Z2155,(R (R Z6921 u16 16) u80 80),Z2155,Z2155⟩,⟨Z3158,(R Z7602 u30 30),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z158,Z3528,(R Z7782 u30 30),Z158⟩,⟨Z972,Z4565,Z972,Z972⟩,⟨Z1625,Z5441,Z1625,Z1625⟩,⟨(R u113 Z2510 113),(R (R Z7184 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z285,Z3769,Z285,Z285⟩,⟨Z1107,Z4851,Z1107,Z1107⟩,⟨(R Z1863 u44 44),Z5982,(R Z1863 u44 44),(R Z1863 u44 44)⟩,⟨(R u113 Z2708 113),(R (R Z7336 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z411 1),Z4080,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u56 Z1217 56),Z5027,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R Z2018 u47 47),(R Z6722 u30 30),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2942,(R Z7449 u28 28),Z2942,Z2942⟩⟩,⟨⟨Z615,Z4262,Z615,Z615⟩,⟨(R (R (R u27 Z1385 27) u28 28) u59 59),Z5200,(R (R (R u27 Z1385 27) u28 28) u59 59),(R (R (R u27 Z1385 27) u28 28) u59 59)⟩,⟨(R u43 Z2216 43),(R Z6950 u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3201,(R Z7648 u28 28),Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3337,Z7680,(R u65 Z31 65)⟩,⟨(R Z696 u30 30),Z4328,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1497,Z5260,Z1497,Z1497⟩,⟨(R u45 Z2301 45),(R Z7003 u30 30),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z183,Z3617,Z183,Z183⟩,⟨Z1018,Z4738,Z1018,Z1018⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5602,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2549 113),(R Z7253 u28 28),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z328,Z3861,Z328,Z328⟩,⟨Z1138,(R Z4914 u78 78),Z1138,Z1138⟩,⟨(R u45 Z1892 45),(R (R Z6242 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u56 Z2750 56),(R (R (R Z7364 u16 16) u30 30) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z481,(R Z4139 u78 78),Z481,Z481⟩,⟨Z1286,(R Z5080 u78 78),Z1286,Z1286⟩,⟨Z2053,Z6801,Z2053,Z2053⟩,⟨(R Z2994 u124 124),Z7514,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3412,(R (R Z7733 u28 28) u30 30),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4435,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1549,Z5317,Z1549,Z1549⟩,⟨(R u109 Z2326 109),(R (R Z7063 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3675,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1035,(R Z4766 u78 78),Z1035,Z1035⟩,⟨Z1776,Z5641,Z1776,Z1776⟩,⟨(R u113 Z2604 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z357,(R Z3978 u78 78),Z357,Z357⟩,⟨(R u23 Z1156 23),Z4945,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1964,(R Z6362 u28 28),Z1964,Z1964⟩,⟨Z2787,(R (R Z7389 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z512,(R Z4165 u78 78),Z512,Z512⟩,⟨Z1335,(R Z5121 u78 78),Z1335,Z1335⟩,⟨Z2088,Z6889,Z2088,Z2088⟩,⟨(R u45 Z3115 45),(R Z7579 u30 30),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3465,(R Z7757 u28 28),(R u65 Z118 65)⟩,⟨Z923,Z4530,Z923,Z923⟩,⟨(R u27 (R u23 Z1577 23) 27),Z5374,(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,⟨(R u109 Z2363 109),(R Z7132 u28 28),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z262,Z3733,Z262,Z262⟩,⟨(R Z1089 u87 87),Z4804,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u107 Z1828 107),Z5759,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u60 Z2648 60),(R (R (R Z7322 u16 16) u28 28) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z389,Z4025,Z389,Z389⟩,⟨(R u23 Z1202 23),Z5002,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z1986,(R Z6574 u30 30),Z1986,Z1986⟩,⟨(R u56 Z2856 56),(R Z7425 u30 30),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4214,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨Z1352,(R Z5163 u78 78),Z1352,Z1352⟩,⟨(R Z2178 u44 44),(R (R Z6925 u16 16) u80 80),(R Z2178 u44 44),(R Z2178 u44 44)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7620,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z163,Z3553,(R Z7788 u30 30),Z163⟩,⟨(R Z986 u91 91),Z4582,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5458,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2514 113),(R Z7193 u30 30),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3813,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1119 u30 30),Z4860,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1869,(R (R Z6038 u16 16) u80 80),Z1869,Z1869⟩,⟨(R u113 Z2718 113),(R (R Z7340 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4084,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1238,Z5045,Z1238,Z1238⟩,⟨Z2026,(R (R Z6764 u16 16) u80 80),Z2026,Z2026⟩,⟨(R u60 Z2950 60),(R Z7457 u30 30),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u45 Z622 45),Z4274,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1456,Z5209,Z1456,Z1456⟩,⟨(R u107 Z2228 107),Z6967,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u128 (R u127 Z3239 127) 128),(R Z7653 u30 30),(R u128 (R u127 Z3239 127) 128),(R u128 (R u127 Z3239 127) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R u127 (R Z3263 u111 111) 127),(R Z7658 u30 30),(R u65 Z20 65)⟩,⟨(R u45 Z637 45),Z4284,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R Z1465 u124 124),Z5216,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u107 Z2234 107),(R Z6982 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z172,Z3574,Z7810,Z172⟩,⟨Z993,Z4624,Z993,Z993⟩,⟨Z1656,Z5467,Z1656,Z1656⟩,⟨(R u113 Z2519 113),Z7227,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3828,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1125,Z4874,Z1125,Z1125⟩,⟨Z1877,Z6094,Z1877,Z1877⟩,⟨Z2731,(R (R Z7351 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z455,Z4114,Z455,Z455⟩,⟨(R (R Z1249 u87 87) u120 120),(R Z5063 u78 78),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2038,(R (R (R Z6770 u16 16) u30 30) u80 80),Z2038,Z2038⟩,⟨(R u60 Z2961 60),Z7475,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3372,(R Z7690 u28 28),(R u1 Z37 1)⟩,⟨(R (R Z748 u16 16) u47 47),Z4361,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1507,Z5269,Z1507,Z1507⟩,⟨(R u45 Z2310 45),Z7032,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z188,Z3635,Z188,Z188⟩,⟨Z1024,Z4749,Z1024,Z1024⟩,⟨Z1748,Z5611,Z1748,Z1748⟩,⟨(R u113 Z2554 113),Z7280,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z341,Z3868,Z341,Z341⟩,⟨Z1144,Z4924,Z1144,Z1144⟩,⟨(R u45 Z1910 45),(R (R (R Z6258 u16 16) u30 30) u80 80),(R u45 Z1910 45),(R u45 Z1910 45)⟩,⟨Z2770,(R (R Z7371 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z495,(R Z4148 u78 78),Z495,Z495⟩,⟨Z1305,(R Z5092 u78 78),Z1305,Z1305⟩,⟨(R u48 Z2060 48),Z6826,(R u48 Z2060 48),(R u48 Z2060 48)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z7526 u28 28),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3434,(R (R Z7739 u28 28) u30 30),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4445,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1558,Z5342,Z1558,Z1558⟩,⟨(R u48 (R u45 Z2331 45) 48),(R Z7073 u30 30),(R u48 (R u45 Z2331 45) 48),(R u48 (R u45 Z2331 45) 48)⟩⟩,⟨⟨(R u65 Z233 65),Z3684,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1040,Z4774,Z1040,Z1040⟩,⟨Z1781,Z5715,Z1781,Z1781⟩,⟨(R u113 Z2616 113),(R (R Z7307 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z366,Z3997,Z366,Z366⟩,⟨(R u23 Z1162 23),Z4956,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1970,(R Z6458 u30 30),Z1970,Z1970⟩,⟨(R u127 Z2827 127),(R Z7401 u28 28),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u43 Z530 43),Z4189,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1341,(R Z5141 u78 78),Z1341,Z1341⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6908 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u109 Z3139 109),(R Z7591 u28 28),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3496,(R Z7764 u28 28),(R u65 Z130 65)⟩,⟨Z932,Z4554,Z932,Z932⟩,⟨(R u23 Z1586 23),Z5391,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64),Z7159,(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64),(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64)⟩⟩,⟨⟨Z268,Z3760,Z268,Z268⟩,⟨Z1095,Z4828,Z1095,Z1095⟩,⟨Z1849,Z5772,Z1849,Z1849⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z7327 u16 16) u80 80),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R Z400 u80 80),Z4056,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u56 (R u23 Z1208 23) 56),Z5012,(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨Z1992,(R Z6594 u30 30),Z1992,Z1992⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7434 u28 28),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z599,Z4232,Z599,Z599⟩,⟨Z1357,(R Z5176 u78 78),Z1357,Z1357⟩,⟨Z2199,(R (R Z6930 u16 16) u80 80),Z2199,Z2199⟩,⟨(R u128 Z3188 128),Z7635,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3319,Z7669,(R u65 Z24 65)⟩,⟨(R u109 Z663 109),Z4291,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1487 u30 30),Z5238,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R Z6992 u28 28) u30 30),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩⟩,⟨⟨Z176,Z3591,Z7835,Z176⟩,⟨Z1001,Z4668,Z1001,Z1001⟩,⟨(R u128 Z1664 128),Z5486,(R u128 Z1664 128),(R u128 Z1664 128)⟩,⟨(R u49 Z2526 49),Z7236,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u23 Z306 23),Z3842,(R u23 Z306 23),(R u23 Z306 23)⟩,⟨Z1129,(R Z4905 u78 78),Z1129,Z1129⟩,⟨Z1884,Z6162,Z1884,Z1884⟩,⟨(R u56 Z2738 56),(R (R (R Z7356 u16 16) u28 28) u80 80),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z466,(R Z4125 u78 78),Z466,Z466⟩,⟨(R Z1253 u120 120),(R Z5067 u78 78),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R Z2046 u111 111),Z6779,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2978,(R Z7502 u28 28),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3380,(R Z7695 u28 28),(R u1 Z41 1)⟩,⟨Z767,Z4425,Z767,Z767⟩,⟨Z1514,Z5278,Z1514,Z1514⟩,⟨(R u109 Z2315 109),(R (R Z7055 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z192,Z3642,Z192,Z192⟩,⟨Z1028,(R Z4755 u78 78),Z1028,Z1028⟩,⟨Z1768,Z5619,Z1768,Z1768⟩,⟨(R u113 Z2558 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3876,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1149 23),Z4931,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u109 Z1930 109),(R (R Z6274 u16 16) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2780,(R (R Z7375 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨Z505,(R Z4152 u78 78),Z505,Z505⟩,⟨Z1316,(R Z5096 u78 78),Z1316,Z1316⟩,⟨(R u56 (R u48 Z2066 48) 56),(R (R Z6839 u28 28) u30 30),(R u56 (R u48 Z2066 48) 56),(R u56 (R u48 Z2066 48) 56)⟩,⟨(R (R u60 (R (R (R Z3075 u28 28) u44 44) u59 59) 60) u64 64),Z7541,(R (R u60 (R (R (R Z3075 u28 28) u44 44) u59 59) 60) u64 64),(R (R u60 (R (R (R Z3075 u28 28) u44 44) u59 59) 60) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3455,(R Z7745 u28 28),Z88⟩,⟨Z905,Z4462,Z905,Z905⟩,⟨(R Z1568 u78 78),Z5350,(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u45 Z2335 45),Z7101,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z247,Z3710,Z247,Z247⟩,⟨(R u23 Z1045 23),Z4788,(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨(R u43 Z1801 43),Z5726,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z7312 u16 16) u80 80),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R Z378 u16 16),Z4006,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u23 Z1166 23),Z4980,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1979,Z6474,Z1979,Z1979⟩,⟨(R u56 Z2843 56),(R Z7413 u28 28),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u107 Z545 107),Z4201,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1345,(R Z5149 u78 78),Z1345,Z1345⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6918 u16 16) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u127 (R u109 Z3147 109) 127),(R Z7599 u30 30),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩⟩,⟨⟨⟨Z150,Z3524,(R Z7776 u30 30),Z150⟩,⟨(R u27 (R u23 Z941 23) 27),Z4560,(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨(R u127 Z1608 127),Z5434,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u113 Z2507 113),(R (R Z7177 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z276,Z3764,Z276,Z276⟩,⟨Z1101,Z4836,Z1101,Z1101⟩,⟨(R Z1858 u44 44),Z5805,(R Z1858 u44 44),(R Z1858 u44 44)⟩,⟨(R u49 Z2687 49),(R (R (R Z7333 u16 16) u28 28) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z404 u80 80),Z4064,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u56 Z1214 56),Z5019,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1996,Z6713,Z1996,Z1996⟩,⟨(R u113 Z2928 113),(R Z7446 u28 28),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z612 u80 80),Z4248,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R (R u27 Z1382 27) u28 28) u59 59),Z5197,(R (R (R u27 Z1382 27) u28 28) u59 59),(R (R (R u27 Z1382 27) u28 28) u59 59)⟩,⟨Z2204,(R Z6937 u30 30),Z2204,Z2204⟩,⟨(R u128 Z3198 128),(R Z7644 u28 28),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3326,Z7675,(R u65 Z28 65)⟩,⟨(R Z693 u16 16),Z4325,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1491 u30 30),Z5245,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z6999 u28 28),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩⟩,⟨⟨Z180,Z3614,Z180,Z180⟩,⟨(R Z1011 u28 28),Z4734,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5599,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2530 49),(R Z7250 u28 28),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u23 Z316 23),Z3858,(R u23 Z316 23),(R u23 Z316 23)⟩,⟨Z1134,(R Z4911 u78 78),Z1134,Z1134⟩,⟨Z1888,Z6218,Z1888,Z1888⟩,⟨(R u56 Z2747 56),(R (R (R Z7360 u16 16) u28 28) u80 80),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z475,(R Z4132 u78 78),Z475,Z475⟩,⟨(R u27 Z1267 27),(R Z5077 u78 78),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨Z2050,Z6788,Z2050,Z2050⟩,⟨Z2991,Z7508,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3399,Z7706,(R u1 Z45 1)⟩,⟨(R (R Z775 u80 80) u111 111),Z4430,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1518,Z5301,Z1518,Z1518⟩,⟨(R u109 Z2323 109),(R (R Z7060 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3654,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1032,(R Z4760 u78 78),Z1032,Z1032⟩,⟨Z1772,Z5630,Z1772,Z1772⟩,⟨(R u49 Z2579 49),(R (R (R Z7298 u16 16) u30 30) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z353,Z3881,Z353,Z353⟩,⟨(R u23 Z1153 23),Z4941,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1955,Z6302,Z1955,Z1955⟩,⟨(R Z2784 u120 120),(R (R Z7384 u16 16) u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z509,(R Z4160 u78 78),Z509,Z509⟩,⟨(R (R Z1329 u28 28) u30 30),(R Z5118 u78 78),(R (R Z1329 u28 28) u30 30),(R (R Z1329 u28 28) u30 30)⟩,⟨Z2076,(R Z6850 u30 30),Z2076,Z2076⟩,⟨Z3105,Z7574,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3462,(R Z7754 u28 28),(R u65 Z115 65)⟩,⟨Z920,Z4520,Z920,Z920⟩,⟨(R u27 Z1573 27),Z5367,(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u45 Z2339 45),Z7112,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z256,Z3718,Z256,Z256⟩,⟨Z1067,Z4797,Z1067,Z1067⟩,⟨(R u107 Z1818 107),Z5753,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z7317 u16 16) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z383,Z4016,Z383,Z383⟩,⟨(R u23 Z1172 23),Z4984,(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z1983,Z6518,Z1983,Z1983⟩,⟨(R u56 Z2850 56),Z7421,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z559 u91 91),Z4210,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1349,(R Z5157 u78 78),Z1349,Z1349⟩,⟨Z2175,(R (R (R Z6922 u16 16) u28 28) u80 80),Z2175,Z2175⟩,⟨Z3163,(R Z7603 u30 30),Z3163,Z3163⟩⟩⟩,⟨⟨⟨Z159,Z3533,(R Z7783 u30 30),Z159⟩,⟨(R (R Z983 u87 87) u91 91),Z4566,(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z5455,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2511 113),(R (R Z7186 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z286,Z3773,Z286,Z286⟩,⟨Z1108,Z4853,Z1108,Z1108⟩,⟨Z1864,(R Z5990 u28 28),Z1864,Z1864⟩,⟨(R u113 Z2712 113),(R (R Z7337 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4081,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u56 Z1219 56),Z5029,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z2020 u47 47),(R (R Z6732 u16 16) u80 80),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2946,(R Z7451 u28 28),Z2946,Z2946⟩⟩,⟨⟨(R Z616 u80 80),Z4270,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1450,Z5201,Z1450,Z1450⟩,⟨(R u43 Z2223 43),Z6959,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3202,(R Z7649 u28 28),Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3351,Z7682,(R u65 Z32 65)⟩,⟨(R (R Z697 u16 16) u30 30),Z4340,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1498,Z5261,Z1498,Z1498⟩,⟨(R u45 Z2306 45),(R Z7004 u30 30),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z184,Z3618,Z184,Z184⟩,⟨Z1019,Z4740,Z1019,Z1019⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5606,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2550 113),(R Z7255 u28 28),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z330,Z3862,Z330,Z330⟩,⟨Z1140,(R Z4915 u78 78),Z1140,Z1140⟩,⟨(R u45 Z1898 45),(R (R Z6246 u16 16) u80 80),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2754,(R (R (R Z7365 u16 16) u30 30) u80 80),Z2754,Z2754⟩⟩,⟨⟨Z483,(R Z4140 u78 78),Z483,Z483⟩,⟨Z1287,(R Z5082 u78 78),Z1287,Z1287⟩,⟨(R u48 Z2054 48),Z6802,(R u48 Z2054 48),(R u48 Z2054 48)⟩,⟨(R Z2995 u124 124),Z7520,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3417,(R (R Z7735 u28 28) u30 30),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4438,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1550,Z5319,Z1550,Z1550⟩,⟨(R u109 Z2327 109),(R (R Z7064 u16 16) u80 80),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3677,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1036,Z4768,Z1036,Z1036⟩,⟨Z1777,Z5708,Z1777,Z1777⟩,⟨(R u113 Z2605 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z359,(R Z3980 u78 78),Z359,Z359⟩,⟨(R u23 Z1158 23),Z4946,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1965,(R Z6366 u30 30),Z1965,Z1965⟩,⟨(R u56 Z2790 56),(R (R Z7390 u16 16) u80 80),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4166 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1336,(R Z5125 u78 78),Z1336,Z1336⟩,⟨(R (R Z2096 u112 112) u120 120),(R Z6891 u28 28),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨(R u45 Z3124 45),Z7580,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3467,(R Z7759 u28 28),(R u65 Z125 65)⟩,⟨Z924,Z4532,Z924,Z924⟩,⟨(R u27 Z1578 27),Z5376,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z7137 u30 30),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩⟩,⟨⟨Z263,Z3735,Z263,Z263⟩,⟨(R Z1090 u87 87),Z4805,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u107 Z1830 107),Z5761,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2664,(R (R (R Z7323 u16 16) u30 30) u80 80),Z2664,Z2664⟩⟩,⟨⟨Z391,Z4027,Z391,Z391⟩,⟨(R u23 Z1203 23),Z5003,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z1988,(R Z6578 u30 30),Z1988,Z1988⟩,⟨(R u56 Z2859 56),Z7427,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4215,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨Z1353,(R Z5165 u78 78),Z1353,Z1353⟩,⟨Z2195,(R (R Z6926 u16 16) u80 80),Z2195,Z2195⟩,⟨(R (R Z3182 u30 30) u64 64),Z7623,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z164,Z3564,(R Z7789 u30 30),Z164⟩,⟨(R (R Z988 u87 87) u91 91),Z4592,(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z5462,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2515 113),(R Z7205 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3817,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1121 u30 30),Z4861,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z1870,Z6042,Z1870,Z1870⟩,⟨(R u113 Z2719 113),(R (R (R Z7343 u16 16) u28 28) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4088,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1239,(R Z5057 u78 78),Z1239,Z1239⟩,⟨Z2028,(R (R Z6765 u16 16) u80 80),Z2028,Z2028⟩,⟨(R u60 Z2957 60),(R Z7458 u30 30),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u45 Z628 45),Z4275,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1461 u91 91) u124 124),Z5211,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u107 Z2229 107),(R Z6972 u28 28),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u128 (R u127 Z3241 127) 128),(R Z7654 u30 30),(R u128 (R u127 Z3241 127) 128),(R u128 (R u127 Z3241 127) 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36633 ok36633)
