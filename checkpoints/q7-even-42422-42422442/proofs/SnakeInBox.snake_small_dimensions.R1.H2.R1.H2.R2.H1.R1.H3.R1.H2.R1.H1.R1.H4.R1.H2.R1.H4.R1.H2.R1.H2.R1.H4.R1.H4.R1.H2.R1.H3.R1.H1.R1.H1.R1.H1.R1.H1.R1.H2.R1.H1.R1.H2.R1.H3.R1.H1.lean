import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s29648 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087801408) (lf 936856487249707076) (lf 57349)) (node (lf 128654337392778) (lf 9371756729744811786280) (lf 128654337392778) (lf 128654337392778)) (node (lf 62128917192781) (lf 122606553497636) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129454063665) (lf 846766899831537684) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 900812294652502150) (lf 1135043458626453624) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1499191) (lf 1144046255204073516) (lf 1499191) (lf 1499191)) (node (lf 15101272217) (lf 14966833214) (lf 15101272217) (lf 15101272217)) (node (lf 17114783927) (lf 1044928582776586282) (lf 17114783927) (lf 17114783927))) (node (node (lf 3691241495) (lf 9297978751853001097240) (lf 3691241495) (lf 3691241495)) (node (lf 139650796011678) (lf 7600923348458071916596) (lf 139650796011678) (lf 139650796011678)) (node (lf 7315726437) (lf 738671712144752660) (lf 7315726437) (lf 7315726437)) (node (lf 3326217) (lf 7010564478907416199204) (lf 3326217) (lf 3326217))) (node (node (lf 1400995) (lf 139648580960286) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 8265069192104676802624) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 114361826902096) (lf 7449976939) (lf 7449976939)) (node (lf 13087473688) (lf 801737494453698608) (lf 13087473688) (lf 13087473688)))) (node (node (node (lf 1597579) (lf 1080971125033140276) (lf 130854635290686) (lf 1597579)) (node (lf 62126769446953) (lf 9371846801737359360040) (lf 62126769446953) (lf 62126769446953)) (node (lf 132506252353737) (lf 950357387842568212) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085498367919587504) (lf 8707655917696434176020) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 112159649513604) (lf 6641584554839210524696) (lf 112159649513604) (lf 112159649513604)) (node (lf 35737953558553) (lf 113261912113206) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728667) (lf 7231763262812585050120) (lf 1728667) (lf 1728667)) (node (lf 8523849851) (lf 11946688562) (lf 8523849851) (lf 8523849851))) (node (node (lf 396347555212083220) (lf 9371846792941266337816) (lf 396347555212083220) (lf 396347555212083220)) (node (lf 1597507) (lf 9150593965840568942644) (lf 1597507) (lf 1597507)) (node (lf 16443547813) (lf 10738565176) (lf 16443547813) (lf 16443547813)) (node (lf 3326257) (lf 104464611000356) (lf 3326257) (lf 3326257))) (node (node (lf 10847144912192706764834) (lf 9150404802561591132190) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 43985633099844) (lf 9298077857433082495048) (lf 43985633099844) (lf 43985633099844)) (node (lf 62129722712141) (lf 1099008060846669932) (lf 62129722712141) (lf 62129722712141)) (node (lf 1144003925751349272) (lf 12617908272) (lf 1144003925751349272) (lf 1144003925751349272)))) (node (node (node (lf 13221601413) (lf 927847087293972544) (lf 13221601413) (lf 13221601413)) (node (lf 819754100241744018) (lf 17046683692) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 729111) (lf 116011094556710) (lf 729111) (lf 729111)) (node (lf 8121131109) (lf 12617678868) (lf 8121131109) (lf 8121131109))) (node (node (lf 5436219401) (lf 1080947480969183256) (lf 5436219401) (lf 5436219401)) (node (lf 94300641405253634983526424) (lf 123158724870216) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1826975) (lf 1098966279136378888) (lf 1826975) (lf 1826975)) (node (lf 8389558380) (lf 12751994942) (lf 8389558380) (lf 8389558380))) (node (node (lf 86871821664394) (lf 9298239960631389061144) (lf 86871821664394) (lf 86871821664394)) (node (lf 5302198343) (lf 7600959378354602573878) (lf 5302198343) (lf 5302198343)) (node (lf 16577781927) (lf 1098968478428069924) (lf 16577781927) (lf 16577781927)) (node (lf 3162467) (lf 104464745218086) (lf 3162467) (lf 3162467))) (node (node (lf 57727649128487) (lf 7600977379558972555294) (lf 57727649128487) (lf 57727649128487)) (node (lf 8707800064226900869260) (lf 8265069198701746569292) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1080994218402152652) (lf 8707655914397899292686) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 918841536971112478) (lf 134152230699056) (lf 918841536971112478) (lf 918841536971112478)))) (node (node (node (lf 1122313) (lf 1135019269370642508) (lf 1122313) (lf 1122313)) (node (lf 103915996995749) (lf 1135017065582231596) (lf 103915996995749) (lf 103915996995749)) (node (lf 1630359) (lf 14161412144) (lf 1630359) (lf 1630359)) (node (lf 1135041812513980596) (lf 1062939682751217700) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3556974613) (lf 7084360455804573614104) (lf 3556974613) (lf 3556974613)) (node (lf 8523358271) (lf 139653010145376) (lf 8523358271) (lf 8523358271)) (node (lf 106994141370981130044981282) (lf 936852085713534984) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140204578889967) (lf 6567806592340562624548) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 8191210140077751713934) (lf 918821190502809630) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 3246987285079943315464) (lf 9150666024534118629430) (lf 3246987285079943315464) (lf 3246987285079943315464)) (node (lf 136904835915945) (lf 103365905317936) (lf 136904835915945) (lf 136904835915945)) (node (lf 3342703) (lf 1062942977796014122) (lf 3342703) (lf 3342703))) (node (node (lf 97318121824393) (lf 9372062969021915398174) (lf 97318121824393) (lf 97318121824393)) (node (lf 8781650092566125297806) (lf 9298239990318203011150) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9372026984762366017742) (lf 765699907515662356) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 109964249595948) (lf 134152364916786) (lf 109964249595948) (lf 109964249595948))))) (node (node (node (node (lf 77978150488493595035746308) (lf 15033983072) (lf 1044949475376562256) (lf 77978150488493595035746308)) (node (lf 59926672416811) (lf 9150404808059149271080) (lf 59926672416811) (lf 59926672416811)) (node (lf 6510223433) (lf 14161510540) (lf 6510223433) (lf 6510223433)) (node (lf 508966138500743216) (lf 90169885884436) (lf 508966138500743216) (lf 508966138500743216))) (node (node (lf 5033517067) (lf 86871619387416) (lf 5033517067) (lf 5033517067)) (node (lf 105015642841255) (lf 100067638165556) (lf 105015642841255) (lf 105015642841255)) (node (lf 778315) (lf 1099008065611399276) (lf 778315) (lf 778315)) (node (lf 66528306077753) (lf 801737501433020464) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282175639) (lf 7600923333064909127704) (lf 12282175639) (lf 12282175639)) (node (lf 4362584120) (lf 9371810779537410097204) (lf 4362584120) (lf 4362584120)) (node (lf 7315693637) (lf 81373256155156) (lf 7315693637) (lf 7315693637)) (node (lf 3326245) (lf 103365099323428) (lf 3326245) (lf 3326245))) (node (node (lf 88255274414894044227608610) (lf 7527082316872943042590) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 7181295691) (lf 9371873836529263165504) (lf 7181295691) (lf 7181295691)) (node (lf 7181262891) (lf 1540236) (lf 7181262891) (lf 7181262891)) (node (lf 864780748853870616) (lf 97868346441776) (lf 864780748853870616) (lf 864780748853870616)))) (node (node (node (lf 1089541) (lf 918841538581725238) (lf 129755526299716) (lf 1089541)) (node (lf 132504104607913) (lf 9371954888128416448552) (lf 132504104607913) (lf 132504104607913)) (node (lf 1080987069898670284) (lf 14161182740) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16846332147) (lf 846774596413046804) (lf 16846332147) (lf 16846332147))) (node (node (lf 1171471) (lf 7527028270378879615000) (lf 1171471) (lf 1171471)) (node (lf 66524279136281) (lf 138550679928886) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956932425629850) (lf 846758102933078024) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1040507) (lf 127554087092280) (lf 1040507) (lf 1040507))) (node (node (lf 88520954929289) (lf 9150503878454858579992) (lf 88520954929289) (lf 88520954929289)) (node (lf 1630403) (lf 9372026952319524274228) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 127554087387240) (lf 7449944167) (lf 7449944167)) (node (lf 3227961) (lf 9003074047650059616292) (lf 3227961) (lf 3227961))) (node (node (lf 819747502366670982) (lf 7600923336363444011038) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 114912724082829) (lf 9150512912042392404040) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792233005) (lf 846758103335731214) (lf 68726792233005) (lf 68726792233005)) (node (lf 10940039198) (lf 104465416306736) (lf 10940039198) (lf 10940039198)))) (node (node (node (lf 1006706695) (lf 1144019866924613667) (lf 1006706695) (lf 1006706695)) (node (lf 1089971177395601554) (lf 1116991671687872556) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1777875) (lf 14161362986) (lf 1777875) (lf 1777875)) (node (lf 112434676557187077582389300) (lf 114359142055956) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5369102344) (lf 98966247473176) (lf 5369102344) (lf 5369102344)) (node (lf 8187789354) (lf 139651399532616) (lf 8187789354) (lf 8187789354)) (node (lf 6510329944) (lf 8560027915313891016712) (lf 6510329944) (lf 6510329944)) (node (lf 139104664527037) (lf 1098992669026058320) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 51681207509006) (lf 9372080980121890029592) (lf 51681207509006) (lf 51681207509006)) (node (lf 13893181639) (lf 7600977392753112088630) (lf 13893181639) (lf 13893181639)) (node (lf 66528037642313) (lf 792727002301202474) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178857) (lf 6567833617236861780010) (lf 3178857) (lf 3178857))) (node (node (lf 26940786647049) (lf 9371864810638310735902) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695823) (lf 9371873843126332932172) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 1062927584633225230) (lf 1957999) (lf 1957999)) (node (lf 1116999920575774750) (lf 1098976173398360114) (lf 1116999920575774750) (lf 1116999920575774750)))) (node (node (node (lf 4899282953) (lf 1008919579315667022) (lf 4899282953) (lf 4899282953)) (node (lf 134702322573477) (lf 1117004865827602476) (lf 134702322573477) (lf 134702322573477)) (node (lf 794713) (lf 14161428530) (lf 794713) (lf 794713)) (node (lf 8121147447) (lf 792724804620124198) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516071190661) (lf 8264952076524132401176) (lf 99516071190661) (lf 99516071190661)) (node (lf 4228309023) (lf 138555109113976) (lf 4228309023) (lf 4228309023)) (node (lf 1876163) (lf 104462731952136) (lf 1876163) (lf 1876163)) (node (lf 1148555360443547838) (lf 9002776810074652622884) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 123708011454617) (lf 1116979577059901470) (lf 123708011454617) (lf 123708011454617)) (node (lf 114912455614601) (lf 7600959383852160712768) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835899593) (lf 1098975075497836592) (lf 136904835899593) (lf 136904835899593)) (node (lf 3252619) (lf 936852087995236394) (lf 3252619) (lf 3252619))) (node (node (lf 128104984289445) (lf 98967321215016) (lf 128104984289445) (lf 128104984289445)) (node (lf 53331750412365) (lf 9298240000213807661152) (lf 53331750412365) (lf 53331750412365)) (node (lf 1144046262788341966) (lf 103364831641620) (lf 1144046262788341966) (lf 1144046262788341966)) (node (lf 123158389325868) (lf 1540152) (lf 123158389325868) (lf 123158389325868))))) (node (node (node (node (lf 1335429) (lf 16107724912) (lf 15570796648) (lf 1335429)) (node (lf 1450033) (lf 7527136365566029725736) (lf 1450033) (lf 1450033)) (node (lf 123709085573325) (lf 116012436521040) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192074449) (lf 7010528441314304147476) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 13624254603) (lf 7526983234382605828120) (lf 13624254603) (lf 13624254603)) (node (lf 1107986125593821334) (lf 123157382692916) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810643) (lf 87970326577160) (lf 1810643) (lf 1810643)) (node (lf 136905775554793) (lf 1062946279820984368) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282224791) (lf 9298023787849274884120) (lf 12282224791) (lf 12282224791)) (node (lf 106115691421873) (lf 9371846808334429126708) (lf 106115691421873) (lf 106115691421873)) (node (lf 15906709733) (lf 1062930885316018196) (lf 15906709733) (lf 15906709733)) (node (lf 3309863) (lf 11006312484) (lf 3309863) (lf 3309863))) (node (node (lf 99517145063557) (lf 9150395795362336374814) (lf 99517145063557) (lf 99517145063557)) (node (lf 13758980235) (lf 9298239982621621616704) (lf 13758980235) (lf 13758980235)) (node (lf 15906726059) (lf 1098982772079231038) (lf 15906726059) (lf 15906726059)) (node (lf 918823944382414872) (lf 1044931877552980016) (lf 918823944382414872) (lf 918823944382414872)))) (node (node (node (lf 4630683653) (lf 1135014320695902262) (lf 8781713156148537688168) (lf 4630683653)) (node (lf 16107700401) (lf 12885426220) (lf 16107700401) (lf 16107700401)) (node (lf 1990867) (lf 122606956314666) (lf 1990867) (lf 1990867)) (node (lf 16846315699) (lf 103364025581588) (lf 16846315699) (lf 16846315699))) (node (node (lf 86871016292486) (lf 9297915701458217795608) (lf 86871016292486) (lf 86871016292486)) (node (lf 31339638497305) (lf 113262583201856) (lf 31339638497305) (lf 31339638497305)) (node (lf 138553499295948) (lf 747685508200841224) (lf 138553499295948) (lf 138553499295948)) (node (lf 17114816755) (lf 104466222415934) (lf 17114816755) (lf 17114816755))) (node (node (lf 720660063086346376) (lf 9150512885654113337368) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 97926681079912863791333380) (lf 7379562420672666271798) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927719) (lf 765702106002047012) (lf 7449927719) (lf 7449927719)) (node (lf 3195205) (lf 8560081975002093977638) (lf 3195205) (lf 3195205))) (node (node (lf 1035927981061849222) (lf 9371810767442782191646) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306155323589) (lf 9150593976835685220424) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057873101) (lf 765699907113009166) (lf 132507057873101) (lf 132507057873101)) (node (lf 878301993499017246) (lf 8707800048277673082928) (lf 878301993499017246) (lf 878301993499017246)))) (node (node (node (lf 9597689991) (lf 1008916280780783688) (lf 9597689991) (lf 9597689991)) (node (lf 64325255864371) (lf 1008906378532012076) (lf 64325255864371) (lf 64325255864371)) (node (lf 1777815) (lf 122607358115888) (lf 1777815) (lf 1777815)) (node (lf 139104933028069) (lf 130851816718356) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013707411) (lf 112160387203096) (lf 12013707411) (lf 12013707411)) (node (lf 12886450356) (lf 139651667968076) (lf 12886450356) (lf 12886450356)) (node (lf 1013431976714764496) (lf 846770197561163784) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1139548161054703804) (lf 15570567272) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 105014166282395) (lf 7379454321087469649950) (lf 105014166282395) (lf 105014166282395)) (node (lf 8486430125394151096454) (lf 9371864823832450269238) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751488355205487820840) (lf 855777397084504106) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3309929) (lf 9002803834970951778346) (lf 3309929) (lf 3309929))) (node (node (lf 57727112224777) (lf 9371873817837565493278) (lf 57727112224777) (lf 57727112224777)) (node (lf 3468348217263261270030) (lf 9298239989218691383372) (lf 3468348217263261270030) (lf 3468348217263261270030)) (node (lf 13503521126143666995278) (lf 1062952875682791438) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 1144021518340046878) (lf 1098981675117740082) (lf 1144021518340046878) (lf 1144021518340046878)))) (node (node (node (lf 110512261111943) (lf 1135030262339436640) (lf 110512261111943) (lf 110512261111943)) (node (lf 134702859460757) (lf 1117005965339246636) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510288969) (lf 116011631607876) (lf 6510288969) (lf 6510288969)) (node (lf 113039213253971786519593014) (lf 936839992696242214) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 810731505810817156) (lf 9371756720948718764056) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 106115691372703) (lf 7527091336166825705524) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892547) (lf 114358336749576) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 846773497975144484) (lf 3162371) (lf 3162371))) (node (node (lf 123158188531870) (lf 100066161770526) (lf 123158188531870) (lf 123158188531870)) (node (lf 128107668971721) (lf 9298059838636526469184) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789159081) (lf 855781795131015218) (lf 132506789159081) (lf 132506789159081)) (node (lf 107212987195422) (lf 12617859114) (lf 107212987195422) (lf 107212987195422))) (node (node (lf 1044931881915957412) (lf 131952670539816) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 62127843434569) (lf 9372081028500401651824) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946257) (lf 1062937482922655764) (lf 62129856946257) (lf 62129856946257)) (node (lf 139648916504620) (lf 13153894456) (lf 139648916504620) (lf 139648916504620))))) (node (node (node (node (lf 1335431) (lf 17046986878) (lf 16376103028) (lf 1335431)) (node (lf 4362477613) (lf 9298023796645367906344) (lf 4362477613) (lf 4362477613)) (node (lf 132506252353743) (lf 1004417075643023374) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507057856689) (lf 6567833605142233874452) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 13624500363) (lf 9150296712871999160344) (lf 13624500363) (lf 13624500363)) (node (lf 31339772813353) (lf 139650057355316) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827019) (lf 9396355080) (lf 1827019) (lf 1827019)) (node (lf 1121531563521933528) (lf 103366039699506) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 31337759301641) (lf 8265042148516679974936) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115624304816) (lf 9371864822732938641460) (lf 106115624304816) (lf 106115624304816)) (node (lf 16443613413) (lf 91270203670566) (lf 16443613413) (lf 16443613413)) (node (lf 3326251) (lf 1062952877159186468) (lf 3326251) (lf 3326251))) (node (node (lf 1026913085091496068) (lf 7379517371482252951582) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1679437) (lf 9372081002112122585152) (lf 1679437) (lf 1679437)) (node (lf 16846250155) (lf 1062963870664851536) (lf 16846250155) (lf 16846250155)) (node (lf 1008913529116033048) (lf 936852088397889584) (lf 1008913529116033048) (lf 1008913529116033048)))) (node (node (node (lf 11074084997) (lf 900825489529700416) (lf 11074084997) (lf 11074084997)) (node (lf 3691421747) (lf 15033172012) (lf 3691421747) (lf 3691421747)) (node (lf 5906137108) (lf 116011094540324) (lf 5906137108) (lf 5906137108)) (node (lf 8389566579) (lf 9932570644) (lf 8389566579) (lf 8389566579))) (node (node (lf 113260302033030) (lf 900803493190008856) (lf 113260302033030) (lf 113260302033030)) (node (lf 66524816023593) (lf 138551351017536) (lf 66524816023593) (lf 66524816023593)) (node (lf 778271) (lf 87970057486344) (lf 778271) (lf 778271)) (node (lf 68727664967788) (lf 129754989854828) (lf 68727664967788) (lf 68727664967788))) (node (node (lf 972865490711134344) (lf 9150593950447406153752) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 918844288368394372) (lf 9150449851752004452406) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638257831) (lf 103365100011556) (lf 15638257831) (lf 15638257831)) (node (lf 3293511) (lf 11140530214) (lf 3293511) (lf 3293511))) (node (node (lf 22542605918217) (lf 8855337962174994251806) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886822541) (lf 9298239987019668127816) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091597) (lf 846767998940528654) (lf 139104396091597) (lf 139104396091597)) (node (lf 878307491057238046) (lf 127555160834096) (lf 878307491057238046) (lf 878307491057238046)))) (node (node (node (lf 13355835527) (lf 1144024269602144328) (lf 13355835527) (lf 13355835527)) (node (lf 31339638464533) (lf 1144014369366392876) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827015) (lf 1044951123838697520) (lf 1827015) (lf 1827015)) (node (lf 1135043461982863588) (lf 792723705108496420) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1220629) (lf 136349643374616) (lf 1220629) (lf 1220629)) (node (lf 138551351550132) (lf 139651802185806) (lf 138551351550132) (lf 138551351550132)) (node (lf 1013431976446263456) (lf 96766150443016) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 572024230805094494) (lf 6494001601647080685604) (lf 572024230805094494) (lf 572024230805094494))) (node (node (lf 8191075032088930599054) (lf 810734797835304990) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 44535120437257) (lf 8855446061760190873654) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751488355205353373736) (lf 1098971776962953258) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3244397) (lf 8707664936990316838954) (lf 3244397) (lf 3244397))) (node (node (lf 57728185999369) (lf 9150666011339979096094) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405666967695) (lf 9372081008709192351820) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192058063) (lf 129751902421006) (lf 132507192058063) (lf 132507192058063)) (node (lf 1008913530189774888) (lf 8781505960878864318514) (lf 1008913530189774888) (lf 1008913530189774888)))) (node (node (node (lf 756688309476966532) (lf 1117024662070427760) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1098981675319574676) (lf 1117015860944044076) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 5973286937) (lf 129757338894444) (lf 5973286937) (lf 5973286937)) (node (lf 16712130743) (lf 801734202898137130) (lf 16712130743) (lf 16712130743))) (node (node (lf 2080579607) (lf 7600878297068635340824) (lf 2080579607) (lf 2080579607)) (node (lf 105565935550622) (lf 9297978767246163886132) (lf 105565935550622) (lf 105565935550622)) (node (lf 1925283) (lf 87970460827662) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 9002803831672416895012) (lf 3350935) (lf 3350935))) (node (node (lf 352291) (lf 123155906297886) (lf 352291) (lf 352291)) (node (lf 8560226109437932765320) (lf 8855355995265201438784) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8855486620552901755048) (lf 129751768203320) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 878294296514854936) (lf 107763548586026) (lf 878294296514854936) (lf 878294296514854936))) (node (node (lf 1400875) (lf 7379508369780556333096) (lf 1400875) (lf 1400875)) (node (lf 7583965263) (lf 122605479755796) (lf 7583965263) (lf 7583965263)) (node (lf 62129856716849) (lf 6272631656766815633428) (lf 62129856716849) (lf 62129856716849)) (node (lf 12215148598) (lf 1071986461069115448) (lf 12215148598) (lf 12215148598)))))) (node (node (node (node (node (lf 90117) (lf 13423370312) (lf 1044942878306795588) (lf 90117)) (node (lf 128654337392778) (lf 7379517376979811090472) (lf 128654337392778) (lf 128654337392778)) (node (lf 6510223437) (lf 116010423255090) (lf 6510223437) (lf 6510223437)) (node (lf 4169459615997977296944) (lf 7674584206371291693076) (lf 4169459615997977296944) (lf 4169459615997977296944))) (node (node (lf 900812294652502148) (lf 1144050657881211000) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 34638441930803) (lf 1135043453861691436) (lf 34638441930803) (lf 34638441930803)) (node (lf 16711885001) (lf 1062965523690389572) (lf 16711885001) (lf 16711885001)) (node (lf 16577781943) (lf 1062942981286101034) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268893331) (lf 9371765728147973521432) (lf 10268893331) (lf 10268893331)) (node (lf 1581121) (lf 8855301945472603127860) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 765693309909024788) (lf 7047258181) (lf 7047258181)) (node (lf 3178789) (lf 8707664933691781955620) (lf 3178789) (lf 3178789))) (node (node (lf 1466531) (lf 6715425577628246376478) (lf 1466531) (lf 1466531)) (node (lf 5302231115) (lf 8855365002464456196160) (lf 5302231115) (lf 5302231115)) (node (lf 7315742795) (lf 129754989690988) (lf 7315742795) (lf 7315742795)) (node (lf 810737553325326360) (lf 7010564485504485965872) (lf 810737553325326360) (lf 810737553325326360)))) (node (node (node (lf 1335443) (lf 864791194952532022) (lf 8560226106682844512324) (lf 1335443)) (node (lf 7583703081) (lf 8265060171711282511912) (lf 7583703081) (lf 7583703081)) (node (lf 8855446076609906966728) (lf 116011094409236) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1085497268139327664) (lf 9002803822876323872788) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 13691363466) (lf 6715371531134182948888) (lf 13691363466) (lf 13691363466)) (node (lf 66524816023607) (lf 123157516910646) (lf 66524816023607) (lf 66524816023607)) (node (lf 2056395) (lf 9002650693891923230728) (lf 2056395) (lf 2056395)) (node (lf 8389615723) (lf 12617777208) (lf 8389615723) (lf 8389615723))) (node (node (lf 396347555212083208) (lf 7600977376260437671960) (lf 396347555212083208) (lf 396347555212083208)) (node (lf 565315) (lf 9371954894725486215220) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 12617777292) (lf 15369543845) (lf 15369543845)) (node (lf 3162419) (lf 7674728330355460833316) (lf 3162419) (lf 3162419))) (node (node (lf 10847144904496058220550) (lf 9371765731446508404766) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 59378997239882) (lf 9371864833728054919240) (lf 59378997239882) (lf 59378997239882)) (node (lf 68727060930637) (lf 15838838892) (lf 68727060930637) (lf 68727060930637)) (node (lf 1144021517937393688) (lf 7231979457584931782704) (lf 1144021517937393688) (lf 1144021517937393688)))) (node (node (node (lf 11074183301) (lf 1008913531800387648) (lf 11074183301) (lf 11074183301)) (node (lf 1089971177462849698) (lf 819754091852234796) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 581655) (lf 122606955462698) (lf 581655) (lf 581655)) (node (lf 8121131061) (lf 8707718968091217477652) (lf 8121131061) (lf 8121131061))) (node (node (lf 5368823816) (lf 1116976278525018136) (lf 5368823816) (lf 5368823816)) (node (lf 94300641436780481642561560) (lf 131954818023496) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1843297) (lf 10738532360) (lf 1843297) (lf 1843297)) (node (lf 139105067245805) (lf 1062957274937262148) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1302559) (lf 9372026936926361485336) (lf 1302559) (lf 1302559)) (node (lf 6912811079) (lf 8265042165009354391606) (lf 6912811079) (lf 6912811079)) (node (lf 15503777959) (lf 11007000612) (lf 15503777959) (lf 15503777959)) (node (lf 3195235) (lf 7674728331454972461094) (lf 3195235) (lf 3195235))) (node (node (lf 57728185999399) (lf 8855355976573503766558) (lf 57728185999399) (lf 57728185999399)) (node (lf 8707854109071898132620) (lf 8855365009061525962828) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135039063399416012) (lf 96766553096206) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 927831144039825438) (lf 103366038847538) (lf 927831144039825438) (lf 927831144039825438)))) (node (node (node (lf 1677795333) (lf 1144026463994478627) (lf 1677795333) (lf 1677795333)) (node (lf 103915996995733) (lf 1144024264971190316) (lf 103915996995733) (lf 103915996995733)) (node (lf 2023575) (lf 14966718512) (lf 2023575) (lf 2023575)) (node (lf 1135043461982748852) (lf 1098968479770247204) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 172037) (lf 7379508360984463310872) (lf 172037) (lf 172037)) (node (lf 35738356211743) (lf 136355548954736) (lf 35738356211743) (lf 35738356211743)) (node (lf 1892581) (lf 1044938476770623496) (lf 1892581) (lf 1892581)) (node (lf 140204578889919) (lf 765702100364902436) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 106113677910169) (lf 927828389891768350) (lf 106113677910169) (lf 106113677910169)) (node (lf 3837319128084159971336) (lf 9298276005921082507318) (lf 3837319128084159971336) (lf 3837319128084159971336)) (node (lf 136905372803301) (lf 855780695619387440) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178869) (lf 1098971775351849002) (lf 3178869) (lf 3178869))) (node (node (lf 128104984289447) (lf 9372080983420424912926) (lf 128104984289447) (lf 128104984289447)) (node (lf 8781650092016033906830) (lf 9372026966613175435342) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144046262788374758) (lf 792721505279934484) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 112163272884268) (lf 104466221613112) (lf 112163272884268) (lf 112163272884268))))) (node (node (node (node (lf 1106053) (lf 16107044899) (lf 1062963873886077008) (lf 1106053)) (node (lf 59926403964965) (lf 9297978760649094119464) (lf 59926403964965) (lf 59926403964965)) (node (lf 7583965257) (lf 116011228561470) (lf 7583965257) (lf 7583965257)) (node (lf 132507192107241) (lf 6494019607249497178132) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9597722763) (lf 6641539518842936737816) (lf 9597722763) (lf 9597722763)) (node (lf 855784546461073558) (lf 105565196386356) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1007691) (lf 15839420524) (lf 1007691) (lf 1007691)) (node (lf 545000433883349080) (lf 96767761121328) (lf 545000433883349080) (lf 545000433883349080))) (node (node (lf 10671546515) (lf 8265006119719660945432) (lf 10671546515) (lf 10671546515)) (node (lf 4362584112) (lf 8855337974269622157364) (lf 4362584112) (lf 4362584112)) (node (lf 7315693605) (lf 103364026269716) (lf 7315693605) (lf 7315693605)) (node (lf 3162407) (lf 855774093315080228) (lf 3162407) (lf 3162407))) (node (node (lf 88255274378863047984037892) (lf 7600869293167915466782) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291179273090748661770) (lf 8855446067257749012544) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040960235) (lf 882809989965054014) (lf 16040960235) (lf 16040960235)) (node (lf 878307490654584856) (lf 103365904629808) (lf 878307490654584856) (lf 878307490654584856)))) (node (node (node (lf 1409359877) (lf 1008913531129298998) (lf 8707908152260916215888) (lf 1409359877)) (node (lf 12886352040) (lf 9298275998224501112872) (lf 12886352040) (lf 12886352040)) (node (lf 1080987069898670280) (lf 14966489108) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16443662515) (lf 8707664924895688933396) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301854223) (lf 7600815246673852039192) (lf 5301854223) (lf 5301854223)) (node (lf 35737953542185) (lf 139650191573046) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101305037) (lf 8781316786604770230280) (lf 15101305037) (lf 15101305037)) (node (lf 17114833147) (lf 129753110380600) (lf 17114833147) (lf 17114833147))) (node (node (lf 88520954912905) (lf 9298077831044803428376) (lf 88520954912905) (lf 88520954912905)) (node (lf 1663171) (lf 9298276004821570879540) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 129753110642796) (lf 7047274535) (lf 7047274535)) (node (lf 3277113) (lf 129753378816036) (lf 3277113) (lf 3277113))) (node (node (lf 1035927981128999074) (lf 8855301933377975222302) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 112713566560397) (lf 9298086864632337252424) (lf 112713566560397) (lf 112713566560397)) (node (lf 110016824881924623630630988) (lf 81373390077966) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 13087522846) (lf 7674728336952530599984) (lf 13087522846) (lf 13087522846)))) (node (node (node (lf 2617319431) (lf 1144019866924638272) (lf 2617319431) (lf 2617319431)) (node (lf 1482805) (lf 1144013269854748716) (lf 1482805) (lf 1482805)) (node (lf 1827033) (lf 14966669354) (lf 1827033) (lf 1827033)) (node (lf 139104933028083) (lf 127553281785876) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1204243) (lf 100065759117336) (lf 1204243) (lf 1204243)) (node (lf 8187691050) (lf 131955086458956) (lf 8187691050) (lf 8187691050)) (node (lf 6510329936) (lf 90169080578056) (lf 6510329936) (lf 6510329936)) (node (lf 139104664395965) (lf 13959954512) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 423372451913842702) (lf 92369580261406) (lf 423372451913842702) (lf 423372451913842702)) (node (lf 13490512007) (lf 8265060179407863906358) (lf 13490512007) (lf 13490512007)) (node (lf 66528037642281) (lf 801734201555959850) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211625) (lf 792726996664057898) (lf 3211625) (lf 3211625))) (node (node (lf 57727649128485) (lf 8855364983772758523934) (lf 57727649128485) (lf 57727649128485)) (node (lf 61028331806735) (lf 8855446073854818779212) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826572574799) (lf 882808890587643918) (lf 69826572574799) (lf 69826572574799)) (node (lf 1134996726899245086) (lf 11945836594) (lf 1134996726899245086) (lf 1134996726899245086)))) (node (node (node (lf 40134926082057) (lf 1080987068958376032) (lf 40134926082057) (lf 40134926082057)) (node (lf 134702322573461) (lf 1135019264605519916) (lf 134702322573461) (lf 134702322573461)) (node (lf 729161) (lf 14966734898) (lf 729161) (lf 729161)) (node (lf 8523800691) (lf 801732003874881574) (lf 8523800691) (lf 8523800691))) (node (node (lf 810731505810817156) (lf 8855247886883911794712) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8523341879) (lf 139654620758136) (lf 8523341879) (lf 8523341879)) (node (lf 1876131) (lf 7674728314962298044424) (lf 1876131) (lf 1876131)) (node (lf 1148555359906676926) (lf 93469494558756) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 105563922088088) (lf 1134993975837818910) (lf 105563922088088) (lf 105563922088088)) (node (lf 128107132035269) (lf 8265042170506912530496) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835899561) (lf 11812306992) (lf 136904835899561) (lf 136904835899561)) (node (lf 3277175) (lf 1044938479052324906) (lf 3277175) (lf 3277175))) (node (node (lf 128104447385737) (lf 100066832859176) (lf 128104447385737) (lf 128104447385737)) (node (lf 62127843434573) (lf 9372026976508780085344) (lf 62127843434573) (lf 62127843434573)) (node (lf 1144045712696983758) (lf 855771900063236116) (lf 1144045712696983758) (lf 1144045712696983758)) (node (lf 131952334995500) (lf 1062953972912341048) (lf 131952334995500) (lf 131952334995500))))) (node (node (node (node (lf 1597573) (lf 16644595832) (lf 1099008064067895404) (lf 1597573)) (node (lf 35737416605737) (lf 7600923341861002149928) (lf 35737416605737) (lf 35737416605737)) (node (lf 132505178595533) (lf 129756533194860) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192074417) (lf 8707628896098669903892) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10403045515) (lf 7600770210677578252312) (lf 10403045515) (lf 10403045515)) (node (lf 1107989974220062870) (lf 131953475846196) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1810635) (lf 792710509358350344) (lf 1810635) (lf 1810635)) (node (lf 1121531563521933528) (lf 1098975076840013872) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12282159239) (lf 9371810764144247308312) (lf 12282159239) (lf 12282159239)) (node (lf 106115691421857) (lf 7600977391653600460852) (lf 106115691421857) (lf 106115691421857)) (node (lf 16443580645) (lf 1098959682335047700) (lf 16443580645) (lf 16443580645)) (node (lf 3326247) (lf 882808892064038948) (lf 3326247) (lf 3326247))) (node (node (lf 125906229469349) (lf 9297969747952281223198) (lf 125906229469349) (lf 125906229469349)) (node (lf 15772278987) (lf 9372026958916594040896) (lf 15772278987) (lf 15772278987)) (node (lf 16846282987) (lf 12751831102) (lf 16846282987) (lf 16846282987)) (node (lf 918841536568459288) (lf 1062946276330897456) (lf 918841536568459288) (lf 918841536568459288)))) (node (node (node (lf 4630814725) (lf 1144014369366392867) (lf 130857453863016) (lf 4630814725)) (node (lf 131954281685160) (lf 13422362668) (lf 131954281685160) (lf 131954281685160)) (node (lf 1728659) (lf 122607358967856) (lf 1728659) (lf 1728659)) (node (lf 9224480056519836713138) (lf 936830091722686484) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 927828394254614662) (lf 10200907800) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 66524279119913) (lf 123158187999296) (lf 66524279119913) (lf 66524279119913)) (node (lf 794719) (lf 765699906710355976) (lf 794719) (lf 794719)) (node (lf 17114816747) (lf 107764757299268) (lf 17114816747) (lf 17114816747))) (node (node (lf 7969714099905612644488) (lf 9298086838244058185752) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 125907840344261) (lf 7527136373262611120182) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040927463) (lf 792723703766319140) (lf 16040927463) (lf 16040927463)) (node (lf 3260741) (lf 96768163708966) (lf 3260741) (lf 3260741))) (node (node (lf 1384489) (lf 7527172388865490616350) (lf 1384489) (lf 1384489)) (node (lf 114912724033677) (lf 9298167929425630068808) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639757) (lf 792721504877281294) (lf 139104127639757) (lf 139104127639757)) (node (lf 864777994168983582) (lf 8781587024572645507120) (lf 864777994168983582) (lf 864777994168983582)))) (node (node (node (lf 11208302727) (lf 1080973874818842696) (lf 11208302727) (lf 11208302727)) (node (lf 29140480991253) (lf 1080963973643681836) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728711) (lf 116011094638640) (lf 1728711) (lf 1728711)) (node (lf 139104933028021) (lf 134150351650836) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12013723795) (lf 113259898847256) (lf 12013723795) (lf 12013723795)) (node (lf 138551351550132) (lf 131955220676686) (lf 138551351550132) (lf 138551351550132)) (node (lf 8302034753247350751392) (lf 792708304966385672) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 1139548161054572732) (lf 15839002732) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 88521357582479) (lf 9297915704756752678942) (lf 88521357582479) (lf 88521357582479)) (node (lf 1646665) (lf 8265069186607118663734) (lf 1646665) (lf 1646665)) (node (lf 108807456308923179341512744) (lf 882798994848776234) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3342697) (lf 96768432144426) (lf 3342697) (lf 3342697))) (node (node (lf 31339370061833) (lf 9150593953745941037086) (lf 31339370061833) (lf 31339370061833)) (node (lf 4058707078566841466894) (lf 9372026965513663807564) (lf 4058707078566841466894) (lf 4058707078566841466894)) (node (lf 140203907735787) (lf 1098981672701820942) (lf 140203907735787) (lf 140203907735787)) (node (lf 13087604776) (lf 12617924658) (lf 13087604776) (lf 13087604776)))) (node (node (node (lf 92919001325701) (lf 1135030259721961539) (lf 92919001325701) (lf 92919001325701)) (node (lf 134702322458773) (lf 1135020364117164076) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120967257) (lf 116012436914256) (lf 8120967257) (lf 8120967257)) (node (lf 16712130803) (lf 1044926383753330726) (lf 16712130803) (lf 16712130803))) (node (node (lf 98966046916740) (lf 7084369463003828371480) (lf 98966046916740) (lf 98966046916740)) (node (lf 140200686117047) (lf 7600878312461798129716) (lf 140200686117047) (lf 140200686117047)) (node (lf 1892515) (lf 127552476479496) (lf 1892515) (lf 1892515)) (node (lf 3252619) (lf 7010555471708161441828) (lf 3252619) (lf 3252619))) (node (node (lf 123158188531864) (lf 105563719991326) (lf 123158188531864) (lf 123158188531864)) (node (lf 128107132035209) (lf 9371846814931498893376) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835670185) (lf 1062947377990434866) (lf 136904835670185) (lf 136904835670185)) (node (lf 734173610880778264) (lf 8707718980185845383210) (lf 734173610880778264) (lf 734173610880778264))) (node (node (lf 1044928033423917192) (lf 138549740404776) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5436465225) (lf 9372081032898448162936) (lf 5436465225) (lf 5436465225)) (node (lf 62129856946225) (lf 1071944682177413140) (lf 62129856946225) (lf 62129856946225)) (node (lf 139651063988268) (lf 1062963868517138488) (lf 139651063988268) (lf 139651063988268))))) (node (node (node (node (lf 1597575) (lf 17047249022) (lf 7674728344649111994430) (lf 1597575)) (node (lf 62126769446957) (lf 9371810772940340330536) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085556937) (lf 14966439950) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057660081) (lf 792714902036152340) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7453250302387237781643) (lf 9297870665461944008728) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339772813337) (lf 105565330604086) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056415) (lf 5460875831733246869512) (lf 2056415) (lf 2056415)) (node (lf 136905708339416) (lf 936846589766008882) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 31337759285257) (lf 8855337958876459368472) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115624304800) (lf 9298086853637220974644) (lf 106115624304800) (lf 106115624304800)) (node (lf 15906676933) (lf 93469226926122) (lf 15906676933) (lf 15906676933)) (node (lf 3178801) (lf 1098981674178215972) (lf 3178801) (lf 3178801))) (node (node (lf 8412526037914533249156) (lf 7527091324072197799966) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535388921925) (lf 7600977402648716738632) (lf 44535388921925) (lf 44535388921925)) (node (lf 15772246187) (lf 13959790672) (lf 15772246187) (lf 15772246187)) (node (lf 1080971123154092056) (lf 1044938479454978096) (lf 1080971123154092056) (lf 1080971123154092056)))) (node (node (node (lf 13221568645) (lf 900827140743299136) (lf 13221568645) (lf 13221568645)) (node (lf 92487031301390908245950482) (lf 16107044908) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7785349140) (lf 122608164306980) (lf 7785349140) (lf 7785349140)) (node (lf 7852679221) (lf 1044938477575929876) (lf 7852679221) (lf 7852679221))) (node (node (lf 3288457225) (lf 918817891967926296) (lf 3288457225) (lf 3288457225)) (node (lf 66524816023577) (lf 139650862661696) (lf 66524816023577) (lf 66524816023577)) (node (lf 1843423) (lf 103364831543304) (lf 1843423) (lf 1843423)) (node (lf 8389607540) (lf 134153036365940) (lf 8389607540) (lf 8389607540))) (node (node (lf 972865490711117960) (lf 9298167903037351002136) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 8412634141899923931268) (lf 9298023804341949300790) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577847527) (lf 855774098549620772) (lf 16577847527) (lf 16577847527)) (node (lf 3244363) (lf 855787294433984550) (lf 3244363) (lf 3244363))) (node (node (lf 57727112241189) (lf 9150485867354883948574) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306960629901) (lf 9372026963314640552008) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127590605) (lf 8707610878401625505806) (lf 139104127590605) (lf 139104127590605)) (node (lf 900809546275553310) (lf 8781713125362212110384) (lf 900809546275553310) (lf 900809546275553310)))) (node (node (node (lf 11208417415) (lf 1008918479804039244) (lf 11208417415) (lf 11208417415)) (node (lf 64325255864357) (lf 1008916274136809516) (lf 64325255864357) (lf 64325255864357)) (node (lf 2023647) (lf 1044957720908464176) (lf 2023647) (lf 2023647)) (node (lf 9298276040563618513076) (lf 801730904363253796) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 172051) (lf 138548666662936) (lf 172051) (lf 172051)) (node (lf 1564735) (lf 131956428636256) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 855758700152291336) (lf 843877) (lf 843877)) (node (lf 572024230804963390) (lf 7010510435711887654948) (lf 572024230804963390) (lf 572024230804963390))) (node (node (lf 8191210140627843104918) (lf 819741997224263710) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259970569) (lf 9150593966940080570422) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803303) (lf 11409653802) (lf 136905372803303) (lf 136905372803303)) (node (lf 3342701) (lf 97867943788586) (lf 3342701) (lf 3342701))) (node (node (lf 97318121824421) (lf 9298239963929923944478) (lf 97318121824421) (lf 97318121824421)) (node (lf 131405532684431) (lf 8855446074954330406990) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203907735759) (lf 130851414065166) (lf 140203907735759) (lf 140203907735759)) (node (lf 1597484) (lf 104465550524466) (lf 1597484) (lf 1597484)))) (node (node (node (lf 900803497552822404) (lf 1135039060579942512) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1098977826827436180) (lf 1144037459110920236) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8120901657) (lf 134154580099188) (lf 8120901657) (lf 8120901657)) (node (lf 17114783987) (lf 93469226237994) (lf 17114783987) (lf 17114783987))) (node (node (lf 3691192343) (lf 8264961083723387158552) (lf 3691192343) (lf 3691192343)) (node (lf 139650863194294) (lf 9371765743541136310324) (lf 139650863194294) (lf 139650863194294)) (node (lf 1990851) (lf 103363623616526) (lf 1990851) (lf 1990851)) (node (lf 3178761) (lf 96768029491236) (lf 3178761) (lf 3178761))) (node (node (lf 417827) (lf 131951999451166) (lf 417827) (lf 417827)) (node (lf 8560262138234951729288) (lf 9150503900445091135552) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9150666052579047833768) (lf 134149814779960) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 89620398571544) (lf 9003074050948594499626) (lf 89620398571544) (lf 89620398571544))) (node (node (lf 10994736873683535806474) (lf 8855247895680004816936) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 53331750395977) (lf 14161281164) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722695761) (lf 6493992585651732906004) (lf 62129722695761) (lf 62129722695761)) (node (lf 13087719478) (lf 15838576696) (lf 13087719478) (lf 13087719478)))))) (node (node (node (node (node (lf 90119) (lf 13691805772) (lf 1062957276816310340) (lf 90119)) (node (lf 128654337392778) (lf 7527091329569755938856) (lf 128654337392778) (lf 128654337392778)) (node (lf 7583965261) (lf 14161117240) (lf 7583965261) (lf 7583965261)) (node (lf 508967238280806448) (lf 8707601874500905631764) (lf 508967238280806448) (lf 508967238280806448))) (node (node (lf 2885804043) (lf 1144052856904466556) (lf 2885804043) (lf 2885804043)) (node (lf 31339772796967) (lf 1144050653250650156) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564270233) (lf 14161576004) (lf 14564270233) (lf 14564270233)) (node (lf 9372063017957968363702) (lf 1098971778305130538) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10671562903) (lf 7379562404179991855128) (lf 10671562903) (lf 10671562903)) (node (lf 35738356228145) (lf 9150449850652492824628) (lf 35738356228145) (lf 35738356228145)) (node (lf 7047258149) (lf 792714907673296916) (lf 7047258149) (lf 7047258149)) (node (lf 3227941) (lf 9002812838871671652388) (lf 3227941) (lf 3227941))) (node (node (lf 1351717) (lf 7084360459103108497438) (lf 1351717) (lf 1351717)) (node (lf 7181279307) (lf 9150512907644345892928) (lf 7181279307) (lf 7181279307)) (node (lf 7315742763) (lf 130854501318766) (lf 7315742763) (lf 7315742763)) (node (lf 819744752580083736) (lf 8707664940288851722288) (lf 819744752580083736) (lf 819744752580083736)))) (node (node (node (lf 1597587) (lf 878307492667850806) (lf 114362363281476) (lf 1597587)) (node (lf 7583834161) (lf 9371864816135868874792) (lf 7583834161) (lf 7583834161)) (node (lf 1008921229322191048) (lf 950367283447365652) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1990771) (lf 96766955749396) (lf 1990771) (lf 1990771))) (node (node (lf 112159649513604) (lf 7084306412609045069848) (lf 112159649513604) (lf 112159649513604)) (node (lf 31339772715033) (lf 131953610063926) (lf 31339772715033) (lf 31339772715033)) (node (lf 1663131) (lf 78074452492296) (lf 1663131) (lf 1663131)) (node (lf 1024123) (lf 104464342564920) (lf 1024123) (lf 1024123))) (node (node (lf 396347555212066824) (lf 8265060162915189489688) (lf 396347555212066824) (lf 396347555212066824)) (node (lf 614467) (lf 9150666023434607001652) (lf 614467) (lf 614467)) (node (lf 9003074085041038983332) (lf 104464343203902) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178809) (lf 107763145932836) (lf 3178809) (lf 3178809))) (node (node (lf 88859811120682653817520134) (lf 7379562407478526738462) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59378997239876) (lf 8265069196502723313736) (lf 59378997239876) (lf 59378997239876)) (node (lf 68727060930605) (lf 16375709812) (lf 68727060930605) (lf 68727060930605)) (node (lf 89620801224734) (lf 8707718983484380266544) (lf 89620801224734) (lf 89620801224734)))) (node (node (node (lf 13221666949) (lf 1135012670153392192) (lf 13221666949) (lf 13221666949)) (node (lf 8929043885775664726162) (lf 864790088797028396) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 974871) (lf 122608164356138) (lf 974871) (lf 974871)) (node (lf 8389566565) (lf 104463537258516) (lf 8389566565) (lf 8389566565))) (node (node (lf 5369102350) (lf 1134990677302935576) (lf 5369102350) (lf 5369102350)) (node (lf 4228276267) (lf 136352864600136) (lf 4228276267) (lf 4228276267)) (node (lf 53332622901328) (lf 6125057697579801018376) (lf 53332622901328) (lf 53332622901328)) (node (lf 139105067245757) (lf 13154648132) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 51679127060494) (lf 9298275989428408090648) (lf 51679127060494) (lf 51679127060494)) (node (lf 4899528711) (lf 9298059833138968330294) (lf 4899528711) (lf 4899528711)) (node (lf 9076870068535266164902) (lf 792724803277946918) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260771) (lf 8707800042780114944038) (lf 3260771) (lf 3260771))) (node (node (lf 57727112241161) (lf 9150503881753393463326) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707854107422429315212) (lf 9150512914241415659596) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135037413930598604) (lf 7010564466812788293646) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 1008913529518686238) (lf 855781789896474674) (lf 1008913529518686238) (lf 1008913529518686238)))) (node (node (node (lf 2751668233) (lf 1144026463994478659) (lf 2751668233) (lf 2751668233)) (node (lf 134702859460787) (lf 927853678659469356) (lf 134702859460787) (lf 134702859460787)) (node (lf 9076798002143725928598) (lf 116011094655026) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2023543) (lf 11007164452) (lf 2023543) (lf 2023543))) (node (node (lf 434197) (lf 7527082313574408159256) (lf 434197) (lf 434197)) (node (lf 69823350956087) (lf 138554572243056) (lf 69823350956087) (lf 69823350956087)) (node (lf 1925349) (lf 1098981672299167752) (lf 1925349) (lf 1925349)) (node (lf 140204578824383) (lf 846770199440212004) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 123705863954585) (lf 1008893184392396830) (lf 123705863954585) (lf 123705863954585)) (node (lf 3837319128084159954952) (lf 9372062982216054931510) (lf 3837319128084159954952) (lf 3837319128084159954952)) (node (lf 132506789388489) (lf 882802293383659568) (lf 132506789388489) (lf 132506789388489)) (node (lf 3195253) (lf 11408965674) (lf 3195253) (lf 3195253))) (node (node (lf 128104447402121) (lf 11274649640) (lf 128104447402121) (lf 128104447402121)) (node (lf 1712209) (lf 9298276019115222040654) (lf 1712209) (lf 1712209)) (node (lf 1080995317913796814) (lf 801728704534691860) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 113262784528428) (lf 129754989428792) (lf 113262784528428) (lf 113262784528428))))) (node (node (node (node (lf 1138821) (lf 16107462768) (lf 13960183888) (lf 1138821)) (node (lf 59926672416805) (lf 9371765736944066543656) (lf 59926672416805) (lf 59926672416805)) (node (lf 7584096337) (lf 122608298328126) (lf 7584096337) (lf 7584096337)) (node (lf 132507192107217) (lf 765693304271880212) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10403029131) (lf 6715326495137909162008) (lf 10403029131) (lf 10403029131)) (node (lf 1107989974220161190) (lf 109963242962996) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8188051530) (lf 16376291444) (lf 8188051530) (lf 8188051530)) (node (lf 545000433883217976) (lf 103365905481776) (lf 545000433883217976) (lf 545000433883217976))) (node (node (lf 12282159251) (lf 8855301930079440338968) (lf 12282159251) (lf 12282159251)) (node (lf 35738289111088) (lf 9150485879449511854132) (lf 35738289111088) (lf 35738289111088)) (node (lf 7852564549) (lf 855765302456598548) (lf 7852564549) (lf 7852564549)) (node (lf 3211559) (lf 1062939679261130788) (lf 3211559) (lf 3211559))) (node (node (lf 88255274414891845003001860) (lf 8264952079822667284510) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893214411) (lf 9298167925027583557696) (lf 13893214411) (lf 13893214411)) (node (lf 16846266603) (lf 936853185493598270) (lf 16846266603) (lf 16846266603)) (node (lf 900809545872900120) (lf 855780690384846896) (lf 900809545872900120) (lf 900809545872900120)))) (node (node (node (lf 2483101701) (lf 1116999922186387510) (lf 8781695128555888640080) (lf 2483101701)) (node (lf 131954281685160) (lf 12080021548) (lf 131954281685160) (lf 131954281685160)) (node (lf 1080987069898653896) (lf 116009483894820) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16846348531) (lf 9002812830075578630164) (lf 16846348531) (lf 16846348531))) (node (node (lf 113810124955787) (lf 8264898033328603856920) (lf 113810124955787) (lf 113810124955787)) (node (lf 35737953542169) (lf 109964048269376) (lf 35737953542169) (lf 35737953542169)) (node (lf 16980386013) (lf 81372987424776) (lf 16980386013) (lf 16980386013)) (node (lf 16980599027) (lf 134151156957240) (lf 16980599027) (lf 16980599027))) (node (node (lf 119307817394325) (lf 9371864807339775852568) (lf 119307817394325) (lf 119307817394325)) (node (lf 1613893) (lf 9372062981116543303732) (lf 1613893) (lf 1613893)) (node (lf 7986864231) (lf 134151157153908) (lf 7986864231) (lf 7986864231)) (node (lf 3350935) (lf 134151425392676) (lf 3350935) (lf 3350935))) (node (node (lf 1035920284480454790) (lf 9150449838557864919070) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130305886871693) (lf 9371873840927309676616) (lf 130305886871693) (lf 130305886871693)) (node (lf 110016382146554406048989228) (lf 738678309348737038) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 810737553727979550) (lf 107763951239216) (lf 810737553727979550) (lf 810737553727979550)))) (node (node (node (lf 4764803079) (lf 1144021520621748288) (lf 4764803079) (lf 4764803079)) (node (lf 31339638579237) (lf 900819985864507436) (lf 31339638579237) (lf 31339638579237)) (node (lf 1777863) (lf 1004400585250062384) (lf 1777863) (lf 1777863)) (node (lf 136905641320629) (lf 9003074038853966594068) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3422724115) (lf 105563317338136) (lf 3422724115) (lf 3422724115)) (node (lf 67074370453546) (lf 136353133035596) (lf 67074370453546) (lf 67074370453546)) (node (lf 123709890896033) (lf 6494001586253917896712) (lf 123709890896033) (lf 123709890896033)) (node (lf 139104127525053) (lf 1062977066146562152) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 88521357615255) (lf 6715371534432717832222) (lf 88521357615255) (lf 88521357615255)) (node (lf 15503843527) (lf 9150503894947532996662) (lf 15503843527) (lf 15503843527)) (node (lf 62129453998121) (lf 93467884060714) (lf 62129453998121) (lf 62129453998121)) (node (lf 3228009) (lf 846773498377797674) (lf 3228009) (lf 3228009))) (node (node (lf 31338833158153) (lf 9150512888952648220702) (lf 31338833158153) (lf 31338833158153)) (node (lf 61028197556239) (lf 9298167931624653324364) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826438291535) (lf 936852086116188174) (lf 69826438291535) (lf 69826438291535)) (node (lf 1135014319085289502) (lf 855787295239290930) (lf 1135014319085289502) (lf 1135014319085289502)))) (node (node (node (lf 79791760605869319544422404) (lf 1117015865977405536) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 103915996881045) (lf 1144026463994478636) (lf 103915996881045) (lf 103915996881045)) (node (lf 991321) (lf 14161510456) (lf 991321) (lf 991321)) (node (lf 8523800679) (lf 91270202982438) (lf 8523800679) (lf 8523800679))) (node (node (lf 83572884127876) (lf 9150395792063801491480) (lf 83572884127876) (lf 83572884127876)) (node (lf 8523341855) (lf 139654889193596) (lf 8523341855) (lf 8523341855)) (node (lf 1925351) (lf 8560172030501967134728) (lf 1925351) (lf 1925351)) (node (lf 1148553160883421374) (lf 6567833613938326896676) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 123156108132504) (lf 1144001175226777630) (lf 123156108132504) (lf 123156108132504)) (node (lf 114912455598217) (lf 8855337980866691924032) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803273) (lf 97865930571826) (lf 136905372803273) (lf 136905372803273)) (node (lf 3187075) (lf 1062952877561839658) (lf 3187075) (lf 3187075))) (node (node (lf 128104984289417) (lf 109962437656616) (lf 128104984289417) (lf 128104984289417)) (node (lf 5436465229) (lf 9298276029010826690656) (lf 5436465229) (lf 5436465229)) (node (lf 1974385) (lf 936836693356052500) (lf 1974385) (lf 1974385)) (node (lf 131954482479148) (lf 1071961172301299768) (lf 131954482479148) (lf 131954482479148))))) (node (node (node (node (lf 1138823) (lf 16912769148) (lf 15839232108) (lf 1138823)) (node (lf 3288703017) (lf 8855301938875533361192) (lf 3288703017) (lf 3288703017)) (node (lf 123709085573321) (lf 134154579705972) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507191877809) (lf 9002776801278559600660) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11476787339) (lf 8264852997332330070040) (lf 11476787339) (lf 11476787339)) (node (lf 9076653868811560468630) (lf 136351522422836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056413) (lf 76974941208584) (lf 2056413) (lf 2056413)) (node (lf 136905708437736) (lf 11812470832) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 6715326495144419672198) (lf 7527172385566955733016) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115691323553) (lf 9150503893848021368884) (lf 106115691323553) (lf 106115691323553)) (node (lf 15638241477) (lf 9933258772) (lf 15638241477) (lf 15638241477)) (node (lf 3162411) (lf 936852087592583204) (lf 3162411) (lf 3162411))) (node (node (lf 810740302977712260) (lf 9371756724247253647390) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 15772246155) (lf 9298276011418640646208) (lf 15772246155) (lf 15772246155)) (node (lf 16040943819) (lf 1062957273595084868) (lf 16040943819) (lf 16040943819)) (node (lf 927831143637172248) (lf 1098975073886732336) (lf 927831143637172248) (lf 927831143637172248)))) (node (node (node (lf 9463472261) (lf 1144014369366499382) (lf 134155988795496) (lf 9463472261)) (node (lf 131954281685160) (lf 13690830892) (lf 131954281685160) (lf 131954281685160)) (node (lf 7852302357) (lf 14161510560) (lf 7852302357) (lf 7852302357)) (node (lf 2007157) (lf 1062930883168108564) (lf 2007157) (lf 2007157))) (node (node (lf 113259295359110) (lf 810731499300421656) (lf 113259295359110) (lf 113259295359110)) (node (lf 66524279119897) (lf 131954281152576) (lf 66524279119897) (lf 66524279119897)) (node (lf 778319) (lf 792721504474628104) (lf 778319) (lf 778319)) (node (lf 1144052860663513322) (lf 114361827065936) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 972865490711134356) (lf 9371873814539030609944) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 112713432342661) (lf 7600923349557583544374) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577798375) (lf 801730903021076516) (lf 16577798375) (lf 16577798375)) (node (lf 3293509) (lf 801731996895559718) (lf 3293509) (lf 3293509))) (node (node (lf 26940786663461) (lf 7600959365160463040542) (lf 26940786663461) (lf 26940786663461)) (node (lf 130306155323533) (lf 9371954905720602493000) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091621) (lf 1098966279539032078) (lf 139104396091621) (lf 139104396091621)) (node (lf 864780749256523806) (lf 8707908134668730171440) (lf 864780749256523806) (lf 864780749256523806)))) (node (node (node (lf 13355786375) (lf 1117002671837872200) (lf 13355786375) (lf 13355786375)) (node (lf 64324987412517) (lf 1116992771199516716) (lf 64324987412517) (lf 64324987412517)) (node (lf 2023635) (lf 950367285326413872) (lf 2023635) (lf 2023635)) (node (lf 136905641205941) (lf 747687708834709540) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12013756563) (lf 123155503644696) (lf 12013756563) (lf 12013756563)) (node (lf 16913006781) (lf 136353267253326) (lf 16913006781) (lf 16913006781)) (node (lf 1013431976714764448) (lf 846773496096096264) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1139548160517701820) (lf 15973220462) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 105014166282391) (lf 9371702681051725103134) (lf 105014166282391) (lf 105014166282391)) (node (lf 40136939708425) (lf 9298086854736732602422) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751456828358694338600) (lf 936842190377320490) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3178861) (lf 801734195918815274) (lf 3178861) (lf 3178861))) (node (node (lf 57728186064937) (lf 9298167906335885885470) (lf 57728186064937) (lf 57728186064937)) (node (lf 131405666967755) (lf 9298276018015710412876) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192090831) (lf 12617629710) (lf 132507192090831) (lf 132507192090831)) (node (lf 878307491728326696) (lf 7674701316454277955634) (lf 878307491728326696) (lf 878307491728326696)))) (node (node (node (lf 110511187370117) (lf 1135030264486920288) (lf 110511187370117) (lf 110511187370117)) (node (lf 846776247694688404) (lf 1144027563506122796) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6510288921) (lf 127557510332520) (lf 6510288921) (lf 6510288921)) (node (lf 17114800375) (lf 1098969579281874982) (lf 17114800375) (lf 17114800375))) (node (node (lf 98966248267908) (lf 7379517368183718068248) (lf 98966248267908) (lf 98966248267908)) (node (lf 140200686117023) (lf 8264961099116549947444) (lf 140200686117023) (lf 140200686117023)) (node (lf 1990891) (lf 130851011411976) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 8560081973902582349860) (lf 3293443) (lf 3293443))) (node (node (lf 303139) (lf 109961766567966) (lf 303139) (lf 303139)) (node (lf 8560262142083443769540) (lf 7600977398250670227520) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150666052579048063176) (lf 11946524722) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 878288798956634136) (lf 9002866885365735079978) (lf 878288798956634136) (lf 878288798956634136))) (node (node (lf 1044931881915957384) (lf 139649252048936) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 62128917192783) (lf 116011094310920) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856913489) (lf 1098966279941685268) (lf 62129856913489) (lf 62129856913489)) (node (lf 12080930868) (lf 13959299128) (lf 12080930868) (lf 12080930868))))) (node (node (node (node (lf 1204363) (lf 918841538447507508) (lf 9003074061943710777406) (lf 1204363)) (node (lf 7583703085) (lf 8265042157312772997160) (lf 7583703085) (lf 7583703085)) (node (lf 132505178579145) (lf 950350790772703252) (lf 132505178579145) (lf 132505178579145)) (node (lf 132506789224625) (lf 846773496901402644) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9463480452) (lf 9371657641756916432920) (lf 9463480452) (lf 9463480452)) (node (lf 66524279136309) (lf 109963377180726) (lf 66524279136309) (lf 66524279136309)) (node (lf 1728715) (lf 720654014831771656) (lf 1728715) (lf 1728715)) (node (lf 136905574121688) (lf 1044932980823097394) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 252215324504653832) (lf 9150485864056349065240) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 106115624206496) (lf 9371873829932193398836) (lf 106115624206496) (lf 106115624206496)) (node (lf 15906676901) (lf 96767761809456) (lf 15906676901) (lf 15906676901)) (node (lf 3211569) (lf 12617809956) (lf 3211569) (lf 3211569))) (node (node (lf 1026919682161262724) (lf 8264961087021922041886) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 59928551710789) (lf 8265060189303468556360) (lf 59928551710789) (lf 59928551710789)) (node (lf 9224444023324234301610) (lf 1062977064804384872) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 1116999920173121560) (lf 1062952877964492848) (lf 1116999920173121560) (lf 1116999920173121560)))) (node (node (node (lf 10000375941) (lf 918839888039215168) (lf 10000375941) (lf 10000375941)) (node (lf 100617462112403) (lf 16643981356) (lf 100617462112403) (lf 100617462112403)) (node (lf 729159) (lf 14161313828) (lf 729159) (lf 729159)) (node (lf 8389599349) (lf 1062952876085444628) (lf 8389599349) (lf 8389599349))) (node (node (lf 5435940873) (lf 927825091356885016) (lf 5435940873) (lf 5435940873)) (node (lf 66524279021593) (lf 112163608428616) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827023) (lf 1044923083607834632) (lf 1827023) (lf 1827023)) (node (lf 8389607532) (lf 1540256) (lf 8389607532) (lf 8389607532))) (node (node (lf 10671579283) (lf 9371954879332323426328) (lf 10671579283) (lf 10671579283)) (node (lf 1026930679425286276) (lf 9371810780636921724982) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911047) (lf 936838891842437156) (lf 16040911047) (lf 16040911047)) (node (lf 3342667) (lf 12617826342) (lf 3342667) (lf 3342667))) (node (node (lf 31339370061863) (lf 9298059819944828796958) (lf 31339370061863) (lf 31339370061863)) (node (lf 8707854109071898132676) (lf 9298276015816687157320) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007368016167116) (lf 846770197963816974) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 900827138461597726) (lf 9003074054247129382960) (lf 900827138461597726) (lf 900827138461597726)))) (node (node (node (lf 13356032135) (lf 1080976073842098252) (lf 13356032135) (lf 13356032135)) (node (lf 64325255864341) (lf 1080973869248479276) (lf 64325255864341) (lf 64325255864341)) (node (lf 1826967) (lf 1098994319367241776) (lf 1826967) (lf 1826967)) (node (lf 1135043461982863540) (lf 90170691354660) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 3556974613) (lf 139648178307096) (lf 3556974613) (lf 3556974613)) (node (lf 4362592311) (lf 136354475212896) (lf 4362592311) (lf 4362592311)) (node (lf 876647) (lf 9127264264) (lf 876647) (lf 876647)) (node (lf 572024230268092478) (lf 8560036937906308562980) (lf 572024230268092478) (lf 572024230268092478))) (node (node (lf 8191210140627843104910) (lf 864777994169057310) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729796874249) (lf 9298167919530025418806) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789404841) (lf 801737500090843184) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162479) (lf 103365501976618) (lf 3162479) (lf 3162479))) (node (node (lf 92919941079177) (lf 9372026940224896368670) (lf 92919941079177) (lf 92919941079177)) (node (lf 8781650092566125297862) (lf 9150593980134220103758) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773485263) (lf 738678309751390228) (lf 140203773485263) (lf 140203773485263)) (node (lf 98966985670700) (lf 9003074055346641010738) (lf 98966985670700) (lf 98966985670700)))) (node (node (node (lf 900812293645844612) (lf 1144046259834699888) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 9002857884217955877012) (lf 1117024657037197356) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272265) (lf 1728700) (lf 15101272265) (lf 15101272265)) (node (lf 16577880247) (lf 103365502828586) (lf 16577880247) (lf 16577880247))) (node (node (lf 2080563219) (lf 8855256894083166552088) (lf 2080563219) (lf 2080563219)) (node (lf 1144019871287656606) (lf 7379562419573154644020) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1990819) (lf 9530605582) (lf 1990819) (lf 1990819)) (node (lf 3211529) (lf 801730897383931940) (lf 3211529) (lf 3211529))) (node (node (lf 1351843) (lf 136350046027806) (lf 1351843) (lf 1351843)) (node (lf 8560262142083443769480) (lf 9298077853035035983936) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9150666052578913616040) (lf 1146936) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 107212584615960) (lf 129753781469226) (lf 107212584615960) (lf 107212584615960))) (node (node (lf 11476942986) (lf 9150395800859894513704) (lf 11476942986) (lf 11476942986)) (node (lf 62127843418185) (lf 14966587532) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722695729) (lf 6567779561946705330196) (lf 62129722695729) (lf 62129722695729)) (node (lf 12885426211) (lf 16375513144) (lf 12885426211) (lf 12885426211)))))) (node (node (node (node (node (lf 155655) (lf 13826023502) (lf 13154877508) (lf 155655)) (node (lf 26941055131685) (lf 8264961092519480180776) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192777) (lf 14966423608) (lf 62128917192777) (lf 62128917192777)) (node (lf 508967238012370992) (lf 9002749779680795328532) (lf 508967238012370992) (lf 508967238012370992))) (node (node (lf 5033287691) (lf 711652306961285144) (lf 5033287691) (lf 5033287691)) (node (lf 34638441930791) (lf 1144052852273938476) (lf 34638441930791) (lf 34638441930791)) (node (lf 16711884953) (lf 1071979320820219984) (lf 16711884953) (lf 16711884953)) (node (lf 2039929) (lf 11409817642) (lf 2039929) (lf 2039929))) (node (node (lf 10268893319) (lf 7527136356769936703512) (lf 10268893319) (lf 10268893319)) (node (lf 35738289111088) (lf 9298023803242437673012) (lf 35738289111088) (lf 35738289111088)) (node (lf 7852630117) (lf 801722106928054292) (lf 7852630117) (lf 7852630117)) (node (lf 3309861) (lf 97867541135396) (lf 3309861) (lf 3309861))) (node (node (lf 29140078370853) (lf 7379508364282998194206) (lf 29140078370853) (lf 29140078370853)) (node (lf 5167996939) (lf 9298086860234290741312) (lf 5167996939) (lf 5167996939)) (node (lf 7449960491) (lf 134153036202100) (lf 7449960491) (lf 7449960491)) (node (lf 878301993096364056) (lf 9002812845468741419056) (lf 878301993096364056) (lf 878301993096364056)))) (node (node (node (lf 7158066364012550996100) (lf 900827140072210486) (lf 127556503011396) (lf 7158066364012550996100)) (node (lf 11216124835161333661736) (lf 9298167911833444024360) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1080978823360118984) (lf 1062965520469164052) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 7852679219) (lf 801722101290909716) (lf 7852679219) (lf 7852679219))) (node (node (lf 13691363460) (lf 7379454317788934766616) (lf 13691363460) (lf 13691363460)) (node (lf 66524279136297) (lf 136351656640566) (lf 66524279136297) (lf 66524279136297)) (node (lf 2056347) (lf 720657313366704136) (lf 2056347) (lf 2056347)) (node (lf 8523833459) (lf 114359947362360) (lf 8523833459) (lf 8523833459))) (node (node (lf 88520954929301) (lf 8855355973274968883224) (lf 88520954929301) (lf 88520954929301)) (node (lf 1614019) (lf 9298239976024551850036) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 107762878087236) (lf 1892455) (lf 1892455)) (node (lf 3211577) (lf 114360215797796) (lf 3211577) (lf 3211577))) (node (node (lf 127005875314855) (lf 7527136360068471586846) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912724082885) (lf 8855365006862502707272) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722466349) (lf 720657313769357326) (lf 62129722466349) (lf 62129722466349)) (node (lf 107212987269150) (lf 9002866888664269963312) (lf 107212987269150) (lf 107212987269150)))) (node (node (node (lf 13221798021) (lf 1135014321366990912) (lf 13221798021) (lf 13221798021)) (node (lf 1089970077883973778) (lf 1008905279020367916) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 531476438982377494) (lf 1099000916034355242) (lf 531476438982377494) (lf 531476438982377494)) (node (lf 8389566517) (lf 9002947938064399990804) (lf 8389566517) (lf 8389566517))) (node (node (lf 43983686451208) (lf 1143997876691894296) (lf 43983686451208) (lf 43983686451208)) (node (lf 8187789362) (lf 138551887888456) (lf 8187789362) (lf 8187789362)) (node (lf 53332622901328) (lf 6493992579054663139336) (lf 53332622901328) (lf 53332622901328)) (node (lf 139105067180221) (lf 1044949473497514064) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 51681207509014) (lf 9372062965723380514840) (lf 51681207509014) (lf 51681207509014)) (node (lf 98531217785703672605851654) (lf 9371846809433940754486) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 855775198061248550) (lf 1908841) (lf 1908841)) (node (lf 3309923) (lf 8781713119864653971494) (lf 3309923) (lf 3309923))) (node (node (lf 31339370061861) (lf 9298077834343338311710) (lf 31339370061861) (lf 31339370061861)) (node (lf 8707854109071898083468) (lf 9298086866831360507980) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135039063399366860) (lf 855761998687174670) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 1080971123556745246) (lf 1062947375842525234) (lf 1080971123556745246) (lf 1080971123556745246)))) (node (node (node (lf 4899151881) (lf 1144026468625399884) (lf 4899151881) (lf 4899151881)) (node (lf 99517816152213) (lf 1008918473160097836) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777753) (lf 1062972119552196658) (lf 1777753) (lf 1777753)) (node (lf 8523817079) (lf 765703206855852070) (lf 8523817079) (lf 8523817079))) (node (node (lf 99516071190675) (lf 7600869289869380583448) (lf 99516071190675) (lf 99516071190675)) (node (lf 69823350956063) (lf 139654083887216) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990885) (lf 12617580552) (lf 1990885) (lf 1990885)) (node (lf 1148555360443678942) (lf 7010528450110397169700) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 123708011454623) (lf 1080950779504066590) (lf 123708011454623) (lf 123708011454623)) (node (lf 128107132035271) (lf 7527172407557188288576) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789388457) (lf 1062946278478807088) (lf 132506789388457) (lf 132506789388457)) (node (lf 3277173) (lf 882808892466692138) (lf 3277173) (lf 3277173))) (node (node (lf 97318121808009) (lf 810740295393443880) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535523156041) (lf 9150666047623862812768) (lf 44535523156041) (lf 44535523156041)) (node (lf 1144046262788374734) (lf 87970862792724) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 123156241842220) (lf 134153036005432) (lf 123156241842220) (lf 123156241842220))))) (node (node (node (node (lf 1204357) (lf 16107044931) (lf 1099005865044639848) (lf 1204357)) (node (lf 59376849494052) (lf 7379562412976084877352) (lf 59376849494052) (lf 59376849494052)) (node (lf 114912858317001) (lf 116011631214660) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192107185) (lf 846770198366470164) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 11476770955) (lf 7379409281792660979736) (lf 11476770955) (lf 11476770955)) (node (lf 1107989974220161174) (lf 112162266251316) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827037) (lf 666609719791747080) (lf 1827037) (lf 1827037)) (node (lf 545000433077911608) (lf 1044931881311469616) (lf 545000433077911608) (lf 545000433077911608))) (node (node (lf 10671546503) (lf 9150449835259330035736) (lf 10671546503) (lf 10671546503)) (node (lf 4362534960) (lf 9298059832039456702516) (lf 4362534960) (lf 4362534960)) (node (lf 6778560549) (lf 936830095749414932) (lf 6778560549) (lf 6778560549)) (node (lf 3227943) (lf 1098968476816965668) (lf 3227943) (lf 3227943))) (node (node (lf 88255274414894044026257412) (lf 8855247890182446678046) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15772262603) (lf 9150666030031676768320) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 1062953975060201534) (lf 15906726091) (lf 15906726091)) (node (lf 900827138058944536) (lf 882802288551723056) (lf 900827138058944536) (lf 900827138058944536)))) (node (node (node (lf 4630585349) (lf 1135007172595253302) (lf 8781713142954398154832) (lf 4630585349)) (node (lf 16107577512) (lf 12214255660) (lf 16107577512) (lf 16107577512)) (node (lf 1728707) (lf 122606553661476) (lf 1728707) (lf 1728707)) (node (lf 16577880243) (lf 97866467393556) (lf 16577880243) (lf 16577880243))) (node (node (lf 113810124955783) (lf 9150341748868272947224) (lf 113810124955783) (lf 113810124955783)) (node (lf 66524816023605) (lf 112163071557696) (lf 66524816023605) (lf 66524816023605)) (node (lf 16980353229) (lf 738678308946083848) (lf 16980353229) (lf 16980353229)) (node (lf 16980599019) (lf 1310776) (lf 16980599019) (lf 16980599019))) (node (node (lf 119307817394313) (lf 8855364980474223640600) (lf 119307817394313) (lf 119307817394313)) (node (lf 5167980613) (lf 9372080995515052818484) (lf 5167980613) (lf 5167980613)) (node (lf 7449927751) (lf 1310860) (lf 7449927751) (lf 7449927751)) (node (lf 3178821) (lf 6567806593440074252326) (lf 3178821) (lf 3178821))) (node (node (lf 8486322021408760414342) (lf 9298023791147809767454) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 121510062301381) (lf 8855446071655795523656) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104396091627) (lf 747685508603494414) (lf 139104396091627) (lf 139104396091627)) (node (lf 819744752982736926) (lf 8560226095687728234544) (lf 819744752982736926) (lf 819744752982736926)))) (node (node (node (lf 2617368583) (lf 918844288233209928) (lf 2617368583) (lf 2617368583)) (node (lf 31339638579221) (lf 927841584031383596) (lf 31339638579221) (lf 31339638579221)) (node (lf 2023641) (lf 116010288349232) (lf 2023641) (lf 2023641)) (node (lf 139104664576181) (lf 129752305074196) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10403094675) (lf 109961363914776) (lf 10403094675) (lf 10403094675)) (node (lf 139101174472885) (lf 138552156323916) (lf 139101174472885) (lf 139101174472885)) (node (lf 123709622460577) (lf 8560036922513145774088) (lf 123709622460577) (lf 123709622460577)) (node (lf 1139548161054703836) (lf 1099005863165591656) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88521357615247) (lf 7084306415907579953182) (lf 88521357615247) (lf 88521357615247)) (node (lf 13893165191) (lf 9298077847537477845046) (lf 13893165191) (lf 13893165191)) (node (lf 66527500509225) (lf 103365502664746) (lf 66527500509225) (lf 66527500509225)) (node (lf 3260777) (lf 7010555475006696325162) (lf 3260777) (lf 3260777))) (node (node (lf 57728185999397) (lf 9298086841542593069086) (lf 57728185999397) (lf 57728185999397)) (node (lf 4058707078566841499718) (lf 9150666036628746534988) (lf 4058707078566841499718) (lf 4058707078566841499718)) (node (lf 13503584177088541573222) (lf 1044938477173276686) (lf 13503584177088541573222) (lf 13503584177088541573222)) (node (lf 1144003926154002462) (lf 936852088532107314) (lf 1144003926154002462) (lf 1144003926154002462)))) (node (node (node (lf 92919001325703) (lf 1135030259721961507) (lf 92919001325703) (lf 92919001325703)) (node (lf 134702859460773) (lf 1008919572671741996) (lf 134702859460773) (lf 134702859460773)) (node (lf 729113) (lf 129757338239032) (lf 729113) (lf 729113)) (node (lf 8523800631) (lf 103365234393126) (lf 8523800631) (lf 8523800631))) (node (node (lf 98966248267922) (lf 9297969744653746339864) (lf 98966248267922) (lf 98966248267922)) (node (lf 69823216672799) (lf 7084369478396991160372) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990887) (lf 107761266884616) (lf 1990887) (lf 1990887)) (node (lf 9408965512754617893054) (lf 792723698129174564) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1008911880453079192) (lf 98966650126366) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 128106595131529) (lf 9150485886046581620800) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803241) (lf 103366039535666) (lf 136905372803241) (lf 136905372803241)) (node (lf 3219847) (lf 1098981674580869162) (lf 3219847) (lf 3219847))) (node (node (lf 792726454291169416) (lf 123156577386536) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 53331750412361) (lf 9298276037806919712880) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946281) (lf 1044923084413141012) (lf 62129856946281) (lf 62129856946281)) (node (lf 138551552344108) (lf 12751192120) (lf 138551552344108) (lf 138551552344108))))) (node (node (node (node (lf 1204359) (lf 16913031292) (lf 15973449838) (lf 1204359)) (node (lf 62125695672361) (lf 9150449844055423057960) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178595529) (lf 1728652) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507057856721) (lf 93468420816916) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11476885643) (lf 8855148807692109463576) (lf 11476885643) (lf 11476885643)) (node (lf 35737953558581) (lf 138550545711156) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810587) (lf 936825697434468360) (lf 1810587) (lf 1810587)) (node (lf 136905708437720) (lf 97867272749106) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1253401) (lf 7600959361861928157208) (lf 1253401) (lf 1253401)) (node (lf 106115557105825) (lf 9298077846437966217268) (lf 106115557105825) (lf 106115557105825)) (node (lf 15638241445) (lf 90170692042788) (lf 15638241445) (lf 15638241445)) (node (lf 3244331) (lf 1044938478649671716) (lf 3244331) (lf 3244331))) (node (node (lf 1026919682362613922) (lf 7084369466302363254814) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 8634004080183119200394) (lf 9372062987713613070400) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943787) (lf 13154484292) (lf 16040943787) (lf 16040943787)) (node (lf 1008895936929988632) (lf 11811618864) (lf 1008895936929988632) (lf 1008895936929988632)))) (node (node (node (lf 10000343173) (lf 1144021519950659638) (lf 10000343173) (lf 10000343173)) (node (lf 1466419) (lf 13825065004) (lf 1466419) (lf 1466419)) (node (lf 7785349188) (lf 116012436684880) (lf 7785349188) (lf 7785349188)) (node (lf 8121131123) (lf 1098959680723943444) (lf 8121131123) (lf 8121131123))) (node (node (lf 113260302033034) (lf 819738698689380376) (lf 113260302033034) (lf 113260302033034)) (node (lf 35737953443865) (lf 136352327729216) (lf 35737953443865) (lf 35737953443865)) (node (lf 1040479) (lf 801728703729385480) (lf 1040479) (lf 1040479)) (node (lf 2072701) (lf 127555966599272) (lf 2072701) (lf 2072701))) (node (node (lf 972861642219094152) (lf 8855446045267516456984) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1026932878649893058) (lf 8265006136212335362102) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15638257863) (lf 90169349177380) (lf 15638257863) (lf 15638257863)) (node (lf 3342661) (lf 855775192826708006) (lf 3342661) (lf 3342661))) (node (node (lf 31338833174565) (lf 8265042151815214858270) (lf 31338833174565) (lf 31338833174565)) (node (lf 121509793800333) (lf 9150666034429723279432) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057823949) (lf 10738581518) (lf 132507057823949) (lf 132507057823949)) (node (lf 864777994370547742) (lf 8781695110963702595632) (lf 864777994370547742) (lf 864777994370547742)))) (node (node (node (lf 11208351879) (lf 1135017070347386952) (lf 11208351879) (lf 11208351879)) (node (lf 64324987412501) (lf 1135007169977434156) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728663) (lf 950373882396278832) (lf 1728663) (lf 1728663)) (node (lf 139104664461493) (lf 765702107344224292) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7748434236364146507923) (lf 131951596797976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16912982196) (lf 138552290541646) (lf 16912982196) (lf 16912982196)) (node (lf 1013431976714698912) (lf 8560081958509419560968) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1139544861982818492) (lf 16375873652) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 105014166282383) (lf 10603560990) (lf 105014166282383) (lf 105014166282383)) (node (lf 57729796874309) (lf 9371873831031705026614) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205487591464) (lf 1062942979943923754) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3195245) (lf 7010564482205951082538) (lf 3195245) (lf 3195245))) (node (node (lf 57727649128457) (lf 9371954882630858309662) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912858267791) (lf 9372062994310682837068) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203907735783) (lf 114358739402766) (lf 140203907735783) (lf 140203907735783)) (node (lf 900827139132686376) (lf 8707718984583891894322) (lf 900827139132686376) (lf 900827139132686376)))) (node (node (node (lf 110512261243017) (lf 1144037463741677664) (lf 110512261243017) (lf 110512261243017)) (node (lf 1098981675319574692) (lf 1080987063388209196) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8120901705) (lf 129756533588076) (lf 8120901705) (lf 8120901705)) (node (lf 16712130791) (lf 792727003643379754) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 7527091320773662916632) (lf 1237015) (lf 1237015)) (node (lf 140200551833759) (lf 9150404814656219037748) (lf 140200551833759) (lf 140200551833759)) (node (lf 1925315) (lf 134149546344456) (lf 1925315) (lf 1925315)) (node (lf 3326211) (lf 8707655926492527198244) (lf 3326211) (lf 3326211))) (node (node (lf 319523) (lf 112160789856286) (lf 319523) (lf 319523)) (node (lf 7969930299079227113608) (lf 8265060184905422045248) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150666052579048063144) (lf 104463000387640) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 756694357796782104) (lf 104465013653546) (lf 756694357796782104) (lf 756694357796782104))) (node (node (lf 1044931881915941000) (lf 7084360464600666636328) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 6510223439) (lf 116008409989140) (lf 6510223439) (lf 6510223439)) (node (lf 62129856913457) (lf 10738630676) (lf 62129856913457) (lf 62129856913457)) (node (lf 13087703092) (lf 15570108472) (lf 13087703092) (lf 13087703092))))) (node (node (node (node (lf 1335435) (lf 1008913530995081268) (lf 129755123646526) (lf 1335435)) (node (lf 4362477609) (lf 9150485872852442087464) (lf 4362477609) (lf 4362477609)) (node (lf 132506252353741) (lf 950356288330924052) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085498367919587536) (lf 7010555462912068419604) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 112159649513604) (lf 92369177608216) (lf 112159649513604) (lf 112159649513604)) (node (lf 35737953558569) (lf 112162400469046) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056403) (lf 846754804398145544) (lf 2056403) (lf 2056403)) (node (lf 2056315) (lf 1062947379332612146) (lf 2056315) (lf 2056315))) (node (node (lf 396330512580509704) (lf 9298059816646293913624) (lf 396330512580509704) (lf 396330512580509704)) (node (lf 106115489988768) (lf 8855446060660679245876) (lf 106115489988768) (lf 106115489988768)) (node (lf 16443547845) (lf 97867273437234) (lf 16443547845) (lf 16443547845)) (node (lf 3244337) (lf 8707718976887310499876) (lf 3244337) (lf 3244337))) (node (node (lf 10846928731713944436742) (lf 8855256897381701435422) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 59928820162629) (lf 8855355999663247949896) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 15570403432) (lf 1941613) (lf 1941613)) (node (lf 1135014318682636312) (lf 1098981674983522352) (lf 1135014318682636312) (lf 1135014318682636312)))) (node (node (node (lf 11074117765) (lf 918841539252813888) (lf 11074117765) (lf 11074117765)) (node (lf 133602945179827) (lf 16912449580) (lf 133602945179827) (lf 133602945179827)) (node (lf 974937) (lf 14966620196) (lf 974937) (lf 974937)) (node (lf 68727597867061) (lf 1098981673104474132) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5436219407) (lf 1008889885857513496) (lf 5436219407) (lf 5436219407)) (node (lf 94300641436780481776877608) (lf 113263120072776) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 2089183) (lf 1062937482117349384) (lf 2089183) (lf 2089183)) (node (lf 68727664967788) (lf 1062953976402378814) (lf 68727664967788) (lf 68727664967788))) (node (node (lf 10671579275) (lf 9150666008041444212760) (lf 10671579275) (lf 10671579275)) (node (lf 1026932878448541828) (lf 7527172402059630149686) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911015) (lf 1062939681409040420) (lf 16040911015) (lf 16040911015)) (node (lf 3318163) (lf 8781505954281794551846) (lf 3318163) (lf 3318163))) (node (node (lf 26940786663433) (lf 9371846796239801221150) (lf 26940786663433) (lf 26940786663433)) (node (lf 8117504253868195217548) (lf 9372081006510169096264) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135039063399416036) (lf 846773496498749454) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 918823944785068062) (lf 129754184122416) (lf 918823944785068062) (lf 918823944785068062)))) (node (node (node (lf 7305658333200028598407) (lf 1117004870861127756) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64324987297813) (lf 1117002666804314156) (lf 64324987297813) (lf 64324987297813)) (node (lf 2023623) (lf 1099000916437008432) (lf 2023623) (lf 2023623)) (node (lf 1117027414004498612) (lf 1044925284241702948) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 204821) (lf 6715425574329711493144) (lf 204821) (lf 204821)) (node (lf 4362592287) (lf 138553498501216) (lf 4362592287) (lf 4362592287)) (node (lf 942183) (lf 882808890184990728) (lf 942183) (lf 942183)) (node (lf 4686022498755334094910) (lf 91270471270436) (lf 4686022498755334094910) (lf 4686022498755334094910))) (node (node (lf 8191210140627843072142) (lf 900806791724892190) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 3837319128084159971396) (lf 9371954895824997842998) (lf 3837319128084159971396) (lf 3837319128084159971396)) (node (lf 136904835915977) (lf 96766418944048) (lf 136904835915977) (lf 136904835915977)) (node (lf 3285391) (lf 855777391849963562) (lf 3285391) (lf 3285391))) (node (node (lf 128104447402149) (lf 9298275992726942973982) (lf 128104447402149) (lf 128104447402149)) (node (lf 8191291231262545068174) (lf 9150666037728258162766) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773452495) (lf 747685509006147604) (lf 140203773452495) (lf 140203773452495)) (node (lf 107214463729708) (lf 129754318340146) (lf 107214463729708) (lf 107214463729708)))) (node (node (node (lf 7379454317793297612932) (lf 1135043456478969976) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1098981675319459988) (lf 1135039055815114796) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16711950553) (lf 1827004) (lf 16711950553) (lf 16711950553)) (node (lf 17114783975) (lf 882798996190953514) (lf 17114783975) (lf 17114783975))) (node (node (lf 2080563207) (lf 9150404799263056248856) (lf 2080563207) (lf 2080563207)) (node (lf 139650863194270) (lf 7527136372163099492404) (lf 139650863194270) (lf 139650863194270)) (node (lf 8929278100447367282850) (lf 87970863480852) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293449) (lf 846774597486788644) (lf 3293449) (lf 3293449))) (node (node (lf 1368227) (lf 138549069316126) (lf 1368227) (lf 1368227)) (node (lf 8560262142083443753096) (lf 9371864829330008408128) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1925227) (lf 107764757135428) (lf 1925227) (lf 1925227)) (node (lf 10939990040) (lf 134151828045866) (lf 10939990040) (lf 10939990040))) (node (node (lf 15704875170) (lf 9297969753449839362088) (lf 15704875170) (lf 15704875170)) (node (lf 5436448841) (lf 116009483730980) (lf 5436448841) (lf 5436448841)) (node (lf 62129722499121) (lf 738671706507608084) (lf 62129722499121) (lf 62129722499121)) (node (lf 12886237248) (lf 12752224318) (lf 12886237248) (lf 12886237248)))))))
set_option maxRecDepth 524288 in
private def p29648 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28c6b5519fa2b210644af919312c522d615b82ab1169016602c80b4a32308ac8c88f8ca33b279410f8f9699a727940408cd300ca01a445c519b806a02728ccc4ad040b12ec0b2848109a904960c08204823b0494220811ca32f1a4c89090e4a32b11b48b451938a9e11dc034834107e60d8a8c8ca2f05ca29028c7c45108c61a5a8c6c4af0b721b3a8c5c6770ab61a4a8c4c4650d2615b41a85187895e1b3a8c2c4bf0cea1ba28bec6d122fa1a5a8c1c2211475460610f830ea2ff11bc8a7517d8b6a16bc895517b895e1b528bcc2df061145de1769175896e051a8b9c4b70db545c62a48362a2df18d4368516d871a12a28b5c4b30d421b6a8b4c0e5051b190c21d428b8516118c146516388da458a8b3c6a50c7f18fc35d51658d02454e25f9152a2c718f421d5161896e457e33382e10d521b6a881c497091e440a8aec32f086d456e33d867f09fd456625d842108fa13428abc0df22ab18f488051538d561ba28a8c0670245453e06f8120a07f12e4177903ea29b0b3c18f514b88e613228a4c4b30cd21aa417586daa28f0b74184514584720b1a8a1d03d004d450635686d2a27f19e434b513d8956107c268513b8ac644d427f51398886047a89bc067023d44d62d786af0d9d44ce28b8196a2631a84876c2ed21d944be26082f1225e01440af512f89820bc488290d9027a009a896c647220144ae33b867309fd44a616a8ebca24f176c1ee5125897e0bd40ad84a70dd1448e35986b109fd448621886b10c65447e28885bea1a7162c30590d2a23b0344120408381f2051a040c0810016020a88dc4ad0da543962b190e4a233028c6c4511784723f4a88ac64d0caa13fa886c675097e192c32886ab2219444e06f843aa223144c330510f8d4a1aea886c6e72217174c2eb84fea213121c09a5107896e1322876c4b721d9441626082f1220704440ad50e3890e438a880c46f087543fe241856d0d3543f625785b90da943ee25b866f05ca1b6a87cc6a521ef08e417482c6a1d712ec87550f586920df2879c4b905be051a874c48721d143c616a865305a143be234843aa1db051c22286daa1d711fc86f50e982c6041409a50e78a661b9a872c675097e156c27f86b30ba61b9a871c10902694386325865109fd437e25684d4a1bb0424340828ea1b71a8435d4395872a12a286cc13f02b5062e019818a8a87023c2f445418a86150423250d78d021ba286ac4f909da014c0d650d38a221702101c181040543462c88203811e080a856c5392159433e36485190b89433629f85e2a197025c25440a78a321b4a051c0a3001a029a522c48308c9279e5228a43053e279a864c59103fd430e0c190c2a18f14e40f19088a0fb1134227907ca18b14cc2f150c381a209ac84550c1810a07ea85fc679090615cc34c50bd812a080239ac73f0e6942ee3858702a1730eb41dd84a8a16f034401e80eaa16b060c27684f50362005c12450b385be0b744c150b18a2615e2836c04501e51a76022906c8d2b1a54227869c8e9b1da43a650af8b1616fa856c057036142ae25786d2a1531c5c3799086a14f13d42f146f18de20022852c51d0b7d1d963b2876f0e950cfe19383b9067d1c8e0be804304da067236bc76d0e451b4636884950dad428e193833ea1430174232509f8a6615e23b3c75f0ecd42760be803f0329422602b81ac8eb705f484445c782fa171a37cc6f90eb51c2e3b6870aa13705f4023852303351c3e3aa85ac8de71bcc3875099865201641ed853d06a1425e2c6858f09514256113870b0eda1c6a122c17d0a4218ac0ce800f04890f1e0ed817d212a066427184e5078d4256005800d035a13b410047258e461db4392509382fa09842e35091864e011c291833a8e2b0c9c023852306790dfe3b68714800f05ec0e1828506fe001c11d43c7835a005410043c1878e124c1e0508f82fa011c2918198a11b1d64382c7690e0902662cd80990405422e3158246a11314843158247001e06722e3c2410486003c273819c8b87170c27285c6a10f05e402781a2817314cc2ba40b7816e005405c5083a106421c5cf83ed174d421e20283f91735421615c82a30576228a841c40b07fe0fcc5e1508191da019c586507f809614ac0d142058b22081283ec4bb099e1b9c25183dc8afb223c44b8549113115ee2be84e30af541ee11288d6999307040da8cc8a0f312ec23f84d4a0ef12ec208838d07bd41d6047809c981b165c2f24c0b9816303423250738b320802838d06b0bc118b623284a90c5a13fc3598684a0df04fc013437f8a5606921bcc37f089a0de2836c3270a3e0cfa835c5950b2612a2834c485026d156624281388aaf156426d8556a0cf0e0c1d0506582fa05fc0f95063897e119437184a8a0c311f425d841520ba124c268505f897a0d241c6840f07bd41761a484bb082a0f7a82dc4bb083612ac2685059871a0ef282bccb919620a1465b50558c62091a2f4c5970409179e2f484ed0bcd414e2438138827712e40a44131827611440985051812e080a827c5dd016941362898574a09716cc824c5bb09fd410e25c9042a08f117c227904580ee0dea821c2e3207d4106259846909912ce6821904116720a6c5825043921e23fc14b88eca0830ab41508af6a07f04040a344c58966103423a84c4a07b023404884a8a0770344122503982ea062a81bc03d013d) (ReplayFast.packedGroup 6 0x12ec26b44d589761352269c4bb09a5134625d84d0835b05fc0d641ab82fe06aa0d4c17f03510e5e195839686730c9c19c433b864e0cea1efc4bd07bd136625d84d886a30ca41a841ff830207fa100c18104010f8625e83e087bb12f41ee43e3897a0f8a377c4bf0ddd1b9e25f86e68dd712fc37542478306091a124c183049109060c182408487060c121503b830640ea8f4c10920a5057e260815e82b313040ac415b8982056a0aec4c102b91ba625f86e88ddb12fc37650f188fa43c28f3c6ab230947961799164a24319ec89050d183024342863c17f218d02660c08098a0b711f482d51e38d2e1a548c586732275478635986b10bae439488a869482c313040b051dd81f6476e23a8122a3af0e341e151d5890647462b68692a37300d403c519d85ee440a873c67f21cd464e35590d68b5f16bc8ad5181897a0d24232514f84ba097c784514b82220a3a62ec43518b944f632386baa1e312ec255841b09a53e4625d84830842136252ec6472351291e31a869492bb12ec89e48b58a2e15e23eec109026d15ee33a86970d361934872422d812605020a4c9e5146215ec1168149148e11fc241895c810712e4041414993ca28c40a4857b237208d48ce422d8af643c435581491462279426187dd230a0b6c11688b50906297414f82b7116e230486b822102de3a5252ed1d11182478452e48b58d561f748c282db116a460c18347dda29646e43ee457b829228c44f28a4708ce121c24084850af6132453c8a770572152c11082351f21452e8e78a7ca26705f48994a47829243c48a58675045a28c44f28a47229e08847d0514f829228ea8a5ca3113ca460415c8a3ca1e3052451889e52326452c8a7846708fe43c28a7c9e5146205248c9914b116a475a8a5d1b923aa452a347c68f088a453a8ead1b923b547461108306a32728c44f290412326121c240848523a9464e8208149146227948ee91e3053e0aac8e89199230608d48c982e11f523e8417e8679148d47464f28a7723a229ea8f1ca31029241044f291e3150229ec110919912da0b7c18351e393ca28c40a4904123ba0b8451c9199230608d48f182fd1f19478e33c8a471f1547760a48a3113ca475c15c8a8523a229f28ebca310292475a8edd1610fba29f28ebc9e522960b8418451d1844246ae170830aa33f1abc35684fea2972a043eec221061d05260a487dd08ce121c518847f13ca43c624184c912b9334e06f843894b7467c34a495d94b622fc3efc06b056e477a3eeca31029225744f28cd30d5619d425f86e705561a5c329864b0ca21f743ef910a99a705244ae867523920b447f44a47a1e21a5a4f3c5b523ad25764ae915f029215b451889e5238247144f38cd314f6291c8e18a5093cf279415589e699a715b48e28cd314b20b748d9495d829228c44f2895d116a452c8d58a6314f6231c03584bb095a134420f8081014632528d5ca3105c228c44f28149116a46ca8bec479024522d614f82b7116a472c45b514ba3c6334e1708cd292bb052451889e52296257414f82ab22fa12ec25684d12332107c05191ab05fa279c52c91c105c2087c30e8d62a357028c33c91cb0d360b4430e821f1ac145f652d91d114a125764f28a310292452c8be8a7b233225744b6517d9462052417091ab22f9474633c91cb0d2e291c8c8c0e508d646ba8bec9e505fe45f410f9190a35728c40a4914b233228e28c9ca592396292a8a5d14b19a629028bed1cb05a23f8a8a5c2e105ba298c52c84710cf2472c34b91ab1495334e3548a67899210fc8b947e78ca645f20a4d1d113ca28c40a491db22961f9c66989e48fcf1aac227844b0dce176c2e4848114b61f9c3f48a6f096a0d048c98a6707ce0e0c1e751938d5612bc8c951db88ce477423e84c923b547768ee91b923c6458446191e114bd478e4638a6323c301ac8efc0df023947762338481099247520a4d1d10291476e53d916114f1476623a84c882932794518814919a746e44f2821f0456334a8ead1d514b505260a491d1a3a2457c51c51d78b5e13fa8e8d1cf1479457e2569158829328c44f291d10292296c52f91990572257c4aec2df236505268af84bf146227948eb84ad09a2466420c895d0972476453882df0291476615c854f23b21a048d982e3145d476635584bf0dce184430a821f1f21475e8e88a38a36b09c409a51938b7243f436782d10c9e195c885515f946247448af8a5f22c2298a8afc9e51462475425d84ad09a2466420c895d09720b7c8da84b922be464c53a51d594f229ec2a784770572199c34751d38976437a8a5c6ab146612cc8a591d50d02295416e91d2a3ab12fc37385db08e212cc8a584c707de29c28e9ca3d05720c228e8d1cd14be473e23984c8a39b11c4264c4b30991472e33c91c98ca61a5a8e3c46b087545d635486db896e0bac33786daa20f0bb4883844122e9471633c869aa3871aa41759144a383194c34a50d789820bdc86b51bf8cae1b3a8dec0dd0c8644028ddc4bb02d613528dcc2b9056e230a8dbc0df220146d65388149815605228d9c21f060d46c61a08362a35f18d421d51ad890e1a5a8d5c6352353039421d51a78cea1a5a8d2c32f06bd1bd6004873f0de917a60c085e8a34703e4090519f8c161b42893c349224d25764b4895d0976279424084d1043e467c4b382350a963ee42bd905b2343)) (q (ReplayFast.packedGroup 6 0x1dea45cc8b90d0e297c35592ee94bf11bc06f84ad249a10ec31a86430da60b3c5214a4f81f211f42688415028a293a462c2cf0da522e607c846f01be12b445b88b9226e297a45cc47d09a210540a28a70916f03e423780df095a481445b924314da10e41978a63082a29d43a248b7a3ce0b6c0a3477b88fe4afa345c16725ee22dc44388c5207e231c97e905b11721a2c3bd88c28d1711b431e86690a921a2a97ec8c50bda170c91b88ba8ef711fc3bd52f7a5f64bda52bd24d14ad45568aa896aa5f7455c51f52f782ce4bdc97d896914ab40fc52a52fb88fe49544b5895b0d4248d425584d10822258c2e586d8a46b25ac2f685c3014648d44b0525588de037c07c903f0242047c21d806500ce18d492a52f782ce4bdc97a896925f34b9c52a52f794b24b9c4b652f588fe11bc06f843b0c6a469a921d05b14c61c9e0339242857f019403382bf06621cc439352f3807e0272978c8b323b228e2977ca85249a2962976c5110d2944f6350913ca4ab279492a8a4ca5d7230c974c63d221d42962c890a4a5cf0ba404152e589261342971d1e514814b8614d8120a5bf104c1f052dd8076428a96dc32b09514b662908658a5af08a418c52d58b221712969c5db07b94afe355867523ce1b9c18991a70d361b54328864b0a664afa968c647221d4b3e33c91a705e61a6c37486ed0caa1df629991228ef71df43bd867524ba22dc17992cd8dd21bb48d3869b0d661ac4965c5330a2613fa964d1230dcd4b1e01f819ca58b139410052c38a32197a960c519257f162c27f52bd8d02177c95c52bb8ae61a6a53ac0ab14e94956030811b24aa460a95cc2f322461ba295bc1c91f2d4ad639b8708a19301948644fad9f5a10d471252b38bbe177427f52b18dce17241e952af827e02b40ac52ad86a21192814c32f20514aae0728e40a5531a94246529b888e0d8c07b929aa4c7498c3a252a7a07a027232dc4ef0cb54a9628f8336a5470e441e252a1820e01f294fc08b01394a7622f837ca537018409c5299821204e294bc34907b94a5682585b5a33e1b3a245c48b074516be2da85aea5270e0c246529180820ce2947c48725064a362318134a51715bc8e0528980824a1e28f833ca50b02ac09d43cf86820f3a941c487250315bc34d527f8ade1a5293ec33d0a360f0a93dc057036149e6231869aa0b3104c82c470f8e7a1c3a2c1c583091949de33a869aa4eb1d242a852738d5649c633a86e6a4df0f4c05d86068def19bc8fe40098dee0022936c56b09fd49ae07b8744a4d3121c09b526788c604e2932c1050271498e22183d0a4c30f94263525f865a460a92ec2e923dd496e2e5925987a6110c3a25257869210a292ac32d0871494e2c585c0a4a30cbc833524f80a607c2926c0fb055245fa925c2f702b5492629985e4a48f0cbc21c476981561da2922c2ed01051b6633786d8a48703e408f524188c6056a89cc36506c610d489c523f8746122c35c523d82221a0417b828ea477128c1e2522d8cce48b291cc0f9028b02ac0a25237814648d62d18da2a46711e41978cd2a463467c254522f8d421b62916c5cb0db148ae05480c2a453117c34d520f88f6483a913c4a3078648961de80410679488e01e809ca44319f411f8632a43f13fc90ec3930baa0f7290dc5810a02154c2d6872d0e95486635086670db1485e01b807aa42b144c82684ef0cb1484e35492118cce45ca907c0fb0552048a906c03b0671482e28c85bea413022c052520788fe1362902c47f09a1480e07c8744a4031b1c2545171868245c28ffc66723fb1a848b95183890615cc8c1837a8137026c0134663871a0f7232ec66309ce197206bc10b01ad47ee29f81b08deb1bd439d51f98d021ba28fbc51506751a3e23d868ea3eb011c291819ca3e71aac37343cf87060f3a8eec1df0521460e22f8698a27715cc1bc512f8a2a0cda893c34906e9432615291dca183044c83fc05508c9332631a859f0d711dbe2ad913a828b12d40a2476d890e15ea3b5c111225d1da6176813a8ec3105c893475f8426460a0c5c50f03151d760c090c88eaf05dc8604753837e33223a3c1c520fd067e0bb819e847705ec11d41a382ee068a0d0c177034107ee0bc81fa86630c8c198418982ea06220c7c175031d0f4625a83d0899712cc2654745897205120a5c4b902951b7625b86dc8db312dc36c46df896e1b7a1e9c4b507a50f3e25a83ce831b05d40c647298ed21ca239cc76f0e711cc63b787308e5b1dbc3ab46f78e5a1bda3a1c72d0ec11cfe39687528e6f1cb439b43478e7e0d1a37fc73f0dfd19c63af86708e571d7c395473d8eda1cf2378c76d0de11d063b6875c8ce31dac33844e18e8a138239ec74109c11cee3a384e08e731d0c270438b8e760e2a37bc73d07150d1e39c834680131bdc00451f18a5606960bb81a4a3df04040a3c4b9028d11d623a84c78966131a8f6c1ff09ea07f400e8246a3d704140ad50e7897e439a8e2c4872389436626090d8a23b060c88e50df897e437a856c17f215942f60c090bca11305fc84445438302150a845c18321151d6e134875a848b09a41225073830241ca82ac18320a906760be819c833705f40cd4337864e0cda19ec327067918ce2188632a0a3060482840d78866035a0cbc17d032d06660be8198832b05f40ca41af82fe06ba0d8c17f036107f60c081fc89af) (ReplayFast.packedGroup 6 0x454c22a8463089e1aac25f8d6d02c63e246be829d1eee49744ac4fa984124cc49838d729f13028c257903d013a00d401e81369eef0a7435586eb266a3ddc7aac2e912dd35b616791e51e0a3e22101cfa91eaa165c1018d6ca60f162c28e9329033945560778e0d04ae094c7b191551dc53e267c48feea2ef081c1048f0b1fd60e146bb4f8996c216bc8f282cf262a3e248bb82c51ec945de7aa8fa9145a22cc23d80fb260d3ea610382091dfa3f1c1c28d6c9f131aac99a86ea96c34cbc18b91e5059e4c5435586eb16c223f699a88fc96c34794167932f062e16bc98a8fa905063e225acd03d244516be16791e5262a4cbc18b8f290b5e267e7c48f9704a2093c1268fc11c4a478477d48fd9f023e341628f4a8b5f47949a0932f26863ca48f391e50b5e2d845ac816902ce23f44cf82b508f603748d145af8d561bac8a99343089e47943fc91770d9a16bc30684d1105545de9a18f29059e479c8f2934916b611b48bb91a8a6931aac79491e723ca12b43678635154e03949a3c46d08754d0e7949343268b11cc8b45343a3ce47945535341843a28ba99fc17d03023baa794d1e5059e2a22774cee91e52082477c532fa65e1aac3759335267d4cf699d82c526794cfe76082c51d0d4cf67f7824d1e414cee7b2824d1dd54ce604c93378b2e414682884a89eef3ddc80fcfa9040e0824790901f070a364a99ac59703fd3b660e28ed8a667079c0ca49a1932208e44d04fc985d23f6a7c2cd4b1a6a082c6b94f599186476453c4ee19dc23d647c282071e053d66104820b1dd93d2600e80f29dc33d647a4820d1dc13c1678282a9053a2322782c8cb056a2a226fecfc926663c1412e8dfca667096c12c8e2c9f933f24713825f1df94cc669a82071ab94cbe8f282cf262a3a82996c51d032d4cae01e80f2a6530044009915aa4f714fc93d53278806103449353258dd61bb433f9122a647028c69753218082482298fc08f013d4c7631183d90c414c6e27884f70bc94c660d8867f0a7e1bba98bc21d1a394c5612186310c5e1ba2837c57106f9043e085815f02ba043c837473ba2b61bb21c2c03f14fd0d1e04580b4809b0e0c1c284470e7601341a3531389460ef2230c45108c20dea988c3bd09464632773c20d1dcd4c3e27a865ea2d719bc8b5410b827a042c0ad52b5a56a0cc206bc13d01ad4c3600e8200a093162c824530b88d229ca984c6471ca54c1e06e8120a60b0f642145303806a027a980c4ad2587454c355867b0da64b0c36a52ff96c6191c57b5241a482135497ec44f08a24492920c497092a0bd492092f985ea1ba252ac4ab14a94bde06f8df6a5e3167c35e52ef8b464b8e35286bca5c311f421084d8a25b038489652c589ea170295fd20f1ad149560fe9226a487114426a523585d22652913cd391ac2081c6a74f6d840e08347b64f9d84163e72907c2071ab1478602191db8a4206728d7c2eb05da25c28bbc64315e90dc603391da86cf0dc41b384648a6f14dc29a8464a2c711a4237846b12314556290865e992b40647e982551e3929fe28e819c94e303ec0904a61801a080252fc41909ad295e04792c494ab107c26b4a4d88fa1352521c40d0995256e37c85ac91730374970406380c622ca3f8d15f095a107c2dc922721f916d62dc905880c728c4530816700c6037c23788b914aa457c2da8a4f0fe225a44af895b087618d43218a710da1256e2dc923312c11fc692292e28b6b457c0b385b50fe229344ad896912be2316033920e8fe3457c256816708fe48144ae83e508321fc44af896124a2258a3f8ca4d0b6b12b40b385b50fe2297c4ad47f1a36e18d497c8643249a296452186ab118916d6256847f240a46dc31a918b0d2a469c2b186170fe21fcc2da4a5594fe458c23780df14aa46bc64a4a5581be29548aa896894ab46dc52a863d14ad325623f895d014649544ad86950ade15b44f28081054a019464a4a7f94fe458e97d8a4f147929fe97d8a3d14fe2a1e31a91b694ff11fc34a91a70ade25b452c89e514a703e4152917e9173059c4b3924502ce259c5298a7f1502479445c4a53a36e18d48ab8a7d08fe0afc8d38a53207e2a02542c67921fd2a0e2ad869494eb019408e40f5895e16e41de40ef81ea003c0774a738806131a535c4830ada0dd2530d041147125ae33a86e923c21bb2199c33312d5292e8ab8a7892d716dc1de48b7a1ca1a523d2c53903611a2e006807a80c728c4978806311661a2c0b3924512ad1abe8d4844122ed1a2e34591e502ce231c4b680df08de46dc45b8a850c86292c16784ad0c6a1b4c35786d102ce47944b685ed2486028c2e08d7d0a221a246cf4063916628c4978868b02ce037c2378063248a25ac8b1896908fe19e434d92350a8e12ac82d84d112be0f9420880672362258a15fc47f227d018e2378a3100c625ac3d287a712da29748ab895912d211fc9674063946203e425c846f01be018c8ab8a870d020bcc37484950d3e0afc89b8a60857f11f482d84d114d610549498a7280c703e425c846f01be0a045278a8314ba1a948898645091a047c09084390d7a018c1ce82be949f11bc06f847f0cf246bc34b468b8d16293c4594a71859e2562527c167117229348ba895a949b11bc06f84ad01f2298c52791371499298e17780829173059c45c87a50f4e256c4b6877b14bf49344b4477b895a))) (q (q (ReplayFast.packedGroup 6 0x21ea9d7c45b09511fb69d785a30b521fb29d7c85d0b4a1f8a9d6c63d20691f963f287f30b961fb29d5c47f275312ac26a53a78cea3e6a816c6b5095140ae8158faf0be640b2703cdfd1c6e093470353a58bc60f8a8aac1e703313b763ce85490f1d335e4088ccf8b96206a3a9d15510d516be2d78cd70ea63b740e48ccea7470c9c194848506f511862308558a7434c6c938539f845215bc0fa539d8026008404e539ba7323d841068f4aa733081c1058f92a72f11ac8d45045890a0c9c194857120894e5625f842f06524e2e340938a81eb0c9c19580f4a7270c9c19584af0b720f12798cd5f1af208246a64ef586560ca49694cd78b5e335c77a81b91e6129ae193832914d54e4624391caa71f07a49ba538d890e10bc1948679271704242325389820a44229c3c11105254e163298fab890e469a7a1c867065e21622c6cccd0b7a16343734f239f563d0c0df81b519d64dc47915127882e449a936c56124d94e0e299859309fd4b3623f867525994e0624090dea6ff12f4260895726fb02ac51b537b801600540505379902a205c27f4c79836207ca622cc45041631e23a3c1770e8d4d5e18184bf09820bfc9ab53778302080427b8026a6af4d5c6404f77807e3dda618cc31185d30ce04781fc986330cc1038c30a6eb145c605c03f0331116622c845b08ba112c60553738a7206aa9b8c51703d64dbe01c8198a6cb07949b2536d86e601f29b5c539035d4da619789a4a6cf0ba44d853658a72014c0d753638b962b5a9b0c05703514d7e25e84c112f602ac569535d92e602ac558535b8b0216b29acc2e705de2a6a9abc4bf09820b7c1708980a2bb12fc260915d13020ba45555355806e01f29a9c05303594d46029934f8a7206b285dd0bb25854d360d6801b09fd4d2e17f828ea693012c8bb534383c24d06029853f03594c6604281faa62b012c0d245878b0e07ea19fc51b00820cfa980c5290aa54b0e0279176a46327d4176894aa35f013c0d151778a62068a8aec4c1235d42d6027852b0345424634d86970ab64452846c4bb098205c2841c553209f1cfc38950498a7e42227e7c48109a93e6e243869a9f0b096478d4f6b840e3cbe01690389e2f42342d6436d86da424226dc4db09ba16b2781c7370e013b662408169026935be01a9208974f2e9c5cf83ef17852e6e12c824f1dd9101e2038259049e3c0a203cf0d04a63f1a200c401080d0fc61f583f11739101e1fa840717352e9e1f483fb174d33362c585bc998f37dc73282591d5d33162ec834d07b92d86257923093f711ac8ae433b8a2214643494093819e024c013420388e2131a01dc03b0a2a0dbc19d405fa2a619ec10189fb00be009479791e504923f4a4fdc20303063cbc6b789f98022007c04e465f93f615244fc45af8b5e072c0e081d7198916be2d781d1037633322d7ced9198d017e101805f063109ae007809e848b3dac78b82071f35017e135805f1e5e35d202fc05f04d616bc8a9867b23ca090c8a982030cf6479432b86d10a3a091411745af8d56080c79786eb23ca183c3688657262a35ba135c6ab22a6017c1018f2f0cfe19ec37591e504d61b4432b93151fa509ae82480a2848b45dc04dc27f01a2092202fd1530cf61aac375910b00be08ba037cd831a9e082c69c405fa2a619ec8f382030d561bac8ad858b0daa1b4432f84af095a125c88592b30b5e3cbc22f8463089e4794214805f048a079c0f48b6080bf0c6c05185970b161654181805f01363e1413a806f01d2018a04dc42904d6092400e904f02c205b409b80772106028c6c0406f86063e1413a806302c6039c05b809a80bf0c0c00b82491f0a018c0b1806f016e017a2d7cf2f0406454c22f844f0d561bac8f285af0ba617742c592c30daa4c6485a84ad095e014c18c842903c62d861be90831f9d16be8a9915b0d56454c37591e524f6080c33f867b16c206ac98c81e10016005c2d7824922ed16be101831b22a6118c22791e70b5e4c040798497026e05840b6532f84024ca6006801d01d94c1e005801701d94b0e33f81aa9e5f1aac3758f2f04064cd478051778326195c13b515590da15244284fa9828212a27c4c12b00f13dde28e81989eb321a47ac88530802213a7acc40707f62172434c86b10a20fc44344f2f84063ffa780c2c51ee135b60b1815a96c3080c18c4a49882213424acc16923a523f629081968b5f080c8f392c28407479c1678959152a16bc11c820312b216bc16791e71eb223f4524829b118523f67ac8b61040625642d7932f062e4794167931522a619fc33d84550d561bac8f384bf1ada0a1c47e93351e5e3ea405184af207a3c04008809c9e5f19fc33d84631e5e05fc93d8161027e352c780c0a3013a004c01f90491dc135b66b68d710a863d5a6b6c20704123c049838fd691fb35b447e4f5996c225642d7932f062e4794167931522a61154231844f0d561bac8f384bf02c63e247ac8fa9266a352a7acc96905d235c26b6c29b05d2226247ec2e91321080e4ac85af265e479416793150d561bac8f38d6d04060c5c47e4d6d949208e47e282e912d2059c0b18f588407256499791e5059e4c548a9867b0d561bac8f382031ada3ddc0b19335058a03bc8aa8e0d01be23b27bbc6ab0dd60b3c6b691e5262a080c4ac85af23ce0ba44d04d6da2ee3d7c2a18d7692b316bc9978317059e) (ReplayFast.packedGroup 6 0x1daaa76d0550dd153ae51a85a30bda1adca0354e9814634aaa73c113051d208e41194e5821219e49e754e3852e0c1a5abcbad17c62d5c2b691c4a9c34434a4845698ad2157c89154df883a15b42dc861ea4b302ac94282db0dda172492c44898032007c058404d8912013294dc477253546268c59188a27311e489c526f87f249ba4cfc24b133d0d962358364a5731a0495c54dd87ce419aa44d489077d180e2e48602a9b7172436f54d984d2535e3158660a453113491450ed8d5243b2a6ac0ab15a951b604a946ca9a7078c11954d187ee132aa67c56d0d2953362908660a99719dc34d54c980860672a63c0671441531619583270789530e35086bca983019c50f430d853e0c323b1c7630c9152fe0309182a97b0d341ef412380ca0a9409154bb8a3e0ef2a5cc5630d290a36239828ca5b710bc96d52d9a5b209d2a5bc409081a2db2809c3c507820e342154f6fa0263dbc1048f9ea69704249a554b58b7210741de50c1a18201f29efc18327bd51a61c6946907c552ce35294b18b4a1af2a57c5a5202952b610c821f13c94b7e2b88374a4b70e3496f516d897a45b237ac0ab24b50e1e1c386f4a957417c2ba54a98e621d2aa53c0ab24b1506610e94188c0b087430254a58b4a0874304440f871a103c94b52d38d020bcc3764413871a104c96954a3871a1d82153c2a71d5d450e22b810722855286890910aa4cf113c933549f8d5643f29dbc011004603aa4fbd3b70dd10ace4fb88a5056623824fbc2b5057a27daa4ec20b1cf950ae873942b209a1b3a943c045250d086e10d830aa937148c19e47438e861c4aa4cc0430329525e15782b90576228214ac18302fe0a52a4ad0df089e454aa49c1bf26915246355918ca91f12543744ed58bce3b52a46d03f16650d861a083e706c1522e01e80eca913146c2df54878b521af29dac3832769521627685bea907014401354578c7a515aa40c46d0cd318f4334547f959e491c563547d9d5e0a8c554527da4fa0efa3b1c73d0ec551ee17f8ec0a8f302ac56b547784ca4d2aa3aced71da21a247575473844a0c2aa38c4ab083e134aa37c5a50d8151b602b80b0a8d741f42ed8419092612541ee845f0dcd0f3e1f383cea8d3114c25454678822134aa32c0d90875518e2558fcea8c30fe42058916a8bf246c1f9892ea8bb0c0c1698ebca4c702ac1c19262a8b7037c464545985460abc15d88dea8af0cbca2943d187060f42a2ac22515b54fae08082e9276a052c1c093eaa8a711dc21b54518d56513e17c86e8a89b01dc83446578cae193c27f544b8156234a8d2c3fd234951262d38d2aa88f11f420a84d0a88b0894187544387da419aa20c0ab0acd50fe030943a87a30fb41e8543d8c8618f4593543b88fa0d2420a8376a873086452054378a3614441ba5435844a2b92a19c4052863169c1d1507d8bb6106452f907d09a150be88586e6a85b1a04373468d840e3c72334c66905461a32a15c5110ae94ece13f851927651aee31e86ba8cb7138c32d468589e213ec3428f50a05b13ec27b832b205950a627484f10ae94e96278832909ee0cac9d25427a6a604e2a12c1e727f5508e02880b08cfb0a4c145867d048d508630686e6a83f0204661541d856a0aa457c541b8086066aa0cc5a70c110b360bc817b0599026e04d8276a82f022c058541581a2091aa09c1a90356016c2a054118b4e503e10e8d66a58b139c962540d813212a2a05c44f08a20a422a5c5ed0a96197a8fbc36b23ed50261548afaa80f170c7695405889e114414754038c521ad21a5c34b00e20dea766c05100f132fe65f93711d9950061978920a3f30bcc8fc53ff997e3aaa9fec4e509ea19629fdc521181532fe6f8811b197d04361458293021a091a9f1c1f127c607da715c24d1c554fe634086ec8897112c25443e987d2131a9fbc2ed15c14fd635586d4a49f493c0fb53f3a48a2efa9f8c06716894fbe32188eea49f493c03d522b80c248aa9f6c5a90745495e1bd925706f14fae05483e2a7d3014c03e53e787c20f8c1a4842ca7cb16a436053e380a606c29f0c3fb098d4c3e272930ea7bf05f413a53dd832609fa9edc00b001a02c287ac47d082a43d23afc75f043227929ecc219061d4f5e24586bc8acf0b7c09d455d8aba159c89153d58c7a190c5834fbd840213940ce4f51865210bc23246058b4e1812774cee91ea208341038f7a9ea33ef41058f50a7a735a421a8d04a7a3112422b8134a51b113c9464d019a2234041068d04a79f060c0bf8290a79b1154218824705213fc67fe8e39086a3fc29e1c2df2785428e1be83770a2a428a9e5c27f04ea18ac12453c98f5e1ec401347cb8f961f34013524382ba057c24b9242a78f11f420a84d2a78b168c2d4896687d7172c1f58604a7870b7417089a2a69b05fc9a648b981f622e27c4c46b248d2e9e2008ba687e30fd41f84f6b806e3e220e4c1c91ed53e1612e8f849f3b081c7ce438b864a0e2a9d8c4bf27611fbe16787eea7831a8487d4a49895629226b6c1051ad94cce01c9332a77f02540fe53bd88fe469a925c11124951d8625f8760831705d40c5495989022562920c1672481478613991e0a77712b490253b982123b623bdc77b21d54ede33f867b2246442c37553b589724aa29d9c27f04ea18ac32c53b1885e0ca4243867508c91fbe32986d08fdb1fb43f788610b4e)) (q (ReplayFast.packedGroup 6 0x19d48cb55738d5a4882ab8c411077d55be2b9837caadb11fc0b384d8aad7059c8e95569896e542e354848c888b0b9c0a3844523f953ae098928d06e63e6a828d0512359498e03981368b2b0fb493143978b2a0e5aa6bc5150d250df6241837ca96f0f642f3519d820a4672a0dc5212835523e33a948f20f152160c1817f05151d5e28194b689bb1c2c1bf908709ba1d5aa38c1a3209e154211dc251047550f631e90daa7ab0fec265538b8cf2121c8e286970a26535a2acc0770ab121369d8884ca0a34a3406c8f889e6f190c9a34dc781321644828418f9e16371c7af8f37031e3faa7eec24d1fb94df600c801f016941fe7ce907ea5f70cbc4c352378862091a8d0c1ed0261450e0828158a277040417480ab029528563af8a31042a087450a50c19f3a264283fc63d13253e76321864713bd25c616f82dd12e13e4625f938a9b87041c83f4a2b8c8e28aa67ec4e3290928e69fe920a86d34f545ca8647160901561b4805506a128cea1e8bef0c8e2c924abc109020a0be2459c3b50b85040e0819142824328e409088b3146e05a4240895709a212ac2568a3292af28dc0b481650902255c7c880b726fa370c4ae80a319f9370e5188a3b046208946e14f91883210447c84f4d85ce0c22090ca391e9a28f423f812101f628bc51ac679150e1a5a519c0a305aa3622090cf9d14623d3451e847f21821344255846f01be28d4090811f1f1210e415b806114660cb489d89e4a1833e748608a3322f3019c23c914781be047a860ca37099a456420d8f909f3b045c7ce8a369e9b045c51b8f4d1f3b0c0c0314f4d94623d347ce8a41218228bc8c992faa1830aec8a34f9da2c228c27a6ca3105763d327c8ca3b146208c411291a09e9b45e44ab4a379e9a22cc99190f1095628cc23c950b1476135426b847f07ca10440338a3d22e228da7b6c32f28853d367a6848123a651c451a952b246e0f9420c8a3324a228da7a6ca3b1f9e12ac25694eb147d3c668f48109221200dc33c8481097641e49418f9109224302778c599266a1b9a522c5790aee19e45224ee59dca3db47ce8f4c9dcb3bc478c82091dc9559e7f48f1d036e3cf2ab2c6132a71558e04e9561814612bc81e555f85e20922aaed0190d124042aadc311062a3af28a7c3b501453f9e718914f1fcd55660f49132aaaf0c5475154ed85e61a04a7690dc86cb0ffc1978364aaab3e6c2898faaaaa71104879555187f2529aaa7c4870cea041426081651f9e124424a849708ca49c484c8158aa9b0594a95554b890e4aea392c6112a710b060ab80b684770b04392823aaa9319e4147554782120a3aa33c4ab28cd551687191e9006e03caaa1c2f502c604146b6815f224a113c0494b0b9616057aaa0c487021219e425d82bf02d24ee4a8b952b1f3647a4861849106ce144c29b829103ca15e2a9fc0f3026d54f68fc84952a2d1f9e16787e6aa6f1a9416354f39fde0c447cb47e7890e1f9a8cec165090254dca79405982ca120408884bb0d020bdc925919d29e6436425084d308ca0f5c02c553b80ba06b2a9cd0e50d6249c2a9bc09302b543568f490e30212121c33a86ab234e49c48e2864b0ca2430c29984ff0522079486a45358da61a5434b8535233d52ee80a8f1d04163dc23f8c41f0b7212b436a86d10fe2128ca5d553588ae112409b55338b6e13fa854d0a90ead54c633a86ecaa5f145419e53198b0a4c62a96c39f06b20cc2a95c48109b154a612982571cc542ee75882c51cf9063685d818caa4f02747e8c08d02b13c6e00a800d00f93bfe7e88e011e36095c77f4fd19fa238a412a8e3e9fa3097c1298fd0aa4b00540068078831f142c0c7870306fe16143ab423b8c4e08eaa91c50503193a961428ea48e331c4c38c81a3000a07ea990d3211ade0ddaa90cebd1d820c4474a551f894e0582a8ec2a1228d29c61508a70a2a311e48a8541f80ce507aa8dc0d921dd1ca617a805e87171ca41c5551782d23f3a950c135254204c2717ce2f04b2094c7e54e2f9c7209347174ea19bee094c7505257aa2e495c216551999ce0d6c8035517890611fc216551587260f8aa89c017003a02d272fd27b0a7e02dc98d85e70bca435c27291228397072c72f4ea58e161b5c98a84df04753a5e7528e7b058a3a5a900c163020a19d48924b0b890e024e09c813500a200dc049465f886603ca2a7c6cd2401152e2a5865f0a9e2c2a7dccfb90d123f02315c62b0485506e139941aaa231404295835d0bf6154aa87c5030e8e543619887310e193a3e028807b1a73003405a44439d1e34e21b1c44108860d8a08cc479088604641b1550b94aa4c8a79ac23905323cd2a84c2e70615541e23984c6aa0b0bc418d54b98cee19cc27f90e12971540e2ed9272869f0f741f0834f0161540613094f1048e00747de407f80a6077403f4e5f9cb239740ea8e5e9bff37fc12b8f0e9d1f360c1068d6083973a3c0e581c71d513a3e74781cf1d154ab62a092aca2371aac88d45998b3207faa7fc4b525255006a00892ca9fb394c7fe82591e5953ee06780eaa9f310c433054f785f653ca87ac57300ee43d2377c6810ddd53d61fb94a6a9e704140b2815ea9e3003c006820109ea091aa5bc35b06612daea5b8b6b08162e2a96cc675250509e696c8278a9df014c0f081aca46f43c451a8a3f25c228ec2e1923680eb058c084855900ea) (ReplayFast.packedGroup 6 0x377c14881c3050a2822198c70b036632c4295828503410126ac680491cc9075e9468f9a809300a41ad80070412167c02486fd086a3a4c9998cc0809300a41ad83531d7a001c104826f086a3a4c6608d2d03ce00e4aca40299d7a001c104958d0052012472c8d1d007e4274abe826d01973a4c21a8de2809300a475e8d1b0092032c0ca9333032e002c64884e3035a00c468c40cb84da09bc67f80a1886a34b2024c17d007e42749fd819904da13a42a3822b062251d434a929f01462b14024810f20be0216a6a897c809336d421a8da68063071423040299d7a1424003958d03660124014802f00620214658852b0142345c6ee958b013a4a7c00e8dad210e1c4c39f85550d1203cc1388e6281430214658852b036614240f3957d19721b5c66090870d12560a042c1b30a12082472c8cb52afa07743998e931cd23a2c344852b2b06421a024cebd000e0824ac680a109be14ac0248e591a3a39a401f81dd2afa3a2c65a8e9303ae092c12e82511bc602147444049814214ac26f8ebd2b1a32c402481db1cda346401f957d1cea075c125825d04a2377c735808581a203ca024d58d000e082475e80a10c9214ac6588049010a137c0d9850902f2345cac580cb2b220cc2065c3230e5e1cdc3788701019601b408b811b1bba00f4075824b04e2075c73146498ece399429581db1a3219246d747678a56137c72c8d1d1b661ccc734817d007e022c02b86d72afa3a2c74981d70496097412892c71bc63a2427480d1004d02860d98ebd0a12001c104958d193a028472c8d1d0e6600fc36b957d1d163a4c34484350aaa378c3a5826d2b09028664e876703663af42848d1b03b632cc68c8daf0aaa00fc045874b01421cc4ac94d1bab1a399264ec1b3193a3af42848007041256348438d1b0e961cc419883991b6239540ed80a31a2d39560518d189b63001c1048e949a3706cc28485551a36396468e803f2afa3a2c3448e929a373994659c1db1cda3464344803f2afa39d2658ccb31962076c6574cb383c2079c72a4c9d8a121c34ac487128ecf06cc23080070412563436b873303ce345c6d68765806a4a7a399ce591a3a36cc01c929e8daf32bc6488c9d0c9300fc94f44618a560d6c01785092a1e1d1c2d3908283af1a24284802f03b2075c19885a90b4e19243b2855683af1ccc39a87670ea219242d28556800f39ec0038e7f03ae563472b859f0dae346c7428e7d2b0206540cb80430072145c6f08cb308c23a0412e81d90236228268dc6fd0a4256040cc803f1a451b5e73e81b3000e39fc28481d706a6563472b859f2b021b5c37e95592666076c7428e811966399c344852b0aaa10d468d874b1bc200fcac246d7ab1a395c0038e7f03ae0d4cac081b30b3e39dcabd803f2afa3a1496385171d0217f434485570e961cc421a8de12b0e32cc03b80ee800f075c1a9958d1cae148c023908f033a06cc1258e7b1b6232cc9b8915503ba3a0473b8e670a0217f429585531cfa1d24abe82610e161b5c7428e790c4e001a6d8ce7b2b1a395c0238db11d0a55f473e4db1ab1a395c0238523211e06cc0eb83530b3e36c473381db03be39dc740957b0bfa1a2473e85570e461d446f086ff0056046cac74db1ab1a395c0238523033a092c84781b303ae0d4c0258db11bc200ac08d806d0df63a9473c82611cf93a960668ea49b63563472b85231b61075eac68e5703ae1c5473f4db18e4639f20ebc1d72b1a395ca4d81e91d02076c733852b1b6214040d9859f1cfa32cc1ad8e7b2b021bf4742959b0d12010c2aa8d1b0e9656163989586ab0309b4ac0549b83ae563472b908f1cfe526c74085172ab24dd40cc8d230086560613795851bc1526eac68e572936010c0ca826d1cf9526e6d88cb32b1a395c8478e7f06b63784a4d8d232b0223f4742959b9bc232cc73d813102360974471558184de5612a4dd08f1cfe4fecac241d79b6232ccac68e570b3e39dcabd803f1cfa526c9ba908f032a3a0473f826d06b6075c6f08e7b0262046c453549bab1a395c2cf957b007e39dc73e957d1d0a36c465981b329361c8c13685170a463a0473f835b0bfa561c39a87512b02155aac3c02f0eae0e64079801d206d526eac68e570b3e55ec01f8de12b0e526c73f5587ab1a395c2cf957b007e39f4abe95849b63563472b859f00724dc474085012b3639dcabd85fd1cfa55f47429587036607747338e7b0a561a242a887490e1646bc6d85587807255f4742908f032a561c73f559bab1a395c01c933322aa079c29085231d0a39fcaca8d232b0f09b4ac3559980f6565e00a809cab2b3c6c04e559387320cc2953c6c50d964a9aa38c04f28e156461cc80a2ab1f01b40248db1a53e36c2ac6c20b1d0d562e72e820b1cf51bf647e91e10a42476c9638029008e00e40d98cff2af634ac6938c912ab2076c2848d291a3234841ad852b0096046c03686fd0e025626398873f0662169c2a9549d886a3b1275cd49d1d71561e21a8de0a2ab00e48aa5585886a3a12ac1d04f0aa942ee85d8e98ab031a2473d557f9a36081c68b557d84de476aabdcd1d1a56082468d52e5843e0c3294bc47d082a4b9494b52bb890619e495d5579a18e1a52abbc2df010555d603383f3018542c633c8487238a42c434b42ef8d020a4a0a5c5a90749040608082ef02950f4e1a083f307a54fb61c193eca32f)))) (q (q (q (ReplayFast.packedGroup 6 0x234492888d283f307e4562924d153907e606f9247153e07e4566420f8396059c52a92e105ea083c2ce85af158a48cc56645af88f6455c06f947e8b3b237446c943d11b5083e0e5816714aa4b8417882f5098241e423f92070922125c20c8cb70fce18d444f9413041e16742a3861d063e16bc4f98265146e028c4f68215192527ce4f9846f06ca46a454649f395a22a7c8e18a8e8b5f233c1b288d08b3b072c0b392e120f2125c23f9207083232dc44f820f09220bc426094130fce1d5c24a849314aa1a6c231867302b2544c9be955f13da16bc18886150c3628dc05193bf0b3a01bc47e85210332004c88a45af863e16bc13794cc93db415c4f5489f88fe1d5c0b39079092e0bc4690856f045207d423181b100ae05623f3c1cb02ce41e424b92e108fe481c20c8cb724fe0a9e661820f841e227c03389ec841f019403488ce83970bc417a82db0396058c1078aa315c223549098add01f6037c237843b0c6a49fc09189ee841f072c0ab831506263e846ea80bf0995072e0e582f5041e2b84aad8add232a2a44a1e914d15bd083e17882f50fce0b6c1538aeb13e60b3c8a68211147a348c0518c330b72001c75c820e854f484c55592e915da453411482a713e927ce574916b154d1f9e16d87e69033452454a47e78fce20624f4c29d1fd12066575919515311f9e35487e724222a9a3f3d14923862a521b8caa31bda2b820fcc2a91d5d072e5608ebd05e20bd40e5938923b2232c8ba88dc83970bc417a82db03f2072c07782cf04e22aa446d869524fe03ec2b689f306e22b1a0e5c2db05ea0bc40fc8105090e04e401b81cb1556206440d8aed0fce447454c80f30472007404e8d1e839704142438139006e0b6c17a82f103f20c4435491cd058e072c1678271299e2b1a0e5c9e904722a7403b856d032a072c4f549e9951a01dc2b689e9032a072a0fcc6a5059207e46648a2f22ea2902664c0070d792b0617882f505b62a8c570955b0d5219bc71a831f02420b3c56f86df0b9233242b7856d26e62b044f788d5042a04142439109027203a41368f1b013a35146af81b71a6538d61788aa315220bd48e18ae099931a546648620958303ec2b7856d13de2b04152806b22f937be5758ae121d62bb26f6d1c31521378e2038e349bbf071c7994db58d2a19cc33047a583de1e940fb4db38d5650aa6d8c47f23951d8e32795728a1b444c669850d0ec536be16795049b5b19e46904da7801a0672694d5530991348623f92809a370c0c0b54d198b46530a3afc2350ebe3472660c0ef1bed32f620c84d89977028c6934733a20a04140ac9109027201443999354996f0204747856f24f20562080c0ab02010df623f84210ada43fc34a845f06f932d623c913699670bdc9fc4cb1867248340984caf8956545a28fc4c302410df61ba837d0a3e4b72653c45f0ce6487a64ed0a125590d7e235832f07ce0d041af4299853208e479a8efd036a3e02648d51302b11f8e4f2801b0fc61f849b58403065e3c8a504c29103ca4d422dac4af0b691df608490c305211d9e08494268eaf19dc2ad869a8e9f09bc47e473788c6411c03b869d20d11cce114928324fe15bc33b91e127c50dc615283708e5f1ab485592c48e5713bc3418713848e0a3a380c02f0ead1bf617993f90bae4ae237dc01b004a04547a846f185e60a4a36bc0fb05424542324c675090615a434d45ab8cea54c43be86e88aaf19d4a9c8f9a8673011419c455581f6048a0d4c15f02ba118c25392f8821f06ac9b081a909e2002c08744df804200940a092da88c301a41b24331a86e188a0d2d07d0bb605e624a9270819b144430585be8143162c307920a80db162c30785c0808f0ecc8fb402b89521aac8384007ab1a001c73240298a56070ca38400780523b140bc80070412563474a80470a460674130908f036655f4391915503d2076c01580a1019632446908d291a5a33fc68f806d1a3102867638ea71d363b246788ded1ce201b614286890236033411d402ba11e076c0f4852322aa011c0ce8261049606ccabe87230b0a02846f78ecf1d3a32f47548e73023600ac06685071d4a012c14287550df608ec036840b07fe18f42d540a1a11e076c2919155008e0674130824b036655f439182090bf602846588cb31bbe39d47358e6d06ba155c08d80cd0e9e08ec395828306160b0a050c5fb0a0206cc29580a11972330465b8689066249d2050c0a12a2105e601480070412348c7598e8d1d46148c8479155258e06cc0f481db19763adc737852b0096032c75a835d2a221d243a8870b0dfe06941428e9904ce37a4083c11b005601b2065c3b301450126295804881431d2438587468093154c82790868053563473280291d7a0284694803f009209b40834049807e55f40248ece81433af400382090b3e145c39180cb2af633fcaac826f0141032e28b8723007e4dd4abe81e90195012621a8dee80533af42848323000e1614104958d00520d4c1ad804902f211846168c2f1cb2345c657803d013a4a7c00e8f1b1b5a06cc658804f0a56068c386873909be09c495382d689bf398c31380f304c6396a230c04304da11840838d1c88c309b402193331922041e7a4809c809300a41ad83531d7a001c104958d009237746538de719fe378c0f3803926665094040807d254209846fa928d00a6041c2438de50d12) (ReplayFast.packedGroup 6 0x534440347758056202214cc7d9002613a440f819b05311d9e243867921c61d9c3be913e8db7129c367402b829a201c01586db0eea1ee4082884d0d5220eca7f883e90771dd43dc882582ca518a3bac4bb271a44ec41246db8056201c0098021003605a4a8b84970956048c36d87c1013e02cc33546db900e00ac0b49517092e048c1c184ab12b212d400980250042006c04f80b3107619ae0558cf88247008400d8105016a0562015c8070cd60534091802b0db60e0c1cc8013004a03b425d84b500421dd40b3809f01be0fb468784cd091a1a7c26f47758056201c335838308fe12d400980250042006c8e9877510774aa43e54775900e05343358123005611fc8e992411cb253fa36dc47f0eea4904ab58cc91cb21e8c36d878680570534335812300561e4c3ba8167275500ae403866b029a048c009802501da12ec195842f004213c400d883b09560c8482d907900f6059c0a084df0f8e1ef406f8e550d56019c01587d10b9632aa41dc01300421f0404f81670fab037c67f412388fe1ee43c58cc9104a11bc07d80df064e46dc31a8cb5023e048c41d806123061f52335c8070b2a19aa652c0df1c9d216e91988588cd7050c0a688070026008400d866b015602cc6528e550f16416c03d885a9cab0c84255847f097610bc0128021028240b433a86fb26364b4a335c66b100d329691c87928cd748e4335485b9076019c652466b895a050c25d84df0d561da43d1438981ee051a0a6c14d1caa0b7c9428806829b41040a6880709820e24a398e571c0e4e34335886b10ee20ac35494ff10b639ac9e088749cd74e749c9466b9c0e05948758e5909824e3433594ff28c643ec414466b864e004c010887d064219ac04f8f431a4d396635486a51109395e3cc879b064219ac6f6c7931eda1e3a1c4c2e105ba0e2433a8e070f3237b43c34e55a0820534181880700260cac2178025004213c400d87c50eea12ec9c693c905ba39543e38e57095a050426f802b0d5639643e84e57900e410472b4e5985fa172c8104e578036008400980250f961f1472a87c709ee13ec977910f1cd618d49de86b49cab0c8433587c11eda1ef2166c2e1059938a631a91ac9c0f04149d84df3847238a26f7ce5715491dc633a8e551a3d1b76a8e88268cd7108453545cd895a11fc8dd414d9cb20534403432188fe2572166c6a90b961b720a6d5770ee20534343832108de037c53891d907121aa4166438990ee20dc0888dee859b12d4246838908de0b8436e82cd22e60c242e6866b0a191dc60a6868706421dc43e886a905c211bc8db956907120b1c36e83090c4e1734286c2ad0a1905360098117004a03b4352846f09f613dc35b86b5096a037c246838314e2476435e859f1cd637cc0a688771c0e0b8436e8c93079a120caba8850829b1a946f984c10d6e0c9c195842f08fe324c414883709560ef417086dd205a107c2e4814c9be7199433c883705c245ca0a6c47f1a3e324c0a68aa5106e172c6f94e6b8f821f149ab84ab09bd39a69de8e678c6a443a72cd2f508de13244044e57854245fa72ad1e702aa43aa71ac23905ba3f12703d1d9105537be33c8d1e9bdb11fc6494d4da482351635584de9a7337f4703824f04a63c3a68fc4bb08fe3d42664c679192532de30985e4992713040888f5097c703648714ac388d62972560c49f0936119251bcd63040e3542517cf0b1f1a081c1068d771ebe43447f549f393ba02ac5f149ed89561342462c4ad09a1227e021826d03291fbe23f86928fcf1484a6c46f784c23ef21b8c319063e055ca1141cb85e20bd40e5837102ce058c37b8aa322ea2b8237bd1d91486235a1b8c3710b5e0bc417a82db0dee072c17a87e714862b9a3f3c2f10396290c399d17515491ae61b885af05e20bd435c8a4305b61bde55186f715c11ae62d782f503960bc456d86b915490dc62d781cb05e20bd41b88adb154a2b9c406881115ca1ae457191c315260b3c8a687ef0ca61a54399930b15951cce2d9822f0e5e49b235cd14915cd0dc652185af05e20bd4aad8adf229a0dc22d7c2f505b61ccc2d7847d23a61ae49098aec8d731ccc0e582f50d7250f457346b98d4a227c39982f50fce2b4431e85a30d711f9ea1e87328b5f1ccc2d782f505b61f9a44fc7330b5e0bd416d90f10fcf484c56447338b5e1ccc25590f120f22b12399c2f5039616bc3f382f105b6227c399866f118a27b45628ae908fa55aa4f6c6a921d6481c563841515ae172c36f48c595c643ac572489f85ea072c2d787e70d5212dc44f8ac315c62b2c903841525262b4a44fc2f50b5e1f9c17882db25de1bdc54f47e789862b245758def15a2481c352841529fe2b622d7c2f50b5e1f9c575907909562b4491989fb11ba18d482847e785ea16bc3f38ad128ae2bb44ac923311b91f9e17a85af09561f9ca8b88dc8fcf0bc417a85af118a2aaa399caa921d62a9a2d7c1cb05e20b6c8ba8aa50b5e2aa48ff8aa720f212ac9778a9e8b5f43ac9098aa686c303cc107c00b1a7107e60288f1b0169072e0e5816714aa4b8417a82db03f20414aa695171db225642408419092e036409c80610e66083c1b0459d9abe34dc1038d4c86c32b4456691ff159d083e1078f89158e50f4564420f958a2b54235832f06c107e60e5816714aa4b84178820f21d655ac2568a5f08ce135c1f281f9119e)) (q (ReplayFast.packedGroup 6 0xfd4101475389f613a4347802b0f1e1964a1487a70ea64eb443a47a7900e1e3c34786dd07ea132a36ec8530f4e21aa347c02b0f1e50a440088070fa61f8c3f286dd0fc6204ca1484fb09d219643478edd275a1e7a347c68f0a92455c42b468f85761a3a36ec7e3102612eca1484ad0d56137c86b86dc8fd30c9c76e90351c9610d481346dd8dba3b743c382a31fed1b7615d86dd0a923fda3f2c4fb085e0ca4274848106023e4432c87e5110220b416e92ef10be12ac10292850f911f96194842f09023e4418087e510ae520441347e58a924eb418088168fc710bc194885310f211dc3f1848106023e4443d866915491f8e3cd80df0fad1f863f095770f351f86217832909023e448218aa48fa71e3c408802b1026200440387d322c21f6ea2087d08fa720043c7802b28521f4c8b088590a920b5480847d3a2c200aca148013003621642a491990f4601ec0338cf28d0b0414342478f900e1f4c3c78f6d029a20123ebc2bb00ce04723c7c7d31002201c3c7885905c20c2c10c87e08f1f12d40a6884f070616543de92a910ae46643c791930db91f4e401880710121e9e1f782028f4b3dc47d0820920291dd68c9887480f301e41bb4301897e12b4355919909bd06be04e83be831f0c9c194847d08424b7a0a6c01306560084255905b083e027493e411585ee435c088951e8057053440081af0056063c18087750f4a04543d386750026006c03d880707ee13dc27887d303624e7c21585e50dda40341898eca8fa719d427d802505e64b4c147931b048e4b5c132927e8f4f19d4278801b035a1bc43e990c90ff504560c7801300361e9403d8301100e1dd41fb867509e213a422881150d361e9c3ed85790c2233c403380650fad1f6e0c783010cea0454228869b09ee13c43ed47a7900e0fdc27b84f10f4e1f6e2b785e48f4f1e3c009801b00f613c427485790ef2184425847a5860219d425f818f09063d443d28115804a006c96986ed05ea04523d2c3010cea43fc98d43018efa0c02258c06919e10c06015880706021e94015818f0f4e12c4664882a8f4f1e6400980250042006c24180ed00f6214406f8067013a323a258c02b031e1e64258814d1086201c180801309ee13ec012802105020bac12481cb0f4e080404e87e91a4a35dc6b88317054a0a143f287d91a8e09bc0ef86948f4f0a04278801b1f9a3f8c14281b11e751e9601588070ed21f12258c02509f6091c403802b031e0c0400984e90efa1e6440f846f01c203c48e1843b105618d433c8299231e1a548ee819a8603534443b42999a7237f412882551bfd06be3c0818f90d2063c0e5884c831f20ec0c781af24ba20ea0d7d1750fa1063e9d3818f004a13ec41d8281049200ac193801309ee008427884e90036080404e81af270a49cc355819d03624c6c87e92d90ada184c3088299244e1f8a0d7c0130042027427b8201274e063c0158807035e0c042e484b100de1fa4a7a87a6896319d400984f709e213a40cc92830bc90c069d38013004202740d784f70402063c00d80b3004a13ec41d8281049200ac2789271092a06c4a6287a50026008404e86750dda0b6c9d880f709d24b640cc806f028e1e9a0d7c327065613dc27485bf0b8a185c0668179077d063e01080250282006c059886909f620ec14082490056004c27b84f109d206bc18093a7013a063c25882db0fb606c416b82710fe64e842f284950b7e0c9c19583c50f491fce24392d90ada4a823d2c80708521fb43d287f3050a3f7a3f9cdc91ff20f2c7f947a59e8e3d141e58dba8963063c1808869274e13dc27884b0831f004c0d7957d0042027418093b110d24e9c00d80b3107613dc1898317025254c402f80cd05ae092c27b80210402009427d82810492006c3d2818f05d21eaa258d531196e0c72180c1af005621a441d82810fe60c0427d84f7004200940a08c870fb61ad4193801309d2006c18e809d05ae09c4884928d026211747cd81ed00fa4b6c2b694eb096216fc1e047f3990e0c4c18b801309ee0084100809d2afa1f943f487f3220e1e9a3f2ca371a751f6e009832b085e009432986cb0d8a03cc254845d22120c4c64041af90d2009427d883b050209240158807002613a47d58c87231e06bc167819d01e644241898f211c5e32aa0d7cfab10760a041808869231e1a5424381af062e04e460c81ed045d17ae6678820835f3eac01080250d2a20ec643801b016613ec1408249100e004c27b84f10402027416b824b0fca15bc2b6807d0bd6063c30b81af19ae35da0d7cfd91b8a0f2c7ea418f850213c400d81af002613a40cc818f0fb6335c770418f99b628bc0c7802d1e15335e00984e903320a04278801b035e0a143ed8a371db51f9601084f7040220ec643801b004a13ec140824909e213a42f085bf0fca06c466b8f3f050a3fb266bccd7100d1f9627b84f10bc23f647c18f571fae08243f24caba9a2207a643c2e905d61f4260cc4870026006c2b7856d00fa04e2434c14d100e00aca6888429077121c015880709ee10bc194802109e2006c41d8cab1f224e3433c8cc9250602cc2f58c87085630641fb8868990f01dc2b993a29833321c60c8ccf26bd32ae40394d110552136010801b02c6041405a815e9077121c01588070efa20ac664883b0f8a0b6c942483b89ee13ec27884e9021219e49a682928efb) (ReplayFast.packedGroup 6 0x15d440145bd80560c9c195802120ba50ec0a994228aeb20441c488170b4613a427b83990b7a0c9c81443898dba21342ba86750ee2479c68f87ab05b60e222bac84d102213c427488130ff6231423e85748ff7204c4268811005613c427484150aeb200c2ba8549065e0c9c81347818dba2134408802b064e004c00d87fb21d612b49c08813278e36cc3c088030a920cbc03d806719d91fee3fd88439026204440b85a309d213dc1cc85bd109a00ac009802109e2210c20a809f100615d42a48d9c8ff7204440b85a309d213dc1cc85bd109a00ac19380130042481c20a809f10060cbc6ca46dd80562134194832b09ee13c42f183dd082a200c00d80130dba1e0403d8067005610440098021013e326236ec84d00560ca419584f709e2178c1ee8411003600843fd80b10026059436e40c5843a0312426c80914862042421c81100560ca419583dd09d2333440280130042027c2028d98900320041128810907718549824831805e543a416c17f1cbd1c9e23c872683530bd40d442ef82120bba415c46f19a520a63408ef0904f39aca7048218a1254b240fc6752aa91f4e21987d2903b082498c45af82ce16ba37bc8070ded1fbe33a87ee819b162c066407f807201fa403c26129e11fee9d2802a8fe73bd4015404d864a01323f4c02b23111f961fc86f48fc34af496947db897a51a2302c4050c091f6620294188fab5184a2f47d388ae4f323e6c4af29690acea4b82b28f971f2c1798a89240225bc16d91ee8f9719d4aaa93a70fee1fd42d547c78cee14e47cd47c5871a417c25785b90b6a0f0c19a929e8f830b3c54c47a781be23c23cec03520e91e6e285903881ab099406a908a8efb083468b47759f5a3f02215c427275210aa3afc4af05ad1d4e18885ea8d734c9c49b840512491a3e0cb819509ca29822f5d3bf0bd51a166848d1304a2341a335c50b1e5d19a61f693ec8bd7057409f81fc8bc3044433e45599d7e3a7c1628e8287eb121c0b19264859b12b426b88c5090205aa0d7c44f23e5063e21a8d14829b0cbc40140b38ade291a03cd353052500ae0158813100e02cc03c847307ea131a03cc079102102ce4048079031e00ac27d84e9016605344ac81af0cd1053603c80b3031e201c00984f7004a13c43cd915710f619ac07685e110fa037c9228e51237a1f1c2f581671b5e1ae455282eb1c8902ce03c802b002613ec01284e90ab203b405986b70cb20534977879320b650a43f4414da2ae02ce00980250ab203b403c818f029a1e7c06f88070042006c16692410f9a02cc0558daa859b201c27b84f10bc222142e58e50829b004c012855901da01e40c7802b100e13dc278866b0bc20534342847d20b655ac3c982cd0f811a16a14868501be1e8c76e87a68d0b392c72885490b9621620a6c66b0602053442d87a28cd712b425d8d4c829b12b425d847d2ad6137c0a686ab24721e8a2acc18f0ab2256427b84fb09e213a49bc455989f600ac274818f12b2196431e85588cd319642acc1691dad0c06354922c829b35143e8407980f2202440383f72a0d048e17a8d6c80f3063c009802100f205a452a92e1013e05340c79517092e05a4a95880707ca008400d8123016619ac92887bc829b063c4ac884f10c211dc31e9465031e13ec01584e912b219640b48481002600949dc8249232a207413d8131254207aca3a4079900e01e40a68ded00260534010809f0602063c2ac81670f551566009802501da1f52180c807029a48e42ca8792859b491443341af8c7a21ea0c7c2cd0d1e20040158807035e53441808559031e20ac3cc82a305ba41148d987d8831f0c0400980250042006c210915f031e0534aa692e910c216543e5418f89f613a48af8659031e0c9c0098025210a03b47f84559857645fc8ab80fb1062457c41543018602473c2ac80790f3255dc8ab87750f8901e619380130652006c03c4559864e004c194801b00f2458443b407988fa063c2108078860310bc19484851f2245848e7887722be4ba444241af859a1a3c400802b100e1df40d7886b044a1f8c8d5879910ee12149ca87c9105506be217832908fa06bc18085590f363e448b0887c8ab355dc8b087c710fa1a046494301954a458443e87e10f8e0c043cd80fb1bdd0c06180816510f643c435294ff10b906be23e8225035e1f8c2ac86850cd24bbc18582dd106119a623688610cd220a2342c22523561d4c977879d272a1e4a2acc225235611f434285590f46437c35590d702d515660098021044a06bc04f91ab060204243ed81650ab21d7a342c225235612ec3e983010d0a1f6a3f1c2bb28891f4e3c387c985ba0c2a0d7c32700260cac01084ab083606ba3cec87720b62b423a9c42f065222143cf84851f210b360158807059a534443642cd8056201c400868f059a1d4c3ce478f8d4a53fa3a9c75302ca51043e447538026008487886dd813e34ba166c68f08fa00ac403880108de1b748af887901be55dc3e48a71105a324c34082cd11051b76015868f100e220435284b5064e0cac246838310be12ac20d92f107791a3e347878f0dba1d4c23687d310a621ac9f0885c8fa71a3c3c786dd1eb2108c3a9802b2852200c193854920460cbc40246dd8d1e1e3c36e84af064e004c1958021085606ba3d3c5cb20651d4e01588128dbb1a3c015878f100e1b743a9886d10aa))) (q (q (ReplayFast.packedGroup 6 0x15a414683da8dc30bbca7690dd063a034432dd34302610a363558adf0dca129c6b680e50d56172432d8469098e10341468bef0bb62f9232dc3f729ea541c4ef43db8ad201fc372864907ae1aac2538b8d1222196c4d7810502c21fcc35586e1093e12fc243846507b653445c3465b8c920f5c355807f122215a45c682d30dca1ac40a1865b105e21dc430482f8d561fce9a28b948ad301fc37086e50c920f5c35886ab092a15a41698911040a3f3c4d7865b10ee21b407287f28cb7090c59d823905d23f322b4c4950d5601fca8b88da899f1aac56f407f80fe1aac8ec8ade88f30f5c199c6ab157101fe08b80ef0666192406e86e10dca0f5c35886ab092a01fc267907909aa1fcc97e8478899f125435586b10c921b94370833300fe045c07780dd07ae133c4228847259a1fca267c4cf0dc2490423c9241022e1aac25f846f236e18d415f87ef11721bec41785470ad22d149f8913888f31aac34f84790cb6416c20a846f22d22f94a7f8bd488f311e4435916913bd21ae06e872680ff045c07780dd09a211f423f865d1c66391c15a829b04b62ef45b18e0300ce043403f8cf086674764355849507ca0ccc435887109a211f41fc83f317711fce32e87f290e31aac1fc8be890d70ccc8ec86ab15be0f9432480dd022e0f5c355849509a211fc077865d089a11f43f983e50d56128c920886b07be02a490189db081626f2435cbe108162eaa199c6ab0bb62b5c1f983328fe70b4c1b48e3e86670f948ec86490fe60fb419947f387ca1aac24a9159240a196e8de8bbc86671fcc35886ab094612544388bcd17660ccc88546498d562a5a1ebc6ab0cb62a5c1eb865b10d6125432482051522290c54943d78cb60f5c43584950c92081454886b1048603d43fa91cf152a121c733919690d7196c1eb90b306060be4355830305a63ffa324c3d70cb62a2432d86492a3a1b5e82088e88c930f5c355830305a61924a2c8fe88c93192424a847f09a20f941eb865b10d62324530905b0dad298654785a327ad21ae32d88c9092a0f5c32d8a9322b21b5e54486d7151919261eb86ab06060b4c59c8fe887af19241eb865b152919261eb86ab06060b4c32e863d20310f5e435865b14d621ac16d95310c921a0435984a7093e125425f924b02220584538847f09a211941eb8a6094e30c0c0b94a6b85be25ba324c303094e127c25f848729ca4e3408488611f2221dc0b095310c924262435c6ab06060b4c7ff886b06061b9417b888302d5298629e909922b21792523d56713c928de33a847f277a28be289869a910b1ac433a86ab1f5644447cd4883897e53949c6855690fb146c1df85c290f7197480c48778d02042414a84bf271a4b340b8486d8212505414748618d62438ca0a90dc8cb74b4432d4815820a05940ad465b8cb61aac18182d312fe0b7c43086ab12fe0b7c40a8fe3052e4fe455448158d5625fc16f80f5102a0c0c17c886d15d2155c04188da90db0abc7f448618dca3ffa32dc30310d621b4261865b02e5200e9138a3e8cb71acc43082f7094e04440b090bd0d020a54355830305a61ac432d8293051e069c82a9415003a003c01284ff10ee200c934885303c221ea401c65d0aea076c4018a3e8cb71a0435886ab093e12fc149828f00ae06b482a941509c61504007819b090e196c2ba487b9dca28fa43bc51d0a3215d2436c86110d61aac18182d310ee21b2401c09d244e14744018d6090f352242e1487785ee129c08881610d621acc35590bd15be059446d82ad01ba21d4a0a8e3090eb3c047e9486d90c20bdc43586ab06060b4c56f816511b60ab47f148618d5621b414b86b104860c0c169886090db1aac554486b8d5651722abc6b10d66127c25f8109090e4714324855724da14dc8584869886648da433c411071a48948eb486184723f0a42fc0ef255521766138c83086a322242dc00d0249216638a8c29190a10d46464857838242d2217c431085e4b2a144c28923f52156218842f2581214e0ee9352834314c40d04851a952154a418c35b1061213e307884d8b161792421c03d0cbd1eae36487aa902f10cc01b8816903700d421784330116520a40bc12b01d9204e611811b17e9112e224844a8e8714c496185d18e861742408c2091a9e1c8c6814809900a34fc1038d56900b08241068d30900719747b7821906d11fee12d8fdc8f571464a7c4781856e27f236ec4e309ca178a058c409081a2e7a010c01b004202c22dec405081a2e7220bcda3073e366a160c3150582055c20b817128d60bfa2bacfe71f0a380412d8e3e89f70cbc5b844f7859a05c2278c017003a02c2274d0130859105e18a823087bb12ac2568ccc87134f4c6b24327aafe3472101c337254a535a0a6d2b324e503d61c48575101200ac07a8417100611c493040f58aea20241c480f50b7a204c5358409100503d62ba880901ea541c40940f5871213ec27484f709e2080c9bc80f5100a0c9c535814d2049080e1c487f3103615d4404802b06520cac1ee85c92432204c5358203100516f62ba91cf101115d61c4857506422014015841914d616f22bac02b071215d420c80f5100a457c2dec803065e0c9c1ff90248aeb00ac1c4946b1036204c194832b08320f742e49219102d0e26015884d071220142088327065612ac9ce83be87130e2442187810dba213433a8d1f0b7a) (ReplayFast.packedGroup 6 0x470c6148e451c723894615919505da29ac24682cb070243bc72991b70d961b1449c889511f612a408880d52a9129ae07786a902ce039471c8e25059646dc44442cb84b6094470482cb041234541c28e4e94c3350c1068da2945f3b4c18b8fbe85df0bcc17741af835e474a0d5c28b0a7e06aa05ac051016e02d409f8d6d2a4909ae00e826a934313bc85341ab835606b434094e68e57042c088815f0bc21cac844494b804a47e2485cd6d092e0812442c675004a1ba2387c02521cd141e283870e90fb058c0828b0b23d51a8e4a5925d13d518be121862b0c5e46b21b0d51306c1160e35185830d7921ee33c91ac90e321c49344875826e21c6098810502e121ae23f8a4890c320246b34845993a0a42417c2971c69208e12682511e591fe6188805e8fc30c4c02f47cb9b1e34ec1058d508eff1dfc3e58f87049a3be23e5c25b04a23bb23bfcf951dde09547c0473b890619d48e8471388aa41ac8954649a4da1a5231fc419240d177e0b293888aef03947c44569890e4722282c5ef26b5133e2f7921a875f22bc45693bb1161074628281d120710e9e213842b075e0e9c22544799566119e4bc904315450ad60038d2a8227145c0f485768163100c058410d8a3a1c8a03fc46d08d211bc49c4025804a1fd42338025276e1dfc06e817d030638bc7044025821a009443b807e821b119c077802500fe04343e5912d0d5623542b4865d01ca4c22086c467004a1984086811311aa49042b4863e8227133c012410d88ce03bc0128661099e235435882430d56490415a888d01ca37cc24a907906260432012c661004a4904548802514861984920811308ce23ac8ec8b1e804b119c012896f11920b6c041402588f2009423386610e7615a40b6831c88f311e423385df02da043454a8f051fdd177e33086ab0c9111e67aa8a88804b1aac16b802487b70b1499d43d7a9e63c841268fda804b198401282db062a0844a908660834f15d4a0a8c94821b11fc25f8675259a15a437d4025804a044c11740258d6607fc358802504861ea2012c66107b611e4233816d0d6607fc08983d70d621aac340810d25a6069c0ed85e5004a0a3c2288a490b86028c0378062804b044c233866107ae1aac251849520aa00740078025013a4ae4031806f0a3655c42e144798d6607fc85d9055003a003c04e8d2287b7198417a811308ce0f5c35986ab094e128c24a87130ff21a0423c924b1966044482a83db0de2058400b801d001e00942ef87e107b206b485e81db00c6027443e806e8ff31984358824305ea1acc0ff87a990ea3ffa089c11308ce1fe446c84cf0f511fe68ca87a982261cee3d4807e851b1ac4359910b0e75044e3308113051a4904233807f225a21dc46a428d8cc2044c17a95310bb600ac33a846707ae1ac435984a70fea439488587130632183c0ff831b051a1a5403181610a4201bc3d6d29f00160d1a389c6ab05ad051e22081468227044c233807f01de1c4c3d687cb225a22223e5d12d21f2232a3d6c7ad1192020c1748a888f5b128c19486b10f5a222c8728a870d291c4e355865d0f961c4c4c1888b13220aa431e80df1c6d1c4e389915725ce2bda3e5c6b104861aac32e912d232a23fc11c80e50c8e38b215ac65d1f3a0ad431fd19511310ad606e8e2d1c6e0ad44d041138cc24b4c2eb82f30d021ac431f81130f96198417986ab105d1f2e0d6810c8f534ba454a4713a5d223b231fc66105e61a0435887130d02198417986b1021a4b4c2eb86ab1089119e43087cb08ce129c330812300fe18fc8b3897d094e048c35884a3274e0ca43d490e48c7f129c09184a30d3e43dc31f8329154e1a7c87b86b1274e1fe487247cb80fe198425381230f961aac4308823132241fc88748238f96497441148618cc2119c35582f325a653b417785d7108b005c0d6882f85ae4b5a411d2e915ed207e8ca8adc8fe73c441278f0688cf01fc33087f308ce103444286ab103d119e41184952a2e2214233919517cd208e3f984952a2e22144118467163d208e355840d103d1fce35886ab0fe61254a8b84cb08ce2f9c8ca8b1e88cf1254a8b84a70246127c4118b2113a643e45ad868102124b4c52e8ac30b92119c5d8955123022f72411d1671521207e519910e8cc321ac417881f10c201fc1eb88451046198443b8b368cc312fc9c686610aae1b9486e486187ae21c4470881f25ea2182438c07f07ae21ac438890b10ef11a452e487187ae21ac8ec8ab290db069c149486b903e39a403f486187ae2acc423d1d91199211641786b10502090c35582d3222d20be1eb8a8a903f1aac16983d707c70da443d4329865200ac01085db07c51b8637092d28fe73eac88893a68cc31ac4355938b0485192616b831a8ad31ac435582bf146e1982267d12d00fd11e6179868122950f6e1798681094e04448a581612a264152199c2b501c2190c71b428d88a228bc8c7407f8d5641041eb807f15721aac24a951715bd01fe03f91d9051901fe355847915be0f6c03f83330c920a3406e84cf2a620c4c0778e40899f4b4c355919513be4b9c5b143db80fe4b4c199828d0c921aac24a907909aa03bc32e844f0dda0b6c1ed82b505362d8a1edc0dd01063e7471b433387ae0ccc14691d92482133a146c6ab11b501fe14686ab00fe236a146c28d274e14cc40f86b10d661aac9bc428d8c92)) (q (ReplayFast.packedGroup 6 0xb3c0c2810b0e52001c76082c50e464414088867d29f600f486385e105691c8e9df818502161ca416782c502221cac33e90c703c24ffc2f0c6c928ea2a52162c2411d2e2f74a048b2c821f061416780750e461d4c188810b0e52043c2f08241058a2f74760410f8e460c442608185059e043c882910302221cac25284a72a92078c06a8694821f05fc0c282cf00ea1c8c3a9831102161ca4120810f058a078c5ee8695000e1b2475f42c581de23c406f8de51bc20b146f54723830a072c18e45b5806a1d94a934075830a0b3c03a81cb0b69171e40488608b6b43a41fa8037021603ca03ac2cf0fee1fd44ac82cf15221ca41678a9910320b3c2658a8900ea1024546449b830a0c72165c0ef25ed0616167849b02c6171c4ac818523ea0b2c4c684cb07ee100c206898b131216d44c742cba4ba0b2a2e3c49b02c60b2c14082cf030a171c3f083130e46470c4b647238e46126c0b1895905960b3c0c2817d0fc220dc54b8c8705d2275c8ca8469261627848d484cb1392121c31a840d0ebe478c4ee4a9785d60b2a41bc28105d62a5a3e2c03926e2476c34a449b89360c0c03182cb059e0c5c18986a905d6306a24dc7e105960a04167849b01ca03bc0c285c70472389c14d88dc8c6708744a1449b91e22a5c3e2808313290b2e5d882cf030a1f84165849b0b8e03948ca8b650c6618d48db90ef120625645af4633906e05f434a91330a2e15cc2b0919f168e3e245a88633230d126e8ca82cf0626061424d87e115d52bde68282091a211c8e0c2831706260b3c61e872316162bdc61f8fef188e093c59b8d708e470c5c189875b0e46311e61e8fef188e3dd412e8e10988f311c61f47238e46139ca0a4c479fde09747d38d9104120e1480e4b0b9fde3d5c128824f16163dd261ec1ff03fa13946d34af7a3c2043457b8209187930fe70f8d0d04120e1472142cb85962ec261ecfd71fd6094480e4bb186260b3c3f08a2d17622bec18b8bdd0d52306e80f82c897630b3c3f081850626126c54a8a991762473c5484bb192b2059c464924512dd126e5d8849b05161d6c19f4bb18cf21a5434d875b08a2552219fc679231e0a4a0c2c2cf030a0cfc51646338b66412c8958632867f2ec460d833f184e30cc7be820d1dd5309e10382091e550cfe60d8bb10d9a1b246238207187e3cb461e8c271c120cfc21a8f24988f1d7436486cd1892312c7bf8c271c2e0cfc614c4351ef1306e5d88a611a861d74603c2071ab52ec618b8c61176130062c5860b21892ec65d886c90d9a0c5c6318d6b184e320a5d8c317176235aa430c8611a66082c6a44bdd85d62a225d8cc33062e3bec7a9820b145d2e6e6408ef2971b16e40514ac3a736319a54bcafb0f8a48d2520c2ed153106160c287e1059629020c2cac3062e061454b8b8d173616746288eef190a2ec25cdcb8d152e0c5c12d8efa971b2a5c0c286c70d921b341678c0110d20c5c7ca8ef918be30a45c64a97830a1b245618317152e081c5cd8f63188e2e34642920e97372a5c10381850d8e1b24366825f04b6301c5cd4a97830a1b246a18b5b187e32120c2c2cf18022b0c18b8a97101206146338c1b189a09745ee8ee898cf3b8c1048f0c989b29ac1048e04983703449954185840e4e6c106825b030a3dea54bcc0115860c5c60d939b152e096c8618ee898370c5c64e8c8c98032b0c18987f3267a31ac7838fcb04b63f8463486c51aea00f4ab14ac3859e02640fe93bf03fe1664006801d012e13d41238c0115861fcc32f84a926fe306a600c2cf0d96310c14c4ac3862e1d740fe808f003a0b3c0ff84f5048e296404b800d0b3202643678ac30cbe12a252cca5918012b0e18b8ac31a01101e10684071c56378a3f9ce2f0fe638225fcc20d1ae609346bc4a5994b20834633824d18dd2966628824d189925b64b68a5904723f22561c317191a20245618407041a34dc1278d3497370c5c16786cd0d921b1c14c88691736081c65590d117f2371a655ce0d04b6385264ec3171dde0b3c5d9932b04a637ec845825d1df1324e2438c8f8c6a44fa5cdce1b04b6388a129cb9b191e386c1298f80991f09641268e1897373bbc5cd8dfa991b34cc6af824d04b609646ae8d69218634123e2c16302ce23c4591847507ca0fdc206840308122c745948b190f8a2c42644c635057d321636682cf1086309a641c33f0ee932067d2820b1e9d310e0068f489857023c81b4c298d9e0c5c3638dc7257e309e3638b58980f0b3c61486cf184e301c8688c429853210c6024c27862e371c5ac859c98331b343638dc681ab21a406a4bdda1162ece00e800f01392ec612f8e1b040e38325c6c2591c4608341038d131c9a434470a4b5ba9fa2d6c12d825d1c112d6e71c825f1e212bde57b8f8c96732ce478f82071ee52ce61048ee6966f14849634b21a19607f2585d1e11c212bde7d382511f052ba64cf8f65040e08247888ffb070a35f224dc1df2265090e121824109ea4c32247c48f09361b3a561d08b003a07f20c2c1851ec209641268a6b21863b8254bca7104b2382c547c20b1c4129c69cc8f4a81ab03542544a6b9c26382c1068df893a70104a9742cb8d5212dc18982cf059625640b180e523864654876848d070241044ce89d3021219e4aa491ad10d21b2c36290c301aa30ac25442cb8606018c16780ef0d5212dc18b831301ca) (ReplayFast.packedGroup 6 0x222c44788770aee226c41388908daf23a448c857712490a5e31a867521fe458c181866124e2176c0158297221a46a43c1429786060b4c36b84c911d20a5c47d46d781de38c407286d68bd3176c01594a102fa0a643c142a181de0c0c0b782a1111a222c07282971bcd0a8606f8de7055a0a844c1455b84f622da1e7c329065618d41e7432b84f60fa2194c32b06510fa634a855b0ac643948919220879f17a48db84c911290ebe11d86530e76458c93993350b92540c0158c5f0d6e0c0c52d869524fe09ec2b195650e4a182c0a494a1212613d438783af07d223e447a83cf11ed0fa614f88ab07d222a21d7c3af053e23ea387c2a1056e27aa03dc019002201ec832427b83060044011817d01da09ea2f4c46908de225211dc23b0bd21c3c6788aa510f618d45698cdd110a0b6c0a38a9299e3410c66e4ad390e20c0c9de8a370c9a220c56980f5101a4aca569c675090e1a6c181887119ba220c2998a370056179427c85ab05b64a145694cdd90e225ea387c23b0bd221c433a84bf0606337433088850dce33c425684df05f253948e2887b0e1e43842c582d127e933c6112867506063374442887105a60be44ab91c527160a44a698fa099db0cec6764147828e46a2676c4ad0ca21b3a66ec871277a193433a84870d3628dc1818cdd110719d4376927111060be266ec675097e51cc16d89710dd253949c6938290e3121c33a84bf020a553caa68205092211941b392289007448c93845e9a08217a2377d2b3016d17a611d84870cea12fc1818cdd28aa17a40b886ef021253949c6954523d2438c86a843301a20a442a082d329de3a32377c4670bd351541818661090e19d40828ced05ee1bbc86e829323ce17a4a6993430d32430c43845e986060b4c33086ef1522039470e8c4321860344079932b0bd23e7c0218647100533b6551945515220b74a714cdd84764e1433a8adf1c52443a66dc4a102b1333e4c687efaaa610ea11dc23b0fde41ec66791e719af0b6c1854ccf8fde4ef431a910f11b5333623f92768fdf0c0c06f87ef02d633323f7cccf0fde54745524ccf88fe332633a811105ee332414a92cc8fdf1fbc16d94728fdf11fc33a86ed0dd2172424a84d107ca08948db86350fde181a11dc23b2082235211dd1d9047655dc4bc4119996a102c08c423b860605cc633823a999b37dc0778ebd04e24ef211dd1d92a3a2a8a110c0e528b503f616f910f2a6e43cc184830b01fa088411d4ccb8ca64ef265bc8df0aee23d2655c205092e2052057d2af015e009a64ec2df0615242e0b58a4c90fb11ec03391708de305a418d46e1a71a21f22d7c5af1215196e084868105e61bc486e93f90dc20c7432d831a8e67105426c458da5de1cca297c67506761632214d3e708510136297804c991b16bc9214c87a53e49f2642c0ab06820fcc9584c838d4252c24fbc2f10631274e31183bd13a60f0a146c28d13ed05fe23f92cd0cea28dc00c84f302fe00440be869b0af201ec0f74c81a53231be03080c88ed70bc4a42876a98d716649384c698212121c8f4867921c63e6c34b90c31411319e92584a721ad005e1488c47002e06b2631c219061521169c588448cb7098c32d4c4d890e53949ca8c4c8ecf47142b784870eae1d9a630c679095e39ac8e587630ca611449e7876e98bf194ca484be382e22f8a628c4a70dd131361798487259e22122d8c5b12a65311e24387572506311a625c65323c5311e0d69353001654fa61fcd8921a21a323b7c76f0d29306e2d28ed297bb0c5c69547ef8a8e1fba3b5c16509024a643b5803727712ec63529486973712b426b4b65a6c62bb2099c48102ca04140994b05960a1e0259cd0e123c52c1615982ad055622ba3c0c2b311da1e045824b0b84d64caa3fdcb0b1a6a08343fd482390463f2c783825b1fc106d60da89e49047208c78882551ff92c7e9988d4a8b3b1674585c24d04a23502561cda104ae35ca54bca7f23b61b42533c44d089e15120dbcfb91f2d06d654b8a6726ca06dc7cb81b51e7106de0db8dde952f3c4477d81d3037a332c9b28ede95072794538ca671e223bec0e98cca94cf299c66e81c719b1299e0e692b68d1b3dc43468fa094bf023c86890730da9278645388ab079e22a24c7c8ed0ada238a4c3c44318663b924b6c0f922fd21869fb8978896b12d441bc3832a1520663298a82901335846c182091a9d1f066268dfa8cfb097473145e18022008c07944f5958619f2162c4870eae4384a5c91ac80eb13d416287c100ea061416785e1101220644c691cd239e261c4c8856d1f361a5494686352a35206635482ed14ce2a42404c88b220e23a22f0c4ad12b2297c52a888b11ce165447244f5858a1f0403a8185059e17844ac888b09ea23aa2f0c2cf00ea1f0440485e1163d202616780750f82178416780750f8206144c684f585da0874a90401d83fa07fc00a801d09da13d40d6824705151f063e08075059e25bc92e8f288fef005c00580f28fc300e453f477d811e4dda3a9cf811dfa08347e34723800e3aaa33eca711ddd17868838a43131d126e59c8b9a874b0ff419783a4858b045c0c282cf0595057600382c502ba3a42162c0071d0505761038e60827f30cc087cd1d0efa34aa03ac1cb093601d416788c9059e0614087810b0e5217840ae815f027e04440fe82c51d81178603a810f277e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x194ca8e8355086e089450686950a8e15cc1878119168d0c26184893c843736c49e1821b0a3d0c26abb89d6858f55a417086a9236e0b2418482c6860b4bec4c440c7818e2b94063801315ce0b841858013075e031c57382e1060a0c0c10f880113e220341f0913112f50f8623f810502ca467493282fb221e54dc33c8635046e1a640f28290860b2b9c170830b05c2318c25b907b08de55a466991b7101e202c31c91fd2986160c182429f843e0f82063c0c7286a004c8d58aec818f0d5406340fd99b6370a063c3af0026031c14f81170a1a0a0407e8980818f089425d8303085e031ca72938d19ae4672063c165020a0beca7b88150152125c26b83e520a60184063442f885e157446e843713e9157623f855d01be23722aec679221e237431a90bf0d325114564854702310a7e0098303053e05ac2ae822506160b7c44e843712a9157623f92ef0aba037c44e892d05be4a14a3389348abb19e4112910f0c6a42fc34c94450616151c16f889d023226fa2adc4ab10cd14b620886628a4b11942a0953a8a1b26048218aaa8a0f0b94270cc630a3d10de15b9444853f004c21b8903053e268a21bd0432a3a2272217caab2a3a23721f0c2b7061d0ebe00983af07c210bc21b8bf105c250d41854437885e290c56f442f9cce21ea1f0c01307c241045f582e118c629da1f0d04106aa2d7c16e8c6314f50f3e07287a6875f0c0c0b9912886ab0b84a3943518cf21aa41708303058e08dc9a5432b8656441c81f8b5c865741044ea432599262a92184c5890c4e11bc8b983090cda14320bdccd32a6e0c940bd82c923fa0c2ca61858304120c16336839d0a0d0b2e28a8578854324f45da87df14510a7e25c801301be11bc8db8083208603e431a86390c8a20d441991a3023e20ac2c18305056e01841968a0d23062d1c1aa835906b6111c303852d0ce213820d2c7c726a501fe7248e510bf23892009c01300fe0a7c181832b054206948b282db028e18d4168911a802701fc0098a9480ff01fc0d2829f00b20a843409381060613dc08493cf09024e543b182cb0d561b9c256942f0c1a46fa165c01306a10a86009807f034a0a7c02c83af054251ac165944115a90a861e782a119390f3e4ef89c525de27621d7c01300fe0a7c240895d06a30a8464e832b80260a7c03f81a500b225f214fd041053d0b8e99a82610b8d0b2e4ef89cd0f1e2712162c21306190a861128ae2853f004c56e41a58026069414bc30b043228f214ac0e924c501fe00988d9052e004c03f82a10606198486b407f80260a8414b829f00fe51ac00982f70222464c86b8cb3092a129c2e4915902c202a414a8be507a62ef214ac29700fe0a7c340811121ae32cc17b84a702c251ac0158295051a1a7c2378cd3221e0cb431a86bd0b3e05e4824855d0326149214fc29f00260a86abb897c853f0a5c03f811105ee037c009829f21ae32cc24a84a702c205e4416944707b22b8c562840b1c910a7e14b811105ee1a04147823d04c6522c6c4429780262364009951d154d01fe009807f09922b7211dccb302220bdc34081790a7e42246288160834b0b7455341798d020bdc9c3413d8c6a10da009c23b027a004c181887102f2198493885d3034a19d425f8297289d066e578859515e505e60d2802b06424b6433a876d06fa3e6c00c801f002205f40c081791106184c0cd40138476004c09e401b830205f4008801f029202742e340138606004c33092710ba6176c33a84bf00360a5e87f8f9b235a00ac243810929ca0b142178844803719d487f83030cc249c42e985db110a4b6424389570036006400885e100fa04da00dcf9b0c26182c2b1802b058a0b640cb8297036a150c2214013860619d496c8f9b0036004c0a1944f06521db40c0817d11061b94305861305be126c0da42979dca06d200dc4bf29ca4e343b64013a5b219d487f82970d46004c150876c80270c0c00d80130f621ef40b8807d00d20a7c65c42a18f5e0b749724297890e1d5c33a90ff1f364b64703876d0032007c008817d03020a5c1a885db24e21bb403e84a324ca055c92d83e1013e185c30e85c703690a5e703876d030205f4008801f0032041433a90ff1f364b6424384bf08ca2b04248849d24e2182c309861113a6066e04f807d0b8e2a0a09ec23b027a066c14b92f5110a0b6c19081a508fe4ef493b86350a8e051c4c788e706be23920cdc303052e4bd433092710bae174c4428321034a11fc33a84bf06fa34849de8a3724ee05e430986112776481ca7c82a102aa0b4c040846506a2002c00a819b013e08044048a828543222c447857711210a5e97a81a500560c8423f837d24ee15ec2a387950f220d7c3c641798c2e182c0bc9204827b08ec1718725060605cc09e8c670e1d04f6181866124e2176c077817305420b2c14b918f0d2a158c2f48241027a3242171c23b075e050c1718329065618d48db8d2911a90b8e18183af028619d411d944f0d6255dc17186550e761de41e7855a8ef30c0c0b98eae8e77195433a90ff060615bc03d855b86520be414642e3a4fe156c3c3877905c64b921e7c785053e1dda1d7c23b060605cc1e783af22510f3e63383ce8e4b03bc44282db0606050c0b792f70cc249c42ed85c90cea43fc46480e5028e379c6f4863505560b4c93f949113c11c3e181816f0cea43fc16588950ee6) (ReplayFast.packedGroup 6 0xbf49e1817105aa3ac2044c321159d002603d8019018e004c004808902660c841be8dad10f6471431a854702de0b7c0a38b111402118458c416f932a27242bb89be8267022433c830321fe21ec31a81f901ff11a45f1843a811303fc190837d0c5e0224821816e81ff4f0c18182fd02e20b44758408986060bf44ca882f1345002600980c7003201ec24383030012194c2b491c1251620648e581490ce615b42b182fd278603f4044801ba77612b420c86170c3a44d4015801b167102268e5808901fe410c5af93d5168d03fe8218b5081fb12bc73585b9252a007c008817d030202743e5408986064a2c0a491cb13460b144aa400980f6004c0638019090e0a7c190837d01fa04cc084887b238a18d42a387ef01b204dc0308009177e0d945ec400986420df424380fd026636b4084887b0c6a1fbc06c81371e36036c0719357271a539433c9091050217b400489fb28822d5c20c83930baa0d3a004c6a505be15fc25c886510c6123400480890591002625c848d21e6159c07f80ab001104ce190837d0556410c09942ab86420df493f86350542410c4fd8b46854349745a840fd86420df44e489bf01fa17244aa4221a0822b820fccb23272e2ed20b7cb51168e15dc57d4133941a2d442e48b4681fb0c844e4837d137e0cbc1ff84870eae1f443e7856f24fe48a488a906713a2106490e407b818e0064009830300f617340b7813303f2088417380fd220e19e487f82a1115a0adc07788e901ca0aac6f342b78cf243fc48c87970f320c0c329881918c21d8c34a8149124a279c2b1832f066e349c76182ad9866001a150d28b24fe1b5c26488e881fb04cc0fc83030b9a410407e422183f20c0c2e6830908d2110434a83550ada24b49ea892083f355dc099c3030b9a05bc09982e128f504ce18185cd113a04cc1848221058d04ce44e951d134503f682188fa815f020c46a40198032031c05780fd020a0594102849702b2553420c92e106c204cc94781f881fb04140b28205092e056497084870bbe4994028935524fe09c475e40afa082189a013c10509824abc05780fd004d0a7e820801315c1046607a8026803313040638013023211fc190807b22be4eec2568419053e0ab433c8db10222006431a82b7054212dc18680e51f1220dc48b42b7922a4e5c47242ada77610648af8321055a0adc1508cb723860c3625b883711cd0ade15693bb083200ac23f84ad22be194c945851f295a237415b88f5114e0b8418642b7856e160c45142b785ca0b143bb91e2855b4eec20c802b08fe12b4190892d11ee1e448e18c4b11c90a864909401079e11ac21c429f818e046403d93bb083211fc25684c1053e19e40888a87003300ac8c586930ac6185c367849f233e00643f4429f8026031c14f93bb0832457c150951d01be3e24ab4838316810a8606f915f06420a84a8e8b3f15e2019c156811c8543457c190928b2a3a2cfc3ef8a04853f457c190829f1b6236b415082b7055a10da14fc0df22be0c84283951d16a101ee06381190642004c14f88dd06fa01ec6d6832108fe19e434b869b0c6a151c86d892b123e1184458407b86420df423f807b0af2240445882e525c915e686d86350d2e199417091fc80f701ec2bc458387fe160a14fc47f146a031c0bd80c7236e18d4190829e8b930ffc10f858380d203222bcc32106fa0c842bc80b3123e15dc47740b38166436a2bcc92b227a239203dc32108fe15bc93f86350caa1a6c3ab807b0b06436c3cf891f065e0ffc83385791265160e86d892a8af3106465342b7a4662c4214fc0c724fe037ca8e829f1f12280c15b8a74853f0a7c5024507aa3a3e245a3417b86420df208cc0c700260464820817b11a9132631a86a9235210fc8b194db29bd110631a8653079e10ea1aac4af0f461e848c686ad0edd05ee820817a858f2a1c33c846f24fe475453982a1944a1f7c5d14221950e16e4257846f231a128c669832d24c20ef210dc635262105ee0bd821b01de0c0c16880df02e637a210dc2210cf2037c181865324fe31848ea814905423e2410d8a1c85432e743ef8a22844311bc1818221054216e4a8e8af505a245bc8d442a188de547457a8b4b2ad2334c2bb8383065a2d0c5a9856d0906449a110c3030ca649fc0a4951d140e086e17082b704260c1a0bdd51d236e2d7c31a867923aa49fc1504119a082004c063811902f624ec439886f058d05ee46a86a1096e17b423791b70c720b840bd95688233237423784c915c1031e00980c70cc64eec08c821b0442160c2e48a930af225ea110c0c70cc6088410dc119018e198c23f801323322b9c10d88d7152611bc2f091a9191e2a9210dc013018e198c08c8ae71b62141c5524119818e198c009811906aa4eec110821b13022a648218aab10f618d48d4844108d60514564841515b1088668d90ea8233031c3318119233203bc181822105a2390208cc663018e466400981188cc7198c8208ada8cc7290c31346618cf2551a313c01315c20b84303cc63024117a625792948bc3470ca8e88ea8b9327745949043154a21ec31a91a9088211ac3a28bbb082a27ca2c1cdb1154a141c6d88aa52332410c4ee457985ce410c19281468abb470c552450d8ae61cdcaa54437a3be0194a6343e187f2031208cc11907c210be17084e087c336c448183af85ba138208cc0df1b62)) (q (ReplayFast.packedGroup 6 0xd8457040938126057a1b0c22506e203941b0895905720b5c3178fe91c823f4c128824d2032478478e436188fe22741b0956b12910dc6112836505bf256432e895905be0b5c80c4365a32a251a1b0c89d02ce55b49d583e5125a16a49eb4355a32a2ada1a8c48123a5006658c80190b2a32f458e434f821219e494c938b1412471219bcf8916e108f6004823d21b50cae2ca8b8481ff045c07f430f8552260a186c06700ca283a185c06514350c2655a85cb15610c1e8e18b62860b002455c42ff8cce12dc2a4834125350bde0048ab485bf191c3218bf285bb002458391c316750b36178948509821b8215dc00915150ae60b487672a810abe0048ab685470024559429580121574581423d8c8e2c0a112c0091575087e0b38ebc82672334004c2250011039e341886c80130484073800905764f6207fc0ef01be3902073c22501ce0b7c30340e781fe25e4099821e81af039c11e80d6843f08941828307059a086415182b9043e0abc8c98294855f086426082950d56002407f8219052a0c0c11882ff06110a5618182ae843f0c0c10f919305aa1a0417b81050dd2129c0b08d8901461eb494f8413089a0a5210fc21f01fe0bfc004421f81fe2a8c16e821e857303fc10c82b900110c267c58c4f1abe028c6199561095e4bcc04e8b5909ea010470d86c91f1e10d47ca41ef8eca022c97981ee85470c1418380250432435c00480ff05460c3a183c22502410ae618782b913dd0abe11882d51f410a8e15782a315e90c1607f8ae085ff0a8c55142cd844a03fc46a42c791ea0cbc47b42c588320b3215bc6dd0ab503fe07f82df09c103fe21780fe850340949488d9a827b195c4f386ce81ff03fc162813d22ca0b6c270413d858a03fc09e919912e2138210fc219060d04f615b821f01fe12b40048303058e45948c982db02d604f44858db3050215f476842c780120b1ca8e87e315490b1e1d788ca856f03fc15b8303058e51ac01586ab095a464ca1682cd0bae174c30686cf0c6a46dc44587730cad0b1ea3580ff22be147c10c84e105ba2a7455080c711950b1616280ff23322602162d43900120b1446e40ff82660b1c17f80ff02860c0c576943528d602dca3c8ad71b6e05ac240895d0b2a2b3a163cc9d01fd0a0615d830681ff0a0417f897f058e0024a1a80ff11b601640b2947c81ff002406f82bb23be1f5c07f8ac708423fd2163c2c700b21f2455442c7858e236a17fd2e900110b9e2d883bc85032bb41408009043e18f44c08481020a059476b8ebd236a1972163c009058b0aec187428195da0a0446e4159890204140b282051a5e125c0ac8d6f24c90ade8ca8008855744ec6428681154905260a490c0853f0c0c58242978a0214120e2c1c52a21074617990dc805b00b40e84281a2ae0022017c02f1041011e0208046844b473c004421f8d0e0022109c5d70ba6176c01584fe83f30e64a7441d386a6507a04ac09506e1066e33b8ca682071174081416f8e5e1b420a4c68720fd051e29484ce827b08944bd4133a2c2002207fc0c1061d03f61e58742818f019c1f980c88167019c064407b880611d203cc67508fe0cec1ee4055869a41da00dc06500ce28846d68b4680332ca49778b18802f18548064013a12e16fa004c00900260b8414b40138012004c5754009818e006403d8009003601e419080b305ce005c8218147227a18d443d813b015201548af93bb083203642bb8595168103663b48b4880ab410c5a785950aee2d548308b44802f02cc19084bb090e005c9dd841901fa19e4084887b0eae18d43f780d9026e01542328433188e1f4a07ed0430335005e0599043002e111457c40b3864212dc05980fd22be4eec20c80ff10f618d435482e1235210f421f846b091a26cc4da83d1079a1b7a07fd15f2386266c2bb899881fb02cc0728321227a271c7c4837d137902ce19089890166457c9dd830507ca1064833898a8167264c9e08983002f36b49c5801680f3006c004807b0032031c03c910700f20b9c18180b3028e18d443d847881670c0c233887b0c6a2f8c6674079860602cc43d863501fe02cc43d86350cf243fc03c40b3a0822634044d1c3133901e64c69397136d005e2438757021219e400b401b801201ec00c80c700260c0c07e801b01660224084887b0c6a1fbc06c92691b5a121c33c810906061d5c17f80788113004c063801900f6002407e8303003602cc190837d05fa04cc09e808902de1a5431a814882df0b9c2b18337207e2d1410f83ff065e3e8c30e901a827b0b9c86d95091e9a18d40e981bd0d2a33a49b28f408267004c063801900f6002407e8303003602cc099813d207e282a09ec30300360c841be927f0c6a04f40a4d03f13f62d1209ed043169d04ce0048013018e006403d80fd0606006c89880b28037121c3ab865323824a2c00d40b386420df40598dad10f6471431a854721b6254c4e38461137902ce9e180b3043e0c2a059c32106fa02cc4a989c7137a49fc235832f027902ce05993c1129903f603d80090032004c1a880090032004c18193c301fa05bc099832b0292410c0fc8213061507e68838a0682df03f400c8009018e4a2c1958133a262002207ec01900264f0c18182fd00f6002406381330656194c2b491c1251620640a486730ada158c07e9175133a26649ea899a82670c0c35b80190026) (ReplayFast.packedGroup 6 0x16b480385fb076640320d0d015271e10bc9c78f1d0a863dc4105850b0a66184c0d08dd509ba1c0c335818b19ce401c0f6836f059506869c78f1d1fd2067c67381ed13c9067e79787030e16012c75e82c11ffe0a1c0cf418d8a52339c1cc83b50772403480395190bea140c428870082eb143c01981b900960d64a869176809f013c285858122ee1c340ba900703420ecc2f8900c82eb14c40ba832300661ce40c6863b0c4a092c888901883ab05dc0d0c3b30342403407e8dd48343010494f417799ce138480341478eca375201cd01520220e641d98039028e150c3d241478a023e842fe839909823cf40e0852b0aba141a01cd007202a40447d0901700723cf40ea81c102ee14a42c083230a0217f414b87550eb21be438587410e7a1d3439081a10b9e1a9c2a8822705ca484201cc039202a3e8402981dd00fa0d4c0a381d58f3a1e920a3c1d5028d11a61b98468837b06f47f4455d8b0a256c38c4527876a3622270d5190e0252a4270450981824032283c5431ee1132679e81c31fd111e60ec8fe888d3184423c40038b0e000c81c44678a86405a0eac1d51fd10db67d08035202a0db48038509263e3dc4233835306e6141c8088dd50bfa207402487171e7a1d342a9852710a5119e01a931f1ee23e8480a842d084a0f242648dd508d2207480886210e2e1764379885308cd11a62f681eb0aba18440298469202d157601a936c8ab3138c0d64507807e4822282c52b0aa61cfc38c44e18bde4c02267c51d22a9071e0e38fe8899300e4028931d03d601f2260c1dd268111e629981eb116911a679e85810e85119e42b8f3c88c30f64606444180ca1102222d51920210ff623e873287e30fc45d283fd178111060338a1c887f062c78e443d865e26f221bc9a70b4626ba170cad105da0b844d3442f9fd23c74ab381cd2686339a1f5c92b248a271a1f1c5a50b522f4a1e8c0070ab10f363e08a6b040e2a3a1e5d369134d0d960038df086ab03ec2aa811f196a286c030918316e50c9631e890e852b0024887863d21da26b211ec009221e2e6207fc0352b31006606a80ff0031056e01a924e81ab048406a82d700ea0aea06ac019022e037416882d7030a3302044c07505ad006604490ed00310226192829502b603541b28089059a2634072823d030a31a2044c15b06ca0a5406a801906aa0224082816307ea18bc2da87c51aea35f41268d4286cb035440f8a9086ab0354548432586ca006406a815b052a43b40b18978852b035446a423d9b120ebc720415b8546035600c8121047a03540ad829500ea446414a807512b2416c47187f111d6102c80684110fca239a14ac95901de217c07281851bed056e06a815b02d20f3414a42ff8b4e368a14ac29505fd0c1e2d481f885ff05a49914295852a05a424084ab12ba43c4a3384d307ca0fac6418b0f16360bfc595429582d24c8c0b4848112ba0a5432e8a3301ca0f2a14acc8302d2120425584d307ca519c81f821d06e232045aa415b82b60f8c190905b10d61f5414a8c8306e224ca14ac321128240fc86d8c891549056e19288c881ab0c1c4ac80d508fe43acab5818510be222a06ac30712b203544458075043d0356183895901aa03bc07283d081ab0d544ac84ad097603bc42f80e5030a474c5cd84510822087468a8e25076a0ea4188829502b6436425392f3230e03543f9435592b203bc072835507a3028c68a435592b2217c0c28a5511ad0c1e1aa83e302d212049d59467060e10bc64183d0885f0c1c0b4848112ba4eac1f5ca3321b62c9a183c1692756039489e830702924d1c4ef430781ca05a4240946700564eac3b58f37060d0f46595830116350d561e88354879f0f3c4a085a9124d0f461e883e381460b5c6c443d1a7560c840b3889b1906225a1e7c5a50b4e24aa1aac32511de50f447643258cba03bc16ec0e51ca6191c321894485b309346ae429591320c04449423d8032048414a823d05b20b749dd83e521d6050c0048321083610440b5832516062c0405583e0864b0c94004903f06e22cd45b4919110f50c960048b6d207e0c949cb42dd81460b446c442d980122a2c0048354847b0b641e8823d00120b741e7423d87a20c840048ab90d4252c411e43d185b200241f1435187e6373214ac019024200241a88133052a43ac9dd816507ca261407283d113560874064842f0146269c6b585a7074a0fac11a89a521ea26a2217c41b082226944d4846b0682172c21c835b24dd0f46004915f064226947c489a6852b002414a8985227a26ba14ac2d900120b7414a83cf8146170c6c1836186c216942d38b7c86c32e442d48b78852b0b6416e8165020a11fc0049467052a47a42da836085bb0c8488c429585ba1a94a58829486a30d44099436186120f421a8c361079e0d421e8c5e71b090f3e0048165130a46544d6436180120b641b4865d1d7600240b28985135a459c4d7401982420d8400c8ae086cb0b5c75e4019844a0d940b48019079b4eac99142df8b52368a00cc16912b2120416f8b2f165a18f400c946f12ba2ca21e5cdf51a5a0ebe5d9932a86e302ac0624365844a23c41b283711292217c1bec18521d50dc647880e50c8e471c9f2892120b624b21b2c36511e10d860048361164623c4584899512b205a408282d706e20fd42da8d8886e300245848959165e4ba459643618242))) (q (q (ReplayFast.packedGroup 6 0x31fc63e85ef028e4042027c0030bda3dc40049015000a3c74105804f1f4217fc2fe85f314624034808901700ba079418c8ce7037a375485682f3296d01760e389e4809f000c80a8005025e078c027901080a7002451840399e3a02940024003800a017401c800303b6077402b4003807206cc02e90151ee2161400480051e3a082c28581771f42062c53b8003202e067c0fb8053063247ec4fb82f312ce441c540419f83ca015e18f831919ce06f46ea80571b11000e113871f0e361c141bf80028317001480a8f710b0a017401c8f1d041605dc7d0818b033e07dc0298fe9063e0c648fd828913ee3f4c0b6824d025609d4516419f83ca18442848ce683173e8480a850b041606cc004862103ca089c673871f0e0a07220bbc1b303c2339c0dd8399223100066c4800126f500e60028039025d051e28b803b80764dca01cc0391b1104be7b88f1d202a082c00289e5014b3fa40e681cf014901760048005025e01740ed81c0825f002411581c0814b40449a88ce6812b02f4806405da02a3dc400481d51e39016e8db894080af015c0ab94168093055ca364047805a04bc66a403b8a724d3c02e805a80734bcc60580150ab100be0f1934f0017002cacb4005837200bc01c80051b123cf401d842f03e100ee7d09015007617cc233403b9f4206cc01d8dd5085e3c740c5809519cd00166c480390f4a3e840048f3d202a06e40d98005202217f41ae8587028e339a002c0390f4a3dc47d08f3d202a06e400285ff201a011c803804903de3752024c7a51ee206cc0de84dd19ce1c0c0f5843e800b161400481b3044e00ec38f871b0e3a375438286f306fe1cb43b2808b03f6339c002866b03463c7426d803f0732029201cc02f202a06e401c901100923dc40d980cb9b1214042a180a320ea405c1cc8041006a05da024cf3d0092013e2f79017052e3622024c501045206cc51d820b1e3a36240f3803f01964a7c0248dd4807306e479e9015036607a40f68f1d19ce3fa40278f7100723622027c50b041606840cf8dd4807340542a180a30ad2405c9df804f1ba900be6c4802f202240540e28fa10bfa3cf40dc81b308ca14b401c8623201a159c21790151f4217f4280852b1ee21e942c2855d07f61412296c02f038a07c40dc4465805e07140fa81b886bb40547d085fd00121e942bf41c59b1200bc0049015037207140f3803520ea3c747b881d5841628c20e2d0110a023cf40d981c5007e4a7c6ea80cb03aa17bc80b82978002028a0eac52b0092154c7b887490a861c2c96190168197339ca8c835d019640320e2cce720223cf40d98f1d038a17bc2fd9017201a150c000883b1ee206846ea41c58a0206cc05183990002405c2c081d4837b02ec7d0402f9b1200bc0de842f001207063d28a30837b40547d080091e3a0834518418b841a00240e290170182403430881c0807706cc01d8f1d03d602ec673403b8012083428582270e3e1c7438286f30e5a3cbc0c591af19ce401c26d8399007500be6c4802f0bda08c20d0c20b037900be79e81b903da339c0258009052e37540178567014606842658b6b07ee103c5c1402f811607b467381e9001240540d9861d14624a7c91193bf008200ba14bc1b91e7a40540d982f70c3a184c8068297202d11866e882091b7910be04792f2825f04bc7cc41c18a6611820dec4dd0e0619aa017c52d085e11942988359005e3c0c08341b983723cf40de90111f4207042c18593038227922c9c7a506db362452b8c0a837b06e40de8f3c838b17cc0e2403980720db22c3d09510ad160e80a8fa11e3a08344f241bd837a40547d089e5041a36249ba8f1c837b06f47d0457fa12a1d1a2b4c569014506e60dc8d888afb120c38a4579892a48ea2bbc0e511c11096212861e8ad312bc52f456780122e2a0dcc22f0ace3cf42a19017202a023c05192f3013a0e6478e8041006a142c8038ce7037205dc808861d02ea40322b3c5671e7a423c803938f2022405405192f307320004418861f19ce107478d4567a02a3dc478e820b148d016e02d8a448ac7145c84f4551902631b22a2c03527d114ee2c985e28a63383c700820b1c7914b67ae8fe504163c22294c40b0b79141e914956e88cb119480245038a06400c1ae8cde8a070d5c1ac8ce2885f10bc80542b185660a7c158890e89c3166437344c98b321baa260d47912fd1196789820b1ecd10be7b4820b1e290dbe2cb9248825f02f46df4129825e04a423243478a6614ec34d4323a6ea06540cc86550d2900b60168ce1017e327a0adc15b03ed0b96296844d14910b2e22a849f0dcd0b06226844f0a8a4b2214bc58101f90a1e63d8c71086a308a0e2d095292506ee2858f170cd500b606080bb1b99005e29885d126910006000847919ce4d0c264400180023c742a18f710a02005c673934303ce3cf48479007045e17b430a900d06ae01240a3401780023c741cc80171e7a06ec806802d1fd106ee1cc83b3031320c4803402d809614ac0e2835d0e921d2c3a8870b0e621bfc98a8701020e0a148038e411fa6099c8fa401783b641246ea80bd002e08ba000c5431ee216141cc820b005a339c9a18f3d03764d0c79e852b0a863dc410585850a0242a46ea8051068e0f6480685fb0b5a1d543ac870b0e0a1d343cd81890aa200044f491f0805b14041cc802d0e0e1c2439a86f90e02) (ReplayFast.packedGroup 6 0x6f40728e368437055c0a9924101ba416c16792e90377247c499889b07e644ec480868124b1054e26180d502ae03741678153037506fe86d893483774ba44a48933113605c494241538956416c0b38a5509aa1f542288153039606fc48b88bd037624ba0dfc63d02ce057c05481bf0436152476892151dad086e86d8942837f246c1f0851e82a725240df894081bb086c0ab80dd2482037c82d815317521c9c4e64153a0b60d6491c89bb13b2054c4b483f306650c9610e85a51ad622cc517421b82ae037410d82b78a3e465403a421b8056416c15b821b14aa0c9210dc02b056e416c18b831304360c968ab8bab17c2102c19242b7a482416c1ae8a5522ae0adc28f435da482416c18b831304360d721b2c993283a25b21aec30300c6455c15bc2b707f221f406280ab13790ade91c89da843712ac82d895d083e113c10d40dd82ae12ac15b82cf030a147c26b807501de037467f83b518660d9215bc2b706ba416c5d4806702ae037c1bf89cd02ce29541b6437f81f2068a1aec157056e416c1ac80df06ba0db21aac0a906a9031e10e80c686db37dc98392171986019c5de8bb72966147a1aec30302ce018c91c89d92966277a1acca5502ce48e44be42b782ae130c15b8309859e035215bc30902ae12ac82d82b714aa135c1f29157064b2f8428f8bab043a02ca15bc167056e019c0d180f922ae273a184c15706120c921aac16719190c96192905b22ae2ee41808bbe856f059c15b4325a0b629540b38309056f455c9f989bc84371ba437684a30d6200942eb89d3037216c20abc4ab20b612ec16a821b064a0b94208838d1492135c27b8449089a113c83b8157029e454c2a782b6864b04cc0048ab70012086c1aa83251562102c43e43558012416c5564333843a0322192c00917060c2606f83f300ce11ec8db811d0d1246c210dc2d5083e12ac00488cd0b7220ac8db832d043505e6415890512220c94a294115996604544168178859303ec0d1429d93520a744d542bd96fe484c5bd429d8b96181214bc5a50b52270a144c6a9059109d64938669125d08b606f88cc844f2ccc1528a1083f71a243ec41f18302171a0f7c5c70a3d07b6004883c83bb00244d241d5a07e1f940048b34837b50740de41c985da34920e3c0ef066507168ab88c68383251492289de837f0c0449941bd91de0a7448041bb8a9252920dcc4eb09fa196413d41ad88de037c8db863510560cb40d691751676163459941ad86aa2cf20d1c46f228d06864a190ed112d067e86d8920831b0c2455d418985d623ca0bac10726ce2cf2083d359020d05c6176889a8183030444c415380ce26ea083c2eb132d03061768946814f098c14740a189da13bc35a4095978e43c45d5406d857a25b2032c9cd07e626ea02bc3f31709012e032806912390126a6088ae805f339c04a8dd500020024024900d16d63af46c4817302e2054c045922320d100060008057005e183c30c90172022012c02b8001005e1864808847919cd00be02b822f00ae00bc0d981e32022030403680010b1649ec0d081a323ca1a0405085bf0dd23624012808b24464f7202bc057005f339c0008f3d005e029c307861b0452405c80680bd1baa041c6c440a7805e3cf467380011f4206fc053901102ea012c80b417599ce00bc7d080010c1a1422053c0010c2e1422025c04b1b1100be053802f045d041e0008f77253e028c78e8041073205d480340c199ce375404ac049012901b680b8d890002012e0c680a2805f339c01780a70096404479e911907320004418900707723622025c00103663cf40258c7d1fd201b480b93490e22362437f808b0146488c1dc83b51c82401c8068359020d01b6288806d019a14cc60084af0e521aac427916d09e208b2053cce7009240340608fa0809300042939118805f339c6ea8095014e06b479e8ce7000200bc808819f031201242e1419f99ce3cf40d680a7005e4044000818900da14740f9402f800214440cf8527005d067e288806d0a6652ac42740a79baa339c04a800100063cf4673819f2022029c017818987320ec40c440a78002029c6c4419f800215cc0cf8d88835b37540de8ce68347162c29f85e305e649ea097c503025d06862c590cc833f0ed4216418b80122e3a0bbcba7175e2f2c1f38bda82832ecc0a0416fa7be44520a3c4bf0dca4cda069c0d3048104be8048ce106b64002065c40107e1029e1da92570a36494a052ce3b086a403a03eccfb1ac202fc6c0405d802a1a2a029c56f0ada01f2027cd0b1afe10d46c34049885200bc24984a3014d00e6325816e805f17042c78428800b27e482580a2800714649764001800200e40018005005e00041e38fa103ba339c027831f00920c62027c003000a00bc0ef9011202a00041e386211f4217f417b402f80060db4000400380024cd4001800500023c7480a8fa1041a00bc02790170be6014c3108a3a80a73e840f2831f0632339c024c0bb00923752027cf1d202a000c7d0820d00a500be78e901500063e8410689e51e3a071c7d04003805e000a01cc5431b1100be00281e3202206cc00080cb2029000e00090150072000c0659010800700140178d888003405463f8c7d000a000c2f6804f00023e842fe901103be051a000c04f000617b480a8c7f18fa00140ed805d202e14fc0a381ad0002404202ec1db0bda)) (q (ReplayFast.packedGroup 6 0x248ba8996852b0bec655423d801252344d3419b80123e24598411d823a04cc004819b22ea23ca113ca19054a2cea0d6cd191549066e099800901c602ac0d6411d826602ac00480e308fe081408e89050f121e2c483832f07fe086c2b7927f0caa1a6c83389090832066a10dc905120e0ffc1978081114a01a4a6e89090832325c9488cea823b2a1c055927f00120c3406f811d03cb3e2400482c9166106960048336823b037c0048227023904ce071847f0cf21a6c34b826504e204cc08487dd052207940d2413381c611fc51a8132840b05ec07141c18012037c2bb4175896a2f82071c51f01c608140558169047a32c405181c102ea1a9410d84810d6e16a414a8cbd280d0a56693832f29fe2ea211ec0ab01c6086c102816903821adc970851f0b860c1a10dc0e3040a05d40558bd7015616bc87689c4840b02ac0518d2f0382038c0558175040a0c0c5d88062840b028c5eb8929248a27140b38d2e839337dca4e8ed6838305d407181c112b22fcc055895917aa05a424080a30a3e16bc4ef859503922f941888cbd262e2b8a0e0c0e302ea02ac0e080ef040a0614051851f00ea039467f4205928a2f5459580df08de3e245de88b9236e10e45b1832d040a05240b382f122062932102c0df1f122ef42ca837f287e2f920e0c0e301560b3c4a28bf317aa07040b386a924662ef4a7f83fd17c907569708419137e16545d6417581c605d40b481c581564c8a0bac0e3056e05d407180ab0146081410d863d03aa071210dc4c30032252410d851e840b02ac0518175040a02ac07184c30032028c28f821b1a5e059c18981711b25086e05580a301be3454697827104da0c5c6d28d431afa35ac344820714c2367c6ad851125a9081631e851f03ab02ac0ea417581c6130c18480ab02ea2f648ab892c82eb05d40a180ab25d20faa0bac0e30156055c0acc89122ae271a0abc0ab02ce4c8a071c2af02ae1204055800902b22dfc424884b02ea466446289b107ca16545c482c5082a2e4c5b980db8a9211dc1978f89234a27ec1d283a101c6036c1a183450c8218dc2d0838682eb2e6431e823c82b3055c0ac8009015628c40518481118a4664102821b21da0f2c6cb8339241a484c3ee81748437457c20a90ed0539081617082bc82b3055c0048ab9052a02ac0ac41d58b5236946d193fd219d055e0048157172e1aa448780ab16f607540fdd23316dd075625b890f10561234a7f832d07362e14830922b2875055e00488cd0012055c0ea8a3101562dfc0519233236e2dcc23e915f1afa23145c9868907ca50620eac00902ae030405580a3146212dc23d86a903aa07ec06f91b708721234a7f839b1afa2da46cd868908321f6455a41fb80ce0cbc64c920d1b2d075635480ab014628c4256915f288e46dca7f8d7d03f62e0a0abc009018b455c55c40c180122abc055c009018232bc2408a491562055c0608481095613441f280ab0cea496406240ab801202ac0608caf156d055e00480ab095603042408a4912ba0814657905b05ee055c5c48b8513522da40ea821b207e2cd210dc00910f64e4431a9397160107564d48b8905a60aac0ea4157818232bc255848112ba13441f282f70012055c1b88a3082af030465784ab040a02ac004905b0902257417b821b03ba26c42e586a9060211ac192810702ae265a192c00910f64e4431a91a913090c064d882d322ea265c155c87b0cf20424a3b421b972e1da44d641a18cf2042414840ab8156068435580c5001212ac060848109a20f94524895d195e416c518821b00120dc4558421b96da0aac5c141a1818232bc0bfc00925d22ae2062c009018212ac1028caf12e502ae0d084ab018232bc102848112ba29240bf800909a20f9451880c5015643b45c441a1818212045248caf12ba00245c184ab040a05fc0048769172505fe00489a913560c044d8415380122e520a2c009170d031e00489ae818312ac82d80c108fe0c842688a4909aa054c0b38317030a0c4c063802b02fe05140d083e504360c9449a8371118d0c9619287e51179086e4a487691265068644d8325110d0516015817f0341031e25580c108fe13540a983130642416c524802b062e05fc10d814500ce12ac23f84d5030a0c5c0b384d114920c84199837f018e258c19289ce818f031c28f433380ce0b24552421b949e03020a2c4ab08fe13540c2831702ce1344524832120b6293c10d833301f205145a0903f17590cce4af83251379086e4dc8bbb037b298c55241538182054c00492f51199062626180d482a70b44060847f14920c8416a8db102a60024484890d122623cc2e581890d52055e33786de82a70b5406081530012147c255847f09a20f9482d821d02ae02cc5b94157a0b612ac23f84d107ca36c428f815701f629248bc866f00122da42e586a905d61b7a0abc21d001202cc598415388fe0c8482d80df08de00245b68067146a2a9407d811e818303040ab8a49089a41dc255841109ae059c1c6905b01bb4f6c64340c182ae416c06e815312622474060924111320fcc92c925d0d0223fa060d05b123a0fcc4a380c1128a061452a893f0b96529c1e98355113103064a386a11186030452a94b1127d03060b3889901824a120a9c0dd02ae054c920821b004a03bc8fc81bd0d6e18f432e8e5301ca222c92e88de837b0adc32e88ef27de) (ReplayFast.packedGroup 6 0xf8c2d38bf081b3038c00d920707ca021c0ab80ab13922e8c10283fd17a60dc45e4401b80360d4c0838313062e05a4043815701c60c0c05580a300c6047406c832f1f12362c6b280df113a165417481890c65036600d810702d2021c05581751259006e06c8107062e05a404380c302ae038c181847f0156028c031801b0b8603dca088943146a040692e8aa481ef278c9e2940f13b9006e0bd89bf1242020c1bf82e9003503660838317010e030c0558ba3040a2f4c5ec8a6d0146170c1f1940e812b02ac4bb408781b2021c04a832f01ee038a043c1c5010e036606c80950186038c23f8101023e05c481f81ad227e18d48db81bd21c609c41a7411f81b2025406180ab173e2e8435094b10a3d040606c80950186055c071810708fe05a4080811f207e06b489f8635236e06f648f8d19123506b60d68b44823f26e497789bc820302540ab80e308fe02ac4d9811f122903de055811d0146365a06cc0d901ee040419780950297038c055811d1975040607b80d9012a038c08381690296165481f810103130ffc23f89fb0c6a44fc93f88f90102228c20c84b08297041c0b480f701b2030c0ab810111360ffc181832f0296018a080c0f72466036207bc0d9012a055c07181010c7e03dc0b88595207e245c78c8b4082e302540ab897481ef11fc23791b70c6a44fc93f80f70b2a298c5a04101820e0c4c0b480d9012a12dc061815701c611fc05580a3023a0404447891f0b2a0bb448b8d8b08324aa41cd8d8c820311bc8db8635227e49fc92280f7933215544a840d98186055c07180ab02e2062431f846b02ea03644bb81bd14ba23945898f1902022bc206cc17101c606240ba863f015603dc0f28f19207e03620f2c769124506f631f8bc71256040478c8b4e81ef02ac0718171031205d4235863f096e055c44889c11e320d044cd866f088e041c071920707ca11fc07b8ed9027209c403086950a8e0d8a0c4c171010f041c189831702d212dc061815701c60c0c34380ab08d605d4495889114ba028c03182ed1aee358c10a92a9058604ec3b482890b12021c1c5417582ae038c23f80ab00ce0dfc0d191b701f618d489f899a82e302540ab80e3020e02ac4d98171122a05a478c903f167d05c604a80ab02ae26cc071847f023f298c8db8c8f167d030e083837d01c5025604a811f25de047c0b883fd012a030c10284b701c6041c0ba8595035a5504497417587fa08140ab81bc823f038c0b892070186055c23f80ab0986006408f90ed112105c604a80c3040a055c08380e302d20c4c0b892ef112e16540d6892f0cf24aec8309297209202a4935829282e3041c0b480950d42030c10283030156249ca588062812b08140ab80e3015605c487583fd012a05d42ca8ad682eb055c0b880e321d6030c903847f0986226c08f80d4812b481c1f283fd21d60d4c5e889c70dea02520b8c0c3040a041c0ab80e308fe02ac0b48185062624ac4a0889b080a1654499817120c20d2420a93211b19047ea7582710d2a1a5c1b992668187038c06183fd02ea081425b815708fe46dc31a913f023e34640d681bc823f038c06183fd21d605d410280ab0146170c08f851e818705d410280e308fe02ac0f2944720c24a5c1a484150152062499080df10560cb4a1d837500c201442b980c31ed60e7c68841e582ea07940838317030a081405580a30b86504428f41e582ea041c0c2820502ae038c23f819b03ca28d40d641e582ae08140ba8107030a066c25b81bd93960e0c954419b97c216544ed418980060f720bac0ab02ae0814071817521d60ff40cd847f0312147a0cdcbd1178e1f944e3417582ae041c055818502ea4184054819b2406271a0bac1750337041c0718117040a055c181847f0156018c0c4c6a1236e18d489f94b1037a270a0bac107030a055c0558bc72472271a0abc157020d04ce1e78da2823f34ac2d38174823b4a948978694820f0024083811f136202ac5bf811d095a16545c482c5288e2e4c5b983a50b4e28c208fc4c301aa02ac004810716fe038c08e9199122636c432980df167a3e2407d846f08722dcc099811e820f041c071811d0312079411a90eb02d6066c43d8635001208f40728f890d5e269211ec00913f62bf20cdc00903360394577903f1309066e0048f89033640fc4d2410781c604740c481e5046a00240558db123820bf408380a3225e362c1e5832f207e2cc211ad0eb02d6002405589a716ce08d457f93970c6a21eca464235801202ac6d8948c83cb130c0f280d4844b12ec33c91c510f6042495d837306ce41a4434884328363014601824d17fd07960c4811d22be002407180ab1b62470417e8107014615cc50a82351ac50626071811d0986062406a8009015628c48cc8db1044a0794004821b01be3e24556421b8012243448285a7074907968cc8db1044a0024945821b061a037c0f242258012241c5b38b3300ce0b220c4c0e3023a0624256944722be46640558db10ca60894004823d08de20ac19684b5166a03ec2aa81a3297e284a11ec4b7001220dc484422580122de45ba8b330b961aa436c411d823a0892099c06124be0c2a08ec4c301aa038c099811d052a0a04055823d053a0aac0d6d03f03590a7600489af25de26aa140c0ab02f608f414e903f00122cc42ca832f07fe2cd420c82808557002481f8b3a853b)))) (q (q (q (ReplayFast.packedGroup 6 0xe746d140c1812a02ac00d92410182036c1bf806110560cb4061943b01b1030e04a80ab010e006c92080c30182036c1bf9203035e02f406340db92524ba449540d981be03e465a8abc818f0dc45e391571789030e4938bd122ae2f3a060c15913890256060801b012a02ac04380c3018e071c44282f9012a02ac00d80870182030c063847f004a19d467693bb272a539443d82bb0c9605341128426818f43ac23f80250cea33b49dd9271110a12b400484bb02d6435c3b8815102aa03bc06380d9082a0f5410184a9038210c4612814d065e20e206cc0c7084e0aec00480e501de0f9444282db0cea009454d8239228a122c2cf86cf0c5630841b39276818f002457f8907166611bc45c40c185a6025604a80c300361aac25680ab01b102560608095010e006c05580c7055e333406d80e3277a18d408a8009080a27ec5b885a3247d045600489fb16d9038e51b93bd0a8e19d40a182f72a96157c071929720c2177401084892229038e01580090b2a10140a288411426168c40182230c05036e9de864d146e19d42408009107e07b45be80db01c64acc93888030aae0d349f58b3281c72d9c2138b7509a2125464240db907e2de433a855f222a200c2ee8b7507f24962063c0c10902021c004801b0156030c666852f277a28dc31a82710bbe26ac4d38437018e27ec0ee40c78f6a1ee44d586752a96157c4a791151006088c2ee8233016e4d746e040c3812a0aba060c095003602ac060814302d6002406380c3291e0b6c04188cc8187050c0b580e307fa030a063c009120e2dec04182db291d030e00481fb121d030606080db25de036c04a80090036031c0a98911199a030c06f8b3b034a03ec2b9822722fd036e04a8009003602ac48392f516f5030604a80870012006c0c592f51219025604380090156025424080c1095a231428f83e5155e2ad42d383a507460e0c55894471559030606083050c7a021c17b85a30d81030600480ab25d22df204ac0950286021c004801b015605ac06084ad292a293428f82db0106086c48340c1801206b4060863d236e4bbc48640c1828605ac00489112472037c0a283fd034902560438009015602544d589a70f6e1ecc20280c1095a147c06d943303ba0e0c0ba40c18012269c97780c6812b02548cc817e812b025400d9193095a07540048115288e03044664115812a006c8c981d50012233428f8087018211f446283e5001249345528b35070650c204ac11500120754343801b012a435c24a944702f20cbc27d81e5a2ae241208ac1d5010e006c08a8095810e002404a890d25de24420eac009003602ac48391b70c7a2df48c9924d166505ee8de817a81ef1a1c06f80f7061e38da08bc46d022e239452e892a838f466416941af92c2299491c88ba810f021c28f41ad80122df48ab8906812b00248db863d249a2cea043c087012a0b5a0c4c96d236e4bfc14d8a9482f7455c1b240958036021c04a80ab12b206145cd80750ff206bc30680a301de4cd4072815795ee340a08bd1bd22ae2c5a07bc1170cba071a04ac2d1010f006ca358095010e03dc0bd8ccd02ae06b42a3856d02d21e341af879482f706240bd8087059e025400d946b038a1e3c56a41c58b2a2f920dec9310f1e25120c4c0f70036021c920818902ae06b40b48772831305ec04382cf0036490404a946b13be1e3c4e640f782f6021c1678095003651ac0c491b7246618d49de80f7177a4ed45d44189810e006c920809528d6062466681ad0a8e15b43dd835f0f8506260bd80870036490404a80f7246626ea0bdc087059e025400d946b01561a1c07b817b031206f40b480a3038a18f44fd878f157d071600d946b248202dc167947919f106f6a3588cf1eda234a0ddc1bb0c7a16544fd8916831305ec920946b031205a465880a3037a18f44fd8974837b10f4693418991263db4447417ba466455c56340f7859e03dc9704087812a006ca358009010e0b548af8ccb16de3db45c240e380120caa043c0ab05aa006c0bd809528d600240c4814301c6120446280a3010e165492e8b348313457ca358009119a46644d483cb288505ee04a801b0156045c16a915f01c6464c060c00924664934598409581820254055801b248205ec0c4925d038a06f40ab41c5925254f45a64189a36e18d49de8acc82f7006ca35802b015627143df8188812b05ec0609157012a18f400d80ab0d4a497435f81c5000e20a454f41c5815606f60b488d0812b030400d9241012906b600d81aba8d600ac0c4c47f0af505ee06080ab059e2b3a0bad447135105c610e8fbe82af006c83c8ccd240e1254308927081c712ec25686ab09be51ac8dd80e30892113c00f802323e60e5c7d4408780361aac3408829010e50b20a5c1ab25a504f699a84c8823f171c1378da0823b11f4a239061252e0d2420a85dd092a4f6c24493bf0042428c37480631d9a456c0c985c6820f504403140f7a2b2125400d842108fa51ac0158169062e0c4c0dc86e9051a117c2b28330810f147c00d86ab095a508430a80870d9d038e35584ad2376113c8f994510bae174c3b1813c81b33334939865321a61b3a061c47f1992006a043c26f0b8d006e00d80c3010e0cbc1a9814a810f041c06180ab01c6021c0ab89c902ea24b415c82a08187006c28f80d90156021c07192070186055c0ea85c303f2) (ReplayFast.packedGroup 6 0x3d493640a9908e02a206dc01b11aa0c4c0618723000e09b465f40c386260c440ae40b580364104061805b15be399c13d86950ac215ac05a80d980362a8c00d925d12f1031e00d92e712c9030e00d80bda0822aca05ac67525f202ae07a91228153006c5594087810e28fc9748a3c810f016c054808710fe2204055954313bd02ae0548087015649745b140ab8152021c00d8bed00b602ac5218bee810f02a402d80b5017a02ac04384730186473426389bd08060fdc4e394a3139d030e92e8aa881570bcc0e894850156196c8fc92d31052098411f808706520c5c24a84a30bae084c06180a3099616c41f289d28187171c2db930b159d02f605a80a914862b9205ac0a9018d02ae24284bf03a21a04177810923f2098c24f944d0a4902a682092e90129021e17a812302c604140af9125063a129c93382290dd6176c05a407b800e3b4a02dc01b00b60e640518087147e01ec45f80bd118501ee03d80a9003629e435294ff14de35f42ed82a925a62942054c01b00f64bbc53b408780b6006c04380c31272251453986a5096602ac23894ff123a02a449840c3810e016c00d8bb1127602f62398a728157016c1cc808700361ae4a5984cb126d021e02d807b1762031a02dc08700b6006c05580bd1272473448e94a329a224c205ed1cf00362352055c925239e24a2043d1d9010d02a695483810ec1021e00d8add0036455c56f405b80b628fc0438a7d22ae2302043d2eb098a006c525405b8036016c0548ae5010e473c57140878036455c5f3405b80b6021c05e801b296602aa05ec4c50186006c5f680bd13aa319c9268b5c817b006c5f6821d01b2167c8db896d06fe480c34480bd0c11036676982ad1a5d030e2d280c3081a3b4c69783b51d95030e00d915715b9016e18180630036016c06180ab098a031e00d8ade8187016c00d894123b22fa2055ca431275016e02d859f25c5025600d8adc80b7006c04a805b015324dc8e7893e80b7021c04a801b02da0c4c18b805b1766006c18b915717ce11d41fb840917be2edc207905f0a86022ca4592f301be0f3202dc05b154a2b8c154813d1e61025618b80c2810f170c00d8095015602a40438c1a812b28fc53491571175021e2e180a30606006c03180ab018e0254181806306260c5c13680870b8e177426440c780360c0c03180ab03720c4c18b85c3014600ac04a826d010e171c2728597264902ae5e68a4317a102562e1809501534ba45e7409581b6169465240878606018c18b826d265e171a02dd2d305c648f200dc01b012a02a423f805b030a437a02dc2d7015202ac23f8087003614bc04a91a704de016ca8b8169092a523c051927106224cd40f7405b8152025423f801b234e18d405580870a5e19d492084bb0146036428f805b01c6031c2d386fb020234aa071d2f5125503660558095015211fc043801b0a5e028c8d3826f0c9a28dc33a92410976036406386fb020241e4903948f01c61254213831124e24acc99a85c70fd5031e05480ab08fe021c00d852f012a031c3f680f6820302a404a847f0036469c1378009062e0c4c03181f12599036600d80a908fe025405580870a5e469c13880d90b464bd408081f881c702a400d809520f21254938948f062202ac051847f234e09bc666808701c6157c28f8c0d0b8d040605580a30152006c23f80870a5e0024083806281ef02ac04a80a3015211fc00d91a704ca18d4666800925a60bcc1459335291e052c0f1811f00c5036623f924101ee4bd406c87910f264b3a07bc0a31122258414b80df1a21036697a925d11ed031e1799485259d030648f92e7168902a604a80ab0152061499140a985ae025405481690902136404380ab0b86028c06084151962031c28f82ff03f2349c2d4832f1771031e04380ab0a3e2b2c00d80950152545c24a80ab0146021c2e18169018e0c4406c86ea818302ac04a80a3010e170c0548169090213641f2801b2482147c07b80c11a5616a42d381c513b5030606089c481ef025404380ab0a3e028c2e1801b248203dc6d185a90b4e066a07bc095015205a404380ab0036196c92080f70202270a07bc095015205a404380ab09021364213851f2a2e125400d80c706221ba4933928d06e609c4a3a40c781464c5a061c5a502e103065e78bc506e229a2054c01b012a490404380ab0152009432e80ef23f2030406180c705ba2322063c17b0311030e077865d0292030c44d92ef112d030e07b89df225a2642060c117162a2f5489689288153030406181150152031a08ac0ab010e028c2e181330a3d041e04a808701560f3c5ee941081c702ac04a80a30036490400483fd062e0c4c08e40a9a466480c0549061158e455c56240c3818202ac04a80a3010e170c00d92410186031c44d82df110d031e06080ab012a028c04385c30036490406380e32892147a071c0870036025492080c7018202ac05185c300120c5c08340c793b2455c4ed40c38182021c05580950b86006c92080c3018e06ec0de40c78156021c21380a3082e20aa061c0c10156025405180870b86002406180c7062e018ca0882751281031e2e1851f079e34aa061c47d0156028c00d808301be0dfc16d806110560cb406186e90dd6115422f8377018e133428f80d9a66a0ad2063c095001212ec5269339062e018c2e3826d02ad030e25c869f091a)) (q (ReplayFast.packedGroup 6 0x93c6ae41c79e6235cc127818c837b06bc0de8ed2835f061406c418d95ee384a05ac0b50113022409040b5816a0634028826b21162c2c5ad40b5837a02d20c6c1bd024206bc0e3818d0b8d071e0288b0b0fe506be2cc809903a2074c09081bd039a4efc99a81dd03aa0c5c0e3801b03fa07fc04b80d90d9612a42299515085206bc61b41d588ba116c14781d483bb30ac71741d5a2ba11620e9c09900364efc99a93e7085206bc79341d1838e06f4090831101b21b2c36281cd03a230cc0e4cd35039238220e8c1210622073404c8c2b14b22ffc59041cd839a30ac5fc82d91abd073620382528393093c69b41c78532014462181fc838b1dfc3fd87531af6095469b41bd8b86048403a86c9258a01440de8247282a003c53f8b5a837b04842e180750d92208c0288385021a06ee072868483731b2441141b58b3a2c7a0d7c1b5035e0fb41fb8bca836b0fe4202840d178106be5ed8403178506b603d8120830700240c187fe83533b940904183835206b40908075030205f40c188230d9206bc108831107ae06d47838f5b04163f7a0dac18102fa0f6a0d7c1ad0352048403a817d0306208c364818115d2267c770824d184e4cfa0d6c0d9035306a43fa8121030205f40c18f1d1fa61a341269556835306040c187a8834b1254989400381ea1b4400184ad08fe14d205ac0b503370c5c69740b5816a04820c6c3170569062e404812083130ed44f6406f80de04820bfcea11cc90486820812081870844061813e82f700245bb417587f20fcc5b6414382863ebc7da85f11f6d050e0a185fb0bea3eea0a1c1431f6104fe81585f90bfe40c2061c5f70c0240ba00ec08901860074003815d1cc23afc1148174803b030c619810f04520072061c311027e030a0a4c1491bcd05e610883152a4105de7329521040e3a1a0bac187246105c6087817102b902e628b80b882e3023c91141638c8628aa0b0d141013502c605881608043122401086ee82c314a45d783ff1795057e2b094ca81b736d434d40d181d2034406d415995c20bac5514157a08200620a9ccf719de10d4656414b8a9627f4592854d1619052612d8ddc828b060c0be80da828717bc7d941418d1a297c6c4413daaba3fa2099c5ed0319048e0468140823f06cc158411d807e0c8a04dc0510135045e02893ca8197032c0bb408980a2022206ac05101a9045600d86f0820b07842a2410180a21d7a07cc01b0fe103de028827c81d3014413f40db80a209da06cc05105ad033602887aa818f014442140c180a24cca057c01b223502a602893de814f014463f409588b61c4a049c811100900ae015827880d701449d9406380363e8202dc5730a0d014600d904100560b3c151402b8056006c8208ade8057410400d802b15c2410402886a10d760252028c051010d014e082809323d50146035904100b6014c00d8051154640fc4bc405ba082018c03580870036016c92288be80c741040318143003600ac43080ae810f4104043405b8036259402d917514a1018e820806b00360b54031889502da2a1c93f869503a615b44db406380b6006c053927f0d2a018c2b6831722ea020447d8a0708820402053c01b150e45d447d4063a4fe1a542b68081054d016e00d811105e2018c33c8a852a92029c18b826504c249fc0408a71115a037c2208cac80a7016c3b34051820a058c1fa805300a203042da815f062202a2060c105059a030402880530ade057c18881b480a709bc1368695231e4dc4934405187ea43a4060805101d2014a060cf9b0d2a09c494640a981521d7405aca611ad502a66b58c071a8501ae00d904115be01ac015801b0441021e00d82a280d7410400d806b15b5018e08882f100c501ae8208c830241018e33c82932a9209940af95790639016e189887b04ca1982015c00900560b5404390412402313406c403b8eba043a015c0b50152016c01d802b0652018c08a82f304ca052a031c0a900b600ec01580b50036030446a80c100b619d487f801b00c6289c03589d48183476402d8329003619d487f9163018215ec22688cf098e0fbc1fd88d308262342060c77324ba1e12031c32900c625ac16d91b70c6a54dc34a823722424392031ca8704f500ae083867525f20bd425395310bb600ac4b5817d26fa27e40d48161062e018c22885c70c1649da01dc0a900b602d425f801b2082030417980f725a647e411d80cd0a66127c414814b04c6099419f803b26a6145408e80c7000e4ffc46a40c7803605b2060d041015202d4060801b11aa006c0638b5d144e294c4ea40c780362b6c35180c70b4a085c543805b018e469c34a848301b603342b1822f01f1036e2a3805b2a6249c463580db0d66447a07cc01b1f263bdc15281cd06fe2672063c01b117e031c52840c1a08202a402d8675016a006c97c82f50d6604f407c831700c6030408b826504de482c770849b09ea0a0c5514117862e0bd4a98867525f2129c2518495234e1a548c78483019a427c2b181610b8e14541ec8116823b018c0e440f985ea08bc18e40c185ea54c433a92f90b321acc25385e50a6633f434a869b04de114497e8161062e1eb42e3406b81f2030403581a2822f0ef405141158d020fa48c793ce820f4cd46354101842a336205ac0b50d0202a402d82f3290a1ba435886b301c603de17986810d2a1a6c132940481c7) (ReplayFast.packedGroup 6 0x3e634687a5070a3622059c121024a2a4c10e80091516047c05980a301f1049608f80f9005a028a08fd041152103e604482bb20822a4407c88c902d2348a07cc2bb20822a440448d2302ce25bc92e80831512252c52040b3995e416c4648a8d081602ca07ac6b302b102d627280b4818b092c0d340ad83fe06a2054c18101e901f60a2818280d302a40c1406780a205ba02bc443024100b652a802d01f2031418280ad00fa047c108905b005a0c84062882500d20024466806722ae015c064406980d200240f2411fa0ee11344ae407d883e00b441280ad20b6006c03e80ff008d03de6248c53041231da056c121005a03dc0a780ad018a209400d929f2a260024076822d1a1503de016814f015a083a06ec18b25e606a2056c02d015a107c1c68cc5018a12ac00d80dd0022047c9799223008208ec218916d0c6218a407b8eff0575047e1c684ab083e006c8eb83bf024a0cd438a92270c1e0b9206ec38d0956107c94f905b24f903160b38a54805b12ac20f802d071a416c4ae844d01ba41da034c00916dd00b607c802d098202dc255841f15ae45646eb83f3158d00b62558321083e006c268905b090200b404288d900d2480c4dd4069810a02dc033835106fe2732016c4ab083e1344240905b016e00b48ab80650c7a375c0df83f3033d00b6004802c80cb512c444402d92ba1204190802d11b200b44ae848109564564a358321083e006c0328b6f170a019c1f98d8101fe3382032c4ab22b251ac190841f0036490405b8085240601946e6402d8956456407c802d01be01a49209157158e1c9c4bf4069805a03e4062402d92ba1204466895d09024904444895d090251ac07c944b11b651ac920895d016e120420f84ab22b2006c31e8cfb1ba603fc944802d00d208a46df406992ba12042558069089e107c52a801b010227e45d9948b02c616dc113811e82c70ef40d283910dd24bcc18a81f8823f3ddc08b408180363622036d03d25e501a609081b909560c8407c801b023e29548ac816701de197403480e51c0238fc0c3816280d30204036819b01be23b445088e30c7a01a4672419b9952066c71f406d932627fc477806d1655047e19080f90cba03bc0048369023d06e620f909b213a4cb41e040a5906202920cdc63d2101065e61c8c77041a314a0cacc4918ee082c61c411f823e070471b41719946326c21a8ca0823f047c3c0409381b2024cabe800d00a22cdc04491e10d921d6c0fe81c6812706542cf817100a22cdc04491e10a421d6c0494195aafa003437b817100a22cdc8f080891aea093c68a418d98b2316c254417f9ab608246d1417180a22cdc6be40f58a6603d208fc24b023e07720aed1871615056625f906b24e1052631886b48287208c044413f815612a2087c05101dd042e15681208113022402882ba805f00bc8aa8fa081d7147485740d58c024042061c143018617f409f40b589da0e3c10d4075a3ea0ef2027c2f72082012e56d801b009e012c6c48bb32916390406f90ed1285013e025801b1b122ecca458e4101be087c44b404b8036362465780a280933124629820718710076007801d0a42302c6c4401d803a14740cc908f00863ddc007804e8077012c024401d8da2003e0288185003a00ec05a801d001e06140288121021603546178c2d1cb601d40878c19064d01d60c28c2d185e048403a80a3024603ac0808ddd2a521b24362940d02b9042e090824304822ecc19340d5824201d400e800f030a3a840c2812101aa1b1c36680eb064e2ff45fd8dc681d7061406a86c70242028c09180c721a230c485c40d582e2048205ac0511296410406a403b82424cb484e868f2af500760cd8051213a061409080751766007401e8149211605fa00ec22f00a242743fc800f030a04845c6801d171a01445d9800b0efa0c440c2812104820f42007c185001e014405a831101d64274090803b00e902d600780a3030a30cc028909d0e52048400d80b5039603ac08586c90772073a085c159093502d60c2805105e21caa01dc10b02fd003e0c2800f062217ac007818500a20c440858121007601d40dc818503dd00ee090807500a21d3ca4c81ba801f048403a80510076423c9968197032a526447e868f09ce003c12380b51586063201dc18503a200ec09041d1830a07420acd04102b103ae5d9803d24464a7c075808d2285042e085872b04810936680812081eb165c0e9405381ea014a002c0f5000905be07a816e847f03d4160423d81ea200a11dc0f505cd009e07a8026847303d4895423781ea192204ac0f50129053607a814c846b03d42f4423381ea16aa113c0f50df9040e07a8102844b03d49c1422381ea1dea110c0f52599086e07a8b60842f03d4959421581ea467a109c0f521c1081607a915a840703d431641fb81ea412a0e9c0f509fd05de16d8176839f074c0e741f9930e04820f8c24b003107be15a8120829305240f782590cf907be756825f1cb905260a48df483c340ec41141dd85660a7c50b41d598aa317460f41d382421dd41038f2d1e4a10d4704418f9b4a063c6cb41cf9efe30a470b40338a1e00cc0e78357256a548a0e8c327024107360ed8c0a837b03d467e85bf09f2162c40140b5816a35646a984351a0502d61048388800f02d40288c3d035e048400381bc812707346a5824f0126382a0e6caf70412))) (q (q (ReplayFast.packedGroup 6 0x27e4051800b024632bc01684ab20b627b40d880ff209a0ea48318203063214840f9822e802b007c008867b0042041400d80148043008c00886810cf60082011c011089e049425584d508aa006c25f811f00460c54371818b207a0372011c125002249042278a49016e00b433f801f00360c64089813d010a3752010c01b013603140594015a7fa19640ff852100dd004600d801109ca07fc920801f002a008c08a86e9004a012429085170a46064c01d80a3027a0084a3580b7010a33ea010c023002213940ff80150dd200840128049032608ba01dc01b20b615e407f8ce7027a00ea024c121003652ea011c01100420c5400a84e503fe06b2010c0150036004427281ff09ce048400f84bf06320c7c0d4818b01ee0bcc0b4852125e62ecc12480a3015e019c2558025207900563ae80110a32067c82d802d195e144428e851b0242007c00d80151b1209140058bb3076a056c0a54015802214740cf84ab0b7632bc920801f002a067c25f8bb3075a0694091948b095201ac0124015833e12ac01680110b7613942718057062a1bb42f2841102dd004600a8011004601a40cf8caf01d900560a2802122a60b6c0bc8021095a007c00d93f5033e416c6d991f302421d748f289590d56490425f801500924bcc6c44049a4aa01240cd40158242005402e91fb03ea007402495611b110086090801b097e01e40108319063e0bcc0b48081266a1b940c580f701ba028c255903c8103007c00d86e709c21ac4012818b01ba2ecc1248067a65200aa010c079033e12ac03380210dda020c18a81cd271e08fc26a402180ce45540cf905b195e490400f801b0172027c35880ab0102085c29f802125e60e6438a8659265204f404281711b9602946dc409f833e019c01884ab003612fc374831500da348a041d05b0dce1c542bc40679de201e400d806700dd01e62df90af0d661b9a033c19f20b612ac6578ef10242006c033831509ae0ed4a5d40678dd21bb435880ab044a14fc11780ff03e5015e00d8d22803f006c23f8675019a007c02b8067044608bc08381a7146e08840de831500de4eac0514067819a08c402bd3bd003e033433a847f003601e402b8495095649c4033864d0caa085c34d836f0146062a033d3bd00ce23f423f86750d36019c0ef857300ae019c9de8079020a1f9c24a918501c218d4041954f0012070488088cc81070b6c17c81a100122334041897280cf01e402b849524e2006c056405780f2006c03380ad00f2006c03381a900ae023c93886b30401019e23f86750d364ef4290810b20f211fc268807901c2007c066801b097e08cc16d80670ac215cc11e80ab0152062c01f903d013e109c1d484a902a200249ae813b12e5027e524809e81530dbc1ea814680cf019c47e93bc80cf4ef400f85210c9a006c23f80e100f241e4268810b04e602a40e982330a66019c25f81ab0a6d02a611984ed0d6603d411e815108d202a40c5803f02d6040c09b410b80f24ef400d84310596333428980a901ee0482082c01b020901e603c847f0cea0cec9de801f019a2924297864b029901e6085847f00f241e433a833b01c2007c25f869b044204fc055853702aa06ae4ab816a827f11fc33a869b019a49c4873884c80f3033424a807924e1042e23f93bd003e0b2c1a3885481c3007c066867508fe088c070833b03790386090801f08fe041c92093bd0cea006c25f81f9031603dc06e8521023a028c09180910d361584255813e815b03840564105895a4fd2070c5970b1606a2033c4bf02aa02b429b85170479007e0c18ccb019a11fc00d818309f206040be801f09e613ac8d381bd00ce488c03740cd8012033400d81052a9e038401680cd020a4904aa781ab0f1207b49198838820b51ac082935d016e006c6ea4105805a067a070c85f0165033633a90fe8183303c609839f182100c663e8031018203340e840c18062043463e4031886600c406080f10e2a03842488287093e00c436a87e681c300c402888688183010c13380f2806300c406081db18fa022444f874f0371030621980c10086038402880f281c300c460440c18182079c0e8852126dd0306018849d092203c438a83c52a6a115422b82910182022460280e11806093c1428c1c81c303c438a8c0f17ee038416340c1aa6a115422b82911882319463682850aa203c438a82c7181d00c6090938f01e21c5422a84490182031c8f08699191631b46388c7518f61a24082810b17ea0d6c0188a1f03b63102085c0c7039504160ec81c317ea041462040c1807e03c438a80c110ba55f40ea40c183aa006c060810b2a6a0c5c0b941d5a71e03c438a845508ae31b41438c7118ca31d42909425039a54d45fa8551052231041ad828511e9074642c80f181e2073e63e805123e9072e40b8c34838f30145fb825d182906fe003808683732fdc60a8257180503c60be843308a6112409081b9182e00fc1c28b37213a4b1c28b837b06964ccc03b811901e2023c624885d041207520dcc05118f9069e0f4869a834b31f404480cd018e2d6a0cfd323035e446203aca7f00e9066e09190b88297066ca4591b901d20de40a5418781d2061a0cdc24b192a42dc2ba41878aea02ca0b7ccfd0b16213c1c6887882c71474021819882b3362461994ba829f164428e85c4828b00b4092c0a30101047e04c85991641) (ReplayFast.packedGroup 6 0xed40c48083016101e6000805f20b60044027816702d2156c2f380790112026c67a8ddb0236019204dc04f01be019404d85ef1bb1002e00084ab0022013c25d80130016028429d82e509822d946ed4007800e04ba011c007004500e6003803881a3001c0cb40cf800e0652023c007008d03360038a5e8197001c2224003800e000a063c0070279031600387a88187001c0c540c1800e527a05fc007188902e60038c3a816f001c36a40b5800e3c72059c00718e5027e0038cd48137001c6e74087800e334202fc007063501760038f3c80af001c80c4033800e3752017c007063100a61068094804b001c18f400b80ba0482000c007004a048400087a51866015a000c025005e001c007803f253e4e3c04a80011baa4044a1281e70a02002c117809f0bda3fa409e80291e7900be003802502b20482012c75d000e00bc63e8c7f0002092c0cf812101f236248cd84cf0776017c046903d212e0094a018149192900be0178087000e067c1cc800118fe31f46c4919b099e0ee41da83bb011a3c748038085212e3fa401990110c32447a043c75d000e067c0908d890d1a00fc1da929f1f42375405f900c805f001c0cf84af024202cc0a0802f152e216c07c402f800e02cc0cf84af0242050418c801d063e16ec04d8d89076a31f40178087009d00be0038001005e40340f580d48167001c108819f0b76026c017819f0eba001204bc007095e085404b864f0da5025e003821503f645ea043c007003a064c0be84af097e1aac9fa82f50da616cc327820503a61b9c873853f0a7a07d4094816c800b001c75e80071b12001c02f8097014e12bc0028bb3022e0584361808716b1001605680970b72017c3b180050166029c043819a800b001c17889f702220014073822e8167017c3b180ad0242025c2dd80a7093e1b0c068807d01d208d4a4580070d06049c09685410d1a0c5414940b18bce299a056c00701560484118868c8157001c09085b92975020e1c694bc80bf02cc02f904103e1017e055805f0106048418a81768107020c09040ab8242020c003949f046102a60038c3e814b001c80b4099800e3e8204bc0072976048204ac0072029024e0a7802d214902260038fe8810f001c63e4085800e4032041c0070d19020600384611b7d01ee00880a3005a013c003802d024208741178fa080bb001ca574051800e1e9200ac0072976001c00a800e808b001c75e403d800e52ea00dc00719cd003e6c48007800e06bc04340079a5e021c0d78bb300a24cac09080070112014403d8385198d001e090875d0036026499a93bf010e00f40ff81fd1866166404b80070452003a003c317000e040495183c308961f6c1d384ed09ca01441b5930f014a1a6a01ec05d00a230f40a1401b810e1d7400d8c330102024c044804501ca093200dcc330102006c02881830112026406c800f091e00f493f869501de001c2b58561038e086a040c0d900a207fc8f68599187a4c3c044829900a205740e240198986007c00c40799c9e39442f78e4a80e7113c94e406f890204e2033c01102ad015e03c8fa0808b043c00dc0870036003a01ec4970db5006e2438089003600f434a918f026e07ac5ad403d810e006c01e83172342075a01ec1210036121c04480510126036436486c5030a0214884813127a2020422e80732ac5006e01e801b01b100f601e808900a221ec8d686950ce607a40f0401b80a21b2c36487f70106006c25280cf20da03cc1e28043006e011494181be808b015c33c869118f1006e36586c501061b2402b80510306084c00d838f078a4a1c022954b0cbe4eba00dc6cb0d8a020c02886c900ae060c109801b0d3a1434033856f000e01bc25e8393095213a4060817b0162132a037c50d0036108c0658d9a80cf143436584870d8a020c32886c900ae01440c1821300361a6c22a845b012a12a42cd839300ce108c0658121299201ba033c01b084900f602b8051030600f422a845b01b202ac0548691042607dc02180f3019e02d439b80668153036401e867300a219e481d80570306022434a856b01c608540548497019e1b3c9958121021a16440da40a980a21a542b98183007a19cc02b80d90ad608d462180e324fe02ac9338455030a01440c1801b016e10b405440ab81b200f433980510cf240ec02b808900ee01cc05580678cea116c22a80510306006c34886cb04261b2407980cf20d602d4310842d00cd02ae34a81eb104500f606c954b090e1a5c943928300ae01440c186cb04261b243628c4301564cac063803d0206033c0569053030a02de84680b5206d02b6981812b22da0e3c21583bc8157552c2438697250e1b243659283003613a480980a98162366a052c45b08aa01440c180db047208541ca40398b6600e43298236813f1564605406d806201b204dc5b9033d003e00780d8810b04d408480d281030204129408380a20eba03cc21114c205fc6c480510112024c6d28083033a139ca808078810702240218807037502065fc81c880f335f41288d7480df34f46cc820b1aa901a60b9807a80cf030c027405d80a247b202bc48702bd01260048360807705d45c1840b16d1008e6e98dcb086a36a2010c03f25e64a7c7e84015811e488c0c34011803600442278015033e06246c440158042004422786810cfe117c22a84632482007c00d84bf002a)) (q (ReplayFast.packedGroup 5 0x1942dc80150ae21f341e083790722466a00dc40907fe01c200bc4af004100360f38007801a003c02a8017000e00a400d80a2802f003403281e30366005c0144055801e003405180150051011e004806c8067002402a400d801a003c019804701164bcc054403fa0b600ba019c00d229e003a006c00f001a00fc217929f012a00cc04080bb0131017624c80a700e900ce04f8209010d006e20e80cb005d005e00d805d0c26029430e80850bda186404a858101fa00cc007801707921eb2003c379000d015e32e805680e711f4017405b87fe002402d404980120102003c007005d000600080488077000401d4071800205ea036c001026501ae000836880d300043fe406780021ffa032c0010455017e000816a80b700045bc405580022e02020c001155d00f600088cc8057000455d4015802a003c020808d0139005600783b9076600b401e8523211e00542178051271e4554015805500b64a2202ac69900e61c52015c001008a031c8f0887500d1005601e842f0772014401e857d271e00540638044802b00f4847857d23ea00548f0862904d200ac060800103b6502c17d80c4807b0ee402090750079005600083b907560ecc02083b7089601542298433039e03440678181011e00541158119251201c4837405587720eac1db84a9014e47d402080b920ea02fa025c077005d0116004803080870594022401d80120072018c001156d000e329807d000500be0048001155900a60008230804b000405e402380022a6a00ec00115710046000817d030202b2005c2f7000300040058121007a30cc0074001801e00040cf800b21a200141da83bb00ce32bc902806b1766522a006c099005202d2005c00d00160474007400d8016000403d800b004600740068025211e030c0b18a39031d0036022800102d2002c011801d012608bc847800d031e010c994819909ca0042006c01d0a424ff40cc800d00210096005822f0047051400040218146003a008c2010185002e000800b001e00fc00884c30976019c0c9802502d2059c94f92f30146024404684ab20b600b499480ff067a012c01083b50312015422482e50026008c032807f1fe2046c0a940218242003c005842f00a1002e00080670326017c0178315001e12ec1148031007e4a7c97980a3011a12ac26a806d08a20084005405f80ce064c017831503b608a40f4801102fa474c5cd819f012e1044058401180220002009c4a90d86004a017c00100ce00bc0c9819103d2079c11481db00be003a02ac17d01d6179c4d0805503f5017e01780310002017c0b38169002212ec0be929f1766048c05184ab00da002c10a80ed00f2) (q (ReplayFast.packedGroup 4 0x19bc00f801d22fe0aa40018044803f11bc06f843b0c72191435084b708de111c24681a3009a48ba009c01b003e004c02291570039005e00a8017001200f49198040802b005401381210816001c10e8c6e804f00fc00d4025802e002401e40178086006a00ac00b028a006a006c01b002a002400682bf150e00f200ac015008a003400491570079003600d80090902059402c80170056014c16d800d242600c200ac00f0039003600d80590012059401581110902005c02982db002a01bc09a803701ae19e4013800d1da9006e0048024802301cc00884d2800b006c04a4001800a000200dc0050b85005e0048066802b120478c91d3008a47fc00e4013950e02ba008c41b005d003e0028120801b011c0274005801a001400b800f019a0142007c015000b003c8688007006a003400b80a3002216e400285bb076a0ee41d693710fc23ddc02e801b013a0234ab0803900261aac022804f043a06da00dd37108a603c440d83df005e006c10c803b0165006e250849f18aa315c1ab818c802b003400b801b01850036032800d0052005400b80330b3202dc30d8084806702ac010401b8b3202da00ac01b002a00b401440158036015401783f30816102400b8adb0b72005482c803280370154017801b00aa00bc205814500b5015601083e50052) (ReplayFast.packedGroup 2 0x801b00120064007806b00ad000600d8121000e01840008021005a002c10e840b01910006090801b0006051400040038242001c001801b005a12ac008800b00be0874025806500c500060008004800700540248017001a006c004802500d2008c07d80130056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29648 : (runProg 6 (evenMask 217) (s29648,get4 s29648 0) p29648).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h6 h8 h14 h16 h23 h29 h30 h42 h64 h72 h78 h86 h87 h92 h93 h106 h128
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u42 (R u14 Z2336 14) 42) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u142 := (R (R (R (R u14 (R (R Z695 u6 6) u13 13) 14) u16 16) u30 30) u46 46)
  have u41 := (R u45 (R u43 (R u42 Z2103 42) 43) 45)
  have u206 := (R u142 Z3451 142)
  have u207 := (R u142 Z3452 142)
  have u212 := (R u142 Z3455 142)
  have u213 := (R u142 Z3456 142)
  have u215 := (R u142 Z3458 142)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u166 := (R Z3679 u216 216)
  have u167 := (R Z3688 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u136 := (R Z3393 u208 208)
  have u140 := (R Z3433 u208 208)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3531 u211 211)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s29648 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4384 u23 23) u87 87),(R Z7776 u30 30),(R u1 Z3 1)⟩,⟨(R (R Z1091 u86 86) u87 87),Z5351,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2063,(R Z6044 u6 6),Z2063,Z2063⟩,⟨Z2859,(R Z7193 u30 30),Z2859,Z2859⟩⟩,⟨⟨(R Z192 u72 72),Z4724,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1360,(R Z5505 u86 86),Z1360,Z1360⟩,⟨(R u107 Z2275 107),(R (R Z6628 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u107 Z3044 107),(R Z7327 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u43 Z531 43),Z5000,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1624 u87 87) u93 93),Z5610,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u49 Z2523 49),(R Z6902 u6 6),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3359,Z7436,Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5234 u23 23) u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1890,Z5769,Z1890,Z1890⟩,⟨(R u49 Z2682 49),(R (R Z7003 u6 6) u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨(R (R Z4068 u23 23) u87 87),(R Z7633 u92 92),(R (R Z4068 u23 23) u87 87),(R (R Z4068 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4456,(R (R Z7816 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1219,Z5389,Z1219,Z1219⟩,⟨Z2092,Z6190,Z2092,Z2092⟩,⟨(R Z2888 u128 128),Z7234,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z4939,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1419,(R (R Z5525 u23 23) u87 87),Z1419,Z1419⟩,⟨(R u109 Z2324 109),Z6741,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 Z3108 45),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R Z588 u16 16) u140 140),Z5028,(R (R Z588 u16 16) u140 140),(R (R Z588 u16 16) u140 140)⟩,⟨Z1678,Z5644,Z1678,Z1678⟩,⟨(R u113 Z2557 113),(R (R (R Z6922 u6 6) u16 16) u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3551,(R (R Z7467 u64 64) u128 128),Z3551,Z3551⟩⟩,⟨⟨(R Z958 u23 23),Z5255,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R (R (R Z1965 u6 6) u46 46) u166 166),Z5794,(R (R (R Z1965 u6 6) u46 46) u166 166),(R (R (R Z1965 u6 6) u46 46) u166 166)⟩,⟨Z2737,(R Z7032 u6 6),Z2737,Z2737⟩,⟨Z4118,(R (R (R Z7659 u30 30) u64 64) u128 128),Z4118,Z4118⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4562,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1301 u93 93),(R (R (R Z5430 u23 23) u86 86) u87 87),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u43 Z2214 43),(R Z6366 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u42 Z2960 42),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u42 Z2960 42),(R u42 Z2960 42)⟩⟩,⟨⟨(R u8 Z372 8),(R Z4962 u86 86),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1437,(R (R Z5554 u23 23) u87 87),Z1437,Z1437⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6777 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R (R (R (R Z3184 u30 30) u46 46) u64 64) u190 190),(R (R (R Z7376 u16 16) u64 64) u128 128),(R (R (R (R Z3184 u30 30) u46 46) u64 64) u190 190),(R (R (R (R Z3184 u30 30) u46 46) u64 64) u190 190)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z5052,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u43 Z1789 43),Z5673,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2616 113),(R Z6944 u6 6),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3765,(R (R Z7545 u64 64) u128 128),Z3765,Z3765⟩⟩,⟨⟨Z996,Z5285,Z996,Z996⟩,⟨Z1992,Z5818,Z1992,Z1992⟩,⟨(R Z2783 u86 86),Z7114,(R Z2783 u86 86),(R Z2783 u86 86)⟩,⟨Z4224,(R (R Z7687 u64 64) u128 128),Z4224,Z4224⟩⟩⟩,⟨⟨⟨Z141,Z4644,Z141,Z141⟩,⟨Z1338,(R Z5479 u86 86),Z1338,Z1338⟩,⟨(R u107 Z2239 107),(R (R Z6490 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2997 u106 106),(R Z7303 u16 16),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u42 Z475 42),Z4981,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R u29 Z1576 29),(R (R Z5580 u23 23) u87 87),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u49 Z2505 49),(R Z6850 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3248,Z7412,Z3248,Z3248⟩⟩,⟨⟨Z776,(R Z5214 u86 86),Z776,Z776⟩,⟨(R Z1859 u164 164),Z5702,(R Z1859 u164 164),(R Z1859 u164 164)⟩,⟨Z2663,(R (R Z6973 u6 6) u30 30),Z2663,Z2663⟩,⟨Z3825,(R Z7593 u92 92),Z3825,Z3825⟩⟩,⟨⟨Z1021,Z5311,Z1021,Z1021⟩,⟨Z2046,Z5848,Z2046,Z2046⟩,⟨Z2834,(R Z7175 u16 16),Z2834,Z2834⟩,⟨(R Z4336 u86 86),(R (R Z7732 u64 64) u128 128),(R Z4336 u86 86),(R Z4336 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4404 u23 23) u87 87),(R Z7782 u30 30),(R u1 Z18 1)⟩,⟨Z1099,Z5360,Z1099,Z1099⟩,⟨(R u8 Z2067 8),(R (R Z6066 u6 6) u30 30),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R (R Z2866 u64 64) u184 184),(R (R Z7201 u64 64) u128 128),(R (R Z2866 u64 64) u184 184),(R (R Z2866 u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4923 u23 23) u87 87),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1397,(R (R Z5509 u23 23) u87 87),Z1397,Z1397⟩,⟨(R u45 Z2303 45),Z6694,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3067,(R Z7332 u16 16),Z3067,Z3067⟩⟩,⟨⟨(R u107 Z548 107),Z5014,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R (R (R Z1648 u16 16) u30 30) u64 64) u160 160),Z5616,(R (R (R (R Z1648 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1648 u16 16) u30 30) u64 64) u160 160)⟩,⟨(R u49 Z2528 49),(R (R Z6907 u6 6) u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3496,(R (R Z7444 u30 30) u92 92),Z3496,Z3496⟩⟩,⟨⟨Z905,Z5239,Z905,Z905⟩,⟨(R u45 Z1904 45),Z5773,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2700 49),(R (R (R (R Z7008 u6 6) u30 30) u64 64) u128 128),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z4082,(R (R Z7642 u64 64) u128 128),Z4082,Z4082⟩⟩⟩,⟨⟨⟨Z35,Z4484,(R (R Z7829 u64 64) u128 128),Z35⟩,⟨Z1245,Z5411,Z1245,Z1245⟩,⟨(R Z2099 u72 72),(R (R Z6230 u64 64) u128 128),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u113 Z2924 113),(R Z7239 u30 30),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z300,Z4944,Z300,Z300⟩,⟨Z1423,(R (R Z5530 u23 23) u87 87),Z1423,Z1423⟩,⟨(R u109 Z2328 109),(R Z6755 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7357 u16 16) u92 92),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z596,Z5033,Z596,Z596⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5649,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2576 49),(R (R Z6927 u6 6) u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3583,Z7484,Z3583,Z3583⟩⟩,⟨⟨(R Z983 u87 87),Z5270,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1973,Z5799,Z1973,Z1973⟩,⟨Z2754,(R Z7044 u30 30),Z2754,Z2754⟩,⟨(R (R Z4198 u23 23) u87 87),(R (R Z7666 u64 64) u128 128),(R (R Z4198 u23 23) u87 87),(R (R Z4198 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4585,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1306 u93 93),(R Z5440 u86 86),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2226 107),(R (R Z6446 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2968,(R (R Z7282 u64 64) u128 128),Z2968,Z2968⟩⟩,⟨⟨(R (R (R u8 (R Z379 u6 6) 8) u16 16) u136 136),(R (R Z4966 u23 23) u87 87),(R (R (R u8 (R Z379 u6 6) 8) u16 16) u136 136),(R (R (R u8 (R Z379 u6 6) 8) u16 16) u136 136)⟩,⟨(R (R (R u29 (R Z1490 u13 13) 29) u30 30) u157 157),(R (R Z5558 u23 23) u87 87),(R (R (R u29 (R Z1490 u13 13) 29) u30 30) u157 157),(R (R (R u29 (R Z1490 u13 13) 29) u30 30) u157 157)⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u64 64) u176 176),Z6788,(R (R (R (R Z2458 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2458 u16 16) u46 46) u64 64) u176 176)⟩,⟨Z3202,(R Z7386 u16 16),Z3202,Z3202⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u143 143),Z5056,(R (R (R Z748 u13 13) u16 16) u143 143),(R (R (R Z748 u13 13) u16 16) u143 143)⟩,⟨(R u107 Z1815 107),Z5680,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2645,(R Z6959 u6 6),Z2645,Z2645⟩,⟨Z3793,Z7567,Z3793,Z3793⟩⟩,⟨⟨Z1001,Z5291,Z1001,Z1001⟩,⟨Z1996,Z5822,Z1996,Z1996⟩,⟨Z2787,(R Z7133 u92 92),Z2787,Z2787⟩,⟨Z4244,(R Z7695 u92 92),Z4244,Z4244⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4656,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1342,(R Z5485 u86 86),Z1342,Z1342⟩,⟨(R u43 (R u42 Z2243 42) 43),(R (R Z6530 u64 64) u128 128),(R u43 (R u42 Z2243 42) 43),(R u43 (R u42 Z2243 42) 43)⟩,⟨(R u43 Z3009 43),(R Z7308 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z499,Z4986,Z499,Z499⟩,⟨(R u29 Z1584 29),(R (R Z5584 u23 23) u87 87),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u113 Z2509 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3260 u128 128),Z7421,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z822,(R Z5219 u86 86),Z822,Z822⟩,⟨Z1870,Z5754,Z1870,Z1870⟩,⟨Z2668,(R Z6980 u6 6),Z2668,Z2668⟩,⟨Z3854,(R Z7599 u30 30),Z3854,Z3854⟩⟩,⟨⟨Z1028,(R (R Z5327 u23 23) u87 87),Z1028,Z1028⟩,⟨Z2051,Z5864,Z2051,Z2051⟩,⟨(R Z2838 u87 87),(R (R Z7179 u16 16) u30 30),(R Z2838 u87 87),(R Z2838 u87 87)⟩,⟨(R Z4352 u86 86),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R Z4352 u86 86),(R Z4352 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4408 u23 23) u87 87),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1201,Z5374,Z1201,Z1201⟩,⟨Z2077,(R Z6078 u6 6),Z2077,Z2077⟩,⟨Z2872,Z7219,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z227 65),Z4929,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1410 u92 92),(R (R Z5516 u23 23) u87 87),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2314 109),(R (R Z6715 u6 6) u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3080,(R Z7339 u16 16),Z3080,Z3080⟩⟩,⟨⟨(R u107 Z557 107),Z5019,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1653,Z5624,Z1653,Z1653⟩,⟨(R u113 Z2549 113),(R Z6913 u6 6),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3505,(R (R (R Z7452 u64 64) u92 92) u128 128),Z3505,Z3505⟩⟩,⟨⟨Z923,Z5244,Z923,Z923⟩,⟨(R u109 Z1925 109),Z5784,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2714 113),(R Z7014 u6 6),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z4090,(R Z7647 u92 92),Z4090,Z4090⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4508,Z7843,(R u1 Z44 1)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z5421 u23 23) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6244 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2937 113),(R (R Z7248 u30 30) u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4950,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1427,(R (R Z5544 u23 23) u87 87),Z1427,Z1427⟩,⟨(R (R Z2381 u78 78) u106 106),(R Z6765 u16 16),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨(R u109 Z3143 109),(R (R Z7362 u16 16) u30 30),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z612 u92 92),Z5039,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1754,Z5663,Z1754,Z1754⟩,⟨(R u49 Z2588 49),(R Z6933 u6 6),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3633,Z7507,Z3633,Z3633⟩⟩,⟨⟨(R Z988 u87 87),Z5276,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1981,Z5808,Z1981,Z1981⟩,⟨Z2763,(R Z7055 u16 16),Z2763,Z2763⟩,⟨Z4208,Z7674,Z4208,Z4208⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4604,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1311,(R Z5449 u86 86),Z1311,Z1311⟩,⟨(R u107 Z2230 107),(R Z6456 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2983,(R (R Z7291 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4971 u23 23) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R Z5565 u23 23) u87 87),(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨(R Z2482 u128 128),(R Z6809 u30 30),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3206 u128 128),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z753,Z5199,Z753,Z753⟩,⟨Z1833,Z5686,Z1833,Z1833⟩,⟨Z2650,(R Z6963 u6 6),Z2650,Z2650⟩,⟨Z3799,Z7576,Z3799,Z3799⟩⟩,⟨⟨Z1005,Z5297,Z1005,Z1005⟩,⟨(R Z2018 u167 167),Z5833,(R Z2018 u167 167),(R Z2018 u167 167)⟩,⟨(R Z2810 u23 23),(R Z7141 u30 30),(R Z2810 u23 23),(R Z2810 u23 23)⟩,⟨Z4252,(R Z7703 u30 30),Z4252,Z4252⟩⟩⟩,⟨⟨⟨Z177,Z4702,Z177,Z177⟩,⟨Z1352,(R Z5491 u86 86),Z1352,Z1352⟩,⟨(R u43 Z2247 43),(R Z6574 u30 30),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3021,(R Z7314 u16 16),Z3021,Z3021⟩⟩,⟨⟨(R Z509 u106 106),Z4990,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1604,Z5590,Z1604,Z1604⟩,⟨(R u113 Z2513 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3317,(R Z7425 u30 30),Z3317,Z3317⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R Z5223 u23 23) u87 87),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1880,Z5759,Z1880,Z1880⟩,⟨Z2673,(R Z6984 u6 6),Z2673,Z2673⟩,⟨Z3906,(R (R (R Z7604 u30 30) u64 64) u128 128),Z3906,Z3906⟩⟩,⟨⟨(R Z1037 u92 92),(R (R Z5336 u23 23) u87 87),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2055,Z5871,Z2055,Z2055⟩,⟨Z2843,(R Z7184 u16 16),Z2843,Z2843⟩,⟨(R Z4366 u86 86),(R (R (R Z7753 u64 64) u92 92) u128 128),(R Z4366 u86 86),(R Z4366 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4418 u23 23) u87 87),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u8 Z1215 8),Z5380,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2083,Z6148,Z2083,Z2083⟩,⟨Z2879,Z7227,Z2879,Z2879⟩⟩,⟨⟨(R u65 Z239 65),Z4934,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1415,(R (R Z5520 u23 23) u87 87),Z1415,Z1415⟩,⟨(R u109 Z2319 109),(R (R (R Z6730 u6 6) u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3102 u92 92),(R (R Z7344 u16 16) u30 30),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z573,Z5024,Z573,Z573⟩,⟨(R (R Z1673 u92 92) u128 128),Z5631,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2553 113),(R (R Z6918 u6 6) u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3525,(R Z7457 u30 30),Z3525,Z3525⟩⟩,⟨⟨(R Z932 u86 86),Z5249,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1943,Z5788,Z1943,Z1943⟩,⟨(R u113 Z2725 113),(R Z7023 u6 6),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z4104,(R Z7654 u30 30),Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4554,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1255 29),(R (R (R Z5426 u23 23) u86 86) u87 87),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R (R u42 (R Z2177 u41 41) 42) u46 46) u170 170),(R Z6314 u30 30),(R (R (R u42 (R Z2177 u41 41) 42) u46 46) u170 170),(R (R (R u42 (R Z2177 u41 41) 42) u46 46) u170 170)⟩,⟨(R u42 Z2952 42),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u42 Z2952 42),(R u42 Z2952 42)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R Z4957 u86 86),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1431,(R (R Z5549 u23 23) u87 87),Z1431,Z1431⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6769 u16 16) u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R (R (R Z3179 u46 46) u64 64) u190 190),(R (R Z7366 u16 16) u30 30),(R (R (R Z3179 u46 46) u64 64) u190 190),(R (R (R Z3179 u46 46) u64 64) u190 190)⟩⟩,⟨⟨(R Z616 u92 92),Z5048,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R Z1779 u106 106),Z5669,(R Z1779 u106 106),(R Z1779 u106 106)⟩,⟨(R u113 Z2605 113),(R (R Z6937 u6 6) u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3649,(R (R (R Z7530 u64 64) u92 92) u128 128),Z3649,Z3649⟩⟩,⟨⟨Z992,Z5281,Z992,Z992⟩,⟨Z1988,Z5812,Z1988,Z1988⟩,⟨Z2774,(R Z7086 u30 30),Z2774,Z2774⟩,⟨Z4216,(R (R Z7681 u64 64) u128 128),Z4216,Z4216⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4620,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1321,(R Z5453 u86 86),Z1321,Z1321⟩,⟨(R u107 Z2235 107),Z6474,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z2993 u106 106),(R Z7295 u16 16),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨Z459,(R (R Z4976 u23 23) u87 87),Z459,Z459⟩,⟨(R (R Z1571 u78 78) u86 86),(R (R Z5571 u23 23) u87 87),(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨(R Z2486 u128 128),(R (R Z6828 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R (R Z3232 u64 64) u191 191),Z7399,(R (R Z3232 u64 64) u191 191),(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨Z772,(R Z5209 u86 86),Z772,Z772⟩,⟨Z1850,Z5698,Z1850,Z1850⟩,⟨Z2654,(R Z6969 u6 6),Z2654,Z2654⟩,⟨Z3813,Z7584,Z3813,Z3813⟩⟩,⟨⟨Z1009,Z5307,Z1009,Z1009⟩,⟨Z2032,Z5837,Z2032,Z2032⟩,⟨Z2819,(R (R Z7169 u64 64) u128 128),Z2819,Z2819⟩,⟨Z4296,Z7709,Z4296,Z4296⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4712,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1356 u92 92),(R Z5500 u86 86),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2251 43),(R Z6588 u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3035 107),(R Z7321 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u43 Z519 43),Z4995,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1619 u87 87) u93 93),Z5596,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u113 Z2517 113),(R (R Z6885 u6 6) u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3328,Z7432,Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5230 u23 23) u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1886,Z5764,Z1886,Z1886⟩,⟨Z2677,(R (R Z6997 u6 6) u92 92),Z2677,Z2677⟩,⟨Z4060,(R (R Z7617 u64 64) u128 128),Z4060,Z4060⟩⟩,⟨⟨Z1042,Z5343,Z1042,Z1042⟩,⟨(R u8 Z2059 8),(R Z6036 u6 6),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2850,Z7189,Z2850,Z2850⟩,⟨(R (R Z4374 u23 23) u87 87),(R Z7763 u92 92),(R (R Z4374 u23 23) u87 87),(R (R Z4374 u23 23) u87 87)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4388 u23 23) u87 87),(R Z7777 u30 30),(R u1 Z4 1)⟩,⟨(R (R Z1093 u86 86) u93 93),Z5354,(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨(R u8 Z2064 8),(R Z6058 u6 6),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R Z2863 u184 184),Z7196,(R Z2863 u184 184),(R Z2863 u184 184)⟩⟩,⟨⟨(R Z193 u72 72),Z4728,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1361,(R Z5506 u86 86),Z1361,Z1361⟩,⟨(R u107 Z2276 107),Z6638,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3045 107),(R Z7328 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z542 107),Z5001,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1625,Z5613,Z1625,Z1625⟩,⟨(R u49 Z2525 49),(R Z6904 u6 6),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3488,Z7440,Z3488,Z3488⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5235,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u45 Z1892 45),Z5770,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2687 49),(R (R Z7005 u6 6) u30 30),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z4070,Z7635,Z4070,Z4070⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4474,Z7818,(R u65 Z31 65)⟩,⟨(R u8 Z1220 8),Z5392,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2096,(R Z6198 u30 30),Z2096,Z2096⟩,⟨(R Z2892 u128 128),Z7236,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),Z4940,(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨Z1420,(R (R Z5527 u23 23) u87 87),Z1420,Z1420⟩,⟨(R u109 Z2325 109),Z6746,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 Z3113 45),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R (R Z590 u16 16) u140 140),Z5029,(R (R Z590 u16 16) u140 140),(R (R Z590 u16 16) u140 140)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5646,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2558 113),(R (R (R Z6923 u6 6) u16 16) u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3553,Z7468,Z3553,Z3553⟩⟩,⟨⟨(R Z959 u23 23),Z5257,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R (R (R Z1967 u6 6) u46 46) u166 166),Z5795,(R (R (R Z1967 u6 6) u46 46) u166 166),(R (R (R Z1967 u6 6) u46 46) u166 166)⟩,⟨Z2748,(R (R (R Z7033 u6 6) u64 64) u128 128),Z2748,Z2748⟩,⟨Z4120,Z7660,Z4120,Z4120⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4572,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1302 u93 93),(R Z5431 u86 86),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u43 Z2223 43),(R Z6412 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u42 Z2962 42),Z7268,(R u42 Z2962 42),(R u42 Z2962 42)⟩⟩,⟨⟨(R (R (R u8 (R Z375 u6 6) 8) u16 16) u136 136),(R Z4963 u86 86),(R (R (R u8 (R Z375 u6 6) 8) u16 16) u136 136),(R (R (R u8 (R Z375 u6 6) 8) u16 16) u136 136)⟩,⟨Z1439,(R (R Z5555 u23 23) u87 87),Z1439,Z1439⟩,⟨Z2435,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2435,Z2435⟩,⟨Z3189,(R Z7379 u16 16),Z3189,Z3189⟩⟩,⟨⟨Z724,Z5053,Z724,Z724⟩,⟨(R u43 Z1792 43),Z5675,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2617 113),(R (R (R Z6945 u6 6) u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3767,Z7546,Z3767,Z3767⟩⟩,⟨⟨Z998,Z5288,Z998,Z998⟩,⟨Z1993,Z5819,Z1993,Z1993⟩,⟨(R Z2784 u86 86),(R (R Z7117 u64 64) u128 128),(R Z2784 u86 86),(R Z2784 u86 86)⟩,⟨Z4226,(R (R Z7688 u30 30) u92 92),Z4226,Z4226⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z4645,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1339,(R Z5480 u86 86),Z1339,Z1339⟩,⟨(R u107 Z2240 107),(R (R Z6492 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2998 u106 106),(R Z7305 u16 16),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u42 (R u14 Z477 14) 42),Z4982,(R u42 (R u14 Z477 14) 42),(R u42 (R u14 Z477 14) 42)⟩,⟨Z1578,(R (R Z5581 u23 23) u87 87),Z1578,Z1578⟩,⟨(R u113 Z2506 113),(R Z6851 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3250,(R Z7413 u92 92),Z3250,Z3250⟩⟩,⟨⟨Z809,(R Z5215 u86 86),Z809,Z809⟩,⟨(R Z1862 u164 164),Z5705,(R Z1862 u164 164),(R Z1862 u164 164)⟩,⟨Z2665,(R Z6974 u6 6),Z2665,Z2665⟩,⟨Z3842,(R Z7595 u92 92),Z3842,Z3842⟩⟩,⟨⟨Z1022,Z5312,Z1022,Z1022⟩,⟨Z2048,Z5849,Z2048,Z2048⟩,⟨(R Z2835 u87 87),(R Z7176 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩,⟨(R Z4340 u86 86),(R (R Z7733 u30 30) u92 92),(R Z4340 u86 86),(R Z4340 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4405 u23 23) u87 87),(R Z7783 u30 30),(R u65 Z19 65)⟩,⟨Z1102,Z5361,Z1102,Z1102⟩,⟨(R u8 Z2068 8),(R Z6070 u6 6),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2867,Z7215,Z2867,Z2867⟩⟩,⟨⟨(R u65 Z221 65),Z4924,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1407 u92 92),(R (R Z5511 u23 23) u87 87),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2309 45),(R (R Z6698 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R Z3073 u64 64) u188 188),(R (R Z7333 u16 16) u92 92),(R (R Z3073 u64 64) u188 188),(R (R Z3073 u64 64) u188 188)⟩⟩,⟨⟨(R u107 Z551 107),Z5016,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R (R Z1649 u16 16) u30 30) u64 64) u160 160),Z5621,(R (R (R (R Z1649 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1649 u16 16) u30 30) u64 64) u160 160)⟩,⟨(R u49 Z2529 49),(R (R Z6908 u6 6) u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3498,(R Z7445 u92 92),Z3498,Z3498⟩⟩,⟨⟨Z906,Z5240,Z906,Z906⟩,⟨Z1913,Z5779,Z1913,Z1913⟩,⟨(R u113 Z2708 113),(R Z7009 u6 6),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z4084,(R (R Z7643 u30 30) u92 92),Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4496,Z7833,(R u1 Z37 1)⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),Z5415,(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨(R Z2100 u72 72),(R (R Z6232 u64 64) u128 128),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u113 Z2928 113),Z7244,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u8 Z309 8),Z4945,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1424,(R (R Z5531 u23 23) u87 87),Z1424,Z1424⟩,⟨(R u109 Z2357 109),Z6761,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 Z3134 109),(R (R Z7358 u16 16) u92 92),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z602,Z5034,Z602,Z602⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5650,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2579 49),(R (R Z6928 u6 6) u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3585,(R (R Z7485 u64 64) u128 128),Z3585,Z3585⟩⟩,⟨⟨(R Z984 u87 87),Z5273,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1976,Z5800,Z1976,Z1976⟩,⟨Z2755,(R (R Z7052 u64 64) u128 128),Z2755,Z2755⟩,⟨(R (R Z4200 u23 23) u87 87),Z7667,(R (R Z4200 u23 23) u87 87),(R (R Z4200 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4587,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1307,(R Z5442 u86 86),Z1307,Z1307⟩,⟨(R u107 Z2227 107),(R (R Z6448 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2973,(R (R Z7286 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨Z406,(R (R Z4967 u23 23) u87 87),Z406,Z406⟩,⟨(R (R (R u29 (R Z1491 u13 13) 29) u30 30) u157 157),(R (R Z5562 u23 23) u87 87),(R (R (R u29 (R Z1491 u13 13) 29) u30 30) u157 157),(R (R (R u29 (R Z1491 u13 13) 29) u30 30) u157 157)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u64 64) u176 176),(R (R Z6792 u64 64) u128 128),(R (R (R (R Z2459 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2459 u16 16) u46 46) u64 64) u176 176)⟩,⟨Z3203,(R (R (R Z7387 u16 16) u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R (R Z749 u16 16) u143 143),(R (R Z5194 u23 23) u87 87),(R (R Z749 u16 16) u143 143),(R (R Z749 u16 16) u143 143)⟩,⟨(R u107 Z1819 107),Z5682,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2646,(R Z6960 u6 6),Z2646,Z2646⟩,⟨Z3794,(R Z7568 u92 92),Z3794,Z3794⟩⟩,⟨⟨Z1002,Z5294,Z1002,Z1002⟩,⟨Z2006,Z5828,Z2006,Z2006⟩,⟨Z2795,(R Z7138 u30 30),Z2795,Z2795⟩,⟨Z4246,(R (R (R Z7696 u64 64) u92 92) u128 128),Z4246,Z4246⟩⟩⟩,⟨⟨⟨Z161,Z4696,Z161,Z161⟩,⟨Z1343,(R Z5486 u86 86),Z1343,Z1343⟩,⟨(R u43 (R u42 Z2244 42) 43),(R (R Z6532 u64 64) u128 128),(R u43 (R u42 Z2244 42) 43),(R u43 (R u42 Z2244 42) 43)⟩,⟨(R u43 Z3011 43),(R Z7309 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z506 u78 78),Z4987,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u29 Z1585 29),(R (R Z5585 u23 23) u87 87),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u113 Z2510 113),Z6863,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3261 u128 128),(R (R Z7422 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R Z5220 u86 86),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1875,Z5756,Z1875,Z1875⟩,⟨Z2669,(R (R (R Z6981 u6 6) u64 64) u128 128),Z2669,Z2669⟩,⟨Z3855,(R Z7600 u30 30),Z3855,Z3855⟩⟩,⟨⟨Z1031,(R (R Z5328 u23 23) u87 87),Z1031,Z1031⟩,⟨Z2052,Z5865,Z2052,Z2052⟩,⟨(R Z2839 u87 87),(R Z7180 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩,⟨(R Z4354 u86 86),(R Z7744 u92 92),(R Z4354 u86 86),(R Z4354 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4412 u23 23) u87 87),(R Z7792 u30 30),(R u65 Z23 65)⟩,⟨Z1212,Z5375,Z1212,Z1212⟩,⟨Z2078,(R Z6086 u6 6),Z2078,Z2078⟩,⟨Z2873,Z7223,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z231 65),Z4930,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1411 u92 92),(R (R Z5517 u23 23) u87 87),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2315 109),(R Z6719 u6 6),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3099 u128 128),(R Z7341 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u107 Z558 107),Z5020,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1654,Z5625,Z1654,Z1654⟩,⟨(R u113 Z2550 113),(R Z6915 u6 6),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3506,(R Z7454 u30 30),Z3506,Z3506⟩⟩,⟨⟨Z924,Z5245,Z924,Z924⟩,⟨(R u109 Z1930 109),Z5785,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2718 113),(R (R (R Z7015 u6 6) u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z4092,(R Z7648 u92 92),Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4509,(R (R Z7847 u64 64) u128 128),(R u1 Z45 1)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R (R Z5422 u23 23) u86 86) u87 87),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6248 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2942,(R Z7251 u92 92),Z2942,Z2942⟩⟩,⟨⟨(R Z348 u72 72),(R (R (R Z4952 u23 23) u86 86) u87 87),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1428,(R (R Z5546 u23 23) u87 87),Z1428,Z1428⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6766 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3145 109),(R (R Z7363 u16 16) u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z613,Z5040,Z613,Z613⟩,⟨Z1769,Z5664,Z1769,Z1769⟩,⟨(R u113 Z2602 113),(R Z6934 u6 6),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3637,(R (R Z7511 u64 64) u128 128),Z3637,Z3637⟩⟩,⟨⟨Z989,Z5277,Z989,Z989⟩,⟨Z1982,Z5809,Z1982,Z1982⟩,⟨Z2768,(R Z7056 u16 16),Z2768,Z2768⟩,⟨Z4213,Z7675,Z4213,Z4213⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4608,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1315,(R Z5450 u86 86),Z1315,Z1315⟩,⟨(R u107 Z2232 107),(R Z6458 u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2985,(R (R Z7292 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4972 u23 23) u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R Z5568 u23 23) u87 87),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨Z2483,(R Z6819 u92 92),Z2483,Z2483⟩,⟨(R Z3207 u128 128),(R (R (R Z7394 u16 16) u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z755,Z5206,Z755,Z755⟩,⟨Z1837,Z5688,Z1837,Z1837⟩,⟨Z2651,(R Z6964 u6 6),Z2651,Z2651⟩,⟨Z3800,(R (R Z7577 u64 64) u128 128),Z3800,Z3800⟩⟩,⟨⟨Z1006,Z5304,Z1006,Z1006⟩,⟨(R Z2021 u167 167),Z5834,(R Z2021 u167 167),(R Z2021 u167 167)⟩,⟨Z2815,(R Z7143 u30 30),Z2815,Z2815⟩,⟨(R (R Z4260 u23 23) u87 87),(R (R (R Z7704 u30 30) u64 64) u128 128),(R (R Z4260 u23 23) u87 87),(R (R Z4260 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨Z181,Z4703,Z181,Z181⟩,⟨Z1353,(R Z5492 u86 86),Z1353,Z1353⟩,⟨(R u43 Z2248 43),(R Z6578 u30 30),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3028 107),(R Z7315 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4992,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1605,Z5591,Z1605,Z1605⟩,⟨(R u113 Z2514 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3322,Z7426,Z3322,Z3322⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R (R Z5225 u23 23) u87 87),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1882,Z5760,Z1882,Z1882⟩,⟨Z2674,(R Z6988 u6 6),Z2674,Z2674⟩,⟨Z4054,Z7608,Z4054,Z4054⟩⟩,⟨⟨(R Z1039 u92 92),(R (R Z5338 u23 23) u87 87),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u8 Z2056 8),Z5872,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2844,(R Z7185 u16 16),Z2844,Z2844⟩,⟨(R Z4368 u86 86),(R Z7755 u92 92),(R Z4368 u86 86),(R Z4368 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4420 u23 23) u87 87),Z7797,(R u65 Z27 65)⟩,⟨Z1216,Z5381,Z1216,Z1216⟩,⟨Z2086,(R (R Z6168 u64 64) u128 128),Z2086,Z2086⟩,⟨Z2882,(R Z7228 u92 92),Z2882,Z2882⟩⟩,⟨⟨Z244,Z4935,Z244,Z244⟩,⟨Z1416,(R (R Z5522 u23 23) u87 87),Z1416,Z1416⟩,⟨(R u109 Z2320 109),Z6731,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7347 u16 16),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z579,Z5025,Z579,Z579⟩,⟨(R (R Z1674 u92 92) u128 128),Z5636,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2554 113),(R (R Z6919 u6 6) u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3545,(R Z7459 u30 30),Z3545,Z3545⟩⟩,⟨⟨Z933,Z5250,Z933,Z933⟩,⟨Z1944,Z5789,Z1944,Z1944⟩,⟨(R u113 Z2726 113),(R (R (R Z7026 u6 6) u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z4108,(R Z7655 u30 30),Z4108,Z4108⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4556,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1278,(R (R (R Z5427 u23 23) u86 86) u87 87),Z1278,Z1278⟩,⟨(R (R (R u42 (R Z2178 u41 41) 42) u46 46) u170 170),(R Z6316 u30 30),(R (R (R u42 (R Z2178 u41 41) 42) u46 46) u170 170),(R (R (R u42 (R Z2178 u41 41) 42) u46 46) u170 170)⟩,⟨(R u42 Z2956 42),(R Z7260 u30 30),(R u42 Z2956 42),(R u42 Z2956 42)⟩⟩,⟨⟨(R u8 Z359 8),(R Z4958 u86 86),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1432,(R (R Z5550 u23 23) u87 87),Z1432,Z1432⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6770 u16 16) u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R (R (R (R Z3181 u30 30) u46 46) u64 64) u190 190),(R (R Z7368 u16 16) u30 30),(R (R (R (R Z3181 u30 30) u46 46) u64 64) u190 190),(R (R (R (R Z3181 u30 30) u46 46) u64 64) u190 190)⟩⟩,⟨⟨(R Z617 u92 92),Z5049,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1780,Z5670,Z1780,Z1780⟩,⟨(R u113 Z2612 113),(R Z6938 u6 6),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3665,(R Z7531 u30 30),Z3665,Z3665⟩⟩,⟨⟨Z993,Z5282,Z993,Z993⟩,⟨Z1989,Z5813,Z1989,Z1989⟩,⟨Z2777,Z7091,Z2777,Z2777⟩,⟨Z4218,Z7682,Z4218,Z4218⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4632,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1322,(R Z5476 u86 86),Z1322,Z1322⟩,⟨(R u107 Z2236 107),Z6476,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2994,(R Z7296 u16 16),Z2994,Z2994⟩⟩,⟨⟨(R u42 (R u14 Z466 14) 42),(R (R Z4977 u23 23) u87 87),(R u42 (R u14 Z466 14) 42),(R u42 (R u14 Z466 14) 42)⟩,⟨Z1572,(R (R Z5577 u23 23) u87 87),Z1572,Z1572⟩,⟨(R u49 Z2490 49),(R Z6840 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3234 u64 64) u191 191),Z7403,(R (R Z3234 u64 64) u191 191),(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨Z773,(R Z5210 u86 86),Z773,Z773⟩,⟨Z1853,Z5699,Z1853,Z1853⟩,⟨Z2659,(R (R (R Z6970 u6 6) u64 64) u128 128),Z2659,Z2659⟩,⟨Z3817,(R (R Z7587 u64 64) u128 128),Z3817,Z3817⟩⟩,⟨⟨Z1016,Z5308,Z1016,Z1016⟩,⟨Z2041,Z5843,Z2041,Z2041⟩,⟨Z2821,(R (R Z7171 u64 64) u128 128),Z2821,Z2821⟩,⟨(R (R (R Z4316 u23 23) u86 86) u87 87),(R (R Z7711 u64 64) u128 128),(R (R (R Z4316 u23 23) u86 86) u87 87),(R (R (R Z4316 u23 23) u86 86) u87 87)⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4716,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1357 u92 92),(R Z5502 u86 86),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2252 43),(R Z6594 u30 30),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3037 107),(R (R Z7322 u16 16) u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u43 Z522 43),Z4997,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1620 u87 87) u93 93),Z5597,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2518 113),(R (R Z6892 u6 6) u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3351,(R (R Z7433 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5231 u23 23) u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1887,Z5765,Z1887,Z1887⟩,⟨Z2679,(R (R Z6999 u6 6) u92 92),Z2679,Z2679⟩,⟨(R Z4062 u86 86),Z7628,(R Z4062 u86 86),(R Z4062 u86 86)⟩⟩,⟨⟨(R Z1065 u23 23),Z5348,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2060,(R (R Z6038 u6 6) u16 16),Z2060,Z2060⟩,⟨Z2852,Z7190,Z2852,Z2852⟩,⟨(R (R Z4376 u23 23) u87 87),(R (R (R Z7765 u64 64) u92 92) u128 128),(R (R Z4376 u23 23) u87 87),(R (R Z4376 u23 23) u87 87)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4392 u23 23) u87 87),(R Z7778 u30 30),(R u1 Z8 1)⟩,⟨(R (R Z1094 u87 87) u93 93),Z5355,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u8 Z2065 8),(R (R Z6062 u6 6) u92 92),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R (R Z2864 u64 64) u184 184),Z7198,(R (R Z2864 u64 64) u184 184),(R (R Z2864 u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z206 1),Z4732,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1362,(R Z5507 u86 86),Z1362,Z1362⟩,⟨(R u107 Z2277 107),(R (R Z6650 u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3047,(R Z7330 u16 16),Z3047,Z3047⟩⟩,⟨⟨(R u107 Z545 107),Z5012,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1630,Z5614,Z1630,Z1630⟩,⟨(R u49 Z2526 49),(R Z6905 u6 6),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3491,Z7442,Z3491,Z3491⟩⟩,⟨⟨Z883,Z5237,Z883,Z883⟩,⟨(R u45 Z1898 45),Z5771,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2688 49),(R (R Z7006 u6 6) u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z4074,Z7639,Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4476,(R (R Z7822 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u8 Z1221 8),Z5396,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2097 u72 72),Z6206,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2893,(R (R Z7237 u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4942,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1421,(R (R Z5528 u23 23) u87 87),Z1421,Z1421⟩,⟨(R u109 Z2326 109),(R (R Z6747 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7354 u16 16) u92 92),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R Z591 u16 16) u140 140),Z5031,(R (R Z591 u16 16) u140 140),(R (R Z591 u16 16) u140 140)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5647,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2574,(R (R Z6924 u6 6) u16 16),Z2574,Z2574⟩,⟨Z3581,(R (R Z7473 u64 64) u128 128),Z3581,Z3581⟩⟩,⟨⟨Z960,Z5268,Z960,Z960⟩,⟨(R (R (R Z1969 u6 6) u46 46) u166 166),Z5797,(R (R (R Z1969 u6 6) u46 46) u166 166),(R (R (R Z1969 u6 6) u46 46) u166 166)⟩,⟨Z2749,(R (R (R Z7036 u6 6) u64 64) u128 128),Z2749,Z2749⟩,⟨(R Z4194 u86 86),Z7663,(R Z4194 u86 86),(R Z4194 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4582,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1304,(R Z5433 u86 86),Z1304,Z1304⟩,⟨(R u43 Z2224 43),(R Z6416 u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u42 Z2963 42),(R (R Z7271 u64 64) u128 128),(R u42 Z2963 42),(R u42 Z2963 42)⟩⟩,⟨⟨(R (R (R u8 (R Z377 u6 6) 8) u16 16) u136 136),(R Z4964 u86 86),(R (R (R u8 (R Z377 u6 6) 8) u16 16) u136 136),(R (R (R u8 (R Z377 u6 6) 8) u16 16) u136 136)⟩,⟨(R u29 Z1477 29),(R (R Z5556 u23 23) u87 87),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R (R Z2456 u46 46) u64 64) u176 176),Z6779,(R (R (R Z2456 u46 46) u64 64) u176 176),(R (R (R Z2456 u46 46) u64 64) u176 176)⟩,⟨Z3191,(R (R (R Z7382 u16 16) u64 64) u128 128),Z3191,Z3191⟩⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u143 143),Z5054,(R (R (R Z746 u13 13) u16 16) u143 143),(R (R (R Z746 u13 13) u16 16) u143 143)⟩,⟨(R u43 Z1793 43),Z5678,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2626,(R Z6947 u6 6),Z2626,Z2626⟩,⟨Z3771,Z7553,Z3771,Z3771⟩⟩,⟨⟨Z999,Z5289,Z999,Z999⟩,⟨Z1994,Z5820,Z1994,Z1994⟩,⟨(R Z2785 u86 86),Z7120,(R Z2785 u86 86),(R Z2785 u86 86)⟩,⟨Z4236,(R Z7689 u92 92),Z4236,Z4236⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4647,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1340,(R Z5481 u86 86),Z1340,Z1340⟩,⟨(R u107 Z2241 107),(R Z6498 u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2999,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u42 (R u14 Z478 14) 42),Z4983,(R u42 (R u14 Z478 14) 42),(R u42 (R u14 Z478 14) 42)⟩,⟨Z1579,(R (R Z5582 u23 23) u87 87),Z1579,Z1579⟩,⟨(R u113 Z2507 113),(R Z6854 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3252,(R Z7414 u30 30),Z3252,Z3252⟩⟩,⟨⟨Z810,(R Z5217 u86 86),Z810,Z810⟩,⟨(R Z1863 u164 164),Z5706,(R Z1863 u164 164),(R Z1863 u164 164)⟩,⟨Z2666,(R Z6975 u6 6),Z2666,Z2666⟩,⟨Z3843,(R (R (R Z7596 u64 64) u92 92) u128 128),Z3843,Z3843⟩⟩,⟨⟨Z1025,(R (R (R Z5313 u23 23) u86 86) u87 87),Z1025,Z1025⟩,⟨Z2049,Z5850,Z2049,Z2049⟩,⟨(R Z2836 u87 87),(R Z7177 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩,⟨(R Z4344 u86 86),(R (R Z7737 u30 30) u92 92),(R Z4344 u86 86),(R Z4344 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4406 u23 23) u87 87),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1108,Z5362,Z1108,Z1108⟩,⟨(R u8 Z2069 8),(R Z6072 u6 6),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2869,(R Z7217 u92 92),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z225 65),Z4925,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1408 u92 92),(R (R Z5512 u23 23) u87 87),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R (R (R u45 (R (R Z2312 u13 13) u41 41) 45) u46 46) u173 173),(R (R Z6710 u64 64) u128 128),(R (R (R u45 (R (R Z2312 u13 13) u41 41) 45) u46 46) u173 173),(R (R (R u45 (R (R Z2312 u13 13) u41 41) 45) u46 46) u173 173)⟩,⟨(R (R Z3075 u64 64) u188 188),(R (R Z7334 u16 16) u30 30),(R (R Z3075 u64 64) u188 188),(R (R Z3075 u64 64) u188 188)⟩⟩,⟨⟨(R u107 Z554 107),Z5017,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R (R Z1650 u16 16) u64 64) u160 160),Z5622,(R (R (R Z1650 u16 16) u64 64) u160 160),(R (R (R Z1650 u16 16) u64 64) u160 160)⟩,⟨(R u49 Z2530 49),(R Z6909 u6 6),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3500,(R Z7449 u92 92),Z3500,Z3500⟩⟩,⟨⟨Z907,Z5242,Z907,Z907⟩,⟨(R u109 Z1918 109),Z5781,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2712 113),(R Z7010 u6 6),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z4086,(R Z7644 u92 92),Z4086,Z4086⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4504,Z7834,(R u1 Z38 1)⟩,⟨(R (R Z1249 u86 86) u87 87),(R (R (R Z5418 u23 23) u86 86) u87 87),(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨(R Z2101 u72 72),(R Z6234 u16 16),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R u113 Z2930 113),Z7246,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z341,Z4947,Z341,Z341⟩,⟨Z1425,(R (R Z5542 u23 23) u87 87),Z1425,Z1425⟩,⟨(R u109 Z2358 109),(R (R Z6763 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 Z3137 109),(R (R Z7360 u16 16) u92 92),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z604,Z5035,Z604,Z604⟩,⟨Z1731,Z5651,Z1731,Z1731⟩,⟨(R u49 Z2586 49),(R (R Z6930 u6 6) u16 16),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3613,(R (R Z7488 u64 64) u128 128),Z3613,Z3613⟩⟩,⟨⟨(R Z985 u87 87),Z5274,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1979,Z5801,Z1979,Z1979⟩,⟨Z2757,(R Z7053 u16 16),Z2757,Z2757⟩,⟨Z4202,(R (R Z7672 u64 64) u128 128),Z4202,Z4202⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4588,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1309,(R Z5445 u86 86),Z1309,Z1309⟩,⟨(R u107 Z2228 107),Z6452,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2976,Z7288,Z2976,Z2976⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4969 u23 23) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u29 (R Z1492 u13 13) 29) u157 157),(R (R Z5563 u23 23) u87 87),(R (R u29 (R Z1492 u13 13) 29) u157 157),(R (R u29 (R Z1492 u13 13) 29) u157 157)⟩,⟨Z2476,Z6794,Z2476,Z2476⟩,⟨Z3204,(R Z7388 u16 16),Z3204,Z3204⟩⟩,⟨⟨Z751,Z5196,Z751,Z751⟩,⟨(R u107 Z1827 107),Z5684,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2647,(R (R Z6961 u6 6) u92 92),Z2647,Z2647⟩,⟨Z3795,(R Z7569 u30 30),Z3795,Z3795⟩⟩,⟨⟨Z1003,Z5295,Z1003,Z1003⟩,⟨Z2012,Z5830,Z2012,Z2012⟩,⟨Z2804,(R Z7139 u30 30),Z2804,Z2804⟩,⟨Z4248,(R Z7697 u30 30),Z4248,Z4248⟩⟩⟩,⟨⟨⟨Z165,Z4700,Z165,Z165⟩,⟨Z1350,(R Z5487 u86 86),Z1350,Z1350⟩,⟨(R u43 (R u42 Z2245 42) 43),(R (R Z6534 u30 30) u92 92),(R u43 (R u42 Z2245 42) 43),(R u43 (R u42 Z2245 42) 43)⟩,⟨(R u43 Z3016 43),(R (R Z7310 u16 16) u92 92),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z4988,(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R u29 Z1588 29),(R (R Z5586 u23 23) u87 87),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u113 Z2511 113),Z6864,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3262 u128 128),Z7423,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R Z5221 u86 86),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1876,Z5757,Z1876,Z1876⟩,⟨Z2671,(R (R Z6982 u6 6) u92 92),Z2671,Z2671⟩,⟨Z3866,(R Z7601 u30 30),Z3866,Z3866⟩⟩,⟨⟨Z1034,(R (R Z5331 u23 23) u87 87),Z1034,Z1034⟩,⟨(R u8 Z2053 8),Z5866,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2840,(R Z7182 u16 16),Z2840,Z2840⟩,⟨(R Z4356 u86 86),(R Z7745 u92 92),(R Z4356 u86 86),(R Z4356 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4414 u23 23) u87 87),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u8 Z1213 8),Z5378,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2080,(R Z6094 u6 6),Z2080,Z2080⟩,⟨Z2876,Z7225,Z2876,Z2876⟩⟩,⟨⟨(R u65 Z232 65),Z4932,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1412,(R (R Z5518 u23 23) u87 87),Z1412,Z1412⟩,⟨(R u109 Z2316 109),(R (R Z6721 u6 6) u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R (R Z7342 u16 16) u64 64) u128 128),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z559,Z5021,Z559,Z559⟩,⟨Z1659,Z5629,Z1659,Z1659⟩,⟨(R u113 Z2551 113),(R (R (R Z6916 u6 6) u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3517,(R Z7455 u30 30),Z3517,Z3517⟩⟩,⟨⟨(R Z930 u86 86),Z5246,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u109 Z1936 109),Z5786,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2719 113),(R Z7018 u6 6),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z4094,(R Z7650 u92 92),Z4094,Z4094⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4511,(R (R Z7848 u64 64) u128 128),(R u65 Z62 65)⟩,⟨(R (R Z1253 u72 72) u86 86),(R (R (R Z5423 u23 23) u86 86) u87 87),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u42 Z2175 42),(R (R Z6258 u16 16) u30 30),(R u42 Z2175 42),(R u42 Z2175 42)⟩,⟨Z2946,(R Z7253 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4953 u86 86),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1429,(R (R Z5547 u23 23) u87 87),Z1429,Z1429⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6767 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3153 u93 93),(R (R Z7364 u16 16) u30 30),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R Z614 u92 92),Z5041,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1770,Z5665,Z1770,Z1770⟩,⟨(R u113 Z2603 113),(R Z6935 u6 6),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3639,(R Z7512 u92 92),Z3639,Z3639⟩⟩,⟨⟨Z990,Z5278,Z990,Z990⟩,⟨Z1985,Z5810,Z1985,Z1985⟩,⟨Z2771,(R Z7066 u16 16),Z2771,Z2771⟩,⟨Z4214,Z7678,Z4214,Z4214⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4612,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1316,(R Z5451 u86 86),Z1316,Z1316⟩,⟨(R u107 Z2233 107),Z6466,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2987,(R Z7293 u16 16),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4974 u23 23) u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R Z5569 u23 23) u87 87),(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨(R Z2484 u128 128),(R Z6820 u30 30),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3208 u128 128),(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z756,Z5207,Z756,Z756⟩,⟨Z1841,Z5691,Z1841,Z1841⟩,⟨Z2652,(R Z6965 u6 6),Z2652,Z2652⟩,⟨Z3810,(R Z7578 u92 92),Z3810,Z3810⟩⟩,⟨⟨Z1007,Z5305,Z1007,Z1007⟩,⟨Z2025,Z5835,Z2025,Z2025⟩,⟨Z2816,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2816,Z2816⟩,⟨Z4276,Z7706,Z4276,Z4276⟩⟩⟩,⟨⟨⟨Z182,Z4704,Z182,Z182⟩,⟨(R Z1354 u92 92),(R Z5493 u86 86),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u43 Z2249 43),(R Z6582 u30 30),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3031 107),(R Z7318 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z4993,(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨Z1608,Z5593,Z1608,Z1608⟩,⟨(R u113 Z2515 113),(R (R Z6882 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3325,Z7429,Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5226 u23 23) u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1884,Z5761,Z1884,Z1884⟩,⟨Z2675,(R (R (R Z6991 u6 6) u64 64) u128 128),Z2675,Z2675⟩,⟨Z4056,Z7610,Z4056,Z4056⟩⟩,⟨⟨(R Z1040 u92 92),(R (R Z5339 u23 23) u87 87),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2057,(R Z5994 u30 30),Z2057,Z2057⟩,⟨Z2846,(R Z7186 u16 16),Z2846,Z2846⟩,⟨(R (R Z4370 u23 23) u87 87),(R (R (R Z7758 u64 64) u92 92) u128 128),(R (R Z4370 u23 23) u87 87),(R (R Z4370 u23 23) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4440,Z7813,(R u65 Z28 65)⟩,⟨(R u8 Z1217 8),Z5385,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2087,Z6178,Z2087,Z2087⟩,⟨Z2885,(R Z7229 u30 30),Z2885,Z2885⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z4936,(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1417,(R (R Z5523 u23 23) u87 87),Z1417,Z1417⟩,⟨(R u109 Z2322 109),(R Z6732 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7348 u16 16),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z586 u16 16) u140 140),Z5026,(R (R Z586 u16 16) u140 140),(R (R Z586 u16 16) u140 140)⟩,⟨(R (R Z1676 u92 92) u128 128),Z5637,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2555 113),(R (R Z6920 u6 6) u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3546,(R (R (R Z7460 u30 30) u64 64) u128 128),Z3546,Z3546⟩⟩,⟨⟨(R Z934 u86 86),Z5253,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1949,Z5791,Z1949,Z1949⟩,⟨Z2731,(R Z7027 u6 6),Z2731,Z2731⟩,⟨Z4112,(R Z7656 u30 30),Z4112,Z4112⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4558,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1283,(R (R (R Z5428 u23 23) u86 86) u87 87),Z1283,Z1283⟩,⟨(R u43 Z2212 43),(R (R Z6346 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u42 Z2958 42),(R Z7261 u30 30),(R u42 Z2958 42),(R u42 Z2958 42)⟩⟩,⟨⟨(R u8 Z360 8),(R Z4959 u86 86),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1433,(R (R Z5551 u23 23) u87 87),Z1433,Z1433⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6774 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R (R (R (R Z3182 u30 30) u46 46) u64 64) u190 190),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R (R (R (R Z3182 u30 30) u46 46) u64 64) u190 190),(R (R (R (R Z3182 u30 30) u46 46) u64 64) u190 190)⟩⟩,⟨⟨(R u109 Z657 109),Z5050,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1781 u106 106),Z5671,(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨(R u113 Z2613 113),(R Z6940 u6 6),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3670,(R (R (R Z7538 u30 30) u64 64) u128 128),Z3670,Z3670⟩⟩,⟨⟨Z994,Z5283,Z994,Z994⟩,⟨Z1990,Z5814,Z1990,Z1990⟩,⟨Z2781,(R Z7098 u30 30),Z2781,Z2781⟩,⟨Z4220,Z7683,Z4220,Z4220⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4636,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1323,(R Z5477 u86 86),Z1323,Z1323⟩,⟨(R u107 Z2237 107),Z6486,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2995 u106 106),(R (R Z7297 u16 16) u92 92),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u14 Z471 14),(R (R Z4978 u23 23) u87 87),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u29 Z1573 29),(R (R Z5578 u23 23) u87 87),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u49 Z2495 49),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R (R Z3235 u64 64) u191 191),Z7406,(R (R Z3235 u64 64) u191 191),(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨Z774,(R Z5212 u86 86),Z774,Z774⟩,⟨Z1856,Z5700,Z1856,Z1856⟩,⟨Z2661,(R Z6971 u6 6),Z2661,Z2661⟩,⟨Z3818,(R (R Z7588 u30 30) u92 92),Z3818,Z3818⟩⟩,⟨⟨Z1018,Z5309,Z1018,Z1018⟩,⟨Z2043,Z5844,Z2043,Z2043⟩,⟨Z2827,(R Z7173 u16 16),Z2827,Z2827⟩,⟨(R Z4318 u86 86),Z7728,(R Z4318 u86 86),(R Z4318 u86 86)⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4720,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1358,(R Z5503 u86 86),Z1358,Z1358⟩,⟨(R u107 Z2273 107),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3041 107),(R (R Z7323 u16 16) u30 30),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u43 Z525 43),Z4998,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1621 u93 93),Z5608,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2519 113),(R (R (R Z6900 u6 6) u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3352,(R Z7434 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5232 u23 23) u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1888,Z5766,Z1888,Z1888⟩,⟨Z2680,(R (R (R (R Z7000 u6 6) u64 64) u92 92) u128 128),Z2680,Z2680⟩,⟨(R Z4064 u86 86),(R (R Z7629 u64 64) u128 128),(R Z4064 u86 86),(R Z4064 u86 86)⟩⟩,⟨⟨(R (R (R Z1089 u86 86) u87 87) u93 93),Z5349,(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨Z2061,(R (R Z6040 u6 6) u16 16),Z2061,Z2061⟩,⟨Z2853,Z7191,Z2853,Z2853⟩,⟨(R (R Z4381 u23 23) u87 87),(R (R (R Z7768 u64 64) u92 92) u128 128),(R (R Z4381 u23 23) u87 87),(R (R Z4381 u23 23) u87 87)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4396 u23 23) u87 87),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z1096,Z5358,Z1096,Z1096⟩,⟨Z2066,(R (R Z6064 u6 6) u92 92),Z2066,Z2066⟩,⟨(R (R Z2865 u64 64) u184 184),Z7200,(R (R Z2865 u64 64) u184 184),(R (R Z2865 u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4922 u86 86),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1365,(R Z5508 u86 86),Z1365,Z1365⟩,⟨(R u107 Z2278 107),Z6664,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3052,(R (R (R Z7331 u16 16) u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u107 Z547 107),Z5013,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R (R Z1646 u16 16) u30 30) u160 160),Z5615,(R (R (R Z1646 u16 16) u30 30) u160 160),(R (R (R Z1646 u16 16) u30 30) u160 160)⟩,⟨(R u49 Z2527 49),(R Z6906 u6 6),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3495,(R (R Z7443 u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨Z894,Z5238,Z894,Z894⟩,⟨(R u45 Z1899 45),Z5772,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2694 49),(R (R Z7007 u6 6) u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z4076,Z7641,Z4076,Z4076⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4480,(R (R Z7826 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R Z1223 u23 23),Z5410,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R Z2098 u72 72),Z6218,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u49 Z2902 49),(R Z7238 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),Z4943,(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨Z1422,(R (R Z5529 u23 23) u87 87),Z1422,Z1422⟩,⟨(R u109 Z2327 109),(R Z6748 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u45 Z3117 45),(R (R Z7356 u16 16) u92 92),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z592,Z5032,Z592,Z592⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5648,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2575,(R (R Z6925 u6 6) u16 16),Z2575,Z2575⟩,⟨Z3582,(R (R Z7478 u64 64) u128 128),Z3582,Z3582⟩⟩,⟨⟨Z971,Z5269,Z971,Z971⟩,⟨Z1970,Z5798,Z1970,Z1970⟩,⟨Z2750,(R Z7037 u16 16),Z2750,Z2750⟩,⟨(R Z4196 u86 86),Z7665,(R Z4196 u86 86),(R Z4196 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4584,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1305 u93 93),(R Z5438 u86 86),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R (R u43 (R Z2225 u41 41) 43) u171 171),Z6444,(R (R u43 (R Z2225 u41 41) 43) u171 171),(R (R u43 (R Z2225 u41 41) 43) u171 171)⟩,⟨(R u42 Z2965 42),Z7281,(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u136 136),(R Z4965 u86 86),(R (R (R u8 Z378 8) u16 16) u136 136),(R (R (R u8 Z378 8) u16 16) u136 136)⟩,⟨(R (R (R u29 (R Z1489 u13 13) 29) u30 30) u157 157),(R (R Z5557 u23 23) u87 87),(R (R (R u29 (R Z1489 u13 13) 29) u30 30) u157 157),(R (R (R u29 (R Z1489 u13 13) 29) u30 30) u157 157)⟩,⟨(R (R (R Z2457 u16 16) u46 46) u176 176),Z6781,(R (R (R Z2457 u16 16) u46 46) u176 176),(R (R (R Z2457 u16 16) u46 46) u176 176)⟩,⟨Z3193,(R Z7383 u16 16),Z3193,Z3193⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u143 143),Z5055,(R (R (R Z747 u13 13) u16 16) u143 143),(R (R (R Z747 u13 13) u16 16) u143 143)⟩,⟨Z1807,Z5679,Z1807,Z1807⟩,⟨Z2628,(R Z6951 u6 6),Z2628,Z2628⟩,⟨Z3773,Z7561,Z3773,Z3773⟩⟩,⟨⟨Z1000,Z5290,Z1000,Z1000⟩,⟨Z1995,Z5821,Z1995,Z1995⟩,⟨(R Z2786 u86 86),(R Z7129 u92 92),(R Z2786 u86 86),(R Z2786 u86 86)⟩,⟨Z4240,(R Z7693 u92 92),Z4240,Z4240⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4648,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1341,(R Z5483 u86 86),Z1341,Z1341⟩,⟨Z2242,Z6520,Z2242,Z2242⟩,⟨(R u43 Z3005 43),(R Z7307 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z488,Z4984,Z488,Z488⟩,⟨Z1582,(R (R Z5583 u23 23) u87 87),Z1582,Z1582⟩,⟨(R u113 Z2508 113),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3258 u128 128),Z7415,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z813,(R Z5218 u86 86),Z813,Z813⟩,⟨Z1869,Z5753,Z1869,Z1869⟩,⟨Z2667,(R Z6978 u6 6),Z2667,Z2667⟩,⟨Z3847,(R Z7598 u30 30),Z3847,Z3847⟩⟩,⟨⟨Z1027,(R Z5314 u86 86),Z1027,Z1027⟩,⟨Z2050,Z5863,Z2050,Z2050⟩,⟨(R Z2837 u87 87),(R (R Z7178 u16 16) u92 92),(R Z2837 u87 87),(R Z2837 u87 87)⟩,⟨(R Z4350 u86 86),(R (R Z7739 u30 30) u92 92),(R Z4350 u86 86),(R Z4350 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4407 u23 23) u87 87),(R Z7789 u30 30),(R u65 Z21 65)⟩,⟨(R (R (R Z1121 u6 6) u30 30) u150 150),Z5373,(R (R (R Z1121 u6 6) u30 30) u150 150),(R (R (R Z1121 u6 6) u30 30) u150 150)⟩,⟨Z2076,(R Z6074 u6 6),Z2076,Z2076⟩,⟨Z2870,(R Z7218 u30 30),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z226 65),Z4928,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1409 u92 92),(R (R Z5513 u23 23) u87 87),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2313 109),(R Z6714 u6 6),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3077 u64 64) u188 188),(R Z7338 u16 16),(R (R Z3077 u64 64) u188 188),(R (R Z3077 u64 64) u188 188)⟩⟩,⟨⟨(R u107 Z556 107),Z5018,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R (R (R Z1651 u16 16) u30 30) u64 64) u160 160),Z5623,(R (R (R (R Z1651 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1651 u16 16) u30 30) u64 64) u160 160)⟩,⟨(R u49 Z2532 49),(R Z6911 u6 6),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3501,(R Z7451 u92 92),Z3501,Z3501⟩⟩,⟨⟨Z908,Z5243,Z908,Z908⟩,⟨(R u109 Z1924 109),Z5783,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2713 113),(R Z7012 u6 6),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z4088,(R Z7645 u92 92),Z4088,Z4088⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4506,Z7837,(R u1 Z39 1)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z5419 u23 23) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6236 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2934 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z344,Z4949,Z344,Z344⟩,⟨Z1426,(R (R Z5543 u23 23) u87 87),Z1426,Z1426⟩,⟨(R u109 Z2363 109),(R Z6764 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 Z3139 109),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z609,Z5038,Z609,Z609⟩,⟨(R u42 Z1742 42),Z5652,(R u42 Z1742 42),(R u42 Z1742 42)⟩,⟨(R u49 Z2587 49),(R (R (R (R Z6931 u6 6) u16 16) u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3632,Z7490,Z3632,Z3632⟩⟩,⟨⟨Z986,Z5275,Z986,Z986⟩,⟨Z1980,Z5807,Z1980,Z1980⟩,⟨Z2762,(R Z7054 u16 16),Z2762,Z2762⟩,⟨Z4206,Z7673,Z4206,Z4206⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4592,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1310,(R Z5447 u86 86),Z1310,Z1310⟩,⟨(R u107 Z2229 107),(R Z6454 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2979,(R (R Z7289 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4970 u23 23) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1558,(R (R Z5564 u23 23) u87 87),Z1558,Z1558⟩,⟨Z2479,Z6801,Z2479,Z2479⟩,⟨(R Z3205 u128 128),(R Z7390 u16 16),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z752,Z5198,Z752,Z752⟩,⟨(R u107 Z1828 107),Z5685,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2648,(R (R Z6962 u6 6) u30 30),Z2648,Z2648⟩,⟨Z3797,Z7570,Z3797,Z3797⟩⟩,⟨⟨Z1004,Z5296,Z1004,Z1004⟩,⟨(R Z2017 u167 167),Z5832,(R Z2017 u167 167),(R Z2017 u167 167)⟩,⟨(R Z2809 u23 23),(R Z7140 u30 30),(R Z2809 u23 23),(R Z2809 u23 23)⟩,⟨Z4250,(R Z7699 u30 30),Z4250,Z4250⟩⟩⟩,⟨⟨⟨Z175,Z4701,Z175,Z175⟩,⟨Z1351,(R Z5489 u86 86),Z1351,Z1351⟩,⟨(R u43 (R u42 Z2246 42) 43),(R Z6556 u92 92),(R u43 (R u42 Z2246 42) 43),(R u43 (R u42 Z2246 42) 43)⟩,⟨(R u43 Z3018 43),(R (R Z7311 u16 16) u30 30),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z4989,(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨Z1591,Z5588,Z1591,Z1591⟩,⟨(R u113 Z2512 113),(R (R Z6868 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3263,(R Z7424 u92 92),Z3263,Z3263⟩⟩,⟨⟨(R Z826 u78 78),(R (R Z5222 u23 23) u87 87),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1879,Z5758,Z1879,Z1879⟩,⟨Z2672,(R (R Z6983 u6 6) u30 30),Z2672,Z2672⟩,⟨Z3868,(R Z7603 u30 30),Z3868,Z3868⟩⟩,⟨⟨(R Z1036 u92 92),(R (R Z5335 u23 23) u87 87),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2054,Z5869,Z2054,Z2054⟩,⟨Z2841,(R Z7183 u16 16),Z2841,Z2841⟩,⟨(R Z4364 u86 86),(R (R (R Z7747 u64 64) u92 92) u128 128),(R Z4364 u86 86),(R Z4364 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4416 u23 23) u87 87),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1214,Z5379,Z1214,Z1214⟩,⟨Z2081,(R (R (R Z6098 u6 6) u64 64) u128 128),Z2081,Z2081⟩,⟨Z2878,(R (R Z7226 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z237 65),Z4933,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1414,(R (R Z5519 u23 23) u87 87),Z1414,Z1414⟩,⟨(R u109 Z2317 109),(R Z6725 u6 6),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R Z7343 u16 16) u92 92),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z565,Z5022,Z565,Z565⟩,⟨Z1665,Z5630,Z1665,Z1665⟩,⟨(R u113 Z2552 113),(R (R Z6917 u6 6) u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3521,(R Z7456 u30 30),Z3521,Z3521⟩⟩,⟨⟨(R Z931 u86 86),Z5248,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1939,Z5787,Z1939,Z1939⟩,⟨(R u113 Z2720 113),(R (R (R Z7021 u6 6) u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z4102,(R (R (R Z7651 u64 64) u92 92) u128 128),Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4512,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1254,(R (R (R Z5424 u23 23) u86 86) u87 87),Z1254,Z1254⟩,⟨(R (R (R u42 (R Z2176 u41 41) 42) u46 46) u170 170),(R Z6270 u16 16),(R (R (R u42 (R Z2176 u41 41) 42) u46 46) u170 170),(R (R (R u42 (R Z2176 u41 41) 42) u46 46) u170 170)⟩,⟨(R u42 Z2949 42),(R Z7255 u92 92),(R u42 Z2949 42),(R u42 Z2949 42)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R Z4954 u86 86),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1430,(R (R Z5548 u23 23) u87 87),Z1430,Z1430⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6768 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3158,(R (R Z7365 u16 16) u30 30),Z3158,Z3158⟩⟩,⟨⟨(R Z615 u92 92),Z5047,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1778 u106 106),Z5667,(R Z1778 u106 106),(R Z1778 u106 106)⟩,⟨(R u113 Z2604 113),(R (R Z6936 u6 6) u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3641,(R Z7523 u92 92),Z3641,Z3641⟩⟩,⟨⟨Z991,Z5280,Z991,Z991⟩,⟨Z1987,Z5811,Z1987,Z1987⟩,⟨Z2772,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2772,Z2772⟩,⟨Z4215,Z7679,Z4215,Z4215⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4616,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1317,(R Z5452 u86 86),Z1317,Z1317⟩,⟨(R u107 Z2234 107),Z6470,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2990,(R Z7294 u16 16),Z2990,Z2990⟩⟩,⟨⟨Z455,(R (R Z4975 u23 23) u87 87),Z455,Z455⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R Z5570 u23 23) u87 87),(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨(R Z2485 u128 128),Z6824,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R Z3210 u128 128),(R (R (R Z7397 u16 16) u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z758,(R (R (R Z5208 u23 23) u86 86) u87 87),Z758,Z758⟩,⟨Z1849,Z5692,Z1849,Z1849⟩,⟨Z2653,(R Z6967 u6 6),Z2653,Z2653⟩,⟨Z3811,Z7580,Z3811,Z3811⟩⟩,⟨⟨Z1008,Z5306,Z1008,Z1008⟩,⟨Z2029,Z5836,Z2029,Z2029⟩,⟨Z2818,(R (R Z7162 u64 64) u128 128),Z2818,Z2818⟩,⟨Z4280,Z7708,Z4280,Z4280⟩⟩⟩,⟨⟨⟨Z187,Z4708,Z187,Z187⟩,⟨(R Z1355 u92 92),(R Z5499 u86 86),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2250 43),(R Z6586 u30 30),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3033 107),(R Z7320 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z512,Z4994,Z512,Z512⟩,⟨Z1617,Z5595,Z1617,Z1617⟩,⟨(R u113 Z2516 113),(R (R Z6883 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3327,Z7430,Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5227 u23 23) u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1885,Z5763,Z1885,Z1885⟩,⟨Z2676,(R (R Z6993 u6 6) u92 92),Z2676,Z2676⟩,⟨Z4058,(R (R Z7611 u64 64) u128 128),Z4058,Z4058⟩⟩,⟨⟨(R Z1041 u92 92),Z5342,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u8 Z2058 8),(R Z6034 u6 6),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2847,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2847,Z2847⟩,⟨(R (R Z4372 u23 23) u87 87),(R (R (R Z7762 u64 64) u92 92) u128 128),(R (R Z4372 u23 23) u87 87),(R (R Z4372 u23 23) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4452,(R (R Z7814 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u8 Z1218 8),Z5387,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2089,Z6186,Z2089,Z2089⟩,⟨(R Z2887 u128 128),Z7230,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4938 u23 23) u87 87),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1418,(R (R Z5524 u23 23) u87 87),Z1418,Z1418⟩,⟨(R u109 Z2323 109),(R Z6739 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3105,(R Z7349 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R (R Z587 u16 16) u140 140),Z5027,(R (R Z587 u16 16) u140 140),(R (R Z587 u16 16) u140 140)⟩,⟨(R (R Z1677 u92 92) u128 128),Z5643,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2556 113),(R (R Z6921 u6 6) u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3547,Z7464,Z3547,Z3547⟩⟩,⟨⟨(R Z957 u23 23),Z5254,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1955,Z5792,Z1955,Z1955⟩,⟨Z2734,(R (R (R Z7030 u6 6) u64 64) u128 128),Z2734,Z2734⟩,⟨Z4116,(R Z7658 u30 30),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4560,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1284,(R (R (R Z5429 u23 23) u86 86) u87 87),Z1284,Z1284⟩,⟨(R u43 Z2213 43),(R (R Z6348 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2959,(R Z7263 u30 30),Z2959,Z2959⟩⟩,⟨⟨(R u8 Z363 8),(R Z4961 u86 86),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1435,(R (R Z5552 u23 23) u87 87),Z1435,Z1435⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6775 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R (R (R Z3183 u30 30) u46 46) u190 190),(R Z7373 u16 16),(R (R (R Z3183 u30 30) u46 46) u190 190),(R (R (R Z3183 u30 30) u46 46) u190 190)⟩⟩,⟨⟨(R u109 Z659 109),Z5051,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1782 u106 106),Z5672,(R Z1782 u106 106),(R Z1782 u106 106)⟩,⟨(R u113 Z2614 113),(R Z6942 u6 6),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3756,Z7543,Z3756,Z3756⟩⟩,⟨⟨Z995,Z5284,Z995,Z995⟩,⟨Z1991,Z5816,Z1991,Z1991⟩,⟨(R Z2782 u86 86),(R Z7109 u30 30),(R Z2782 u86 86),(R Z2782 u86 86)⟩,⟨Z4222,(R (R Z7684 u64 64) u128 128),Z4222,Z4222⟩⟩⟩,⟨⟨⟨Z139,Z4640,Z139,Z139⟩,⟨Z1327,(R Z5478 u86 86),Z1327,Z1327⟩,⟨(R u107 Z2238 107),Z6488,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2996 u106 106),(R Z7302 u16 16),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u42 (R u14 Z472 14) 42),Z4979,(R u42 (R u14 Z472 14) 42),(R u42 (R u14 Z472 14) 42)⟩,⟨(R u29 Z1575 29),(R (R Z5579 u23 23) u87 87),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u49 Z2496 49),(R Z6849 u30 30),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3237 u191 191),(R (R Z7410 u64 64) u128 128),(R Z3237 u191 191),(R Z3237 u191 191)⟩⟩,⟨⟨Z775,(R Z5213 u86 86),Z775,Z775⟩,⟨(R Z1858 u164 164),Z5701,(R Z1858 u164 164),(R Z1858 u164 164)⟩,⟨Z2662,(R (R Z6972 u6 6) u92 92),Z2662,Z2662⟩,⟨Z3823,(R Z7589 u92 92),Z3823,Z3823⟩⟩,⟨⟨Z1019,Z5310,Z1019,Z1019⟩,⟨Z2044,Z5847,Z2044,Z2044⟩,⟨Z2830,(R Z7174 u16 16),Z2830,Z2830⟩,⟨(R Z4320 u86 86),(R (R Z7729 u64 64) u128 128),(R Z4320 u86 86),(R Z4320 u86 86)⟩⟩⟩,⟨⟨⟨Z191,Z4722,Z191,Z191⟩,⟨(R Z1359 u92 92),(R Z5504 u86 86),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2274 107),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3042 107),(R Z7325 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u43 Z530 43),Z4999,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R Z1622 u87 87) u93 93),Z5609,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2521 113),(R (R Z6901 u6 6) u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3357,(R Z7435 u30 30),Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5233 u23 23) u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1889,Z5767,Z1889,Z1889⟩,⟨Z2681,(R (R Z7002 u6 6) u30 30),Z2681,Z2681⟩,⟨(R (R Z4066 u23 23) u87 87),(R (R Z7632 u64 64) u128 128),(R (R Z4066 u23 23) u87 87),(R (R Z4066 u23 23) u87 87)⟩⟩,⟨⟨(R (R (R Z1090 u86 86) u87 87) u93 93),Z5350,(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨(R u8 Z2062 8),(R Z6042 u6 6),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2856,(R Z7192 u92 92),Z2856,Z2856⟩,⟨(R (R Z4382 u23 23) u87 87),(R (R (R Z7775 u30 30) u64 64) u128 128),(R (R Z4382 u23 23) u87 87),(R (R Z4382 u23 23) u87 87)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29648 ok29648)
