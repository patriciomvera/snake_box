import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s29999 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391869) (lf 57349) (lf 57349)) (node (lf 1026919682631073957) (lf 13422362652) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 14027432139) (lf 8855365009061525962828) (lf 14027432139) (lf 14027432139)) (node (lf 1957999) (lf 107764757299268) (lf 1957999) (lf 1957999))) (node (node (lf 110510650499205) (lf 15033172003) (lf 110510650499205) (lf 110510650499205)) (node (lf 1062952877763674276) (lf 9371783745845017919518) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1728707) (lf 129756533358700) (lf 1728707) (lf 1728707)) (node (lf 2023655) (lf 103365233541158) (lf 2023655) (lf 2023655))) (node (node (lf 114909770817679) (lf 1409168) (lf 114909770817679) (lf 114909770817679)) (node (lf 11585104751532957843482) (lf 16912842876) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16980353237) (lf 116011631607876) (lf 16980353237) (lf 16980353237)) (node (lf 3350935) (lf 114361826705488) (lf 3350935) (lf 3350935))) (node (node (lf 2080612379) (lf 109961363914776) (lf 2080612379) (lf 2080612379)) (node (lf 97926681115941660810297348) (lf 138552156323916) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257863) (lf 8707800026287440527368) (lf 15638257863) (lf 15638257863)) (lf 3342661))) (node (node (node (lf 1597587) (lf 107212584484888) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 1080969471201902620) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644900102929432590) (lf 116009215262728) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203773452495) (lf 6567788577942053109796) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2885902347) (lf 918844288233209928) (lf 2885902347) (lf 2885902347)) (node (lf 62126769446953) (lf 8855364983772758523934) (lf 62126769446953) (lf 62126769446953)) (node (lf 974937) (lf 1044957720103157796) (lf 974937) (lf 974937)) (node (lf 16980598971) (lf 127550328602672) (lf 16980598971) (lf 16980598971))) (node (node (lf 46731190509587) (lf 17046831230) (lf 46731190509587) (lf 46731190509587)) (node (lf 106115557187757) (lf 109963242962996) (lf 106115557187757) (lf 106115557187757)) (node (lf 193520556818512) (lf 1062972121565462608) (lf 193520556818512) (lf 193520556818512)) (lf 3440925)) (node (node (lf 1302559) (lf 8855301930079440338968) (lf 1302559) (lf 1302559)) (node (lf 13893181639) (lf 139654889193596) (lf 13893181639) (lf 13893181639)) (node (lf 15638257865) (lf 936836693356052500) (lf 15638257865) (lf 15638257865)) (lf 3424597))) (node (node (node (lf 13221666949) (lf 112155286855708) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128457) (lf 1144037459110920220) (lf 57727649128457) (lf 57727649128457)) (node (lf 62127843434573) (lf 122606285078542) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510992464) (lf 1044925280483147812) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 94567664795780) (lf 1144046259834699888) (lf 94567664795780) (lf 94567664795780)) (node (lf 1089973376486105234) (lf 8264979106917989695528) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 2023623) (lf 116009885696042) (lf 2023623) (lf 2023623)) (node (lf 16980353213) (lf 1071984262045827120) (lf 16980353213) (lf 16980353213))) (node (node (lf 954846693886673028) (lf 10200776728) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953575611) (lf 9371846808334429126708) (lf 12953575611) (lf 12953575611)) (node (lf 1990887) (lf 846766899026231304) (lf 1990887) (lf 1990887)) (lf 3211559)) (node (node (lf 88521357598865) (lf 756691601501437980) (lf 88521357598865) (lf 88521357598865)) (node (lf 128106595147973) (lf 7527172407557188288576) (lf 128106595147973) (lf 128106595147973)) (node (lf 7181262891) (lf 103364026073108) (lf 7181262891) (lf 7181262891)) (lf 3539297))) (node (node (node (lf 7305658333200028598407) (lf 112163273670732) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12550774955) (lf 102265185058846) (lf 12550774955) (lf 12550774955)) (node (lf 132505178595473) (lf 116009618112550) (lf 132505178595473) (lf 132505178595473)) (node (lf 7852679219) (lf 1071946878650089508) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956871) (lf 138548129792028) (lf 9731956871) (lf 9731956871)) (node (lf 103915996881045) (lf 9372080988917983051816) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810635) (lf 122608297689136) (lf 1810635) (lf 1810635)) (node (lf 17114833089) (lf 12617416760) (lf 17114833089) (lf 17114833089))) (node (node (lf 31337759285257) (lf 8855148807692109463576) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953575585) (lf 113262583201856) (lf 12953575585) (lf 12953575585)) (node (lf 6778560549) (lf 7674647250169005228040) (lf 6778560549) (lf 6778560549)) (lf 3178809)) (node (node (lf 319523) (lf 1008898681950502940) (lf 319523) (lf 319523)) (node (lf 13893214411) (lf 8855392024062220468288) (lf 13893214411) (lf 13893214411)) (node (lf 13429788191944845590604) (lf 936842191719497770) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3162479)))) (node (node (node (node (lf 155659) (lf 3539325) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 15033171996) (lf 1368103) (lf 1368103)) (node (lf 14027432133) (lf 8855392031758801862734) (lf 14027432133) (lf 14027432133)) (node (lf 69826438324303) (lf 130854501482606) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 110511187435657) (lf 16107044931) (lf 110511187435657) (lf 110511187435657)) (node (lf 16040583339) (lf 7822284265248361283614) (lf 16040583339) (lf 16040583339)) (node (lf 64327135043605) (lf 1004393987374891044) (lf 64327135043605) (lf 64327135043605)) (node (lf 2015464) (lf 91267250192422) (lf 2015464) (lf 2015464))) (node (node (lf 114909770817673) (lf 139649520631934) (lf 114909770817673) (lf 114909770817673)) (node (lf 103916399648939) (lf 954865387127341114) (lf 103916399648939) (lf 103916399648939)) (node (lf 794719) (lf 122609506680912) (lf 794719) (lf 794719)) (node (lf 3227913) (lf 129754989494380) (lf 3227913) (lf 3227913))) (node (node (lf 3959676955) (lf 123155503644696) (lf 3959676955) (lf 3959676955)) (node (lf 125908377215173) (lf 131955220676686) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577781927) (lf 6567779558648170446862) (lf 16577781927) (lf 16577781927)) (lf 3375437))) (node (node (node (lf 2483101701) (lf 954870333587488792) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128487) (lf 1135017065582231580) (lf 57727649128487) (lf 57727649128487)) (node (lf 131405532717255) (lf 1004396184519131144) (lf 131405532717255) (lf 131405532717255)) (node (lf 9372026984762366017742) (lf 8560036937906308562980) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1400971) (lf 1144024269602144328) (lf 1400971) (lf 1400971)) (node (lf 167133284139057) (lf 954857690277511208) (lf 167133284139057) (lf 167133284139057)) (node (lf 679959) (lf 122606553301028) (lf 679959) (lf 679959)) (node (lf 16846315707) (lf 107764756545584) (lf 16846315707) (lf 16846315707))) (node (node (lf 46731190509573) (lf 1080969473349779520) (lf 46731190509573) (lf 46731190509573)) (node (lf 106115557138605) (lf 123157382692916) (lf 106115557138605) (lf 106115557138605)) (node (lf 1013431976714698912) (lf 1071986467847127148) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3359007)) (node (node (lf 10551960982613777367054) (lf 7600977376260437671960) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13893165191) (lf 8265006138411358617658) (lf 13893165191) (lf 13893165191)) (node (lf 15638241481) (lf 738671706507608084) (lf 15638241481) (lf 15638241481)) (lf 3359063))) (node (node (node (lf 2617319431) (lf 138546787147804) (lf 2617319431) (lf 2617319431)) (node (lf 128104447402121) (lf 6862945487022662680606) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750395977) (lf 116011094360078) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312604388730732592) (lf 7010564478907416199204) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 112161729937540) (lf 94568201715736) (lf 112161729937540) (lf 112161729937540)) (node (lf 31339638579221) (lf 8265006128515753967656) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510288981) (lf 950373881993625642) (lf 6510288981) (lf 6510288981)) (node (lf 14093884496544902398014) (lf 97864319959090) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1237015) (lf 927825091356753944) (lf 1237015) (lf 1237015)) (node (lf 17114325179) (lf 9372080995515052818484) (lf 17114325179) (lf 17114325179)) (node (lf 1990851) (lf 747672308155727880) (lf 1990851) (lf 1990851)) (lf 3244331)) (node (node (lf 123705863954577) (lf 900806791724777500) (lf 123705863954577) (lf 123705863954577)) (node (lf 114912455598217) (lf 9371846814931498893376) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726059) (lf 90170691354660) (lf 15906726059) (lf 15906726059)) (lf 3260771))) (node (node (node (lf 40134926082057) (lf 12080144436) (lf 40134926082057) (lf 40134926082057)) (node (lf 129205167038635) (lf 113260301500446) (lf 129205167038635) (lf 129205167038635)) (node (lf 123709085556881) (lf 14161281072) (lf 123709085556881) (lf 123709085556881)) (node (lf 68727329415221) (lf 1044938478649671716) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10671480971) (lf 837756401773658142) (lf 10671480971) (lf 10671480971)) (node (lf 99517749035156) (lf 918833291573428276) (lf 99517749035156) (lf 99517749035156)) (node (lf 1826971) (lf 130856849883184) (lf 1826971) (lf 1826971)) (node (lf 17114734817) (lf 936853188714823742) (lf 17114734817) (lf 17114734817))) (node (node (lf 10330573028832560988168) (lf 11543969816) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 565315) (lf 138551351017536) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 1044909887320424456) (lf 15906676933) (lf 15906676933)) (lf 3522875)) (node (node (lf 10773132748219717271556) (lf 98967589650460) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13893197963) (lf 9298239982621621616704) (lf 13893197963) (lf 13893197963)) (node (lf 130307900154029) (lf 127554087092272) (lf 130307900154029) (lf 130307900154029)) (lf 3457393)))) (node (node (node (node (lf 1138821) (lf 3473791) (lf 1138821) (lf 1138821)) (node (lf 10847144904496058220550) (lf 864793387331960860) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15906480325) (lf 8855446078252865290324) (lf 15906480325) (lf 15906480325)) (node (lf 13503584177088541540430) (lf 1044949473497514064) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 7379382255801213173892) (lf 17046683715) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040386703) (lf 9371810767442782191646) (lf 16040386703) (lf 16040386703)) (node (lf 12544308434414017740820) (lf 950357388916310052) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389615723) (lf 801734195918815274) (lf 8389615723) (lf 8389615723))) (node (node (lf 3422724115) (lf 12886081600) (lf 3422724115) (lf 3422724115)) (node (lf 138001260109995) (lf 1008919577772163150) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843423) (lf 129757338894444) (lf 1843423) (lf 1843423)) (node (lf 3244303) (lf 8707908152260916215888) (lf 3244303) (lf 3244303))) (node (node (lf 12550627475) (lf 7084387477402337886232) (lf 12550627475) (lf 12550627475)) (node (lf 8412670172896167502018) (lf 131955623329876) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 57731273269289) (lf 801718806782558222) (lf 57731273269289) (lf 57731273269289)) (lf 3359055))) (node (node (node (lf 1122437) (lf 1144021517937393688) (lf 1122437) (lf 1122437)) (node (lf 31339370061861) (lf 1135019264605519900) (lf 31339370061861) (lf 31339370061861)) (node (lf 8781650092566125297862) (lf 116011094310920) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856946225) (lf 765702100364902436) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 13624500363) (lf 1008922877850550356) (lf 13624500363) (lf 13624500363)) (node (lf 11289920812058490978322) (lf 112161460944936) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 974871) (lf 116011094556710) (lf 974871) (lf 974871)) (node (lf 208915598884980) (lf 130854501072944) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 99516071190675) (lf 927853683088670796) (lf 99516071190675) (lf 99516071190675)) (node (lf 1135012671898730668) (lf 7084387492795500675124) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 942183) (lf 87970057420808) (lf 942183) (lf 942183)) (lf 3522847)) (node (node (lf 105014166282395) (lf 9298086838244058185752) (lf 105014166282395) (lf 105014166282395)) (node (lf 57729796874309) (lf 8265042167208377647162) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789159081) (lf 801722101290909716) (lf 132506789159081) (lf 132506789159081)) (lf 3539291))) (node (node (node (lf 10134560903) (lf 10603749406) (lf 10134560903) (lf 10134560903)) (node (lf 1044928033423917192) (lf 11544018974) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12396716473473078771784) (lf 1044957718626762766) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16175194345) (lf 8707664933691781955620) (lf 16175194345) (lf 16175194345))) (node (node (lf 1215988393071165446) (lf 92368640737308) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 64324987412501) (lf 7527172394363048755240) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510288921) (lf 1062965521945559082) (lf 6510288921) (lf 6510288921)) (node (lf 17114816751) (lf 1062947376379822130) (lf 17114816751) (lf 17114816751))) (node (node (lf 2080563207) (lf 1143997876691763224) (lf 2080563207) (lf 2080563207)) (node (lf 1581121) (lf 113262180548666) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 8560036922513145774088) (lf 7852597349) (lf 7852597349)) (lf 3211569)) (node (node (lf 123708011454609) (lf 1008893184392282140) (lf 123708011454609) (lf 123708011454609)) (node (lf 936859236700815496) (lf 9298077853035035983936) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15772246187) (lf 1044925284241702948) (lf 15772246187) (lf 15772246187)) (lf 3211625))) (node (node (node (lf 9740205152083657170948) (lf 13087752250) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 103915460059301) (lf 138549069316126) (lf 103915460059301) (lf 103915460059301)) (node (lf 132506252353681) (lf 12617777235) (lf 132506252353681) (lf 132506252353681)) (node (lf 13724936101522781798452) (lf 855774096939008036) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 13892706439) (lf 810740301567524904) (lf 13892706439) (lf 13892706439)) (node (lf 35737953443865) (lf 12483657786) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056395) (lf 122607492825138) (lf 2056395) (lf 2056395)) (node (lf 1974497) (lf 104466222055486) (lf 1974497) (lf 1974497))) (node (node (lf 88520954929289) (lf 1144008873553674264) (lf 88520954929289) (lf 88520954929289)) (node (lf 1663171) (lf 123158724870216) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 936852085713534984) (lf 7449944167) (lf 7449944167)) (lf 3408193)) (node (node (lf 99517413531813) (lf 12080021532) (lf 99517413531813) (lf 99517413531813)) (node (lf 59928820162635) (lf 8855355999663247949896) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104127590605) (lf 103366039699506) (lf 139104127590605) (lf 139104127590605)) (lf 3228021)))) (node (node (node (node (lf 1204359) (lf 1179683) (lf 1204359) (lf 1204359)) (node (lf 126455112851590) (lf 1144016568389681180) (lf 126455112851590) (lf 126455112851590)) (node (lf 61028331806735) (lf 9298240000213807661152) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175194319) (lf 1062977066146562152) (lf 16175194319) (lf 16175194319))) (node (node (lf 7379454317793767399556) (lf 1135014320964337722) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 130853293572238) (lf 7600977379558972555294) (lf 130853293572238) (lf 130853293572238)) (node (lf 120960574963860) (lf 122608164306980) (lf 120960574963860) (lf 120960574963860)) (node (lf 8523833403) (lf 97860293378096) (lf 8523833403) (lf 8523833403))) (node (node (lf 12013723795) (lf 14228258900) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150619963546) (lf 1080987067414872160) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843297) (lf 1044957721847988286) (lf 1843297) (lf 1843297)) (lf 3408153)) (node (node (lf 156132597514260) (lf 9371783742546483036184) (lf 156132597514260) (lf 156132597514260)) (node (lf 8412670172895966150788) (lf 138553498501216) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282128667113555558440) (lf 87970862727188) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3490127))) (node (node (node (lf 1220741) (lf 1597468) (lf 1220741) (lf 1220741)) (node (lf 57728185999397) (lf 1144027563506122780) (lf 57728185999397) (lf 57728185999397)) (node (lf 8781650092016033906830) (lf 1004417075240370184) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722695761) (lf 90163711967268) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11611021445) (lf 1135030259721961507) (lf 11611021445) (lf 11611021445)) (node (lf 133603213598867) (lf 131952670539816) (lf 133603213598867) (lf 133603213598867)) (node (lf 1728663) (lf 1044957720237375526) (lf 1728663) (lf 1728663)) (node (lf 16980599021) (lf 1044949469739221040) (lf 16980599021) (lf 16980599021))) (node (node (lf 117108257235077) (lf 1080977169931173966) (lf 117108257235077) (lf 117108257235077)) (node (lf 69823350956091) (lf 7379562419573154644020) (lf 69823350956091) (lf 69823350956091)) (node (lf 1925349) (lf 6125057697579801018376) (lf 1925349) (lf 1925349)) (lf 3260709)) (node (node (lf 8191210140627843104918) (lf 9298167903037351002136) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99135754527527676485877828) (lf 9371900854828492554298) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449976939) (lf 936830091722686484) (lf 7449976939) (lf 7449976939)) (lf 3440993))) (node (node (node (lf 11208351879) (lf 1144021518340046878) (lf 11208351879) (lf 11208351879)) (node (lf 1342104577679573002) (lf 7084360459103108497438) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 123709085573321) (lf 122605479002132) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507057856721) (lf 855774093315080228) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 87420906365067) (lf 105562780467228) (lf 87420906365067) (lf 87420906365067)) (node (lf 64324987297813) (lf 8265069178910537269288) (lf 64324987297813) (lf 64324987297813)) (node (lf 1007643) (lf 122607492284464) (lf 1007643) (lf 1007643)) (node (lf 9408965512754617893054) (lf 114361826410552) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10671546515) (lf 7084261376612771282968) (lf 10671546515) (lf 10671546515)) (node (lf 175926223028280) (lf 138550948364346) (lf 175926223028280) (lf 175926223028280)) (node (lf 7315693637) (lf 103363220209672) (lf 7315693637) (lf 7315693637)) (lf 3162419)) (node (node (lf 1008911880453079184) (lf 11274616860) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1663051) (lf 8855365002464456196160) (lf 1663051) (lf 1663051)) (node (lf 62129722662989) (lf 936839992696242214) (lf 62129722662989) (lf 62129722662989)) (lf 3178861))) (node (node (node (lf 92919001325703) (lf 13423370312) (lf 92919001325703) (lf 92919001325703)) (node (lf 12684992677) (lf 7527109338470707314718) (lf 12684992677) (lf 12684992677)) (node (lf 8855446076609906933904) (lf 122608298491966) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8523800679) (lf 855775192826642470) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805715087) (lf 927833891879370792) (lf 10805715087) (lf 10805715087)) (node (lf 1531963) (lf 13825835086) (lf 1531963) (lf 1531963)) (node (lf 15101305045) (lf 127558314950712) (lf 15101305045) (lf 15101305045)) (node (lf 3187075) (lf 107764756938820) (lf 3187075) (lf 3187075))) (node (node (lf 84122707067016) (lf 8855247886883911794712) (lf 84122707067016) (lf 84122707067016)) (node (lf 42336097181701) (lf 113263388508236) (lf 42336097181701) (lf 42336097181701)) (node (lf 7986864231) (lf 7674701293364533772296) (lf 7986864231) (lf 7986864231)) (lf 3522881)) (node (node (lf 125906229469349) (lf 1135006070465789980) (lf 125906229469349) (lf 125906229469349)) (node (lf 1495239061920104516) (lf 8855446071655795523656) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 9298240007368016167116) (lf 127554087092280) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3449251))))) (node (node (node (node (node (lf 90117) (lf 3416479) (lf 90117) (lf 90117)) (node (lf 1026915284316102788) (lf 13690830876) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 130305886871749) (lf 8855446073854818779212) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826572574827) (lf 114361827065936) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 92919001325701) (lf 15033172035) (lf 92919001325701) (lf 92919001325701)) (node (lf 12819194023) (lf 7379562407478526738462) (lf 12819194023) (lf 12819194023)) (node (lf 1990867) (lf 129757338665068) (lf 1990867) (lf 1990867)) (node (lf 17114783987) (lf 936839987327336486) (lf 17114783987) (lf 17114783987))) (node (node (lf 10805715081) (lf 123156846215264) (lf 10805715081) (lf 10805715081)) (node (lf 11585104749883086422042) (lf 17047060606) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16980353229) (lf 122608701374532) (lf 16980353229) (lf 16980353229)) (node (lf 3514795) (lf 1062977068025610344) (lf 3514795) (lf 3514795))) (node (node (lf 3959660571) (lf 112160387203096) (lf 3959660571) (lf 3959660571)) (node (lf 97926681115943859833552900) (lf 139651667968076) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257831) (lf 8781587002582412951560) (lf 15638257831) (lf 15638257831)) (lf 3408201))) (node (node (node (lf 873778601320824964) (lf 13087473688) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 57727112241189) (lf 1135012667535654940) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912858300615) (lf 1004392885984198664) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114718439) (lf 747687701855387684) (lf 17114718439) (lf 17114718439))) (node (node (lf 5033517067) (lf 927851487487967304) (lf 5033517067) (lf 5033517067)) (node (lf 167130062790696) (lf 9298086841542593069086) (lf 167130062790696) (lf 167130062790696)) (node (lf 729111) (lf 1062972118612672548) (lf 729111) (lf 729111)) (node (lf 17114816755) (lf 129749620293680) (lf 17114816755) (lf 17114816755))) (node (node (lf 29139004497941) (lf 1135009370343440442) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916399665325) (lf 112162266251316) (lf 103916399665325) (lf 103916399665325)) (node (lf 15101305041) (lf 1071972723750453328) (lf 15101305041) (lf 15101305041)) (lf 3473693)) (node (node (lf 10551960965571011592206) (lf 9298023787849274884120) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15503794375) (lf 7527136375461634375738) (lf 15503794375) (lf 15503794375)) (node (lf 15638257833) (lf 1071944682177413140) (lf 15638257833) (lf 15638257833)) (lf 3473749))) (node (node (node (lf 13221798021) (lf 116561319460892) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999369) (lf 1144046255204073500) (lf 57728185999369) (lf 57728185999369)) (node (lf 53331750412361) (lf 1004392886386851854) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577312605488510992432) (lf 90167738499108) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 112159850840196) (lf 1144052856904466556) (lf 112159850840196) (lf 112159850840196)) (node (lf 133053390676114) (lf 9371783751342576058408) (lf 133053390676114) (lf 133053390676114)) (node (lf 1630359) (lf 116011094589482) (lf 1630359) (lf 1630359)) (node (lf 1139548160517701820) (lf 1071986461069115440) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 954862087250813074) (lf 837753097467166744) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 106115691405471) (lf 7600977391653600460852) (lf 106115691405471) (lf 106115691405471)) (node (lf 1892547) (lf 7674584199774221926408) (lf 1892547) (lf 1892547)) (lf 3326247)) (node (node (lf 106113677910169) (lf 10603446300) (lf 106113677910169) (lf 106113677910169)) (node (lf 128107132035271) (lf 7600959383852160712768) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040960235) (lf 936830094138802196) (lf 16040960235) (lf 16040960235)) (lf 3162467))) (node (node (node (lf 1122313) (lf 131954482970736) (lf 1122313) (lf 1122313)) (node (lf 11611234443) (lf 105563719991326) (lf 11611234443) (lf 11611234443)) (node (lf 123709085556937) (lf 122606687879206) (lf 123709085556937) (lf 123709085556937)) (node (lf 16846315699) (lf 90167738564644) (lf 16846315699) (lf 16846315699))) (node (node (lf 10671497359) (lf 139647641436188) (lf 10671497359) (lf 10671497359)) (node (lf 846776247694688404) (lf 12081004596) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 2056413) (lf 116012436029488) (lf 2056413) (lf 2056413)) (node (lf 2089201) (lf 104461389774904) (lf 2089201) (lf 2089201))) (node (node (lf 10330428896601853558792) (lf 9297870665461944008728) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953559201) (lf 116561118134336) (lf 12953559201) (lf 12953559201)) (node (lf 15906709733) (lf 801715508247674888) (lf 15906709733) (lf 15906709733)) (lf 3359035)) (node (node (lf 352291) (lf 1080956277062172700) (lf 352291) (lf 352291)) (node (lf 15772262603) (lf 9298113881832055013440) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873069) (lf 10737877040) (lf 132507057873069) (lf 132507057873069)) (lf 3285391)))) (node (node (node (node (lf 548875) (lf 3359103) (lf 548875) (lf 548875)) (node (lf 1324080283297005574) (lf 16107044892) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 14832771277) (lf 9298113889528636407886) (lf 14832771277) (lf 14832771277)) (node (lf 69826438291535) (lf 12617777268) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 110512261177481) (lf 16107724912) (lf 110512261177481) (lf 110512261177481)) (node (lf 16040419471) (lf 8265006123018195828766) (lf 16040419471) (lf 16040419471)) (node (lf 12544308436063486623812) (lf 950352990869733412) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056315) (lf 1062952877293404198) (lf 2056315) (lf 2056315))) (node (node (lf 936836693155233928) (lf 12080775220) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 103916399648923) (lf 1008908582655885370) (lf 103916399648923) (lf 103916399648923)) (node (lf 778319) (lf 127557510332520) (lf 778319) (lf 778319)) (node (lf 3293449) (lf 7674728344649111994430) (lf 3293449) (lf 3293449))) (node (node (lf 10671579283) (lf 131951596797976) (lf 10671579283) (lf 10671579283)) (node (lf 117111478853765) (lf 138552290541646) (lf 117111478853765) (lf 117111478853765)) (node (lf 15503777959) (lf 7674584203072756809742) (lf 15503777959) (lf 15503777959)) (lf 3391821))) (node (node (node (lf 4630585349) (lf 1008913529116033048) (lf 4630585349) (lf 4630585349)) (node (lf 31338833174537) (lf 1144024264971190300) (lf 31338833174537) (lf 31338833174537)) (node (lf 113813078204559) (lf 122604673695752) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 8781397866791225835556) (lf 1974385) (lf 1974385))) (node (node (lf 1663115) (lf 927853686511222860) (lf 1663115) (lf 1663115)) (node (lf 1369155863667154984) (lf 98967321215016) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 778263) (lf 950352991003951142) (lf 778263) (lf 778263)) (node (lf 16846250171) (lf 114361826410544) (lf 16846250171) (lf 16846250171))) (node (node (lf 46732801187861) (lf 1144019868133081152) (lf 46732801187861) (lf 46732801187861)) (node (lf 139101174472885) (lf 131953475846196) (lf 139101174472885) (lf 139101174472885)) (node (lf 843877) (lf 129757338304620) (lf 843877) (lf 843877)) (lf 3408159)) (node (node (lf 86441664369572064459407374) (lf 8265060162915189489688) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8486430125394151096454) (lf 8855301948771138011194) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241449) (lf 846766899831537684) (lf 15638241449) (lf 15638241449)) (lf 3359067))) (node (node (node (lf 1543626759) (lf 139651063988252) (lf 1543626759) (lf 1543626759)) (node (lf 128104447385737) (lf 7084306415907579953182) (lf 128104447385737) (lf 128104447385737)) (node (lf 62127843418185) (lf 122608164126734) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192107241) (lf 7231925407792333471780) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1171471) (lf 10201727000) (lf 1171471) (lf 1171471)) (node (lf 64325255864371) (lf 8855301938875533361192) (lf 64325255864371) (lf 64325255864371)) (node (lf 5973385289) (lf 1004417077522071594) (lf 5973385289) (lf 5973385289)) (node (lf 14093884496544365527102) (lf 855787295239290930) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 2080579607) (lf 1008889885857382424) (lf 2080579607) (lf 2080579607)) (node (lf 140200551866527) (lf 105565599039546) (lf 140200551866527) (lf 140200551866527)) (node (lf 1089999768121016514) (lf 747672308692598792) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3309867)) (node (node (lf 123708011454623) (lf 918821190502694940) (lf 123708011454623) (lf 123708011454623)) (node (lf 128106595131529) (lf 7600977398250670227520) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846282987) (lf 103365100175396) (lf 16846282987) (lf 16846282987)) (lf 3309923))) (node (node (node (lf 9740061028098481635332) (lf 13087703092) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12550758539) (lf 116558836432926) (lf 12550758539) (lf 12550758539)) (node (lf 132505178579089) (lf 14966587440) (lf 132505178579089) (lf 132505178579089)) (node (lf 68727329300565) (lf 1062952877159186468) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 113810124955787) (lf 900806796556959774) (lf 113810124955787) (lf 113810124955787)) (node (lf 103366241058964) (lf 954862088592457780) (lf 103366241058964) (lf 103366241058964)) (node (lf 1728715) (lf 116010422566962) (lf 1728715) (lf 1728715)) (node (lf 2072817) (lf 1044939579771912254) (lf 2072817) (lf 2072817))) (node (node (lf 10330573028832560971784) (lf 837764098891923480) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 614467) (lf 139650862661696) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 1071931485487300616) (lf 15906676901) (lf 15906676901)) (lf 3244351)) (node (node (lf 10773348927599102173218) (lf 1409052) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 15772246155) (lf 9372081002112122585152) (lf 15772246155) (lf 15772246155)) (node (lf 132507057823917) (lf 129753110380592) (lf 132507057823917) (lf 132507057823917)) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (node (lf 11342766215) (lf 918836583665713180) (lf 11342766215) (lf 11342766215)) (node (lf 15906611405) (lf 9371954912317672259668) (lf 15906611405) (lf 15906611405)) (node (lf 16175194347) (lf 1062963872007028816) (lf 16175194347) (lf 16175194347))) (node (node (lf 7379454313395251101828) (lf 17047249022) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16040583311) (lf 7527172388865490616350) (lf 16040583311) (lf 16040583311)) (node (lf 121510330671253) (lf 1004400584444756004) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389615675) (lf 801734199945347114) (lf 8389615675) (lf 8389615675))) (node (node (lf 10134659219) (lf 13422952520) (lf 10134659219) (lf 10134659219)) (node (lf 7010609527555859234970) (lf 1008922876307046484) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827023) (lf 130856850522222) (lf 1827023) (lf 1827023)) (node (lf 3293455) (lf 8781695128555888640080) (lf 3293455) (lf 3293455))) (node (node (lf 12550627467) (lf 7600896311467144855576) (lf 12550627467) (lf 12550627467)) (node (lf 7822338331541218279556) (lf 138552693194836) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129453998121) (lf 936852086116188174) (lf 62129453998121) (lf 62129453998121)) (lf 3408207))) (node (node (node (lf 10000343173) (lf 107213658325020) (lf 10000343173) (lf 10000343173)) (node (lf 26940786647049) (lf 1144026463994478620) (lf 26940786647049) (lf 26940786647049)) (node (lf 8191291231262545068174) (lf 122608164077576) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856913489) (lf 7674611236765148987428) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11611021451) (lf 1080980471888609364) (lf 11611021451) (lf 11611021451)) (node (lf 102816485367955) (lf 113260972589096) (lf 102816485367955) (lf 102816485367955)) (node (lf 103367511432038938879508502) (lf 122608164323366) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 208915598884972) (lf 12617416752) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 117108257235091) (lf 1008918476381487180) (lf 117108257235091) (lf 117108257235091)) (node (lf 1135012671898681516) (lf 8855274923874838855732) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 942187) (lf 103364831543304) (lf 942187) (lf 942187)) (lf 3178789)) (node (node (lf 105014166282383) (lf 9371873814539030609944) (lf 105014166282383) (lf 105014166282383)) (node (lf 44535120437257) (lf 9371864826031473524794) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638012073) (lf 846774596413046804) (lf 15638012073) (lf 15638012073)) (lf 3318163))) (node (node (node (lf 11208302727) (lf 13087522846) (lf 11208302727) (lf 11208302727)) (node (lf 127554691580040) (lf 837764099294576670) (lf 127554691580040) (lf 127554691580040)) (node (lf 123709085573325) (lf 1062972117136277518) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192074449) (lf 8781451909986754379812) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1216014781350232070) (lf 11543904284) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 31339638464533) (lf 7600959370658021179432) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973286937) (lf 1071972721200316458) (lf 5973286937) (lf 5973286937)) (node (lf 17114816703) (lf 1071954575634579506) (lf 17114816703) (lf 17114816703))) (node (node (lf 10268893331) (lf 6198817661073102192664) (lf 10268893331) (lf 10268893331)) (node (lf 35738356228145) (lf 116560715481146) (lf 35738356228145) (lf 35738356228145)) (node (lf 7047258181) (lf 8781397851398063046664) (lf 7047258181) (lf 7047258181)) (lf 3244337)) (node (node (lf 864779649745617040) (lf 1080950779503951900) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1044945627757707400) (lf 9371864829330008408128) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9224444023324234301610) (lf 90170691846180) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3228009))) (node (node (node (lf 84122371432583) (lf 12885426211) (lf 84122371432583) (lf 84122371432583)) (node (lf 11611234469) (lf 139648580960286) (lf 11611234469) (lf 11611234469)) (node (lf 8855446076609906966728) (lf 14161510560) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13724904574675183108148) (lf 936838890231824420) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 13892837519) (lf 11275468840) (lf 13892837519) (lf 13892837519)) (node (lf 1405158271937314856) (lf 12886310976) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 1663131) (lf 14161510456) (lf 1663131) (lf 1663131)) (node (lf 1974465) (lf 936856487249707076) (lf 1974465) (lf 1974465))) (node (node (lf 88520954912905) (lf 98966247473176) (lf 88520954912905) (lf 88520954912905)) (node (lf 1613893) (lf 131954818023496) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 1044938476770623496) (lf 7986815079) (lf 7986815079)) (lf 3440961)) (node (node (lf 95119098552453) (lf 864790088797028380) (lf 95119098552453) (lf 95119098552453)) (node (lf 59928551710789) (lf 8265069196502723313736) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127590573) (lf 97867273240626) (lf 139104127590573) (lf 139104127590573)) (lf 3342709)))) (node (node (node (node (lf 1597575) (lf 1179715) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 918839882200645660) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929465414) (lf 9372026976508780085344) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203773485263) (lf 1071984265401319528) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1138699) (lf 1144021520219095098) (lf 1138699) (lf 1138699)) (node (lf 130854635782286) (lf 8265060166213724373022) (lf 130854635782286) (lf 130854635782286)) (node (lf 117112082825364) (lf 1004407181514620964) (lf 117112082825364) (lf 117112082825364)) (node (lf 17114833147) (lf 97864319909936) (lf 17114833147) (lf 17114833147))) (node (node (lf 12013756563) (lf 15033565280) (lf 12013756563) (lf 12013756563)) (node (lf 9224218816401005428890) (lf 1144046258291196016) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1585320401457315920) (lf 122608700784708) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3424537)) (node (node (lf 19059154970) (lf 7527136356769936703512) (lf 19059154970) (lf 19059154970)) (node (lf 1630279) (lf 139653010145376) (lf 1630279) (lf 1630279)) (node (lf 13282160193960348811304) (lf 87970862792724) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3342673))) (node (node (node (lf 1351813) (lf 107214866432028) (lf 1351813) (lf 1351813)) (node (lf 57727112224777) (lf 1008922871206674460) (lf 57727112224777) (lf 57727112224777)) (node (lf 1712209) (lf 1062972116733624328) (lf 1712209) (lf 1712209)) (node (lf 62129722695729) (lf 103365099257892) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13758505093) (lf 1135030259721961539) (lf 13758505093) (lf 13758505093)) (node (lf 102266662445202) (lf 138549740404776) (lf 102266662445202) (lf 102266662445202)) (node (lf 1827015) (lf 116009885630506) (lf 1827015) (lf 1827015)) (node (lf 16980598973) (lf 1062963868517138480) (lf 16980598973) (lf 16980598973))) (node (node (lf 117110136316053) (lf 1080987065535823968) (lf 117110136316053) (lf 117110136316053)) (node (lf 69823350956063) (lf 7527136372163099492404) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990885) (lf 738665108900970504) (lf 1990885) (lf 1990885)) (lf 3309861)) (node (node (lf 8191210140627843104910) (lf 9371954879332323426328) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 99135164195684672269221896) (lf 9298167921729048674362) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315742795) (lf 1071938082557067284) (lf 7315742795) (lf 7315742795)) (lf 3473761))) (node (node (node (lf 13355835527) (lf 13087604776) (lf 13355835527) (lf 13355835527)) (node (lf 1342130966965346338) (lf 7379508364282998194206) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 132505178595529) (lf 116011094409236) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175177937) (lf 936838887815708708) (lf 16175177937) (lf 16175177937))) (node (node (lf 9731956875) (lf 112159850332188) (lf 9731956875) (lf 9731956875)) (node (lf 103915996995749) (lf 9298113868637915480104) (lf 103915996995749) (lf 103915996995749)) (node (lf 12765696389844098957338) (lf 14965735472) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 2089213) (lf 127555966140472) (lf 2089213) (lf 2089213))) (node (node (lf 10671546503) (lf 7526983234382605828120) (lf 10671546503) (lf 10671546503)) (node (lf 175926223028272) (lf 139650460008506) (lf 175926223028272) (lf 175926223028272)) (node (lf 7315693605) (lf 855758700152225800) (lf 7315693605) (lf 7315693605)) (lf 3195187)) (node (node (lf 8265006124671624741008) (lf 864783491727163420) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 5302231115) (lf 9298086860234290741312) (lf 5302231115) (lf 5302231115)) (node (lf 68727060930637) (lf 1062940782262845478) (lf 68727060930637) (lf 68727060930637)) (lf 3195245))) (node (node (node (lf 110511187370119) (lf 13691805772) (lf 110511187370119) (lf 110511187370119)) (node (lf 130304812884133) (lf 7600896314765679738910) (lf 130304812884133) (lf 130304812884133)) (node (lf 8855446076609772716176) (lf 116012436684880) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1684415537856004198) (lf 936839987327270950) (lf 1684415537856004198) (lf 1684415537856004198))) (node (node (lf 14026940559) (lf 1008898685172187176) (lf 14026940559) (lf 14026940559)) (node (lf 34638576115755) (lf 14228488276) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101305037) (lf 14160920632) (lf 15101305037) (lf 15101305037)) (node (lf 3219847) (lf 1044949475376562256) (lf 3219847) (lf 3219847))) (node (node (lf 87971199107208) (lf 9371756720948718764056) (lf 87971199107208) (lf 87971199107208)) (node (lf 46734143692805) (lf 116561923440716) (lf 46734143692805) (lf 46734143692805)) (node (lf 7449927719) (lf 8560145008904202862600) (lf 7449927719) (lf 7449927719)) (lf 3547567)) (node (node (lf 99517413499013) (lf 1144013269854748700) (lf 99517413499013) (lf 99517413499013)) (node (lf 1495254455284244554) (lf 9298167929425630068808) (lf 1495254455284244554) (lf 1495254455284244554)) (node (lf 9298240007368016167084) (lf 129753110380600) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3187075))))) (node (node (node (node (node (lf 90119) (lf 3441021) (lf 90119) (lf 90119)) (node (lf 1026919682362613892) (lf 13825064988) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 15906480331) (lf 9372081008709192351820) (lf 15906480331) (lf 15906480331)) (node (lf 69826572574823) (lf 127555966599272) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 110511187370117) (lf 15033983072) (lf 110511187370117) (lf 110511187370117)) (node (lf 11476983951) (lf 7527136360068471586846) (lf 11476983951) (lf 11476983951)) (node (lf 1728659) (lf 130856850292846) (lf 1728659) (lf 1728659)) (node (lf 17114783975) (lf 1044926379994841126) (lf 17114783975) (lf 17114783975))) (node (node (lf 14026940553) (lf 131952939237488) (lf 14026940553) (lf 14026940553)) (node (lf 94905178124557991190806554) (lf 900822191598796858) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1135030266232471756) (lf 114361826435152) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3178761) (lf 1071984267280367720) (lf 3178761) (lf 3178761))) (node (node (lf 2080595987) (lf 113259898847256) (lf 2080595987) (lf 2080595987)) (node (lf 117111747322053) (lf 116562057658446) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040911047) (lf 936823497069035528) (lf 16040911047) (lf 16040911047)) (lf 3424585))) (node (node (node (lf 1089541) (lf 878307490654584856) (lf 1089541) (lf 1089541)) (node (lf 31339370061863) (lf 1144019866924613660) (lf 31339370061863) (lf 31339370061863)) (node (lf 131405666967751) (lf 1004393985495842824) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040911055) (lf 846768000416923684) (lf 16040911055) (lf 16040911055))) (node (node (lf 1171595) (lf 1008916280780783688) (lf 1171595) (lf 1171595)) (node (lf 1369155863667154984) (lf 9371873817837565493278) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 680007) (lf 1071979317867429924) (lf 680007) (lf 680007)) (node (lf 17114816747) (lf 7785087024) (lf 17114816747) (lf 17114816747))) (node (node (lf 46731190542357) (lf 900825488254632000) (lf 46731190542357) (lf 46731190542357)) (node (lf 139100906021045) (lf 113261777895476) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101304993) (lf 1062977070374420584) (lf 15101304993) (lf 15101304993)) (lf 3490077)) (node (node (lf 10551960982613777399830) (lf 9371810764144247308312) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13490512007) (lf 7600923351756606799930) (lf 13490512007) (lf 13490512007)) (node (lf 16175145189) (lf 87970863284244) (lf 16175145189) (lf 16175145189)) (lf 3490133))) (node (node (node (lf 1105927) (lf 123158389325852) (lf 1105927) (lf 1105927)) (node (lf 92919941079177) (lf 1144052852273938460) (lf 92919941079177) (lf 92919941079177)) (node (lf 62127843434569) (lf 950352989393338382) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312605488510795824) (lf 801730897383931940) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 112161729937546) (lf 83572547616792) (lf 112161729937546) (lf 112161729937546)) (node (lf 1482805) (lf 7527136365566029725736) (lf 1482805) (lf 1482805)) (node (lf 2023575) (lf 122608164356138) (lf 2023575) (lf 2023575)) (node (lf 2089087) (lf 103366038847538) (lf 2089087) (lf 2089087))) (node (node (lf 954862087049461892) (lf 864774695634042904) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953575583) (lf 9371864822732938641460) (lf 12953575583) (lf 12953575583)) (node (lf 1990891) (lf 8560027915313891016712) (lf 1990891) (lf 1990891)) (lf 3162411)) (node (node (lf 123705863954585) (lf 837756396002066460) (lf 123705863954585) (lf 123705863954585)) (node (lf 128106595147913) (lf 7822320312737077985344) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846266603) (lf 90170691289124) (lf 16846266603) (lf 16846266603)) (lf 3195235))) (node (node (node (lf 40133852209159) (lf 138551552737404) (lf 40133852209159) (lf 40133852209159)) (node (lf 15772000427) (lf 109961766567966) (lf 15772000427) (lf 15772000427)) (node (lf 114912724066449) (lf 116009886548010) (lf 114912724066449) (lf 114912724066449)) (node (lf 1126035163082014898) (lf 855787294299766820) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 113810124972175) (lf 94568604368926) (lf 113810124972175) (lf 113810124972175)) (node (lf 103366241173668) (lf 864790096044884020) (lf 103366241173668) (lf 103366241173668)) (node (lf 1810587) (lf 127558314950704) (lf 1810587) (lf 1810587)) (node (lf 2089185) (lf 114356994572344) (lf 2089185) (lf 2089185))) (node (node (lf 10330573011789929414664) (lf 92369177608216) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115624304800) (lf 123158187999296) (lf 106115624304800) (lf 106115624304800)) (node (lf 15638241477) (lf 103363220275208) (lf 15638241477) (lf 15638241477)) (lf 3391803)) (node (node (lf 417827) (lf 1134999473395925020) (lf 417827) (lf 417827)) (node (lf 13758980235) (lf 9371900858127027437632) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639757) (lf 12617777200) (lf 139104127639757) (lf 139104127639757)) (lf 3375473)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1324114368224616482) (lf 16912449564) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 15906513101) (lf 8855446074954330406990) (lf 15906513101) (lf 15906513101)) (node (lf 13503584177088541573222) (lf 936856485370658884) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 110512261243017) (lf 16913031292) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819161231) (lf 8855301933377975222302) (lf 12819161231) (lf 12819161231)) (node (lf 12544182333624451366932) (lf 1004396186398179364) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8523849851) (lf 103365501911082) (lf 8523849851) (lf 8523849851))) (node (node (lf 1204243) (lf 837768496401563700) (lf 1204243) (lf 1204243)) (node (lf 105015911276715) (lf 1080966176693944378) (lf 105015911276715) (lf 105015911276715)) (node (lf 1040479) (lf 127558315638888) (lf 1040479) (lf 1040479)) (node (lf 3326217) (lf 8560172060188781084734) (lf 3326217) (lf 3326217))) (node (node (lf 10671579275) (lf 138548666662936) (lf 10671579275) (lf 10671579275)) (node (lf 125908377247941) (lf 139651802185806) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266164902) (lf 103363622862862) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457357))) (node (node (node (lf 2483200005) (lf 1080971123154092056) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999399) (lf 927853678659469340) (lf 57728185999399) (lf 57728185999399)) (node (lf 131405532717199) (lf 122604673761288) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856946281) (lf 747687705881919524) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10403045515) (lf 1008919579315667022) (lf 10403045515) (lf 10403045515)) (node (lf 1369155863667154984) (lf 102265856147496) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 974919) (lf 122606686961702) (lf 974919) (lf 974919)) (node (lf 9372081034555501134010) (lf 127555966140464) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 46732801122309) (lf 918844284810657864) (lf 46732801122309) (lf 46732801122309)) (node (lf 139100905971885) (lf 138550545711156) (lf 139100905971885) (lf 139100905971885)) (node (lf 876645) (lf 7674485120582419595272) (lf 876645) (lf 876645)) (lf 3440927)) (node (node (lf 88521357615255) (lf 8855355973274968883224) (lf 88521357615255) (lf 88521357615255)) (node (lf 1646665) (lf 9298023806540972556346) (lf 1646665) (lf 1646665)) (node (lf 16175145161) (lf 7674584206371291693076) (lf 16175145161) (lf 16175145161)) (lf 3391835))) (node (node (node (lf 2617368583) (lf 878300893987373086) (lf 2617368583) (lf 2617368583)) (node (lf 92919873962120) (lf 7527028273677414498334) (lf 92919873962120) (lf 92919873962120)) (node (lf 62128917192781) (lf 1004407180038225934) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194349) (lf 7674647265562168016932) (lf 16175194349) (lf 16175194349))) (node (node (lf 43432789794827) (lf 864774701003046936) (lf 43432789794827) (lf 43432789794827)) (node (lf 29140480991253) (lf 9298023796645367906344) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973385241) (lf 1044951123436044330) (lf 5973385241) (lf 5973385241)) (node (lf 14093884494345342271550) (lf 103366039339058) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1677910023) (lf 1080947480969052184) (lf 1677910023) (lf 1677910023)) (node (lf 17114325151) (lf 109963645616186) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 846767998537875464) (lf 1876069) (lf 1876069)) (lf 3326251)) (node (node (lf 106113677861009) (lf 927828389891653660) (lf 106113677861009) (lf 106113677861009)) (node (lf 128107132035209) (lf 8265060184905422045248) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943819) (lf 855774099891798052) (lf 16040943819) (lf 16040943819)) (lf 3342691))) (node (node (node (lf 9740205152082650513412) (lf 12482723875) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15772115115) (lf 123155906297886) (lf 15772115115) (lf 15772115115)) (node (lf 123709085524113) (lf 14161281080) (lf 123709085524113) (lf 123709085524113)) (node (lf 68727329300533) (lf 103365099814948) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 13892706443) (lf 1080950781652107294) (lf 13892706443) (lf 13892706443)) (node (lf 35737953542185) (lf 1080962878159061044) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056403) (lf 122607492333618) (lf 2056403) (lf 2056403)) (node (lf 2072801) (lf 1062953978281427006) (lf 2072801) (lf 2072801))) (node (node (lf 88520954929301) (lf 918828892184739864) (lf 88520954929301) (lf 88520954929301)) (node (lf 1614019) (lf 112163608428616) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 855787292420718600) (lf 15369543845) (lf 15369543845)) (lf 3350935)) (node (node (lf 10773348921001831055364) (lf 112161729380380) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8634004080183119200394) (lf 7600977402648716738632) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104396091597) (lf 130852622024752) (lf 139104396091597) (lf 139104396091597)) (lf 3506545)))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1597573) (lf 1597573)) (node (lf 15503532199) (lf 1080966172666970140) (lf 15503532199) (lf 15503532199)) (node (lf 8707854109071898132676) (lf 9372026969911710318676) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175194343) (lf 1071971071261786192) (lf 16175194343) (lf 16175194343))) (node (node (lf 7379454317793297612932) (lf 1008913531397734458) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 104465014505614) (lf 7600959365160463040542) (lf 104465014505614) (lf 104465014505614)) (node (lf 120960574963908) (lf 116009483042852) (lf 120960574963908) (lf 120960574963908)) (node (lf 8523833459) (lf 93466273447978) (lf 8523833459) (lf 8523833459))) (node (node (lf 10403094675) (lf 13691387980) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150620029098) (lf 1080980470345105492) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2089183) (lf 14161510516) (lf 2089183) (lf 2089183)) (node (lf 3277077) (lf 8781713142954398154832) (lf 3277077) (lf 3277077))) (node (node (lf 837756402512576650) (lf 8855274908481676066840) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8412634141899923931268) (lf 139652204838996) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282160193960349040680) (lf 1062952875682791438) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3440975))) (node (node (node (lf 11074084997) (lf 286748) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128485) (lf 1008919572671741980) (lf 57727649128485) (lf 57727649128485)) (node (lf 8781650092566125297806) (lf 1004407179635572744) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856913457) (lf 765702104391434276) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13758505099) (lf 1144030866671910996) (lf 13758505099) (lf 13758505099)) (node (lf 133603213615283) (lf 116559507521576) (lf 133603213615283) (lf 133603213615283)) (node (lf 1728711) (lf 1004407181648838694) (lf 1728711) (lf 1728711)) (node (lf 1711436586065756268) (lf 936853181466918960) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 117110136283283) (lf 1080976070419546188) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564735) (lf 9297996781644673400884) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 936836692550746120) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195173)) (node (node (lf 105014032031887) (lf 8855392002071987912728) (lf 105014032031887) (lf 105014032031887)) (node (lf 57729259970569) (lf 7822347331036307374138) (lf 57729259970569) (lf 57729259970569)) (node (lf 8855486620552901755048) (lf 801722105317441556) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3375457))) (node (node (node (lf 13355786375) (lf 918841536971112478) (lf 13355786375) (lf 13355786375)) (node (lf 127554691563656) (lf 98966650126366) (lf 127554691563656) (lf 127554691563656)) (node (lf 132505178595533) (lf 116009215361044) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194321) (lf 801730901410463780) (lf 16175194321) (lf 16175194321))) (node (node (lf 1216014782356905994) (lf 1179676) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 64325255864357) (lf 8265042157312772997160) (lf 64325255864357) (lf 64325255864357)) (node (lf 1007691) (lf 116009886187562) (lf 1007691) (lf 1007691)) (node (lf 17114783935) (lf 104466221613112) (lf 17114783935) (lf 17114783935))) (node (node (lf 10671562903) (lf 86871619387416) (lf 10671562903) (lf 10671562903)) (node (lf 1441187619047669808) (lf 123157785346106) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7047258149) (lf 7674611221371986198536) (lf 7047258149) (lf 7047258149)) (lf 3309873)) (node (node (lf 1008894837821472912) (lf 1134993975837704220) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1044949476249747592) (lf 7822347334334842257472) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1941613) (lf 91270202916902) (lf 1941613) (lf 1941613)) (lf 3309929))) (node (node (node (lf 92918464454791) (lf 12885450816) (lf 92918464454791) (lf 92918464454791)) (node (lf 12684992683) (lf 7084387480700872769566) (lf 12684992683) (lf 12684992683)) (node (lf 8265082710607389065360) (lf 14966816928) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023543) (lf 91263223595046) (lf 2023543) (lf 2023543))) (node (node (lf 7600770206283894702214) (lf 864783497096069160) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1405154423310975000) (lf 13423181896) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 2056347) (lf 14966816824) (lf 2056347) (lf 2056347)) (node (lf 1843393) (lf 1044942878306795588) (lf 1843393) (lf 1843393))) (node (node (lf 720660063086346376) (lf 7084360455804573614104) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 46734412161093) (lf 138551887888456) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274567) (lf 1062952875280138248) (lf 7047274567) (lf 7047274567)) (lf 3473729)) (node (node (lf 125905692598437) (lf 918833285130780700) (lf 125905692598437) (lf 125905692598437)) (node (lf 59928820162629) (lf 8855365006862502707272) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307497500845) (lf 12617777208) (lf 130307497500845) (lf 130307497500845)) (lf 3252619)))) (node (node (node (node (lf 1204363) (lf 1597584) (lf 1204363) (lf 1204363)) (node (lf 26940786663461) (lf 927847081589604380) (lf 26940786663461) (lf 26940786663461)) (node (lf 100948774286038799349235726) (lf 9372081028500401651824) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17114718443) (lf 1071986464424575084) (lf 17114718443) (lf 17114718443))) (node (node (lf 1812062219) (lf 954870336271843392) (lf 1812062219) (lf 1812062219)) (node (lf 130854635749518) (lf 9371864810638310735902) (lf 130854635749518) (lf 130854635749518)) (node (lf 729171) (lf 950373881590972452) (lf 729171) (lf 729171)) (node (lf 16980599027) (lf 12616925232) (lf 16980599027) (lf 16980599027))) (node (node (lf 7748434236364146507923) (lf 16107307120) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227823600260169882) (lf 102266661453876) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1585320401457315920) (lf 1062963868517163088) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375389)) (node (node (lf 156132597514260) (lf 7600923333064909127704) (lf 156132597514260) (lf 156132597514260)) (node (lf 5302198343) (lf 138554572243056) (lf 5302198343) (lf 5302198343)) (node (lf 13282160193960214593576) (lf 103364831641620) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3375445))) (node (node (node (lf 1613957) (lf 107215269134364) (lf 1613957) (lf 1613957)) (node (lf 31339370061833) (lf 1135023662652096540) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535523156041) (lf 122604674252808) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129722499121) (lf 855774093315014692) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13758734481) (lf 1135030264486920288) (lf 13758734481) (lf 13758734481)) (node (lf 133053390684339) (lf 139649252048936) (lf 133053390684339) (lf 133053390684339)) (node (lf 2023647) (lf 122606955397162) (lf 2023647) (lf 2023647)) (node (lf 16980484317) (lf 1071971067906097200) (lf 16980484317) (lf 16980484317))) (node (node (lf 117110136283269) (lf 1135039057157390448) (lf 117110136283269) (lf 117110136283269)) (node (lf 69823216705567) (lf 7822284277342989189172) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876163) (lf 6567779555349635563528) (lf 1876163) (lf 1876163)) (lf 3326245)) (node (node (lf 8191210140627843072142) (lf 9298239960631389061144) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 99135754527527676485877768) (lf 9371954898024021098554) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315742763) (lf 81371645542420) (lf 7315742763) (lf 7315742763)) (lf 3490145))) (node (node (node (lf 11208417415) (lf 1008913530189774888) (lf 11208417415) (lf 11208417415)) (node (lf 1342130965958639626) (lf 7527082316872943042590) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 114912858284177) (lf 1044957719029415956) (lf 114912858284177) (lf 114912858284177)) (node (lf 16175145169) (lf 1044925280483213348) (lf 16175145169) (lf 16175145169))) (node (node (lf 113809185431691) (lf 113259361976348) (lf 113809185431691) (lf 113809185431691)) (node (lf 103915996995733) (lf 8855446054063609479208) (lf 103915996995733) (lf 103915996995733)) (node (lf 1827037) (lf 14161510448) (lf 1827037) (lf 1827037)) (node (lf 17114833137) (lf 129754989428792) (lf 17114833137) (lf 17114833137))) (node (node (lf 711652314142883974) (lf 7600770210677578252312) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1441187619047669808) (lf 109964048269376) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7852564549) (lf 936823494652854280) (lf 7852564549) (lf 7852564549)) (lf 3227955)) (node (node (lf 1008911880453030032) (lf 918826688060915740) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 7181295691) (lf 9371873836529263165504) (lf 7181295691) (lf 7181295691)) (node (lf 13429788193594314408036) (lf 93469226172458) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3244397))) (node (node (node (lf 84122371432581) (lf 13826023502) (lf 84122371432581) (lf 84122371432581)) (node (lf 15906218149) (lf 8855274911780210950174) (lf 15906218149) (lf 15906218149)) (node (lf 696403) (lf 122609506451536) (lf 696403) (lf 696403)) (node (lf 2023667) (lf 1044926379994775590) (lf 2023667) (lf 2023667))) (node (node (lf 88520417992841) (lf 1080956279210246184) (lf 88520417992841) (lf 88520417992841)) (node (lf 67624193450027) (lf 15033794656) (lf 67624193450027) (lf 67624193450027)) (node (lf 16980386013) (lf 14966227000) (lf 16980386013) (lf 16980386013)) (node (lf 3252619) (lf 1062963873886077008) (lf 3252619) (lf 3252619))) (node (node (lf 87971199090824) (lf 102264782405656) (lf 87971199090824) (lf 87971199090824)) (node (lf 46734412128261) (lf 123158993305676) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040927463) (lf 7674728314962298044424) (lf 16040927463) (lf 16040927463)) (lf 3227973)) (node (node (lf 125906229502117) (lf 12482723868) (lf 125906229502117) (lf 125906229502117)) (node (lf 1495254455284244548) (lf 9372081006510169096264) (lf 1495254455284244548) (lf 1495254455284244548)) (node (lf 9298240007368015970476) (lf 10738368568) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3219847))))) (node (node (node (node (node (lf 155655) (lf 3506557) (lf 155655) (lf 155655)) (node (lf 1026919682631049348) (lf 14227767324) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 121510062301381) (lf 8265096221399022469198) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826572574799) (lf 129754989854828) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 92919001391241) (lf 16107044899) (lf 92919001391241) (lf 92919001391241)) (node (lf 16040419495) (lf 7600923336363444011038) (lf 16040419495) (lf 16040419495)) (node (lf 1744981) (lf 14966587508) (lf 1744981) (lf 1744981)) (node (lf 2023657) (lf 1071947978161717286) (lf 2023657) (lf 2023657))) (node (node (lf 14027071633) (lf 138550009004156) (lf 14027071633) (lf 14027071633)) (node (lf 105016045559987) (lf 918836590108311610) (lf 105016045559987) (lf 105016045559987)) (node (lf 1826911) (lf 116012436914256) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 1071986466303623276) (lf 3211529) (lf 3211529))) (node (node (lf 2080595979) (lf 116558433779736) (lf 2080595979) (lf 2080595979)) (node (lf 112713432342661) (lf 123159127523406) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911015) (lf 103364831592462) (lf 16040911015) (lf 16040911015)) (lf 3490121))) (node (node (node (lf 1409359877) (lf 918841536568459288) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663433) (lf 918844280247222300) (lf 26940786663433) (lf 26940786663433)) (node (lf 131405666967695) (lf 950352988990685192) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114718415) (lf 7674593222366639472676) (lf 17114718415) (lf 17114718415))) (node (node (lf 1269899) (lf 1135017070347386952) (lf 1269899) (lf 1269899)) (node (lf 167133284016168) (lf 11544100904) (lf 167133284016168) (lf 167133284016168)) (node (lf 974931) (lf 116009483534372) (lf 974931) (lf 974931)) (node (lf 17114816699) (lf 104466221613104) (lf 17114816699) (lf 17114816699))) (node (node (lf 46732801155093) (lf 1008911879311720512) (lf 46732801155093) (lf 46732801155093)) (node (lf 139100906021037) (lf 116560312827956) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101206689) (lf 127558315049064) (lf 15101206689) (lf 15101206689)) (lf 3522845)) (node (node (lf 10551960982613777399822) (lf 9371846792941266337816) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15503843527) (lf 7822284280641524072506) (lf 15503843527) (lf 15503843527)) (node (lf 132506789388457) (lf 6567779561946705330196) (lf 132506789388457) (lf 132506789388457)) (lf 3539285))) (node (node (node (lf 1006706695) (lf 138546786885660) (lf 1006706695) (lf 1006706695)) (node (lf 128104447402149) (lf 92369580261406) (lf 128104447402149) (lf 128104447402149)) (node (lf 62128917192783) (lf 122605076348942) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488242360368) (lf 846774597486788644) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 112161729888388) (lf 756688309945958424) (lf 112161729888388) (lf 112161729888388)) (node (lf 31339638579237) (lf 7600923341861002149928) (lf 31339638579237) (lf 31339638579237)) (node (lf 1108007568218308758) (lf 950367284923760682) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 14093884496544902529118) (lf 855781789896474674) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 954862087250813060) (lf 918817891967795224) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12819325087) (lf 9371873829932193398836) (lf 12819325087) (lf 12819325087)) (node (lf 1925315) (lf 8781388844198808289288) (lf 1925315) (lf 1925315)) (lf 3195179)) (node (node (lf 106113677910161) (lf 864777994168942620) (lf 106113677910161) (lf 106113677910161)) (node (lf 128107132035269) (lf 8855337980866691924032) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726091) (lf 801730904363253796) (lf 15906726091) (lf 15906726091)) (lf 3228003))) (node (node (node (lf 40133852209157) (lf 12080021539) (lf 40133852209157) (lf 40133852209157)) (node (lf 102815948431499) (lf 112160789856286) (lf 102815948431499) (lf 102815948431499)) (node (lf 132506252353741) (lf 122606956314666) (lf 132506252353741) (lf 132506252353741)) (node (lf 68727329415253) (lf 936852087592583204) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 13892722831) (lf 10604380190) (lf 13892722831) (lf 13892722831)) (node (lf 103366241173652) (lf 900818893063913524) (lf 103366241173652) (lf 103366241173652)) (node (lf 2056415) (lf 129757338239024) (lf 2056415) (lf 2056415)) (node (lf 2089153) (lf 882809993186279486) (lf 2089153) (lf 2089153))) (node (node (lf 10330573028832560988180) (lf 810742501127651352) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1597507) (lf 131954281152576) (lf 1597507) (lf 1597507)) (node (lf 15638241445) (lf 936823494652919816) (lf 15638241445) (lf 15638241445)) (lf 3506491)) (node (node (lf 1351717) (lf 1144006672784883740) (lf 1351717) (lf 1351717)) (node (lf 15772278987) (lf 9371954901322555981888) (lf 15772278987) (lf 15772278987)) (node (lf 139104127639725) (lf 114359947362352) (lf 139104127639725) (lf 139104127639725)) (lf 3408241)))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 10847144904496058220550) (lf 17046683676) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130306960629957) (lf 9372081009808703979598) (lf 130306960629957) (lf 130306960629957)) (node (lf 13503584177088541573198) (lf 1062957274937262148) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 6198790635083801870468) (lf 17046683683) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16040583335) (lf 9298023791147809767454) (lf 16040583335) (lf 16040583335)) (node (lf 12544308436063486623764) (lf 122606552743972) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8389615731) (lf 936842186350526506) (lf 8389615731) (lf 8389615731))) (node (node (lf 1543675923) (lf 12483428410) (lf 1543675923) (lf 1543675923)) (node (lf 102816351084699) (lf 1144024268058640456) (lf 102816351084699) (lf 102816351084699)) (node (lf 778271) (lf 129756533588076) (lf 778271) (lf 778271)) (node (lf 3162383) (lf 8560226103384309628990) (lf 3162383) (lf 3162383))) (node (node (lf 12550660251) (lf 139648178307096) (lf 12550660251) (lf 12550660251)) (node (lf 117111747289221) (lf 123159530176596) (lf 117111747289221) (lf 117111747289221)) (node (lf 1908841) (lf 936826793187737614) (lf 1908841) (lf 1908841)) (lf 3490125))) (node (node (node (lf 4630814725) (lf 1135014318682636312) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241161) (lf 1008918473160097820) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405532684431) (lf 103363220496392) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856946257) (lf 6567806592340562624548) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13624270987) (lf 1080977173353726030) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 105564391079976) (lf 1466419) (lf 1466419)) (node (lf 581655) (lf 122606687027238) (lf 581655) (lf 581655)) (node (lf 2072701) (lf 129754989428784) (lf 2072701) (lf 2072701))) (node (node (lf 83418980840614172431630340) (lf 1080973871396290632) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1135012671898730676) (lf 139650057355316) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 876647) (lf 7674512142180183867400) (lf 876647) (lf 876647)) (lf 3490079)) (node (node (lf 88521357615247) (lf 9298077831044803428376) (lf 88521357615247) (lf 88521357615247)) (node (lf 40136939708425) (lf 9371810782835944980538) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175145129) (lf 738671710534139924) (lf 16175145129) (lf 16175145129)) (lf 3490139))) (node (node (node (lf 9597689991) (lf 10603487262) (lf 9597689991) (lf 9597689991)) (node (lf 127554691580068) (lf 9371702681051725103134) (lf 127554691580068) (lf 127554691580068)) (node (lf 62128917192777) (lf 1004417075643023374) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107217) (lf 8560090981101837107236) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 43432789794823) (lf 918817896531591192) (lf 43432789794823) (lf 43432789794823)) (node (lf 64324987412517) (lf 9371810772940340330536) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510288969) (lf 1044957720505810986) (lf 6510288969) (lf 6510288969)) (node (lf 17114816759) (lf 936846586813218866) (lf 17114816759) (lf 17114816759))) (node (node (lf 2080563219) (lf 1134990677302804504) (lf 2080563219) (lf 2080563219)) (node (lf 1144019871287689374) (lf 112162668904506) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 7315726437) (lf 7674593206973476683784) (lf 7315726437) (lf 7315726437)) (lf 3178801)) (node (node (lf 123705863905425) (lf 954849988058529820) (lf 123705863905425) (lf 123705863905425)) (node (lf 1044949476249747652) (lf 8855355995265201438784) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040943787) (lf 936838893184614436) (lf 16040943787) (lf 16040943787)) (lf 3178857))) (node (node (node (lf 9740205152083657170950) (lf 12482797626) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1053944578930204810) (lf 131951999451166) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 132505178546321) (lf 14966587448) (lf 132505178546321) (lf 132505178546321)) (node (lf 68727329169461) (lf 7674701308757696561188) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10671480967) (lf 1144001176435408926) (lf 10671480967) (lf 10671480967)) (node (lf 35737953542169) (lf 1144013272942362676) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728667) (lf 116010423058482) (lf 1728667) (lf 1728667)) (node (lf 2072769) (lf 1071961177536184382) (lf 2072769) (lf 2072769))) (node (node (lf 84122774184073) (lf 1008900884732313624) (lf 84122774184073) (lf 84122774184073)) (node (lf 1630403) (lf 113263120072776) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 882808890184990728) (lf 1892455) (lf 1892455)) (lf 3375425)) (node (node (lf 88255274414891845003001860) (lf 131952938975260) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1679437) (lf 8265060189303468556360) (lf 1679437) (lf 1679437)) (node (lf 132507057627309) (lf 97867272749106) (lf 132507057627309) (lf 132507057627309)) (lf 3178869)))) (node (node (node (node (lf 1138823) (lf 107212585435160) (lf 1138823) (lf 1138823)) (node (lf 15503515783) (lf 1135009369000722460) (lf 15503515783) (lf 15503515783)) (node (lf 1695823) (lf 9372081013107238862932) (lf 1695823) (lf 1695823)) (node (lf 17114734831) (lf 114359947657296) (lf 17114734831) (lf 17114734831))) (node (node (lf 7379454317793767399558) (lf 1080971125435793466) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 130854635782310) (lf 9371846796239801221150) (lf 130854635782310) (lf 130854635782310)) (node (lf 990909030104334484) (lf 122606552809508) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8523833451) (lf 1062952877561839658) (lf 8523833451) (lf 8523833451))) (node (node (lf 12013707411) (lf 13825605710) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029082) (lf 1144030865128407124) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826975) (lf 950373883335802942) (lf 1826975) (lf 1826975)) (node (lf 3375385) (lf 8781713156148537688168) (lf 3375385) (lf 3375385))) (node (node (lf 156132597514260) (lf 9297996766251510611992) (lf 156132597514260) (lf 156132597514260)) (node (lf 8412670170696942895236) (lf 131956428636256) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807456308923179341512744) (lf 738678309751390228) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3457359))) (node (node (node (lf 13221568645) (lf 548892) (lf 13221568645) (lf 13221568645)) (node (lf 31338833158153) (lf 1135020364117164060) (lf 31338833158153) (lf 31338833158153)) (node (lf 8781650092566125265038) (lf 950373879711924232) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856716849) (lf 801730896981262372) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 13758734475) (lf 1080987068958376032) (lf 13758734475) (lf 13758734475)) (node (lf 133602810945683) (lf 123156577386536) (lf 133602810945683) (lf 133602810945683)) (node (lf 2023635) (lf 1004417077253636134) (lf 2023635) (lf 2023635)) (node (lf 208915598835820) (lf 1044942872669356080) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 99516071190661) (lf 1008919575893114958) (lf 99516071190661) (lf 99516071190661)) (node (lf 35738356244511) (lf 9371783757939645825076) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892581) (lf 1044923083607834632) (lf 1892581) (lf 1892581)) (lf 3227941)) (node (node (lf 8191075032088930599054) (lf 8855446045267516456984) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 57729796874249) (lf 8265069188806141919290) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925227) (lf 103364025581588) (lf 1925227) (lf 1925227)) (lf 3408225))) (node (node (node (lf 10134610055) (lf 1008913529518686238) (lf 10134610055) (lf 10134610055)) (node (lf 1400875) (lf 6862999530218191224862) (lf 1400875) (lf 1400875)) (node (lf 114912858316945) (lf 950352989795991572) (lf 114912858316945) (lf 114912858316945)) (node (lf 16175177961) (lf 103365099323428) (lf 16175177961) (lf 16175177961))) (node (node (lf 1216014782356905990) (lf 102264245534748) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 64325255864341) (lf 9371846801737359360040) (lf 64325255864341) (lf 64325255864341)) (node (lf 614427) (lf 122606955954218) (lf 614427) (lf 614427)) (node (lf 17114718399) (lf 107764756545592) (lf 17114718399) (lf 17114718399))) (node (node (lf 10268893319) (lf 6862900447727854010392) (lf 10268893319) (lf 10268893319)) (node (lf 1441187619047669808) (lf 131953878499386) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7852630117) (lf 74770549178376) (lf 7852630117) (lf 7852630117)) (lf 3326257)) (node (node (lf 1008911880453079192) (lf 1144001175226662940) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1044949476249731208) (lf 8265069192104676802624) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68727060930661) (lf 103365234393126) (lf 68727060930661) (lf 68727060930661)) (lf 3342697))) (node (node (node (lf 110510650499207) (lf 13087801408) (lf 110510650499207) (lf 110510650499207)) (node (lf 15906218155) (lf 7379535385880762466334) (lf 15906218155) (lf 15906218155)) (node (lf 8855446076609906966672) (lf 104464342736958) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8523800691) (lf 103365233475622) (lf 8523800691) (lf 8523800691))) (node (node (lf 9731956873) (lf 918826692624613416) (lf 9731956873) (lf 9731956873)) (node (lf 11511056563710483300376) (lf 13691617356) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 9224371956932425629850) (lf 122608297689144) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1144052859925168320) (lf 1062957276816310340) (lf 1144052859925168320) (lf 1144052859925168320))) (node (node (lf 87971199107220) (lf 7822230218754297856024) (lf 87971199107220) (lf 87971199107220)) (node (lf 55530505183301) (lf 139651399532616) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047274535) (lf 7231979435594699227144) (lf 7047274535) (lf 7047274535)) (lf 3506497)) (node (node (lf 99517145063557) (lf 927840484519739420) (lf 99517145063557) (lf 99517145063557)) (node (lf 12249124497688531386436) (lf 9371900862525073948744) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 139104127393965) (lf 114359947362360) (lf 139104127393965) (lf 139104127393965)) (lf 3277175)))) (node (node (node (node (lf 1597579) (lf 139651064135806) (lf 1597579) (lf 1597579)) (node (lf 31338833174565) (lf 954868679756480540) (lf 31338833174565) (lf 31338833174565)) (node (lf 100949364644900102929465358) (lf 1004384089891045384) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943823) (lf 747687701318516772) (lf 16040943823) (lf 16040943823))) (node (node (lf 2885804043) (lf 1008913531800387648) (lf 2885804043) (lf 2885804043)) (node (lf 1071961176328683662) (lf 8265069173412979130398) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 729159) (lf 1004417077119418404) (lf 729159) (lf 729159)) (node (lf 16980599019) (lf 114354578456624) (lf 16980599019) (lf 16980599019))) (node (node (lf 1220629) (lf 16912613500) (lf 1220629) (lf 1220629)) (node (lf 106115557187765) (lf 105565196386356) (lf 106115557187765) (lf 106115557187765)) (node (lf 193520556818520) (lf 1062965524495695952) (lf 193520556818520) (lf 193520556818520)) (lf 3391773)) (node (node (lf 19059154964) (lf 7822284261949826400280) (lf 19059154964) (lf 19059154964)) (node (lf 6912860231) (lf 139654083887216) (lf 6912860231) (lf 6912860231)) (node (lf 16175145191) (lf 855771900063236116) (lf 16175145191) (lf 16175145191)) (lf 3391829))) (node (node (node (lf 11074183301) (lf 112155286593564) (lf 11074183301) (lf 11074183301)) (node (lf 57728186064937) (lf 1144030862041055260) (lf 57728186064937) (lf 57728186064937)) (node (lf 53331750412365) (lf 116009215311886) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129454063665) (lf 936838887815643172) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13758734469) (lf 1144037463741677664) (lf 13758734469) (lf 13758734469)) (node (lf 133052988022930) (lf 7084387486198430908456) (lf 133052988022930) (lf 133052988022930)) (node (lf 1826967) (lf 950357389318963242) (lf 1826967) (lf 1826967)) (node (lf 16980484285) (lf 1062977062656868400) (lf 16980484285) (lf 16980484285))) (node (node (lf 810731505810817156) (lf 711652306021744664) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1432179870104240158) (lf 8265006135112823734324) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 1925351) (lf 738665109437841416) (lf 1925351) (lf 1925351)) (lf 3162407)) (node (node (lf 8191210140077751713934) (lf 9372080980121890029592) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 99135754527527676485861384) (lf 9372026955618059157562) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449960491) (lf 855787293226024980) (lf 7449960491) (lf 7449960491)) (lf 3514795))) (node (node (node (lf 13356032135) (lf 1597612) (lf 13356032135) (lf 13356032135)) (node (lf 10994736881380117200906) (lf 7600869293167915466782) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 123709085573265) (lf 122606553661476) (lf 123709085573265) (lf 123709085573265)) (node (lf 1085498367919587536) (lf 1062939679261130788) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 87420906365063) (lf 123154966773788) (lf 87420906365063) (lf 87420906365063)) (node (lf 99517816152213) (lf 9298167911833444024360) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810643) (lf 14966816816) (lf 1810643) (lf 1810643)) (node (lf 17114833121) (lf 130854501072952) (lf 17114833121) (lf 17114833121))) (node (node (lf 1253401) (lf 8264852997332330070040) (lf 1253401) (lf 1253401)) (node (lf 175926222979120) (lf 112163071557696) (lf 175926222979120) (lf 175926222979120)) (node (lf 7852564517) (lf 1044909887320358920) (lf 7852564517) (lf 7852564517)) (lf 3326259)) (node (node (lf 303139) (lf 927833887449874460) (lf 303139) (lf 303139)) (node (lf 5302214667) (lf 8265096213702441074752) (lf 5302214667) (lf 5302214667)) (node (lf 13429734148749317144652) (lf 103365502828586) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3342701))) (node (node (node (lf 92918464454789) (lf 14228676692) (lf 92918464454789) (lf 92918464454789)) (node (lf 15906349229) (lf 9297996769550045495326) (lf 15906349229) (lf 15906349229)) (node (lf 1745107) (lf 127558315409512) (lf 1745107) (lf 1745107)) (node (lf 2089207) (lf 801731996895559718) (lf 2089207) (lf 2089207))) (node (node (lf 114908697059465) (lf 1134999474738790440) (lf 114908697059465) (lf 114908697059465)) (node (lf 11585104751532957909018) (lf 16107536496) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14832804045) (lf 122608298721342) (lf 14832804045) (lf 14832804045)) (node (lf 3293443) (lf 1071971073140834384) (lf 3293443) (lf 3293443))) (node (node (lf 1269787) (lf 105563317338136) (lf 1269787) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 131955086458956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577798375) (lf 8560226073697495678984) (lf 16577798375) (lf 16577798375)) (lf 3293509)) (node (node (lf 810742502202318980) (lf 12885426204) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 114912724082885) (lf 8265069198701746569292) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298240007367613317292) (lf 104466222415934) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p29999 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cfe2ad85de841b077c17d8f88819334b46a78d8101921ccc3fd87450e7e359c0058d431aba08c40ef8fb7041a082c6aa852f1e4934b66c28d791b02032439987fb0e8a002c6a181df05060a3c1468d2d1aa936166ae800b1a86359c1a982311b02032439a87fd0ea20a8a064cd670016350c6ae82311b0903160628011019136160058d4303be07ac2af8d849ed3045c09f4d838cfe1a226c0cd670016350c16a8d849a5b360c69687478b7e3582107c04d03be1d1c107852b0a5e07ac61b8d608e8f077c39f87410ff61ff4399874703d614b46b04d7f80ae131a6b0c09f04b934d627c84989a5f16cc3444c379eee1cca3bfc7b30efd104e7d08732880b101420984f695cb045c3f9c039027d17862de85e08eb70e9401146f9813e1be2380c33714a91be60ef82588bf718ac2fc453180be0862005cd7104f2002a179c7450df23e32005c5fb1aaa002c2de8d810ad60bcc01d820685e7002c2978d7105b61d6c6b041ff8e021fca005c1ff0a62091c6bf800b0ae2360c6b385fb1aaa078c10d8d5d05e60a3c1488d791a5a0d4c04f803b04ba081c3a2856b0df236043a7863b05490bce0ff8531048e35fc00585711b0630dc0ff8d670bf635540f1821b1f1635741a98f7904b60bcc3e9cf830e89002e6b887d305b6002c6b047d39ace35743e98d7906a635c47c58d3515c91d6e2fd8d5503c63e2c1708d2f1b0a04443308fa50eb51f4e2988d711ed235840ff82471afe3e2c6ae800b051e360c01d8635040e3db4576400b83fe14c41238d7f0bf635540f182e11a5e361433085510eb61be43a287c304ba002c29a475b83fe14c41238d7f0aa2086c7c587cf0fde166433983ad1ef91bf63fa87d28df7064c0c880228a6317ec6a78d5503c607fc10d82530ace14c437e8d61041a1d0437d875b1ae23e5c2fd8d5503c63e2c7d88d2f02220ac43308d848dfb07fc10d8d671a9e3dcc6bc8f8b1aba0d4c2fd8d5503c614c410686fd0e7d3dce7cb8f809e4b001412e45319f2e00ec29846fd8df21d8417945318a6207fc12985670bf6353c6aa81e304363e2c1038d7105b63ec46b08d2f0dfa04440028f248dfb17ec6a78d5503c607fc10d8f8b0a5e14c412e87470e921bec37e87410eba3dcc1054d3586c634d2792c2b11eea082a2fdc1ff04363e2c6ae8d671f1e3ef40fc85fb06a635c46bc8fb105b634bc6c28d61022219840f28f251a9e0ac43ad86fb0e823ebc1064f259ace35742fd8353050635e22fdcfbb1af23ecc0548fbb1af207fc10d8d5d05123edc39f86f90e9e0a9431585fb1e493eee0ff821b1f7e1be439f8fbb1f6e353a7ddcfbb1f1e2bfc0ff82471afe357414386351b053eee0548fbf0df21cfc7e0833503fe3ef40fc81f71f1e086c1378fb71a9e084c10a885f15e6008c2a5831f05663eea7e0c1ff043617242e78d830cbe091c6a781e10af608322fdc1ff1f7a07e47c785c904de17ec1928d709f7f1d3c0ff821b054635727decf8f1f162b8a7ddc5490d52008c7dcc191062d3ebe2bd8fae9f6f0784106820b0af601346c1828b1a593ed62b886350b293ece1418d4e8fe31fc43fa87dc87330db420883989f6300fc1708206881f103c20184f683ff07fc6b847598ff61d627d7c2891b053eb63ae87f50e913eae34384c69f53016c2634fa786da0e627d1c05f098d35f62be85b4986f0a3c6bc4aa99f461f6a0ffcd851aba30dc0ff82e11a5e359c01d827904063dc42b38d7d1afe122411f849b15513e9637c8759056107fe01d827903fd3e8e3fe87508fbf1c043ef4fa18ff61cfa7cfc03b04093e6e021856d04093e2e7c58d611f36359a7cec7d90bbd1f367c485bd0e9a14d438087cc9f370b2c6c24f9986de016c217858507553e2e7c58d2f058a00fc7cb82070a763c727cbc2791ae13e562e285c709ed3e4e08b82ba9f231cfc3fd874e9f1f09c46b84f8d8e9e0a9a7c5cd6705ae36127c4c5bd04b53e1e3fe87469ef30bec7bc8d609f0b1d647c1c7fb0ec13e066b88f6985b63da27bfc36d008615b41ca4f7d890e12246be8f7b86da010c2b683969ef30b6c6b84f778ff61d127bac7410ffa1d6a7b9c00705611df63fa877c9ee3010c2b682028e6f1fd439b4f6f8ba202c413747c78dfa1f1c29a4f6d8ad6197a7b5c5df0e8a1fec3ec4f69860e0aec15e80130a76081a2ffc4f90a5117f62fe85390bfd3d9e0f1804d041d3d9640687288b9b01242e64f63816213da7b0c51108da14a27afc47f098d3516114821d1a893d76288845307c210ca79fc5131e7d3d6e1e084c69eb3172c3144f5786363d5635586a90a953d4e79781bf1ea3063401145cd8aee08422e5c5cd0b9613da7a7c7b70b3b200c3cf459b8b3a14ac2cd4f4d8f421fe43904f4b8e3e3d2640187b69e8f2e5c2ed8b989e8b0f6c1fc479987d210e2367c515098e1b3c27b47038e061e62255c4b109561b227a1c26105353d063508261064e0c6222cc51108b23cfe1d084369e7b0e84288845908653cee35086c29e7335246ab822d1abd3cde394880d0e2d3cd63648f338e5e1efc409431583060bfa189c31509ea0c4a798c5bd0bb93cbe0ac818b037d3cb62f285f10a953cae2f385f30a953ca60c781b89e4f1424264851e9e4b360c6c086311ab93c8e268851a9e43029c05584f69e3f14e401f82069e3b045c15f4f1b83be07b278cc0390185) (ReplayFast.packedGroup 6 0xa84576496b8a122c344b582a105e22bb682b8fc29017047c7fb471f8e3e1bb457e47798dda2c2a38fcaf30dd61ca4553871f05da2bc43bc84991606142434c8339210a128426486c9162a202c1508fe28ef314245768aef05421a6419c908506b612843bc86c90ef620523dec69f0d3a152a38fcaf30dd61ca45538b05160e423458d82a106be1dc43bb88030f7e1c7c3de8feb1e4e047c8484b078a122c34150835f0eee1efc3de8f270a422c2422685011fea2c1a582caf30a121bac3948aa7160a423458d9099161d2c162848b0d160a426615090570a35425e27284f50d851e163fc8784891b11f40928feb1e9a123284ad00f02c5424e82e8168a123406c58b508f85e225a2846c3390d324214845c4a11f8142263e08feb0e4f1dec3935087901a143440586c8a10b060c841c50920ce147a3aec7f50eb9420634c907f83060cf47eacfd50946128479a507d838241ee0aa851701c6042c0db807300fa062c7a850798382055428b80e508c206dc2798619086941de1ba83be817702ec011507588fa1232394c6ed0e5141c6091905f06bd41b67928770a0570e741de4b13839e3d82394c72915f9241681581671626047c80d4729920a2bcc3949071067641bc4b4472995fa1ca42648aa7120a2bcc8368ae309322bea79fc2a106b91ca64828af3154e41b43508ae3064a126457d90710a1e1bac57f851f0f721fe43c287bd0f7e1fb43da880d10161ca41508181067606940d38149095e12c406586cd0c02181c57c85131e7e41d426084370872138436185d50c9224042c9845d15e941d63758aff0d12163c83a4f3f8876113c79f50758a2619242ea86c309be140c2638af707422bd4839c375077141b683690718db62c0a836c1810a1e0cec7ef906ca0c704ac0cc4f7985ca418c17346ff82563de2006c00d0f661bfa837c181202f143c80b506d85da0d62835c14b02cd41a619d8358a0cf1edc832c8030e3e066a831c03f040539e60738f3c920b1bb473c47a58f7e1e923c8c80d0f2105ae150890482c705ac2518162a00314440e29000a0c313640cc505f82ce417680687729feb11fc7fa458b88fe162a3f4c7eb0fd139e636d8e78892b0e2424a501b88fe406a73ccb0315e641745284e3d823e05fc0cc4d5b9ab639e41108e3ca0bb0d1c57e8517154e417c178905d12d1417e286905f20c641844b45063831e145c7949019037d41860a484b92022047c092901b15f5417e28b905d8e8a0704480505b899a40aa24cc47f0a02126282cc1550a2e07040db817b02ee036482c4f3f9e7e2bd279cce7d04863ce282cc1310f51415e3de87bf0eee0d7a82ad03106b9116e22d8f3ea0a704940cc4d858a1e3612828c47f0931360619b814b06b236047dd504f9f7a1dc2826c1231efa412e38c8166a0930cf479ac50d1e693f062868fc0a08f047c0b25045827a04d4011504383063df2820c5010d8540fe1f084f6a05314243469028a07b1c943df88069e6b3cd40d2503b89c6139418b5039823e066281bc08902f51ea603e807300451d964018764896720343d484b2a06b1a0c342854aa0673f341ae50318ef61de2817c8110f2f1fac3cb502d89ae066a815c12502cd40a63648fcb0a3d409e28b834b1e51126609d8498a04b0b5c0b2451b899e113c28d50239e42008a810c461086d3df609181989a5b0604346833d033234b47be501f833234b440543438a2e0d0a80ec18b00450d0e1a18f28a037140424c501981c607727efc76f0eee20343df87290f7a3f7c0d24d3588fe34d280bcfc302961f040d287318ef61cc280acdf51c160b546e5501389f611a4294501189a23f0c0b3900f8f7240363fc871aa0171a0433e854aa01320347be48019006200435950078eee1efc3de851e9b0b36140d24d679ace202a802c517068e3ca27f6c50d1fd9400e28b9001868e1d127ebcfd70e513ffe35286a30a953ff624186a30cc9126e23f849a9ff71454353834b0db13fe623f84ff09313fde23f84989feb0e1424a4ff38a121dbc3da87ff06b6148431e86b29fe311fc24a4fef8f7e1ef27f6c4d11f9e147a7f5c18303311c6679287189aab06040a58d5503493cde79b81669fd3052c7dd4fe782b602661d284c6812f025c00780989fcb1ca47f1c80d1fc31dbc1ad4fdf8946147a7eec61d0c46152a7edc1251ef311f47bc4fd98d261ac27eac50d1fa93f5e40687b49efb14347be4fd58a3e1ed44068f7d8e52202c7be4fbf8a1a3efa7e9c18d01b206da7e8cf271f9f0d647e6c7bd0f7e1dda7e5c7b51f9320344054fc78f6a3c9a7e2c26d0a953e0619d8f809f87134428f4fc18d92202c406876f06b13efe6ae8f8b1002128440187b70a3d3ef640188009f77143c19b818903493ede40287a1091d3ece3db8f269f5f1e943df88070d613e961df879f8f3e3e5e40187829f1f1ac47a48f268f431fe43d04f8d88fa13242478f4f1e4d3e2e286868d1aba1b244008803101d3e0e3cf88030e313e06286868d1aba2004401872b101e3df60d284b10d913de624787a10ff21c840cc4f7583863dce0aa81769e933d24400472f8f7e1cba7b6cf4b03313c96401871e9b0b0d646c0c7291acf20343b74d5d8d1a1ac26aac1991a9f1ca4696c80d0e391d160aa8f288bff14442ff41ed805e07b22c5c4ff070a125a2c4c58b0b12131a298c58b0a61)) (q (ReplayFast.packedGroup 6 0x430a8b0c0f30871455e34689048f03455c57987811201455e57d89eb22ae25a28afcfeb22bb3d2c3fc515b824a1fe48acc7b71e4a25ba8abc12503022bf47b6cf6d0ff1455615a854a88ab115421a515386e213da8a8c66f1fb1453e2c78646a29b062419e86991fa9452e109824c8f8b1f143bf837ea293173c2a5514784da0c6287dc18921f527b62ed89ec8f03071c52846218f021cf230dc6210c36152a8a2c5690729450e095879e81d7063407581b6a283181c3468fc922061b2c0658335037944fe0c081a4a27b0eac26347fd8ffa0fea883cf650f22441c0d14f5d875203c47ae476985fe1da4404513b92de3d2c28f51399fde147a89bc0a5018144d635386d8a05b40b41fc50b79e4a3ef485b513389aa0fea898c807225f3fbc290512d80f2055c0bc512b87b61eaa894c67d0cc9449e01e8392a24b13140bb5123873a427285fc4c908920dd485f50c7a18e123a890c1bf223f03a40778022a23b1a8419286c29f3b1f0c7ce45bb8b761eaa88dc21300c14466043817ca22f021c0bd5115898605e2889c5ab0a9544462b68fa6a21f38446ec82231b9d4436262817aa2171e5c3dd510982aa05ea883c4af0839441621f909ca2073f243c8868d0c0e1b1c2568420a203014c127460d8f9e1f2430650ff86e60fe27d2c3751f4a41d287ec6010d8d43ee19e8728a1f300f41ca50f78cc63c72817c41b205e1b1a852c127214a43c287ac785077543ce2628688a1e3049c337848ea1df1e3439150ed8b6616ac1ca50eb803204fa04cc057013143a63de84f6a1cf1a343634f839f06058a872c4d50d8d438e26c86c8a1c309ac18c50df87160f4286ec18f037d10b62e5842d07d9436e1d08432a1b30e7420e47b18f621f4286bc037072543561f184f6a1a7039c21a50d181ce042a867c14b0302068a7a7cf4f0915433628f81810f6a3d940d150cb811616cc7e950c9a0ea431e2ce90c58f6e147a861c37520ea0fdc860c78d0f4542fe83a859d0f6e14723cfc3750f3e41d285ec41b0c821c0e38187ec95db0ee457683f6a177056401150b98d1a1b2285bd0610d6142d62d9909b07a5201640286b0a16719d4858c58f0d1142be1ed841ca15b155478d50ab82b20472006c00d0f8942a62b28394a14f18b420d50a59f060592851c5db0c814286021856d040d427e7b287b50a3942761ed841aa137130434450999fe23fdc09e8394a1231a241b9858f0771423e1fb84d50d6541c67f8902180820e52808c3e10865401e26b81989fcf181c20d467b8b660f5a29ac67b0a693f7e08f8ff89f2f00cc01b84969f1301542634f53871a3fc26b0c4e31fe1355608f849a9a8b00fc24d480d8baa1aca401c4410bb60fdc20d87fd8f221e223fdc6af1f2d1fde17790708f9b078c3e647f58a1240423f5c509200d1f8e2878d548fc314247ef47db8a2e3d4a3ebc513204107b62b081ec8f97145c7f341e183c235823dfc2271a89173611785cc8ef7078c7c441a78a1e069a105c1e104150ac60f282b084bb078c12e425983c6096212fc1e304bd096e0f1825a86ff0da41bf438186d20e021c1c369070507ae0ef81ea883b142c20e448f88fa123a245c47d0915124623e84908a43142429046c98a1a1b220d5c50f0355068e28781a28353143c0d446cb8a1a1b2a363c50d0d8d108628584208837142c20d441f8a16107a0f7c1df03dd07a60ef81e88ed31dec3b447af8f7e1eba392c7bf0e491e1e3df87868e131fd438447b18ffa1ec239ac7fd0e691ece3fe87da8f1b1fac3c647ad90061eb23c5c8030f151eae40687aa8ec720343b1476d8eda1f5a3cdc76d0f351e063b687808e271ecc389470b8f661c2a33dc7e30cf51c563f187148f871fec3e147c98ff61f82387c7fb0e1d19ee3fb867a8a6b1f2429a47c38f8614d23e2c7cb0a691ec63e2853489b71ec426d47af8f5e136a3d5c7ab09b51eb63d684daa0931a640c49048a11b15dc108c1e10421146e284851a834b143c0d2508589a21476284851c9feb13fc7fa501382aa06e2366c50d0d993ff628084949a871444809474783c61d1a3ccc5130f310e461b68390872f0db41cb46658906199208ec485023914a62888528892f11fc24b43ed86e20fb21c9c36d07250e561b683948867144c21943ab86de0eaa21ac513086910c62898430886f144c21b44398a2610e236cc5150db1002e0058d42837b145c0de41b78a2e06da794c5171e5106e628b81b88377145c0dd46838d063ff2797c5171e5d415e0a98174a04f03b40114fe3806e023a0dfc517037d3f4e1d0845d07a93f0e2ed83db07ed3c8e268850902d2403c791449588fe12527dbc5130742131a7cbc6c50dee2c6e2d68688962b0b5c16c8e56961f1d943954b0d82ee05ec09987a89617145c7e943c5878a131a482c66f12092c2628884fb08c614a2583c66f0dfd1e3e3df878e920b11f44824b058f4a201a576cf970f1525c624483b892df06040cc496b8ace16d2482c6b102563eda3cfc79f07711fe62848fc281b3036406f80228ef30554813451f8a12147a3a2c511038a1d121aac6db06a91ca6287814b03491c7e0928fea86ab2a9c579871f211e2bcc38f8aa70e521bac3bc896b16061a6419c86ed06a91c6e806816886ab2c644b782a106aa3f043b984b109421fe438d89048ef31de44b5c96b211e14248468b1b12e2) (ReplayFast.packedGroup 6 0x974627809b025f03dc90e40a19a060eb41c0837f08fa141c66285bf0e8e096c12e8005014602842bd82a70c6e0fec3c487ab05fa33fc625828d1965002638a82c5007a10442b48395075a04bc62e80088e2b0b140f48c3d03d500262b4803d08220e5461485bf07320b1428885170e661ce47bb871504ba000c0048c1f02760a8c15383510c6e075c63f8e1b078e30e2097c2c5075a317461485bf005204bc61b81e898bb155431a8571237207aa097c3ad058a00a40f4873b0e7a1c2c3b6812f0aaa310e31a85710b2d04be0978c29999e0f1c6658637054d04be1d6825d000a01b2004c03d08220e641ca8487001230a41e58cce8013144428b825d001204bc0af82a306a2075c63a4c3d8abe15542b080291a0610446938e1b1879307e60f83cb18b914b63a9874f0e6e3ddc0f481eb000614b42af855b1a5609dc12e8cd695a32b44674828f052632b41078c4695a316fc3a3825d188e0014146857b19592b0e026857a94932afc524833b158523ee026821091f323dc7c388fb11f23294325828106520cb432885150a221bda325c57d0a2614542e1864b0c5123e66218ad10c02144c28b829b052e029402c88f901e92b4628a851719320c8c1a7457b8af6084247dc8fb11ee2b4462f48fb91ee144428b88fb211a310e1948c9891f723dc7c3815f194232346478ca30b7a18ec15387530e9e1c247bb825d0006001404f806b11f6310a90cc5bf24352b46288851715a2075464fc10304a92b56315920895a717a42a54ad19942144c25d85110a2e317c0ea80bd020e040c64f83d518460edc56a8ad3087e2b42651c8f7194609fc64c508d83b2317a7c3c8f704ea326247ec04d211923ee07b8c2291f303e462f48f784e63e1a2f7c5130a2223e447d88f7088e17bc47e4f8784f2337c90c81f11f0e488428988f31566041c05e80f9156210fc627522183e2144455b5189899214727c3d221243246240818f86a447144428b81d89f0f09e413e85110a2e3e1c0ec5189a43248848c4827904fa3e1e1a8809f1f0e16f468851898a22145c0ec827904fa07c40fe85110a2e041c05e81d7097612fc0bc813b23120f446888c331a12340c1d983f515a1488613c8cc4958f2b24563843f1589487e3848752a43b013c07a48f78a26144447d88f9087e23da90dc09f1f0f3e1c151521984f231d267cc5150a2218ac37b4ce599ca33e466d8235192d485e1698e6c99cb485c6728239191d485e118823f194148560148f1aa42716fc1538f879f0e0972908c04d0aee483e1538f9104214836295852f0bbd466e1a2919aa417073c6a151df873a110c20e519b838e466a600c1cd06c92fd601880f723bd2fc65fa8bf1088630025f6c44d17d92fbe220844517dd2fb6223844f17d92fd621f844917e948262e185f8a40f01440b791eea40b14047f850e98a0643a2901c3cb0aca00dc1cb5201899e110c28e51ff822a02b401151fd899e14728fdc49f095e14747eb81a4a3f3111c30388130d8e1284256851d2216106a409c81110261e5c7f7841b093e14728fbcfcf0a3d47d6267844f230547ce2d586889c3b1a240bc8e1b806e15941e583949bdb38746f6863b1c354766139803b018d3b263f487ba9a9347643dd4d3b8a02140c7d34d399a7608d411482411a7134ee69d823b0446352269dcec91a7547c61d6837ea3df00cc04a51ed85d647ae08b82c2a3d3004400e8140916f088c1148e3a915b15ac10148a5916e229422288aca3cf070c0dc504b8992427a37fc1830dfd3b261178e1e9b6b45748214db189a2412a6d3cdb11b6a395416b8da69b6b0b541698db49b633b246d882d91c8908062b58200a3cb00e40a251e3889a14728f0c03d23bf029406151dd8152030a103c261040d476e01f8043092d47663f48644a3af098418991cd23a146168c287b6a3ab20443cb8fe6a39f3fc48e78ff6a3a7063c0ea51d19fee3fc408b91cf808204fa8e6c4e309ca0c628e5c2610501472623785b107a9471e79791c5037e1f6c27983a908654716261815b0866470e1f48022a38310dc21a84c309e606fa8dfc039007a125a06cd1b301b143de18c90f7062546f6109829481b303647a8d1b3037a06ec0ad8f50a377036c070802280ff01fc03a8022a30300ec8c051b98b2e1db439e5199838e46628dbc18f037546d658782fea367062c0ac81b8a36319bc7c651af8c420dfa855c18b215546b60ac8342a357052c3fa51a98b2e01b43eac70b0fa9412e091904b2085469e2138476a34b00c406151a3887e46861ed841ea33f0984189519d83220afa861c663057d42ee0ad90ba9fcf112c1ed839d1fcd429e22583db214e430a8cdc0e3037546661a2919781c606f28cac345037945f6190917ca327060439451918bb61a4c359518f8bb61aca3d7c7af100d3ebe7d7848ea31b1a9436c518b8226057279bc14b1e6e1ca28c4c0411f4d3f2e3668fcb0a39461e1e184c68aff16042bf84c6a30b1e2c1fd5183a2e214728c0c56b04fa081a8bfc37520e92c165828d5c84b3027c12c517d868245ee1308318a2f309a42a54f879f0e1d428bbc1230fe945d60c1819aa2e7403482d5171a10e1ed22f6c7250ecd051e28185ed0829050e0a38013028545be09287f4a2db442c210516b8b5a0f3a8b4d1591e4d459e7de872a8f032bcc37a8780a2cb1eac38e51638996))) (q (q (ReplayFast.packedGroup 6 0x2a9c2bd836505d6184c126803904aa160c28984e909ce1454060913701520c6414d86510c52151432548a586320b0a327c33d15e1192e8f582e48c2705cc61645c9949223dc4198ce48af7080c0048af2873300f42b483988a9b01d48a544bd8c2a184c2a5430d85be0c5a12dc4bf222d080e5678c7506a2144428b81d90012096c0818aa711ee080c623425b988e096c567835109ce137462986570d85096e567857b0a9a0d4427384bd04b647cc34485a30b66192c6898c7f020e03e46258d09114a193c18685c90cca152a327c351159e12f434485b304b6192c6898c7f01f2312c0838d09114a040c10d854d09d2139c18d82b30c9e0a6412382eb0072008c04d8cdf198a18dc90948a58a26144420c88a5115e113c4514acf959e002425e86890406318c5534c298ba6152a567c3510a9a0c9425e8c530d1122b6026920e8c9f12ec25f911a8a9b0d4428a8517069e15322dfc03b115915365678351058a16fc614815f19120b8409d8c4f1936193c61b854d18f2040c07c8c35189a00a461d454d8a9a15842af855b1a3634ac01e8398986f30dc6704c2986a2144428b81d71851080e2b3803b040530a62df83510a2a145c6144c898a2212fc28b8c25984a05da641c10303b1193e1a8864e8af715ec67f4acf86a22b3c67f4749808e01ac384874898ff0d449114c3b987607ba631ca49106623da42ec85d0f5131660c4872898a714542888c518b5e1bda61ec5671879313e28b851506a20d3a61ec24b1879311e25e8688987b00d41014833849220ca61dc0470e761c2c0354c3989d2139c8bd456f84ca098c5e2856f043130ce14a85870c5130b6288851702060752615c5870431308e1ed868d23f123de47b8c23191e08dc6154c23847a08c461148f799b6325c1198c2c801323dc004821b19be33d411f823d044a34346198833196530de67b8231193530a61a78c78984b076460fc10302f12f162a1821700452b662c1821895a3014c027829891ef0ca419188f7159f16fc28a85171587298c5b58a4f867a2d2a47bc3230652145428b834f11ed29265248cdb191e087c6564a49949232241188cae9493089410e8c9691f33eb415848f791ee09e464d48f78012086c6708235043a08cc68c8cb5186a20ce2c1877f80a608623aec75d195a30ac1108c8e8ebb1d7410e822718451d76612823319111cfe023806a8e7320cc3d488d08e2b137416f8ff68cb30eb4239457b8af6337a327d22318f117be2678bc48b7f145c2df85cd86760ce453045bf8a2a145c5ad833714e515be00d854a8a5b1a347ea44138a2a145c52485150a2e104c5258477867a2b3a209c5150a2e0cdc19c8a4e870319843ae82b0841b0cdc55640a18d2641fa004c8f900120ca4196820d04fe09d416284130e6a1d440508380882707ac2af85be870330ac6738cbd025e156c2de8c4703d630dc10842fd8e6a1d441534211813e0972106c211058a23e401481e90e663ddc7d0800904fe09d46738cbd15a233842de82c5005207a439d870b0e663ddc12e8005041a336416e8c5919b605840354211858a23e401481e90e6a1d44004832d0652028667c82a6801323dc47c8cdf00120284162802903d21ccc7d087350ea2084413b82fc84b7139c28a851109ba096a17ec4e70a2a144426e82a3054e0d44315825b8d861bda108c06303be0a0412d8d130c96094410885c30c96144c28a8511054e18ac314856f0702173431f8cb7081a318c08384768423192c031851309761444153862b042202f407c80fb07aa31f45f68bef15b108462f785170a26029407a80450b86145428886290ade084465b840d234d096e12d8d128143002466f88f911ee0b140508281041e344a097c5130a2e04ba107c20f0c963432107cc330aaa07ac39a87510a26145c12d82fd041e04be052812e85fb144c288840d0c9e041423b420f8aaa07ac39a8751054e18fc6658c4f041e32da12dc5c30a2614542c382fd0c51028613b800919be23e4162825b0e6a1d44050425b83d6156c68840a18142096c1524381997223ec628425b8c56144c28a8d111a2618ec2e786290afa3432050c57b1a260a2467f400999be23e416285130a2e14b40048277015202841c0825b01ea013c619425b858a23e466f852d001209dc050838104b60a94209857b0cb1096e318825b18751966659828319fd0e061c082a70c6230ea2dfc55b1a55104e6888c4b0ab62b0c20981ea870304141c0425b8a26144431586310c6a096c23c83cd1a4915ee1a98cf4814309dc162852d01420e06153825b8c6e18c469040a1858a00a40f4873d0fbe1cec38580a904ee14b405083ad04b60e0407d82a700da18c40238c528703144c28882fd08ed096e01485130a2e02f4153806d0c62011402380f518a5028628985110a2e0e041f780bd08f218ac152835103b2320c2dc873e80130b1447c8cdf0a5a23dc14087150e661cec7d08f770efe1c2c0048d030ac200bc050825b0af60ecc684840d070115ee1bf83ef07020a9c0368637000a332c283c5bf04b90e06289851108e60bf631582a684b7018c28984bb0a220eb41e883d3081a196423b810701f601b40238c408143340c01785610baa14b405082a70c6e096c20680bd0a26145c6658c390b7e1d1c12e8c4f0136487212dc5130a22145c315863708e6332c61c85bf0e8e) (ReplayFast.packedGroup 6 0x283a662c33b19893b267648646a5071f841ac528183023612094c129001949fe1a98de4a4fb3d947dd527b8116042a93cc2a10c8d33661d08cd8a4ef49bc7fc525ba4b640da93ac29b24e7016410c52718ad23fc2937c11f12dd49b601c8140a4d70dd42258e0ca4d3176c5af526782c20ef2932c1f124c70984191828097cf13042d88be6a4c340f4359501188ae404292fc46f07a943fe1ed90fea4bb45748ba525b898633da6bfc05b1afd49664038fef0a35013e0278022a4af052c4c65255947a28a41ba8a309a130644684506d833241b41ad5253810604dc0be525186462c02893c409224d1fbe23485fe8f871f0c3f7524f855e0bfa926c0731a2548ce0c48c36a1df0d24088c3232465043e087811121dd1ade35b87b6a497176c57f52498692491e191919ea48b48a41fb4fe59fca0692891c43d224543be8da8fba87f343bc1fc524388a614a2920c46d0bfd43d687a87b8a47f0f8c13685d2a22711a48894425884a131a91ec33716b148ee0a581a2a47313541fb5237a07a066a91ac2a106bd48ce13091cca15f10fc857522d866e2c72599c337166517462e884f69ec73dfc91683948ba31a9c7b183190ba20fb26dec3371b7948c63f38648a45f07f4140475b86de1d6a35bcfbd0d6d48b62b48280a457186432f522986e6313a913c45f0bfd48960938862a4471a343498bae90870f6c421522186762e6a90ec3591b0a1dc426c8800a433110484e5217875201825f3c08b07a92ef61ed87910f56129484e4ba997ce2ea419d8bbc97cf0cdc19e8be68ed31da47ec52138b12086289bc537226d311e2a4854706e2311a908c4390caa10ca907c08d04a544467e486cca1a3010c888430588ba43420f1c1e303ca0c128fcc1f105d547b68f682e4a3d714e429d86aca3cf045c16051d9874a3d7a8e1cb55067a2e6a8dcc0e104260a628c6c2af060542a61e390a8a30315a42e385f8a2d715ac10251378a7e17e288dc21304a1444e22f83eca203013c04750f184fa17f286dc03d1f4d429e29d85450bf1429621f851ca11b099c18c507f8876326282bc3a90871412e1308296a09303c40114091812209527edcf491fb13ebe2f1854a812344040484f2380c63c8a3d8c6910f613eb621f8bd89f4b222c0114f4f88920dd47a7851c9f2f10d421c83a108f53e3e904918d0bf13e1e27b85cb1f0d3d8e28a86a71ec60c627c3c62707d924be224892e9f0307e41754f139f2e05d2788c14b2091331619b8b5a8b9b17346628a809b7b46446d7d04f06b534e66ff85271dd105ae0b58aa69a570a845534d1b9a3637d2693c33b1b0a13647e04d258bb61ada690c5271d55346e2938ed89a330dbc24084c69a2702cc05c80229a1b04cc82b4d09856604760a9811c9a072f1410c4cff82ae018267cc65723020952662c337198933de1ea83d119eb15947d34937889a110449b4ce98eca0bfa421c47d0f591c0e421802280e320e4011406f8e06191a000c06f000201c22ecc44b0bb20ddc1fb479981da1e62673c8530045339619b890e99c30d1c8db4cdf81ce117486d4cdb8672283a66cc0e70c4e10da66bc607199f11043224ccb88be14a2662c33914e5317611a8c5c997b08a49084cb9899a429265bc4cb1f491e7e265879e996b19bc7c74bf197da2fc25f7c44717dd32ce16b9216995f06047c04c758a2a31d2656c15523cd329605491d883db133487841df83be07b21a1c1550685328e15a8682994304ac8b44c9b8d1a0cec7ea4c3785fe1d9c3b2872f101e30da64cc437086a0ea48e14c8f8a36113c3dd87e90c910d0e0e18342991b110c1ce841a885b3d9428786931f76062425487aa815f13dc057842c90070f6c4014c89960e13644824c85831e06da63fc1c102aa05ec58587a898f30f6c8ef4c7589020dbc33f84c698d71a648fc4c6781ce10e2432c34106c92186430886498c7021c2da48638cde3eba430c8610bb6218a627c4f91fe131361b8836f08be039c2194c4b86da0dc427d84690829311e35684f6988305bc2634c3b9e223ae43188f129213369c6de82c71b5d1efe69c89090f7e38a41198d50986f0624616c33d0d9222ae25881a4828f11ac0a348a38876241c0a388a1914210fc22488a2914322ac22188a0828f0db41b88146959f10fc1ed9185231129261b6836f01120f42484cd391abe39041108e7c920f0db41b7916a9207419c8c448e5a10a3d2c821479da0960692327c1f104a9192e0f882e481bb03741f484328c270e742698375024a41d43cf879d0f22429a2e4c4f9092d0d862d19112862f13347ed425b84b600242bd8365039a240212dc57b06ca30b40608203001213a427387810e2a0c5c288825b0c9e25a43258afc84b71454581420f811a16cc12a40c18012172455385150a22145c3098335149203041b0825b1212083c48143618c260d842bd420f91a6239448381810a5904be2908fd7034d030627384dd0d8615ec3098361149200242e48aa704b612fc0bb8039018202a40bd812f00c6080c1628c5f18d6083c5674c2d801230b261ac4d71fa92b3e6358c4118ce48646424a498012184c19a8969159e2924616c51714a12b3e2888afc94930024325d06f13d5184e00485c9154e15ec101836505d6184c12a824d0426192c0e68781007213742d585b31fe20e541b688af816a4112325c0090b92)) (q (ReplayFast.packedGroup 6 0x44fa832ca6f27164192358c4d507721224358538b94164e260c09133a0ce3c9a832cb670cfe29bc5c89133141606049c490650e554e265058181227e128c84151339416060419a9371226a189c5c48ff916fe10fc2909067141541fe0438178986b038c48e4acf9e4e1ed496786010f6e1e2c4458acf186a41fc5c44c3587f644cc61a538781c633829c2c4a30a3d4e0e0c49016870f0e1c04083d09ecf063c353834b063107867d08f771ece14bc0f053818ac617e29bfc34d01e61b6427884f50872130c0df4f8585963e12628cc510d114df682b8f1d0cc613da9bdc153026205da7c1c2f1024a01a47c15095a12a147a9bccf711fe14dde12a825303ee084c8704fcf9f9e1fe2053c0a701853b461638ed08583120c160537587ee18b41dc537382aa06da9b8c33716ad4dbe0ab8f88a047054c8114f878a2a1b447c3536d867606043468fc126d712c46c24ec5831a06da712c2370456389258acb151b6d391e76282cb05aa391a762ce57059e3b1258acb151dc14da637d908ca4fb06045839063094649f438e477983821de29b3c5030bee44729b2c54b1eaa4cf615a91289f0b0bd47c2933ca6c71e447e4909d26c312b4363524389f6490a9afc44d0a413d267a4851c986f1a640c4833d186d3db60918f6ca6bb1a4c18a5359831e4d623f5c7eb06b544e625091388f870bbc3e186728ebf203c36441ff823e0abc174410f8d260cdc0c48caf1a5a30dc616810f05a24cf433087ff0ebe4aac0ff85570ce54d6e86a854aa6b30d1c7a052b988a64ae29abc2ed24691da63498768a6ab107c3da53538ede1fac3f08fc921c71284871535182ae01ec0bd534f87b6060428787ab0e3a066a7f0c33b259e3f829a6c4b902f143d6267839d21e94d2e05b80bf00454d2621f851d22561ed280cc1b9203206fa3e2c3690f8949fe6ff927f1be930a6240848309d613b461453479b3a382c16b8df4a68b15941cb42118b7a08421c8c3c707211dee7bb877a85f737fc17d8ddea68714fc2da50db8aca436a9a0c583267f14c410c805d098d3b361a092469cdb372c6f2821d1bad36ce6d98dab1cda0b447234db39d9a36cc1678dc09d9b0b641668ecca67b198415841ef8abe0b6401681eea677027c3a380d326731c4c3a55337843e07ba99ad1e117ea0f42999c0f323814cc619d87e2a65f05540bd8c7f01fe4cb60c581b6a657176c3468fe710021e4a7c1cf8322fd332e22f8ccaa653055c0e080df036d4c9e04484ff070a162c23291bf07a204cc05a875aa64b0f9c21c5323822a065297ec34125f94c8629882190b060f4a37fc4c90cde1bfa98fc96f263b3c9498dc7b70a414c667cd82050ace0f4a097c181025d4c5e1ed843f0bb646168c28520a60307247b04dd1a602374298ac8071fde4622989c0352623159c102530f890a11fc0a2519582aa070c8ca4f1382723c4a8ccc15523314c368228d348ba30d2c0c786a70a2a1742186c24f05c20c32985cecd1cda0b1c7704c7d98f631f427b52d18d1a0cec0c08fe506b612c4968441f8f223f2420f4f3386761a343658f330e514c267929304a60f1c74982cfeb2607047c69a4e5d9c7239741148e229ba337146e4823f1ba136a66d482d11cc54c069808df9846a08c46fc53019bd208e46f145898b1244f297fc1230fc54bf61908364a5f744bc3f6512b8a1644aa97cc115027d4bde07181bf25eb3cbc872c15b1a25107e210841f095a4392979c7b725e33c948ba4ccb81ca332c0e484e109ca10cc977c4c3036d4aee30c92baa5db05540e281bca0b341640c58c7ea5d712847c552e986760bbc1ac52e7824a1f8a0d4c33b03510f8607883e0a5cb16a42d08ffe83533f247b281a8a5c72ebc3038baa98b3427c62c52e185de36022e6ccc50b99332e0e48ccaa3031324247448b8992122a5f3c46f17cd100e2019180a2ff132c8bf485d810e21728e2c1592389450e26591428c27110430943e387c6174a7edcfdb0a3d30b60c48fc91eca1a6461652df8676181c96752dd86762e5296dc62725a9402619d90088353069c0d484d909554b663128438a5af180496ac34922694b4e2238520a5a3421c3b752cf9eca3f2436586cd09b222aa966c6012575323e2c98c8e90c7132443152cb8f6a14827ebcfd70a414b2635486ab06c23d543408688a5571a343595025a04a05a282bc48509060afa5ecc627257519c63e1867087c30f8482b4bc7a5562f645e352ab889e4aaa963c36104a94b160a581a899b3117466c40cd819a182c00652c395b20a72960c65105314afe3ab82a6a2a712048a95111a2221ed2494c925089e24a295ec07b02f14aee073845725730f8421a52b78bee1b0a95ac6932567147c958cf490d6533fe1098cfe88ab0f8422a503f8a2640fa957c38f092d4ab61d3858ca09303b482450f5888643d49004bd9889e2f62955c4471785408e25c815720454aa61d384c69f5b11347d650e18df64384011417582a604c40ba52a785ae0662952c125091d4a8e092896ea5430cb48fc51d1a3a21a0a94fc125217d4a76227844d17812f662218bd8a53715a47d352999f824a1e9438358a52f0c9c8cf52958fc20d6a7c8c2a71f22082a949c11f1fd54a461ce91fd0f6a1e44882528f866e0cec50c4d0982623422946c33b141d4a2e1308294a51340e47fb52878ee23c948305285a29a) (ReplayFast.packedGroup 6 0x2c6025898b141602c45c88125099a0dec81e8b96829b011c0a6816486f722240588b9106f613ec5bf875f0dca2e7c025898b1416049448e933114de332c5c483db110e4d9a3afc52506f7247437a8b670ebe07241bd475f94162474025898b01622e440928f610a52350c5b9843b16fe45fc1ba87a30f4e1e34393902c816302c448e875f03a207245b3837b94de2b3c1bd8a0a8ebf02c45ce86f50dca2d9c5cf891d1a862dfc2ff845f17120f6c346850d1416012c4c5875f094e222c5ab938714de060419d84db0e621ca2445c1830f564c1a3afc68d09f22474025898b1416222c1348a6f270e037c5ab833526121d7a134c14b03020cec79a40dfa37e0362058cb9d172e037c05841bb838e0d9206fc04b1316134428f87b71e4a13fc5bf84e503762ae45cf86e716ce2cac5378aff0cfe1a241a684e31416247444586d90afa037c8ba8b5681bf328c2728323239a09a4133854b01be159424d4b2b8096262c505906f066a40249b84ab98096262c50584d10a3e1edc7de84e515722d9c5958a6f20de420419a8b572013044457f4b2ba336247255cc04b1316282c955925d0d2e492c5ab8a6f068e04420ddc04b1316282c268851f0f6e3c9448e8b2b024636d44b78b5714de0d1c07181bf037605240e38ab922ed02c6025898b14162e5c268851f0f6e3c940588b5710163faa058c04b1316282c5cb84d10a3e1edc79280b114de1d169378ff68163012c5cb847f123a222c28b818f068e02c427b86a70e8a3fdc7f880e300823cbc09f47459fee04f406c81c70ded02c61a3818f123a222c27890091fee037c00b80b10e8a0b7418e50098096262c8048a0aa2d3048c0cf50099656048c804804b0ff2262a06fc13d208a42ec06f81bea2cb063c27b506589ea406282ec4d1207b147c804c7b720073c940cf48058f421364402416386be41740b14f8b83063f7c0cc4c7786520d9261ac67f1a5d2b3e3728b9e95730bbc5b348898dea2d9a443c50d08fa060c38f869922c91d1627084f11fee0c640589044877b41147fb43438a0213da025d06506860d441de804b0ded1a5e0c08c9a8097012c0e7891c8097012c34b8b90809741945cf83bd173a1a341a18a0b00962cac482866f094232bc7c58a6f066a0ce43a28b568d2f0d0c8328b9f077a2e74505804b16561a5c5ab888726da400c537488789f2012c595834305da2ae448e8c4f1a6a482c7b0808700820e5488691f28d2f0ce498393090ec61dc49ae835905920b2c7f5903d1ab90ef648e8a0b0686012c5959065173e1bb45cb83bd038229bc19d818119422e4480d811f271516469c281a4877b282c1a186ed172e41945cf804b16560ef4537833b26a632841ac8b9105da406c55c811f010e25bc0bd871d02923d9489f43bd94160d0c3768b9720ca2e7c9c38b5703060ce434c938f023e06640d4c71d1e4a3f243db86c90942147a025c91d111641641a19065173e012c5cb8acf123a117c5c4920b16fe073c50581a916ae1a6419c835114de0d3c63b934e87771bb45cb41a994160d0c0d48a6f00962e5c8328b9f06f71bb49c98b9c8353012c8008b96809741945cf8acf08760d0c29087b50096032c0d48c3514dd012e505834320ca2e7c48e837b16ae4e74537833b0302012c64d8b9c86f741945cf8acf087614843da888b185a4e52025c499172224748328b9f0686282c567843b0a421ed47b28d09273a29bc0c091fb035206940258149029e0dec0849169023e05e21bdd065173e282c0c08343159e10ec29087b520121a5434b84c90f721e14444888b110e05ec81b817700c6021c3d48b73023e2ae404d83bb077a3e342ae837b0b2200329cec155038232129cdc32d05cd4e660aa834721b92b3e567891ca72f18043654acf91162b3c9cad05914dd4d9e9c38b56959f282c1a19395172e41945cf81812102326c5ab8b9d159e4d9c57f4acf96fe282c0c08343272a2e5c8328b9f19362e7424c8b911e4e2bfc19d87b5259e18040d4908116ae34247ea868b272e44742ea834320ca2e7c19d8a0b0302326c5ce849917223c9c3da8f65227e05240d480cb21022d5c6848acf00fa04dc0bc539781960c9444584e109ca1af413091cb0532174c18d8d1303fa085c8aa5395868641945cf8a0b111624740e7852909fa2e7482c8a6f2727060419d819b0e3a3d947e4913f096242e2843c71d0cea421a1a1cb6703461bd45cb41a383462d9c9cb8f25123a07349c99065173e4e545ab834314de2bfc19083650dde0cd42968b9ca72f24740e687b70a3e1484267843b16e602240855395a0ca2e7c5058feb2102047c7ba8a6ea727282c0c0818314de0d0c5ab41a396ce068c48e52618baa49820d1d39501964e4c2908a0b030207343da87b71eca3c940d1814924de05da9cac43b272a2dcc22180e717114e560e6888b011240dc0be84c302a60f4402091baa727038c53753918afe16d29c7c15503822c2c445938f0f52062c61a81b6a71f07040be5065a71e2d5c832877912394e3e50586e5172e41940aa867f25e6147c2908f27099e2e445b9847f1f6e2e2421f93911239419683286e5172d4196373867f141629bc0c08b6720ca047c9c7833526e244d43138b89123a066479287b71e4e14849008b91087e2dcc9c8d32716fd4e3e08f8a0b271b06049c5c1990e3a3c947b287b7270a)))) (q (q (q (ReplayFast.packedGroup 6 0x1ee43c287b70f16133c1ce83db06ea4dd4948481f8d26215a3d7c6930a160f6c3d747ef83921fba40bd2fb0c8d1b76377888c88cf13247a7404b8dba119c43e8817009620c440f88bf1096060c41290850f6e3c940cc836d023e049424d88b4904b110c22388a90d5a2302025c6e700950b361668da705960b3c6d4404b8dba012c4128467113e20f43fc87b71e4a0db47f5811f024a126c44e48178096205c43b48218f6a429240bc817105a20ac362887d0a8e150c3798629103a0be400a85470042007c00d88210fe2071c038837b01c6111c14d88e504de31dc4354821802a008400f801b104120b64158467110a0cf49c1482b8dba208a414ce47261520861a28ce68dbb012c43b86dd1041209e84f913e90431bcc1bd46dd902e1b743da92d310f91b7623386dd1109205e23388848dbb21f40258877088e1b747e483670c0e0cf420f80cb002a008400f801b232a339a36ec04b10ee1b9c44944a9868a32b2233c04b0dea21da0cacd4310f5043e0e48d428097012c08786ed1119012e087804b0fe221f417c8021003e065437286930d5e14440c482f90a161204623889309f612a41ed887a821f119c442404b88ce043c36e8817110a1bc4025481790561bc441646dd88ce043c43e850b0dba20ac8a988211052060c23e88170392350c3768827105e0f6c34987ae8dbb119c43e86dd110921160e093a68dbb228c3768893111a4d3c43d920b1039119e42680150042007c00d846719cd19ce19c836688cf21f442688a70ce60db48a6889318ea05247dd8f650f6a3c9c4228521240a1b7423346738d2619cc3f8833703123f5444947f1802a008400f801b19cd19ce63a8149002a008400f801b19ce1a4c19b81891b0a3eec3958f650eca3ef43da8ff305fe0c043598fd91e4e148433082cb0b7a155c21f86730fe2177a453c10f10452136087884d1146208a42bc43f22564b2a426c10f114e208c349851702aa346442688570f69213628b81551a321a4c793884d0e3a215e7e48856909b48941b6884d1fd5229e459888c908b21f490088a70a4210ec2238845149224f2459c10f1046145c0aa8d190cea0db4902889310fe1a6419c91711e4d228e0aa8c74908b21f4221843b1146241c453410fa626043c43e44a986722d5c25487ac8d5b11bc4834467888e22ca1b3c6990c0e1b2a087c15f06ce068419b8fe90e6220549128acf20de043c42a860b0d32144442b815c821f2b3c422810f22a622d21b3d22508ce060c1b386ad0c1622c683387f890ab0db445a92051185182e1b688b086cf0d9c44986990a161c7c38e847d03061eac1ee8f250ee21c843d08fc90ec6133419c86cb03c61b241ac860b0cee19c6177867088cf119c356836d22be21366aa887e8d5b454c43f4467802a008400f801b00e200540af8021090e05043498e6308fa152417c85470d5e1ab428581830e3e049438e8f250e4e3f243d587b710120f6c3fc86b30baa21348af869310ae145c35782f906da0dc4240887b112613ec20a83390d96311c233860110a9215e33a889306721b2242acb07035a0dec44986071b452136426885510ae080c27d8f36916322f490288b0908b062419b90171fd21cac792836d108a1c7c7f58d5511614c4e98986e5244a04948af5313a62621fa91ac2f124694c4e1b6849b0dca047c8afc0150042007c00d888522be01c2912c0150042007c00d8070a2a70db462749098d422422731c4cd2449242628b818f22a50b366d3890905920b347314b078a223462308c24b2625183e2658b0689cf13b427384c68a5f183c2978610a3b7476c98840c5820e03127d7c5eb1f5d200e1ce837510054c5698a9150a75704ec0bb51818cde46029d4c51f094242e29d3c155222d4e96281903ea747181c9b14a0b888e181c50553a183924e1a9cfc6ed16014e7619d8b02a2870e748a15395843e3a829c7c69924654e2e24481988ce34a94445855d8aba19c2940c2ef25014e1609d849a9f8f2d9c7e3537182763fe29b3c155038240129aac51f09463eea9a7c4410bb61a34955860724df4d8c3ff47af8f5e4642925c15501c606da888d1410ffd13f627e8af49ec302bc89a44fd89fa3d8448044fd877613f45808b09018a2c2457b85230c562c2427e85fd09c2176c70984411cf22be21ddc6f1077540b6177812720d53dc67b890d702f916267d185889d13060418b4d4f830225bc6a781a4961f2c3c9ae4e7f9d12388c1678e7e9d07138c2e94e279c4e3a7c741821d1cb5389e8168e3f044a389a816c21f046239ea38cc71902c934fe6ab8d4b043a34fa78cc0a51e31057600d802102ba3462804ce85046a39d26a6ce251a993dc602083929e6f007c010819522a532de0348125196d3cd60c0814b20992e7e0c08f36973b10248544b978aca43e25c8c67d057d2e26177917696ff060494a4b739ee2126a5b3c33b259d12a625484a71e692d5e407872b0d3212ac7dd4b2b867247da310c62103bd2bfe0ee81d902aa4372567c125066e1f8a55cd0bb098d29be34c86ca94174d548c4498b83023f941ad84b10ede1dc47e48f2520c21b2248ec26101f20a6a445c12520e90dee1bd811f0162282c025898b024a406c5c843bb8dda02c21bdc0b106f60eea444c1490f4f0cd480c47a3867641ba3afd1110ff10dee025898b20ba282a04ec09d20a5) (ReplayFast.packedGroup 6 0x966608cc318ca32ec0f7874118ae00b40818025195600c40298231197e11fc0f4873d0e6a1db43a88481018a33341249203154e024c663827f079a00bc66883f51991031611880c519921cee31f82a6818b0314668863b0b3512063a08c57005a32fc11881e90e7a1db43ef80251956014c0188103009e0eb40498249199a15546a58cc707623324062897719a20fbc67341ef997611fc61381ef199a12041d683b5076e331c8938cc8890300a465f823103d21cec38580251956317439f8cd3052231120f7cc27005208c465f80251956120424281e90e761c2c0f7873f188a016405280230072315c0b080008e7f011c03641ef984e00a465f823103d21cf43ef873b0e160094655847f075a07bc62b8cb3007233540af9345198e0ecc66480c519a2232466982910e7d2326083855f0c6216e42ef83ef018602944bb41ef984e00a465f823103d21cec38581ef0972047c0b081791a7e232466340c584fe103406248c987663324083848108fe121403589191192011c1ba8329188a233c0e98d51817e447a6a5c03708fe435c1cb83ef0ad23344673c63b241a16520f7c1ef184e0094655883319fd25de27584b50a4e11d4908847a83df339c62b8cbf08fe12e4031823702c205e44bb8cd503de122439d8cc70e1633fc69fc47f007a4d141d6800099ff12dc344473f8e7e3112673c039261d1d0623f84850066339a012c0250abe3352012cd3f0e821cd465f9337004a00a40168c2718ae33fc6324cbf858a0b1c82b8cbe9a7f087c105804d00923114613804f8062120424280a5009d33fe23f848519cf05cc0a04cb388fe12149364cad9efe3fc2626c2d51da1312e58a8307059910ae28984b5085613da623c4eb08612ef61ae8d670d952c5658a8cb31b560b546e04b2b875a4512583c11702812bfe958851c949f37346e283531b91077e19d9352805f00bc0ef46ad89921ab2445c07919fd1786266888a8ac3156c2f043838ac20e0a524c4cd254924f6626804a8b7f09f42df460989fe3d4a066c60901991fee37987fa9273142c5de49098902311a483c08b2391241619d8a4e870700bc1c14817888e205a47dc1892529077e2b091af03bd230e01e841107aa451245fc55b1e35228611382251a7d08e627f92ae845b08b411c8f39047e08f46a84239845a352c73a82411d0908b61168239044e08a46b44239845a355c1178ea0845b0894116822b1abd088e11c82231cba08941168e40847322848048231047239f2450ce231c3e08fc7144223843a088c9ca48998a2e13dc25c81b8912f10fc49c48959bda225431886351c3122566f5862d1bd114ae78d852b11f502c636d8b930dca2e3c3738b63112a2d4c48c877914d602c45034895940e21ee92e887b123121f6313937e90f7261c43e8b950306419c290887b10c121f643f8699067242045359059108a2c9c55a82ed21162caa43dc447089a24645c28bd916f52186371837a81632bec34b8b950d5e0d2443091350dc6189c0588b85262e246405e8b7a90c31a5c33f8b9490af13041ea41c383864422415c4c912091fc60a2802302ae2c323afc1f104991ab609290c68a8f055441541478a022422025c04b0fe2051c2a38876828f1bd40a34547828e21f400a8021003e006c3788fa50d5a224c376888d0676181c34686cb101e3ef4955934f0baa2074625887a834f06040d341958dba0d7a025c04b1039051e0a388848097051c025887d0a8e065442b875f0dda1bc49c38897269e22623afc8570096051c3af4857828e215a0cac19510af07244424195832a1d7e9c388948dbb45cc3b945478a8e1ab60a386e51109151e0a3804b117e4e8444d4147828e1ab436e85470dc6224a2a3c87b0a8e063c43e843f07b6224c36d885710c2461236ec04b10e2051c40e86ad10f621f44619367068e038c41188a10dba1d7a461c335087e0db49b380e3104620e484287b71e4a228440984d90d1a414c446920510fd228630088c28dbb10fc25084ad0a3a442c84e46ad828e21ec356837b0dba21f436d931711191b761bd887d0fe21b7421f85210f6a21dc96f889290f302240bc46dd912621f461186dc8d5b0054010801f0036339c37986e310ee224c0a3881d0d5a21e419d86ad114247f43da8fc9120e12c485c86eb1119241e8fe87b51eca0054010801f003644fc03848e580c6163c8154821899e448c3c8882090270f6c40993630d8e1ed4250851c91832bfc67048a784320a5a0a3c14710391f161cf87c4913b401c6464547809621c20a3c04b028e21c22a1c5932055051e00a8021003e006c038889d114e21f42a18893111a051c1b6837b111a1b74303920510ee3f1c43f4543913a229c43e85470a86230431488930d2e0dec43b8447068214843da91030196230e14d826110bd230644986970de621da44ec89d0fe1229e44e80150042007c00d88a719cd22f61b688b389fe3fc2453c0150042007c00d8071030221f437188a71153419c290485784c20d24353851506e21524240802109ee044442b48a7888e0dea44fc4471fad22769c381c1002a008400f801b104601c43fc87b71e4a067c08f81251ff221fa42bc2bf063921363928fea909714041b68ff0905b07040aa882c907b07040aa90369063457438f482f9fd61c9c4048fd8905b0d348cb482b8382465a412c4472312)) (q (ReplayFast.packedGroup 6 0x1184915460d8e0218344a24e9b889247f274cc031021539d607284611cea39f61a38e7c9d0b039405c8d13238a485a73ec619238139d673a86eb065d39d60e38e658c32039423084350fae13cc9774e5d98560a52063c00f002e031a723c0490aee46a271bc3711c6d390e714829688630dbc1b88431009539061598fb89c73470c5364e3786de387c0254e298c32012c25e48438a16210a711c2d71ba50d0e23f83429c3f11842194c41a61e3102707c019001e0512705d11f1ea137c601c803b05990ff6225837507f937b6079804a9b9b07344734dc5867a4b9a648c2cb1921370697c84f69b6349cc14b4daf87b6458a342c6291129188e311868525a936ae2c990769b5313ec294403fa02a00fc6fa8df11b4f0b2c7054da38626430c18c4d698d42081628192b6807f4d1c01f91e70a7608126b3ced51cca0b547784d5f81422aea6abc1cd00fa05f26a7c1572579352e350832521c12b6e15a8664862b155c7ce42b19eea047c66a40a18142291a051d191089a44c2050c0a313b22adc55680a10dce2af2051c31513b22adc5568aaf03021a4c19b914d157a253483786e306f63fcc7b28763085a06949ae83010146053c1584315956e2ab48a68abd13b21b8c1bd8aad155e1a4c6da8337129a3fcc56d87630946053c18a8d3f9f0a3f6a69cc44d214534a604590b48b771a442dd86b29a4705e40be815503b1347e353831c99d30d6c3b7877719cf3f247f793a899ab42247934cd382862c1c1724cd199a2334c74d82c71c85334e16a82cb1c6d33467528e39059e3a624a6c189066e4a0a3b0c4b70b96402a3accc4f204234d2299c1c51ee50bd609590631e9a45fa158c2f50ec23ddc3ac82b10a6609724a5c94b089a2532666cbf906ea3042664c4ff207d331e179821099834c740cf4cbb88be434a659d1cf02852b6e0c1913f1a9e1cac1648ce89057060c91b8fd88d9f2c548f3882885f70bec6f846a58dce02c234dc00f21d516562268f49232102c637186e50d9e1a6c2ca86a5030602c43458b6510562d8c1bd87450f6e148428d844d16ba3fd45af46b58bae19ac35a47018256048c4cf46e9a4e217e2367c0b1163d1a9605886e70d4e2d2a34dc0b10dce27fa306c127143d17b62b28ff08b2b1b9c058869b16d102c634d80b1165a17b42ca84f50da6404c0e080b1121517b635380b10b1a1b4c35380b10d360d4419786d11dde17b43068a550d4e1a2c58e8b2911f621847f986370c623d9457f84a3227d183605889f08bdb1a9c34d8351065e1b44777868b0dd234e41bd862f0c6e36bc35945958dca1a9c0588b1d165227c44b987f903061edc79290530e8a2c9a2c6c701245a295a2a7c54f0b7218342ca40b18d4e1a8c15e869b0d4e0d4419780b10da6330476582cb1de108367f585ed26b902c656d820d0d16163405886e50d9e2134393880922a21a92426c18320c6410c4c340b18b1a2b6c106868b0dca1b3c352820d0d162b6c2c686e50d9e04ac05846cf941232d450346a590f62e3a058c0b122a246c4403884d1411163633f869b0d4e0d4419786a3057a1a942718ff106da1a2441483611f3506e60aa81c5037108363538adb066a0834530858d12fa1a2c3678e6316a51b3e37284e306a216348e78ff7022641922c6c6a709ea05540dc81c1121d083635186a50d4e0cdc438858d05da08341b08d828b1b1a9c19b89fd03022b6c65d897d0b1a2d343078b530d9e32ca3a2c4e31e4a4a22367c4e3099e147c3db8f250e891636353833710e21a8c35284f509e21a2c27684e3198e2d5465a8b53237e19fc97284951fba152c1d186e30d9e16341bd815702a60854681820d0f324d5c5a88777088e44ba663c6a709c62c4c6724cbb8d4e0cdc4fe8f3509a232ce3728b5495b71a6c3538cb315b648f465d4cb38d461a9c15e4adb8d4e1a6c6598cc706a20cbc56d86e30da21b4c7758eef06f618d47534adb8d36138c4148cc92622476c01f8adb02561b4c6df4cc98d461a9434d888d06c1331e353869b06a20cbc1768cc0998700fc9884cc18da63b5265dc69b197629c265fc1f5050217d40614cbb869a32ec659869b09ea330466186e517320d4428c8cbf2031330e34d81c1123d3306353869b16b132ee353869b16b213d4659869b197632fc36981b8997f05240aa898d05de36c265dc69b0dca2e62659c69b14190b0624282c09957021c12a4c8b9a560dea62bc84514a113f60c187ae8723315c6458aa7273e1abc1a889010722073c90586f1189e17fc09d813909fa0dec85483330b263812455c8ab2171322e5538d3507234e7c3578afb1202073c90586f109fa2bdc2fe837b0b26176c22583751c32384c1c88e0e98af315c4808c5d839e446262bc11f13d6315c37286f1273e294462e939f0302066438e872710122c0c1bd939d259e319631892aa98bb2c0c9688a5098af21144804c45868e448261ec6990672309e1ac8fc122721dda4bbc9770c6218f469149779a5218dc68f43918aca0e4247ec3c921ad233e11488fc849f093c1118aa691930c8c579473d8eda4afa012c0251916330c39e8cff04f230f239eccc119fe00946458567184e330c25c82791f62315c0bc816112d1194e31590f089030a3c61443cd844a2aba0f7c47f090a12e40a28178818b11fc25a83d307aa1024868402f806e4a6a016c653234d) (ReplayFast.packedGroup 6 0x111c2168993130515ce264903c8a1702740a6898887ef200c1ed84410bb6142c23e871d0e461c9c3c8878d0fd2202420d83f70c8a190469286b3093e0e7c2a982a10ae6199c3d8414d829a0e0c1bd86430db62e62321c67f08fa21f43218b5509fa2e1a321cb7d0ba302f457e414d870605322ccc689088e453a1c1c7f90f6e0494801414d86f61b6c5cc814d07050e1e0729010870719fc1a58ffb099a3224300812506a221f40258b7d070e012c5948b8716e211141ce85990332135c20d83830f291666222872107071e141c18ab71cea2bf20a6c6db173219fc36d834b099a121c6448b29029a12e41f7850510fa17441918afc829b063c1a89018815f1414057409d813a053421689828aeb45d44be442d817a25a21bec33703020664417820d0e3a3c947b287711f760d641ad814f05423e120a6c6e5029a049482e8a6c829b456c372835103ae0534567814b03020494266867f16aa22149738199066a1c8489a861d194640347ee905b02ca0bc40318ab703f24b1a0a6c48702864b9c0a58181024a0664390900d20b60d4c6cc409d8db602740a686e514d905361be809d085a0604092814d033204942668721201a1e84835917f05e21b9456f8c3517f505360a58125099a0604287867f090e11f49738e8903320cd4335871d0e421c8c37291351eca40343d087e90c02433c83581650bc245fc0a682f106a600ac1b9806d0e1a1db42b98575199a34a456e45758bb6190a2b9c5990ae615d4259437d813a0df44ab86e512bd255e4ab8727101229c4530919106f5255e38f8a60895f07c40ff437d86fa10b6372898886fb06042668125159e0664390900d0f4241ac8bf82f10dca2b0461a8bb0813b19fc21684c90a3e1ee480687b70b3a3c943da879112ae10fc550837d25ae17841ba8125087e13248d09105029a12bc04e437d8992147c3db8f2512c625842ed89931f3902762f0812520b60df40b282f100da1c14387809d01a12a86264851f0f6e3c94951898d0992147c3db8f2512de0dec4c9cfbd0f16176c4c9495792ae11341bd49939ee634924abc4c90a3e1edc79292d50c4e255c550895d1f4a2a8a4abc4c90a3e1edc79292a3130910b6264851f0f6e3c943da8993087e0f6c4ab871f1ede10b44c649578992147c3db8f251f0629f44ab8a7f1f4b04942ed8f9da0c22bfa7c1c4c90a3e1edc792818120a6132428f87b71f7a1e2c7928997132a176c692896f1ee7122484749938992147c3db8f2522ea264a7b7c9631d0b028c4b049938992147c3db8f251d0a264c9518a7a9d0b132428f87b70b3a33644be8b4d06ea17820ffd35d03fe3faa709c3ef17e9355e7bd8ea899f307c462e854d182304c46894c0b9a123d825a9c34b11810e1e232818f203202d42618387217521ee5a9887b171d259e0d18b6287cf0f9c2e941a3940e24640d18cf912cd30261a08c0097ef47741404bb582ae05ea0d1c6f303451b8609b8d56834724640d1919912cd068e5a98a6b03461bd48408b8e83471b8437a89191726259c0e68e850346301c5bd8b53176a2fda603c08906092fde3738c14976b1b9c6098bf724b246420d1cb7b0346301c6048bb50146302a0d1cb9316f63dbc709835103460f6c2ed878fa322201c3c783fa8347068c6084f6f8dce2ee2709c43f088230424f4cde71c2618ec70846e18dc22e524b3c6f5140e1bbc4b349b585663d824b3c9b513d2261c5c787f90f6e3c944b38a6b03023df459349678de63a145bd8b8f136a2e4c4b38a6b063e0d043fc87b71e4a13440c0814b219a032c43f8afb06f63b341308c23056a0a6c14a8b850b0e187c2a581fd20720baa7b0c1f10a9a344a4daca0716a6261c5c78e85136a1bbc5c949b596f6134437989b49ea716541bd49b58b2a49744da4f5189e213cc8be4f4f8c663ab27a6d03905cd3d2619c86209e7346cc88f81bc9a4702346914f37888e4c6a778c71d1e4a3d943db93549ddf42045f24c638112318a76ad24f05cd21ee43d8b629da348fc2a54d5181e6012c6a84d69864e35a2765c5670d113a9e7428b7a9d4b2e5434b8b929d0b246405e8afa9cfb10e40254e758c46499492485f50bd245521f0c3e10c4a187c2a585f5245d0f861f09027053533e60e692fd15f52cee223841e967319fc36c4aeb8302066a05dc0b501752ba62628ae78b5e1a224f4c18f233624624b3c6e717291f5e26190dc8f870c8c1308f668f1315f414e471b86961a9c0c784c3098212d47b090dc8cd3052c19d868d25d219a433682ef0ede1dc43b98fc11b0a3d945b38fbd201a128433c8185030e4b14955902520d616e402380270019188634684d11f7e147c81487b50f6e1f0433b86791f923ef481886cb25560d642ab85b90f85150e1ad8fc10ee612c4250871a88b7181c34685db07b64d8c3c4924488ab0cf41b3438389a601a42a1422d8c420e0a100c517057e0aec82b866322c900d601a80e508aa38dc03f8cf8806b115483c8e750c32118407287f31c6e1f5c29880350cae08b458a8aaa806b45ac10080351d0908b6111822d006a45aa22ace6520f239d43808b3b038e039471b846119963a8430c8455086a116c3eb84e10752473c0a18b151672259c6898e7d1edd259e1408aeb154e259c4f48ae71f062ba2750c03b26212cee2d78700967327cc4ba8b3b167e2ce494f8b3c8e03))) (q (q (ReplayFast.packedGroup 6 0x8344b18c2d0e3a45d2106c699199607244d88d430ce6123c4d741e3872220bc1d781e5041a060c38f83390d32221c18b871d0e423c941b587631f921e843b8830105fe078c2e0c5c10cc2133436483590cf219c2106c391105e0ebc5ac81e583ca25f4106837a891f210c407420d86721ec415083f3041a25521f9c3390d1a32bc9b6837d246604847c2420d999607246a18983269e26120f2c50d08fa0494266848f0cce2ec40c1871f0672221c448848d0e3a1c9c106836b1f9220240f28315a1724aac2dd867907e60c525d8c37b024a4cc4592ca61160b332c0e48b511a864d3c5a743af813a2e841c8882f06f602744c7809d08fa0ebc5398ccb0392350c5c18b5b09fb13f45c6482f872220bc5828b991e4e1edc792898d0e3e2d62582cb0506f522463468890960b2c142ba8988960b1a341c18b5511231c7c19c871d0e4e1ec4447cfc910123194365482f813a263c1c18b9a8e271c4c068453596464d3c59244b38cde4bac8ab448f960a123a1c8c4b3013a333449e8ba10a6a482c5c0837b039e4e84538818107222cb483182f50e3a2dd496f8c0717150e469d08a7106f6073c1c885fd95760a842bcc33b030220bc4c5439198160e4229ac09d199a12cc5d0898d024a4e849988a708967333404e93a1096604ac3378c89216e12842658771101e14d43468caf0d8e0dec532860726ae29a48658a468a6b19bc64484cd131e482c539818120c60dec5c1872710123492259cccd0a6a4e4c1bd893d0966073c90593a1090e299c9a78a6908be14a42708e7914ca3dc493544b3a7264e8452a837b2742255409284b3148e0bc4150835f20061dc2259d3a1090e294419181f1096600e46694535999a027429a837b165e482c5c185db0af20c8c1c84579839e482c49e8e070bfa33e45d88de48a6b4e8404e8a7306f602741d7898e89670c8c0f88f6105660b8a1d7c1810a1e027423e8125099a3a24973814b0332199c3358891111e1c7439087230e4e40343d087e9101241ac0b285e10b760d4c178806306e62af485a8b77075e0ecc1da84b30c8e15e429a4ccd813a2b72655c0e326ce0d1c97a8ad297f72cbc59487958d2e1e525d8c2a115792b7e56f8b0fa2b6263a56fd22125ce26ea56ec3510ded2b4e0c7834720312b3e9458d2a95833c943b281fe954717d45694aa1a4ea412a4afcf2b24c9255e79782be92470d3449191b30096382a491c34d10fa03cc26281bc921b0d3414d48ff8696063c18e440b85da291a200c401081613da257c01902a644f204ec6e30dca02720a6c62700963f7204ec37b12ae05341a8809d03b212bc3f6c8e71942242a257c7ed0992147c3da87630f6e3c943e09031095e0d6c67288e6895f1b6c1508901121e239c48f88f3066e12ba3f6c34924fe02c61918900813b255c0a6809d0fda02c2145c90b02d6247a058c6db0162132428f87b71e4a0a2c478c18320c6242a145c90d02d6248a058c67f06a202c41a686d90db6132428f87c1206214540c788c105160c744af88f126ae242a478c8ff191223c23f6c09d12ae0534264851f0f761fa43f689938f6e3c948ba890e8fdb0d3445181550cfe0d440c78ffb11823424300861d051631147b3813719461a2419181790b1e0d8469580850fd925866838d0b0c72343a4afc29102aa415c2638f990b66483a4abc14d123520be7f2811f029205da401c3610d1105360a6837a8b3313940db43f7a4322df20a6c14d013a0fdc264851f0f6e3c9457585988fdb191c2278af48b33132428f87bb0fd216643db8f25105a45d45304599905a19fc96a86010c4e166453447e5a6f6021c321c17b0b1b055c68943f7829a02742c686db17320fdc307cb5509230cdc3d843f78302220c440867f25aa18043138b870c862ca40958c890cde418c30784a3216e1c845b883f70ee21e840448b7d26ae12442328ab706e619ea321c67f25aa189c025860103022e1c65186891fba163c2d48b7109960e7422286470fca1f9c3f687911e4a3ef43c386428f630d6c358d2f10ee116364168a6c829b02740a686db105a163428587950d62132428f8ca10f6e4bc458e46b1965249f45aa458d813a1b6c0a6858d0d62060489982a102be2bf45cc8ab716aa07c41be811f20fe0ba40a482af161e3eea2c6c82d0f621634285833719422d523d8c6b103020cdc8998b548d630a844168a6114da29c45288a470146132428f81f114ce1edc3dc8cab17b23c947de87850b1e16cc5348feb1fb22994223839d12e1053633f92d50c4e1b6c150882d029a142c3588ab719422aaa358c7950c021a24697858f0d611e565cc8ca116591ac60c086b11942183c5b846b196522c9459084c90a3e111c1ce87b50f6e1ee43c88f251f7a1e14321c41b0d620662285ca6d085b2954538816b825646c20a6c67f25aa189c025861d19461a247ee83611d96158c9318aa6813b1b940a6809d1195053604e814d1236456c473414d829a1c7c79287b70ff2246a0a6c14d0d4e243a0a6c35103ba0494243890f0cfe0d3436c887d0096063c8db828b1ece347c0a681431b3e36641a98d9a829b19fc19182b505ba3f746cc91f302d50276372809d029a142c1bd842d0aeb132428f87b71e4a15d2216c67f0696063c36d835101c621f480c8f2f0096056c2168d13160110b62b9867f10fa132428f87b7130a) (ReplayFast.packedGroup 6 0xc8c0fd828087e70bc455e439f8ca24b0a1b5c2ef024a4a641ac84b10db9078e0c186990672078c7f542598a66140c88e85f11e5a179480585a30d1106560ca837a83c7047c76a4195832a1bb40f1809d04b20dac1f98f270f6e3c941cf88f1121d0e7e04e83f3073e4e242bc43f392360e7c5aa8b9b0af230b4594871d02563faa1cfc48702aa070407181b7031607040aa867102ee00540a2436b832a078c12c809d06d6132479387b71e4a0fcc9c48547073d157609b85c0873f157408f86050fd60a841cf46058672243a2aecfeb121d151e26485471e4e1edc79284c906a217343f582a10aba181408f92a1148d18167f58a608a8f080c0aa90590a8e038c1b783710096346419a8433087219d421d86011f95157662b835487e70dac79387b71e4a1ed47b284c907e624844b7811f198a1fac89f82a1029241fc55e43f386d6248479387b71e4a29cc0aa9059038205dc949889a86d70d441b58ba917362d545ab86991e4a48cc7f582af023e4e6c57e436b94da246c0aa85470382038c5858335221205dc9bd81b710ba047c0bf82a120d90bd60ab807302f5096604e819503c60dac12c82f50fda246a17ac6af013a0fcc2bc818106760bd42648fc719421fac7ea86030c0a18dc433886905421a542ae879d15561e9608f864a85eb060459487a520c60a8438e8ab715fa4b7c05e8b8716fa432c17a8b708af329b479387b71e4a2954095819e87e729cc5978ca11735096604e819503c60dac1a8825903b2248448d8f270f6e3c94473857912de0a8408f839f92024a844794259832a078c04e836b013a0fcc684832505f20e7c3e6826110263c9c3db8f2515d6039c20b88531ec2291c1508e8d1b1a027c12c933901a9204e130839f01ce105c1928a6d030248844428c0b156e0a847f08fe51d1a36340a8933a8f9b02741f98afd09923c9c3da87b71eca3c94528833b12de1fac89f811f1a56192e0a4907e8a671a8499e439f9a120c9417c804b0a66132479387b50f761e443f4864b017a09847b0839f06764b7c3f582a115650e7e5348851148e299c22386070542204c84e8cd71d1a3acc34a839f0aae1f32325ca5125be2be2299c04b1a122bf47b08a6d170e2adc30382a11fc10fce5cd83f31e4e1edc7928d09064a121c58180bd0a6629cc55e8b8312de0a84226811f1d663aac175848908ba355a299d2a11ec2047c4b7885887e729cc5c68181088e240a1b5d3672732032c079836b1241078e0ca86ed03c6065404e83f30a651706196857383f60baa299c4871312132479387b50f6e1d8c792897d131e060c19c8699109a1fac17f8973054225a41578965065a192a1f9c1250d5e15cc04e835b16aa220c440831783061c7c44383390d320c5c38e87211e4a1d8c7e487a10ee20c042e082fe86b72e6c4188b5a83c7065404e86ed03c60fcc1ad436b9236282c48b435b86d614cc4aa833b1312077c1ad48058676262a299c125266213345368f270fd61edc19a8f2520a605fc7a08a5086d74d644b4835115a613140a4834726b2063c26687f706aa217c1b58ae287e70fcc29988cb024a4cc44734533a6b224021f9c2a107e60d440eb8533100a25546508988900b208c4b4896512e60c9c0f889b505c914ce2438125266214cc162814314a20c9c6ce4533948e29444298a55064e07c46ce82e5022e3d821f9c351031e4d641a38ad31a560524262896910be2bf48b7836b05de2b8a1b5c6a1064a2b6c18c868904da0d820f1c36b26b22c0a0cac37b03c6247c4488805032a33340f1890f0672057c3d882a107e6223c7f5811f0a66239a447c68d0e3a1c9c4474891900a06540f1890f1122232a417c11f02ed0fae1f585d2832b06540f1891e8f4b0cec095898a832b065466681e3100a40049c988e6832b078c0ca891e8beb402c344419586f633340f18195100902de05b80bf217644820cac68d090e232c09293311cc6239c485834712020c8c9238661056613c42fa8915032a20bc05f81411b7d17d62ed934f2556245c40380f30f4a3cf48bf8912832b049499888e7068e24043468e6312160c8c330881d08a6065417888f324ca17d4964419586be06543b784b11f92439a229c6010c0e245c2299332905f0d4c4808323248e36dc159926c900b078c04e89208fcb0c5c4028a488abb3c9c3db859d09923e342ae90748cc3063c1a3917a8bfb03cc9cc448f8c0e2e1a145c28b12350e4648d869711cd0dae56f8a7283c702741c881e3199a0dac0e7893d06a2123c1a785cd1742198453885fd06f519860e783511bfe0cbc67c8330891f482c665866106f62d640c1869917162e0424786728ce34cbc83d4661875e05544228ccb039e482c6028c0f15c230745a4844101c606dc2728b1317fa164c8a143af927a41621b5c3af013a0e440f18ccd0cc20ce41b581cf127a0d441a78dff065e0cc41bd833902be1ec415083f30fca291a330c36b039e24f41a8834f0b9a37fc197833106f6298496882a10fca2ab21d7c09d0722078c666836b16b60dec905815f013a29cc5c1837d1b7a047c1508c5d15790dae49e836b06f6332c1d783390966482c82c8534875f2c141bd436b839e332c905893d08fa0d441b5818306f62e0c3d78b8c86d7211482c832f007e2cda106cb5903cb29c48408b9883c70ebc417839103ca078c4de89970306)) (q (ReplayFast.packedGroup 6 0x3dfc64f81b68af315e49b387fa9107442c29047fb97362e0c1a880e3068e2b4c0a484c302b6263c5c48aef04c20a6c14a8c2b120e2bbc5a08f430c0218644108b468af31fec3fb85788a8f151c34447fb86a222d46558b16815709bc03f808501562e6c5c187fb10f921a622688690a4121f64c78ba106f61fe422688698f6e3c943c58fbd102d11ce03f8b9a8157305c7538c13182a2c5c0518bb9116a0d44655407f8db61b8c03f826f08e602aa3fbc15503824eaa239c82d08e626241bd8983089a14843db8f250f163ef440b898c88e719fc43e834d08e60dec3fb87f90f6e3ef43c58f2509a222248ba8b588fef1fe43db8f2522ea2d3a239cb7d06f62e6433f85db0fee1dc491a8b55170e2adc0c184410f5e47cc6978f8f08e634723fbcf250f163ef440b919108822eda03fc0ab04de21a43fb807e902f176c44386b280ff1de41a8867f1ff618041a5847f0a2e038c569887d0c46187403f933f0d12163c9c08891102e22e44de928b110522e622692fb1171205e4d689a9159e205a448c35b137226dc4d585db159e3a8a3fbc8910ff21eec3f4867f1ff618041a5877908fe145c1a880e315a621f4311814900fe4cfc344858f0fee0dec45cc44d159e191a3fbc37b0ff21eec3f484d1159e1fdc32384471685226e219804a912311fc5be867f1ff618041a587790a2e0d440718ad310fa188c03f933f251619c203fc34b0cfe3fec43e804b02b6038c797807f050e3d9c440cd13066501fe0718f2f052a0984135807f217609348508d4490d322044344889889a176c57f8887a11e41841b98d549103328c33f8ffb0c021de43e1814d23e622044b68b0111070dec2ed844d1a56352429048818ff21f048188aa7246a0dea434c779194619fc7fd86010f8621f40a68b7d23e6219e4c4867190b219c4580485985e22ada338cb190bb634ac1af87750fd2333c58840ab84de1e5428283510cfe3fec3538779031e145c56984b909ee02ac7c3426f821e021413783ef0dc63a9c338846b01c64aec71b907d10b121765cd898f16b636d459748599ff2047c7fa8b9b0f5226644d989a71fd63d2c900484d931e2ddc5c68abd00d243d2338c0e3068e38dc86e8f2f0ce109be042826f0ff620b41f78ea70d5e215480d8813826631fa3fdc3510fdb20b437b47a98ff21edc79287a88fcb473c0898ad2870f1fe428f84cf134d09be1c3826f131e0e1c137808507de3a9c5cd87f90f6e3c947ef87a99fd62d6a137c085017a09ba3cac0850bc909be2f2879509fe038c1a68f2f0cfe13d40c686d90c3a09bc8e7847f069a2f6433f80e31ff204f47fa82950096145c85d85888f2b0d44071834d1e5e2f6402590190ce3056c05d45e586a221ea1c3c08506a22b4c2618387009605640ad80b507de008c753838f871e22ca0f2c37303c916662cc85288a173f2485c44b38d1a398a106c04b237507961ec8414832b4cb401a4085832a1bc4042409d99422c72042c671013a065404281e50dd608343ca833b17f612cc5cc43918112497a106c20d0dd629c2106c6af0a1507960ca86f10bca19c4042819503ca0e44375820c87234e4c33841e5810a1794338819507221bac0f28a7e8723021433883910ce2021404e85e50b9a06545368f270f721e1452880bd0f5117960ca86f10ce2065404285e48f9b038468945e58bca06049c991330dd62e622f2c5e514da3c9c3dc87850f6e3ef4375869514e21ea6264902914ce19d425687fb0d1229942c786dd889241ca34ac351066a214c53892ab0baa29441918261248e0ad493f828103b207f425e891c8bcb29b479387b71f7a13241a886dd03b21a5419a85e514a11b765368f270f6e3ef43da8fc90dd61b7234aca6d0dd6214c53892ab2052175433a86950d111b76235885314e21a3495585d50d2a1a2432f867521f91a562d2859f0ca21a1c7aa8adb1da119c604e8195010a1bc45399389173517c660f81768aeb41fc0ec81768ae71a0433e8fae891b1a5c3d1898c810b0654375808486d70bb455e435b956e0bb4594428b86722d520ffce2906e245840254085832a1bc404e808503fe0a2c1ad8f270f6e3c945ac818320c62cb21adc4c90a3e1edc792816b22ea2c72145cb9917362d5419c84b3165107fe04281ff032a0d6c79387b71e4a0a2c4c98f2683c71d940f1435b923605540e080e316164dec8848e370f510a2e0aa81c101c606dc71e8176810b0d6c145835b03fe027449085fd009634249cc836b15fa3c9c3da87b70f223c947de8b011aba032c0258155122e447c09b817900c6021448991df21ea135c9c5436ba7323424191911f026e15ca1add36703fd0c5e2cd87d5000107fe0ca86f1032a1bac1b581ff0aea0e0c0ff4315824a067a0ffc09d032a0dac0ff831513722eec45d88b9062d0c564c4862b0fca199c266850d08fa2d54441888103060ce438f8887091a1c743938fc910120c520ffc35b131d078e0f181ff03e20cc21b5c09d0be219c434a898d031e2e641a88b2d06d60bbc44491768d2b1a544c4816b12e51a56338868d024a1334731903d165119c65d0867112f605ac4dd4671899a322459745f1832a0d44569815b098a0d1c2bc88c101e6012c2e090f28bcb0c8c93f45c18b5e19442d2859f15b23d5414b8adb1f8915e61a88ad302b60d1c07190f30a8f16bc1cf450384c2) (q (ReplayFast.packedGroup 6 0x3cc1b341679196242c09184f9031e145c7fa84531226134c1b380cb01e6245c222839d02cd0d9e27c8f2f239d059e3468421083e1e4c38b836702ce12c48174579a2a6063c69a813d026a0dec1a38c45223e46dc2bc8915269e245c29391c48af30d1c0c780b7120110be1a380f30fae10ca1f2c6e5124101fe01f808500fe0f94217891b0bca406c08f81a9121d110e375837a885f0f9403f803f0af2243c0f1891e883b0bbc09187fa85930b243b443e5807e021448c842f12364e6406585fd009603bc1a3815508fe145c1a8841d07ca245c48a838b087e180429087b50f2231e448089131a46484c82543e589fe18249cc80cb0bfa012c0aa847f031e145c20e840f122e162c26389130736110c1f246b197122cb2217c03f010a246448d835103ba2b4c0a48ce101e6012c4658b89121624041a38ce101d203bc08883bc80ff00fc217807e88e71b6c5cd407f80fe00fc2398921007e15e43a2867f02aa151c352867f069a1b6437181550a8e243c1bd891f0146245430486b11ff11d161a881dd0dc60dec487891f0146248c1c789148d633e4c2e8c6830299151e09d85472709170670d86888af300fc48d4547a6e23872239c79500ff00fc03f842f8db6248203fc085007e246403f892081bb11fc30484ff1eaa4d6a03fc6e3123601fc1bd844d0a421edc792878b1f7a205c48f407f923619fc7fd860106a22d4c06586e308fe145c03f8155098e0e6c2178f991fea037449a407f86a2077403f8914883b04cc09c911e87cb14843da83e50f6d103e340900b1eaa43521f2c79106ce10721c5c43f1106468a1b3c47f09ae0f643a284f686971d847ac8585098d09be81f86ab1eaa402c95441478716126a03fc34b1e52063c35388bd00fd0376498844722da148203fc4ff11320f941c790ba807f021403f803f0de21bb408793a1028e03740e485ff248224f466581a106f6103c59283392612203c1b3932f13090376042807f007e043c66586ed0de203720a3d3a1021e072466586ed0de206840a392410bfe10ec1bd826f081f2d645c58b8116ea0ce48ea836684df1a34592833926121ec43b88783101e223c1ac86c90d960d9c7f584a1095a18d49338b6e828f332c06ecb7b06f62e4c9a78b84807f01fc042826f01ba00fc902836d081e406c08f84730352051c4be4473a40a0db44c4840f82aa07041cfcb0b1619085e10b933e83530ce434c81a91fd500fe1378147073e103c0aa81c1161600fc239888d161911ce0aa81c11616078c4388b0c807f0d4419781c1108a00fc594440f931a09bc4c4814703c625f21cfc26f028e1fdc4c4897d131a078e3468339035245d20a3c1e3073e406c9028041031e051c0aa81c1265204cc5858022873f078c80d920500820d44280814701c60d1c5698f2f02b6352c8e741e3881e078c362835101c60d1c9b38ad31e5e056c23984c50d120e7c37b44738d8a130c8e784e109fe260c56e89071c3e26044c288210c023d0c4b4440f86a21fdc4118cab12d1078e9b3898881bb021403f80dd03c50ee609a8f6083c709bc0f1840f0ff21edc792901b023e3fac830920506e60a2c0af835108e61e9c3fc87b90f0a1ed47e484d11fda1fac36586c905e219d425686eb0d122ab41bd858f0b6618dc1dc8b4c88e7406c9028041023e212c23f85170292131485d87f505e21a2455685a30b5643b41f290e8881f09bc0f187f90f6e3c94145925d10e221b45ac886f0c420cd497b8af0851713940bf928883c709bc0f1901b240a010408f828b0ff621645aa85d10d3243b434490871fd5078e0f1828b16aa2ca434c857883c72e641458b5503c62164358835883c71b141a88c510cea42e44078f2503c50376042807f08e6057c137835101ba103c28087e52035103e06e826f0ff21edc7de878b1e4a13440af835101c60d1c5698f2f029213140ad8b89165a473c27f8b231112151c1bd40dd84de03740a38325081d03763fc87c120621ee480684d104de1b140af8351068e2b4c262815b01ba204c178868910b6170437b481386a2057c569815b098605241a380e302ce05a41af811f00c63fdc0888d2b06f60e7c553806924be2bd206ecae90ded00d606e803488e7057c23947fba50e13f2239c35115a6056c1a380e31e5e22146898afc881f063c23f85170d4211cc2809205081e3cea3d4c8af1ff109be1a8826f10f515e609182ef09fb3f041ac84b10942417a137c35110fe32ac57d40ab8382492a03fc35104de01fc37886ed199607243728b83274202ac1978c7117422d6c27e837a815709bc03f86e501561bc40e484f92482332c84c85370a7217b49388629039222541bd40ab80fe02143728b9480ff09bc042807f01561abc42a8b9b172a406c40985792036047c3d4898e8af3406c28083510fca11ce28b8501031e11fc80d9205008214cc88e91451f2a49c4805854b07e7168434440ab80fe09bc0428351015615e41f9832f08e62e6c0e08c71108a492c0bf8e65007e2cdc5a48b45103e2d1a239c57910b90fce03f808504de02ac2bc85e508e61fdc5c187fb131e0d443d4811f1fee126c27084e506e6213480c833507e63f3a426c0e30292130c70f884d171a2af42d6846f087e0bc479183d48ff71fdc2d78ae90d122f9c1c387b71e4a221c08f87fa910f1ea47f589988ff7038c7fb849b09ca) (ReplayFast.packedGroup 6 0x2aec1769357129a40c45ac87c125aa148431384471715162e43485e519b2183c32093570ee21ddc7928fef12de148408f84470b162de2320d3271561183e9938b228bcb183c6af864505da4d5c4a685e51699183e434867f25aa189c30786410c8f148428d844716dd19063db87c11e4a40c44b79357023e3fe4558460f8cfe4b543008b211556113c2c9860e840f19fc01f8167083e0a2c1be838f06a2081c19786411a5e48f45ac8b751de2133c227896f0f4a209a320c67f10d234bc322864717b21902323cb4f0ec22db2322cb1d0ec22c821c7c3510dee0dec1c78a708bfb0c4c8ce83188bcb3f3428d438f871e0d442fe832f0c8a357c9ab87771fde148428d844d088e17945ec8cd915251916434864117b2299a320c47f0cfe021c69791f30d12168c3208515009612bc15d868310520d8412386451ff21e0c24d464582723c7c8dd82650531190628a8627029a12bc15d86828bfb081c28a847f0c4619fc99f92d50c4e18041a4838f10d21a242c785fd1ff22a643388a4c8bfb04e4099804b23762b3c2fe9357148d17f63ba87770fd23fbc323851b088e179654a93271531081e33f92d50c4e188c1a4851508fe34bc8f984af040e3fe487c849a840f021c025847f027246ec2f28589049a081c14a45e586a205b40ab888124fd0e3e33f838f25aa295c0518a5d264e1d8452d43f78f6e146a1c7c6010c4e297c434844714ba14849938ff90f6a1edc52d811f0f223c9444e437d807e0df4536838f07ee30621c7c03f083e0df4536818124422e645948b9b26da32bc96882d7111e06621bec37b007e059c20f828b14da0e3c145815f007e2e645aa837d023e2d542fe8d5f20fe0524978872b1f750e3e5cc867f25aa189c0c08b29170e0e3c55b93570ee23c943c58fbd0332047c7fc864116f90e3e33f92d50c4e012c5c386010c460d2428a847f1a5e1a242578b710b1e11141ce85e51e8e2df457e80b5071e098401191bb2379190622088168bcb190485e87e709aa2002145c35105161bda2bcc5790bca12344df45e58f46052c5c48b488af31a5c4c7869702962e2459742c985922622248c33b25010fde9c98c1a85932ca491092fe851700fc20f816707ee15e414582c9131a052c8378b89066e2cd2164c41f007e059c1fb85790516060424885e512f2265419b894d1de23fac16b82c88bcb052c8378b89166512460b3841f007e0fdc2bc828b0ed2052c8378b8924590a2e145898d02961ac2145c37b0bca19fc28a815d0c464b543138985088e14843db8f250f163ef414588170922260a2f2c4d102961fe45c487b71e4a1e2c7de896f1112047c7fc8b228af30fdc538857912aa29846da8a548af30dec33f92d50c4e188c28a815d0af2257422385210f6e3c943c58fbd0516205c248895a8af3188c33f851502ba13443fc87b71e4a1e2c7de88890516299c248c51509fe474406e43f794da0fdc4c48b2925c22d521fbc3f714d9114e17784d31e690fde0c0867f13120dec0a592d50c4e18045948b871efa0bbc826871d093e134c3c88b711fea0fda20fc167007e0d4420f85790dee4e149b8867f0a8e1a240a485650c8a06042488453247a06947b287b50a420dec2268b80892319149c2867f0d1215942c7937108a61794050837b054212445a785db089a4bec32447839a5e3dfc126464594e20dec9b893850cfe1a243228a610146299a322c5650c0b19fc2294579883e059c01f85790c0a19143a2c98d0f462e82322c697131e1a5c3fc87b710fa3c9493b8b828c0b1d14538895506f61fe43db8f2505161f048188fbd0f1613441018351111248d45238c510d0219f442980dd14cd15e601f841f02ce18142bc8645247a41bc4c646458c8a0dec3b4c7691fea260c051897c8ed325f44c08761a5e6146a322c181116115e6322898d0c8a080c3fc87c120620dec2bc9235157519161bd87610cfe080c96a86270c0215e44c2896508a6111c97d82a10c1219142ed89828ec319fc26887f906f61edc3e08f250f163ef4818896f111248d408f8ff9156247cc22946058c0a1d16538895509a21fe43db8f250f163ef43a2888906f51d163fc87b71e4a29847c58a668c0b29c433f92d50c4e1804311820302ba328c344858f0af20dec302895d12a619c6223860fa5f649e2302c4d10ff21edc3e08f250f163ef4818828b111248d406e8a4c8af319fc34492d50c3a05746518360883f059c01f8351083e15e437b9371270a19fc344856508a617945cc80a106f617f6150860e8bcb19fc6978b968af30d440eb86f70af22e644c48b55066e3fa46c087e30e56216408f8ff909362b0461a8f7e8af319fc101847f06f6188c96a84530af21804313860923e64cfc4c48b7d156e19c4150832303fa375445b8de88af319fc96a84530c02189c30485ed0b5643bc4338b7c88a7328c210c14d25a9107e01f8a6c82cf00fc0428167083d0d9e5358367130d107e042803f00fd0f9608f907e80ff0d4443d8b8f00fe19fc7538b9325aa18041bd844d0bb614843dd87e9216219021b3c14b17122c9a0b3c6e3171e01fe7528a6a807f01fc376803f123e01fc1b38085007e059c03f86f100fe1b9401f93031242243c302837b1fd6223c3d84367810a00fc48c4167a002247c37883e5123215e4465890b06f6048c17787fb066a059c48a934f122e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbbc27e8a51066a067c533915309f234d48e78113022a080a0cfc5db2556201c392819e840713e423f85110c123fd4137840f0b120d2c82541a988be11b4234820282c70dec01f807f010a06a42ff835103a61b9469a915314e629c44aa816314ce176c9558a51101240c41dc9235148d058e69a8259023e3fd43d48a651eba29a42228269148e0bc4034816284d33484170854c84b30a8452383b914a1094e3728a728353149c3728d35027a06a2101ca6514d24cac53341a991ce059e627845f08da11a43ac9145215214dc29c8684810b01fc376807f007e02140b38a6b0dca4b740c08b9306f62e54968888f03320a8448c811f18ba2ad20b3c07f010a059c37292dd03022e4c1bd8987172a1ca49688f330e5618c47de92aa82cf00fc0428a6a82a33b8c72c82cf1d8d01fe03f86eb007e01fc042815102ce080c0d4901b023e094c19d938c84a71b6c80d811f06f62cbc4b78f250ee21edc9ab85210a362af44908447040b2ddc8658b8c83531b6c80d811f040a29cc0d48a60840b0dec80d811f14a235a4533844d1981080e36d901b023e29b45cd820306f608145aa8c2d0e3a067a102c6db1736488480d811f040a0d6c0c0936b2531081636d8b9b20364814020811f0302066457e891b0e3a35a41938261010e4b7c8768f631fa62e1a101cb9b2442047c4c487fb05de2ca20b3c1510db62e3c7538a6b03024b741b3837b0fc2113429087b50f6e3d947e48f25227e2c9c5ca814909564d5c830891907ca2ad20a8c2530db605440b382032036047c24c8259067606047ea868b0f46453480d813d0932212c902850106a20d5419682052082451493885e712fa14cc795900b07e5096655e898f05e246aa101c49904060dec4aa8a470ff20a8417890328407126480d811f026a04f4425850104060cd42e686a1064a44744aa8a4721c249c426882f1212a1fd4034814914ca476452885e72015059e1a8849903ae09a40b3906f131e4534837901b027a126442592050a0225f44b4911d04b2179c93890ed0be9059e19a8167198909a61348a7306f6406c08f81a9240a0dcc09e8499109614044aa8a6104b213443fc911d21da299c3db85d50d1211343c586752472460a134c3350b9a059e192927e82a31b6c129816714d64b74134837b25ba3a9c1a8844d0a4204bc1aa87b5019615747b2913f10f621fc55a8b9502a2342415092cf25be18045c2826119320b2499d8ddc8593041c0ec416784a61b6c535837b25ba3a9c1a8844d0a421ed443d887f172a2bec29992cf25be18040b38b8484d341bc4c342538d5e182c36d8b8f14da488480d811f06f62e6c4c5891b05422adc80d83b915f9059e4af8681042a168c956407f82ce00fc03f891b11ce1b8c1b5407f810a00fc0b3825306a2076403f88e704d20b2456e436b92421a5c48f42c98d4a19fc1a8837b123e21a448a82c90db24b5419a832f121e2dfc70492f30c6e1482164c6271ff23fd408f91590c8d09a60b3891a84a700fc1a8816703b2021420f82530592239c24686c504d10b26371892084a72464103c13b26e24e140be91250b81078e83788ca82cf081c129803f03c60b240b3840b097a0cec0c0836b0d2e1f8423544bd898a41fc08f833b271a19d419d81811732407c85c440b84a6059c10381e315ce0cec205869703be11ae596835905da2aea205cae706d70d6c9b68b9882cf081c20585e5007e059c10386e303c6094c164835108d6183c33e8681098215e41c8836b097a162c5bb86090c0218645c18821171915e633e86810b4a15e2307c4c517ce41fc08f896f16ee3c9426790c48bcb00fc10381e30592094c20586e306a21794235c32f069e17340af862b06d6086c04385af04aa35b47758317076e0ed41d68ee91dce11ac7bf457986d60d4419a85788bcb2b9c2f2436b83020daa2bcce290af20e3c2a58f55066609b42fe44bd8b16224c25e45e583021a242cf86510b160dae3f0835906d62cba2c5c335071e2c0a2bcc04b08c210c2205c6e317350f8e2e983e309c241c47fb4253807e078c0b3820705921b8c536825314e615e45388a550d1a102c613457994e6094c19a85cd14e215e4344868d098219d4340839114ca133c28f87b51f921b1c300838f14a115e62cf8a510ca20e3e1308aa084a729cc1298a710b5e1a2433a8be72052133c5324253866a173442985af010e094c10982550d12131433e8be702f204cc09c8f1d00461bec05a826b1efe358418e42c98dc60b221c3c43d21b10b261c3857905910e1e5368a5512aa0df6091905c83c7059c01f82070dc60df409d9371270a0e1c1c78f7f05d6078c2c58ba1229a49445ac458b83021a5c5bb84cf2105078e5388a7303c629841918a50871f02242d6911507210e1e3718a6d17324e4c5cd437d82ce00fc10386e3010a0df41c78351070e17943a28697157a263c178906f23560cd4662811f0b163fda2f2cbe718a10e1e3a281810d2e0e1c3db8f250332263c08f906f1fee0cd4662858b82222c0a1c7ca710dc60e3c539895510a2213c310438f8dc6173453989550ff21edc7de869486fb00fc10386e314da09a61be838f244206049b58268871f21644c4437d86a2314433a826997322e6c4c4868d04d1081e1a882070ded0a2e08f84cf2275081e1bd867f007e059c20f828b06fa0e3c103858b165a) (ReplayFast.packedGroup 6 0x381a3cacacb007e278a3c6d1f108f11e0e3c18d4d1d011e0e3c182211c4a395a3c1cd41043e35923bac7751dea0edc6b7477587620ecc6b9476987424cd20b8c171098d1d8628b8ab8862342ec0df40f58622198c16140918122095202bc0f500ae3ea2049c09326de025a02bc05701e91d6e68a8d010912316a3acc7591ae608f476d4759848208fc6b24235846a35041208e68846b08d41198d728e8b0eb41ca4553876a154a391c3ad07662e5c77b471b820e381a363c04701a51ac6029824518551a5e31e88ad054e2aa490643c7878e3dfa2a9c02b0aa61cfc3ea8c428d2b225c49a46718ce211344974671926a113c49646698b0625aa324c4cd2059191e3348d5d209e4ba2322c0312201190e4ff8cdb13f919065f78bf308962ffa305d28f14220cf45124579a322459c7f4450d8a1a2f4c19b8bb28abb0cf419d8bac8a1b0cec19e8ba289b7176c50144a993de27b49cf4491839e0224236925a871b332c0878bdb17a20e161ed86070882070a1a5cba50af211049b142d1a32230b43ff41e588fa17840f284da84df04940c19191100e1c940ce41c38a1a1eb43c9880f26c2106a048c031012106e601f8aae8177045c8f240b5816a2c340a98157017503ae07584a915f903ae075826f0dea2ca2075c0eb04de1bd43778b9881d703ac0dc826f0dea057c0e192ff03460cd48e1832123ad09be07581b9007e12445b2826f007e0a7e3768b6884df14440af8181007e1a3458f887703864bfc7be8b63066a241438e872708fe13e437882611eca20241bd90cf0d66032c2ed91cf1fee313c5af811303220e341378385081e0d2c2c4829e8373157457e860b0372157407586ef05a22e6a310c2631cba0a6a168cb9923862ca41688b548c1706e4190855d0c16302448d460f8df6008c7aa908c8c1715744c441b98aba06e2168cd2d185a4e3c3ff82d11ab9157637680eb0dea15742c545f589f21d642f686888abb00fc5b484910de2157425545e5985a4c1a2aec181007e1a34488837b24162d7c2ed86b3100e1c9401f906303324c0c5b140eb81d61bbc2ae80ea8b8323d403489248af34b8c5d240eb8af21bd40758b28870f3d541c34497823e04947fc81a281d715e437a8b9901d615e437a8a6d092e2e6a0ddc3450375125e48d868d1cc6068c1a281c72366057c3f981c72336139406f836d092d15e607581b9040215e42c5c03f163d15e62bc803f16d212443468e630b0b00fc5b145798a16124427c803f0de215e41bd8585260224422c2c03f0b0a24945e08ccb1786116e220845a8b0b00fc2c28ccb1221161601f8b61007e4cac5af4579807e1fbc48841c3899a3222075c0eb0dda26240e180eb0abb1bb40dc45358852131a25ec03f169503ae0758afd01d612a601f86f515e503ae07581b91312070e53680ef9eea12a48ca81c301e603bc019804b23fd072e2c2904a837300fc5b240eb8dea072c01f84ab040205540e284910a1603ac25e833525da06e407984e50de214a41bd843b163e00fc29a8b6316c244448a84535807e2e9c5d2866f22821ffc6ae44bd807e2c7c01f8b4b097a2d8a075c1c502aa13e40758f13066a4bb46f68f388a1700fc5b440eb8de20dec0e285ff0876055427c8f1308fe144401f8b4b260e21dc7e4914121722d8433a80f301d6131c0db83a92039072e0e586f52002080601f8a62839709842558f5106820c848e6831312aa072c8d68200897b455c8a884a10a161ffa255c03f12fd124601f8b6a891b05640c5901887cb07c419683e488d7028c1bd445386e2012c0a68c66883f053414d441d81fa0a72205d247056a098472185eb0a050fce3038b3a87cb334c95043b9a49a042a1c3d17906310dae19b88fa86cf10c464c435b810a41f21aac5150e3502161b78084864b1a9c47f42c98d522b6a134c1a3143d096601e8b9c819b033c0664253897e408a11cc75b07a9080e923826105661f3414d41ff864619820d4c13d047101be303806f1fcd067e897877682c70f6c1c340858a7a15240ff407f86de0dc473e403f80fe1bc403f8085007e058c0d4837b033e1b9427c86ed1742080c4058804840722341508abb123e4e7c04381cf1a1a190a0cfc6e509f24144101819e840b1bec06e419f9242067c48542038dca13e4828920b039e24f40b38203033e081417682a11bc5067e0c08caf26da067c9534205957a2c0c04391171a1a1632101c535165d06a61bd81a90dda29c20d4c6e514e6239c0e781a90bfd059e0e7922682c701fc042816302ce1bb41bd86e50406495c5d08b2d09222632101c2531a6a313c08f8373040a080a129c1811a6a3fd408f8199033e2cbc4c7845316ed059e1bd808500fe00fc0b18c4f06e634d408f86ed06a21b940b385ff03a6094c1028ba126622632102c18103321c8c7928727033e1e343b88809131e2e0c91a85db157a423c220844b0409094e69a811f22a63fd41298ba1131a2dd419d84d3173e0bc455d83b9273d094e7fa8d35023e06048a981990e3a1c84792819f1eca40343b8898f16ee1ca491a87a909a62af47ae906b0a9a2e341a982e1088a3aaa0b3cd35023e1bb43728167123e080e0c081991242067e19d888f25a1059e2938d35027a059a0b1c07f0dda0dec01f8163010a01fc372819f0b9a29cc4aa841d14a9067e372825314e2255452a868d0246)) (q (ReplayFast.packedGroup 6 0x59e2669053024a1c62003c0ff0dea001c4a283af142223643728a2508aa0b42003c6e50dea068407f817500c6001c5f589a5175e052c1c6919110de21445f28ff51a6a2f2408f84d310d9001e37a80ff02ce0cbc16281e506ae268c4cd899109ae1ffc7b287631f92001a1abc1a10aba0684428838d09ad079637a81a101fe05d403181e513462eb40a587f31b8a30b42508be30e2e411c69a41e588d213ec28780ff0dea163491181e516c617945a541678e6224ac43d88cc81ff1bb407f86f5065e1e1c0ba8063102a021c04486e5241600fc25289f9148a28c422c89e514520cec17682a10896164c1ab806f0ee628dc3c28167147a495426583be894b482c01f93a1109612944e089c909fa272a425c03f1466279c51584fd8bb60a84225859309fa48c2252c1cf24161a3419d884b08be059c29484e110ba135c3ff8fc9094a1b2a42ec03f13ea27745bd82ed054219bc1ab904f1ab9212e346803f10964d3c26b89f713be202417682a120a9212e01f89f5145a277430382ed05422ef222cc03f08b12056402878781fe12a637a885b13fd03fe07f802701fe0a7a1d7c6ed144503fe07f86f50dca20045b540ff90ba205449e80ff0646416490581750112021c31586f500c6212c25489ff0fce4aac3ff88071f921e1c85c89d91402281c50184a1089636aa07fc1cf26f60ebc37a86af066205d40e7807300fa021c362893d069e219c49e80ff0c4318840114867a3760ee242ec4f920a1213637a87fb15e5212e01f8af285a30b4450d4841807e27f240ac6f50e491e3e544803f139d1cc64028b4a8e4b23542fac03f122112963008cba833b2f943468be516f62f54303926f09ad05d63c786f513fe1bb437286f50f1e146407588c90dea1bc4425819d039205d43c788410b0a0e3440a878f24460eec8c78850871b06043ff88071eca1c948c98199023e049469a885d17c9067637a878f0a321b9407588c91096350c37686e502ea1bd43c786f10e62332c0ce8be917d62eb45e88bdb071a1a6430383db088212920cec84b0dea05d437687310dca1e3c37883bb2446350c49e851901d614441a5847f09f234d42ff9241023e04f484c85f50a7247ac262867501b22c2c19a911309ee05fc0ce871d0e4e3f2440490b910ce1aca1a5c34b16bd1cc63768d430dca1e3c37885850e6220565f5855d975a15746e288150fc51cc60c08d430dca1e3c91183bb10a2176c91b86b28b0b2a345488a8f0b0a29d20bac6f510961e3c37886e50dda05d40e49109021e268442689a282eb212c37a878f10fe05d22c6c9910e6230b44cd87ff09ad05d60ba85190dca03ac3c781ab8dea23220bac84b1a86146437280eb0dda1bd43c786f1066205d44ac89a1134a268c4cd84d70ffe3d943b18fc9035505d6372893d0a3203ac0bd81750b1921fe0e7897e90fb1bd4488487b8bca371448c486f899a0494436c7191fd521a60c08a7490cf176c5e94477949611dc55f455d97d61574547485d95120cf45d3485b8a32216637280ea90ab0cf44fe44a7a366382a252c4a5094e40ba1c6c1830d320e3214fc6f5053d20569818be28e631abc420460b821e298a22aca250d1a284430590fb0e62205422a86cb259a28720d5c2c506462d2c003c68d03020cf422a935d21721b2c18084b10cee06ac99d8747000e23e2428cbd30a1a2e8c97385e516f521360e28ccb134a266c9a7899c8b0b2a1426b88070e4a09bc9828a888697488c66585db0d661ffc2c2834b175d1616137858490971bd43c7891090931bd44ff4847807e280241fc03f13e11e3e013803f0dca1e3c4028a0f021e482c01f883f1282191e01f89f1138620dc41a8646907f00fc41f86af06a2210605e8330901b00fc4e189fd101a28123f3c03f0fcd205e01f88d28fcb00fc15088d08f1f1b9401386af007e0d4437888050f1e0cbc1bd93a10fca283a27ecfbd09fa205a3f2c721007e135c9a788092062270c4f88a0525d2117c0738941039e042a3c7c37b0f1e200401f8a030d1a00fc26b934f0ffe3f244208941138628140e7833b08be039c9cb87e4908300fc4e1857913fa20fe19189ea8f1f0dec01f8ccb107e28cc51c83db08824e8401f85db0f1e286241fc37b104f1c84665803f269e281240fc3230ff5205e01f84d71a4a27ec3378a3e902700fc94644fd8bb648a427e480f807e28cc420883f1396191c4fa480d8312180e3038f328bb30dcc27ec78b1f7a423a26bc5db2555116680089d4830f00fc47040278dda1fba006c33b029600fc42488471a4e36141ac84a10cee19e426b84d9030a061c3b787710ee613f47b292df16ce1e2c80692c5146e180430181690196011c01384592572003451485d914611e86376894e8e4300fc50141e5824a06040cc87210e4e1e84404880d03c907160e29108901700fc4e14805807e2352400c03f141d1fee01f89ea8feb00fc4a047f3951e3c445d647ef807e28323f3c33b13851f9621a84e10a511eb60a584d121991dd63ba87ac8d2b1a5449d47d7881a11ea3eacbf117f2300c21e8c0c8f63046415d47ad9df635c41da8ef28eb31ef43328f2a8c832fb4320437182b24cb2121c36f06e2226a0d2c189236a069211dc7591d5a3a741218d58846b08d471d8d5904763ab23d4ce0f22591e9e08191a487eb15641fa85de8f4b01447c447a38206) (ReplayFast.packedGroup 6 0x28605081c10306055428f87b71e4a20bc0cc409b834a00fc04d8a0c834b026c1588b68815b02b45b2409b800e026c504809b05a20e32076c9d7007e2a4204dc09b06461fec076409b81362104076411d873a1152076c0ed0de6232407686f31696026e08e809b1002026c1588b6b023b0694107811c834b0b0c08e880502aa03b40e0937b02ee04dc170910902aa00fc4228b0b042e01cc68182230cba0d6a08ec2b113fe0694158811c834b0b0c158891102aa070441e820702ee02840d242c38586026c40082c30562026c5b542c38d2603b431582e9007e0ce461e8fbf19d20b0c95585570fea1344178851f20521ed433b86791f921b2c2dc82a70ea620dc41a87c685d30ac44bf925d13fd0b761b6904485b74aac161c7ff19ce201a158c6f301d90a7e1c6834a84f72a2c01f89d084e329b48c9898881db03b41a580ed071a0ca414f80ed81da09c42858a0c84e303b41948b00845b3c94951421782aa21145858738841f453440540ed841e03b4194831f15e1083e076822d041e0ca4051420f86f60ca41388217041e27aa138c32913d60ca44b484d1029e165424b8af6845b026c1948b02842f0d8c103420f8562068a0d2c11f029f422428f411d94c642044ff40ed800e026c37b40a393d64204528409b81460efc04d40ad807e2822051c6e301361fec04d803f014602b45068323007e27f40af880b06f625341b58189066e1a4c7f982a11eca1d8c7dd82ff0946053c69f40ad8146026c41688048147026c1a880a3015a0cc2057c94b128d02b633f86e3007e18148f98c8b128200fc268851f0f8240c41af82f113b1028e04d88050646026c01f89fd013600fc50686e3007e0dec05180bd1405026e37386e306ae232443b89110136360a050c4c90bdd026e0568459013612945b4867f0c3a1b443138515000e02842be86010b1e02bc2d4854b0906199499f82db06f62d8422392fb1c4e34e42328b5e815f163c6be8bc70aca4e145a585210f721e143db8fbd1fb22d8c5b089ff16ba13241ce897101d902b622c809b066202bc19a84a50a2a1b4c5b480ad05c207f416d81fb04e209ec341811d0b6a160c14c91bb090a054c2bf411d8b4221e46a7854b02a60fac01140ad815a0ba4157811c815b047c056411d823a21e466c8149034a28445d58a75174a227c89f41a58d26069454689c7150e2b0479b411d96961a4c08e818905fe1d9c7f7872f0b21047654689c715062b041fb40af8cfe145436c84ed09ea1a8c10780af05b607ec20f811d2375083e09b81312376188410b829c81db3fac7928fb316c502be17482c30032054c9bd8ad9083a05e204dc357013619fc8f98605066102b6531938d13fd026e25084a505f202b433f84590a2a001c162833103e2083c05781d926f6494c36b8689125221dc2d1821b013605ec03c82490046098c14c80ed08f20eac63d84c68137057c26181570046026c131879908f238546fb8de10a0e1f4c17b40af85f202b419881f108b2021c2a6824d051e0a3403f84a9182241fa056c67f0d12114c22c82f9066207c41078929000e12940ec867f23e6168c43b8fff015a1b640bb814d05ba1992056c1570972168c0f8820f24a64dec103867f23e6086c0038fff0db2053433282dd02fa09241cb867f0a2a008c7ff82630db20a5431380ad08f202bc6e78e0d1b42385c1f784890459114e33f845923e60be4043833103e209542d1845318ea41fc7ff82dd0ba21b62229c4c309a6152422944d382ae12a60a98d12894b12940038b6508b2228c0aa867f0a8e12a441688d9099b060c89944a9a0b2246222cc6e7000e11645b240df89ca037a22cc97f16d21b8c4ff84a509a2147c3db8f251fd6116408f8ff909a23d4c5af44a595e612861918b4a88b313443fc87b71e4a1c7c22c859517c1116638f8ea688ab4244459441f83fa09c420f43bf807e0d2a1c6c03f06af001c5b24147827a051a1a5c00714110b46194829f800e2bf20f2c69303061eaa0d5c941030f0bbc4f841758d1a1a6450b416782e63fda0b2c1891421043e01f82a281ff173456140b18302052c0b3400d98660a6a003c3bb0dda1b94058800d000e03fc0ba8165007e1e8452289d51996043c51b8a31030e4e8450b41878882181c01f83390d3219cc9b188110ede1e5c7f38a29011627941788f3e82cb00340b2803f141e043c4134165801a00fc00389c281632014006c29f1092146442c81ab10fa003400386e50d5e18ac37a80b10b0a0d2c0e48ccb09f2490484c85370a7249c42f6868481631bd43054027899a04940b2400d81fe0792003c6e5000e009c0c3800d030e052c0038027007e06840ba8063016227ec1778cb9147e0d5c40785db05a10d5e01f89fb05de052c7fa928d14560d64269909285a34a3490e400d8dda00fc4fc8a4505de0032058c1a10c8d009e00380b1030e009c168881f007e27f42bc8a02804f009c00342d1800e207c003803f141e001c0ba846909f614a407e803f034220344fe92b903121804799418781fe1fd400340b1800e03fc37682d106ae061c00386f501620e321d7c4d714250e3601f87310af2236a1abc0070dea03fc0d086ed03a60b4492183570646205a1abc38d06ae061a1c6c03f11b90d5e01f83570312235a1abc03f0c06238a168c03f1189079637a897e800f1bb425481ab000d))) (q (q (ReplayFast.packedGroup 6 0xd404e80a308fe14643468b4f10e20dec1b7841f15e2096c3008b5118ee0a6c116829d03aa09943448583267e07c41b082131a260adc17242c3889a0b0a0f1c3d9067e078c1ecc6f301460f64840846b17050f6605186f3006a11641ec8db506f610b46e68183006a11e454e88ef032a165455284cf180e2a5a23cc03514ce239c611859514d2133c6038a6488b3027401a925d085a3734103442d806a3a144ad40a38dce028a1f0cb1d1eda25f2051c0a316b6028c04e8ff51fbe053c2678b7687bf3f7c0a740a381460f7c84080bd121d0f7e0518035017a239a051cb030146420457840a3806a294c01a80a287bb402c158433fa1022e82116c4c10d0219f420e81fd03e2402c1328db1264904860ea92fc813b068c19f8ca1013a0484485409d867e068c650809d024208b40e692fd15c508b60d1833f02423c9c3db822d12e50f6601a8a54867f1bbc09081a3006a10b2042c0f101090ca604d8e4083ef0d0404d82e706960bac15a82b303ee43848dd807504260ca414e82950afa45220f1c03514e10486379833f06f60484377891e8243068c04e833f0dce248422c8f2703c634243da818108fa1464284868d103a1eac48083d91d9a098415a8121122a308c48b82f706de18048248f9686df1eec3f487b51f92439c8598d3882433c9c48087b51f9206047b288ab066a207440d8819013602fc09083e1122d04860c08f270f6a142423e868d0f561edc7de86b51f9213241ef860714160f7487380cf0241078e0f183350a3200d40ea8c7712010cfe19f809d0136068c1b78c090dde3c9c3db8f25254626321b7c09d0136302419f809d03461b9c58781a31e4e026c1a083650f6a3f240c0847d0a1200fc34687ab04b61e041ec8ecd05660dbc10187cd1ec218049458c2b21ce14c402e8675098e139c277917c86df3b34159834100360dbc00a804b0282039c21c82eb251607c4615433f813a026c6048035067e1bbc538433f813a068c26480350a3e1ed43db8fc91e4a16744aa81250d5a1784335866720c20da41a086e705f200fc539884f10a629447668203056a0acc17b86012376050436590e725160bac19f86790b0e07f43b5854b0b6e1f1a22cc03511cd0276373809c83ff0b546cb409d88b207fc23c809d034511e60ff84590346132401a8a571502455c3778a7e83ff11640d18479210207fc5974479834600d40ff8a5488b3068c22c848908f2243a090c6790cee048489d44798dde026c5ad839f03023c9c3da8fc91eca2d6423c88aa891313340d14479866a300222cc1a3099a13244be812522760e7e01a8a60868b04dc22c4129825642fa042c3a9111500d601a808501de00fc9b38910806b00fc0778035169504860908128814304ec9c293711efe0baa01ac0ef007e2444042883d010a07041a280a10fee00d40258155073d02860778085007e028223ac03f16c1102e23f92051eb61a221a2c34501de17d21e2c68707890df628d844f0b263b221a2c345007e0214077837d03820554884817700fa102c63f818b0155102e010836d240a05121bec87720b10d1604280ef0a321fb210bc62d1d7903be077808482d34664042c2170ff21edc792916902d20214485426784ce368a12fc5bd1ed6097a199c47f19910b0e89884d6842f05a446541ff825633520cac7af093a165201ac461032a130c0ac8034832b0394585819482d307fc0b4837d010a162a0ffc4ab02d31bbc0e3938702d202148cd817f0ff21edc7928f7d10d62c7406f8831034505a60e39387010a071c1a280e3058610ec4c6897d104625cc98a80f381be068a042c479092e4d6423c84970f8612243fc87b9201a134424b8479042e146401f84a103ba12941a38ad3010a12340ff8ce10292056c2538d510d5203cc20585031f5e08542c1833323c24c842e08475019234dc0b48d31047e2b1a252c519042e1bda250c49708f2085c28c84a1068e2b4c042848d21c9128624b818f08f2085c28b8519068e2b4c9c380e304c2044425c815b25160a6c61582151eb202e408383f6892f085c01f848924ba2d2a244c217095511e601f8af3042f1bcc10b445983ee0baa06fc1c7068a037c8cd420f9e4a1d9410742af823e0abc1734453823e0baa10bc6e706f61bbc28c8216883f11049d142c98ae20b2220ec09b23d9103e0038d1a87ef090c8e243eb8486471a1f1c09b1ef106ae01f81aa830f00fc0c3438d8c821f521b5c09b01d50d6e120855286af026c8fc434b81363e0219cc03f19b50cde0d1878e866703dc322433181364102173c09b05cd0bae04d82ea85cb026c17242e381360b8a197c09b06650cb604d832e86571a74894425b8136096a060c71501360302194c09b26ed0c8e3f8813e863f12dc20742e98a720f8a037c44100dd0b8624284ae845f08bc723403380663102164c62d0a9d082610488a085630b244014217842e0ac417082e903fe13b41a2924705663d440888261031e145c17b82ff21ba0a6c14a84c502b630ac2c392651a5e3d643eb842e85ff03cc025911e85ef026c0fd803905d50ba610b891f121e1fe43db8fbd1e4a46447f5849712290b8610b890085a31aac8a342c384863a6406c42b19196085e1a281c70349083e04d818326ba0abc7a641a581360d920ccca0314022084502409b8332026c19687fa8333026c195832d15e5) (ReplayFast.packedGroup 6 0x22405e830514060654502400f8326283a004c0170376031c00b800903a22e6400780c7002e00240e8804b039a1b9c0bb81f6801f031c00b800903a22e64063801700120744536837b009606040428341233e0acc0888f5104c2002400b81cd03a2031c4c4817503521a345be888504061f347b08295156e30ac007817103463fdc7f882df1ec60e2490491ca82e311f40b8838516e2337c5c341a98012005c0e880c70dce2e6a042c04b018e02120b8c44b0b2632da0a5c6070385031e025809d040e05d400b80c7068209848cf811105ee0acc7fb8ff103f20b7c7b1829b2396125490440c78096052c103404b8096005c00481d11411012e0ba80170012073406386e70096285c0ea89d48097012c26881710096134428f87b71f7a1ed40d48c2d075e28520d4c4d10a3e1edc7de8a331486464450c4171938a093c4e940c7941a005c3738175018e0d047a88a0f233e0acc41c8a0306f6080c7b08c230c02276450281e319be164c50040c7802e00240e680c703463c9c3db859d02e225020bbce39041d05d605e80168297005c00481cd029505c60f689f0814706a40b880a310aa2712051c1a91431012e4a1893f229a2542004c3650682012c00483350dce1bd412d80a30459012e0048365066a1b9c37a834103ee096a004c1770dce2194004813b026604e40fb801705ea02cc0384009802e1b9c432817501461bd407586e126f600240bb81f9041a007c02582432646115c2828908841b005c9bd82f51a2505d600b817526f6002443282f502ee1b9c37a8017017a02cc6898505264624220fcc0e7041905d60d1886502ee047c37a8a090dce005c0fc8175141a218c4f841f983f22912133c37b089e28020fcc4c913f6290c8c0859d0f6e478c05e8a3282ef0d9419a86e70dea21940bb81f9014608b4075425b82e228220fcc17710ca0d9437a81f91411093e2ca89ca845b2e64107cb55041e1cac13841f9866a05c20ead14d148905de00b817d02ee054c08280f70397090c1dc4027804e464a0b8c94113864e0c4fe414b818e027200bc6ef002d04867cd8ff0814f114c85f40178dea029c09081cb0dea005a090c0a7141903be0f882f719a5030631c8eac817f20a47c98b14814f1bd4053407980f22ed2053c8d5014e005c060820703e20bac08f8b550d2602fc9308fea8183235400b81f8810b1b9c07540178de6005c19080a725fa0d047a8919f24ca044415a82b3018207548e982d1010903061ab92fd068a0c841a0919f056a07c4004817302da1d7c327914b042a16ac3438d190df60e1a00bc0170dce03ac46a401791aa027401a80170182048200bc6f311aa02743738321014e4bf41a08017018d02fe349818303e2026c140825722ea1c7417287632319028632d864d08623eba048c2eb022e0b92042c0850a7a012c2fc840d085d02160f88361016e4b1c04885f9234a12548f482ea802f467c1309057002e02846d182bf09ea15042a4808521c203bc14080bf214d02162a28541010a084c314904a8143008461c919f04c2004c0c88153022e0ae465f82d102f20e1c80580a102e103be0fa81f30c1d029e11683630dea235405380ef1235029e46a822d03aa246c103809d06820304053402782961cb48068026845b1bd448d88d525fa081a102c3c5272107e637381f7840e03aa0e5c2071731037e34989411cc6068c41c80de83534a144e141a5806a03aa0c9c33d13850576073804b0f99051e338891a81eb415c14d82950b0e30ac99f80191721005e0c9801d04cd004600f801700224da206ec44711b9029e13091cd1fe23fdc7cd804121ee029c14040c786420d048eb40a1842a072a03fc20700fe02741a08d090276026c82893850142051c271836d1a9e4382060c3410222414203fc6f300fd029e20880a680ff146401a807f03aa081c1a081a480ff081c04d8341013a00d4373822d018e01fc0d4826d018240ec1728ff103f20db41ee40c1868206a413682b50566030407a830f01ba0db40ae849b0d0e0c3206ec34103ee0d84186407f81360d041b2821301ba0a1c135826d050a01fc15890450696402a06ec213042a026c8e683131fe23fdc15a80c105be0db4020820521da327a063c09b018e40ec9bc82e4818f031c0d482b505660304187825b05d604f412784ff117a182418f80dd23761e24344424f806a093c57b858f0d0e05748dd829d0c02078c1bd41a98136473414a8ff11fee038406d82dc818f031c143826b04da0a1403f833f1ff206a43048135178a45541f1433f81360cfc81d82e507c61254656433f850a0a1c03f826b013611fc15980c104b60bac09e9045178a014c99f8aa70d0e08ea12dc2df16e5031e04d847f239a0c4c7f88ff7056603041b6804123760a6c300858718564cfc33a80c71fea2bd4267851f0f6a3f248738b02845b026c1a08ecd02223fc47fb836d05be080c8e585c3017a15a42fc42078dce028a0f1c44d25f634e2051c1e316b2028c0f18207045a1bcc04e803504b629e45408a7d0d1a176c61188e90d6629ec0e688071fde301c28d8a7684b70cfc5d98bbf089a176c29087b71e4a096c4b7433f969e0b0c1bd422d873e06041f0420783c602741168207039a243a116c6f303c600d453081e3030225f4268814b202e1fe486680cb045a2d6a12dc11f0bb2126a116c7b5066a)) (q (ReplayFast.packedGroup 6 0x22c3bf444780120cb2217ce171b9e0b546fb43bf89da415c18e435180122442199c475143a04744e642db807e00d45d18bd32102081a133c8eb089e23b20ccc64d06f5064e01f8a0481e718ac226844701e6064a0b8c6bf03c504b61bd8193025a11040b841939f5a111c5e54171800e2a7c08e8bd6825b001c54d8bcd023b04b41df811d229a00fc36d8a0e825b047417c8488823b00fc24b8a0d05b61b8c420803f092e283416d867f0d4e001c1a880ad106a070c1bd8171066a1b6496d8601140a111c29087b50f6e1f043c8859d20624d5c4ec811d140e32d4217866f23621354348868f0bae176c245812d092905c61bd8841007e125c50682db0d4e001c1a880ad0386064c4ec81df05424d5c7e881710fd61f845038a05094605fc19984db2439064e01f837b000e0d440568497141a2354420819305b6070c08e8a07099232d421791b10fd6136408f863d0c961e7208ec00706a202b41bd867f007e30d45008267099e146c3dc878525aa4b6c3008a05023a066216dc00706a202b401f81c3141e204c03f82db0d1a33a40ef84a108b20dea250c5af0d1219d481484cf14022f9c46a4497864e21020c9c497007e281c1df803f0386064c4a0449790820efc24b87f503860bbc03f8800892f1b8c3fa81c3092e1fe43db878b05de46ac08f803f06f619fc96d8a051ff2126c2238a0306e63f0a24bc3270fdd0b6e19d82da892b32343e2841a89130d4419641338266008a23cc03f12a1115e33f9134838700240e1845688d7134462c44599fe618c45b341c3807e070a22bc09b163d115601481e888a706ac4ff43619482181c51a40df85ee06da063c48306c1028e06f80a30c76031a218c035015910be793866f0d6d10b61158e76802b19f43408271045a1b0a007c015001d03be077800e883f467c00743418682003a206cbf7001d0046008800e867b0cf4007432f865e003a1f2c3e5001d0d5e1ab800e8397072c007438f871e003a1f1d28b001d0c86190800e863f0c7c00740b7816e003a1f0c661001d05760ae800e87bb4a8400740a18142003a1ecd297001d0f16932800e856b0ad400743bd8ade003a1dccc39001d0ec67a0800e875f3d0c007422d845a003a1cfc5e9001d0e262f3800e84fb09f400741f383e6003a0fdc1fb001d09e613c800e864f0c9c007427384e6003a13ac275001d09de13b800e84cb0994007426384c6003a0f8c1f1001d0e1e2f1800e86df17cc00741f583ea003a1b6c5eb001d07f60fe800e816702cc00740b98172003a157cd2d055e30da1b5c5f7001d02f605e800e86cb4d6400743639d8a008a1b0c2b106bf0c3434441bb837638bc71a82cb1c610d2e34d91ee802b00548bc4345802a41221a0c01526950cfe00a84a6867b0054310432f802a1d62191c0150ec10c4600a8310864300542b9431f802a2a8a05bc015016d0c3e00a83bc861b00548054305802a0c8a17bc0152175094e00a825285eb005487042dd802a4d92168c01526190b0e00a92c8856b005468942b1802a0d82142c0150df5036600a80d88503005430d427f802a2c32138c0150f7909b600a904484d7005481a4261802a3ffa12dc0151ea9093e00a87da848700547ab422d802a3caa10bc0150a95008e00a8022827f04fc0a180412409083e130800e841b0dec9348b68840f2a1401f89ca84070eb42da4085810a080c1698e22840737f416c8dc883ff075c042860d149e0b641698dfc810b02146d241f7801206e60dc89d883db360c37b41e3801209fc19741df93fe0bb44ec41d59252249a0e8c1cd192a33ec1678cea839b07346488ca6839b0b1c16a8cee838f002437b41c3813627c20ddc1bb1d2a0b1c74941bb85aa0b3c74841a99c9a39cc1658e5a833f1a5449b819f088e24ca0cfc9371261065626882ef23ed064e793900f0c910626140800e82ef35a400741758ee640343b78fc91eca1ca4871906a80e3172c1744021a3ce198c361401f9aa63a1c11b8e2a80370ec46bd4015802a0026004800e802b0054010801f003621dc01f8070816b369c6fa409d8c0a3b2c175407f83be41a2007c84d15fa01fc00789eb007e2bcc04e86ef16021b9c1b68b031202073405a407f80fe27ac01a819280ff27ac01f8af30dde05da007c00f13d600fc3738af2801f003c4f5803f15e602740ba400f82ea481458089eb007e2bcc03f8b0312022b8c9028b0113d600fc57980350312217c00780b58de60dec16180b515ed06264f5803f15e624040e381cd02ea06240c9cae3001f29440078968831327ac902803f15e605d40bbc07f160105d64268afc82e3111c0cf835e82d307740de40a38146031a088cbcd007e28ba079c03f1459037e06f8eb91d7e18bc76040df81be18e43198ec281bf085c75d40c7987618dc31e8f16814718d431f8f14810b07fc6cd404b859e372200bc1f90535003e0c08f6c80131bcc377804b001e005c0b48a0d0012005c0078169013627c400b800f02d2021406f808500121b9c00b800f02d20c8450c883b128612cc0794085802e4664007c00f00971b9c004800706d62822007c0090642081c50680090dce0c84103809b014627c400486e70642081c4fe800f06f6012c0c489c280971a4c00b81cd00121b9c1908207141e012c1338a01262a133c8fe91f5034616543dc8675095a280c3c284548097) (ReplayFast.packedGroup 6 0x24e08e89c2806700242d281c30ace026c29d80931e3a33442b185370d0e16ac2d481db006608240dc421d859e33b2104c1d119a2087473f883303ff23dc9a04033838633440ed81d10136325c72f933f1cfe06e410492070f4a0d2c019837b075618c431e8e61084a389a0edc1d10596129c06181df267e0b1c01f83cd1c5905a61a780ff02a1024e2b3853b0a6e026c0e182cd06360af415f83090032024c32885a7114d024e29d85670636026c0e182cd057a415c15f809302321594343849b0be2070c166809b20ae0c9c009801d0386001c00480bd03fe1bdc28283550645024e2b381c3059a0464009800700120c9c37b851508ae1a1c2d585a9012605e426381db1f3205a218dc1c30136312c15e82cc85ff0cbc1bd42cb85aa0b2c25242e7860e115a149d38d14c5074e564803f13c107161ed860708821ff484e40219e7600820dfca211436110450e41b386f62674220899a82bb0d2404d86a70652188c28a820f063213bc0d9815d052a0ad4109867f267d06ce04d86a707c2002437281d882c30d141b3410f89c23a0a062c2e5065d01ee6ac842d1d3901862e785c30311013e473811d122100ee4028350804b009401d847f073100ee01d80250012010c23f90d1090a02f4027920300f601840a081dd18aa30846348c6d02c208f4463406180f6009423f804f240609cc8688485068202f400480430ada13bc25c817b03b2031424284b509720bfc030407b804a11fc0279203007609cc8688485068202f42048f9b01360024021856d09de13b424184b509721bc4584807b269a071416f831b1a1e3374618810f00c232c4113879512ee18f43f2814d052611dc68b410f8b0630a4372837b051e18f407f8d1680f7026c277847f090a12e40a081d305ce01ec062c25d0b0612040df407b89de13b42418485096a12e403081b31149013e012803b08fe43442428341017a10247cd809b00120fbc062804f00a601ec08781dd0de225841bd410f89de13b427584df18fa318461f8c69190231b41128696807712dc69740258076026c66e803b013633cc012823f047a08946858cb1106630c2012c463082a00ec0f88009021e12dc0128ac50bb62c6c565402588c6043c01d809b06fe07c420a8c73007e09cc148802513ba31242ed8cc688c700ec04d837f03e2118c679800908ca2b3401f89e488cb08f4618874118e5118e276803b0136137c3618483045a168467f44158076026c13e8d0e8423084402387130e950dfe01d809b0eb610541bf810718e50dfe24284b506fe0f4220ac47f12310dfe03b82b4807700ec25a837f07a616cc98c437f8c2233fa087c41508c611941f783ad090a12e41a084ab00f64d440bc800903b209cc012827904fa11fc24291e503e2343c6808559021e1f743be837f005630c2087c5bd0012177c66e87e5021d12ae13c8009082a118c23281dd18e5105627584df04fa1052254c3a90122045c414832e894b391464980c285c70b8c6d9832e87530bac58a832e81e30ea4078843281bb037446f408f8f4a023a24ac6872681124641f89f28347068c59e4427907e03ac4f9435d907e2c7a197c83f0de62c7a18ec28703110c168bf90c107f90bce26786dc85530b1436740bf858a02fa152c43d1b5d0a4607c8f1884eb0dbc197425fa41612420bac17506b9097605280590045082e142831a83772d9401a89fe821f249c01a88d88187030c72a8829000e0b340b88e510aae09d466881bb041618ac31e86310c7606a47298e4f04b2392c12e8d3d0056043c3a9874f0efa3ddc1088d8901f600b421383ef0f19043e31d8e4f04b2392c69e802b047a18c472980091b8e041c0ee815f021e0a446c487490421043e004824d0fca043c4ed425d8012041412f420b905209d40dd8cd1018639540b88e510aae082c176823d1a7a0aa42de874f0ea23ddc3d982110bbe384c6c4420b905209d40dd8cd11caa05c47288557041638840b88e5105e61f643ef8f770eae08441528d8906a60a34724420b82e239442de82f30fb23e847bb825d000a082a179c1711ca2002479886af065a0a9c17c877b0e9d097e24a8dc6839b172c10b40c3905205c46268009058e0b54166827519a206ec118825f01860cb417c81cd060a0bcc6c880f91be50bce17986f8860b3c646638d90839b20a41668009065a33446f88275000e0b14315863d0c621bdc7678ed30d4e0c9436b84a9063a02cc08381150609030e16a82c7105205c46268cd104ea06ec118825f094a16f46f8855b039a1abc2ee863d1d9e1aec3608f210186041c6f944a58ab61f643ee8f770e6e084490a8d9117ea358a12fc82902e2313413a81bb0b7a3344118855b00120fbc12f832d0d5e12942b0425f9052001c16a82c7001202f425483ef02e2313413a81bb0b7a3344118855b05f20c9c19286f70c56177c12f87dd00061cdc45f44a983b237ca253c4a705aa0b1c67844a799520b2c64942cf99fa0b3c64b44a58fb21f747bb87371e36000c12e44a39e3a4462250c00912fd125e19386f6892b05cc0ee448b84c21b62133c489271a00fc52541d5800e075408e826704f512264e0811d13b5076e0e1800703b6021223ac2c103a1012e6fe804b1bdd1096289842485b3026c185811b05750b4e1698dad1ce60b5c72d42d385a6370c16a8db885a70b4c16c8ee488b3)))) (q (q (q (ReplayFast.packedGroup 6 0x18ac06a8d75048a092c7458f03197a365407e8e0681ab001c0fa80b91d5e086c05e862b023a0ab43a986fd024e0354781411d800e02e475780bd1dba001c0f8832f03ea086c31582ef01aa3c0c08e8316824f166c08ec007075a0ed41ca8ef6821f0aac90f873e81bb03e470340d985063bb2062c00700523bf43158f030cbe0edc2aa822f01890356003821b0c56091c74580491f2103161438e8a8187001c3ba40c1800e381205bc00710520312057c09f042102ae8858e9a81373aac7a78eb08127001c1d440798f4a008a027c0ff0862190a00dc01b1af23c2c1da8f0e8037006c6bb83b71e19006e1d9801a800b035400280d6805b00b431e80c0805b3bec31d8eaa801f01e402d4007801209e4003804f0136076c572802c800f013c055800f088e001c8798ad2809f02ac04d8007012600fc223804f034a00d43bc8926809f013c055800f000e07b4049803f000e2d9404980af02e2003c06180b70e020cca061d09b072102de0c0803f16ba419c90040af8402024e4ff80930156111c9b3803a815702ac06183270dde070c36d80b7023e04ac80d80ae81871bbc4ff80ab815600ec04d81ab007e0c9c37780bd0dd61b6c1bd8643053e0d643bb8fef26be280a055c11d007e270c01f80ab0dd60dec150803b108a2762055c279038600ec05582d919a102de04d80eb034a03fc14940af8136001c1348ba717be069416740a581c600ea041c65f06f501c6038818310d101c60b289c680b704e40994057810e4692019c2211ad500b60e18007057d003e13c80090066026c0e18687005a194432b85ad0b3e1bac196825b00ae0b3410e9129042e003c01c810e80af002401686eb0b3e16bc328832d060e0e3a016c07100b600b4193819e805b01c402d811900ae16cc3438279001200cc003832d0dee0b0c185802d097e12e404180a5056a01d402e824c814b070c00381d9015d020e0e18007017a10040ec81d5085d00b608c815b25b60b9c183830b000e02dc1c6802c80b701c402b85b30d0e09e40048033000e016c1968c530dee0c1c173808321ba3e6426384830841020e19682e70b660294041832d09be029406c809b01762b9427f80c281b34b6c2c440c38386001c1268173010e02be0ea847b085d020e183830b061216cc04d905726fa131c2148f990b120a5202dc07100ae1a1c13c800901361b0435d86db064e016c7c980a480b70c9c04d8f93064e050c28b84c70b66168c02d912d02f221141d58083015e046c0c68022815f070c00384f7274a108c0a382d280b70c9c2d985a30186026c0d285170286070c00380b9017a016c08180f9020e09341698589015e0fac19a829f032a27fa02dc517098e036402d82d9036d016e0da805b0411030e0e1800703ba0212052c0070aea076a038c0570d0e09e40048033024e029435f86c10d761b6c04d80a506560ac40e181d1043a131c16685b30b460c9c06181a50c8603740a882651be201c408781590c3e06c403c83aa81bb070c061809b08a6211401d40c3843a0d3c06140a5838608740e882cd0b66168c003832d0dee078c16180a50d060c9415880dd03ae05cc126858905020f9a093c1c304f20b3402b85a3001200cc04d8007024e053427186c122520cb437b800f0649049e0e18279059a002400380dd02da075a06ec04b0385015e13c80090386026c02b84470d821b6c06e8127097e044c0a68cb3039a0aec061c16901fe0b2c06182c71ce1049e13c80570286037408f844706f6002434380330386026c0038145037e0874093813f040a131c2da817b07420f0c0ec80bd0386001c668812d03a612240798cc0825b070c150812d019208cc0d441bf828a09e402b80dd023e111c36080090066026c08b91e7196615040df82670582318c47b42c18386001c0ec8c8718be0b546374267800e074c2098266837f479c2a085b50d0e102c05d414584f2015c06e80330d0e111c04d8517024e04fc2da883d0075050e0e1809b08e904fe0e1809b0a8215fc8f381d0824f04fc0a1848508164e4206ec033001209e43438057088e1b0435d86db028a0dec0e1809b000e406c16682c105c20ba428b81a5040a15fc0bc85b51f6e461c16980dd017a03cc0578a3b06c2049c6dd82ef037d0ba6004827900ae0b840038c2503b50b860e182cd033f026c3d841458386026c2be819f059a0b0417082e90f620512174c1c3059a026c2a282bc85c3070c16c82cc833f35f42be809b02b2045465982d9033d07360aa834e833f070c0cf816d0095067e08a84e9088e026c20591e482b3026c7c981c303a244a410e81cc80af00240038057092d05360ac81551965015e34392d500121a1c13c80330dae015c6be818f013615f405283bf0f96053421d8325000e0b8415a834111821da40cf42e1857210820a6c18f01360efc1928515038600b408b8119230e0b4a016c1c3000e0ad41a088c1005a3c6416940a5801e0c2434140578dae00cc3438056813309ec226820680af35f404d8515041e053496d85d101ea120c15c80a501320ad402b41458c52144c29a84f6821f043c03882e907ce0b840a24071a61e4be40388142859f070c0c182cf15123c9c7a59062859f070c6508eee812700fc049421d894e087215fc1d70095082621583aa8097012c1658dd3058e129c06141db8386001c0dcc1d70109) (ReplayFast.packedGroup 6 0x9403d800b0c7a4b041bd402581ae031408181f7040a043c2c18ea1065609cc2b38687004a19a43288c2926810096750832b004a4d02096c631031d035e06281f70206035a087c5bf01af043c0ac80d7046e04b20acc23d04620592087c08302b208cc05140c583ee03f406285bf02d1031607e81f700020ecc06e8105009a18f41bd80c50cbe03041d482290d62043a062c00101fa0ecc06e8105009a18f41bd81f70ca205c4062827302d305a41188046818b00042dc80fd020a013431e80f7018a034405e87471c361d340d287df07e90ece07e81f7075708f4023400b81b20afc00543a99bf205a2154c65705510e86237829286c70dc41b143918c22330c0bc438da06642121bfc3a105250d860fe802886bb0c4c01f89cc8633251c01f82fa809f28e401f8318801300240274099801202621adc009084d0d56004835c80e3002403841b3801206ca1a9c0090921081e004820684f7002413d40f3801203ca16dc00905b50d460048452841b0024106411180120442076c00901d903fe00480fe833b00240ce434f8012190a1a5c0090a190d16004848c86670024569432d8012488a195c0090af5075e00481d6865300245b54327801221d2192c00910e50c860048bd2863b0024542431b80122f5218cc00917b90c5e004899c86270024543430b80122d82184c00917ad0c1e0048be485fb00244cf42fb8012266a17ac00913490bbe0048b3085d3002459f42e780122c7a171c00912e90b860048a6285b3002454442d580122a42169c00914b10b3e0048958859700241a742c780122d92128c7bf04a207da161c47f004a3dea160c08905250afe115823d1cf5030e06182bb87ae0a4a11ac119022608d2156c08d05250496792812520c2210a040c08121bd06fe3d78441037d0aae0048445087a2f3a154c65b018506ee00481ba80930024024429f8bb60002149c84705250a563008160852700245ae428f80122da20efc00903bd0a0609380d7076606a213cc009190502fe05f820f00520c8432b86888383070401d4269801227fc506864308a60d643b787710eee3f247de8fef04d24aac52042698ff24ea44a841b9801206e205fc0bf065d099e00489fe800715547da87cf0fa23ddc39a8507000642b2125c2870051027633f809c848f002450d8035022109160048b5e8487055c7d1413182a604c40bc404580124a74226844f008902b600480ac848314e49a1409b891e2e6a003c007013500b6003802c8477001c254407b800e01ea010c007004108d600382e280c3001c030420b800e082a117c00707c100560038014816b001c05a4221800e0aa2077c00701dd02fe00380be843b001c20f4211800e39b2104c007081900460038010840b001c11d4201800e08d20fac007212d07b600385fc83c7001c6b341e1800e334a0eec0071051076e00382fa83b3001c9a341d5800e0bd20e9c007162907460038f3a839b001c1dc41c3800e090a0dfc0071a0906de0038f00836b001c77c41ab800e3b5a0d4c0071d5106960038e00833f001c3614195800e364a0c7c0071dfd06360038eb08313001c7824173800e3b7a0b8c0071c1105a60038dca82cb001c6a04159800e395a0a8c0071bfd05360038c70828b001c6174143800e33ca09fc007063104e60038eda8267001c770412d800e38ea093c0071d5504760038e66821f001c6eb4109800e3a0207ec0071bc903760038d3281b3001c76c40d7800e356206ac007062503460038dde818b001c6c340a3800e3a72041c0071ac901fe051808280db001c77d4059800e063c1a38318809b001c7014049897a27f2023c0071be900ae00387828003002400087248053001c0c44001800e00047838eaf005618dc38d8efc8003001c0008e8b0052011c12380071a1e344424a4047800e3c0c07e81071dfa3abc31f802a8053001c000831d1d1500060038e07020e001c77e8047018a365475781031aea089c05e8049005239ac1398e9703c21c143a78001054600fc76e82ef107e07c44ec4029844e0134014806d0e0a1c1c7d087350a5501260038722805700ac1bd4047800e381c0038f03008e35d475780c51b2a233c7d0874f0452042439d8efc808f001c7578e07000e03146ca88cf0e861db41148577020e3bf431f83b70b2e1544784402b800e00ac7574045807e289a015c007023a35d40228ef700b23bf41d9802b009203540628d9500fe001c6ba80471dee3bf41d9802b0c563c0c1eb865f04821cfc14782870c2e1c147768e9715ae1c3c04f810f0676034203fc007008e18ac3288f070832049c39f87050e1a1c2c38787c90f361d5406b86c70a5e1144155809f00fe0d4c06c8e96818b001c06e4059800e011477b811d1aea197478186551d5e3c1c1ad8d950202381a022c007023a35d4022804901aa02f4688805900be017409681331cd603140c441339efe434442b8f5e825b001c38d4059807a30ac10c865f0a6e11bc1ca40458092035456c80070cba00f475786511e0e3bf408e8d750092035400c804500b20d9c6ca84191566049e00382331cd609cc99d8e96823b001c3d14049800e3a2c02487a31ae901260038049044e3aba024c62b000e01247c88eae81ab001c06a85af1e0503f60038e0681ab001c3d180071aea001c06a8e6b00523abc10d862b05fa42b206ac0071d5e)) (q (ReplayFast.packedGroup 6 0x2dc84e868b041e0cd41cd813f00220f8c040819108b216b411c40bd817a00ea071c017012e023c4308181003600fc071808f01f602a401d80bd022210fc965818107b610fc88380cb075d044601f824481f700ec00b8097011e21840c0801b007e039c05b8335075d038e19a80b78a5a0ca2054c03f0615025e2218017807e023c00b901b023e05dc122844d263d005e04780970c56005a04bc67f25b6025c7fa8ff905160a4a04bc1810a3203cc454408f8a320142046c51b01133fd414940878262008a03ac293260200ea02ec5b30525016e01f8247040d00ce149846d0075007e00f80331a8e08ac7304033843e00ca028c03f03760152022c087007500b60168000803b0074021804521da3e6a022d0d1008615b469d8ff7003a3dfc16f8045033e00542d08274808b3dfc00e856d008900762b680431a760072017ce2906f5007600a8688801f00dc00e800f0ada43447bf8d3b09320234090400f803a00dc0078499072600bc028400f9c36038c00e8037001e01460448208801f014403a801d1c36435c280901b02ce14a4010816f00b6003c05b827f00a607dc0a3910e80a300dc1e488fd072a140429d81d104420d5200ece1b006e017407d801d0726014403ac2630051014610487a7011601d200ec05d1c360074028810300eb37440fb4051803a01447f1869b2035007607d805d006e082407d805d1c36022c03a8105056a040c2ff823b06f600744f4405181f6017401b808f21ae025c104802900ea02a41688050812f435c04b8051020a040c2ff408f80ba00dc047809585ca2c1c175408f81f60cc480d8ffd08fe0cac02e80370222023c03b80950051023e34f8037011d0446045820881f7386c071c36f01c5017670d856d00ba038e1c4835e811f0c34047409584c609b202ec0370ada34ec70d819f0d3e0d7a02cc6eb0b260dea013c1ad004d01162d08270804f06bc0d8824e803b0a4c022844b0221006e506803f051d00660e7803a8007099400140178a32071a009c1930615002e0fe836d0051000e030803b002e004c005829b121a0d240018105020e10ec19a86e502fa06e417581688007004c030800b053200ec29f8545005202841bd831f0b8e434c00c810310661dfc10d86e501e6000a00cc00b0076042c03080290b8e434c009890d05360a6429f854501420dec05980b9063e145400b86d5003603cc0eb80c90032008c109824303ee338c1198c9c803300640a9907f0431006e37280128017004c01d8029012a17140308b39051a0934005401380760184009801b23720ad200dc18d0036151429f8029045a071a00dc01b0076004c03082b515a2024a00dc18d0036004c00b803b00c2151429f8539005216d418f82b501722b441d28d3519ed006e01483870a8a14fc0e5803b00c203ec14c810500260ad410981f7038e11b40b840138052151429f801900261214116838700360a1400e81a51f290076014853f0a8a08b41c3801d0a46071a00ec0290032004c2e2801b04160a1409f83350566016429f8545045a0e1c01d801700c2007414c8219038e13e429284a30216018c625883f05c60d4c16980270345007601485c5003600640098285027e082c159811900b214fc2a2822d070e00ec00b809501f2071c19a84f9189605ec41f82e306a60b4c97381a2803700a429f8545045a0e1c00b81c70a32024415e8150802f00ec01485c500c2151429f8039002e006400e8485022a045c105805d01c6006c7ca80a1045a069628881c681c70254081829b01be0b2a00dc545005214fc00b822d0142079c26e805d003200e42e281170416044c242803b0b8e01840e38cbb01c60b2c07f8297053649cc07d867b00361a1c2c440e381c607241b1405d805217140308b39007614fc2a28029002e045424285c50a2a1014050837b045a171c27b80190072045c1058335069a017404a80f901ce1b9407981a480bb0d3419a8029002e04542e284850b8e145427b803b0a7e1514202822d003200e408b820b00c20a6402e843b020e04140d2c11702261b940bd8505026a012c0b4c83f02d1017629f8019043204542e284850b8e145427b8113003a018421a805d0349079e2498398834b1454372867f03ae49ec2c4405d810e016c08581cf0a09005e2a28061007200ec0fc8299034a005c1a482b500be017428a867f1ebe10748f241cb845a00a20d2c0290a8a14fc1168061007200ec0fc82990a7e14e40c682b515a2017c02e8213034a144404986870b6a3d7c12f8140834b071c0c6c387005105c6120820082a30b341ad40039bce38547088de10006373a04ac39f17e9024e12a820103ed01e62c0857d086d01564e1803f05c1014605e8105005202a43d3804d005202a405e87a700a20dec05c832b00f237ac640863f00aa386203cc32b0c7218f46348de900ab1a1c048807880a305440b880b9065616bc2d6809500a2015434380931ebe07820a8c0bd020a00a405487a70cbe083c14486e3001205420b8c0bd17ea041401480a90f4e4dec0e5401b80360aea0b4c2ef05d20b8c23582d282cb085c130912882b30d2c103412d9b06071a087c3d3052503ce07981110882035e184803f1469031606e80c1076a069203dc6a103d90096012863d0c5e0632012c12d024d002e06b80c5020607dc102827303ce043c000810701f2) (ReplayFast.packedGroup 6 0x6e41bd80330392018c04a86e506ea132c2ed843b07b64cac1ce8613054a2bb4071811f0b2608840fb409586f6004401f831b0dca4cac1834063802201140e781b900c60372048c37b002200fc18b932b0dca0bd2031c01109f21abc1bd81f100061ba414f4045808a02cc05c803b01c2037401181f10121011601c801b016e00442ff809d00c600c402280b10de20dec2ed800104fa0252068c1bf009102c601f831d063202c45bd40b79b52004204ec09d0022073c0908011016e06e41bd829f014d02de008809d039e06c4376801b03720dec37281c9007e0c2c21d85d5014a338405b8049065a060c359819d0ffe11f48958120816f13e49388c4f0066073c05c8744814f1bb400d409d80220294046c1b10b3202cc05c82f680bf01241b2801a80a30d1c10e40398dda004201ac6e50021005e3788011806a005c00d8011007e023201ac039006a07440538039007e0b1c028818100be02740088017003602dc19a84c91a1205e40a48157219a0bac0658230814f005c00d804900a2029c06882af007201240688131002e006c01f8011058e025c264805f0dc64ad40bc820d02ae0d02068c0170036004401f82e70dfe0b1a053c03503a200e2046c2e702d60b1a02fc011023e06bc1b980350072074402f8167046d017e00884c9014d011602280dc806b00fc00880170036132c64482e7022e00d40088f270f6e3c9400b805f22ea0232053c05f002e047c0a7808d809205740e34035822e0044265801700363224197805f011a00d413c408d8022132c00b801b19120cbc08b8039026202cc03e802302ae05e408f8089a17e01ce05e812080bf00e403980b300bd01f609b81fb05d501ce0ab807302f5017e9bd8023026e01f40be40178db6045c00b812102ee022200bc011022e3c9c3db805f0dd60dec3c5808d0a66005c2ea838906de08b41af83fd02a1005e02f811700223c9c3da8fc90dd60dec2268051030214cc10786a10f223d9401f81f500f60ec419a913f034e47ec25880cb06521b3412386010026174c00b8439042e0dfc0fe80a6811b045c044c049012e4534028407b89c213c40cf405f802200fc02f812b05cd017e075808d01121bac1bd803900223c9c0d787b50f6e0dcc792859d1fd601240bb8121089a04a40e880d100f60cd412780f50196017c0a8813f021d017e127820f01fa0a6410c805f020e063207ec6290a723e7c03040f5806a00fc09782d507e60c4a03dc20f039a0f6403d80f50a8215140738629071d023601f82e6811300fc17380eb00223c9c3db8f251fd601240bb812100223c9c3db859d007203f406e40398072046202dc3650091004608b803f002200fc4b3808d0dc602248ba86eb00361a4c0c182f9006a142401f871d1e4a1c9c3db88090a3e1484359849d03ca0fc402d8159016d023617c837b0212006c36d901b023e3fac79287b7011a4d7c16d410986f60be404481091e4a1edc28d852126be03cc16d8627047104267f5811f0936022434986af06f6042400092b30d6615a4267880724123fbc290823901e50426357803f04190046024801112cd0226008804907be133c04440fd82520744068c4c9025604a483a805d06e61a24260810e8073057c08b803503ae037408b87f90f6e3c9401a803f007201c40cd4039822e1fe43db8f25062a034400d8117002200d4268803f05b2060489d81230071034608b815f006a075c10780d1002203f40a6821b0ff21edc7de87b50a1200fc1c182d903021eb42dd921a8073045c3fc87b71e4a00fc01c9053034500e60af81f105d600e41f24083840a028c04181430d0e089c9a0810883ab03cc0264117807e0b1a042c03d03a9012e0428117009503de208802881bb07dc023c0fd07560374082804701ee08fc6ed8deb044a37ea023c04706f608fc07e863d1bb208946fb40f7843616fc108404781ba011c12f8651047e03dc14c425f84e6084611f82108397072c1bd4047808e03f211fc0fd047e0eac06e423f9066011e060823f008d095632d837a83b7076c06a8048849f0dfc0b8818c848f181c882424182ce0dea0c8c191001e064a11ec1d7009908ee01985fe8473039c1bf8171086d06ae16b81aa846f079c15d423383ce0dea118c1fb03e20cf2115c04502f508a60e8803a844301140be421f86fe10da105c05d04130dfc0c941f9832633d40c641ed83e2029c02e868882170dfc219403b821600ea0b8c1710075079e1d0803a8117022c01d407780ee00ea0e8c2c10075073e234803a8397118401d41c988be00ea080c1010075041e083803a81f303e401d41b988e200ea082c1050075039e073803a8363072401d40f781ee00ea070c0e100750396072803a816702cc01d40b9817200ea081c103007501ce039803a80fb01f401d40db81b600ea0d7c4c9219106b61d68396834b0eb41c9419387aa0a4a0c8c3cf052506361e8829282e31174149416f87820a4a0b4c5b10525059e2d682928117022c14941518b420a4a0a3c3cb052501de03b8292827f0e8c14941218e42091208cc7f50941045618b803f129103ee190803f1465038e23c82f4812f2004194408f864a00fc41a4081864e00fc41b4017874e4b62008c03f002e025c00d808f030221841bd803b01c6180430c8615015202f4088843f0716208429080cb05261ed423787911272))) (q (q (ReplayFast.packedGroup 6 0x1d140b48010804f09440388299007a1d140b480f901ce0dec2ff81d4803302f401b804300e21d14045400d808601c400e803d004e0a0c07b8745001a022c0fb400d807a009c00681f7051a007401e8283000608541098043003a02cc038821701ee1d1410f805d0052008c1f6804b118612ec03382b90031019e165806702360592033c26106861b8c2fc404b81ee43b2013c00d00ee010c038801d000607dc10a8213004e012c131804f017a3e9c0f1826d06a9012e038821700ba03dc14d825d01f2039c2ff8d0d047a076c07982b700960bfa013c043049201fc208827717ea0a6a006c04300e200740fb82150426009c1468283069a0d1c014805d01ee175401e8745043e02cc01e8745003a000c10b84830a2e010c01183ed00ce02340c581c10102124c13684f704e20032040d0ab1fee0adc69d800c804f021401e8213067e009c040408581d2098c14d4081814a0c4203bc04300e200740018335010207dc10a807700a2096c1174081810208540fb4081866a010c038801d0006085c03b81f7042603fc10780d504b60ae4042407784d6122a038c5690aca01fa02ec3990051013e0e982eb06a9010e00e8259020a024a016c28704a100762b68043003a00b402781cf0e89013e01680330039006614281c2800f0064003863f0c6e0622016c04f1f36010c038801d0de20dec13e802c803b01dc02e8081009e3e6c00e81c70b5e010c2b682c3017a1d140c984c3098212ec03640818086013c7cd867f0d1201c605e90ec80bb01c4027806506aa010c02e81d7016a07647b48dee80bb010c038804f003a3e6c1618517012a071c352867f0d1243b402e840707fe3704040409580e2013c032801d00360d547cd821b0c56197432a8139014604cc0b9866d0e7a3ed2040c0430ada1d147fc81ac80ef15b40278f9b0086022c05e874480e302f40278f9b008643b403b804f1f3615b40218745055a1a2403884c10a4e064a03bc04f1f3615b40218745003a0174096804f1f3615b4021874500ba0ab434484c103ce064a038c2ad00ba4434344401d817a0072027c0bd21a2013c09d856d00861d140e881790262055c031c0b30045013e0f881f7009e018c0dd809080c7013c0f881f7012202f400e81f10ada010c8688745009e018c03883c7025901c60f8812100c60dec0fb82a100e21b140e3407186f601c4226812680e30cac012867f024e03cc1bf80e507ee3d7a031c4870dc6018c04b4067814a02cc1b8803b00ee008a031c1f70122046400d80ad011e02047a480710091013e05e81f103ee15b4021874521a21b9469a811f0de20dec11d81b100ce013c122831901f6081c1508094809f15b402180bd21a21d140f881f70de20dec033823b036234d408f86e5006a0a84207844100c604541ae804f012b0cec0ba4063817a43440f884f90de20dec0fb856d00861d1400e801b00ce00d4150823b036200cc69a81350dca025407180ed0af2018a04ac68d0fce0a545de406780ce00d2048c1d7008d01c61a38333014a0d140ad833c80db1a240b784c680cf0bc408c400d801a09a2032c00d06a1018600681de80a300341a74045801a1c0a01fc00d140d00e60068a3a806b00341334025801a290200cc00700da18d40c7401780a20122008c01706f50036006885b0021003605e800d0241005e0128000801b00441dd8011001a00d400c801708b6029a00cc045013a00fc0ae8071002200e401986df003600d4022815d01a1005e01a844107b60034008809d01da060469a8c4f023e0dcc1fc8196801b0044376801b0dca02f401a809d007e005c1bd800d05aa4d3c18e400d813a00440228019006a02f437286ed0036005c033806506f6105c01f8181012203ec18392e7024a09bc19a872b009248ec10780cb001a0a6c13e806081231a34122896708fa0e12033c37b082e00fc16782fb05fa038c0d9818107b611f4346814a80cb02540088039006602f405c81f907361b94376801706f6006c01a803f00ca0a7c07d406586f608340e28244807300440228527017a00e400d8065006a105c00c803f0de20aac033806902060322033c03f01220bea032c045020607dc0f880bd0022019c04f80b30172019204fc1f1000602f402281070732004437680c305524e02033c1f703e202f4008804500320274162803f078a00a40248071020e02cc05c825700ca069401c801b10561a4c8ba835705021c740a082a30ec604343a983810605019603287450b92452c136406589f217b488d82d0806b00440228019006a0462031c067009100d6008809d007e00d403184f900260724378837b00ca02f418e80b30dda0c3c00d8c4f01e2100c14f40658022072403280491a6a04f409a84f900cf039c107806706ce187c31282dc80cf49c41b04065802234d408f809d05f203fc3f140638026004401f81c90de20dec0318095017a02e4032806900cd0256081804480c7011408180110de20dec0e4803f017a02e4032806300cf0254064406586fe07e2031c011017a1bc41bd8035007e01940338063012b112c122406383ee07c4073801103920274162803f00c60a8c71f8d8f08aa1ccc38780d3013e3a3c10780ff05963ad2031c7530e9e1cdc38781e91b16034c04f8e33041e03fc1658e6e808b00440538011008a073c0888011008a07240548011008a) (ReplayFast.packedGroup 6 0x130c2b1800a801f00040398035001e07dc02580b90166006c0d085130dda024400a802f0062338c3438e9f05da011c1aa8103026203240118243057d0056289837f03a2004404e809b0aca054423f850104e20054129806c801f0004053800f0116082a007c073005e0134000807301660684017823d00ae02e400d851301f200cc01b81f1003a07bc06192050f52008c0078153023e007c01f4037849a000400d807b049610d2019c00100e6015c00d802f0a2609f41b7838900521ae435e8093049a3fc4129804f00f2047c063830d0562007c13a8243008a0adc05d403180e600d4017804b00563ae200cc0790119003e0f9802302a605e2003c001014d000e25a8c468003028400180010d5e017c03580068003000c00c80010d5e014c2b58563189e030c01881030166037402b800e80331abc05440038006010c00c80010a46010c7f8803e803301cc01a86af00c60dd400c803303ee012c0158eb70ac60232019c07300760d5c08f8086803300641aa400380660006039803b00021abc04a803700be000a04ac073007600043578563012902d60e891088107020c03940b180e600b402640af805e013202ec07307b60172004c6c5001229ba042c085009901860aa81c100c1028605080008157039c21c40a98ad2014c00640a5805e01ca051c04b006901ae001806a814300ec03940278cea19fc04b80270d91027e902803e803f163c3cf839b1f55002e00f800a812b0254005408d811a002a042c00b017a0212003c0070015027605e8190813702f40fc4099801602f4079408f801602f404c4057817a015a043c3050015020e9af800a810302f43d3407f8136002a03ec37d001501de647800a80df01bc0054071904a002a035c0bd00e2002a033c51b0015018e00580bd00cd017e00580bd0ca50176635800a80a7002c05e8ad480970a8400540498c0e002a01dc5db001500de05e85fb001500be225800a805b1134005402b8b26002a013c6990d1a017a00cc66f0369002e430800a802f13cc078400b803202f4090800b002e072c013803b008e01340fb84490115009e07380178026005c21f85190016009c11981051d361edc3c58f4506e600ac04881f70016012c062402b83420f6c21f800b006a00ac065802704663a6c3db878b07f61ed43b184cf020a018c19c80b90166037c0bf8052805710fc005802b005d005e21f802d019600ac11981d1006e147424f90af0f26005c3c590fe806f00ac21f87b50f6e1e443c590af1e8a0e6c1b98010805b10fc1ed800b006e133c74d802b0f6a1edc3b1878b005a0fec082804900aa05549b981bd00ba05fc19a8053813e1a4c9a48301015e0512024c00b006e00b401a843f1d361ed43db878b1e8a0f6c1fd8105073a1e4420d85b906f20ddc1b4802b099e057c067804703ee012402982c900960302029c33b193640a40c28677011e0332024c00b008e17743ee87df0e121d5c03582a71a6100b6267802c806f002c1198228805f08cc026402d9d361ee43c287b70f161ed43c8844907b600ac89183fb019618042ea803b11ca01fa015c0ab02c500a605e8b2a804f10fc0264019877602b200bc2410105002e00580170776009a00bc103002e041c01482510332092a00bc10702060074061400b8206005c00c802b005e002c0fe802c8057040c00c802b020e01fa015c00d04aa030a014c00d01850066081801701f200dc0148077005e085c132868718520062013c0170206009c06d80e1014a075c03e8086804f040c33e80170906006605e804b03ee0cac02993410532329401540178032020400b83bb03ad005e00b80490cc6009a040c01910c20eec01a8065015a30f4400401982060064040801d0139006608182ff0102012c0fb8391097e006204fc4430035027608380c2804f029400b802712ad007e315801e812b18ac096408d8c56080a042c62b0cb1020e11b837a8017002c1bd4081817e0dea004c2f900110126117804880a30be4028407781420dea038c62b2701019e315913680c733840244061a00a012202ecc850091014e328837a809716bc1bd40378b3e0dea014c5a506f5009e1a38048803f15fc101401980c2020a008c1d10319003e0f0804e801b00f4021801100fe007400f800f001a144428a832b017e071a006c00d002200741118043002201fc00f800f00e2003410d801d0006014c01385410032484c13b80f70bf208d40314027801a086c3bf801f8022003400e820080330074242847f077a0172007c36b001d004605e8019008601c4006801d0006386c7d3847f00220c3410d801d03fd004600c804300e21d140b3837b1f4e11fc70d8011001a00743ae86871c4e01b4027811302c203ca00cc01d0082013a008c03d008600740018071001a086c18686e50a2200643a281ad01ee1bc46d4847f04c6080c2bf934105ee34d4008816d1afe462a00cc0430dda00740018071001a086c18686e50a2205bc0a886f1042e120c00c90a71f4e00a42ff82631a6a0c8c9a08291002100660b7801d0006010c038800d04360c342888151042e120c378837b028e1b9407b8263041e0c8c9a0801f1c4e0b2c07f86371ab5004614e8299041e0b2a006c00d008601c400881f7003200dc0d6808a8033007412880bd21b5004600681f7017a007400c8251008601c40138277007a)) (q (ReplayFast.packedGroup 4 0x1dc01886010baa0e6c03d84388057000400e86db007a00ac13d403d838202d2015c0ed00ba0d7200ec1710005004e003802b015a020c3da80370026007404b4013812e0124009402b800e00040018043240a02b401f80010006010c0b88089002e004408f802b03ee0f7401dc1ab06a900ae000800302e2019c3dc8785014600ac03b807d00621754300839b00f602aa01bc6db000100d60f680728067150c01a401b871a00d2000c001003500c61798072805f061c01a402d8fce00d2014c06f00e5008e61e803480432ef401a401f80e201ca00ecb67006900664098034802f119c039401186ea01ca007c2f10069002e0168072800b0d6401a400380e6004400b800b005e039c0078417000600c400281f680070004039800b005e039c00d801d03ee000c00c85630ace092c713401d80e6004400b800b005e039c0078417000b086c0e080d9036e065400287110e6e019416281f1023a157c0f54017801e015200ac0010036140424c8355240a406c00e81dd008200a4010401180e602bc005c0e7021613840058075002202c400b40118016039c08583e909d60dfc05c808104121a1c191400b8002006c3768001001e023c1bf801b047a004401e8014800710d421b80030a26002c03d4017801e09ec05c80b306e2008c00b80de8017) (q (ReplayFast.packedGroup 3 0xdc028800b001e1a64012400f8026003c0518037004a0084019807f00d20072005c0130016028c007801a800710ec001809880270464008c013000e00440308054802300ac00a81c102aa005c00880d7000208ac0fb80a300b200a423940118382005c0aa800300860004115920503ee00e405180110351005e00081c1003e000c00b8043013d007e05281c10109005601580a5002a02140008015005609ec0018043002e481419b40178006010c008801703ee028c0d440178112047c1104015805609ec00a83370022022400b801f023e0d740018043020200c40fb8357007500c600080670f721e14051805900fa) (ReplayFast.packedGroup 2 0xe02b40008013001e020c3e09031000600bc011805b005a0012001c0110002003c04187b51f92002c0fb8003006e00540eb805b001201443008027001a00d404f4015802200041ab804d00864814077400f806e025a005c001006e003c056800b0032005402d80ec802b000402d802c801f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29999 : (runProg 6 (evenMask 217) (s29999,get4 s29999 0) p29999).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h22 h27 h30 h46 h64 h70 h78 h81 h87 h88 h91 h92 h108 h122 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29999 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3874,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z931 u81 81),(R (R (R Z5129 u27 27) u78 78) u91 91),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u70 Z1973 70),Z5819,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2787,(R (R Z7363 u16 16) u30 30),Z2787,Z2787⟩⟩,⟨⟨Z180,(R (R Z4493 u27 27) u91 91),Z180,Z180⟩,⟨(R Z1143 u88 88),Z5267,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6278 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z7522 u30 30) u92 92),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z388,(R (R (R (R Z4801 u8 8) u22 22) u27 27) u91 91),Z388,Z388⟩,⟨(R Z1490 u30 30),(R (R (R Z5452 u22 22) u27 27) u91 91),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2361 109),(R Z6574 u30 30),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3328,(R (R Z7785 u30 30) u122 122),Z3328,Z3328⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4993 u27 27) u91 91),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1755,(R (R Z5685 u27 27) u91 91),Z1755,Z1755⟩,⟨(R u113 Z2604 113),Z6870,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4052 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z992,(R Z5153 u78 78),Z992,Z992⟩,⟨Z2021,(R Z5966 u16 16),Z2021,Z2021⟩,⟨Z2830,Z7400,Z2830,Z2830⟩⟩,⟨⟨(R u1 Z211 1),Z4592,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1219,Z5294,Z1219,Z1219⟩,⟨(R u43 Z2213 43),Z6332,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u109 Z3141 109),(R (R Z7647 u88 88) u92 92),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z466,(R (R (R Z4848 u8 8) u27 27) u91 91),Z466,Z466⟩,⟨Z1547,(R (R Z5589 u27 27) u91 91),Z1547,Z1547⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6660,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3454⟩,⟨⟨Z724,Z5017,Z724,Z724⟩,⟨(R u107 Z1815 107),(R (R Z5707 u27 27) u91 91),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u124 Z2662 124),(R Z7182 u16 16),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4159 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1008,(R Z5186 u78 78),Z1008,Z1008⟩,⟨Z2052,(R Z6108 u16 16),Z2052,Z2052⟩,⟨(R Z2861 u64 64),(R Z7429 u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R u70 Z294 70) u78 78),Z4720,(R (R u70 Z294 70) u78 78),(R (R u70 Z294 70) u78 78)⟩,⟨(R Z1305 u81 81),Z5368,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R u107 Z2238 107),(R Z6410 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u128 Z3200 128),(R Z7679 u88 88),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R Z507 u78 78),(R (R (R Z4909 u27 27) u78 78) u91 91),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u87 Z1600 87),Z5624,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u113 Z2512 113),(R Z6784 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3500⟩,⟨⟨Z808,(R Z5057 u78 78),Z808,Z808⟩,⟨Z1866,Z5753,Z1866,Z1866⟩,⟨(R u49 Z2700 49),(R (R Z7263 u30 30) u122 122),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3764⟩⟩,⟨⟨⟨Z139,(R Z4340 u22 22),Z139,Z139⟩,⟨(R u87 Z1070 87),(R (R Z5247 u27 27) u91 91),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2085,(R Z6238 u16 16),Z2085,Z2085⟩,⟨(R u49 Z2902 49),(R Z7450 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u87 Z332 87),(R (R Z4766 u8 8) u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1350,Z5417,Z1350,Z1350⟩,⟨(R u109 Z2315 109),(R Z6464 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 Z3294 128),(R (R (R Z7739 u30 30) u92 92) u122 122),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨Z579,Z4933,Z579,Z579⟩,⟨(R u128 Z1661 128),(R (R Z5665 u27 27) u91 91),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u49 Z2532 49),Z6833,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3581⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5083 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1918 109),Z5775,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2759 u22 22),(R Z7326 u16 16),(R Z2759 u22 22),(R Z2759 u22 22)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3879,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z936,(R (R (R Z5133 u27 27) u78 78) u91 91),Z936,Z936⟩,⟨(R u70 Z1982 70),Z5839,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2801,(R (R Z7367 u16 16) u30 30),Z2801,Z2801⟩⟩,⟨⟨Z185,(R (R Z4499 u27 27) u91 91),Z185,Z185⟩,⟨(R u87 Z1189 87),Z5271,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2175,Z6296,Z2175,Z2175⟩,⟨(R u124 (R (R (R Z3102 u92 92) u108 108) u122 122) 124),(R (R Z7529 u92 92) u122 122),(R u124 (R (R (R Z3102 u92 92) u108 108) u122 122) 124),(R u124 (R (R (R Z3102 u92 92) u108 108) u122 122) 124)⟩⟩,⟨⟨Z397,(R (R Z4812 u8 8) u22 22),Z397,Z397⟩,⟨Z1497,(R Z5458 u22 22),Z1497,Z1497⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6580 u30 30),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3353,(R (R Z7792 u30 30) u122 122),Z3353,Z3353⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4997 u27 27) u91 91),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1771,(R (R Z5689 u27 27) u91 91),Z1771,Z1771⟩,⟨(R u113 Z2616 113),Z7071,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4100,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z996,(R Z5163 u78 78),Z996,Z996⟩,⟨Z2034,Z5980,Z2034,Z2034⟩,⟨Z2834,Z7406,Z2834,Z2834⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4620,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u23 23),(R Z5321 u22 22),(R (R (R Z1225 u8 8) u22 22) u23 23),(R (R (R Z1225 u8 8) u22 22) u23 23)⟩,⟨(R u43 Z2218 43),(R Z6344 u122 122),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u109 Z3150 109),(R (R Z7653 u30 30) u88 88),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z477,(R Z4864 u8 8),Z477,Z477⟩,⟨Z1556,(R (R Z5593 u27 27) u91 91),Z1556,Z1556⟩,⟨(R Z2483 u108 108),Z6690,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3460⟩,⟨⟨(R Z749 u16 16),Z5029,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1828 107),Z5712,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u124 Z2668 124),(R Z7192 u92 92),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4183 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1025,Z5197,Z1025,Z1025⟩,⟨Z2060,(R Z6134 u30 30),Z2060,Z2060⟩,⟨(R Z2866 u64 64),Z7436,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R u70 Z299 70) u78 78),(R (R Z4736 u8 8) u22 22),(R (R u70 Z299 70) u78 78),(R (R u70 Z299 70) u78 78)⟩,⟨Z1310,Z5377,Z1310,Z1310⟩,⟨(R u43 Z2243 43),Z6426,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3234 u64 64),(R (R Z7695 u92 92) u122 122),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z512,(R Z4914 u78 78),Z512,Z512⟩,⟨(R u87 Z1613 87),Z5652,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2518 113),(R Z6794 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3521⟩,⟨⟨Z812,(R Z5064 u78 78),Z812,Z812⟩,⟨Z1876,Z5760,Z1876,Z1876⟩,⟨(R u113 Z2714 113),(R (R Z7297 u16 16) u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3771⟩⟩,⟨⟨⟨Z161,(R (R Z4423 u27 27) u91 91),Z161,Z161⟩,⟨Z1077,(R (R Z5251 u27 27) u91 91),Z1077,Z1077⟩,⟨Z2090,(R (R Z6246 u16 16) u88 88),Z2090,Z2090⟩,⟨Z2953,(R Z7456 u30 30),Z2953,Z2953⟩⟩,⟨⟨(R u87 Z340 87),(R Z4773 u8 8),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1357 u92 92) u122 122),(R Z5435 u22 22),(R (R Z1357 u92 92) u122 122),(R (R Z1357 u92 92) u122 122)⟩,⟨(R u109 Z2321 109),(R Z6484 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u128 Z3298 128),(R Z7770 u30 30),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨(R Z590 u16 16),(R (R (R Z4954 u22 22) u27 27) u91 91),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5670 u27 27) u91 91),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2554 113),(R Z6843 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3596⟩,⟨⟨(R Z904 u22 22),(R (R Z5089 u22 22) u78 78),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u109 Z1931 109),Z5784,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2770,(R (R Z7338 u16 16) u88 88),Z2770,Z2770⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3884,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z960 u27 27),(R Z5138 u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u70 Z1988 70),Z5853,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R Z2812 u23 23),(R Z7383 u16 16),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z189,(R (R Z4511 u27 27) u91 91),Z189,Z189⟩,⟨(R u87 Z1193 87),Z5276,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z2180 u46 46),Z6306,(R Z2180 u46 46),(R Z2180 u46 46)⟩,⟨(R u45 Z3113 45),(R Z7578 u92 92),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4839 u8 8) u27 27) u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1510,(R Z5489 u22 22),Z1510,Z1510⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6588 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3385,Z7833,Z3385,Z3385⟩⟩,⟨⟨(R u109 Z663 109),Z5002,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1778,(R (R Z5694 u27 27) u91 91),Z1778,Z1778⟩,⟨Z2638,(R Z7126 u122 122),Z2638,Z2638⟩,Z3680⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4120,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1000,(R Z5170 u78 78),Z1000,Z1000⟩,⟨Z2043,(R Z5994 u30 30),Z2043,Z2043⟩,⟨Z2844,(R Z7413 u92 92),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z239 65),Z4676,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1278 u27 27),(R (R Z5355 u27 27) u91 91),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u43 Z2224 43),(R Z6366 u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z7657 u30 30) u88 88),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z488,(R Z4876 u8 8),Z488,Z488⟩,⟨(R Z1569 u78 78),Z5598,(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u49 Z2496 49),(R (R Z6767 u16 16) u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3467⟩,⟨⟨Z753,Z5040,Z753,Z753⟩,⟨Z1849,Z5720,Z1849,Z1849⟩,⟨Z2673,(R Z7238 u92 92),Z2673,Z2673⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4207 u27 27) u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1038 u88 88),(R (R (R Z5210 u22 22) u27 27) u91 91),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z2074 u8 8),Z6152,(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨(R u128 Z2871 128),Z7440,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R (R Z4752 u8 8) u78 78),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1317,Z5382,Z1317,Z1317⟩,⟨(R u43 Z2249 43),Z6434,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u128 Z3239 128),(R Z7728 u122 122),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4920 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1625,(R (R Z5656 u27 27) u91 91),Z1625,Z1625⟩,⟨(R u49 Z2524 49),Z6801,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3546⟩,⟨⟨Z823,(R Z5068 u78 78),Z823,Z823⟩,⟨(R Z1885 u108 108),Z5766,(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R u113 Z2726 113),(R Z7302 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3794⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4472 u27 27) u91 91),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1126,(R (R Z5256 u27 27) u91 91),Z1126,Z1126⟩,⟨Z2095,(R (R Z6257 u16 16) u30 30),Z2095,Z2095⟩,⟨(R Z2968 u60 60),(R Z7466 u122 122),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u87 Z345 87),(R Z4786 u8 8),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1430,(R (R (R Z5443 u22 22) u27 27) u91 91),Z1430,Z1430⟩,⟨(R u109 Z2325 109),(R Z6528 u122 122),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 (R u124 Z3307 124) 128),(R (R Z7774 u30 30) u122 122),(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩,⟨⟨Z596,(R Z4965 u22 22),Z596,Z596⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5675 u27 27) u91 91),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2576 49),(R Z6850 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3615⟩,⟨⟨Z920,(R (R (R Z5115 u27 27) u78 78) u91 91),Z920,Z920⟩,⟨Z1946,Z5792,Z1946,Z1946⟩,⟨Z2777,(R (R Z7344 u16 16) u30 30),Z2777,Z2777⟩,Z3845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4001 u8 8) u27 27) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z986 u81 81) u91 91),(R Z5147 u78 78),(R (R Z986 u81 81) u91 91),(R (R Z986 u81 81) u91 91)⟩,⟨Z2006,Z5864,Z2006,Z2006⟩,⟨(R u87 Z2823 87),(R Z7388 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z193,Z4548,Z193,Z193⟩,⟨(R (R u87 Z1197 87) u88 88),Z5285,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R (R Z2204 u108 108) u122 122),(R Z6316 u30 30),(R (R Z2204 u108 108) u122 122),(R (R Z2204 u108 108) u122 122)⟩,⟨(R u45 Z3121 45),(R (R Z7633 u88 88) u92 92),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4843 u8 8) u27 27) u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1516,(R Z5499 u22 22),Z1516,Z1516⟩,⟨Z2435,Z6612,Z2435,Z2435⟩,Z3433⟩,⟨⟨(R (R (R Z694 u16 16) u30 30) u46 46),Z5011,(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨Z1782,(R (R Z5700 u27 27) u91 91),Z1782,Z1782⟩,⟨(R Z2652 u60 60),(R (R Z7176 u16 16) u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3686⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R Z4144 u27 27) u78 78) u91 91),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1004,(R Z5177 u78 78),Z1004,Z1004⟩,⟨Z2048,Z6008,Z2048,Z2048⟩,⟨Z2852,(R (R Z7424 u88 88) u92 92),Z2852,Z2852⟩⟩,⟨⟨(R u70 Z285 70),Z4701,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1299,(R (R Z5359 u27 27) u91 91),Z1299,Z1299⟩,⟨(R u107 Z2234 107),Z6384,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u128 Z3186 128),(R Z7673 u88 88),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨Z500,(R Z4885 u8 8),Z500,Z500⟩,⟨Z1576,Z5608,Z1576,Z1576⟩,⟨(R u113 Z2507 113),Z6779,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3493⟩,⟨⟨Z773,Z5049,Z773,Z773⟩,⟨Z1858,Z5742,Z1858,Z1858⟩,⟨(R u49 Z2682 49),(R Z7251 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4252,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1063 u22 22) u23 23),Z5237,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z2080,(R Z6188 u88 88),Z2080,Z2080⟩,⟨Z2878,(R Z7445 u92 92),Z2878,Z2878⟩⟩,⟨⟨Z328,(R (R Z4758 u8 8) u78 78),Z328,Z328⟩,⟨Z1327,Z5398,Z1327,Z1327⟩,⟨(R u45 Z2311 45),(R Z6452 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3263,(R (R Z7735 u30 30) u92 92),Z3263,Z3263⟩⟩,⟨⟨(R u107 Z551 107),Z4927,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5661 u27 27) u91 91),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2528 49),(R (R Z6820 u30 30) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3553⟩,⟨⟨(R Z827 u78 78),(R (R (R Z5076 u27 27) u78 78) u91 91),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1890,Z5770,Z1890,Z1890⟩,⟨Z2746,(R Z7314 u16 16),Z2746,Z2746⟩,Z3810⟩⟩,⟨⟨⟨Z175,(R (R Z4480 u27 27) u91 91),Z175,Z175⟩,⟨(R u70 Z1138 70),Z5260,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z2100,(R Z6264 u16 16),Z2100,Z2100⟩,⟨(R u43 Z3016 43),(R Z7504 u88 88),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u70 Z381 70),(R Z4792 u8 8),(R u70 Z381 70),(R u70 Z381 70)⟩,⟨Z1466,(R (R (R Z5447 u22 22) u27 27) u91 91),Z1466,Z1466⟩,⟨(R u109 Z2356 109),(R Z6552 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3318,(R (R Z7780 u30 30) u122 122),Z3318,Z3318⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4987,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨Z1744,(R (R Z5680 u27 27) u91 91),Z1744,Z1744⟩,⟨(R u49 Z2586 49),Z6857,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3619⟩,⟨⟨Z924,(R Z5125 u78 78),Z924,Z924⟩,⟨(R (R Z1965 u6 6) u46 46),Z5807,(R (R Z1965 u6 6) u46 46),(R (R Z1965 u6 6) u46 46)⟩,⟨Z2781,(R (R Z7357 u16 16) u92 92),Z2781,Z2781⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z932 u81 81),(R (R (R Z5130 u27 27) u78 78) u91 91),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1975,Z5828,Z1975,Z1975⟩,⟨Z2789,(R (R Z7364 u16 16) u30 30),Z2789,Z2789⟩⟩,⟨⟨Z181,(R (R Z4495 u27 27) u91 91),Z181,Z181⟩,⟨(R u87 Z1185 87),Z5268,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6280 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3037 107),(R Z7525 u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u70 Z390 70),(R (R Z4808 u8 8) u22 22),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R Z1491 u30 30),(R (R (R Z5453 u22 22) u27 27) u91 91),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2363 109),(R Z6576 u30 30),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3337,(R Z7787 u30 30),Z3337,Z3337⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4994 u27 27) u91 91),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1756,(R (R Z5686 u27 27) u91 91),Z1756,Z1756⟩,⟨(R u113 Z2605 113),Z6871,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3653⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z4076 u27 27) u91 91),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z993,(R Z5155 u78 78),Z993,Z993⟩,⟨Z2023,Z5972,Z2023,Z2023⟩,⟨(R u87 Z2831 87),(R Z7401 u92 92),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u1 Z213 1),Z4596,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R (R Z1222 u8 8) u22 22) u23 23),Z5296,(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R (R Z1222 u8 8) u22 22) u23 23)⟩,⟨(R u43 Z2214 43),Z6336,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u109 Z3143 109),(R (R Z7648 u88 88) u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z471,(R Z4857 u8 8),Z471,Z471⟩,⟨Z1550,(R (R Z5590 u27 27) u91 91),Z1550,Z1550⟩,⟨(R u128 Z2475 128),Z6662,(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3455⟩,⟨⟨(R Z746 u16 16),Z5019,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1818 107),Z5709,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u124 Z2663 124),(R Z7185 u16 16),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4168 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1009,(R Z5189 u78 78),Z1009,Z1009⟩,⟨Z2054,Z6112,Z2054,Z2054⟩,⟨(R Z2862 u64 64),(R (R Z7432 u88 88) u122 122),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R (R u70 Z295 70) u78 78),Z4732,(R (R u70 Z295 70) u78 78),(R (R u70 Z295 70) u78 78)⟩,⟨(R (R Z1306 u81 81) u91 91),Z5372,(R (R Z1306 u81 81) u91 91),(R (R Z1306 u81 81) u91 91)⟩,⟨(R u107 Z2239 107),(R Z6414 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3209 u122 122),(R Z7682 u88 88),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4910 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1601,Z5625,Z1601,Z1601⟩,⟨(R u113 Z2513 113),Z6787,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3506⟩,⟨⟨Z809,(R (R (R Z5061 u27 27) u78 78) u91 91),Z809,Z809⟩,⟨Z1869,Z5754,Z1869,Z1869⟩,⟨(R u113 Z2708 113),(R Z7281 u122 122),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3765⟩⟩,⟨⟨⟨Z141,(R Z4356 u22 22),Z141,Z141⟩,⟨(R u87 Z1071 87),(R (R Z5248 u27 27) u91 91),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2086,(R Z6240 u16 16),Z2086,Z2086⟩,⟨(R u113 Z2937 113),(R (R Z7451 u92 92) u122 122),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u87 Z334 87),(R (R Z4767 u8 8) u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R Z1354 u92 92),(R (R (R Z5431 u22 22) u27 27) u91 91),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2316 109),(R Z6470 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u128 (R u124 Z3295 124) 128),(R (R Z7746 u92 92) u122 122),(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩,⟨⟨(R Z586 u16 16),Z4935,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u128 Z1667 128),(R (R Z5666 u27 27) u91 91),(R u128 Z1667 128),(R u128 Z1667 128)⟩,⟨(R u113 Z2549 113),(R Z6837 u122 122),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3589⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5084 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 Z1924 109),Z5777,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2764,(R (R (R Z7333 u16 16) u88 88) u92 92),Z2764,Z2764⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3880,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z957 u23 23) u27 27),(R (R (R Z5134 u27 27) u78 78) u91 91),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R u70 Z1984 70),Z5841,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2804,(R (R (R Z7368 u16 16) u30 30) u122 122),Z2804,Z2804⟩⟩,⟨⟨Z186,(R (R Z4500 u27 27) u91 91),Z186,Z186⟩,⟨(R u87 Z1190 87),Z5272,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z2176 u46 46),Z6298,(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨Z3105,(R Z7535 u30 30),Z3105,Z3105⟩⟩,⟨⟨(R Z404 u88 88),(R (R (R Z4826 u8 8) u27 27) u91 91),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1498,(R Z5459 u22 22),Z1498,Z1498⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6582 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3357,Z7797,Z3357,Z3357⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4998 u27 27) u91 91),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1772,(R (R Z5691 u27 27) u91 91),Z1772,Z1772⟩,⟨(R u113 Z2617 113),Z7076,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4104,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z997,(R Z5164 u78 78),Z997,Z997⟩,⟨Z2035,(R Z5984 u88 88),Z2035,Z2035⟩,⟨Z2840,Z7408,Z2840,Z2840⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4624,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R (R Z1226 u8 8) u23 23),(R (R Z5340 u27 27) u91 91),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨(R u43 Z2221 43),Z6350,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u109 Z3151 109),(R (R Z7654 u30 30) u88 88),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z478,(R Z4867 u8 8),Z478,Z478⟩,⟨Z1558,(R (R Z5594 u27 27) u91 91),Z1558,Z1558⟩,⟨(R u49 Z2490 49),(R Z6696 u122 122),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3462⟩,⟨⟨Z750,Z5031,Z750,Z750⟩,⟨Z1833,Z5713,Z1833,Z1833⟩,⟨(R u124 Z2669 124),(R Z7193 u30 30),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4188 u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1031,Z5198,Z1031,Z1031⟩,⟨Z2061,(R Z6136 u30 30),Z2061,Z2061⟩,⟨Z2867,Z7437,Z2867,Z2867⟩⟩,⟨⟨Z300,(R (R (R Z4739 u8 8) u27 27) u91 91),Z300,Z300⟩,⟨Z1311,Z5378,Z1311,Z1311⟩,⟨(R u43 Z2244 43),Z6428,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3235 u64 64),(R Z7697 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4916 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1614,(R (R Z5653 u27 27) u91 91),Z1614,Z1614⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z6796 u92 92),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,Z3524⟩,⟨⟨Z813,(R Z5065 u78 78),Z813,Z813⟩,⟨Z1879,Z5761,Z1879,Z1879⟩,⟨(R u113 Z2718 113),(R (R Z7298 u16 16) u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3773⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4424 u27 27) u91 91),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u87 Z1082 87),(R (R Z5252 u27 27) u91 91),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2091,(R (R Z6248 u16 16) u88 88),Z2091,Z2091⟩,⟨Z2963,(R Z7457 u30 30),Z2963,Z2963⟩⟩,⟨⟨Z341,(R Z4775 u8 8),Z341,Z341⟩,⟨(R (R Z1359 u92 92) u122 122),(R Z5437 u22 22),(R (R Z1359 u92 92) u122 122),(R (R Z1359 u92 92) u122 122)⟩,⟨(R u109 Z2322 109),(R Z6494 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 (R u124 Z3301 124) 128),(R Z7771 u30 30),(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4955 u22 22),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5671 u27 27) u91 91),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2555 113),(R Z6845 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3609⟩,⟨⟨(R Z905 u22 22),(R (R (R (R Z5090 u22 22) u27 27) u78 78) u91 91),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u109 Z1936 109),Z5788,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2773,(R (R Z7339 u16 16) u88 88),Z2773,Z2773⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z968 87),(R Z5140 u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u70 Z1989 70),Z5856,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u87 Z2817 87),(R Z7384 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z190,(R (R Z4512 u27 27) u91 91),Z190,Z190⟩,⟨(R u87 Z1194 87),Z5277,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2199,Z6308,Z2199,Z2199⟩,⟨(R u45 Z3115 45),(R Z7586 u122 122),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4840 u8 8) u27 27) u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1513,(R Z5494 u22 22),Z1513,Z1513⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6592 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3388,Z7834,Z3388,Z3388⟩⟩,⟨⟨(R u109 Z664 109),Z5005,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1779,(R (R Z5696 u27 27) u91 91),Z1779,Z1779⟩,⟨Z2647,(R Z7139 u30 30),Z2647,Z2647⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4128 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1001,(R Z5171 u78 78),Z1001,Z1001⟩,⟨Z2044,(R Z5996 u30 30),Z2044,Z2044⟩,⟨Z2846,Z7417,Z2846,Z2846⟩⟩,⟨⟨(R u70 Z276 70),Z4680,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1286,(R (R Z5356 u27 27) u91 91),Z1286,Z1286⟩,⟨(R u43 Z2225 43),(R Z6368 u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z7658 u30 30) u88 88) u122 122),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z489,(R Z4878 u8 8),Z489,Z489⟩,⟨(R Z1571 u78 78),Z5604,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u49 Z2499 49),(R (R Z6770 u16 16) u30 30),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3488⟩,⟨⟨Z758,Z5041,Z758,Z758⟩,⟨Z1850,Z5731,Z1850,Z1850⟩,⟨(R u124 Z2674 124),(R Z7239 u30 30),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4208 u27 27) u91 91),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5211 u22 22),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2077,Z6156,Z2077,Z2077⟩,⟨Z2872,Z7441,Z2872,Z2872⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R (R (R Z4753 u8 8) u22 22) u78 78),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1321,Z5383,Z1321,Z1321⟩,⟨(R u43 Z2251 43),Z6438,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u128 Z3241 128),(R Z7730 u122 122),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨(R u107 Z542 107),Z4921,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1630,(R (R Z5657 u27 27) u91 91),Z1630,Z1630⟩,⟨(R u49 Z2525 49),Z6803,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3547⟩,⟨⟨(R Z824 u78 78),(R Z5069 u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R Z1887 u108 108),Z5767,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2731,(R (R Z7305 u16 16) u122 122),Z2731,Z2731⟩,Z3795⟩⟩,⟨⟨⟨Z172,(R (R Z4473 u27 27) u91 91),Z172,Z172⟩,⟨(R u70 Z1127 70),(R (R Z5257 u27 27) u91 91),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2096,(R (R Z6258 u16 16) u30 30),Z2096,Z2096⟩,⟨(R Z2970 u60 60),(R Z7477 u122 122),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u87 Z346 87),(R (R (R Z4787 u8 8) u27 27) u91 91),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R Z1435 u27 27) u60 60),(R (R (R Z5444 u22 22) u27 27) u91 91),(R (R Z1435 u27 27) u60 60),(R (R Z1435 u27 27) u60 60)⟩,⟨(R u109 Z2326 109),(R (R Z6534 u30 30) u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 (R u124 Z3308 124) 128),(R Z7776 u30 30),(R u128 (R u124 Z3308 124) 128),(R u128 (R u124 Z3308 124) 128)⟩⟩,⟨⟨Z602,(R (R Z4979 u27 27) u91 91),Z602,Z602⟩,⟨Z1731,(R (R Z5676 u27 27) u91 91),Z1731,Z1731⟩,⟨(R u49 Z2577 49),(R Z6851 u30 30),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3616⟩,⟨⟨Z921,(R Z5117 u78 78),Z921,Z921⟩,⟨Z1949,Z5797,Z1949,Z1949⟩,⟨Z2778,(R (R Z7351 u16 16) u122 122),Z2778,Z2778⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4003 u8 8) u27 27) u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z989,(R Z5149 u78 78),Z989,Z989⟩,⟨Z2017,Z5865,Z2017,Z2017⟩,⟨Z2827,(R Z7389 u16 16),Z2827,Z2827⟩⟩,⟨⟨Z194,Z4552,Z194,Z194⟩,⟨(R (R u87 Z1198 87) u88 88),Z5287,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R (R Z2205 u108 108) u122 122),Z6320,(R (R Z2205 u108 108) u122 122),(R (R Z2205 u108 108) u122 122)⟩,⟨(R u109 Z3134 109),(R (R Z7641 u88 88) u122 122),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4844 u8 8) u27 27) u91 91),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1517,(R Z5505 u22 22),Z1517,Z1517⟩,⟨(R (R Z2456 u46 46) u64 64),(R Z6648 u122 122),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,Z3434⟩,⟨⟨(R (R (R (R Z695 u6 6) u16 16) u30 30) u46 46),Z5013,(R (R (R (R Z695 u6 6) u16 16) u30 30) u46 46),(R (R (R (R Z695 u6 6) u16 16) u30 30) u46 46)⟩,⟨Z1784,(R (R Z5701 u27 27) u91 91),Z1784,Z1784⟩,⟨(R Z2653 u60 60),(R (R Z7178 u16 16) u92 92),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3696⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4148 u78 78),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1005,(R Z5178 u78 78),Z1005,Z1005⟩,⟨Z2049,Z6016,Z2049,Z2049⟩,⟨Z2853,(R (R Z7425 u30 30) u88 88),Z2853,Z2853⟩⟩,⟨⟨(R u70 Z286 70),Z4703,(R u70 Z286 70),(R u70 Z286 70)⟩,⟨(R (R Z1301 u81 81) u91 91),(R (R Z5361 u27 27) u91 91),(R (R Z1301 u81 81) u91 91),(R (R Z1301 u81 81) u91 91)⟩,⟨(R u107 Z2235 107),(R Z6402 u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u128 Z3188 128),(R Z7674 u88 88),(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨Z501,(R Z4894 u8 8),Z501,Z501⟩,⟨Z1582,Z5609,Z1582,Z1582⟩,⟨(R u113 Z2508 113),(R Z6781 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3495⟩,⟨⟨Z774,Z5050,Z774,Z774⟩,⟨Z1859,Z5745,Z1859,Z1859⟩,⟨(R u49 Z2687 49),(R Z7254 u92 92),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4268 u27 27) u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1064 u22 22) u23 23),Z5238,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z2081,(R Z6198 u30 30),Z2081,Z2081⟩,⟨(R u128 Z2880 128),(R Z7447 u92 92),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z4760 u8 8) u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1338,Z5406,Z1338,Z1338⟩,⟨(R (R u45 Z2312 45) u46 46),(R (R Z6456 u88 88) u92 92),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨(R u128 (R u124 Z3291 124) 128),(R (R Z7736 u30 30) u92 92),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨(R u107 Z556 107),Z4929,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5662 u27 27) u91 91),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2529 49),(R Z6821 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3555⟩,⟨⟨Z828,(R Z5078 u78 78),Z828,Z828⟩,⟨(R u45 Z1892 45),Z5772,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2748,(R Z7316 u16 16),Z2748,Z2748⟩,Z3811⟩⟩,⟨⟨⟨Z176,(R (R Z4484 u27 27) u91 91),Z176,Z176⟩,⟨Z1139,Z5261,Z1139,Z1139⟩,⟨Z2101,(R Z6270 u16 16),Z2101,Z2101⟩,⟨(R (R Z3021 u27 27) u60 60),(R Z7506 u88 88),(R (R Z3021 u27 27) u60 60),(R (R Z3021 u27 27) u60 60)⟩⟩,⟨⟨(R u70 Z383 70),(R Z4794 u8 8),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1477,(R (R (R Z5448 u22 22) u27 27) u91 91),Z1477,Z1477⟩,⟨(R u109 Z2357 109),(R (R Z6562 u92 92) u122 122),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3320,(R Z7782 u30 30),Z3320,Z3320⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4990,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨Z1746,(R (R Z5681 u27 27) u91 91),Z1746,Z1746⟩,⟨(R u49 Z2588 49),Z6858,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3620⟩,⟨⟨Z926,(R Z5126 u78 78),Z926,Z926⟩,⟨(R (R Z1967 u6 6) u46 46),Z5809,(R (R Z1967 u6 6) u46 46),(R (R Z1967 u6 6) u46 46)⟩,⟨Z2782,(R (R Z7358 u16 16) u92 92),Z2782,Z2782⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3876,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z933 u81 81),(R (R (R Z5131 u27 27) u78 78) u91 91),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u70 Z1979 70),Z5837,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2792,(R (R Z7365 u16 16) u30 30),Z2792,Z2792⟩⟩,⟨⟨Z182,(R (R Z4496 u27 27) u91 91),Z182,Z182⟩,⟨(R u87 Z1186 87),Z5269,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6284 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3042 107),(R Z7526 u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u70 Z392 70),(R (R Z4809 u8 8) u22 22),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1492,(R Z5455 u22 22),Z1492,Z1492⟩,⟨(R Z2381 u78 78),(R Z6577 u30 30),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3351,(R Z7788 u30 30),Z3351,Z3351⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4995 u27 27) u91 91),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1768,(R (R Z5687 u27 27) u91 91),Z1768,Z1768⟩,⟨(R u113 Z2613 113),(R Z6872 u122 122),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3654⟩⟩,⟨⟨⟨Z35,Z4084,Z35,Z35⟩,⟨Z994,(R Z5156 u78 78),Z994,Z994⟩,⟨Z2028,Z5976,Z2028,Z2028⟩,⟨(R u87 Z2832 87),(R Z7402 u30 30),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4604,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R (R Z1223 u22 22) u23 23),Z5297,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u43 Z2216 43),Z6340,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u109 Z3145 109),(R (R (R Z7650 u88 88) u92 92) u122 122),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z472,(R Z4859 u8 8),Z472,Z472⟩,⟨Z1552,(R (R Z5591 u27 27) u91 91),Z1552,Z1552⟩,⟨(R u128 Z2477 128),Z6676,(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3456⟩,⟨⟨(R Z747 u16 16),Z5020,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1819 107),Z5710,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u124 Z2665 124),(R (R Z7186 u16 16) u122 122),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3713⟩⟩,⟨⟨⟨Z88,(R Z4172 u78 78),Z88,Z88⟩,⟨Z1018,(R Z5192 u78 78),Z1018,Z1018⟩,⟨Z2055,Z6118,Z2055,Z2055⟩,⟨(R Z2864 u64 64),(R Z7434 u92 92),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R u70 Z297 70) u78 78),(R (R Z4733 u8 8) u78 78),(R (R u70 Z297 70) u78 78),(R (R u70 Z297 70) u78 78)⟩,⟨Z1307,Z5374,Z1307,Z1307⟩,⟨(R u107 Z2240 107),(R Z6416 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3211,(R (R Z7688 u30 30) u92 92),Z3211,Z3211⟩⟩,⟨⟨(R Z510 u78 78),(R Z4911 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u87 Z1606 87),Z5631,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2515 113),Z6788,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3517⟩,⟨⟨Z810,(R Z5062 u78 78),Z810,Z810⟩,⟨Z1873,Z5755,Z1873,Z1873⟩,⟨(R u113 Z2712 113),(R (R Z7295 u16 16) u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3767⟩⟩,⟨⟨⟨Z150,(R Z4364 u22 22),Z150,Z150⟩,⟨(R u87 Z1072 87),(R (R Z5249 u27 27) u91 91),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2088,(R Z6242 u16 16),Z2088,Z2088⟩,⟨(R Z2942 u122 122),(R Z7453 u30 30),(R Z2942 u122 122),(R Z2942 u122 122)⟩⟩,⟨⟨Z335,(R (R Z4769 u8 8) u22 22),Z335,Z335⟩,⟨(R (R Z1355 u92 92) u122 122),(R Z5433 u22 22),(R (R Z1355 u92 92) u122 122),(R (R Z1355 u92 92) u122 122)⟩,⟨(R u109 Z2317 109),(R Z6476 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R (R Z7757 u92 92) u122 122),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4940 u27 27) u91 91),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1672 u88 88) u92 92),(R (R Z5667 u27 27) u91 91),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R u113 Z2551 113),(R (R Z6839 u30 30) u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3591⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5086 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1925 109),Z5778,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2768,(R (R (R Z7334 u16 16) u30 30) u88 88),Z2768,Z2768⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z958 u23 23) u27 27),(R (R (R Z5136 u27 27) u78 78) u91 91),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R u70 Z1985 70),Z5843,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R Z2809 u23 23),(R Z7377 u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z187,(R (R Z4508 u27 27) u91 91),Z187,Z187⟩,⟨(R u87 Z1191 87),Z5273,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R Z2177 u46 46),Z6300,(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨(R u45 Z3108 45),(R (R Z7569 u30 30) u88 88),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z406,(R Z4827 u8 8),Z406,Z406⟩,⟨Z1503,(R Z5460 u22 22),Z1503,Z1503⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6584 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3359,Z7798,Z3359,Z3359⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z5000 u27 27) u91 91),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1774,(R (R Z5692 u27 27) u91 91),Z1774,Z1774⟩,⟨Z2626,(R (R Z7109 u30 30) u88 88),Z2626,Z2626⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4108,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z998,(R Z5165 u78 78),Z998,Z998⟩,⟨Z2038,(R Z5992 u92 92),Z2038,Z2038⟩,⟨Z2841,(R Z7409 u122 122),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z231 65),Z4656,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1227 u8 8) u22 22),(R (R Z5352 u27 27) u91 91),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u43 Z2222 43),(R Z6356 u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3153,(R (R Z7655 u30 30) u88 88),Z3153,Z3153⟩⟩,⟨⟨Z479,(R Z4868 u8 8),Z479,Z479⟩,⟨Z1563,(R (R Z5596 u27 27) u91 91),Z1563,Z1563⟩,⟨(R u49 Z2491 49),Z6742,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3463⟩,⟨⟨Z751,Z5032,Z751,Z751⟩,⟨Z1837,Z5715,Z1837,Z1837⟩,⟨(R u124 Z2671 124),Z7196,(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4204,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5200,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2063,Z6140,Z2063,Z2063⟩,⟨(R u128 Z2868 128),Z7438,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z315,(R Z4741 u8 8),Z315,Z315⟩,⟨Z1315,Z5380,Z1315,Z1315⟩,⟨(R u43 Z2246 43),Z6430,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3236 u64 64),(R (R Z7703 u30 30) u122 122),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4917 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u87 Z1618 87),(R (R Z5654 u27 27) u91 91),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2522,(R Z6797 u30 30),Z2522,Z2522⟩,Z3525⟩,⟨⟨Z820,(R Z5066 u78 78),Z820,Z820⟩,⟨Z1882,Z5763,Z1882,Z1882⟩,⟨(R u113 Z2719 113),(R Z7299 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3774⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4469 u27 27) u91 91),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u87 Z1083 87),(R (R Z5253 u27 27) u91 91),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2093,(R (R Z6254 u16 16) u92 92),Z2093,Z2093⟩,⟨Z2964,(R (R Z7459 u30 30) u122 122),Z2964,Z2964⟩⟩,⟨⟨(R u87 Z342 87),(R Z4780 u8 8),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1424,(R Z5439 u22 22),Z1424,Z1424⟩,⟨(R u109 Z2323 109),(R Z6496 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 (R u124 Z3302 124) 128),(R Z7772 u30 30),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨Z592,(R Z4958 u22 22),Z592,Z592⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5672 u27 27) u91 91),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2558 113),(R Z6848 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3613⟩,⟨⟨(R Z906 u22 22),(R (R Z5094 u22 22) u78 78),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1939,Z5789,Z1939,Z1939⟩,⟨Z2774,(R (R Z7340 u16 16) u88 88),Z2774,Z2774⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z969 87),(R Z5144 u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1990,Z5859,Z1990,Z1990⟩,⟨(R u87 Z2820 87),(R Z7385 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z191,Z4536,Z191,Z191⟩,⟨(R (R u87 Z1195 87) u88 88),Z5278,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R (R Z2202 u108 108) u122 122),(R Z6310 u92 92),(R (R Z2202 u108 108) u122 122),(R (R Z2202 u108 108) u122 122)⟩,⟨(R u45 Z3117 45),(R (R Z7595 u92 92) u122 122),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4841 u8 8) u27 27) u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1514,(R Z5495 u22 22),Z1514,Z1514⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6594 u30 30) u122 122),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3417,Z7837,Z3417,Z3417⟩⟩,⟨⟨(R Z665 u78 78),Z5008,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1780,(R (R Z5697 u27 27) u91 91),Z1780,Z1780⟩,⟨(R Z2650 u60 60),(R Z7141 u30 30),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4141 u27 27) u78 78) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1002,(R Z5173 u78 78),Z1002,Z1002⟩,⟨Z2046,Z6000,Z2046,Z2046⟩,⟨Z2847,(R Z7421 u122 122),Z2847,Z2847⟩⟩,⟨⟨(R u70 Z277 70),Z4692,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1287,(R (R Z5357 u27 27) u91 91),Z1287,Z1287⟩,⟨(R u107 Z2232 107),Z6372,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7661 u88 88),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨Z495,(R Z4879 u8 8),Z495,Z495⟩,⟨Z1572,Z5606,Z1572,Z1572⟩,⟨(R u49 Z2505 49),(R Z6773 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3489⟩,⟨⟨Z764,Z5043,Z764,Z764⟩,⟨Z1853,Z5732,Z1853,Z1853⟩,⟨Z2677,(R Z7246 u122 122),Z2677,Z2677⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4224,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z5235 u27 27) u91 91),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2078,(R Z6170 u16 16),Z2078,Z2078⟩,⟨(R u128 Z2874 128),(R Z7442 u122 122),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),(R (R (R (R Z4756 u8 8) u27 27) u78 78) u91 91),(R (R Z324 u8 8) u23 23),(R (R Z324 u8 8) u23 23)⟩,⟨Z1322,Z5385,Z1322,Z1322⟩,⟨(R u45 Z2309 45),(R Z6442 u122 122),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u128 Z3244 128),(R (R Z7733 u30 30) u92 92),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4925 u27 27) u91 91),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z5658 u27 27) u91 91),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u49 Z2526 49),Z6812,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3550⟩,⟨⟨(R Z825 u78 78),(R Z5071 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R Z1888 u108 108),Z5768,(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨Z2734,(R (R Z7308 u16 16) u88 88),Z2734,Z2734⟩,Z3799⟩⟩,⟨⟨⟨Z173,(R (R Z4475 u27 27) u91 91),Z173,Z173⟩,⟨(R u70 Z1129 70),Z5258,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z2097,(R (R Z6260 u16 16) u30 30),Z2097,Z2097⟩,⟨Z2999,(R (R Z7502 u88 88) u92 92),Z2999,Z2999⟩⟩,⟨⟨Z348,(R Z4789 u8 8),Z348,Z348⟩,⟨(R (R Z1437 u27 27) u60 60),(R (R (R Z5445 u22 22) u27 27) u91 91),(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R u109 Z2327 109),(R (R Z6536 u30 30) u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u128 (R u124 Z3309 124) 128),(R Z7777 u30 30),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨(R Z613 u108 108),Z4981,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1742,(R (R Z5678 u27 27) u91 91),Z1742,Z1742⟩,⟨(R u49 Z2578 49),(R Z6852 u30 30),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3617⟩,⟨⟨Z922,(R Z5119 u78 78),Z922,Z922⟩,⟨Z1955,Z5798,Z1955,Z1955⟩,⟨Z2779,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2779,Z2779⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4004 u8 8) u27 27) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z990,(R Z5150 u78 78),Z990,Z990⟩,⟨Z2018,Z5871,Z2018,Z2018⟩,⟨(R u87 Z2828 87),(R Z7392 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u1 Z205 1),Z4568,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R u87 Z1199 87) u88 88),Z5291,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u43 Z2210 43),Z6326,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u109 Z3137 109),(R (R (R Z7643 u30 30) u88 88) u92 92),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z455,(R (R (R Z4845 u8 8) u27 27) u91 91),Z455,Z455⟩,⟨Z1518,(R (R Z5587 u27 27) u91 91),Z1518,Z1518⟩,⟨(R (R Z2457 u16 16) u46 46),Z6657,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,Z3451⟩,⟨⟨(R (R (R Z696 u6 6) u30 30) u46 46),Z5014,(R (R (R Z696 u6 6) u30 30) u46 46),(R (R (R Z696 u6 6) u30 30) u46 46)⟩,⟨(R u43 Z1789 43),(R (R Z5703 u27 27) u91 91),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2654 u60 60),(R (R Z7179 u16 16) u30 30),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3707⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4152 u78 78),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1006,(R Z5181 u78 78),Z1006,Z1006⟩,⟨Z2050,(R Z6024 u122 122),Z2050,Z2050⟩,⟨Z2856,(R Z7426 u88 88),Z2856,Z2856⟩⟩,⟨⟨(R u70 Z289 70),Z4704,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R (R Z1302 u81 81) u91 91),(R (R Z5362 u27 27) u91 91),(R (R Z1302 u81 81) u91 91),(R (R Z1302 u81 81) u91 91)⟩,⟨(R u107 Z2236 107),(R Z6404 u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u128 Z3198 128),(R Z7675 u88 88),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z505,(R Z4899 u8 8),Z505,Z505⟩,⟨Z1588,Z5611,Z1588,Z1588⟩,⟨(R u113 Z2509 113),Z6782,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3496⟩,⟨⟨Z775,Z5052,Z775,Z775⟩,⟨Z1862,Z5746,Z1862,Z1862⟩,⟨(R u49 Z2688 49),(R (R Z7255 u92 92) u122 122),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4296,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1065 u22 22) u23 23),Z5239,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2082,Z6216,Z2082,Z2082⟩,⟨(R u128 Z2883 128),(R Z7448 u92 92),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z330,(R (R Z4761 u8 8) u78 78),Z330,Z330⟩,⟨Z1339,Z5408,Z1339,Z1339⟩,⟨(R u109 Z2313 109),(R (R Z6458 u30 30) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u128 Z3292 128),(R (R Z7737 u30 30) u92 92),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R Z559 u91 91),Z4930,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5663 u27 27) u91 91),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2530 49),(R Z6823 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3557⟩,⟨⟨(R Z829 u78 78),(R Z5080 u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u45 Z1904 45),Z5773,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R Z2756 u22 22),(R (R Z7320 u16 16) u88 88),(R Z2756 u22 22),(R Z2756 u22 22)⟩,Z3813⟩⟩,⟨⟨⟨Z178,(R (R Z4488 u27 27) u91 91),Z178,Z178⟩,⟨(R u70 Z1140 70),Z5264,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6272 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7507 u88 88),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z384,(R Z4795 u8 8),Z384,Z384⟩,⟨Z1481,(R (R (R Z5449 u22 22) u27 27) u91 91),Z1481,Z1481⟩,⟨(R u109 Z2358 109),(R (R Z6564 u92 92) u122 122),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3322,(R Z7783 u30 30),Z3322,Z3322⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R (R Z4991 u27 27) u91 91),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨Z1749,(R (R Z5682 u27 27) u91 91),Z1749,Z1749⟩,⟨(R u113 Z2602 113),Z6863,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3635⟩,⟨⟨Z927,(R (R (R Z5127 u27 27) u78 78) u91 91),Z927,Z927⟩,⟨(R (R Z1969 u6 6) u46 46),Z5816,(R (R Z1969 u6 6) u46 46),(R (R Z1969 u6 6) u46 46)⟩,⟨Z2784,(R (R (R Z7360 u16 16) u92 92) u122 122),Z2784,Z2784⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3878,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z934 u81 81),(R (R (R Z5132 u27 27) u78 78) u91 91),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1980,Z5838,Z1980,Z1980⟩,⟨Z2795,(R (R Z7366 u16 16) u30 30),Z2795,Z2795⟩⟩,⟨⟨Z184,(R (R Z4497 u27 27) u91 91),Z184,Z184⟩,⟨(R u87 Z1187 87),Z5270,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2155,(R (R Z6288 u16 16) u122 122),Z2155,Z2155⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7528 u92 92),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u70 Z394 70),(R (R Z4811 u8 8) u22 22),(R u70 Z394 70),(R u70 Z394 70)⟩,⟨Z1493,(R Z5456 u22 22),Z1493,Z1493⟩,⟨Z2382,(R Z6578 u30 30),Z2382,Z2382⟩,⟨Z3352,(R Z7791 u30 30),Z3352,Z3352⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4996 u27 27) u91 91),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1770,(R (R Z5688 u27 27) u91 91),Z1770,Z1770⟩,⟨(R u113 Z2614 113),(R (R Z7059 u16 16) u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3658⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4092,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z995,(R Z5157 u78 78),Z995,Z995⟩,⟨Z2032,Z5978,Z2032,Z2032⟩,⟨(R u87 Z2833 87),Z7405,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4616,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z5315 u22 22) u27 27) u91 91),(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,⟨(R u43 Z2217 43),(R Z6342 u122 122),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u109 Z3147 109),(R (R Z7652 u30 30) u88 88),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z475,(R Z4863 u8 8),Z475,Z475⟩,⟨Z1554,(R (R Z5592 u27 27) u91 91),Z1554,Z1554⟩,⟨(R u128 Z2481 128),(R Z6684 u122 122),(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3458⟩,⟨⟨(R Z748 u16 16),Z5028,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1827 107),Z5711,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2667,Z7191,Z2667,Z2667⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4181 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1019,(R (R Z5196 u27 27) u91 91),Z1019,Z1019⟩,⟨Z2057,(R Z6124 u88 88),Z2057,Z2057⟩,⟨(R Z2865 u64 64),(R Z7435 u30 30),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R u70 Z298 70) u78 78),(R Z4735 u8 8),(R (R u70 Z298 70) u78 78),(R (R u70 Z298 70) u78 78)⟩,⟨Z1309,Z5375,Z1309,Z1309⟩,⟨(R (R u107 Z2241 107) u108 108),Z6422,(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,⟨(R Z3232 u64 64),(R Z7689 u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4913 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u87 Z1612 87),Z5637,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2516 113),Z6790,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3519⟩,⟨⟨Z811,(R Z5063 u78 78),Z811,Z811⟩,⟨Z1875,Z5757,Z1875,Z1875⟩,⟨(R u113 Z2713 113),(R Z7296 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3769⟩⟩,⟨⟨⟨Z156,(R (R Z4421 u27 27) u91 91),Z156,Z156⟩,⟨Z1076,(R (R Z5250 u27 27) u91 91),Z1076,Z1076⟩,⟨Z2089,(R Z6244 u16 16),Z2089,Z2089⟩,⟨Z2952,(R Z7455 u30 30),Z2952,Z2952⟩⟩,⟨⟨(R u87 Z336 87),(R (R (R Z4772 u8 8) u27 27) u91 91),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R Z1356 u92 92) u122 122),(R Z5434 u22 22),(R (R Z1356 u92 92) u122 122),(R (R Z1356 u92 92) u122 122)⟩,⟨(R u109 Z2320 109),(R Z6480 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 (R u124 Z3297 124) 128),(R Z7769 u30 30),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4953 u22 22),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1678,(R (R Z5668 u27 27) u91 91),Z1678,Z1678⟩,⟨(R u113 Z2552 113),(R Z6842 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3595⟩,⟨⟨Z883,(R Z5087 u78 78),Z883,Z883⟩,⟨(R u109 Z1930 109),Z5782,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2769,(R (R Z7337 u16 16) u88 88),Z2769,Z2769⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z959 u23 23),(R (R (R Z5137 u27 27) u78 78) u91 91),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1986,Z5852,Z1986,Z1986⟩,⟨(R Z2811 u23 23),(R Z7379 u16 16),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z188,(R (R Z4509 u27 27) u91 91),Z188,Z188⟩,⟨(R u87 Z1192 87),Z5275,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R Z2178 u46 46),(R Z6304 u88 88),(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨(R u45 Z3111 45),(R Z7572 u88 88),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4838 u8 8) u27 27) u91 91),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1509,(R Z5480 u22 22),Z1509,Z1509⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6586 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3382,Z7803,Z3382,Z3382⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z5001 u27 27) u91 91),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1775,(R (R Z5693 u27 27) u91 91),Z1775,Z1775⟩,⟨Z2628,(R Z7112 u88 88),Z2628,Z2628⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4116,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z999,(R Z5167 u78 78),Z999,Z999⟩,⟨Z2041,(R Z5993 u30 30),Z2041,Z2041⟩,⟨Z2843,Z7412,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z233 65),Z4660,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1254,(R (R Z5353 u27 27) u91 91),Z1254,Z1254⟩,⟨(R u43 Z2223 43),(R Z6364 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3158,(R (R Z7656 u30 30) u88 88),Z3158,Z3158⟩⟩,⟨⟨Z483,(R Z4872 u8 8),Z483,Z483⟩,⟨(R Z1568 u78 78),(R (R Z5597 u27 27) u91 91),(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u49 Z2495 49),Z6758,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3465⟩,⟨⟨Z752,Z5034,Z752,Z752⟩,⟨Z1841,Z5716,Z1841,Z1841⟩,⟨(R u124 Z2672 124),(R Z7200 u122 122),(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4205 u27 27) u91 91),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5207,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2066,Z6148,Z2066,Z2066⟩,⟨Z2869,Z7439,Z2869,Z2869⟩⟩,⟨⟨Z318,(R Z4743 u8 8),Z318,Z318⟩,⟨Z1316,Z5381,Z1316,Z1316⟩,⟨(R u43 Z2247 43),Z6432,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u128 Z3238 128),(R Z7721 u122 122),(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4919 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1621 u91 91),(R (R Z5655 u27 27) u91 91),(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u49 Z2523 49),Z6800,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3545⟩,⟨⟨Z821,(R Z5067 u78 78),Z821,Z821⟩,⟨(R Z1884 u108 108),Z5764,(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R u113 Z2720 113),(R Z7301 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3793⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4471 u27 27) u91 91),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1093 u81 81),(R (R Z5254 u27 27) u91 91),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z2094,(R (R Z6256 u16 16) u92 92),Z2094,Z2094⟩,⟨Z2965,Z7462,Z2965,Z2965⟩⟩,⟨⟨(R u87 Z343 87),(R Z4783 u8 8),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1425,(R Z5442 u22 22),Z1425,Z1425⟩,⟨(R u109 Z2324 109),(R Z6526 u122 122),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 (R u124 Z3303 124) 128),(R Z7773 u30 30),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨Z593,(R Z4961 u22 22),Z593,Z593⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5673 u27 27) u91 91),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2575,(R Z6849 u30 30),Z2575,Z2575⟩,Z3614⟩,⟨⟨Z907,(R (R Z5098 u22 22) u78 78),Z907,Z907⟩,⟨Z1943,Z5791,Z1943,Z1943⟩,⟨Z2776,(R (R Z7343 u16 16) u92 92),Z2776,Z2776⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3976 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z981 87),(R Z5146 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1996,Z5862,Z1996,Z1996⟩,⟨(R u87 Z2822 87),(R (R Z7386 u16 16) u122 122),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z192,Z4540,Z192,Z192⟩,⟨(R (R u87 Z1196 87) u88 88),Z5284,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R Z2203 u108 108),(R Z6312 u92 92),(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨(R u45 Z3119 45),(R Z7601 u30 30),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4842 u8 8) u27 27) u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1515,(R Z5498 u22 22),Z1515,Z1515⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6606,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3432,Z7843,Z3432,Z3432⟩⟩,⟨⟨(R (R (R Z693 u6 6) u16 16) u46 46),Z5010,(R (R (R Z693 u6 6) u16 16) u46 46),(R (R (R Z693 u6 6) u16 16) u46 46)⟩,⟨Z1781,(R (R Z5698 u27 27) u91 91),Z1781,Z1781⟩,⟨Z2651,(R Z7173 u16 16),Z2651,Z2651⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4143 u27 27) u78 78) u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1003,(R Z5176 u78 78),Z1003,Z1003⟩,⟨Z2047,Z6006,Z2047,Z2047⟩,⟨Z2850,(R Z7423 u88 88),Z2850,Z2850⟩⟩,⟨⟨(R u70 Z283 70),Z4696,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨Z1290,(R (R Z5358 u27 27) u91 91),Z1290,Z1290⟩,⟨(R u107 Z2233 107),Z6380,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7668 u88 88),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z499,(R Z4884 u8 8),Z499,Z499⟩,⟨Z1575,Z5607,Z1575,Z1575⟩,⟨(R u113 Z2506 113),(R Z6774 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3491⟩,⟨⟨Z772,Z5047,Z772,Z772⟩,⟨Z1856,Z5733,Z1856,Z1856⟩,⟨Z2681,(R (R Z7248 u30 30) u92 92),Z2681,Z2681⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4236,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1042,Z5236,Z1042,Z1042⟩,⟨Z2079,Z6182,Z2079,Z2079⟩,⟨(R u128 Z2877 128),(R (R Z7444 u30 30) u92 92),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),(R (R Z4757 u8 8) u78 78),(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨Z1323,Z5389,Z1323,Z1323⟩,⟨(R u45 Z2310 45),(R Z6444 u122 122),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u128 Z3246 128),(R (R Z7734 u30 30) u92 92),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u107 Z547 107),Z4926,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z5659 u27 27) u91 91),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u49 Z2527 49),(R (R Z6819 u88 88) u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3551⟩,⟨⟨(R Z826 u78 78),(R Z5072 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R Z1889 u108 108),Z5769,(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨Z2745,(R (R Z7311 u16 16) u30 30),Z2745,Z2745⟩,Z3800⟩⟩,⟨⟨⟨Z174,(R (R Z4476 u27 27) u91 91),Z174,Z174⟩,⟨(R u70 Z1131 70),Z5259,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2099,(R Z6261 u16 16),Z2099,Z2099⟩,⟨(R u43 Z3011 43),(R (R Z7503 u30 30) u88 88),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u70 Z380 70),(R Z4791 u8 8),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R Z1439 u60 60),(R (R (R Z5446 u22 22) u27 27) u91 91),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 Z2328 109),(R Z6540 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 Z3314 128),(R Z7778 u30 30),(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4985,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨Z1743,(R (R Z5679 u27 27) u91 91),Z1743,Z1743⟩,⟨(R u49 Z2579 49),Z6856,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3618⟩,⟨⟨Z923,(R Z5120 u78 78),Z923,Z923⟩,⟨(R Z1964 u46 46),Z5806,(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨Z2780,(R (R Z7356 u16 16) u92 92),Z2780,Z2780⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4048 u8 8),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z991,(R Z5151 u78 78),Z991,Z991⟩,⟨Z2020,Z5964,Z2020,Z2020⟩,⟨(R u87 Z2829 87),(R Z7399 u88 88),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u1 Z206 1),Z4572,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1200 87),Z5293,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u43 Z2212 43),Z6328,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u109 Z3139 109),(R (R Z7646 u88 88) u92 92),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z459,(R (R (R Z4847 u8 8) u27 27) u91 91),Z459,Z459⟩,⟨Z1546,(R (R Z5588 u27 27) u91 91),Z1546,Z1546⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6658,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3452⟩,⟨⟨(R (R (R (R Z697 u6 6) u16 16) u30 30) u46 46),Z5015,(R (R (R (R Z697 u6 6) u16 16) u30 30) u46 46),(R (R (R (R Z697 u6 6) u16 16) u30 30) u46 46)⟩,⟨(R u43 Z1801 43),(R (R Z5704 u27 27) u91 91),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u124 Z2659 124),(R Z7180 u16 16),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4157 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1007,(R Z5182 u78 78),Z1007,Z1007⟩,⟨Z2051,(R Z6106 u16 16),Z2051,Z2051⟩,⟨Z2859,(R Z7428 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u70 Z292 70),Z4708,(R u70 Z292 70),(R u70 Z292 70)⟩,⟨(R (R Z1304 u81 81) u91 91),Z5363,(R (R Z1304 u81 81) u91 91),(R (R Z1304 u81 81) u91 91)⟩,⟨(R u107 Z2237 107),Z6406,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u128 Z3199 128),(R Z7678 u88 88),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4904 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1593 u23 23) u27 27),Z5612,(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u113 Z2511 113),(R Z6783 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3498⟩,⟨⟨Z776,Z5056,Z776,Z776⟩,⟨Z1863,Z5749,Z1863,Z1863⟩,⟨(R u49 Z2694 49),(R Z7257 u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4324 u22 22) u27 27) u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1067 u22 22),Z5240,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z2084,(R Z6236 u16 16),Z2084,Z2084⟩,⟨(R Z2889 u88 88),(R Z7449 u92 92),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z331,(R (R Z4763 u8 8) u78 78),Z331,Z331⟩,⟨Z1341,Z5410,Z1341,Z1341⟩,⟨(R u109 Z2314 109),(R (R Z6460 u30 30) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u128 Z3293 128),(R (R Z7738 u30 30) u92 92),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨Z565,Z4932,Z565,Z565⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5664 u27 27) u91 91),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2531 49),(R Z6824 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3561⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5081 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u45 Z1905 45),Z5774,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2757 u22 22),(R (R Z7323 u16 16) u30 30),(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3817⟩⟩,⟨⟨⟨Z179,(R (R Z4492 u27 27) u91 91),Z179,Z179⟩,⟨(R u70 Z1141 70),Z5266,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6276 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7512 u92 92),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z386,(R Z4797 u8 8),Z386,Z386⟩,⟨(R Z1489 u30 30),(R (R (R Z5450 u22 22) u27 27) u91 91),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2360 109),(R Z6572 u30 30),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3325,(R Z7784 u30 30),Z3325,Z3325⟩⟩,⟨⟨Z618,(R (R Z4992 u27 27) u91 91),Z618,Z618⟩,⟨Z1754,(R (R Z5683 u27 27) u91 91),Z1754,Z1754⟩,⟨(R u113 Z2603 113),Z6869,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3639⟩,⟨⟨(R Z930 u81 81),(R (R (R Z5128 u27 27) u78 78) u91 91),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1970,Z5818,Z1970,Z1970⟩,⟨Z2786,(R (R Z7362 u16 16) u30 30),Z2786,Z2786⟩,Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29999 ok29999)
