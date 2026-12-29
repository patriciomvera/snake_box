import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s29518 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 218447) (lf 3589) (lf 3589)) (node (lf 20003) (lf 6063277284020248) (lf 20003) (lf 20003)) (node (lf 8471211551) (lf 34150111276) (lf 8471211551) (lf 8471211551)) (node (lf 118467) (lf 12939141603348) (lf 118467) (lf 118467))) (node (node (lf 4758337233296296964) (lf 11222520970264) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 61166217) (lf 12390725860380) (lf 61166217) (lf 61166217)) (node (lf 31329718981) (lf 7473132521691208) (lf 31329718981) (lf 31329718981)) (node (lf 121453) (lf 31985818686) (lf 121453) (lf 121453))) (node (node (lf 27824823943) (lf 30112040500) (lf 27824823943) (lf 27824823943)) (node (lf 14914706983) (lf 34144819228) (lf 14914706983) (lf 14914706983)) (node (lf 30253883025) (lf 15972892725286) (lf 30253883025) (lf 30253883025)) (node (lf 66973367) (lf 12254897004586) (lf 66973367) (lf 66973367))) (node (node (lf 40185491) (lf 15415749136400) (lf 40185491) (lf 40185491)) (node (lf 64318117) (lf 7259822969346088) (lf 64318117) (lf 64318117)) (node (lf 59093705) (lf 8175711867140104) (lf 59093705) (lf 59093705)) (lf 199973))) (node (node (node (lf 75403) (lf 207763) (lf 75403) (lf 75403)) (node (lf 23264053893) (lf 7470927055968280) (lf 23264053893) (lf 23264053893)) (node (lf 5839625836689654788) (lf 17483246905390) (lf 5839625836689654788) (lf 5839625836689654788)) (node (lf 30722629) (lf 11429486808100) (lf 30722629) (lf 30722629))) (node (node (lf 7048438653193348) (lf 26219669532) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 25144678027) (lf 14178781253660) (lf 25144678027) (lf 25144678027)) (node (lf 61710027) (lf 34150128718) (lf 61710027) (lf 61710027)) (node (lf 62772911) (lf 11704339026980) (lf 62772911) (lf 62772911))) (node (node (lf 18702447682056) (lf 30117283400) (lf 18702447682056) (lf 18702447682056)) (node (lf 6589010449) (lf 6133921711937566) (lf 6589010449) (lf 6589010449)) (node (lf 108227) (lf 16795500062288) (lf 108227) (lf 108227)) (node (lf 59965) (lf 8597928898754602) (lf 59965) (lf 59965))) (node (node (lf 40185481) (lf 7190000759236624) (lf 40185481) (lf 40185481)) (node (lf 48064151) (lf 7190141419416616) (lf 48064151) (lf 48064151)) (node (lf 113307) (lf 12940773718030) (lf 113307) (lf 113307)) (lf 216367))) (node (node (node (lf 51712645) (lf 203119) (lf 51712645) (lf 51712645)) (node (lf 5299825684777029154) (lf 15417361852440) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 101959) (lf 7262023603230772) (lf 101959) (lf 101959)) (node (lf 27577895) (lf 16789874468902) (lf 27577895) (lf 27577895))) (node (node (lf 45425285) (lf 13424498599966) (lf 45425285) (lf 45425285)) (node (lf 14645748269) (lf 13767268129820) (lf 14645748269) (lf 14645748269)) (node (lf 62235341) (lf 15347297571854) (lf 62235341) (lf 62235341)) (node (lf 62511336) (lf 12941289617444) (lf 62511336) (lf 62511336))) (node (node (lf 40708755) (lf 5921439209238544) (lf 40708755) (lf 40708755)) (node (lf 5516420955310408722) (lf 7190002638284830) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 8600133718083732) (lf 21510519816) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 222127) (lf 31703727152) (lf 222127) (lf 222127))) (node (node (lf 12803069781130) (lf 15420580993040) (lf 12803069781130) (lf 12803069781130)) (node (lf 8202774059) (lf 17483245332520) (lf 8202774059) (lf 8202774059)) (node (lf 47645) (lf 15962004807694) (lf 47645) (lf 47645)) (lf 219447))) (node (node (node (lf 43848327) (lf 221565) (lf 43848327) (lf 43848327)) (node (lf 6587436553) (lf 7472851201331224) (lf 6587436553) (lf 6587436553)) (node (lf 10890808841) (lf 7473267544726582) (lf 10890808841) (lf 10890808841)) (node (lf 61197001) (lf 31985818672) (lf 61197001) (lf 61197001))) (node (node (lf 6316367371) (lf 14594745608232) (lf 6316367371) (lf 6316367371)) (node (lf 8468586027) (lf 14043220831260) (lf 8468586027) (lf 8468586027)) (node (lf 7825252091006094) (lf 26348660292) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 59957) (lf 22296420390) (lf 59957) (lf 59957))) (node (node (lf 28628560531) (lf 12526286288912) (lf 28628560531) (lf 28628560531)) (node (lf 15717393941) (lf 7472852006637598) (lf 15717393941) (lf 15717393941)) (node (lf 108183) (lf 8174200038640648) (lf 108183) (lf 108183)) (node (lf 217369) (lf 8317006091683900) (lf 217369) (lf 217369))) (node (node (lf 7821947101064334) (lf 14176633763864) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 96829) (lf 15417635531820) (lf 96829) (lf 96829)) (node (lf 15491736383648) (lf 21513658388) (lf 15491736383648) (lf 15491736383648)) (lf 197959)))) (node (node (node (node (lf 9739) (lf 214357) (lf 9739) (lf 9739)) (node (lf 85667) (lf 6555858496933912) (lf 85667) (lf 85667)) (node (lf 21861264546846) (lf 15417367619630) (lf 21861264546846) (lf 21861264546846)) (node (lf 124611) (lf 12251947361300) (lf 124611) (lf 124611))) (node (node (lf 22720877191) (lf 13770107686936) (lf 22720877191) (lf 22720877191)) (node (lf 6320051723) (lf 14039999593500) (lf 6320051723) (lf 6320051723)) (node (lf 31329718921) (lf 15420864109640) (lf 31329718921) (lf 31329718921)) (node (lf 62248653) (lf 16795511613520) (lf 62248653) (lf 62248653))) (node (node (lf 7259957204161670) (lf 30112564790) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 23533014671) (lf 30120388636) (lf 23533014671) (lf 23533014671)) (node (lf 59089613) (lf 28369254448) (lf 59089613) (lf 59089613)) (node (lf 25854391406680) (lf 15965762904106) (lf 25854391406680) (lf 25854391406680))) (node (node (lf 48049811) (lf 6556132301101072) (lf 48049811) (lf 48049811)) (node (lf 32932981397) (lf 7048854174194728) (lf 32932981397) (lf 32932981397)) (node (lf 48733) (lf 14311925775368) (lf 48733) (lf 48733)) (lf 208165))) (node (node (node (lf 99987) (lf 202083) (lf 99987) (lf 99987)) (node (lf 30781295237) (lf 7048852026711064) (lf 30781295237) (lf 30781295237)) (node (lf 28642218693) (lf 7260511774731316) (lf 28642218693) (lf 28642218693)) (node (lf 64344805) (lf 12941315307556) (lf 64344805) (lf 64344805))) (node (node (lf 71179) (lf 26221245468) (lf 71179) (lf 71179)) (node (lf 8245123388097674) (lf 12392604915740) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 14649955909) (lf 14521856968712) (lf 14649955909) (lf 14649955909)) (node (lf 66969295) (lf 8596691142857764) (lf 66969295) (lf 66969295))) (node (node (lf 21647138441) (lf 30118348364) (lf 21647138441) (lf 21647138441)) (node (lf 10699422554935312) (lf 7048715393062942) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 15725791765) (lf 9776435567624) (lf 15725791765) (lf 15725791765)) (node (lf 17557085609182) (lf 23907034160) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 42283657) (lf 17478944057360) (lf 42283657) (lf 42283657)) (node (lf 16929599868054) (lf 17479218785320) (lf 16929599868054) (lf 16929599868054)) (node (lf 128723) (lf 16239308625934) (lf 128723) (lf 128723)) (lf 208177))) (node (node (node (lf 43330181) (lf 203659) (lf 43330181) (lf 43330181)) (node (lf 23532490375) (lf 7190139271932952) (lf 23532490375) (lf 23532490375)) (node (lf 5876288089845695494) (lf 7473267276291124) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 64869095) (lf 13491876431914) (lf 64869095) (lf 64869095))) (node (node (lf 23123268740) (lf 14182426123294) (lf 23123268740) (lf 23123268740)) (node (lf 45438629) (lf 30110407708) (lf 45438629) (lf 45438629)) (node (lf 8318658068976836) (lf 15349713500174) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 61984976) (lf 8316453114640420) (lf 61984976) (lf 61984976))) (node (node (lf 7400970914441363) (lf 6554757911556112) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 32664020627) (lf 17478947727390) (lf 32664020627) (lf 32664020627)) (node (lf 45591) (lf 16789062871048) (lf 45591) (lf 45591)) (node (lf 208137) (lf 12943168665650) (lf 208137) (lf 208137))) (node (node (lf 19528695167514) (lf 15421654738960) (lf 19528695167514) (lf 19528695167514)) (node (lf 25416263339) (lf 7189592200469548) (lf 25416263339) (lf 25416263339)) (node (lf 30122813644) (lf 7331287736023054) (lf 30122813644) (lf 30122813644)) (lf 215355))) (node (node (node (lf 43855495) (lf 21915252752) (lf 43855495) (lf 43855495)) (node (lf 14105727525) (lf 7473126079240216) (lf 14105727525) (lf 14105727525)) (node (lf 11964549641) (lf 17483249002550) (lf 11964549641) (lf 11964549641)) (node (lf 16042568028328) (lf 16241729263666) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 21378702987) (lf 30115977260) (lf 21378702987) (lf 21378702987)) (node (lf 6589009423) (lf 34139040796) (lf 6589009423) (lf 6589009423)) (node (lf 107089) (lf 32791128147) (lf 107089) (lf 107089)) (node (lf 32946899156) (lf 8597241167111206) (lf 32946899156) (lf 32946899156))) (node (node (lf 28635900549) (lf 14587878455312) (lf 28635900549) (lf 28635900549)) (node (lf 15717386773) (lf 15420584663070) (lf 15717386773) (lf 15717386773)) (node (lf 126615) (lf 11700580930568) (lf 126615) (lf 126615)) (node (lf 212253) (lf 8599305704218684) (lf 212253) (lf 212253))) (node (node (lf 15277104901262) (lf 5921852599843864) (lf 15277104901262) (lf 15277104901262)) (node (lf 16021037) (lf 15418172404780) (lf 16021037) (lf 16021037)) (node (lf 54885) (lf 16789066016788) (lf 54885) (lf 54885)) (lf 213321)))) (node (node (node (node (lf 71301) (lf 210263) (lf 71301) (lf 71301)) (node (lf 7125357093) (lf 15415751233560) (lf 7125357093) (lf 7125357093)) (node (lf 35395) (lf 15418172929070) (lf 35395) (lf 35395)) (node (lf 117349) (lf 8175713477752852) (lf 117349) (lf 117349))) (node (node (lf 22720877189) (lf 30107578392) (lf 22720877189) (lf 22720877189)) (node (lf 5372024291182269986) (lf 34132737052) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 8177644761352328) (lf 34150125640) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 62233261) (lf 11429457447972) (lf 62233261) (lf 62233261))) (node (node (lf 74257) (lf 14044994508858) (lf 74257) (lf 74257)) (node (lf 23532752014) (lf 6133646834028574) (lf 23532752014) (lf 23532752014)) (node (lf 30253879953) (lf 31197024304) (lf 30253879953) (lf 30253879953)) (node (lf 66975467) (lf 12254900151338) (lf 66975467) (lf 66975467))) (node (node (lf 78361) (lf 15416286009360) (lf 78361) (lf 78361)) (node (lf 8470160935) (lf 6415947788740648) (lf 8470160935) (lf 8470160935)) (node (lf 42523) (lf 8177086256685064) (lf 42523) (lf 42523)) (lf 204071))) (node (node (node (lf 9703941) (lf 207209) (lf 9703941) (lf 9703941)) (node (lf 8033879178167428) (lf 15416556543000) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 30791801541) (lf 7260786652640308) (lf 30791801541) (lf 30791801541)) (node (lf 62245573) (lf 16789606033444) (lf 62245573) (lf 62245573))) (node (node (lf 87691) (lf 28496930844) (lf 87691) (lf 87691)) (node (lf 6588487205) (lf 14041878648860) (lf 6588487205) (lf 6588487205)) (node (lf 11688645606021706) (lf 29966229512) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 34288291503) (lf 14315683864612) (lf 34288291503) (lf 34288291503))) (node (node (lf 54862473) (lf 34145404494) (lf 54862473) (lf 54862473)) (node (lf 91699) (lf 15416289679390) (lf 91699) (lf 91699)) (node (lf 6128982939130169364) (lf 10188748761096) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 197891) (lf 13494268229680) (lf 197891) (lf 197891))) (node (node (lf 8141339) (lf 7190413076100112) (lf 8141339) (lf 8141339)) (node (lf 48059033) (lf 7472853348814888) (lf 48059033) (lf 48059033)) (node (lf 128667) (lf 11289069373454) (lf 128667) (lf 128667)) (lf 211253))) (node (node (node (lf 3936775) (lf 215971) (lf 3936775) (lf 3936775)) (node (lf 8104935923207842) (lf 7049676660438040) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 60661447) (lf 17483248478260) (lf 60661447) (lf 60661447)) (node (lf 64868007) (lf 16378094476330) (lf 64868007) (lf 64868007))) (node (node (lf 27425576068) (lf 11842341328936) (lf 27425576068) (lf 27425576068)) (node (lf 62216875) (lf 13768073439260) (lf 62216875) (lf 62216875)) (node (lf 6020121941324106766) (lf 29972572180) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 65923827) (lf 16789594471460) (lf 65923827) (lf 65923827))) (node (node (lf 3898878469) (lf 7469551592681488) (lf 3898878469) (lf 3898878469)) (node (lf 8527424074368146) (lf 15417631861790) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 60951) (lf 6625950216243208) (lf 60951) (lf 60951)) (node (lf 215313) (lf 16241715608626) (lf 215313) (lf 215313))) (node (node (lf 10069194215795726) (lf 11565283686424) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 33738290859) (lf 17478146087980) (lf 33738290859) (lf 33738290859)) (node (lf 114383) (lf 8597925140658190) (lf 114383) (lf 114383)) (lf 205119))) (node (node (node (lf 3359904263) (lf 13425300239376) (lf 3359904263) (lf 3359904263)) (node (lf 22726658697) (lf 15420851526680) (lf 22726658697) (lf 22726658697)) (node (lf 5911824443228325896) (lf 17481639432250) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 29152811) (lf 15968193531964) (lf 29152811) (lf 29152811))) (node (node (lf 23526186631) (lf 34136999470) (lf 23526186631) (lf 23526186631)) (node (lf 14911036943) (lf 14593515615260) (lf 14911036943) (lf 14911036943)) (node (lf 10891858449) (lf 14525085546532) (lf 10891858449) (lf 10891858449)) (node (lf 16868812368052) (lf 8175715893671974) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 7471476828873860) (lf 6062589015505936) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 47539877) (lf 15421658408990) (lf 47539877) (lf 47539877)) (node (lf 45653) (lf 14311925768200) (lf 45653) (lf 45653)) (node (lf 220445) (lf 8390123615475772) (lf 220445) (lf 220445))) (node (node (lf 30241275537) (lf 6414433812757528) (lf 30241275537) (lf 30241275537)) (node (lf 16017949) (lf 17481635762220) (lf 16017949) (lf 16017949)) (node (lf 6381115388755739682) (lf 6625951826855956) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 211277)))) (node (node (node (node (lf 71303) (lf 221527) (lf 71303) (lf 71303)) (node (lf 5263726381306497570) (lf 6556133374842904) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 102083) (lf 15420588857390) (lf 102083) (lf 102083)) (node (lf 27576869) (lf 8598475701782548) (lf 27576869) (lf 27576869))) (node (node (lf 27022140041) (lf 22591328284) (lf 27022140041) (lf 27022140041)) (node (lf 23533541003) (lf 12529507520540) (lf 23533541003) (lf 23533541003)) (node (lf 20748875) (lf 17483254769740) (lf 20748875) (lf 20748875)) (node (lf 12885122300288046) (lf 8596416264948772) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 10884489737) (lf 30115984442) (lf 10884489737) (lf 10884489737)) (node (lf 31989779598) (lf 7259546749259806) (lf 31989779598) (lf 31989779598)) (node (lf 43603) (lf 16246165788732) (lf 43603) (lf 43603)) (node (lf 17488499299514) (lf 7331291494119466) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 9857674860046344) (lf 15416554445840) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 10915272581735446) (lf 15417366046760) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 114397) (lf 8601222870259720) (lf 114397) (lf 114397)) (lf 199979))) (node (node (node (lf 18106885) (lf 203117) (lf 18106885) (lf 18106885)) (node (lf 7394316839) (lf 7049264343574552) (lf 7394316839) (lf 7394316839)) (node (lf 7473132551373956) (lf 7191379980619828) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 60132005) (lf 22322117670) (lf 60132005) (lf 60132005))) (node (node (lf 44906123) (lf 58820124) (lf 44906123) (lf 44906123)) (node (lf 14641550885) (lf 34136414236) (lf 14641550885) (lf 14641550885)) (node (lf 53843653) (lf 14527762571272) (lf 53843653) (lf 53843653)) (node (lf 62773969) (lf 6626916047021092) (lf 62773969) (lf 62773969))) (node (node (lf 75283) (lf 66699427) (lf 75283) (lf 75283)) (node (lf 15449482771) (lf 15416558115870) (lf 15449482771) (lf 15449482771)) (node (lf 8600134121530564) (lf 8595175556261896) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 206083) (lf 16380497262640) (lf 206083) (lf 206083))) (node (node (lf 41760395) (lf 7472850127589392) (lf 41760395) (lf 41760395)) (node (lf 24474898584) (lf 15420587284520) (lf 24474898584) (lf 24474898584)) (node (lf 47701) (lf 6626363338413070) (lf 47701) (lf 47701)) (lf 220469))) (node (node (node (lf 18619911) (lf 211325) (lf 18619911) (lf 18619911)) (node (lf 86569) (lf 15418167161880) (lf 86569) (lf 86569)) (node (lf 10890808901) (lf 15420054081590) (lf 10890808901) (lf 10890808901)) (node (lf 12673603213496360) (lf 26348652592) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 10607664647) (lf 13424769657896) (lf 10607664647) (lf 10607664647)) (node (lf 62225069) (lf 30111983644) (lf 62225069) (lf 62225069)) (node (lf 32132931275) (lf 25274918460) (lf 32132931275) (lf 32132931275)) (node (lf 8813030826419378) (lf 6274522836128806) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 11422413333) (lf 11564209944592) (lf 11422413333) (lf 11422413333)) (node (lf 8201201173) (lf 7260783699850270) (lf 8201201173) (lf 8201201173)) (node (lf 111303) (lf 11425699351560) (lf 111303) (lf 111303)) (node (lf 205077) (lf 16380497263676) (lf 205077) (lf 205077))) (node (node (lf 5155429569463331854) (lf 12527360030744) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 17205151229098) (lf 15417367095340) (lf 17205151229098) (lf 17205151229098)) (node (lf 30257029793) (lf 8599299530203150) (lf 30257029793) (lf 30257029793)) (lf 200005))) (node (node (node (lf 9808650761) (lf 30115962896) (lf 9808650761) (lf 9808650761)) (node (lf 31317118601) (lf 34150101016) (lf 31317118601) (lf 31317118601)) (node (lf 31327621831) (lf 17482444741690) (lf 31327621831) (lf 31327621831)) (node (lf 62772939) (lf 26348652606) (lf 62772939) (lf 62772939))) (node (node (lf 27829019279) (lf 14182431890484) (lf 27829019279) (lf 27829019279)) (node (lf 8468059663) (lf 30117236764) (lf 8468059663) (lf 8468059663)) (node (lf 30253883081) (lf 16247770109988) (lf 30253883081) (lf 30253883081)) (node (lf 31254071) (lf 15965226040358) (lf 31254071) (lf 31254071))) (node (node (lf 8139287) (lf 7469963909544976) (lf 8139287) (lf 8139287)) (node (lf 49638053) (lf 6345029288220712) (lf 49638053) (lf 49638053)) (node (lf 45593) (lf 7330599735944200) (lf 45593) (lf 45593)) (node (lf 217375) (lf 8317831799152708) (lf 217375) (lf 217375))) (node (node (lf 59064985) (lf 7258858749180952) (lf 59064985) (lf 59064985)) (node (lf 25416264365) (lf 15420856769580) (lf 25416264365) (lf 25416264365)) (node (lf 117443) (lf 11702187873300) (lf 117443) (lf 117443)) (lf 210255))))) (node (node (node (node (node (lf 5637) (lf 221519) (lf 5637) (lf 5637)) (node (lf 22051) (lf 6133646028722200) (lf 22051) (lf 22051)) (node (lf 8471207455) (lf 7190004785768494) (lf 8471207455) (lf 8471207455)) (node (lf 124651) (lf 16237689069588) (lf 124651) (lf 124651))) (node (node (lf 4758337233298133510) (lf 13421544225816) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 15965644998792) (lf 12528165338140) (lf 15965644998792) (lf 15965644998792)) (node (lf 31325522569) (lf 15420595673160) (lf 31325522569) (lf 31325522569)) (node (lf 14657821229) (lf 32791128126) (lf 14657821229) (lf 14657821229))) (node (node (lf 27829026447) (lf 30111991348) (lf 27829026447) (lf 27829026447)) (node (lf 14910508559) (lf 14596199980060) (lf 14910508559) (lf 14910508559)) (node (lf 54894225) (lf 29975142442) (lf 54894225) (lf 54894225)) (node (lf 17487962426550) (lf 12942094393386) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 41759383) (lf 17477333438480) (lf 41759383) (lf 41759383)) (node (lf 64318101) (lf 7470929203451944) (lf 64318101) (lf 64318101)) (node (lf 59093657) (lf 8316449356544008) (lf 59093657) (lf 59093657)) (lf 202021))) (node (node (node (lf 83595) (lf 220075) (lf 83595) (lf 83595)) (node (lf 30781297317) (lf 15416288106520) (lf 30781297317) (lf 30781297317)) (node (lf 5840188786643076100) (lf 34150112302) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 30722597) (lf 11704364717092) (lf 30722597) (lf 30722597))) (node (node (lf 7048439726935172) (lf 24470383644) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 31590276779) (lf 30108831772) (lf 31590276779) (lf 31590276779)) (node (lf 54367883) (lf 34150131796) (lf 54367883) (lf 54367883)) (node (lf 66969319) (lf 7330053738222628) (lf 66969319) (lf 66969319))) (node (node (lf 38084233) (lf 30117299784) (lf 38084233) (lf 38084233)) (node (lf 6588486161) (lf 6345027946043422) (lf 6588486161) (lf 6588486161)) (node (lf 124627) (lf 11014210853896) (lf 124627) (lf 124627)) (node (lf 55869) (lf 16240641866794) (lf 55869) (lf 55869))) (node (node (lf 42283669) (lf 7260369503938576) (lf 42283669) (lf 42283669)) (node (lf 64843443) (lf 7260510164118568) (lf 64843443) (lf 64843443)) (node (lf 114379) (lf 21512092686) (lf 114379) (lf 114379)) (lf 198961))) (node (node (node (lf 76421) (lf 205711) (lf 76421) (lf 76421)) (node (lf 5299825134215644166) (lf 17478946154520) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 20746823) (lf 7473129837336628) (lf 20746823) (lf 20746823)) (node (lf 31252071) (lf 22858981418) (lf 31252071) (lf 31252071))) (node (node (lf 53813893) (lf 13425303909406) (lf 53813893) (lf 53813893)) (node (lf 14645746213) (lf 14042147085340) (lf 14645746213) (lf 14645746213)) (node (lf 58038981) (lf 29967802382) (lf 58038981) (lf 58038981)) (node (lf 32005804240) (lf 6909078220601380) (lf 32005804240) (lf 32005804240))) (node (node (lf 47000211) (lf 6062176698642448) (lf 47000211) (lf 47000211)) (node (lf 25146254995) (lf 7260371382986782) (lf 25146254995) (lf 25146254995)) (node (lf 45651) (lf 13490527963144) (lf 45651) (lf 45651)) (node (lf 198921) (lf 31972686896) (lf 198921) (lf 198921))) (node (node (lf 19524392072212) (lf 17482165295120) (lf 19524392072212) (lf 19524392072212)) (node (lf 8471209515) (lf 34150109224) (lf 8471209515) (lf 8471209515)) (node (lf 59095765) (lf 6626913094231054) (lf 59095765) (lf 59095765)) (lf 220471))) (node (node (node (lf 52236935) (lf 211867) (lf 52236935) (lf 52236935)) (node (lf 14105727527) (lf 15420046217240) (lf 14105727527) (lf 14105727527)) (node (lf 14112034313) (lf 15420859391030) (lf 14112034313) (lf 14112034313)) (node (lf 61196969) (lf 32791128112) (lf 61196969) (lf 61196969))) (node (node (lf 6316367367) (lf 30108894760) (lf 6316367367) (lf 6316367367)) (node (lf 6589011471) (lf 14180660309020) (lf 6589011471) (lf 6589011471)) (node (lf 8389164252632206) (lf 26348666436) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 30714421) (lf 15965226033190) (lf 30714421) (lf 30714421))) (node (node (lf 28635900563) (lf 12801165244432) (lf 28635900563) (lf 28635900563)) (node (lf 8201194005) (lf 15420047790110) (lf 8201194005) (lf 8201194005)) (node (lf 126687) (lf 8596412506852360) (lf 126687) (lf 126687)) (node (lf 218393) (lf 8387374836385852) (lf 218393) (lf 218393))) (node (node (lf 15277240431766) (lf 14588952197144) (lf 15277240431766) (lf 15277240431766)) (node (lf 8202775069) (lf 17479219833900) (lf 8202775069) (lf 8202775069)) (node (lf 15491736379552) (lf 12253580518420) (lf 15491736379552) (lf 15491736379552)) (lf 206151)))) (node (node (node (node (lf 34315) (lf 217429) (lf 34315) (lf 34315)) (node (lf 87715) (lf 7189177199251480) (lf 87715) (lf 87715)) (node (lf 21861263498270) (lf 17478951921710) (lf 21861263498270) (lf 21861263498270)) (node (lf 124579) (lf 8597238751192084) (lf 124579) (lf 124579))) (node (node (lf 27017941639) (lf 14044985595928) (lf 27017941639) (lf 27017941639)) (node (lf 7930664459) (lf 14177439071260) (lf 7930664459) (lf 7930664459)) (node (lf 8177645701663940) (lf 17482448411720) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 62248621) (lf 16386415975528) (lf 62248621) (lf 62248621))) (node (node (lf 7259959083474570) (lf 30115982390) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 32123999911) (lf 34146920476) (lf 32123999911) (lf 32123999911)) (node (lf 30253882001) (lf 29979867184) (lf 30253882001) (lf 30253882001)) (node (lf 128635) (lf 16240641859626) (lf 128635) (lf 128635))) (node (node (lf 41758343) (lf 7048713514014736) (lf 41758343) (lf 41758343)) (node (lf 32930876053) (lf 7259960408300584) (lf 32930876053) (lf 32930876053)) (node (lf 47643) (lf 16373517941768) (lf 47643) (lf 47643)) (lf 197927))) (node (node (node (lf 6836920372497540) (lf 207203) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 30783392389) (lf 7189589516114968) (lf 30783392389) (lf 30783392389)) (node (lf 30789702341) (lf 7471618008837172) (lf 30789702341) (lf 30789702341)) (node (lf 61196997) (lf 22053682212) (lf 61196997) (lf 61196997))) (node (node (lf 11279883) (lf 26894700572) (lf 11279883) (lf 11279883)) (node (lf 8245948021818506) (lf 12530044393500) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 14651005509) (lf 15346490689544) (lf 14651005509) (lf 14651005509)) (node (lf 66969263) (lf 12254091698212) (lf 66969263) (lf 66969263))) (node (node (lf 28089589385) (lf 34144880204) (lf 28089589385) (lf 28089589385)) (node (lf 20897309677584) (lf 7189452882466846) (lf 20897309677584) (lf 20897309677584)) (node (lf 6128983214411523140) (lf 7328125834763272) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 34291182814) (lf 16241715602480) (lf 34291182814) (lf 34291182814))) (node (node (lf 56963721) (lf 7471613176998928) (lf 56963721) (lf 56963721)) (node (lf 93877) (lf 7471891276133416) (lf 93877) (lf 93877)) (node (lf 108187) (lf 16789064443918) (lf 108187) (lf 108187)) (lf 197939))) (node (node (node (lf 51718789) (lf 211321) (lf 51718789) (lf 51718789)) (node (lf 24607805063) (lf 7471614250740760) (lf 24607805063) (lf 24607805063)) (node (lf 54366919) (lf 15420858866740) (lf 54366919) (lf 54366919)) (node (lf 61198023) (lf 14316510158890) (lf 61198023) (lf 61198023))) (node (node (lf 27418236036) (lf 14594742986782) (lf 27418236036) (lf 27418236036)) (node (lf 31855040165) (lf 34136939548) (lf 31855040165) (lf 31855040165)) (node (lf 106063) (lf 19080707086) (lf 106063) (lf 106063)) (node (lf 124531) (lf 8386821859342372) (lf 124531) (lf 124531))) (node (node (lf 76309) (lf 7047339124469776) (lf 76309) (lf 76309)) (node (lf 6556824359486610) (lf 6556821374921758) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 42567) (lf 5851894024521736) (lf 42567) (lf 42567)) (node (lf 206095) (lf 8316454993688626) (lf 206095) (lf 206095))) (node (node (lf 9998691925767188) (lf 17483239041040) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 25416263323) (lf 7259960945171500) (lf 25416263323) (lf 25416263323)) (node (lf 48719) (lf 8175712672446478) (lf 48719) (lf 48719)) (lf 219451))) (node (node (node (lf 52252295) (lf 26210220048) (lf 52252295) (lf 52252295)) (node (lf 14103628297) (lf 15420583090200) (lf 14103628297) (lf 14103628297)) (node (lf 14112033289) (lf 34150116406) (lf 14112033289) (lf 14112033289)) (node (lf 120427) (lf 16791485081650) (lf 120427) (lf 120427))) (node (node (lf 23526186635) (lf 14179608861742) (lf 23526186635) (lf 23526186635)) (node (lf 14911036967) (lf 13768878748700) (lf 14911036967) (lf 14911036967)) (node (lf 10892384841) (lf 15346766466084) (lf 10892384841) (lf 10892384841)) (node (lf 32946899124) (lf 12941558052902) (lf 32946899124) (lf 32946899124))) (node (node (lf 12389946041476) (lf 30102534160) (lf 12389946041476) (lf 12389946041476)) (node (lf 10844766129644564) (lf 17482168965150) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 8670640303869078) (lf 7330049980126216) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 215325) (lf 8319479992864828) (lf 215325) (lf 215325))) (node (node (lf 21650813585) (lf 6062590089247768) (lf 21650813585) (lf 21650813585)) (node (lf 16021021) (lf 17479756706860) (lf 16021021) (lf 16021021)) (node (lf 54887) (lf 5992633124538388) (lf 54887) (lf 54887)) (lf 214345)))) (node (node (node (node (lf 75397) (lf 214359) (lf 75397) (lf 75397)) (node (lf 7125355013) (lf 17477335535640) (lf 7125355013) (lf 7125355013)) (node (lf 36419) (lf 7472854154121262) (lf 36419) (lf 36419)) (node (lf 28627557) (lf 8316450967156756) (lf 28627557) (lf 28627557))) (node (node (lf 27015844485) (lf 30115967000) (lf 27015844485) (lf 27015844485)) (node (lf 5372023466279846922) (lf 11842310131740) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 8177645701663880) (lf 7473270497516620) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 16317982808236) (lf 6626091413294116) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 6581132809) (lf 14182433463354) (lf 6581132809) (lf 6581132809)) (node (lf 31989781670) (lf 6344753068134430) (lf 31989781670) (lf 31989781670)) (node (lf 54891153) (lf 31733897264) (lf 54891153) (lf 54891153)) (node (lf 66975419) (lf 8315766725174314) (lf 66975419) (lf 66975419))) (node (node (lf 19244814706696) (lf 17477870311440) (lf 19244814706696) (lf 19244814706696)) (node (lf 15988452903) (lf 6556685278144552) (lf 15988452903) (lf 15988452903)) (node (lf 38427) (lf 8317823746088968) (lf 38427) (lf 38427)) (lf 207143))) (node (node (node (lf 18092549) (lf 209257) (lf 18092549) (lf 18092549)) (node (lf 8034428933981316) (lf 17478140845080) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 28642216581) (lf 7471892886746164) (lf 28642216581) (lf 28642216581)) (node (lf 62245541) (lf 11704633152550) (lf 62245541) (lf 62245541))) (node (node (lf 104075) (lf 28505319452) (lf 104075) (lf 104075)) (node (lf 8200149547) (lf 14179318126620) (lf 8200149547) (lf 8200149547)) (node (lf 11688645605233732) (lf 12937537026056) (lf 11688645605233732) (lf 11688645605233732)) (node (lf 34288279215) (lf 15964957597732) (lf 34288279215) (lf 34288279215))) (node (node (lf 54870673) (lf 30120429140) (lf 54870673) (lf 54870673)) (node (lf 7933291059) (lf 17477873981470) (lf 7933291059) (lf 7933291059)) (node (lf 32940337813) (lf 6624850704607240) (lf 32940337813) (lf 32940337813)) (node (lf 199555) (lf 14318905096240) (lf 199555) (lf 199555))) (node (node (lf 15481371) (lf 7471888054907920) (lf 15481371) (lf 15481371)) (node (lf 92841) (lf 15420050411560) (lf 92841) (lf 92841)) (node (lf 8811378329097370) (lf 6626088460504078) (lf 8811378329097370) (lf 8811378329097370)) (lf 212277))) (node (node (node (lf 10228231) (lf 221561) (lf 10228231) (lf 10228231)) (node (lf 8104385361822854) (lf 7190414149841944) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 54365831) (lf 34150115380) (lf 54365831) (lf 54365831)) (node (lf 60657319) (lf 16790411339818) (lf 60657319) (lf 60657319))) (node (node (lf 27425579140) (lf 13423427475496) (lf 27425579140) (lf 27425579140)) (node (lf 49633957) (lf 14042952394780) (lf 49633957) (lf 49633957)) (node (lf 6020685853485732878) (lf 29973626916) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 64349875) (lf 8390120394250276) (lf 64349875) (lf 64349875))) (node (node (lf 7121154581) (lf 15413601644560) (lf 7121154581) (lf 7121154581)) (node (lf 8527424342803602) (lf 17479216163870) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 6165082517612825622) (lf 7329637663262728) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 216337) (lf 13494268230716) (lf 216337) (lf 216337))) (node (node (lf 10069198377858070) (lf 11840162641944) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 25145726619) (lf 7049267027929132) (lf 25145726619) (lf 25145726619)) (node (lf 130783) (lf 14312731081742) (lf 130783) (lf 130783)) (lf 209815))) (node (node (node (lf 3359904261) (lf 14590444349456) (lf 3359904261) (lf 3359904261)) (node (lf 31317118629) (lf 17482435828760) (lf 31317118629) (lf 31317118629)) (node (lf 5912387943877872648) (lf 15420592003130) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 62773995) (lf 16243071440956) (lf 62773995) (lf 62773995))) (node (node (lf 27821153927) (lf 34142510126) (lf 27821153927) (lf 27821153927)) (node (lf 8468059687) (lf 30113559580) (lf 8468059687) (lf 8468059687)) (node (lf 28105874121) (lf 15349719267364) (lf 28105874121) (lf 28105874121)) (node (lf 32943220916) (lf 8316453383075878) (lf 32943220916) (lf 32943220916))) (node (node (lf 14592727393412) (lf 6344063994313744) (lf 14592727393412) (lf 14592727393412)) (node (lf 47539861) (lf 17483242711070) (lf 47539861) (lf 47539861)) (node (lf 23374361) (lf 15961199501320) (lf 23374361) (lf 23374361)) (node (lf 210207) (lf 8601229849581628) (lf 210207) (lf 210207))) (node (node (lf 59064991) (lf 6555171302161432) (lf 59064991) (lf 59064991)) (node (lf 16013853) (lf 7473128763594796) (lf 16013853) (lf 16013853)) (node (lf 118501) (lf 8174064210298900) (lf 118501) (lf 118501)) (lf 212301)))) (node (node (node (node (lf 75399) (lf 210267) (lf 75399) (lf 75399)) (node (lf 5263725831013024772) (lf 7048714587756568) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 104131) (lf 7473266470984750) (lf 104131) (lf 104131)) (node (lf 30726757) (lf 8317825356701716) (lf 30726757) (lf 30726757))) (node (node (lf 27022144137) (lf 26216517660) (lf 27022144137) (lf 27022144137)) (node (lf 31587130027) (lf 12804386476060) (lf 31587130027) (lf 31587130027)) (node (lf 28089931) (lf 34150127692) (lf 28089931) (lf 28089931)) (node (lf 25166254480430) (lf 11704335356964) (lf 25166254480430) (lf 25166254480430))) (node (node (lf 18702439554056) (lf 34140145210) (lf 18702439554056) (lf 18702439554056)) (node (lf 16378768215182) (lf 7470652983365662) (lf 16378768215182) (lf 16378768215182)) (node (lf 58963) (lf 16243057802812) (lf 58963) (lf 58963)) (node (lf 63085) (lf 8175716430542890) (lf 63085) (lf 63085))) (node (node (lf 19253271211016) (lf 6415944567515152) (lf 19253271211016) (lf 19253271211016)) (node (lf 10915271640894486) (lf 17478950348840) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 113363) (lf 6624851509913614) (lf 113363) (lf 113363)) (lf 203051))) (node (node (node (lf 70277) (lf 207213) (lf 70277) (lf 70277)) (node (lf 7394315783) (lf 7190001832978456) (lf 7394315783) (lf 7394315783)) (node (lf 8036082504795268) (lf 7261748725321780) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 8601235784829092) (lf 15965240741926) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 53302923) (lf 11566791020574) (lf 53302923) (lf 53302923)) (node (lf 14645746219) (lf 12392873352220) (lf 14645746219) (lf 14645746219)) (node (lf 62233291) (lf 15352396292104) (lf 62233291) (lf 62233291)) (node (lf 62771921) (lf 12254094844964) (lf 62771921) (lf 62771921))) (node (node (lf 13380115) (lf 66699459) (lf 13380115) (lf 13380115)) (node (lf 5514450355327091730) (lf 6415946446563358) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 7755433910044820) (lf 11703821554696) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 208131) (lf 16792815695920) (lf 208131) (lf 208131))) (node (node (lf 49102491) (lf 15420044120080) (lf 49102491) (lf 49102491)) (node (lf 95803) (lf 7473265665678376) (lf 95803) (lf 95803)) (node (lf 24422941) (lf 11701386236942) (lf 24422941) (lf 24422941)) (lf 210231))) (node (node (node (lf 18632199) (lf 213919) (lf 18632199) (lf 18632199)) (node (lf 6587436581) (lf 17479751463960) (lf 6587436581) (lf 6587436581)) (node (lf 14112034373) (lf 7473130105772086) (lf 14112034373) (lf 14112034373)) (node (lf 61198025) (lf 27959271472) (lf 61198025) (lf 61198025))) (node (node (lf 6316368399) (lf 12804414010408) (lf 6316368399) (lf 6316368399)) (node (lf 16243074880676) (lf 34138515484) (lf 16243074880676) (lf 16243074880676)) (node (lf 32132931215) (lf 25274924604) (lf 32132931215) (lf 32132931215)) (node (lf 125557) (lf 6626366559638566) (lf 125557) (lf 125557))) (node (node (lf 7121152517) (lf 11839088900112) (lf 7121152517) (lf 7121152517)) (node (lf 15719492147) (lf 7471889933956126) (lf 15719492147) (lf 15719492147)) (node (lf 126681) (lf 6626087655197704) (lf 126681) (lf 126681)) (node (lf 211225) (lf 16792815696956) (lf 211225) (lf 211225))) (node (node (lf 21650814607) (lf 12802238986264) (lf 21650814607) (lf 21650814607)) (node (lf 17205151229082) (lf 17478951397420) (lf 17205151229082) (lf 17205151229082)) (node (lf 30255981217) (lf 8601223675566094) (lf 30255981217) (lf 30255981217)) (lf 202053))) (node (node (node (lf 9808654857) (lf 34142494736) (lf 9808654857) (lf 9808654857)) (node (lf 44386953) (lf 11566088993820) (lf 44386953) (lf 44386953)) (node (lf 31325523593) (lf 15421665749050) (lf 31325523593) (lf 31325523593)) (node (lf 62772907) (lf 27959271486) (lf 62772907) (lf 62772907))) (node (node (lf 23529856651) (lf 14592731031604) (lf 23529856651) (lf 23529856651)) (node (lf 14914706987) (lf 34143768604) (lf 14914706987) (lf 14914706987)) (node (lf 54894281) (lf 15347303863334) (lf 54894281) (lf 54894281)) (node (lf 66973427) (lf 16240104995878) (lf 66973427) (lf 66973427))) (node (node (lf 14430743) (lf 17475991256080) (lf 14430743) (lf 14430743)) (node (lf 49638037) (lf 6415398032922664) (lf 49638037) (lf 49638037)) (node (lf 59093717) (lf 12937531521032) (lf 59093717) (lf 59093717)) (node (lf 218399) (lf 8599306777960516) (lf 218399) (lf 218399))) (node (node (lf 59064977) (lf 7469964983286808) (lf 59064977) (lf 59064977)) (node (lf 49638061) (lf 17482441071660) (lf 49638061) (lf 49638061)) (node (lf 117411) (lf 6626364143719444) (lf 117411) (lf 117411)) (lf 213327))))) (node (node (node (node (node (lf 9733) (lf 211285) (lf 9733) (lf 9733)) (node (lf 26147) (lf 6344752262828056) (lf 26147) (lf 26147)) (node (lf 8470158879) (lf 7260373530470446) (lf 8470158879) (lf 8470158879)) (node (lf 120515) (lf 16787446980628) (lf 120515) (lf 120515))) (node (node (lf 4758337233298133508) (lf 12391423174680) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 87595) (lf 12803044293660) (lf 87595) (lf 87595)) (node (lf 31329723081) (lf 17482179975240) (lf 31329723081) (lf 31329723081)) (node (lf 28613165) (lf 16793901000772) (lf 28613165) (lf 28613165))) (node (node (lf 6132957785691270) (lf 30115981364) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 14914706959) (lf 30118812700) (lf 14914706959) (lf 14914706959)) (node (lf 30253882057) (lf 15349720840234) (lf 30253882057) (lf 30253882057)) (node (lf 60009) (lf 22833291306) (lf 60009) (lf 60009))) (node (node (lf 40185479) (lf 6133919832889360) (lf 40185479) (lf 40185479)) (node (lf 25414683285) (lf 15416292300840) (lf 25414683285) (lf 25414683285)) (node (lf 56988313) (lf 8386818101245960) (lf 56988313) (lf 56988313)) (lf 204069))) (node (node (node (lf 99979) (lf 197987) (lf 99979) (lf 99979)) (node (lf 30780246661) (lf 17477872408600) (lf 30780246661) (lf 30780246661)) (node (lf 5840189336398889988) (lf 7049405540625460) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 26511909) (lf 22053675044) (lf 26511909) (lf 26511909))) (node (node (lf 7048439728771718) (lf 26220194844) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 6556273527833738) (lf 34135363612) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 8247326714725514) (lf 21510530568) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 62770895) (lf 8174478674646052) (lf 62770895) (lf 62770895))) (node (node (lf 42279567) (lf 14595960645708) (lf 42279567) (lf 42279567)) (node (lf 10699422554935312) (lf 6415396690745374) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 108179) (lf 9776431897608) (lf 108179) (lf 108179)) (node (lf 30726717) (lf 8601227433662506) (lf 30726717) (lf 30726717))) (node (node (lf 40184457) (lf 7471475738044432) (lf 40184457) (lf 40184457)) (node (lf 48058007) (lf 7471616398224424) (lf 48058007) (lf 48058007)) (node (lf 114331) (lf 13490529536014) (lf 114331) (lf 114331)) (lf 201009))) (node (node (node (lf 84613) (lf 209263) (lf 84613) (lf 84613)) (node (lf 5299825683971458054) (lf 6556820569615384) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 27038279) (lf 15420590430260) (lf 27038279) (lf 27038279)) (node (lf 29150759) (lf 12942120613930) (lf 29150759) (lf 29150759))) (node (node (lf 53828241) (lf 13770109259806) (lf 53828241) (lf 53828241)) (node (lf 10562741395806762) (lf 14179586563100) (lf 10562741395806762) (lf 10562741395806762)) (node (lf 62233285) (lf 12938342332430) (lf 62233285) (lf 62233285)) (node (lf 62511312) (lf 7331290688813092) (lf 62511312) (lf 62511312))) (node (node (lf 47001235) (lf 6132545443344400) (lf 47001235) (lf 47001235)) (node (lf 32664021683) (lf 7471477617092638) (lf 32664021683) (lf 32664021683)) (node (lf 48729) (lf 14315161690120) (lf 48729) (lf 48729)) (node (lf 201993) (lf 32779566128) (lf 201993) (lf 201993))) (node (node (lf 19528687039508) (lf 7473262444452880) (lf 19528687039508) (lf 19528687039508)) (node (lf 5660817894048293914) (lf 6556273498151980) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 59095757) (lf 12938336827406) (lf 59095757) (lf 59095757)) (lf 210235))) (node (node (node (lf 43851399) (lf 11221713563664) (lf 43851399) (lf 43851399)) (node (lf 14103629321) (lf 17481630519320) (lf 14103629321) (lf 14103629321)) (node (lf 14114132549) (lf 17482443693110) (lf 14114132549) (lf 14114132549)) (node (lf 31332864681) (lf 23932730418) (lf 31332864681) (lf 31332864681))) (node (node (lf 10615537167) (lf 30115975208) (lf 10615537167) (lf 10615537167)) (node (lf 14911036971) (lf 14592978742300) (lf 14911036971) (lf 14911036971)) (node (lf 8389164252630158) (lf 29982015556) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 30714421) (lf 16789862899750) (lf 30714421) (lf 30714421))) (node (node (lf 28628560517) (lf 13763241588752) (lf 28628560517) (lf 28628560517)) (node (lf 15719492133) (lf 17481632092190) (lf 15719492133) (lf 15719492133)) (node (lf 126663) (lf 11700577260552) (lf 126663) (lf 126663)) (node (lf 220441) (lf 8598481070491708) (lf 220441) (lf 220441))) (node (node (lf 15277240431758) (lf 30104631320) (lf 15277240431758) (lf 15277240431758)) (node (lf 16021045) (lf 7260785578898476) (lf 16021045) (lf 16021045)) (node (lf 15491735330976) (lf 12940775290900) (lf 15491735330976) (lf 15491735330976)) (lf 209223)))) (node (node (node (node (lf 4650039322884967428) (lf 218453) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 91811) (lf 7259545943953432) (lf 91811) (lf 91811)) (node (lf 96929) (lf 6556823522405422) (lf 96929) (lf 96929)) (node (lf 100003) (lf 6909076073117716) (lf 100003) (lf 100003))) (node (node (lf 27022135943) (lf 14182424550424) (lf 27022135943) (lf 27022135943)) (node (lf 14376786475) (lf 14589757504540) (lf 14376786475) (lf 14376786475)) (node (lf 7614145052117128) (lf 15421669419080) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 62245581) (lf 16798732839016) (lf 62245581) (lf 62245581))) (node (node (lf 7259959083474566) (lf 34139096630) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 32123999887) (lf 66699292) (lf 32123999887) (lf 32123999887)) (node (lf 54893201) (lf 21789744) (lf 54893201) (lf 54893201)) (node (lf 63035) (lf 16790399770666) (lf 63035) (lf 63035))) (node (node (lf 48053911) (lf 7259819748120592) (lf 48053911) (lf 48053911)) (node (lf 8597930391455892) (lf 15416560737320) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 48667) (lf 16785836375048) (lf 48667) (lf 48667)) (lf 200999))) (node (node (node (lf 68101) (lf 199017) (lf 68101) (lf 68101)) (node (lf 6345029317903492) (lf 7259958260816920) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 30791799493) (lf 15417637628980) (lf 30791799493) (lf 30791799493)) (node (lf 61196965) (lf 14315704852516) (lf 61196965) (lf 61196965))) (node (node (lf 73355) (lf 27431573532) (lf 73355) (lf 73355)) (node (lf 8245948290253962) (lf 12804923349020) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 5984586550283113540) (lf 15346759126024) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 62758575) (lf 12941289087012) (lf 62758575) (lf 62758575))) (node (node (lf 28093784719) (lf 14596229081166) (lf 28093784719) (lf 28093784719)) (node (lf 20897309675536) (lf 7259821627168798) (lf 20897309675536) (lf 20897309675536)) (node (lf 6128138514200037396) (lf 5780425768183816) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 34291178718) (lf 16791473513520) (lf 34291178718) (lf 34291178718))) (node (node (lf 7610840062175368) (lf 15417628191760) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 93865) (lf 15418171356200) (lf 93865) (lf 93865)) (node (lf 128715) (lf 11289065703438) (lf 128715) (lf 128715)) (lf 199987))) (node (node (node (lf 51726981) (lf 213369) (lf 51726981) (lf 51726981)) (node (lf 31052357287) (lf 15417630288920) (lf 31052357287) (lf 31052357287)) (node (lf 60658375) (lf 17482443168820) (lf 60658375) (lf 60658375)) (node (lf 61197991) (lf 15965777612842) (lf 61197991) (lf 61197991))) (node (node (lf 14041896522884) (lf 30107581470) (lf 14041896522884) (lf 14041896522884)) (node (lf 49633963) (lf 12531118139420) (lf 49633963) (lf 49633963)) (node (lf 14919441935) (lf 16385203297294) (lf 14919441935) (lf 14919441935)) (node (lf 30729779) (lf 8597928093448228) (lf 30729779) (lf 30729779))) (node (node (lf 3898878483) (lf 7188076613873680) (lf 3898878483) (lf 3898878483)) (node (lf 8527424343074466) (lf 7190140077239326) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 48711) (lf 5992631513925640) (lf 48711) (lf 48711)) (node (lf 211217) (lf 8597929972496434) (lf 211217) (lf 211217))) (node (node (lf 19528695167508) (lf 34150096912) (lf 19528695167508) (lf 19528695167508)) (node (lf 33738290867) (lf 7471067179277356) (lf 33738290867) (lf 33738290867)) (node (lf 48671) (lf 8316450161850382) (lf 48671) (lf 48671)) (lf 220475))) (node (node (node (lf 6977933276680327) (lf 13423689620496) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 14105727497) (lf 17482167392280) (lf 14105727497) (lf 14105727497)) (node (lf 14114132489) (lf 7472855764734010) (lf 14114132489) (lf 14114132489)) (node (lf 29153899) (lf 13494292351036) (lf 29153899) (lf 29153899))) (node (node (lf 27821153931) (lf 30110467630) (lf 27821153931) (lf 27821153931)) (node (lf 8468585999) (lf 14043757704220) (lf 8468585999) (lf 8468585999)) (node (lf 10892384785) (lf 15347303339044) (lf 10892384785) (lf 10892384785)) (node (lf 32946890932) (lf 6909078489036838) (lf 32946890932) (lf 32946890932))) (node (node (lf 14588969297028) (lf 34129066000) (lf 14588969297028) (lf 14588969297028)) (node (lf 10844766129637396) (lf 7473264323501086) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 111193) (lf 12937530990600) (lf 111193) (lf 111193)) (node (lf 217373) (lf 8389848737566780) (lf 217373) (lf 217373))) (node (node (lf 42286745) (lf 6132958833949720) (lf 42286745) (lf 42286745)) (node (lf 8201198109) (lf 7472853885685804) (lf 8201198109) (lf 8201198109)) (node (lf 58987) (lf 11289871009812) (lf 58987) (lf 58987)) (lf 216393)))) (node (node (node (node (lf 83589) (lf 217431) (lf 83589) (lf 83589)) (node (lf 13569907237) (lf 6133920906631192) (lf 13569907237) (lf 13569907237)) (node (lf 38467) (lf 15420051984430) (lf 38467) (lf 38467)) (node (lf 30724709) (lf 8597925945964564) (lf 30724709) (lf 30724709))) (node (node (lf 27022135941) (lf 34142498840) (lf 27022135941) (lf 27022135941)) (node (lf 5372024290913567754) (lf 11979749609500) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 8177645701662856) (lf 17482449460300) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 122479) (lf 11429461117988) (lf 122479) (lf 122479))) (node (node (lf 10876100105) (lf 14594750326842) (lf 10876100105) (lf 10876100105)) (node (lf 16378768215182) (lf 6415121812836382) (lf 16378768215182) (lf 16378768215182)) (node (lf 59089553) (lf 32002333744) (lf 59089553) (lf 59089553)) (node (lf 65922747) (lf 12942094923818) (lf 65922747) (lf 65922747))) (node (node (lf 9857674860046344) (lf 6345163505949712) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 10911423350197270) (lf 7190003980462120) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 63003) (lf 8388192490790920) (lf 63003) (lf 63003)) (lf 208167))) (node (node (node (lf 9710085) (lf 199021) (lf 9710085) (lf 9710085)) (node (lf 8034429470852228) (lf 6415945641256984) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 30791797381) (lf 15418174501940) (lf 30791797381) (lf 30791797381)) (node (lf 64342725) (lf 22322110502) (lf 64342725) (lf 64342725))) (node (node (lf 44899979) (lf 58738204) (lf 44899979) (lf 44899979)) (node (lf 14642600491) (lf 14591636559900) (lf 14642600491) (lf 14642600491)) (node (lf 11688645606021700) (lf 15349711927304) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 8953285932850350) (lf 16239836553252) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 28093784713) (lf 30120445524) (lf 28093784713) (lf 28093784713)) (node (lf 15450532403) (lf 6345165384997918) (lf 15450532403) (lf 15450532403)) (node (lf 29718055573) (lf 7328538151626760) (lf 29718055573) (lf 29718055573)) (node (lf 201607) (lf 15968178829360) (lf 201607) (lf 201607))) (node (node (lf 15482395) (lf 15418165064720) (lf 15482395) (lf 15482395)) (node (lf 92825) (lf 17481634713640) (lf 92825) (lf 92825)) (node (lf 113245) (lf 11426508327950) (lf 113245) (lf 113245)) (lf 214325))) (node (node (node (lf 18616839) (lf 199555) (lf 18616839) (lf 18616839)) (node (lf 8104935117636742) (lf 7260782894543896) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 8106588688450694) (lf 15418175026230) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 119401) (lf 25274906672) (lf 119401) (lf 119401))) (node (node (lf 73231) (lf 13424501221416) (lf 73231) (lf 73231)) (node (lf 31859235493) (lf 14180391872540) (lf 31859235493) (lf 31859235493)) (node (lf 6020685853485730830) (lf 58540080) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 64874163) (lf 8601226628356132) (lf 64874163) (lf 64874163))) (node (node (lf 11416121877) (lf 17475185946640) (lf 11416121877) (lf 11416121877)) (node (lf 92725) (lf 7049677465744414) (lf 92725) (lf 92725)) (node (lf 111315) (lf 8174062599686152) (lf 111315) (lf 111315)) (node (lf 210195) (lf 14318905097276) (lf 210195) (lf 210195))) (node (node (lf 10069198377858062) (lf 11977602119704) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 33737762475) (lf 7190004517333036) (lf 33737762475) (lf 33737762475)) (node (lf 114335) (lf 16374323248142) (lf 114335) (lf 114335)) (lf 222127))) (node (node (node (lf 5509489161) (lf 14594739316752) (lf 5509489161) (lf 5509489161)) (node (lf 44387977) (lf 15421656836120) (lf 44387977) (lf 44387977)) (node (lf 5912387943877871624) (lf 7473268081597498) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 62248619) (lf 16380510395452) (lf 62248619) (lf 62248619))) (node (node (lf 23529857679) (lf 13770115026996) (lf 23529857679) (lf 23529857679)) (node (lf 6319525391) (lf 34140091420) (lf 6319525391) (lf 6319525391)) (node (lf 30253883085) (lf 15971281588260) (lf 30253883085) (lf 30253883085)) (node (lf 126583) (lf 8386822127777830) (lf 126583) (lf 126583))) (node (node (lf 14592728181380) (lf 6414432739015696) (lf 14592728181380) (lf 14592728181380)) (node (lf 64318131) (lf 34150104094) (lf 64318131) (lf 64318131)) (node (lf 45641) (lf 16785836367880) (lf 45641) (lf 45641)) (node (lf 213279) (lf 16798721298494) (lf 213279) (lf 213279))) (node (node (lf 42283665) (lf 7047752515075096) (lf 42283665) (lf 42283665)) (node (lf 49641141) (lf 15420588333100) (lf 49641141) (lf 49641141)) (node (lf 120549) (lf 8314801699702804) (lf 120549) (lf 120549)) (lf 216397)))) (node (node (node (node (lf 83591) (lf 212315) (lf 83591) (lf 83591)) (node (lf 5263726380768838660) (lf 7189452077160472) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 100933) (lf 15420857293870) (lf 100933) (lf 100933)) (node (lf 28625477) (lf 8599300335509524) (lf 28625477) (lf 28625477))) (node (node (lf 5921439234722948) (lf 23396637724) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 25144153739) (lf 13766462820380) (lf 25144153739) (lf 25144153739)) (node (lf 5948486421909898250) (lf 15421670991950) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 25166253431854) (lf 6274522567693348) (lf 25166253431854) (lf 25166253431854))) (node (node (lf 18702447682062) (lf 34142516282) (lf 18702447682062) (lf 18702447682062)) (node (lf 6589012521) (lf 15415752806430) (lf 6589012521) (lf 6589012521)) (node (lf 42515) (lf 16247776401468) (lf 42515) (lf 42515)) (node (lf 32299581) (lf 8316453919946794) (lf 32299581) (lf 32299581))) (node (node (lf 19253271209992) (lf 6556682056919056) (lf 19253271209992) (lf 19253271209992)) (node (lf 10915272581729302) (lf 6556822717099048) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 113355) (lf 11291506264078) (lf 113355) (lf 113355)) (lf 207147))) (node (node (node (lf 39129733) (lf 209261) (lf 39129733) (lf 39129733)) (node (lf 13838868007) (lf 7260370577680408) (lf 13838868007) (lf 13838868007)) (node (lf 8036632260609156) (lf 7472854959427636) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 29151847) (lf 16240118650918) (lf 29151847) (lf 29151847))) (node (node (lf 45425291) (lf 13422887981086) (lf 45425291) (lf 45425291)) (node (lf 8200149541) (lf 12530312829980) (lf 8200149541) (lf 8200149541)) (node (lf 54893253) (lf 15971274248200) (lf 54893253) (lf 54893253)) (node (lf 62247633) (lf 8315765919867940) (lf 62247633) (lf 62247633))) (node (node (lf 4938833749578622995) (lf 10464695169040) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 5516420955310679586) (lf 6556683935967262) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 8600134121530516) (lf 21510512648) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 209815) (lf 26324532272) (lf 209815) (lf 209815))) (node (node (lf 49100435) (lf 17481628422160) (lf 49100435) (lf 49100435)) (node (lf 8471737907) (lf 15420855721000) (lf 8471737907) (lf 8471737907)) (node (lf 47693) (lf 12938336296974) (lf 47693) (lf 47693)) (lf 213303))) (node (node (node (lf 37556871) (lf 215421) (lf 37556871) (lf 37556871)) (node (lf 5513169417) (lf 7191376222523416) (lf 5513169417) (lf 5513169417)) (node (lf 9816541705) (lf 15420590954550) (lf 9816541705) (lf 9816541705)) (node (lf 61197993) (lf 31180509232) (lf 61197993) (lf 61197993))) (node (node (lf 10611335695) (lf 13425306530856) (lf 10611335695) (lf 10611335695)) (node (lf 89647) (lf 12806265531420) (lf 89647) (lf 89647)) (node (lf 32132404879) (lf 41985598) (lf 32132404879) (lf 32132404879)) (node (lf 15733664309) (lf 12254360133670) (lf 15733664309) (lf 15733664309))) (node (node (lf 11422415381) (lf 11976528377872) (lf 11422415381) (lf 11422415381)) (node (lf 7126927893) (lf 15418168734750) (lf 7126927893) (lf 7126927893)) (node (lf 111255) (lf 11425703021576) (lf 111255) (lf 111255)) (node (lf 213273) (lf 7331843665856572) (lf 213273) (lf 213273))) (node (node (lf 21650812559) (lf 13764315330584) (lf 21650812559) (lf 21650812559)) (node (lf 17205151224986) (lf 7260510700989484) (lf 17205151224986) (lf 17205151224986)) (node (lf 15491736383696) (lf 11291507836948) (lf 15491736383696) (lf 15491736383696)) (lf 206149))) (node (node (node (lf 4757210232804084740) (lf 21917349912) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 61166245) (lf 11840967949340) (lf 61166245) (lf 61166245)) (node (lf 31327621829) (lf 17483250051130) (lf 31327621829) (lf 31327621829)) (node (lf 65918635) (lf 31180509246) (lf 65918635) (lf 65918635))) (node (node (lf 27824823947) (lf 14594748753972) (lf 27824823947) (lf 27824823947)) (node (lf 14910510607) (lf 14595931543580) (lf 14910510607) (lf 14910510607)) (node (lf 28105872017) (lf 29974093862) (lf 28105872017) (lf 28105872017)) (node (lf 64874167) (lf 16789862906918) (lf 64874167) (lf 64874167))) (node (node (lf 14429715) (lf 6063276210278416) (lf 14429715) (lf 14429715)) (node (lf 64322229) (lf 6556135522326568) (lf 64322229) (lf 64322229)) (node (lf 56994505) (lf 6909074462504968) (lf 56994505) (lf 56994505)) (node (lf 220447) (lf 8601232533936208) (lf 220447) (lf 220447))) (node (node (lf 15414813339792) (lf 15414409051160) (lf 15414813339792) (lf 15414813339792)) (node (lf 25416001708) (lf 15421662079020) (lf 25416001708) (lf 25416001708)) (node (lf 120551) (lf 8315214016566292) (lf 120551) (lf 120551)) (lf 215375))))) (node (node (node (node (node (lf 5639) (lf 212309) (lf 5639) (lf 5639)) (node (lf 84643) (lf 6415121007530008) (lf 84643) (lf 84643)) (node (lf 21861264550958) (lf 7471479764576302) (lf 21861264550958) (lf 21861264550958)) (node (lf 120483) (lf 6626913899537428) (lf 120483) (lf 120483))) (node (node (lf 20573393543) (lf 13424765463576) (lf 20573393543) (lf 20573393543)) (node (lf 7931189803) (lf 13765120637980) (lf 7931189803) (lf 7931189803)) (node (lf 31327621769) (lf 7473269960645704) (lf 31327621769) (lf 31327621769)) (node (lf 12814616116631596) (lf 16245755795536) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 7258857692533894) (lf 14182432414774) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 5444222897855679502) (lf 34145344540) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 54893257) (lf 16385210637354) (lf 54893257) (lf 54893257)) (node (lf 53849) (lf 14316489170986) (lf 53849) (lf 53849))) (node (node (lf 41758355) (lf 6415394811697168) (lf 41758355) (lf 41758355)) (node (lf 32932981413) (lf 17477876602920) (lf 32932981413) (lf 32932981413)) (node (lf 15422343712920) (lf 8597924335351816) (lf 15422343712920) (lf 15422343712920)) (lf 207141))) (node (node (node (lf 83603) (lf 200035) (lf 83603) (lf 83603)) (node (lf 30783396517) (lf 6345164579691544) (lf 30783396517) (lf 30783396517)) (node (lf 5840189336935760900) (lf 7190143030029364) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 62247653) (lf 12254120535076) (lf 62247653) (lf 62247653))) (node (node (lf 7048439728771716) (lf 25007256604) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 8245948290520738) (lf 11980286482460) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 105037) (lf 21510536712) (lf 105037) (lf 105037)) (node (lf 62770863) (lf 8315216164049956) (lf 62770863) (lf 62770863))) (node (node (lf 54862479) (lf 30118331980) (lf 54862479) (lf 54862479)) (node (lf 20897309677608) (lf 6556134180149278) (lf 20897309677608) (lf 20897309677608)) (node (lf 109141) (lf 6624438387743752) (lf 109141) (lf 109141)) (node (lf 13378460767533116) (lf 12943168136240) (lf 13378460767533116) (lf 13378460767533116))) (node (node (lf 56963733) (lf 15417359755280) (lf 56963733) (lf 56963733)) (node (lf 64843431) (lf 15417634483240) (lf 64843431) (lf 64843431)) (node (lf 108235) (lf 15964430716942) (lf 108235) (lf 108235)) (lf 203057))) (node (node (node (lf 100997) (lf 218023) (lf 100997) (lf 100997)) (node (lf 24607806119) (lf 7049401782529048) (lf 24607806119) (lf 24607806119)) (node (lf 27041351) (lf 17482174732340) (lf 27041351) (lf 27041351)) (node (lf 62771943) (lf 22858988586) (lf 62771943) (lf 62771943))) (node (node (lf 53828229) (lf 14044987168798) (lf 53828229) (lf 53828229)) (node (lf 25412589221) (lf 14591904996380) (lf 25412589221) (lf 25412589221)) (node (lf 62241485) (lf 14525079779342) (lf 62241485) (lf 62241485)) (node (lf 62509264) (lf 8175715625236516) (lf 62509264) (lf 62509264))) (node (node (lf 47003283) (lf 6343651677450256) (lf 47003283) (lf 47003283)) (node (lf 32664022707) (lf 15417363425310) (lf 32664022707) (lf 32664022707)) (node (lf 45639) (lf 16239307053064) (lf 45639) (lf 45639)) (node (lf 206089) (lf 16799258171440) (lf 206089) (lf 206089))) (node (node (lf 9998691925767188) (lf 17482433731600) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 5660817894048289818) (lf 7048854711065644) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 58043085) (lf 6909075267811342) (lf 58043085) (lf 58043085)) (lf 212283))) (node (node (node (lf 52240007) (lf 13420736819216) (lf 52240007) (lf 52240007)) (node (lf 6587435529) (lf 7262019845134360) (lf 6587435529) (lf 6587435529)) (node (lf 10890807817) (lf 15421664700470) (lf 10890807817) (lf 10890807817)) (node (lf 61182633) (lf 15966851354674) (lf 61182633) (lf 61182633))) (node (node (lf 4866635141830415366) (lf 30109943340) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 8468586023) (lf 30112508956) (lf 8468586023) (lf 8468586023)) (node (lf 8389164117101710) (lf 27959273040) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 32943483573) (lf 12254363280422) (lf 32943483573) (lf 32943483573))) (node (node (lf 28635902613) (lf 14175560022032) (lf 28635902613) (lf 28635902613)) (node (lf 15719492117) (lf 7473126884546590) (lf 15719492117) (lf 15719492117)) (node (lf 102039) (lf 6626362533106696) (lf 102039) (lf 102039)) (node (lf 211229) (lf 8317830725410876) (lf 211229) (lf 211229))) (node (node (lf 15277240429710) (lf 34131163160) (lf 15277240429710) (lf 15277240429710)) (node (lf 8202770973) (lf 7471891813004332) (lf 8202770973) (lf 8202770973)) (node (lf 52837) (lf 16239310198804) (lf 52837) (lf 52837)) (lf 211273)))) (node (node (node (node (lf 69253) (lf 221525) (lf 69253) (lf 69253)) (node (lf 84517) (lf 7470652178059288) (lf 84517) (lf 84517)) (node (lf 96416) (lf 15417636056110) (lf 96416) (lf 96416)) (node (lf 8530729332999330) (lf 7331288541329428) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 20573393541) (lf 14594741413912) (lf 20573393541) (lf 20573393541)) (node (lf 5370334616419582986) (lf 30106205212) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 8177095005538440) (lf 17483253721160) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62245549) (lf 5992772710976548) (lf 62245549) (lf 62245549))) (node (node (lf 7259959083209862) (lf 13770116599866) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 32123997839) (lf 6063278089326622) (lf 32123997839) (lf 32123997839)) (node (lf 59089609) (lf 24935472) (lf 59089609) (lf 59089609)) (node (lf 66975475) (lf 6626916852327466) (lf 66975475) (lf 66975475))) (node (node (lf 48049799) (lf 7470925982226448) (lf 48049799) (lf 48049799)) (node (lf 93751) (lf 17478145039400) (lf 93751) (lf 93751)) (node (lf 42571) (lf 7331836686534664) (lf 42571) (lf 42571)) (lf 202023))) (node (node (node (lf 5509637) (lf 201065) (lf 5509637) (lf 5509637)) (node (lf 8034429471640226) (lf 7471064494922776) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 28641168005) (lf 7190417907938356) (lf 28641168005) (lf 28641168005)) (node (lf 64346853) (lf 16239850215460) (lf 64346853) (lf 64346853))) (node (node (lf 79499) (lf 27700010012) (lf 79499) (lf 79499)) (node (lf 88621) (lf 13766999693340) (lf 88621) (lf 88621)) (node (lf 11687544482993220) (lf 28355616776) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 34288293551) (lf 22027984932) (lf 34288293551) (lf 34288293551))) (node (node (lf 42279561) (lf 30118872654) (lf 42279561) (lf 42279561)) (node (lf 20897309151248) (lf 7470927861274654) (lf 20897309151248) (lf 20897309151248)) (node (lf 6128983214411523092) (lf 5850794512885768) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 34290130142) (lf 25249216560) (lf 34290130142) (lf 34290130142))) (node (node (lf 79387) (lf 17479212493840) (lf 79387) (lf 79387)) (node (lf 93849) (lf 17479755658280) (lf 93849) (lf 93849)) (node (lf 104091) (lf 6625951021549582) (lf 104091) (lf 104091)) (lf 202035))) (node (node (node (lf 69127) (lf 214393) (lf 69127) (lf 69127)) (node (lf 6415535501558918) (lf 17479214591000) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 52792967) (lf 15421664176180) (lf 52792967) (lf 52792967)) (node (lf 62770855) (lf 16240655521834) (lf 62770855) (lf 62770855))) (node (node (lf 27425579146) (lf 30115970078) (lf 27425579146) (lf 27425579146)) (node (lf 31859235499) (lf 12805997094940) (lf 31859235499) (lf 31859235499)) (node (lf 6020685853485732934) (lf 16786641692174) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 64875251) (lf 16239836560420) (lf 64875251) (lf 64875251))) (node (node (lf 11415071251) (lf 7258445358575632) (lf 11415071251) (lf 11415071251)) (node (lf 8527149196461202) (lf 7471615056047134) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 36375) (lf 11288260397064) (lf 36375) (lf 36375)) (node (lf 213265) (lf 13492926053426) (lf 213265) (lf 213265))) (node (node (lf 81439) (lf 10878086297624) (lf 81439) (lf 81439)) (node (lf 25416259227) (lf 15416561785900) (lf 25416259227) (lf 25416259227)) (node (lf 115423) (lf 8386818906552334) (lf 115423) (lf 115423)) (lf 197951))) (node (node (node (lf 70153) (lf 13424763366416) (lf 70153) (lf 70153)) (node (lf 44388005) (lf 7473263518194712) (lf 44388005) (lf 44388005)) (node (lf 5912387943877872708) (lf 15420055130170) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 28628523) (lf 14318926078012) (lf 28628523) (lf 28628523))) (node (node (lf 21378702983) (lf 30115978286) (lf 21378702983) (lf 21378702983)) (node (lf 14914708015) (lf 14181197181980) (lf 14914708015) (lf 14914708015)) (node (lf 10892382737) (lf 29973569572) (lf 10892382737) (lf 10892382737)) (node (lf 16868812368052) (lf 7331290957248550) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 14592728181394) (lf 5921851526102032) (lf 14592728181394) (lf 14592728181394)) (node (lf 49638067) (lf 17482437401630) (lf 49638067) (lf 49638067)) (node (lf 23374409) (lf 18269888520) (lf 23374409) (lf 23374409)) (node (lf 218397) (lf 8600954971672636) (lf 218397) (lf 218397))) (node (node (lf 42286737) (lf 6344065068055576) (lf 42286737) (lf 42286737)) (node (lf 16017965) (lf 15420051460140) (lf 16017965) (lf 16017965)) (node (lf 54851) (lf 6274108103346196) (lf 54851) (lf 54851)) (lf 203083)))) (node (node (node (node (lf 99973) (lf 218455) (lf 99973) (lf 99973)) (node (lf 5262036981152760836) (lf 6415395885439000) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 101059) (lf 7473129032030254) (lf 101059) (lf 101059)) (node (lf 27576901) (lf 16787446987796) (lf 27576901) (lf 27576901))) (node (node (lf 27017945737) (lf 26213891100) (lf 27017945737) (lf 27017945737)) (node (lf 25144679083) (lf 12392068042780) (lf 25144679083) (lf 25144679083)) (node (lf 104011) (lf 15421670467660) (lf 104011) (lf 104011)) (node (lf 25166254492718) (lf 8174203796737060) (lf 25166254492718) (lf 25166254492718))) (node (node (lf 10884489743) (lf 30113613370) (lf 10884489743) (lf 10884489743)) (node (lf 31989781646) (lf 6555859302240286) (lf 31989781646) (lf 31989781646)) (node (lf 7895689420968080) (lf 16243057796668) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 65918651) (lf 6909079025907754) (lf 65918651) (lf 65918651))) (node (node (lf 19253271211028) (lf 7471063421180944) (lf 19253271211028) (lf 19253271211028)) (node (lf 10915272581735462) (lf 7471478959269928) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 6237280849675981850) (lf 8599298724896776) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 197931))) (node (node (node (lf 18098693) (lf 200045) (lf 18098693) (lf 18098693)) (node (lf 85543) (lf 6556683130660888) (lf 85543) (lf 85543)) (node (lf 8036632798268098) (lf 17479758804020) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 64342693) (lf 12941583743014) (lf 64342693) (lf 64342693))) (node (node (lf 53288587) (lf 58803740) (lf 53288587) (lf 53288587)) (node (lf 8199099941) (lf 30109882396) (lf 8199099941) (lf 8199099941)) (node (lf 54893259) (lf 18275400712) (lf 54893259) (lf 54893259)) (node (lf 62773993) (lf 16789594464292) (lf 62773993) (lf 62773993))) (node (node (lf 14315164081288) (lf 34146977364) (lf 14315164081288) (lf 14315164081288)) (node (lf 15450533427) (lf 7471065300229150) (lf 15450533427) (lf 15450533427)) (node (lf 32939281045) (lf 8313700577454088) (lf 32939281045) (lf 32939281045)) (node (lf 203659) (lf 16243057784880) (lf 203659) (lf 203659))) (node (node (lf 41760403) (lf 17479749366800) (lf 41760403) (lf 41760403)) (node (lf 86681) (lf 7473128226723880) (lf 86681) (lf 86681)) (node (lf 24422989) (lf 11701382566926) (lf 24422989) (lf 24422989)) (lf 219445))) (node (node (node (lf 10231303) (lf 201607) (lf 10231303) (lf 10231303)) (node (lf 8104935922943110) (lf 7471889128649752) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 102985) (lf 17479759328310) (lf 102985) (lf 102985)) (node (lf 27562537) (lf 41974832) (lf 27562537) (lf 27562537))) (node (node (lf 10607664651) (lf 12529536101416) (lf 10607664651) (lf 10607664651)) (node (lf 62216869) (lf 14592710305820) (lf 62216869) (lf 62216869)) (node (lf 6020685853350202382) (lf 29977296946) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 65922739) (lf 11704603792422) (lf 65922739) (lf 65922739))) (node (node (lf 11415071237) (lf 10877012555792) (lf 11415071237) (lf 11415071237)) (node (lf 8201201189) (lf 7190414955148318) (lf 8201201189) (lf 8201201189)) (node (lf 114393) (lf 5992768952880136) (lf 114393) (lf 114393)) (node (lf 198933) (lf 16243057785916) (lf 198933) (lf 198933))) (node (node (lf 10069198377856014) (lf 12389920552984) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 12944407090330) (lf 7471479496140844) (lf 12944407090330) (lf 12944407090330)) (node (lf 30257033937) (lf 16786641681422) (lf 30257033937) (lf 30257033937)) (lf 198981))) (node (node (node (lf 9804456457) (lf 30107574288) (lf 9804456457) (lf 9804456457)) (node (lf 61166247) (lf 17483241138200) (lf 61166247) (lf 61166247)) (node (lf 31325523653) (lf 15420860439610) (lf 31325523653) (lf 31325523653)) (node (lf 65920747) (lf 16792827258940) (lf 65920747) (lf 65920747))) (node (node (lf 27824824975) (lf 14044992935988) (lf 27824824975) (lf 27824824975)) (node (lf 14910510631) (lf 14595394670620) (lf 14910510631) (lf 14910510631)) (node (lf 54894285) (lf 15972892200996) (lf 54894285) (lf 54894285)) (node (lf 60983) (lf 8597928361883686) (lf 60983) (lf 60983))) (node (node (lf 77335) (lf 6555170228419600) (lf 77335) (lf 77335)) (node (lf 32930883237) (lf 6133923054114856) (lf 32930883237) (lf 32930883237)) (node (lf 23368217) (lf 6626912288924680) (lf 23368217) (lf 23368217)) (node (lf 215327) (lf 16799258171454) (lf 215327) (lf 215327))) (node (node (lf 30241272465) (lf 7188490004479000) (lf 30241272465) (lf 30241272465)) (node (lf 49641133) (lf 7473266202549292) (lf 49641133) (lf 49641133)) (node (lf 124645) (lf 8596276678510612) (lf 124645) (lf 124645)) (lf 218445)))) (node (node (node (node (lf 99975) (lf 215387) (lf 99975) (lf 99975)) (node (lf 5263726381305709572) (lf 7259820821862424) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 11428729413) (lf 15421662603310) (lf 11428729413) (lf 11428729413)) (node (lf 28625445) (lf 8600949602963476) (lf 28625445) (lf 28625445))) (node (node (lf 7047339141565572) (lf 24201947164) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 31590275755) (lf 14041341775900) (lf 31590275755) (lf 31590275755)) (node (lf 54368971) (lf 17483255294030) (lf 54368971) (lf 54368971)) (node (lf 66969323) (lf 6626366291203108) (lf 66969323) (lf 66969323))) (node (node (lf 9575653213215752) (lf 14595423774792) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 6589012497) (lf 17477337108510) (lf 6589012497) (lf 6589012497)) (node (lf 109267) (lf 16793889455684) (lf 109267) (lf 109267)) (node (lf 60013) (lf 8386822664648746) (lf 60013) (lf 60013))) (node (node (lf 40185493) (lf 7049263269832720) (lf 40185493) (lf 40185493)) (node (lf 48064167) (lf 7049403930012712) (lf 48064167) (lf 48064167)) (node (lf 128733) (lf 21512085518) (lf 128733) (lf 128733)) (lf 216365))) (node (node (node (lf 43324037) (lf 197999) (lf 43324037) (lf 43324037)) (node (lf 5298136284355380230) (lf 7471476811786264) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 8036632797480068) (lf 15420053557300) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 27577927) (lf 16377557605414) (lf 27577927) (lf 27577927))) (node (node (lf 53813899) (lf 12391424747550) (lf 53813899) (lf 53813899)) (node (lf 14642600485) (lf 12805191785500) (lf 14642600485) (lf 14642600485)) (node (lf 58041037) (lf 15972884860936) (lf 58041037) (lf 58041037)) (node (lf 32005804240) (lf 8597240898675748) (lf 32005804240) (lf 32005804240))) (node (node (lf 39660179) (lf 5569595485728784) (lf 39660179) (lf 39660179)) (node (lf 5516420955041973266) (lf 7049265148880926) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 8599858840176788) (lf 12940772145160) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 220075) (lf 27938290736) (lf 220075) (lf 220075))) (node (node (lf 49100427) (lf 7473125005498384) (lf 49100427) (lf 49100427)) (node (lf 8471737899) (lf 15421661030440) (lf 8471737899) (lf 8471737899)) (node (lf 24418845) (lf 19075194894) (lf 24418845) (lf 24418845)) (lf 214327))) (node (node (node (lf 39654023) (lf 219517) (lf 39654023) (lf 39654023)) (node (lf 14103629349) (lf 7261744967225368) (lf 14103629349) (lf 14103629349)) (node (lf 14114132551) (lf 17482175256630) (lf 14114132551) (lf 14114132551)) (node (lf 31333388969) (lf 31717382192) (lf 31333388969) (lf 31333388969))) (node (node (lf 10615529999) (lf 14182428744744) (lf 10615529999) (lf 10615529999)) (node (lf 6589011495) (lf 13768341875740) (lf 6589011495) (lf 6589011495)) (node (lf 8389164252632262) (lf 41991742) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 59989) (lf 12941557522470) (lf 59989) (lf 59989))) (node (node (lf 4974933053048890372) (lf 12388846811152) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 15717393957) (lf 17479753036830) (lf 15717393957) (lf 15717393957)) (node (lf 126675) (lf 7329775102217224) (lf 126675) (lf 126675)) (node (lf 214297) (lf 8176268602279996) (lf 214297) (lf 214297))) (node (node (lf 21381328527) (lf 14039194286104) (lf 21381328527) (lf 21381328527)) (node (lf 17205014647962) (lf 7471616935095340) (lf 17205014647962) (lf 17205014647962)) (node (lf 7931769028452512) (lf 11703824700436) (lf 7931769028452512) (lf 7931769028452512)) (lf 209221))) (node (node (node (lf 4758337232222555140) (lf 26212317208) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 31317117577) (lf 11978407427100) (lf 31317117577) (lf 31317117577)) (node (lf 28104297097) (lf 34150118458) (lf 28104297097) (lf 28104297097)) (node (lf 61707947) (lf 31717382206) (lf 61707947) (lf 61707947))) (node (node (lf 23529856647) (lf 30111983651) (lf 23529856647) (lf 23529856647)) (node (lf 8468057615) (lf 30118287388) (lf 8468057615) (lf 8468057615)) (node (lf 59089615) (lf 15349719791654) (lf 59089615) (lf 59089615)) (node (lf 66973415) (lf 8599302751428646) (lf 66973415) (lf 66973415))) (node (node (lf 14433815) (lf 7470651104317456) (lf 14433815) (lf 14433815)) (node (lf 47532693) (lf 7048716735240232) (lf 47532693) (lf 47532693)) (node (lf 56994457) (lf 7331286930716680) (lf 56994457) (lf 56994457)) (lf 198949)) (node (node (lf 18979) (lf 17475993353240) (lf 18979) (lf 18979)) (node (lf 8471211567) (lf 17483246381100) (lf 8471211567) (lf 8471211567)) (node (lf 124647) (lf 8596688995374100) (lf 124647) (lf 124647)) (lf 216399))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1934eaf0de87b5366c66a13e8d8e19a84fa6c884de6af8c82100867a12c9ae23669a5602b85d27fa4d9b33d866a13e840e05a861a1548596364467b19a84b21129ae2103855e3ab8bea3168c6631b9b226c99b2e15a9ad6058855215585ba1dd9fce6bc9b121028d9a1379abe320872219e4eaf157840e022846a3ab87026cb4eaf157a0066bf9ae21609b261599ad633a840e022846a05885561dda0226c7a02619a844a13784fa1b886fe6af891e6bc9a6a1009fb2366827619f8f563998eae1f982bd809c06e1bf9a69808c08a26281a1807ccfa2d9601b4249071805dfd619660132938a526c7a00f20b887f262887d802c8223108a5221360072069a8919adfe26bf866a800ce426cb4ecb42a8f553a0ce823b25fff20b887d7fec0d62b55ff77e0906d7f8c6f27f4c40e02285a61165fcb03284a57e0d0ae3d25f0b12784a200c8bfa156507b31b840e1c0845d19acc6e103808a1c08465112d07a7f2907a19a84491a0c7866c4466b10386aa31b9fe1112db2e1129f826bc444b13e9b2230a84de6af8c8241e84b21a0844a1aa840e19a86661b09a6a024846a3198c726c99b1e2089f0a6b59f6633784822f88f1a42b904d7c2c6aa7c28682112877610381621555f8341e868211287761aa875a1039f8141ec682112907a6b59fd27fcc77e6c45fd31699afd41ec682112858e1f29afd39ece7a41e476342a8f151a0c4026af84de10186826b545ab10385a91a0c5927f245ab1578761112c6aa112840e1a08c66117846616a80926bf9a6a1b386b26cb9fd26bc468311286826cb9fca6c985a6392ce4a6bf5fef103809a31c84657f2c6aa7e1c40e1d8c08a11646831aa840e31b808a119444b1d8844a6bc86827e15fbf253906a3435f876b884fa6c884de6af8c8212c9f867f684817e1c4de6af87226c44f5b7f29ae139bca6e3794e6b39b8f1d1a0c6aa6b8840e15786827e19ad5341db1239a87223c684811a0c68213e8d8d1a0c6aa058855e1379abe1d8844a6bc84b21038cf6154861a6959b1202b872211f8f163c68e6639a8fae3d6904e7f884fa6c884de6af8c821129af23088c6631c8c6e6c99b1e6cb88223668be21a08dc6341800a21347636c49ae217384de6af444b1aa840e1129a6a0249fbe11a8bee1d89f017f3c56a1609f8b7e29ad51d8c2861aa87617f1ccde1485fbf12c9ae21579fbe6b584de7d99fce1579fc57efc44a69a828602486aa1039fbe1d886957efc55e0a1809212c9ae2103853a6c49fbe304805602784de13e9abe6c885ce3209feb1219fdb1939fd73c590aa3d15fbf0a180921aa840e7c087631d882d5112c6aa1129ad67ef858e1119afe1b39fd57efc6aa1039fbe2fa8bee31b9b2e1b39afe1e486a201085557efc6aa103846a00880267ef86a230185557efc6aa1e49afe1b39b2e1d69fdd7eac7927ea444b1aa9ae21039fda1129f8715a9b260228c6611a444b1aa9fbe1c79fda14284de7d984b26b8840e7fa8bee319844a7e1869e6c9894e0108cde1488f2e0668e660888f461945feb1aa9fe71039fe302284697f7c40e31b8da611a80261a75fdb1aa84463709fd76cb9fd33698dd57f3cf2e3999fcb3d1864d7efc50a12c9fbe15784de13e9abe7d99b2232084823c68e6a3cc9fc71489fc333785ae6c95fbf1aa850a12c9ae210384de13e9abe7d99b2232084823c68e6a3cc808a11a8c666c98cde15a85217eed0ae3cc5fb720b809a31c88757ecca4e2949b1e7ebc82e0268c7221e5fab33a85557e9d0aa3cb467b120867a7e8cf1a42b8f597e7d0923ed5f9b3929b257e5d0727e4d0923c15f8f33f81761555f8b1e49afd414ce6e4148be17e1cc223199b2633785223438f2e42a90697e0c6961a680262fb84697dfcb862bd8bbd7dec40602b85ea1215f774318ee5708c3ae086caa63bb90a2409421708580320865be76a99afe1b19a696b4dad26f986ce7635ad31b286d27085abb0298c821215aaf6ae9aae6b285ce6b45abb7dd9aba1709ab17ddc5e616f9add7dcc16a33a85597dbcc9e3398d697dacb9e2ed8e522d689bd3f6d08e3f65f676af9ae216f9ad57d8cb9e28f8af62b55aab13184b66aa5f5f2e789ea24f89c1240cba27cf48ef24088ee2b55f5b33e855138bce2e38a8c1d7d5df1a0f4892b0dc8055226c89a22784ad247c92a2ac891d7d4c82e29b8c6a21f5f4f16e81b67d34cef33c8cee2d95f4f4f681be4fc5f4b42d900d7d1c38a7d0d0124288ed5400c9322574e7f39f90017cecb022e789f27ce8b3a2ee5f3f22589c97cec8962e789f22705f373898e59282cb9e2828b8a2ee5f3324f89917cbdada6ad85ce6bd5f2b3898dae1a85f2733d85597c8c3367c7cee64318eb51ecc3661f1878905cc79e05c85551ebc7b22d887ad7c6c30e0db83d17c5c61e12b5f130dd83c52c4c6661cc413704d89212a2ca322a28b122975f0f0bf83a5059c15e0598b657c2cc0e2fa809211a5f0710185f61df85217c0c2861a75eff0ff8435769cc3a3129da5) (ReplayFast.packedGroup 6 0x2088a5221240cf6b8844a6a9801612d9abe12c873e10684d26c88c9a12a80ca69580d2035803e00d84a216e83fe65c99761dd80ce1a786aa1b986de1ba9a6a6bf9b2e01a8c460af857a6b5843e1518efe30790aa3138f2e1209b250afc3fe15881561478f364248f0610f40cf2fb8daa1a28ad61dc8b0a33440176b8841a1129aa60ff80ce1cf82be1dd85de16e864a6b5856210b8a6e1e584aa6bf84ee1b7887e1e69b221488c1236586923699b2e10c8efe42a8f2e4129f5200581566ca861e69544331129aa60ff997265d843210d86d2016807269a80566c7816629a82e5148c44a6a9856216e841a0ff9f021489a6a6ca806a18784366958efe05590aa3cb851d29bc44a6a98bfe3278c9a6ca9b2230c852110bc77665c9976007803603580d2032842e6958daa369868a2b58a6e6cb464b6b880ce0af85de16e844a6a9879239245df1dd873e106844a6a98bd210b849e12b84ee3279b226ca8c321489ad61e49afe6c4857a1778bd9148c41a1129aa60ff85621728ce21488f364248f0610c84361aa806a7c09a6910bc7761cf841a1129aa6007803200d80ca1a79a561b786ea6bf9b2e10b8efe3c090aa42b8f2e3d2864a6b585c60559f51192c44a6a9857a6c485da120864a6c9822216881912f4c7761cf841a65c99762ff8c061a48daa369868a12b9b2e007803203580d20328ad66958a6e6b585521e4855e6bf9b121768bd929bc44a6a98c460ff85c615881561478f364248f0610c86d269a834e0b542bf033873e10682be29b8bfe12b84a200d87661a54a6f106873e1a686a600d876612742bf6b880ce29b873e0af841a3668bd200d86961a986de3019afe7e88bd9366dae20338a6e1cf82be1068bfa2ff9fa21a686de2f69afd2f4dae2033873e0af841a1129aa60ff84aa13b8d9a6b585621e59afe1b7869a1a58da60a19b2e69a806a1b48bd1005cce231e80151e5c44a6a985621cf841a10b8efe42a8f2e1e581566959f166ca9b123389f05366dae20338a6e1cf82be1129aa61858d9a392dafe15e8bd9366c41a1b7869a30185561678d852f6df6610b4a6f1cf82be106804205486961b79afe10b8efe42a8f2e1e581626b547971129aa67fc9f510afc41a16e82be00c804212b8bfe1a942bf16e841a0af84ae00d80ca1a99a5630185c63d642bf16e8bfa327855a6ca85ca6b540cf6b89abe03385ce6c440cf6af9ae2106844a6a983fe65c99760af90aa3bf842e6bf86de29b887e10d805a000800601c806a6c79a6a20b82860b582e60d3833e0d18a6a2f68bee36b8daa0598ad6015889e033887625c8b661e583ce0e04bdb0a1841a1129aa60ff9f021a8871e1dd879211f9ad63c69fba147487f1b7844a6a98c466cb8da621f4a6f106844a6a9855e158857e6b59b260589fa921fcc22375442f1129aa60ff87c215e8e4a6cb86ea10b9b2630f843210d9be601680720a18bda6c7442f1068da636686ea1129aa60ff997265d8c5e21f842e10d9be63128c327c09b1e6c8874620b809629b88ee21e487f317844a6a9805a01c806a6c79a6a20b8a6e21f4e4b0ff8c461b284310afdabe6b88e4a0af86de1baa0026bf4e4b3c5844a6a983fe1c78e6611f8bce322800202b9b2a6958e4a7d98435392c41a1129aa6157857a1589afe6b581621e4861a15242bf6af9ae2106844a6a982be1a5869e3699b2e7e2844a6a987760ff8e4a6b587923909afd392cf2e3c585221478bd60038485120c7761129aa60ff9fc66b5879239242bf3cb9abe6b8841a010802609c828e0a2828669a84823cc869a2fb8c063699b2e7e882be1558eb26bf859e6bc4eb31689f990afc44a6a9806a0ff86d2311843a3c290863ac8f2e3c59ad61488526003847e5919fc26bf85b680487d60af5fc316c9af338f9b25591d9766c4877e2009afe6bc96457e8c44a6a9855e15885566b54f331129aa63cc9f8b15e85627e24f331dd844a6a99a6a01a83fe1489ad61e49be62f4df6610b44831129aa60a19a6a01a8f2e3c59abe6b883fe2f48bd612084860038f321dd9f526b587926bf9be615e843a7d9cf0242b8f4a1935f530ff85621474f330a19a6a0a2828e0109ae2106869a36b8daa3698f326cb5af320683c53d6c55a6b54f331129aa61b4844a6a9806a0ff8bd210e8f0242b8f4a33599763cc9ad6158851e6c4877e2009afe2068e560f196913ccc556157864d399c44a6a983fe1c7873e6af84b61204d9b1ba87420a2869d341cafa2b54bdb29b82e51a0c0d612a466b0259f51112c66a1378449005c5260058be119ec37e0de8055112c66a12c867a3669ad66af9f6613e9b22320844a7fa8e663d6444b11286e21a0866a13e9b221d69fde3829b2d1a0cd9a7f09ad5112dabe19a84fa6c88c823669f666b5840612c9af21128d063cc444b6af866a13e9b223208d9a7d99ad619e84b2112868210185221478bda00380121219fa219f5feb1018f163cb848600385257f3d0c64255fb33cd8e6a7de4e6339880193d5c5de)) (q (ReplayFast.packedGroup 6 0x10686951a6c41a1a65f031069f010f3cbaa0f343c32ea83c10f1cbaa0f143cb2ea83c9397cba6397600737da005399c4163995f8f1059f8d282cb022825f1b2ea9f19844c3020d660bf278a0bd0f4cbaa0f4610f0e88b26268610b01d8139841c26a05261030bd873983fcc9233460fb2e888962b5601b3e38ee97d4cbaa7d44fb7343a01a3ed60f72e083661f5838d838cdca8384fef4118fed812cb9e8124fd322190022388fd23f960f340388dd83bcaf236fa09683ae09238460e707481de01560972bc8b8282560e32e087e26b560df7f78325836cb9a0bc83a5810c40e81060d70a583253f5d0a23f54ee33ea8ee1834c0f64c55f3f3569f3d833c4c21ce4f5f4248f5d832ced63af832582ac0f282a60c7190847271a60c332a8e1182fccae03c883e23a50832ea90813f3cff23f35f3f2ea9f3d82ec1860155f3f0819f3d296ca3229660b70aa9b1d82ad2fa08f8fd64288ea181dc886239606f3fc8e9980ccb7e0e25ad70ae9ad57c3ceee3df873939cc01a4108e717c1c2f20cb597304b970f289826d5c2c0ea0cd57070a5838d591cba659157032e6880a7c356fb225a0315bccb0a04b826e05681a202380862468ace0d64e9f3b48e9d5bbcfda3b0501b41190193fcd0c63fc561f03a80f250d4a9301d81910cec4167c143270ce8a920c951a72e991a5549ca322b882ba3718b762974a7328f8a71500ca3e65c52fb32b8aea03c888627788e5469cd5639651a36b79dc212e9d5d3d0cae681d4ee711c8739240c9f62404e574238f4129ad70a2e7a06e5bb91a2469970e38083f20fd83e6829952650092fa5878e5639796fa0d982f22d48e1e1f58b8282aa0725c097063b990c63b3a0460e396f229a8dce7e060b32e082a68119fc20cb609728c82aa82560af2ea831a0dd83d182acaf62c1970681c9401827c2ba2dd8dc66b5606f549a09e5be96ee1d596f21f1875e50083665c2a06e81c8af65c160a72e79645828cb760aa82f26c7609f5bb970a2e796465c3609b2cf8b421ed609736f8a5d6cbcbaa6cb60732e08af236f9f997dacb9e81c4b332d08b327da605f2e7a05d824df4a426608f047810e015608b0daa07d821ce1a81fc7323dec78a3de8f8f42d8f8d81ec0760664f774318f7581ccb062f04d5f35796fd815c31605680557f3dfce3dd502343190222a956ff37d8dfe30756f72e78a1e2c08bb93ffd08e3ff56ef5bd952681596ee81c961e0bfa0795bbe0725878b9a0d882fe81f92fa5c28b9e0fc94025c396fe3ad90c63b99f0e20288025bb96fa3559f355bfcaf22e783360cb80ee0aa96fe5c18a1e2e18bb9820c0ee0cd607f0fd970981cc3e65c2605754996f6815961e0bfa07281ed70a2c18af6500a0665c160770aa832d81cd70a81bcb9e2f08bca2e28a2a0674b1337b8b11815d5265bda0565c28b062bd94025c1a06b0bda0672dd82aa818cdbe6c7605f28a8bc5815cbaa815970d816cbaa3898ac639560575c28bc22cf8b423958ad20f1605378885be79447b319987b16f9ce2e6f9604f2918b656f9c7b61ee868e6f949cb28189c9812cb8a2848bb929ac2960aa8a6a5c160470a987e20e36043316845d7c4cbaa7c44ac72b18ad27c4603f28f8a693becfaa3be4f7f4288f7d3afd0a23af603b3729b1d80dcaa63ad90c6408603335489bd80bcba60f18b62395602b3888e1e30760271fe9e91808c0860b5a01301081a1801ca463878db1800c5fa79c4a7b28f8b8e29e5ff328f8a7929cc85229c5feb28f8a717f7c38e7f0ced23ae5fab0d882f26a983a57e8df1e0cb414f2e98d56397414b052801e0534d633578d6230757030da8b9a0e983a220181ba5bb8d665c05f9b0aa9ad728c9ad57e2cc523785f8334f8d463075f7f2ea9f6b0c683c57d4c37207483c16c7cae628c9b1d3e1cfaa3e15f0733a85516f9c5463075b2f0c69f116cacb9a0bf8666200878a3e390b63ba83a56c8c6661b5500f4038fd342d8fd1404d0a24045b1f297832e6bcd00e42d8eb96b8cba63955ad72979abf40490a23b5838d3bdd0463bd4ed342d8ed16a9c38e69acee64318ecd695cb9e7df59770dc83c510dc07210d59732e3885229d4ca73298ca22b5564738990833808e553eec796369805230746831048ca61a04f5b26381a13ccc0860684f2f1c18dd53b1d0463b14f1f05881913c5cace2464f0b3b28efd39bcc6a39b4f0710581621668555002c3fe19d800a10f4eb33c790924208d2d399ccea05885a21554e4b7e08f01069cc5e349419f06780220694d9b31a8dd52f6cce217e81561494bd32ac8ab67da4a6f05585ea1494a6b2e18a7921fcb660598972068479710686ea369869d192d0423ee45df1d88efd148cbee3018d25120c1a2112c9762638b6510cc0860b5442f3248c1d033c89e0154017106844a6a983fe65c99766b8801612c84b61349abe6c8873e32684aa00c803603480ce1a586a61aa86e61ba8bee3018daa69a9b2e7e8806a311843e3c38cd241088ae23b8fba6c782bf) (ReplayFast.packedGroup 6 0xba80260b760d303aa0d189ac366837603b0bda039896d4465e2a26a0aa98028259646896901d89bcee283d626b5e282aa2dd97c2818c2f68185f1f7c7a189899c02204f62631d5a0b25eb611b2b7a1197d1c3627d15053022819124ed05224e625f08189cd896cee283d97d1895ccf61858551893c7d620090855e2d56e0fd83e64e9978a55a624b27f8d5a363578b53e92b68929556893955a55c8e026b88e5e2cf8d2a3558d525bd954e559955e20181b627788865e2a25385289a9893e0a655c624b36f8b722b994fa0bc92b66c782b2554a24a556a24e55c624b0bca24a862624f53e82f24ad8e263968d56553a20e892ceee3afa1fd891cb3a2ee62433338d9187fc76687f833588fc162154623b356a23727b89c588cc0c284257ab0ac97a95e2c2f25e2622f20d8b6588ac1ca0e862273559f3522dc8b6384622335489bd887cd52397578b83683ae0da81b65e2621b3598e5d885cad20f462131258055883c80a06d83ad882c36a332c8060ea4cbf32f8cca307620739d8019880cc5e3398c1d87fc0ea29a502f40b864a21161fb38987b587dc1ba08d61f306e83a187be02a6b861eb3ef8f11879cc6221d61e337b8e11874e1d226a43a70d883a5877c8aa2b5611706ea12525aca568458969876cb6e400a11629561d73868fa5874d0063be83a9873cdda872cdca0aea1c71f89c29870cece7dd8ff22a7ca9e0e861bf2ff8dd586eccce287892586dcae283861b33688dd586bc15a06461ab22589bd869c9323e961a32ad8ad20d6619f2868d91866c08e21c61970238c6a21e41ff2219ad507dc1f607f805519fc0ca19f5f3327b9f31864cc727ff4a9f2a789a1863c1ca0ec618b200836a1d050b72bd90b5861cb022878bc9860ced20e2617f2b289cd85ec08e21d61773af909185ccad20f148e722181ba4248fd6239616f2c08bc185acb720ac8dca297612f2bb8db62a0883a84b88e1859c0de2486163258a15f3fa8ed9856c13e855c0360b561533899ae1853c9a6852cffe3bc61470218191850c12a217891984fcaa63f688e584ec3760f4613701082d523ac8ea403d00e295613333d8551424ceee3fe909184bca9e0cd49bb33b89ba252612b0bd8335849c88626861230208871427c31e4275f472e082aa7d1a095847c2f20d883a1846c83e296895a845cfea40560f32db883e83c8a59843cc6a21d4de724f89bd376cde62fb8dd982fdefe392865d82ac30e0a460477e49efd7f1ce026b85fab31588757e6c1620685f572e18af62ee5f1733d85557c2c09a31c84696b5c9322675abb02588753d0c2f63d05aab3af8f415becd0236050c7315886d42dcb862f050af01e808229d50ab0c780c70318ad5428c09229f509f0c48055424cb96843508f277a0a9422cb766b550872e69fa941fcb767e6506f2ea9f55419cade82f50572e0a0453eec41a3ee504f27d96f9272cba227244373128435412c4167c24a6f1008a6d3d6c5b23d650471309aa9410c4ca6ae4fab1019fc50eacb9a0ea447f100847d19fc4127c5440b102867d19dc40a19d44871008485149c406149451f101851d14ac40614a48472088845212c82221248432088841213c8222134a6328c8a6110fc3fe10f49a32e589a1297ca322974a5728c8a550eccb9a0ec43a32e683a10ebcb9a0eb49af2e589ad26acb9626a499f2e5899d269cb96269443b0ff84393e6cfaa3e64f733ea8f713f0d0463f04edf4118edd3a2d0923a2502b42b90293ecd0ae3ec4f0342b8f0140fd0ae41b4feb4238fe93cfd08e3cf4ea74238ea53f1d0a23f15027428909d3dad0a23da4fdf42d8fdd3f9d0b63f94f6742d8f653e9d0c6409427b43182793e2d0c63e24e773e98e7540ecfa642250373e990653efcfa63ef4eab4108ea93a5d0423a54e8f4108e8d3e8d0863e84be342a8be1224d0aa2244e6342a8e6140cd0aa41f4f9f42a8f9d2f8d04a2f8502f4158be140ad04e2f84b2f40f8b2d409d0362cb4fdf40e8b2d2a9d02a2a94fcb40c8aa53f1d0262a94fc340b8aa524ecfde24e48933f088913aacfc62244e773f2889109eceaa09e401b39d8019122c40212247430bf83a72e683a50a2c6ea369828a1d0869d29ccafa2e38a717cfc9f67cf59772ea9975817c3f6817600b01ba0092f6c4062f65fcb1049fc97dcc4167dc489b10488997d6c4167d65f372e99f357cac41a7ca5f271059f2511ac40e11a4467103846521bc82e21b487b20b887936cca4636c417310581710a4ca4a0a4445f103845d118c40e118445b103845912ac41212a44af10484ad152c4161524bc72e78bc52f0cb9e2f04bbf2e78bbd2eecb9e2ee44a710484a5128c412128449f104849d2a0ca3e2a04a7728f8a7529fca3e29f494b20d894921cc82e21c487720b8875270cba22704bcb2e78bc922ac83222a455b1058559153c41615345571058555154c41615449c72e889c526fcba226f49cf2e889cd394cba63944e5b2e98e591a8c41a1a846a710686a51a7c41a1a74697))) (q (q (ReplayFast.packedGroup 6 0x3afa2ce61e8a0a6218b7e0e48af20cd80de62487d661958932c08e266b88aca86e578b0de869d522c362862a20e0e898a2619980e06e9f3635998914f8c2f60bc9675440c7ee2074a1707a83c921ccb8a285486f8c688721d6876e5e291024f895264078ee22dd82ba21b948a1f883660e5486f21c875a1d9876e5e2a31a44093e237182ba37695264078f722b897ae21b8b8a70e486f8c688721d6876e5e291024f895267d2909a3718ae28788caa8ae82ba871901e3dc97ae529a18621b94a220f9c31871d5264078f720ae8dc652797ae52d5c3b2f189d285b94a25f3a0c2529a1d252a53e352b94961f183663869b2a4f851035e2876e70e91024f8d3f68c194ed440dc3a8c6978a21c876e1d9875a2b88dc60ae95264079f4a3dc909a871a3063899f364f891064409ae28788ab637d8caa2f08bca3768b8a1f886da861886e35c9f821078c75871d78a21ca31a0ae8b76371876e549901e3b8a2ba1d98dda87187c21fb9c0a512a25a2ca839570ee31a0d8978a21ca2ba1db87661d6a1868c79c3a3899f366b88d2a3548d562ad8bca274a0e252594c2537945e0bf8886202a2c18c7cae22ba94c170ee2728618b9a52794ee53282fe28c8ae23718b760ae952683a900a408888622f94e627f8dda70e631b5e288721db875a4f193b228c8ae23718dee86197ce4ee93be2db883e295900a7d2909a3848caa8c6939e2e682fe40888864f089fe3638d524f3631b8c193cd8c5c2f60bc95058c4cdee574630f370a1c58c2c1ea0f363078ba8bc28c0cab62aea02d8bfc3628becaf20bca0b18bdc2f20d8a0b18bacb422cf9a4385c9ae168fcdc26f4578b21c978a0a9a2ba1d98ac637088715e2c8721d9875a5e295ca68f8b3a2cf8b423768dc286195ee6908882221960627fa2f5690c2f637ba18657b97ce57e8af28ba92d228a8bca2ac8ab68bd96062e589d624c9a423f18ffa585899e34a8e518bae1865f395fa8ba960627f8bca2aca2f726f8d5258562eb57b80ee27889328ba8ffa26881aa06e83ca54662eb2bca2e968fe18657b97ce57e8af22f18bc2817a0c22748aba4b4960603b888624c9a3e2688ffa8bacebe84a5a3f06a81ba0f395195e2c8720ac8dc68ae87662b1cdda6f448731db87661d68ac628c8ae286197ce21c95a656693ae5688b6e20f8dee0bd8dda36f8a564029f4a4268e1232a95b621b9a3e408888622f978a56a48732b1a2ba1d988720aa8dda8ba48732b18b765f3a1862b8876e1d9875a51a947237b947620f8dda36f8a567d2909a3848caa5219d0a21bc8727ed886e00780821418be631884ae8bccd5636057cf2e297cd8bbcdee83b62eb36f9bd18b9cb028b8ca222f2613f2e5888684f62df24c8fdd83acae283a8a5d8b4cb760bda0b52b1cac63af87668b498661d698561db947e0bd8af256ba18661ea2ce4d2a05e28a8b6a2f28aba7c4968a0d8a12a037826e06a83a23ba8ed20e487c22074ac73bb87668b498661d698561db947e56b98a23899f366b88d562b1980e5a2880a8b5c36283662d31d9876e51f875a615a2d63b5a2d18b5cebe861987a8b3934a8178a2a2cfa2d58b6cab66b862d31d995ae8b4a2da2da8b7e5f398858b6c3660e462d72f28ab66b898a18b4c7661f595ad285ca162f162cf2bc80ee84a62b70bfa2b53e6cf9a3f2603b0aca0398b2c94a2d962c73bd8f818b0c1ca894e2520ec62bf3729c2d25acb6e20f89698aec76e1d982dd8adc8022c462b32dc9b1d7e8c2fe7e887416c8db221b562af2cf9ae18aaccce289891d8a9cdc236f989d8a8c56215f857a78e629f15b857279b629b02490a731b846922dca3222d900a4079f4a4088e8242683322318e112a2c2f27e8a0d9298c0967ff48b728c8a8a298a29a0cc8eb63a0902242988b58a6c8ba23590224258e118a5cae22bc94e9242cb6e29748f324288f22b562933258c922b5628f2bc8aea531628b15f9e958a1c6664d6627f319a27d8a0cf86407627f16b846989ec2f60cb627737b98d189ccdee527626337b98d5896c7de3708ae22dc8a5e40790123dc90ba1b6857e39361ff40490ba3935b5706d9b5580ecb7280e61d320fa1d9830c9fe2f1433b1688339818c52e1ee5fbb14f8c1d6c8d01a3db57cf2848bc55ebc7ca6c8578b27f9ef5510dfba3d254330d98b821f5839150bd78a50b97fa0f9944250c97be2bc94425f3965d50cd4422bc83e659782f20d883f682c97ae5ff965e4c782f287f8eb67dda20e86294315f3c3620bca26150cd79a88997cd50bd78a89683f60f9a0624f583624a1a0c250b944a8298e0250c9ae23978b3e34a8d5635496f650a943e50d81b62018886277a1d1830cb7636f944a37b8ae20bf8b9a28ca2723ba8eee7d290263f18a56220883a89d94362c08a1e830891589dc882221883e50f943a27f8d5237962730bfa20e862942a8899431818e25a0f9a0625e2432b7f78329818e0627d182aa599a096829901e89b964d818c2aa2dd9f4681896490bacede3e542df) (ReplayFast.packedGroup 6 0x102c9aa269888624c840911dc9da277840b62282a361f829b2be9401070d85a0bd8af228f832e8b3829661f82922bea0fa36a869904ccd5262941231d980aa16e875a616880a1ff968e629986a0dd8e26048881a1ed87ba7cd9ae22b48df60f4869e05a80363548211048c7661d6985a202a3325a340ab1d68766616920a480812207080a902cc3de83940ab02a81221d9876e520875a61682f637b8af2481920a48084b2099a0e672b99ba66f968e04c873a71c8f8213784ee13a8ef63f09c5673e9a820eb80b20188c3210e8c7e23181ca39d8f1104cc5d61749d026d183ae26d8ef26258ffe8d389328d140ab11d81221d68766616920a480a0e65a3880a04c87661db94821d6985a0bd8dee2bc80aa0cb8eb67dd8f760eb85d21ce40ab1d9876e520875a6168af237b813211d886e56c99be66e9cf608885ba0bd920a48084b20d8829a0a887423bb8ebe3df8fc60cd873a1cc888202a88c203785d616f987e03f826e7409c8e2be89263a1815a7c98cf632f8eca1dd8d96102447704c85ba1d9876e520875a61682f637b8af20f795b25a38b9a20283621d08eee3af8f7e0cd873a16f85d209299966dd9ba63f181620ce88c2890987d071cafa2494133048875a1d9985a482920204c81c320287fe5a3986a0f7a2827c4a05624a41331d9876e520875a6168dee2bc84b208882f648191fe6869e7e72b9a1e0f7825e09295b25a39ade6df836207181c27e887420a8829a3bb8e623f18e8623080fd048c7661db94821d6985a0bd8dee2bc920647f805a04883de56c968e2e6880a0d89fa21d0829a3bb8ebe3df83361ce847611e81326868fc6092808e0999b7e79e9e7e07281c2233a20504cc7661db94821d6985a0bd8dee04883de5a3880a56c83621d08eee3df873a16e85d616f85d204c48b31548cf633a8d8904cc02209281826eaa1326dd4123048805a00885ba1d9876e520875a61682f637b8af221b8a4e12c81860228182023988a5ec9a4609b81aa6ce813261f9b4a275989607b88b25a399c66a199c220288c270848b30bd8dee2bc88ce22ca12a653994a80d5b4b716857e1589d0e0ce9c956ceda7a72d9c4a72c88ce312884a87a8439691c182023808a0488022007824e28997b216e987e6ce850612b8c9e6d38bfa1549a466d49a7a2359cb1691da462359b496d4c5c61789ca16d3db4e72e85e27455b3b13b8d7a35d9cc271f9b3a15f9b5171fc5e21749c7d730db3e71a8606730634f28698898d2c0860238a758d1c9d22688886289987d839e2fa839892b8be83ce0f2831624a63331ff98a6816986989fd6fe39741d707581e20154113048811201560b7022a27d2b1c80a6eb486f2b1886e1d9a332627875a6168b7236f82f682d95b18d0c15a084633f351a33b5bfa1ed357dae23578e598cdc43a32c90363c463331d98ac621b876e520632f0f7881d8caccce36363272d689918c8c3761ed631b0dd83c98c3caba2b389218aac8a607989c1750c57e750413304ca2a98bec36e0c383c58b1e1ea21160ab0dba0a9787de1e1589e4d8aec8020bfa2b60da8f823bd83b18a0c30e7c44ac72b1886e1db93ca2b1886e1d69612371948a0bd95cd896d5268a0a2b5811cdc654982ba1f186666c8547f32c80fe43ece8e4184ac743e87661dba2ba21b881a51f82ba3718ac568fc65e30fa0463d3547f37694ea0a99a3d43ec86e1db90fa53a87668ae87e251f61cb01d8195871c932269547f0a98dda3709c2943ee2ba1d9a1cd21be2ba1db87661d6886e20683e651f90fa8718dda896a1ca4fd625b0a9a30d871c3628968dda8b182fe871a1ba370a2de52b87e27cd9eb62028d5651762df0d8a1b58b1c3628bfa1b6525625b0d8a25a8be949d896e25a37087e237694ee8acc2ba70a625b0bf8362871caf282c50fb51f875a1db886e0f990fa5488dc287182fe4f3948a58561bb8ada2c686250fb51f875a1d9876e8ae886e20683e63768dc287190fa4e7a1ba54650fb370a25a8ac90fa70b62b3200880a4eda2264ea50fb43e90fe7ad86c61f28e461f79da24ed9eee8ac93a5896c2fe370948a45991628969c2e7ad86c61f28e461f79da25789eee55aa2b31118e267cd8ce65bf9ae1896c80220295e2889958d871d5ca4eca1bb8c5948b0aca2b151fc75a1d9876e21b83f60f9947e56693ae540a3164af95ae28c98865225c3b14b87ad621caf237b95b62e68d5235595aa55da20e3bb8ebe3f18336220888603795a22c0a1b9522d5ae28c8b9a56d8e5e7cd8e5a2ad8aca5678e16812987a862836a56995aa3ba8b728b7547f1d687661db886e0fd83e6522947e51a93de4a38a322b88dee6219485624c2fe862a20e0e8946e51381ba7cd8d6651e58870bf9886862a20e51ba22651358872e68eee3bc8fc63a9888261e947a06e888651c8a0a2c0a1ba51d80de276823561ec9fe35489be615cb5a396548b1d6876621b83e64f8a066628876621b875a0f993e281998565a283f64d2948a3ba8ed20d88eee)) (q (ReplayFast.packedGroup 6 0x45ca2d249a45c3105841210685c27889db21739e01624c02a01181913b1cec613484c61369a953b1cec613584be6ac4ec73b19a9d621d88678d9d8e1589e69621d886159857a7525887759856e784587733da23d614cd5228b8d91612c2861a9567709a881d51dc4be1319d5951ac04a00b81a1500c03a00f96fd4f8d3e25009d9e1609d81500c57a15f9ead4f8dd5e7a08586797532b3198461481c3da0f151ff18584a1422c9ea2ee445f31b845d3f9c86e1dc4fd300687713f0ccf63c14faf2b890893dcd01e3dc86d93e1dd5276a856a75b4ecb33d854d3b1c4ca7484e771ff847271c4c933248e76795856275e4e7715a85727554cbf01082e5324de26780857e74e45c332485c21799db9324de5216f9dcd31fc1668d281912c7dfea0b94b172b8a09d231cdc683a48c3319845d19fc0860b9439b2df83950e1cc9e19f42a30e18b160e6401b0a88019229c8a622fce5a3978dfe80a48a734fa33d224cb1e3f1486b023885f05681951d0c16206547334188cb11a4c0922a0447b024809a29d444321a9fe9102cbf600a8c160b58dd67fc43bb12b8dfe3278e510dfc7e60e4432f1ed837e15442a321b82a27d583f60f98b862bd876e1d9832e0a58a7620e83ba4b995024f78af227496f681289fe59f968210296850eec86e2e18af604c876e1d9875a110835e0da836256783ba56d44770598195110c75a1d9876e21b82a20fd8b862bd832e0a58a7620e84767d589d21108eea3f986924afa04a27f934211e93451a4ceee3af8eea3f982fe37b89d25bd86922ba83b682089fe51e43b73bc8ffe3bb8b9a0ed469327495a281289fe61c987611ecb7e40044777d589d22bd8b8651a959a4cd8af25bda04a27f984a6139852102c0ee2df8fd10cbc86e0a883f60f9876e1d9875a0cb43bb38980e21ed43b706e88863f18b1e268432f7d58af62e183b6102832e521928e4eba04a0d894760ee98910cbc2fe2bc832e3ad9f7686284422c8836256d92be56798867cd444386282fe5c083a211081ba4d4933a8899329110c9fe62698628899809102cdee54093de5bda04a27f82f62bc967e5a096860cb8b7e2e588863ad8eba4088ed22c883890eeceea2dfa1810edc9d251a96764cd8af24f896f627f832e61298523af888606e90910a8d0b621b40e32bd8b860388da67c080e509dcc5e37540977fa80967fc41332068bc104ac69a36b8daa6b841231ed811b0dd83f9039cdd631a8a75038dff27fa8286025c0960b540b72cf8b421ee401b02d8eba3b48766006981221b98a6482920235580aa7cd829661aa0f656c40b71d9886e480920a00698121db94821d6985a0bd8af20cb829662980ab3558e5e3968ab637f8b3e29d9ff231aa029006c76602a934e1db94821d6985a0bd8dee2bc812204c99ba66f801a61f80ee84a9a823ad84ea140902272b9c7273e888617585d222f98967409b4626d9cf5006c132048876602a934e1db94821d6985a37b8af2482920221b801a02d892a6d1812a6a0822672b40b704c876621b876e520875a6168af237b80aa048801a8be920a48080b66a084ea04a811a72b9c7201585be05a9c8d02dc8ae048813266f99ba1d980aa4d3876e520875a61682f637b8af212c80e602d873a71c8f8213784ee3f09c5673e8c7e30ca33502dc7661db948202a934e03880e604c886e1d6985a2bc8dee048801a8be8afa22b99be66e85ba0bd9206293847a02d894e50088520a582d673c832e00780222108eb60848fae408899622440b711b80de4d3815a0659cae0228232175850673d8d76740401b2be88ae66f99ba4d385ba0bd920647f968e06da20e6d18eee0858ebe3df8fc6265832e0cd873a1cc80b60a58276039847a5008e760068152082801e065413302a876e0fe881a048876602a934e16e875a616876e520886e28f8baa04c801e0a8987e2be885e04a83b618f97b21108cce141a30e32984ad0edc75a1d9876e21b80aa048881a04c9482616934e0a8987e2be83b622589f685043b7008801e4d385ba625821206f9b7d0a8c2f637b80ee8b38eb63b08f763a9873a0a880766b742a318f85d25ec82020639889080c9e208d41334d3948261682f637b8132274820227d987e03ba2ce3ad8ec23dd8ea61ce82421748235080c9d24d385ba37b94826258202056821202e82a261f8a0e06542a32e582f637b8af222180ee8b3996e80d42034d381be52082f648292027c69b7e6e282d608083d20c580560589b7617285be102873a3e19005080d5b20dd81fb1f5986904cd34e482920204c9f1a0b581fa62581be11d9ba507edf1a07083d241b8b5e22989c1070cace0c589c2251805504cd34e16e948261682f637b8af248292020ee83b60a881fa080813201581c20a482960cb8eb63dd873a8ca987e04f80ee6b785d66c541c361682f637b8af228f86621cc8f823b183368b381c2037987e7cd86922be889683e8e0632489250a8c15a625934e520821200d80ba0b584766c480ee0a88195) (ReplayFast.packedGroup 6 0x31885b58eccdc28ec63db2bda34a84363d73188c4e24563d3380814d2f4cd5227fa0c22f48bb9785cb9a78563cf3808e51785c93206e89da78583a22a5a3cb3f78ee98f1c932458637337f8e513a1e3723a163c33ff90158efc9323fc8fa62a59ad58c3cd528c363bb03d833586fcbe686f63b72fc8c1237561433008c12381a1418eccdbe6284a632f98a618ebc01e06663ab86e98cd8e9c0ba082541f50780f24a863a30859b3d864c09a864639f1909a492cbcfc62cb639b1bfa39702484658e4c15a082638f2ab9fe98e2c2861a8638712784a20348ca5843caf680fa10e681638323f90ae21d49bb2bc82f20cc489f22789b98dfccea15561d78758bc17eac8fa7ea637b0a186e61a763770a187b58dcc76211f4e333688e31301cbea3018dd58dbc0ba04e636b2fa8c0637463670bca1f18d8ce02397635f2ab8b658d6cda685a63573178c622a060372e6a0358d4cae22ba99198d3e1ba5d66347037826d8cfcc6611a41e7079826d8cdc16206663334048b2d8cac53a1ee631f31b84658c3ca0627163073178dd17c7df1e78b62bf278a29f2219e158a6c52e189508f190908d8a0c64206d908d209c16a18c47332098731890ccaa5be62132019cf587dc48e87d620f0ac8dc62424d173458c1d881cc56614d852360453318c853218b61f73568631878cd0a258605727da055875cab6854618335b904585acc6e3755efb1eb873e1895ef3143878d7a5d0ae0d65e2700780220825e1724c81ba0e8a14a2685c377be9c362949ef11e0ccba331a0291dfdd6a7809e151dec77a7919ea21e09ead1dec77e78e877a789477f1e1877e7a5614320c8a422b5613305e818201561132bf82c2844612b27596093e1cf8684a857e1589e4984ade8e15c9e193dccf7224260fb2fa8bfa33442930c0829183cc30a0365d4b7989e662559e6d74bc12e74b9d4983ac9262468c567ff60db02e8076050516328c8b6e3f7500f458916601548df2ba8b7a20f8dbe042d00e237410704180020426057356a1a980dc36a87541170c281160d6600f3808df61a75fa30c683cd79fca022ef8ab22ae89c279ecb5e0f05a871319a85522cdca5225b2b0da9b29795cb7e0e45e2f2bc9709788cade83c5e132bca1e1780c5628a75dc70bfa20d3aac7ee8184a3b2bca12909eca3a09e48272098ea947fcc9e47f508b2e29089481c306481594f058994d76ecaf28c75db30f7a30976acae685a504f2e9904d10dc3fe10d5d570c19d55681caf66815d7b0f9a30575bc7168a65d670fc90b5755c3da7c44d0737f8df680a9f8239649bb28f8d0505bcb6605b89b9754cdc236f91f974bcc022fc9a0a3345ac32bd8b867fa5a9720b8c122fc8afe29d9fea0b38dd5682ca266a550473b19a0a4119d2e1339ac1752c82e20c8b0a2485bc765b85b504dcb0a20b883233381356b9de626e385c678b5a9720b883204b8b0a2465a3b2819a2b20d88328885a0b3b19ae675984ba77149476f186be6ee41db07689462705a072e18a7541fcae641f59e706f92e1677d9de5e581b64c659df07281ba4c2598705a8cf66a559836609a0668a85fa66159db67799e6682857a67659e715999e5677da16677856e681596b65a9a15689ca0e05259f368e99f215e858668959f3677858267c5a830238c628034d4f3538d4230759631d598d50cec1620ce504302b9a81100c4024104f0b3c29961679c5626795d3b00a81a168eda3a685857e679532b0229329745c1621525d0f316808a1185d0332684a173dc36a83659ef31684fe01f8461655c4f2655597f3a38f0d65ad96a13399e53c2cf0a65f84ce67b4f0b1348f0973ccc9e12a5a232438141658d9de65884d66885cc332684a914cc5328845ca30d9a071655cc9a03084a9149ccde1494f0b136995519dc6763c2843d67ecc9e12859d7032849d656d95a67e996212e99dd656d95a12d84c2655595b65684ce6755c8f3368d0d67fd9e668584b667f5a0303084a5666c0c21275983660999958ccc9a12944bf12f963267584d2680563313184b667b44bf6779a2212f99f9588d6325885c7f0729779716c0a203f5c2358f880a5d456332e88baa06f81b658c5bab1778605612c41a12384926128c120155b770299b51683c5f20558525122c0a6122599b68385c666659f702e821131ecc7a32c59832e88baa16e85ca17585e267d9982032815a087460702b86066d4cc8a121571705a9f25588cba22ea962206e971540dccb240d8f296d3cc9e7f2472f0aea2bd1cac72e2a887296d2c16a18485516cec0627bf5b1703580ca2705b137e58d0d6a1c0ae6a15a9718685516a1cc826a0c5d21949fd61214bcf2f38bd63435a473ef8e91285c3de2855a1f2b49ae1352cda61a7485f01d824621748a335288a226f5a1b2e3893e27b8d1a671c86226459c3276a1f525acade25a43bb03283b966fc31a0f783cd66ecdee32b8e11665cafe04782ca0d6596f0588559020c082315890621d594f164808a068594b4859126)))) (q (q (q (ReplayFast.packedGroup 6 0xfa812e844a13204582ce2888b8203387e21f5900261a40cf0fa812e0628a22844818205e80ce84c81160a582ce1d781e60c2876e27e836224983963b39f763dd8ff211b838a2a383ea04b818a844a132079830a288983a38d983160ec3ea04ba112060a561400c7ee2a14e3760e893226881aa65c492761698ba2e089261f8a15d2a1c3ea207446f0bf880a0eca4ea71f438b0fa812e844a13227e818205e80ce0c283ea1d781160b38a22062838a62e988a86e9102639438b0d8812e0fa81e61d781160a58a222df838a3b38ed63b69f763dd90263fa892637b82fe86297020e881aa83c846e1cd86622a198ee60e87ee70e4a870fa8a221d7812e079892637b8b0a24c9002258883a2488caa38f8e11249c12e2c298c6400883a1ce430b27e812e0faa11284c81e62c281160b3818205e80ce0c2876e956875e0a58a2206289d209b892624681aa07580ca20e866a2168a865d3971a5cc95460bf880a0d88b821f89aa60ec4a8732a8b9a656889e37a9ac657398c661698ba0d88b821f8893237083963b38ed63b690263fa8e122598a8638d8fa56b1dac6954959260487ee1f88dc277b9b0e1309e756b1c2fe202a4ea3e08ef60ec8362341961927ec12e0faa11284c8b0a04582ce060817a033876e956875e2888a3e062a56695789fa274826e24680ca19a96a25a3967258e84723709dca74c84ce6b149fb04b81162c28a2665c891a032866a5a8968e59c963a370847277f41e727e81e5959c3ea958c1d665c615f8578395957cbaa077a38683c4f0b8e184a23268f09956dfee1198c5a248655705a8559954d82286e9811953c3768549f362b499860f45a4730b88d60419a4621165472b8989d77ddd7a0b04ca731684650b0c75e329a54e5ec985a755986a480920a0f683060f18b622d099760069732629a47a4698d1e604a5461ff9dc277d864238f934e77e81de0b08dd9953c55e0f69d56952c7fa2076547616981211c9731950c01a5cc653f05a8549329c75e0068ca594eca4a28f82e5329c0ca0e183da75583062ea84aa1278c9a76c82063638d820f1881e2d58ca62c28a2e34887f994dc3060f683cd7a5cafe0b29e950b0cafe0f69d560c199961d780560db82c20a49ff2369869994cc36a0bf88020ec63971c5a39594bc35204e652b54982ba949d01e3b882a1948c0ba04fa51f0088211885c16e885651b36f8e11209c54e2098555945ccfa15565132bf80e72e380e629e650f11c860d942c03212965071c0a31d940c58e1bc845993fc0ae174848593ecca687764f733e854d93cc2a642164ef0a082d5378ca3e2918de193acdee3b95e7f5918e021568cfa39443e307b9e7e0f88b3a2d089c2939cace0f064e3362a4df3138cd1936cb220ec64d7314a1be33464d32358845147c1561474cff33f85512a2c2aa2a25e7f0f89e7d66ecaea66e60db091a0d9045cb0a04548b72bb88b531fca3e31f440b0138409612c28661243b727783b5070c30e07064cf0bda0b123acade23a61ef380a1ed932c3f620764c74698d560538e223628d1a5bf617f85f8e5d930c1ba6e464bf0e1850592ecd1a36464b74bf80ee5d8642f429a42e11a64ab2928a461a75be792a9be588bccc232d8c1d290ca4288b64b33808a7a2188aba919a02988dcd5288d64af7b99e4215a9e75377cbf23048ddd245ccce245623724fa235219c86629d623b24fa23992ac49a18c64a73ec905d332c36a33249e724f89e686a4ba32e888a2813cc1e38ba04d928e076341649f24c8a9f06e8a9d887ce02887649b32a9e11888c93e27ba221925ccc22454ccb06d8cc9924ca06888648f0998d91922ccb624760078019f81297c2aa297648700a804e0b564831f39e5591fdff22a08afa7ed647b3419ae191dc06230f843991cc0920b9646f40e8f2991ac092116646710684121d464631309b75917d4060729419916d5b60ac9615915c41a10587ad914cba224f9a1a2288e2e2d9a2aa19e48e322189d6238644f03284a9912e1120154ee70bf880a3b960773188c5e7fa5f0f0bf880a5c084727c356ef0cc96ee81d644702182d9910c6f61be9ff190fe0f67f09f05673d9ce2cb643b0a6870629c417333a817190dc2f27c883a18fee01a1e3473b2898919142c36a0bf9f763dd8f8a0ec873a1e381aa11b850a18a47f31fca3f98d1c33606aa34590ccdce90bc8622a04bbf2e28a122ef642b56f89d657164270328209908c7f270e63c320fa3c207f641f8d28195906cbd235489fe2ce8b3e26fa4172b28e5107fc9d607f5a570729bad288ca2269564133768b5a2cfa1b22188c5e264640f0bc9489366ca763669ff1902ca2636461c306e89328708391901c2a66f4640328a8bc9858e16279563fb14b80b58f0e3c28fe63ff20fa3fb2b88b6e29563f73548d5660e63f3164a3358fbc89627ea0e9516c1b606e94598f7c9fe7d548777eda3de21d63eb33f8949845c9e224ca1158f9cabe39463e33708dbe603603f2bda03d033c83203363df) (ReplayFast.packedGroup 6 0x3cc4c37157a082711808a7218582722870e7298c36835864a4189c6583ccc5a7f95c6712c84de13e9c667268c822358cb1835c05e157a082711808a7218582722870e7298c360af88d613e9c990d0c24686b40bf02f834204e60cf04fa0cb00c8191820c57e15c9c857ffc55e31b9fe57ecc55e067470f1c390a527ccb0227ca24686a5fa387a84351a4c09a1a45f237df8b624205ef307a9fa1780c88627789a977fc9328785d3318f8241296c2aa29641ff3fc81fd74bc3f642d5c7f8d2a0e570ec3762d94a5f2dd8a5d6f7c2a683282a16aacd66615d85685f59c31708e9a6705a5701d813e66fc032065587b0f990b5606e0d684b579b2ba8dbe87457970d889da87057931708ecd5e3ccca590da6a50c554f07aa31914ac2f214a542b8069ac54e5daaa3b5539325e88694e2cc6e8e5537f30ba4d129bc7627e99f7a2f58a6d26bc36206ea435214cb8e2148991224cef23ff8eee2e68886072889226b5357190a50d00ec03a01182114c2cdc24c2534b59f883e5a2532f2008aea06e836a0ed83b14c2cdbe5a240071e180054bfcdbe2b14cef104841618a49b31e185e61c89819252ccee26c89492efd79e4bc942a0fc8bbd4bcd79e4b4c3222ef942e2e192d25bd978d4b4c3222ef942e7d583f64c280ee55383e659083622bca43627f99dd2efd7ce42d979a5e4a1865e3883e2ef942a2b997a236fa3fe40290163fc8fda4bc8b3e4b48bca2ad8e5234a8d5207f97954b4c9fe4b452f342d979a5e4a1865e3883e2ef942a2b98bc683092d328a97964c280ee2384bbf2c18bc22c18b865e68dbe2b88bbe5e4900286189d227f978e87497953d7cf5e8a89e027814f5f7569d9215a9d3d19dc1ee66f452b03a8ae67c89cf5004c05619ea329002cba63808ad62d49ae1001c00a3cd852a001801219d400b7e48f5e00250e7018848a1779efd34cc5d634c4fcb2218af23f28e8227e4ac74b4934a43993963708dda8548aca59193563899392469987a75e932e4e282164bc81ca2b152d343987ea20790e64e483e64b492f20d89396591a1524d58dea21b92fe7c3a2264cb53671f99e55439d0e64e552a367ea37212850e769590e61fd93924a88b3e4d992d21f59d7a4bc9fc64d58802469932e1d98e5a4bf99fa11c9dd54a8d39275e92f269590e61fd936622092a20bc87664bf87564d592d22008dee86287d63bb9e5e3af8f7e8338a394c7cdee7c350eb221a2c1439d2d24e4939675e92f24d98e1a4c790ea4399bde2c192a24df8a12931932e6fbc806884a01a6ea5bdf4e4a04a4dfd31e4df93664e4939675e92f20da87d26959e563b39f7686287564d55a576f7934a4d99bee4bc8dda37093968d8a3d2354932e4e282162019a55706dfc62cf88816f7dbde4bc9bef4e49d7a4e55bdf4d5936686e93496eac3661f39ef16b1ce1a1f49ef16afce1a1f583661e25a0b2e68ffa4018fc63bea4d965fcd1a307502f208902d65cdfb229b54c38d58a827fc898a2bea179507c6123269fc94dcd41e92d80f603a9371507d41e530487b315887960ec9562338845400cb062f24f3b2ae874a1b349071ae86c271846cf1a084aa0348ad510fdf9610f46cb0d89f0d1b1c90628846b76ea8439050c03200881411acdcaa12d9c6d1abc6b21b18f3a1b286ae70546b31ad86b276686c275c46b31ac86ce75f46b76f79be21ad9bed3cec6c670386be70a46c71b486c61ae9e993a5c032008813938dce3601a80727064e376f8806e76149130d589120524c4731186d201a8439079c06607980fd073c1562f681ce3a58f392a3c86a2178919298cb620f443af07282fe0eb4a233158cd127ecaee820490b02ea3410f0c36e0f048830fc9f69170cff27dd836292743e328083e10e5d36a8a1934d066c04a00b81990e2cc52375411700d804208440cf0fa91021db9d2e1da838a03383ea06081160cf82e60a083968b985c25a382c20f045c31da83960fa818a03381828b9875e6168dee951985a0bf989e28c812e2c2a3ee6258b96289997283a81aa220821a27e43970fa876e0e29d2e060a0e60faa2e61d780ce062839662e95fe5b498e6896992d0e5c3ea1da80ce0e2876e74b81160628a221d783ea8b9829617096e2633961263d836a8ad8b7e1f183963b78f81170c3ea8b98b0a04b818a06082e600d85c20a5a3ee05e8dc62b8890a2079f4a7f4859a4268ec62988e121898d56898411704b8b0a045835a0c0a131298c21e65c4a232c283ea1da876e8b8977e5dc95465cc975a2db82ba54987c60d99abd27ed85a94c9869170c4aa29885c1249c2820e0473b372a2b1170c68212a8c9a248438b03383ea04b818a2c28bf600a804e7ff876a0e282e60d6438b04b8b0a2b38739033c3ea65c81aa0338a221da875e48092120e2919a755830676c846f48b91da19985c10e2c416106a2ba48b87ee1eb40cf68280cd0c2d232485920a86e919d079d97e10d40cf04b83ea844a1321d781160b38a2227e80ce57395b286e900257940cf)) (q (ReplayFast.packedGroup 6 0x6948eb74388e67189cc612d84ce72099566a448e73148dd2237cbfe33448c786190b60cb8a6a3838cae38297da5f89d7a594836282894361daa0e25e9460f0ae860d1ccc512122832e29a955642d956a36fa1865f3955e55899ba824a3fd144c73214488c60fc93a5231c5121cc88de511451323187320cb8a6a144942e5119d7a0fd8b867d593d64a18bd25bd89d2284943e58799c250e4513231848a0cb8a6a0fc876a0f697c237b97b259885120d89f0e889979d237c3f255b48c71cc944a0fc98011ccc32e1228322231942e29a88de55b91ce5f091d22e08af237b87320f796620d89f0e5e7a22602a97d20a5a24d1ccc2f655b8b8247491ce0c8942e29a83fa4c8873203a970a5f48eba0d987d63b4a0de79582965fa80aa0a68bbe05287fe1909add237c32250b83f67d58b860cb848a29a8af22749d7a5bd89fe83488de8c594fa4ad955e5598cae23948df8348af275e88de4c3964a26b97b9237cdee2bc9d7a28e8eb63b09f763f688de4b896524be9659237c3627c3a18a4b4a2264c489ae5f248c70c8832e1228a6a5f195726008dee2bc83e60fd96664c983627c380ea26b97a223797f51a4c0ea837460f2dd88c5122c75e18386922ef848a23a48df35689fe8928d8a27c9f5683e8c4e50b97ce349448b1d5a3d232c96662378af21229f5628789fe25448eb8f494491a4c60e1d7832e29a85ba1a4944a75e9fc68d893d62cf8d5281796f608599de4a1814a587a39d1a4c69223a85ba183832e29a8af228089ba2cca0a63808e5e354931a5f299de37c4b332bc832e29a932603a81b690d836255c4a0375e97f60f98b3283049bb596a21e59948eb18387560fd9036237965a28096663418bc5237c3f68b990b61d5832e29a8fca36fa0a255780f655482b276a9af226e46931a4875618390360fda2e621c90b60cb8a6a23788e940dc78a1fea4c9237c3f642d87560cb8a6a2378fcb5ffa05e341cb3e7f148df0bca2e621c8dbe828955e03d8cae23789d655848df2218af25bb88de5ea48eb597930a59596522dc89d620f80f632b88e91a4c60e1d58cb21a481ca6794cb30f9878a952469326585ba1d7832e29a821632c8d067f18b3e1a492e203a86425bd814a692469329a86924c496f6201814a4c58e9b03d9a511a4caf203a89ae1a4955937cc0ea1a44d072bc832e29a932603a96661a497d532cc75659196660cb8a6a4c9864232c90b6122c2f21224cb32069b7a5ed87e255c478b0f99b2d183c75e1d5832e29a9802591860e5ec94465f493221f280ea55b8b820a9a2691a4c36a90d460f3809ae22d88e162cfa36234a96461d787560cb8a6a30d97b251197d25988af28f48d521f282f20da92f25fc880607283b23ba8eee3bc8f8e7d28ebe395878e1e29daa5fe860e32c845e1a4845932cdb627579b4e16f9d29183c6ba0cc84ba133860d30dc3de7df432f1d6832d2f8ca127d5432f1db832d2c6cb7e5e543af199a0890cbc32e0eb944a21b8af242d9f560f983f628789fe25496650cbc3ae006876621b9d7a42d881a0fd80e27d5832e4e993d62e087e228489fe50e943e5e592850cbcaf20cb95568bd96490cbcaf22c694fa86e955a7cd8e261eba22634f832d2c6e4ce0d783620d9a1fa5934a372ada049254d7e255c93265fd80ee26b487f0d8956d0ebd80247491ce00687661d6886e5f083ae1cc812a5f4887e1ff8bbe4698d560538b3e1e08d822ada4a121fc7ca199a0250ebc75a5f0876e511886e00691ce474980214496627cda2268548d2a3548bbe2ad8aca34197f2331880a0bd8dee2bc83ae3bb88923af97de28e885a8594733389a05a0dda54e20687b91c3cb963f246732879f55144d7c2598a1ba5f4448b5ff948a5ed440725e9fa90d0c08e21f42bf315a17909ec08a1c3870a0d0423b08e82be15a8576820855e72a9c4a1bc9fe631c9cb108ec2be15aa0821579a7608e9c4a1bca0f272e423b69d82be15aa08208e88d671286f209e9fd10d0c19e064897e01082e60b5829f2bf9fe908eda760af856a820823a7f89c4908ec2be820823a019856a712827b13d9a7908ec2be15aa08208e8c820a7423b0af856a820827a08e829f71284de71a427b12c827a30e82be7de829e41790623ec8e8e211894e12c82be15aa0827129c6a7ec84e20889c5a69e429f12c9bbd09ecc3a40d423b12c823a30d82be15aa08269e855e7129b3e01f834108ec4b230e82be337856a101851217a85ee08e9a7a32c905e3ec884625389567ec826272d423b30e88220299bbe416905e41887622f88e623ec8e8e1228a3660e937e212810203f82f619c8df22548ae60a7823a3a68ea63fc827a2698b1a1cc8aa56efcc3a32c5a770af856a15d9ca930dcc822358c3a40d84010afe15e85f9c9230ea082711855e1bc9fe213d84fa69d9c9a30d9c664179bbe022a0d501bc06e0af617f8209c46026855e31c846a1bca15f721858272260d73eca0d584bcb8e1a460d701988d6212937e293894e0b98042) (ReplayFast.packedGroup 6 0x2c29275306d64a4724b0b4678c122fc961e554926a3748dbe6eb4a430f685b20c18baa00b8052306804a3008bf200f92060f38b420d7876e1da875e084846685084aa290881e2c283561f08cd24119136470a09e46a45b3012803e16c50cf00b804a2538195371c76a4604b6b34aa36116ccf7a0848cb10e0c02e0128dc60b88c122fc838216c83f68b988728178a2a42d8b422da8bca3748aba43390da4639d7a49550db0fd90da0f19195436c9322e58a323839156386a0960d9a331383c82e38350cf20b9116444911e383c9d636f883e7bd45b300b926201281950e0cb9e1dd82e20e7836a16c83f653e926238390da0e08b6a433912a0bc836a59390de51a9155437c36a43750cf43f911645790cd436d0da43f9116447919243350db38590f60da90da44ad15a49290df1f5a071436c36a2e5893259391622db8eea44690de884a3d243650f744a925643d964f4598ac648f80ee4c94e0f20b9a066b08706383546b8af90d516cc02e42da1865f3804a3008bf251a819628a881e16c8d92443c86e33450df862910e48990dd592c75a485561f2018802477a3d2485556b11c863a76b556778c9e0e15e9d4553ec82e00b883200f8b022458a1e53e55630f583068c2555b24c89d6555cb7e85855532e39a9553ec13a24648532838d222144df32bc8df14e5da0675b9ac1245c82e20c8b022878915498c82e00b88360128b8a28489923488191269c1be269525f420831a298525b3fc9e01489c36a8d9520f0f79ef147cd39683d50f70da8b6e44690f5464cb72457c7d65e5511b0bc9e153f8cb7a28c883e2b7a0363f8900a2568e3e29550870d89fde7c14ddf2bf8a750b8d25e45782e220b802e0148dde44694fa42191f28ed82d637087e28bf9ac270a91923f9881a6cb50870b89086483a0a6498508720b908646fda061c19ac1421cdde44682f68199259156cb866a542e348982e2483915e2e087d61569192200925e42191be446508753e908546fd25e377c02e0128dc722083f22c18b8a9008195156c55a49742cf2bf82cd156dd7a49842e30b8875647c42e30b8925a1aaa3b620b9ac249742e30148c121aa86a2489802e3008bf200f8a4e3718dde0b8920e199886e46f84aa1199dd275f84b679642e3489805230486aa1a88a4e3778dc600b8c0a012875e44682e20ac9c1670b92621e1a3d21569bfd553cade82754fb20b82960aa9a06496545336f8fc9512c7ce0e454471e19c9d34ec7f60494d3734d8bd634e543f099819d345cd1e345470b024870a1164c2b30a88d601b493b13da505222c886222893950ed582561883e56354370b98fcf007a51d268c15a8eba341238c88620f89322388fce268540750d940603b971150dc0ea03c94514f5da8e38f9a914e9cd223624b576a884c274946cf0f78baa07a954e2859db24e98b560dc8aba2b486ce2fe8c9e155862d4e9c3de07a954e285862218c83727c550af0eda18942ad0aa42b81394dfcb5e26442cf0b38a7d4c9c9da67053233f889614c6c5de6ce5317021a0120b6531327f8bc94c3c3b63f18b2287c52f30d8979280c52e3408900a8ff52d306e89de22182f24ade17627e505b2de893227685c25e58fe241652870daa3ca94c51d30bfa251473cb8a22050a711e90a5418da1e417dffa93e410b2b7883e2758886042505b39189613f2c36241f4e0f014802e0b5a10d341e01a6af4bd3364a202363407b01ea1592efd5261f182ba6c84b337e584352a2c0664df4a6b8d88d4687b4a03330a4b926ac0ee22181be277823e81b89a926eddbe6de85ea78148c711c89b921fc47228047330d88ae62a245130bd9709122e2fa1a59dcd0cbcb821f8a4f1049c7326008732231812638291d212297c247385128898d063de966238397fa8288b321da9445049c7320cb8a6a12297c22ef812659882fe93a880a3e08ef64168fca21f83b1049c32e29a873212288c632b97de47491ce32a85122f493222898d8e67e9802816a0e620781261fe86f24114bd30cb8a6a1cc848a5f08bbe11c91ce1448642416a05a5f48bd21ff9dc1416c7326004f7b469814e2d8a1711cacf7a1ca503712899fa3288e5d3f2c1aa06d81ca4c897f2354a30e2728b5a90548c72318e0f1cc956d2ccd7d286e97b1231c73214488c660097fa47491ce2cc8d0702aa22620786f61fe4b331cc848a5f0832e1448b325e78a6a11c96622029c727409cf92ccc73223197fa60085128baa3022cca4422074cb30f383ca2b48b626b84bd312899d61278c0200789292ccc7326008512816a549290cafe2ea830694d9e9685081f5280c66626ec7fe773438301280520e08a41254c9f686a48c71cc848a5f0a2ee511876a23148eb0d8a0e1231cdee18397b11b2cdee1b24733144873223197ce86190b6122832e29a88ea5ef97da5f997fe37b9d7a59783620bf89522748a2a27f8ac68a797ed254d0b675e965e0d88bc62cf91a67c38bbd23ad7ce86190b636f819e28a8a6a23a9d1a364a36a))) (q (q (ReplayFast.packedGroup 6 0x5e4cc563149fe95c5cd1e36057130c687520f4875a383570b7a4881a0b356ef2f98b522cf80967fa803609f885a87756672b28e5d597d74e19997590bae0f60ba9abd0d6e08e0d6565b2bd8d99594cafe366564f8e28751592c5b63d78125587dada1329e6910fcc3e10f8d0d55ac61294f55530d4814923fc8fe848542b17886514e4d39213484ce65e539365484da67a532b173864d48ec4c648e44e31389a014b8cb528f952b701f84f694b526f1f98125492c2528db523f28f8a4a91c523b320a4fd48ac5d69184de31be8de1488c0a208980fd487c08694e40af02b85fe11f4aab2aaa35d47edfb64e29fe9378cc5e378420b00f804a08251ef10d8dc67b0442f37e842d479c37687e51df47991dd47acdbe8ff51e704da41a479484b23588493cecad23ce41cf17e81cd470d16693151ab0199a45464cae29464f4301c8f41462caf289e478b2de8789042cb6e0424a5b2b98a59444cc3a60e4d673129111310c56a3594a5f093939124ecae62974913140891101bcc4201b438b3678389167c07e24e41731678171460c5ae4ca417705da3e933fc17633f516768a8135456da3a04d51571849fca2fe9b49142c802142514320ba4b133bccee6f9453333b853144bcb968ef511f2e3a42d445cb868f6511301c884d441c36a33290ff20194290dfc3620df50e30c1999683950d752182aa56d500f01d816209881913d0cc4a8b18435071c08e6a0898a071a1e5383c61e6d34dc730f9efd359c5c60558525219cb8e219454b2ea8b662b083c50f2e53e15283720f248b730f9b3921cdbce73486ba717478b2769dfd156c61a5c5433354b847256642ef73f9cd272789b271e42e307ba3190b6cd6608198550b3e2fa1a59cc9087c5ba12888c504dc33249d82ee7cd8d2a5918c0215682da0b383620e782e2012803e485a22608784ae47781ca20297026d19b6a3bc83ea11c8ffe43c91ca7808135156c3320b682ce0d882ee15692768548ab645886aa49da15237a8e265919216469801a4779f0e472455b16c994a59192750cccc122fc8332375882e1e28dd10ccc91620b9ac20b682ce0bb82e200b8c1201483320fc875e156926e389a1d61da8b4275491fa0b9869e6f4a09a73587be1dba502241455b0b682ee0b382e20cc882e1568ae20fc836236fa0e2742883e1da91ce47b455b2b88362838876a47a433320b9ac20cc911244ba0a248f433320b9ac20cc855a4419189156c55a441a0a2445455b20b9ac244192490ccc82e6b09dba2758332156911e59383f628a9d11156c9d6874433375487ea36f89d6447964e0fd8a2a3909cdd0b3c82e45c82ce36d8dbe6b091650b3c55a455833245c915a20b802e30480520128bf200f82ce0fd88726b09d0a20f900d21ccdd2375878b1c19a050b3c33245682e2156915627588860b691720b390fe0bc90d606e92b5156c91645c42cf456802e014804a00f855a0b3900e1d7914a37b82fe0e0891645543832b88a322e588864b842cf20b8db63708dbe45082ce4594333441917104dc13649142ef0e092320e082e23048bf2245921e0bb83f674b887228a922a4888dd238342ef0b683820b890e2454910641692210b6c2da0e08dc648c9d7a48e42db1e2917246a912637182e22e5802e30480522fc918249a8dd20b68dbe0aaa0964078e820bb8f42485875648287e22069c290bbc2aa36fa0964078e822bc882e20c9b2e7c492162ae82ee37ba2ee22d833232aa166491518346a878a20b802e01491828ed91620b58a822ada2ae49d5183371878a460837620b8c0a3008bf21fa92763899ae21ed8ab63ee9191460cdc66cb83de1e2917246a912600b805200f90f21d5920a8ed82d646082a6370924604f80ee69c478b371878a47054fb389908151ac9d25e651c337191aa0f990b620787ea3f951ab3719d56371838248c91974818b42220502337b82f640851931b98a7d1c5dfea1c58a75463e3b60b58a81462cdbe49251832be916320b802e01482d68ed8a7d44bcdbe48f4dc74678dc64658f2f20b9ac26818c122fc8f2d371cdc6441cb8a8179261371d12e0b8918e37191062459189441cdbe8f049172c0882e00b883200f8915371c82e00b883200f8dc64628b02245e1862458a1e24683f60fc8139371c9d62218d2a24c8b7645882aa0ae8dc64415163846a242788515f0fda2e50eac3620ea43ef0fb8a2a400512b0bc836288a50cf1a787bd306c3f621c4b0b3b7a0f516ccdbe49a438316c838245c82e200b804a2c290ce494819243c91260d988361f5a07250c926a3b588523f58ebe49192fa8b38c19433d0ce2c2c38245c85b24498b0a467927658790f75909cf5437ced250c4b0b0d987d681c926a49d83de20b8c122fca2ea8c09fea3cb8a75290c50e55a45b316c83821dd9172290875e1da8309290c75e0fa921649da2ea6a58cb21da926a8119df516cc75e2c283da16c83062eaa1422b68a41436c3060f34b0b0e090ce49490f20b8804a00f820e46781ba) (ReplayFast.packedGroup 6 0x22a875200d9f292c4ce023878e262d48b3e2e98b0a5208e022c486626048806341a2112c4c7520069fca6809812625987e5cc88060728e992a8e3623548d2a8f4833e08782021f583662e08e1e2cf8aa24f7966a5a1968e81796f64b9967e06fa072780968a3fd965a3b497052a8c33e08782021f583668d88d52351a3d23808e1e3898b522cf8ba62c58aa24fe93f65bd8b0b2bd965a417964d2a8cb163708b820a98af2415a0de82c8ed62a88f6a4098e121b686d613586621d4875a129963a58d80d67d846930a98691269c50e6dc472b5c5a27d142c7fe11c87290cfcb3e220833e4828b62481968e480821e08087d63878e223898e16269a3d2355814e616a27e2ad8dea200979e376a2a67ad87fa3478d8288b878261f973266e850a42549a70cf8b3e2208b62481968e08782021f58b822d6981226982961d7985a2c4934e2c2a5323bb8f7e93aa5412c4c3666a98cc92c2c1aa072a30e62549a72cf8e1e5948b3e220833e2d89206080968e6048806376a2a61d7985a08787d63899eb61fe89a64d380ce006987e5cca4ea7f399b9269d68e5e398110cfcb3e2208b6248182020878e1e0cf82960ae96521d789a50cfc202087833e2cf88822d892062c2875e5a84b0b3708b3e2208b62481919a4678e1681196e25eb8afe3d88f8a1ec87fe2f496710cfc20286e875e2cf888208782021f58dc20cf8b0a2c498ce1b68b3e2208e262d892060c28e1e5948b221db974d2c2cb0a3db4b2312c8afe2cf88824848b522e9841e2f4a3860d290450cfcb3e22092123898b62481830a2c4833e6334b131f583662c5433f3878b522cf8ba62bf96525e4a02a0cfa291269e3aa5b8499f3b79e550e3c02284d42030878bc61f88b82389838e0a9a2fe2c4899e5ae922e080895338983de02ca2fa207801e84c87f9080ce260e3a2fe2e087e20a9899e2d6936a2698d5225498568d88e5e63781aa62a8aca03b918a8888ec26398ea608049a70e38b821f882a68bf899e38996ba26998aa4628eba3b482a1269e3d25eaa361267caf23898b3e75ea05e5bda41a4bb96aa5ac80ee2e589de221a0de0c98b222c98eb64088ff25a58b6a267438f1f88b823898b3e0e394b2269a05e5bda41a0d8929252894aa5e5954e5298be252b438f37087e22e08e262d88b3e48188825ae83620e38fae63d438f3898b624818b3e22096ba3878afe59482961d7838e62a4bd33888b3e2f4438f0d88e2648c922e3888b3e0e38ece7dd97026088bd3355979e89f420b20c8136456820a35489cd2f1ce262cf8bc651b888261a4bc7389821e2f1986661a8e1e3898b3e75e9f5674ba41a596967a2748a124ce98620a592f26174bc7389821e36f986a75ea0a259e4b1348c9d7a46149a752c9d7a4f9421f38989a6579821e26995b1087cb12269a1ba573875e0874b132d8821e48189a6547421f08793ca269c21e3898b3e22093b64eb9d7a4e7a1ba4eca36234aa3d281796f690693aa49e93ba4f09f4e78090063be8cc9214c3461ab448b1ffa052122431b1ff9709087c21e56c8b3e75e95025bda41a81795a256a92d24af421f0c88e1e3898b3e2149d7a5798dc21f2821e0c6869a57386665e98fe50c6dd7a48985ba5ec421f2149d7a0c88e1e3888e262d8a1be2f185ba26995460878c365c4831a4b59f2a0f480ea009a36e9559fca6ab421f55195e61a695ce199821d269cbc616e8e1e3758c223178c5231aa16a389885275e95e61f28e1612c8d9236089d234a8d5258297aa1a695ce0bd866637b87fe2c49ea281f9e9e75d9e523e08b2601c857e82f8e7e2694bc73878dd63178c522149d7a8bc9591214ce1e3898bc654795e60bca1ba57397b65bba1be3758c5238995e60da917245b8e1e2d6a3d28d8959234a8d52201960a07283b23ba8ef23e38ffe6b1956e2f489d243aa1c657c885257f56ef5ed8bc638995e6547a1ba5738e020bc8dc245c916e0c88e1e2e997ba8e2a3d229aa3625648be6354880658296ee0728aba1d69bae7f287515eece26579a1ba5738e1e2cf8d9a2a08afa57c836a45c916e02a8a6a8d895922188d2a354880657f960a84a90e95edcbc638995e6547a1ba5738dc20c882de37696120ac9c2e20192278f495912f1ce264898bc6578a40e5424bc74898dda0c882de2cf87ca37097b654682b270a8fe6206886e8d88bc685b94f635d950e32b9c3d5edcb3e0bca05e5228ac65bda41a57b92d258152277d589d22cf8e1e596829674b8e26370922654292ae28496f69069512543951603b88860c98eb63ae8ff23d99ad65eb8d2a8d89505489cb3e387965a0a58af27c18eb63fc9f760bc9f5674b8e2648983a20da92c63898b3e28496f690695da575a11657752272cf8e1e59682962bc9f063ad9f7674b8e265eda1ba88497be489a41a5ee57bf4aea3d24b057bb571a3d256257b74b181ba90695dd5c4ce025c4a3615ece36235497ab3808b6230d831a5c483d20459f295e9de9a5e8c81a8bea302025579f81d8d82)) (q (ReplayFast.packedGroup 5 0xa987d60d98e2238586660bd919a3708dee1b5a07e3d987fe42696727848d5632a8729114d3fa86e94990eacb3e0cf8e1e8178af65969f56284838e9074053014802e20b918d0cbc33e0028fd10c7ce225bf9f823974313002833e3f941331998509002c33e08782021f58e1e2cf8e028f4800a1068bf6103a4869198aba1028dd60c486ae04c872e4664313442917e51491f5002ce1e389800a0c7a3d28d88d462d6820a2cf8aba7e0832e3668dda21b84a60c486a20cf821e08087d6388887231983aa1fe881a1638b0a734944673f43ab3168c660c78ace2ae881e153855e114909e0ea815a2c3889e38f9e6d227ce3e7799b9a6c1889e7b54b0f6c39dee7b79ba279d889f0899a85153c54e50b877a38fa4ad21cce1e389800a0c7a3d28d88d462d6820a2cf8aba7e0832e366886e12983121a88ace0cf821e08087d6388887235b889e207996e16d8f5e50b489f8d88e1e2d6a3d20829f820028aba3888b3e389821e080833e2b383120c786a20cb8d9a376886e35184a621ca22e35d8bba35b83661fe881a84c814a2c8a28e4f5a0e24dc487337687d622790462a886ae1fe881a34786ae16688722c2ce3e7299d061e19cd52a8d72e5899452502489f01d83ab04e81469028a268f5432f002833e0c48431002e362351a3d2380833e3878e26002a38a1d4875a12982b7007a155002cba62cf8b523898e1e380a3623548aa22c4889e2c38b0a08082b6201a3623518d522c4889e0028ada8f4833e087a2f651842b72e98b3e2d48e263878e028d88d522d6a3d20829f822a88b122278b0e2c28d2a0cf821e0cb82b685a8c520eaa41228682160fe875a72b9cfa6d19c56134a45d0eac21e0cf832e538946253194d607289d6871a14a0ea42b72cfa356308a3623518a824508c723158dc208782021f58e2670b9eb67ba9da20ad87fa1579e8a61484d2088a0bd2c3e3623518d528f48aa22c4889e0028ada0cf821e08083662cf8dda2c3a05e1d6a2f6052a0e251793722018dc26c6489f8d88d468f48e020cf821e0808e1e3898b3e2e996f622782de376872f8bf94ea1cb8806518489f2278afa366a38a1d4875a1294b138d88d468f48e020cf82020878e1e3898b3e2e98b125bd8b222278afa366a38a1d4801a1294b2352087d60d9a0726274b138d88d52351a3d20cf82020878b3e2c4800a2b68b0e817801a2c8940a513947251ea2824a34b23006a43e0aa8ac6603972e06d8df1002ce022d48ba6002905e) (ReplayFast.packedGroup 3 0x1f5833e0029d7a5ec8e1e1a6831a0a98dc20d990563b58f6a1b6841e2e0a0de0378af2933832e2cf8052254831e1dc935a03b878262c885a2be850622689210c6d49a51886660c643ab00297b20cf8fd10c7ce1e0c7432f3898e1e00297b21a69d7a0cf8b3e2fd840e9218dd648086ae5e88fe50c4cfce86b400b002833e3f983aa0c4800a0cf821e0808e1e389832e3f484528bf96a211482a61a687d61999c0e598838e370a5167a68dd685a8c5e3d7432f0cf800a2cf80523f4800a0cf8202142821d0c4c00a0cf82020878e262cf87fa0c480520cb83aa142c4528bf96a2))))) (ReplayFast.packedGroup 2 0x87dce638f9ced014db0e38f9b05002c0520cfa3d20028fe5080c4121058625002c00a0538ab60b681360cf8b3e1028bd1014c3aa3898e1e00297b21a69d7a0cf821e08087d60d98b160c68af293398ce0ea8e26080821e))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,501494321198510329845285),(2,66975412),(4,1182384348190868744244356),(5,14317711826952),(6,86580),(14,14179608895631),(20,8601229854799880),(27,22280832846357),(30,7049264363806857),(32,31326309001),(37,4403268670215762066),(42,8986678215394452),(43,10348541979414031),(44,13353363513988),(45,29711496874),(47,11565176787588),(49,4439367835568378503),(51,27023192721),(56,7931145443436184),(57,8529490094680212),(65,9293627408785417),(66,4088545417140809),(68,3500750621911618697),(69,14179604701327),(70,7894171539812496),(72,2309884862016245805200),(73,88108),(74,17548478867635),(76,1126334332071501910554),(77,105667),(80,13766481745545),(82,13766483845257),(83,66972847),(89,17209723298955),(91,2310156276534588028047),(92,31859234459),(93,27702433451),(102,27431622800),(103,53565584),(105,16868142848172),(112,1922197201079376878724),(113,8354667072948872),(115,2002345645007969798),(117,3500961728144154244),(118,14321486209675),(121,665327331016819347974),(125,3500961729889246852),(126,7894105345779741),(127,28395928590921),(128,62480035),(130,17550629756062),(133,14179607584911),(134,5174290599591316502),(135,16799277072444),(142,22859012653),(157,32946903732),(158,3771918436521028240),(162,64317079),(164,12252776573075),(166,28642218644),(167,16797136160921),(168,38133578260),(173,24199113351),(175,31326310597),(176,7893690234510900),(179,3357094069506178098),(182,34279874207),(183,28501422229),(184,14250072424081),(186,4268539525652),(187,1116197322051418265829484),(194,7894724658161822),(196,14179611254927),(201,37587527688),(202,435270455049298007042056),(204,3284965267565465116),(206,62217387),(207,34291411097),(208,4511425704496552090),(214,523173590245163783388996234),(223,19528691236381),(224,2129786263060124182),(225,32125832847),(226,33216123572),(227,24199113355),(229,4041782090474219024),(230,9997661133616148),(232,19657937923086),(233,19662099986966),(235,577218187818277337841174),(236,10066995192540174),(237,2649236575264828042257),(238,8989219225161359),(240,11016496293518),(241,21516596374),(242,6556273527832735),(243,21516594318),(244,21381065870),(248,30253334161),(251,59060881),(256,20217631100425),(257,31327619716),(258,7755433902163608),(267,4457805617201508002),(268,24199113362),(269,20075359784997),(270,10280715587439108),(271,1967304210646059524),(272,8600753134480005),(274,8812409389685402),(276,4041639699938044440),(278,12392635386500),(279,16860476166309),(280,15691170269828),(281,15692244011652),(282,15692245060228),(283,7894104567213621),(285,4511425704498372740),(286,15147331832453),(287,10347922430381574),(288,2310120247045260907652),(289,10351220965264902),(290,118117246963822538043376531170351),(295,12530342776454),(296,15829952975015),(297,15828877659782),(298,15829951401606),(299,15829952974470),(303,15972892756009),(312,15828877396617),(324,9857678891561489),(327,10488934797694479),(328,32677140652),(329,10492439491008010),(330,1533409364335669777),(332,2198663788871534845060),(338,8811238461095578),(340,16103756617354),(341,16105367230090),(342,32126883471),(359,64309897),(362,24203315757),(364,30120445557),(368,7442766773364734481),(375,151333),(385,20218434833935),(387,8122879207965),(402,207685),(410,32936921749),(412,59091657),(413,27831123601),(414,6838640511356036),(415,28501420690),(416,26757124263),(420,849632958894326690321),(421,12806297577106),(423,16654588274322),(424,16655125145234),(425,16655125669522),(427,8597929985124405),(428,6626090876424741),(429,1025597568283200200196),(433,16042559885449),(434,3785890217501),(435,6415604758167185),(450,13011110677141),(451,2128589581273279505),(453,7755433906367141),(460,5849485163033),(462,4402138080173124125),(464,27425316996),(472,199463),(478,8316455009966139),(479,4258024414541537325),(480,8989294794986146),(482,22825489685009),(485,32931145362),(491,25282045098),(492,5660817893913029149),(508,15212150611629),(521,8389985924372134),(528,11405519212284420),(529,11406618723912196),(530,5840366359381545476),(531,11406619798702596),(532,4402140152387154485),(535,53550729),(537,14872049166469),(538,27432132751),(539,108713),(541,3681987733367379076),(542,16040144767620),(543,3212407602299559465),(544,59095193),(546,276136581428261460399113226),(548,1356409523169436475604502),(552,31058927306),(553,34285388962),(554,15833181032070),(556,14317050222218),(557,10281332988987913),(559,17555470255266),(560,16310720352421),(561,3212407602298773033),(567,16730165448872),(568,813190783305485917192),(569,16867600208040),(570,6058736369181),(571,4439755275991616150),(572,4439755275993715350),(575,14596634151561),(576,31998186126),(577,8596278272615957),(578,14179603914377),(580,31329689737),(581,59085507),(583,15970888681608),(585,12803069782666),(586,6836922257054852),(590,23380213643801),(593,3212344186721561108),(594,1130697148568806995342474),(602,4088820295309897),(615,29491006028314),(616,7262022822600847),(617,1737061390987246197262),(618,1984368424414622225),(619,1588048768432087560),(620,3357093644141876775),(622,3392699689545523247),(623,16383207118022),(624,14321487285390),(625,16383207117966),(626,16383070511758),(627,16383071587470),(633,31998188233),(636,32002907849),(638,19251257945105),(640,30790490825),(642,59087561),(645,23529862289),(648,16042560686760),(653,64864973),(654,37595394568),(656,3068292414222129705),(661,11970670340647492),(662,11969020128410137),(663,54889103),(664,33730407566),(666,17554119159458),(667,13689750181400079),(668,32805067465),(669,15147331848340),(670,16796599294612),(671,16796599290004),(672,16797136160916),(673,49361553),(674,22279223282185),(675,3898442473245581455),(676,23123268745),(679,3085761198471752987665),(680,1002804933323532455137309),(681,7642263195390348310),(682,17209454072986),(689,28491950096),(709,5849222494746),(710,2784864855931409),(711,2254473557982238286980),(715,295536007888346133676176406),(716,25091881586725),(725,1736990112672209195556),(744,566856016033880803338175642),(750,30256771280),(751,4087236250592285),(752,30256771232),(754,30255718560),(755,25028546304044),(758,20493313791503),(769,64345780),(774,59087505),(778,11407790846519817),(784,20493046666767),(785,20081801185813),(798,12674015933009960),(799,4511425705306052752),(804,8315766739854381),(809,16035841395332),(812,34267545230),(815,14592727389828),(818,19661701529105),(827,1126029653168226391897230),(831,27291900075),(837,8530935482505890),(844,6597182617747481127),(845,49152826414),(846,49637932),(850,16860746704530),(851,8531072653024930),(855,8989225404423842),(856,4602202692570930850),(857,22276404709925),(870,8529765377337492),(876,17212950832818),(881,10281332988987908),(886,64334004),(887,15146924716692),(888,32945579709),(889,16383207119558),(892,2078699619099150),(899,32122162831),(907,8847113526539938),(908,17488500085946),(909,6909078241572869),(914,156453),(916,34291182830),(917,217903),(918,66974958),(919,66972910),(920,7009925527627107332),(921,62223531),(922,203559),(923,32935078037),(924,7298155903778819076),(925,5851608816311849),(926,208749),(928,221977),(929,9327575639805446),(930,203529),(931,207625),(933,11565311006345),(935,146193),(937,217873),(938,17205013863066),(939,17205151229075),(940,20287171644462),(943,215833),(945,11429480550953),(946,16448965138603),(948,213789),(952,221981),(953,10915271640109599),(957,219935),(960,201509),(961,31456588971),(962,1021971353181759667769385),(965,7614145051569800),(967,23130349700),(971,59091651),(972,27425581706),(974,8107689534115479),(975,217901),(976,2678969353654309),(981,10703685445507112),(982,16316227720324),(983,8316453934626861),(985,213813),(988,1071499419315082643476),(989,211767),(990,34271477919),(991,215863),(993,8601227446249517),(994,211771),(995,213819),(998,5678693757856812054),(999,199487),(1000,204607),(1001,7444245549811274778),(1002,10492441102145579),(1004,201541),(1005,11442425605167148),(1006,8636282449259699),(1007,208709),(1008,32127677611),(1009,7588219999861902358),(1010,4087236379032089),(1012,24474890292),(1013,215881),(1014,217929),(1015,7516303143849202714),(1016,1534043924424062495),(1017,28501960856),(1018,217933),(1019,219981),(1023,217935),(1024,30253596825),(1027,28096681609),(1028,215893),(1030,219989),(1032,7443259973730594329),(1033,215929),(1034,7083676930625537058),(1035,539329297475363698656260),(1036,199535),(1037,17547939893415),(1038,208751),(1039,201581),(1040,1839195711235432463),(1041,15965241806889),(1042,6556823552086183),(1043,34279888073),(1044,23128776842),(1046,5439181568529),(1047,2272956331818542517910),(1048,1206513735508808806535335),(1049,11546325554582033),(1051,3500504125684649092),(1054,32928518309),(1055,4087236378506265),(1056,34291150495),(1057,1660425014953128468),(1058,30255718093),(1059,2784588235809294),(1060,7568867561991580686),(1064,8599858836490885),(1065,4421283068725254309),(1066,305071053644831502460243746953),(1067,558052327427864606288913),(1069,59091616),(1073,16040145817797),(1075,2310209085661717804178),(1077,8949220439779349),(1078,21516595854),(1079,109344285),(1080,3843903804776723089),(1081,942587290595264055817),(1085,4268534544921),(1086,185097),(1087,10101975558667802),(1088,49109664),(1089,4060769173009),(1091,16042568034504),(1092,11407237869474308),(1093,15490524221588),(1094,1126911498020117295633),(1095,3844292071432464516),(1098,10068165572442649),(1099,3811454284453059009050),(1109,11842745355919),(1110,66946705),(1111,59085457),(1112,14872046561432),(1113,66953411),(1120,62214309),(1122,37595394580),(1124,50496852053),(1125,59063961),(1128,5851894030819369),(1129,66974895),(1130,1894190602793263113),(1135,30254926005),(1136,17551437684386),(1139,59087513),(1140,520199608483265648538638),(1143,51207214),(1145,17548748612767),(1146,45656349257),(1147,1381111266239533025348100),(1148,2994729975557140),(1150,2033040466503014632085),(1151,16448427479207),(1153,41759897),(1155,24607800977),(1159,55404693),(1160,4758337853920645636),(1162,20218437193225),(1166,20217631886863),(1167,28367211157),(1170,5922058785329796),(1174,14538715437474318),(1175,34273574542),(1176,30252828304),(1179,45120029),(1185,576997368096435623181838),(1192,8989219225161895),(1197,11360360534662),(1204,5438644695569),(1208,66968787),(1214,22550610727441),(1215,28491966992),(1218,14592729737758),(1219,1018473647945519507741355025),(1220,30255718048),(1221,14595954651285),(1222,10386267629963785),(1223,3785890217498),(1224,14503395373128266),(1225,2784860963086856),(1226,10700385030262823),(1227,1089783610352114347025),(1234,1958964095570115061790),(1237,2787442124183145030158),(1241,19526677969434),(1244,3826100923738925065),(1247,8318658068973723),(1250,32927468181),(1252,8177296181584425),(1253,15490522110117),(1257,31998450349),(1269,16799269720072),(1272,16243072465965),(1280,17556679805063),(1281,3609013347925107209),(1287,16034633436815),(1290,5480285985354817551),(1292,74479133),(1293,1959072183070367490191),(1294,3826243863183645724),(1295,28105070753),(1296,156459),(1298,9998691795745306),(1300,5849216727577),(1302,3717098623224259087),(1306,14373799893577),(1309,6625946055496231),(1311,496791068624948602080260),(1314,11422413334),(1328,16799419706004),(1342,34274635423),(1353,45656336925),(1364,13766486204553),(1365,1948375090138724890),(1366,1948339905632418330),(1368,23529861777),(1369,3753621256268700202),(1370,12804953034383),(1415,4185964470067024423),(1416,7858094723834383),(1420,16035036089990),(1424,75265565),(1425,66942647),(1426,16243074091068),(1430,8530109511592084),(1431,4041782088839751208),(1433,66968775),(1437,28100862601),(1468,3754186337620669073),(1469,59095241),(1470,62509165),(1471,8989020060222626),(1475,13834127744136),(1506,8527493062551195),(1507,4060765501969),(1508,16042431721685),(1510,5851913689673),(1511,16386029105365),(1523,59087520),(1542,1551522721221557243621896),(1554,1718777945089346180228),(1565,32123738283),(1566,59091615),(1569,8175716446294061),(1572,45172368),(1619,53565093),(1621,31320526473),(1622,15346766516265),(1624,34150115894),(1626,7859056284825641),(1627,31455796395),(1628,1913118077396995599),(1629,21516594315),(1631,4367839246761165986),(1632,16385210653743),(1633,32123213455),(1637,7505286945907333),(1638,12530342776457),(1646,25854111673897),(1647,27418234500),(1649,4259470416373979850),(1651,132034028366029406945637230457878),(1653,12530342776463),(1654,15349720893485),(1659,31317904009),(1660,16247776430125),(1661,7259957204161673),(1662,16448428265639),(1663,7859056560601129),(1664,15828877659785),(1665,30254925972),(1666,3091958432413905595406),(1667,10492235614279183),(1670,30791802573),(1672,4204719950711295108),(1673,7367643847794825),(1679,1965296500801282052),(1680,17557063024282),(1685,14045656719497),(1690,147229),(1706,34279874190),(1710,15695473642133),(1712,32808217284),(1716,4185966406041653301),(1720,66974966),(1721,3537448471198988335),(1732,10316525698324524),(1733,14321487269511),(1735,4087720769235988),(1738,4296624496732703),(1739,25146769567),(1742,10280714513697289),(1746,16103487917711),(1748,10351839440555526),(1749,4401152509595106833),(1757,10351839440555529),(1770,5660817893910927901),(1777,4259644135578360484),(1783,4130289758728),(1787,2199835731973388825),(1798,34284596889),(1800,4582072343223623208),(1805,2254761506879107541584),(1806,4511425704497870495),(1814,4758337232224129540),(1823,2033040465810717490833),(1827,12814753958238252),(1832,5849224067609),(1840,16036109831814),(1852,16448426692230),(1853,19662107328025),(1856,16036111405223),(1859,31317905573),(1861,25010198699),(1867,59091601),(1868,9575653086339592),(1870,27425588874),(1872,3068225482391837226),(1874,4258729891902814256),(1877,49102489),(1881,59091609),(1886,66962079),(1897,8390120394246725),(1900,23529860241),(1905,19661164658193),(1917,8984405769264692),(1927,3392981428391664165),(1929,11978433175173),(1931,19246962977809),(1941,19526681901594),(1950,13971570371726),(1951,8988394725660298),(1957,7755220623109253),(1982,8386824965545642),(1983,10280714513697284),(1984,16654588274325),(1986,26488166565),(1987,4155541796699674),(1988,25140739734),(1990,41756302),(1991,1064787474190183441),(1992,34273575071),(1993,16448965138058),(1995,6626087655202312),(1996,16247378778820),(1997,66968763),(1998,30253355662),(1999,27835850399),(2000,174877),(2001,11416648217),(2002,213845),(2004,11016496292491),(2005,59091664),(2006,17271987721866),(2007,15489719176334),(2009,20141395433512),(2010,30256742553),(2011,8953286329195687),(2012,16311526184591),(2013,211743),(2015,24603868826),(2017,24204365989),(2018,16868813678772),(2019,27295045803),(2020,203557),(2022,27425592964),(2023,203589),(2024,22343102517285),(2025,199467),(2027,28506688165),(2028,53551149),(2029,27432946341),(2030,2236207379969595496098),(2031,13665638520768556),(2032,146201),(2033,66974903),(2034,15828877659791),(2037,156455),(2038,20278834386984),(2039,9893138809500692),(2040,49631397),(2041,30648916133),(2042,16797136956100),(2043,26488164517),(2044,16797136956052),(2045,187185),(2047,32930613805),(2048,4294045636832810511),(2049,4602273061315110050),(2050,22280833894933),(2051,17556665624210),(2053,20278834384912),(2055,4241209726855632538),(2056,14042977611925),(2058,8989294401258658),(2059,17556526153366),(2062,11422951961),(2063,32808217236),(2064,16035842445477),(2065,5849088813597),(2066,59093197),(2067,566865534806481813436712090),(2069,27836125871),(2070,34274623647),(2071,59095185),(2072,8809037428513434),(2073,11416121878),(2074,11422939673),(2076,5849216201753),(2078,14041896522889),(2079,577218187818277337052182),(2081,1089476908180620981270),(2083,3500503712831706249),(2085,45656324633),(2086,29711496882),(2088,7982875949593),(2089,34284598967),(2090,23932512403),(2091,25146769038),(2093,62220453),(2094,3699788614818141318),(2095,1803166914215944196),(2096,30256766624),(2097,5851608277340689),(2098,23123267204),(2099,7048714606678660),(2102,26887659145),(2103,1659437721558722568),(2105,6836922257056388),(2106,1996074744839839223940),(2107,8122879195673),(2109,38133316116),(2110,31602348200),(2111,17005043355816),(2112,10915272581729305),(2113,7367300252774537),(2114,11565311005318),(2115,7931148401453188),(2116,14658763564680),(2117,11757019470249489),(2119,19657938711054),(2121,11757088458445326),(2123,16796194523781),(2124,6837678436328070),(2126,25140472974),(2127,558200063828146558086152),(2129,23124582538),(2131,10105484690101262),(2132,66972859),(2138,32946874533),(2142,30655221957),(2144,8425373768421417),(2145,59085472),(2146,38401764895),(2147,5154901806030795798),(2148,28507736741),(2149,32939020485),(2150,28507738309),(2151,31736306321),(2152,16995225774216),(2153,3811453721503374023194),(2155,23123271300),(2156,33752991924),(2157,11422415386),(2158,7933291039),(2159,64343732),(2162,27418236041),(2163,3825679535355226653),(2166,2092772303757417028),(2169,16313948932740),(2171,8987851014893218),(2173,14249539490446),(2175,12006270256068668),(2177,2356219340088009656976),(2178,19661701529102),(2179,11968745252874777),(2180,19661701529113),(2181,1182874106877835327127194),(2182,34290114223),(2184,34279889606),(2185,66942639),(2187,8530729728574626),(2188,11567326371977),(2189,34279889550),(2190,27836898958),(2191,31452649643),(2194,31197601455),(2197,16447085301386),(2199,8388132652801695),(2200,34150116471),(2201,7047339142091398),(2203,58131757588),(2204,17479214624280),(2205,17483249020500),(2207,8988401584932002),(2210,2180108774565633874469),(2212,8213862748890262),(2213,30120423513),(2214,16380380142246),(2215,739295614647971359761),(2216,8316453904472613),(2217,30120437877),(2218,14321487258247),(2219,66972893),(2222,4061845011982),(2226,1182753896725525078029450),(2227,19251265810961),(2228,7982882241049),(2229,19662099986969),(2230,66974937),(2231,11422416413),(2233,30251761809),(2234,34283536543),(2235,7158248520217),(2236,34287505583),(2237,6054435633689),(2238,42024595),(2239,7121680921),(2240,34282487967),(2241,32946903764),(2243,17551302664846),(2244,34139074076),(2245,12528158519831),(2246,25140739726),(2247,16860475116164),(2248,17205151229087),(2249,8847524773337796),(2251,49364625),(2253,14041903603844),(2254,8988126170154146),(2255,16310720350852),(2256,14179603914374),(2257,2586296804684985543695),(2258,29584632453),(2259,4041781111600467999),(2260,30120448089),(2262,32930621093),(2264,66968759),(2265,10068163423646225),(2267,5921439236297348),(2269,8809037422996115),(2270,32528492181),(2271,16311525660298),(2272,2106899606564699736713),(2273,4006810749039628455),(2275,16797540657860),(2276,11978433175174),(2278,30645766805),(2280,3717099190057197582),(2281,6132957785691273),(2284,34146969717),(2286,9857681307480598),(2288,4088957734001225),(2289,7516303142908893722),(2291,34291178679),(2292,66940591),(2295,59091663),(2296,14592733932078),(2300,14041767813252),(2301,17555603364910),(2302,5174429134292276250),(2303,23380213668425),(2305,4401152921913539097),(2306,31736304273),(2308,17281526635188),(2310,66962127),(2311,7755433908445322),(2312,12874882309805),(2313,6133578140294794),(2314,3718015485207669788),(2316,8072368135432852),(2317,3098358543817736),(2318,28642218677),(2319,3100283361309204),(2320,15147331844789),(2321,28494080658),(2322,1007656318998974965025924),(2323,15829951401615),(2324,272862804661098485441981129348),(2325,49378979),(2326,8951423206175253),(2330,12392635386517),(2331,188199),(2333,10281334062729737),(2334,17557080868002),(2335,8600133716494996),(2336,9997661003594266),(2337,24201998485),(2338,15902169204872),(2339,31736283793),(2340,17551302691985),(2341,8072092585397444),(2342,25869826420249),(2345,185157),(2346,28367743155),(2347,4403829690235648045),(2350,31198650573),(2351,4313616547761430152),(2352,1921853092274589679121),(2354,59078801),(2355,3100011436192793),(2357,16867597052072),(2359,16317849112744),(2360,8389923119927464),(2361,13696692466830),(2362,21310432104991),(2363,12390349482628),(2365,17273598859435),(2369,32927468164),(2370,15828877659787),(2372,8529282855940756),(2373,17273598334602),(2376,3718014944998923913),(2377,45783988756),(2378,11424262685),(2380,19661703626254),(2381,41759374),(2387,17548610459295),(2388,4041781952206625823),(2389,16105367754383)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29518,get4 s29518 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29518 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2828b8a24f8de6510df5e3569e2686b8d2221e523753b92d264f49cb2a8a04a2ad8a120fd8ac60f98a0a272a41a053821651096b648d96c25b6966e1f589de06f9b91510d44651093c652b94de1f589de930544757b98da64398261f581ba2019b89510d2d258198ea1f594464b494426e4544727790df5e398352a8d26a49999462a88a0e280ca022294aa3651961263d8e1a53a991a47e98ce2a896e20f78ac68b390de3ae4aa363d839e2a883fa0628125510c1b660d54377c3977d498c1aa06d81ba60fa23a64e49cb0fd8a0a2e28a1281292622ad9ae23978b5a387800a351887a2728ca521ecd9221e89913a7dbee60f4aa353a9612499839e6fb83fa2a8983d090c2a23a782414d9c86e5df523758483e65464f631438f61486c36651251fb3809ae21d58009478c7fe6ea4ca7344997d273c9ce04d4b2f5b9a2f66284a9b2838a012a5c17e82e49bf1fba54d259c96664b486b3898869259c9665b39d7a64c496725994d20fc9f6a2cf8b062f299320fba18627f9fc64698ac6640992662d982e2ba82fe7718dee0ed49672598ac621b976e64ca05e2cf95fa7f191a60d898b64c7982d259c966649a41a64c49670bc81ba57ea11e3bb8ebe78b886e5db486b0dd8baa854886a7cd496325897ce64c496324b8962830492f24c993e24b8776830a18627f991e2f28ab227089be06a855a356984225989e250c8ac63b383e27dd8ca5259c7d67379c9614397fe47887f647e49632e299320d987d63868b8225897fe2cb8a9a2a58fa63b38391258caf20d98b8234293663b58eda3af8fea2588966861991e27888ce2b183360f882f25b94b2f2e299321f58af247890da47e87f666d87562cb98d147ec32237698a20b7a40547dd9b267487f63764b2f0d987d63868b8293382f66288b2e1fd99b1478cb3a8ec87f60d987d63868b8238f8e0a47883f60f98ac65b9911a795978e0bc993e3b598423afa05627e991d478e1867399ce221b991e3478d7a3349cde22889d664f50db5858b4289d9f7e5b9a2fe1d598a1329e11e5b947173299fb61c54e071d38e05417c74e1d2905d329c47a47ea31e91f49cb00a80461fd8191271dfa235946772ea869e1a5a4aa36b9c390c7c69e1ab42e30228ca5070e2aa24f93e5015c1ee4018a060f7826e01d80560708d520b841c307b8a0627189ca2d7a4e5015c1ee01581c279ea2a90b8c1ee0f790da28181ee0f7826e01d82d635686760f782e21a583e245b920244891e248d82a60c79219467dca67188562731456f55991f615b919d47dd1f67624e073678e05237cbee237542f0999c514f9c01e00c81a14cec0a6320947d4bcdada15b9ac94b9d2e61ae9e1d4bbdb5e75685c674f52e770085626fd41130448505489de3e1789b71401c836401520b353862547dd5661599d61467de321589e65463cf5e461d18615b857a721518771285667114f5f7149c8a1589ca93abc83220d89be04d477f04985873d785861df85661609d4d1dfdd6a15d9d35161cf5e8a885861df46871a18ead45fc83220d813628191413ebc1623eb514326f99863568cfe270510b3628c8e36450f77479d221599d2543ad0ea76d856276f50eb15e856e76b500720c900604d50a70a99be1353cd5a04d8d4d427c04674e50572e5a3c53f0c04200981a13b7cede6f64f6f1749db53c1cf063f08e663db500728189c13fcca265bc42e700d801e0b94fcf0588f1d385c1f624a448338584813c7c23a3d88f1e72f4faf01d81a13dbcd8a3dacd82289a0f93d8c23a7274f1f1589c5d3bed0a67fa457301d8f1d120c572757428f009828e1204edf31a856a6fa4ec38a48cd13a6c042009819115cde8215c9e0932fc02232f4e7f0588f31388c36a8fea189385ce1676785627914e1715a9d41358c07e1164d0715c9c0531adbfa6fc857e6f5487b023887930dc81a42d4be30e3a4ee8b24bd31fb81252f1d1821d9a0b5084c76611840bb02e821608483724818e95119cbee1194bbf59187712dadc225c74b531aa876a00681492c8c68a36c4b1358d974a2b197625db97760bfa29d2c3c66612243a758e975a5d3839e20095460e9876a43d94212a8ca1a47049b73428e4d0e9c9b62c3962654b97265c8836a0bf87d62008b122a888822e2972a7959a6a0e94b132bd8b865c896265c988021f5836a220940a73d8eea3b49e5681297292c3cb0e58b95360d8a2fe1f894120fc90b62c597552c3cb0e54c962a8bf940e2c197520fc9d665f3a41a8618bca5d297425d1946a5cf4b0f370a1ba19994f62ef836658d90b60fc93d22c2caf293349b75cc974e8d39639261ce2691e4953021987619e889d248c11650d489f38987bd226d65e5cc48737109c561c89c4d21acabe885472f05b83d11cadac26aea03d095c61a02e89b6095816a08446db30c84d67bf469b2618869163c4e6383454f15a82261718c425108651142c7d6728441f3739ff10eacb5a2cf99c50cbce1e3888d6289f431f19987fe704431b1ff9671) (ReplayFast.packedGroup 6 0x41698e90f1c86a14e83c60b0896605d96e60fc900228a8ac627f905a64f43c705d83f24008a2a2b189fe2748b062f08b3e86182c22599fc60f182162df87d638685125e396c25b6969e2e5893206f87fe8498ff63e38fde47887b266281261fd968914ed6e205d8e1a1f5875e6339b2a28d451359b8b1a60d43c7469833f1da833d05dc17614483c675e96150f1c17654683c6578853a2b1853e56385c2585492f84589fe58145c306d851205d82c2259a0a67cda41a5728d2a5819dc624c89da853453f05da226585453b14481760fd8b0e58543c705d951a0da8e1a0b089662de93c614483c62b1911a581a41a58543c705d85120fda05e28a8bca2cf8ab66b8961505dc51205d83c675e94ed0f1c17614493f614e8a1e0b0896624b83c62b1853e51781b653ba0a6906949608594de20289da6e9453f05d892e88994ed14ec2c2259851224b81760f18962537a41a53b43c70fd8b0e53b4177144892e05d83760f983c62ae8bca28a8e3905dc53a1448176861892e0b08b0e2b1896664789e203b8aee27f85c114ec51205d8a2a2f28ada24b8b0e20787ea2cb417724b8e561fb85120fd8b5a0b0817627f853e2c096f62258b3a02d89c214e9e268e9a0e914fc51227fa41a21b82c22598ac62d6892e4dc814a64789e26bf80161eb833a3919b2505dc7ee915813605d96f62878b3e02d8e9e0ce853e91e8d8a4428d6905dc3f62b1896617089660fd8ac63bc87ee21b814a4dc81369158e26829a1527cd92a22298bbe2ad8abe347844e16d81762c48bba005a0993bcc9da278990d2c4cb9e2748bb235d8b66411835e2c44e9f3478cc23644e570b085120fd819d38ec2c224b8d0320787ee0674b5b2d6851227f8d5a362a24a31389f224b82c221b8cd283e8c9a8a68d252d6cb5a2b182c2259892e88985c1332c01e66f45c32df96e664f83621704b5b24b851288982c22598b7e0fd8a2a2078bca1f08ada5b983620bc83923b38ed67dd8ebe8d1a11d2c3c81e1fa886e2ef49632b1932621b937124bc51224b9d7a63e851275e94ee14482c225889652bbda566a249630f9a18675e991e258993e27589322e58e1a1f583662df9e565558ece3428e3e3e991f6049492f21a85120b0896624b94ae63ea41a2c38d7e2b1492f24b8ac62bb93f653b905a90694dd2bbc7d67958ece3b59f763af8aee5b98b5a0bc905a5e3a11e78b993e61081aa87d97812bbc7d67958ece7dd8e1a9068cca2bb96da8f490dd332de563b590263b38b7e24c911a2768cca5558d2a3408e3e8d88d82926969d24bc3f68178a2a2cf8bca2ad892e6b894ed380c88627581ca474492f0fd8a2a2f28ada8b9a05e3868b7e35f96e6258991e2e682f264f8886275892e43699cd35fc3f634eca2a2f28ab68aba05d332c9da44b4b5b5b9a18a6344b0f21a8b7e5ad98ea170c932276911a2c685c238e93212bbd8c286296d921ac3620d996b5144d61253a82c22e485122bb886a6514aef5b883621448aee633a2fe37b9946889801a50d983d2bbc5122a8d64665149cb2d68b5e1ed48a30029fc5224c36692045130b0896658494ea6518512627800a8bf96e24208fe5144d94663d87d60d994ea8a5875663388925b888a22b19e563b58ebe1449365228d26a49988a62f998f60f7886e2078cb23de977e7f287f63c1983e2908125224c7566338857590a1890b0c8a247396120b09d565b8836249a9236215993a646a35265196468549f3688998ce37a8d2a60f82fe224880a86342c322891ce22898f665189ca1d798ce2a896e20c1920632c8f7a80b8b620db83721da82c260f83ba37d8e5a1a99f262c34aa3228875e633a1ba28dc76a62749cb651926a49988a20f683ea5b88ac649889ca28391c260f88064418cca0498ef23488e564428d923628a9a87b8cce34a98ce4d5977d272d9462728a03354966688849cb8d4991a22883ea2b183da5b8926265196121f5993a27298ce8f48e0260f82166b888064419b8a34e833d272c2fe37b90ad228c9ca5f388a2272961253a926a48d885664e991a651a05a2a896e1228c8a26468a0e49a92662809945228d612272926a499994628d893e354a22227b88a22b28e522cf8e1e80a8ca67cc8c5635f4a3765194ea63d926a499993a28d96e232c8f7a60f88a62fa8d1a9558aee06180b12bbc7d622b8ac694880ee69f93d63d88d3a3764a3765198f638692664b48ac60628a1a04991c23a749cb2728a36496926a2bb525b282a04a2ada1526474aef28d89ca64688574998a0e651a1522618ab62b288569254a372728aee49683e628d4aef2bb839e49683f6511525b2bb89ca48dd94644acd527cd4aef2bb83e6272912a28dd6e628da15144acaee0fd8ac6272a04a2ada15248d4aef64e94ea2728aee5b883de2b19946591a1527cd98ce2b48d2a8b3a13a3ad81aa4964aef58494ea27299462a8c2f22bba1527cd8dea34aa22660f889244a49cb2a883f60f994462b18a0a272991e48d96e5511e04a2ac8a12)) (q (ReplayFast.packedGroup 6 0x51b96493c4c55e3c48c3b7649d863368c3a3438e7a3d48f567604f13157806247b8f123c08e7a3d28f567ab94af30f9c8d30bc8d630b40d30348d8152ac06282f54a3184a425034c0d236254977b39d9208c806203f88ae23382be7b0547f08c82266e4546f13b941d3cac4065138f29511dee215f9d95034c0d251b8f2a4fd4eb332285ba3ac9b7550bc41638ba5153cad446049857e50b4d330498d327b8922a1758f2a40e8d3534cc57e7658cda34c546f0298406157944e7569e7201891ee3bf87626d48602797546b7b89d9248a806217791ed513c55e5139d96517d22a1759fd9513c55e01891ee3bf8f021d88f4a48a944b4ca9eb14d2d34a74940d3034944a50bd42e067544b03493f6049857e511c19e50dc266739542b0999ca94fdd43e72a53976de857e6e6534b76f857e77940d315793964dc80d23814e4b01891ee3c48e7a4d282267989e6e3929e714d2db8e6e79b9a392cc4a7234e0776f9d267799dea6d988b63929349034c55e101964a1058c9a03485ba3819d5a7649d866d7942a0198f4e3a28e3e4889d9a22b8c523344e0716e80624fd91ee3c08f4a50a8e0631493d550ac2261944e0716e8c9a7989a1679b9a1279c84362b08efe38f903279d8d362658cd204d88f20cb8e054fddb8e6de9b9e6e2936710d8e4a3d540d30349d5a7659b5e1789529034c55e59280620348c2231493a24d993d5034dd021d38c9a12980d20589e7e50a93f63348a264c153f7089962268493f550ad99266393f723c8cd14f5de6e4f1ce3e79d53a36e68e3e6e85373157964a50793714e5c55e13b937376f9d267799dea22d8f023d28f567755367089a0bd13ccc4e105833a030995613c8076399867a33b44f313c941d410c22e17490421949ff62f34c7b03084f24d94a8b2a2a4a631e50fb3ed8a8930bc06630b922243e8c794d9c0760989a214d5c9563d04d3348aa46e34c534b0899429318cc6285e532f4ac93a203b9539275d58656289d6560532735589c14c8d8fe63587fe61152cf03d9375499d2a603c94c5498d2b24e895424b49539496cede4b381ca4ae4edf06d81ba5624b2f2cb96b5341d60220f95f52a7c9322a742ef08e82ed31adbc26ee857e6f345633b78c6a1588d052a7cb9a3f78eea3fd8a9d48dc2d693ba375483c9ca7e351f701da0cd38eca12364445f15787f9116c45e38e8459057c192058815e1ee51d32779b9125acd0a25a512f1fb94b5444cb1a5394c5738b8c55439c7ee8cb50e32c58175437c3e620742eb0a582e91cbcbaa1cb50db6b69e662339e61435c13607b900542bcb427a550ab3ac8485428d9969124c7f0678b8e31f5023076a00d3cec93e35a4b7f2dd8b7e2594e9f2878e9d315dfba1ee472b2bd8b867fa872a7ed8c561414e7f2bd8b868d281960e391150f5c3d64384d333228d312d3c4ba439494b2d38949212cc2e2124ac32b08f392e4c8322e4492f389892d38ac59a39f46db01886d92c8ce2a2c846ef1bba359296cb762964f6301991112cecafe3d844070238405222cd4634f8d5204d8c1d20ac82a22243af20083ad252cb3a25246cf2bc9021169d20e1b3427b1698279420c9d65e6437f2e0837d3ffcb862bd85b6058a41d1c4c29a1c48a713e9caf290f4de77c293950b1cd5602a82c627041eb07a8de671f4f8f8d282d50d6c3060f59f520d64b932fc8c122e442d335581ea27042c70b482c607d4d5f20c8836273432f0cb8d5d3d8c2ca2194f071eb978a1ee4ef31858d69395ca3e42a41db0459f19015c1da0154e3b7c290a1216c85a29f4de710484161884d033488125238cade27588e1075c1360754bbf2e5a1a50f0c3c20154b93353883689781352d6d8d65e184726114b2f5aa883e5ab4b134d2968127ac9ea3794b0f0dda0612bbc2ba4354aa7333a4092a8cd522404a637369bca01b9ced036c0da84c4a376dea00278149c33978e5a2b48a61258e1522b4a13924bc3761ef414301d8142065486b25b897e2d947b30b885b51dfc5b61df474370a8e3e709420b20d8209170d96e592416f2e4816d162d0563ba453f3478cc6364453b06186790dcc5f216242c312d9d8905dc37258481760dc82c246595190b0c53e14e8ac60dc8b9a0e7817658496160fca1861daa41a829a22685482c257b95ae376960608595ca37a8ffe2ba8dc206e888666782fe2a942c314e8ac60dc81760b08966861900224b95ed14fc372578853a2b1837205d853e57282fe37b961258583f2861a41a57b932e581453f0dc81765849c1a585453b0dc81760fb96110dcc17614e83f24008a2a0b08d020dc453b05d83722a898ce75596e21da8dda8a99946889a1522e9983e2ad8abe21b880a8e1977e144c47277e448b1d085b50f1c15a09b43730dc81760f1919663d437305d83c60dc83da4818b427da99450dcc3da3de92060db83da1d7830680b8df61a98b6232c83ba39683727c99d7a633983e1da848a1999df50f1c1760b089660f196b663d83f24008a2a27f8ac6) (ReplayFast.packedGroup 6 0x3bc453353f8ede4ae40d314c9e6e0348c8a03484fa3604c8b0228c8794193c530bcc8a42a49eb27a8ab242245330348d82316853236289ee284840e04d8c2d0ebc2fe0eb4c4774b886d30ee02a8f34c2f229961922ec8ba77a85d26e74b572cf8e2e33e8e322a048fb04d88a518ae19223e9f5514ccd8214c862a0988d8918ac53203484fe050890e362453314c8d81136c62a01484da7b7462b0148e3e1369ed514cc532034994e034808a362824e0be84fa2d589ce18a95292d5cd8a28980d23168c9a3344533034808a8fc8532065815a18a82fa36089ce13e95292b0c4da1309de1273c4b22738a8b9418051273c4b21309de624de506234ce3e77b46ab27d813688b4533034808a1aa819e0658032010804a0568d8212c8c9a7308532129484769384da6e548230899a7d205db8a0899af51aac0d2022a3f2065815a0be86aa18b95291aac4de03445cb7ad8e3e7ab443f6b39b063109a4d0bed22617285c66e741b378d9b027b5854e6e540d303484b206c82fa20586aa76f947679a8d8a243843e05248170be81b220346ab0be80c201d81b203484b204e843f0d49ca90bec1b220880d206c9d5a10f855e5929ada12e9dbe1359e6a12c9a163268ac2684816236282fa064443f205894e06c9e7275680d26b6806279b8cda30f812610f8d0e06286aa41c8d8a7e7897a798884603c92da0028e59205c1b26b681b2205882372a8266362481706c964a75680d212e9dbe1359e6a12c9a163268ac2684816236281960bec01e730874e8d888f24b680f257d41b306c82fa157964a15c8813097881d0bec2fa3628763099881d0bec1b259280d21c9899612c8c9a157863a191816206488124b6801e8f484a906cc0d20498762062818e06c82fa3628d82178c12606284b2243814a27389350bec4b2030813a0d4881d06cc1261d8818a03484b25928726265941e06b9aa26d782263628a0e4b280f64b6927a0cf8e5906bc4b25078caa25383fe1339b066c299666938cda30f8d0e23485e241a907241d8e7a274897a6bd8f9e40c9f9e3d49afa359882201c8d3634b865621181b206b81ba3218ade39c88160bea13d1d8d64a0588a8a1d84b330979c512a2ca8a36249cf0d486b11d8c0d21d89d961339b091d8c76236248d312c941e1339a4e6bf85e208b899a34d88d219549972659aa21369d8d265c4d21339b011d8c762034872612c964a1058d8232689ce7649aa26d7822617886563d1903234d899638f81367668c522298cd22898a1e4e649cf36080d21c984b2592816213389ce065826669f49cf326801e0219cc21299a668f4873e6bb87561ae95b51d8c0d21c984b2592941e36047272d584ce12d9ab5034c0d21c99ada1d88d8a157900e592480f0979ca91d8cd8a03487266b6807679b9e723369d5a5928162098819630f894e25e8d0e2cc9e611c9cd8a03487626c287263604763034964a1d8855e203900e6a8480f157964a15f900e6c14763273897a2538c3a27380d2177c94e25e8c2e3608a0e31e8c4622e880e17794ae7d9906a10d87621819b8d311c5028364c2f6c19afa2cc94ad273c0d259281622739b0a2a2c07609881951c9c90e1c99ce9273c0d227382660989a7d273c0d25928162273855e065805a01d808e6a891ee3c08f4a3d59af5273c1268cd807625fdaa215f9b0524dc35271448d340e8f5122ec5d61789b65177db9a7b086061778435203dab62439c6e1c9c5021adc35284140030579f6610d8dc67a980023d59fd66d4415f776936677540d336280d2253897a1c99d5a79b9e727988c3e0579e6a2358a89057c726034896e25f9e722539d5a79b8cda1dd815e6de897a798882230f80620ff880e76f8c8a18186b63c686aa3ec902a2138d9636e8a4e7e29e75203c72650a964a034896e25f87262539d5a79b9e7233687761578c9a057880e25e9e6230f80620588e9a8519c0222e8f0e192884e8028a4e79d8c5250b8e5a21b954922ee47631186aa1ae9e76793873e35248137d68e5a565480f20c89cd057c55e79b8cda6849a165928162093946e76f8eb27d69d162d9815e0dd9e251ddcc3e6c488b51c9c0d225f896e25e894e1dd880e049872651188127639d8630b9b5d204c57e4e59ed630b9ec1203c97a253855e3c49eda7659ec62358f411ddc0d225f896e25e894e392812651187261dd9b5e08985e22039d268059229203ca1a4ac4777049897a253806215f93967b080a20898c4a1dd9de648a86b63c68f261aa8fb23a3884e03e8a4e0c882b20b79c251ddc12615f943608992b11c9c12651199f2274964a058824e1c999e2764946e3369d263ac8d3226583111c9c12651199f25928162018857e68c9a3668b9ec2312946e779922a34c8f1a2658fb221188ba234831248a8f223e885d606a81260588eb24f88cd624d855684987763fe881220382fe1c98fc551bd56a6d294a20dda01d392c0d225e894e157818a3c49ee276588b63c08f4a5129dea51b8e4a4acc4ee4ac546f))) (q (q (ReplayFast.packedGroup 6 0x13184c26c09a7e0fa809a01446ef26e822e79b9ada1329e6a72a83ea4f1809b94187021bb809a1dc838a9358dda1d48a262be8f151b1c59e234422f1b1822e24ddde602289351b1c6c608b89f62a38d922948dc52a3c07e2f89d0e31682e2164859e2d486e21da890e842a36e362803e36ea0062a2c6226114a534ad83526898cc927dd02279b46c708b808a17884c22a245e30228c8679b422f59281621b19dbe4d2872601d819608b87261788e7908bc6c676f872601d9d262f89dde1ac83524928f6e842822e6d946c7592816226e8076064855e065947667f86c676385e275680762f89d8a71483524928f6e8429b5e08bc03e08b88a64e646c7592816201d819602f947612d9a1279a89128a486c679889f6283814a334834a3148f527008a5279d49f7592816201d819602f9caa0d4924a0fe83d22d0937d26ec7263fe9d59232c75e5918e967c9489732791fe12980325919f25222c93e6c5462b2f69b5d11ec47a6c245f318a9ebe2369af917ac5f217a462b23288ce6c045f76b49edd17cc5f26d985e66dc45f317f85f276d45eb6e29dd617a9e2912edf3693d8e5911edace2f69a4d050c47a0509dea1799e3d11ede2a7ac85ee77544774b88ba68d88e5e2ada385054e0da27d8909050c60217d9db5034c08a653819e0659e06157815a33799726de406f03481423d084ba3648a122878a2a01b9e6e2f8815231b8a1e2849fb67988d4627f813680a8d5628a9a12685808a653819611d815a05990b62eb943a22289b9054cd463559e6a59285c261d81625918ffe065a19a007807679884ae6b6850641188d654e41433d084ba3648a1227f8a1e28a806e79b9e6a034862a31b9fb6798808a067994e065855e781815222585ba350852611ea39a9418f360509c0279d9f9e30a9ad9225d5960228e3240a819518ad64a3c88c8a55281423b144bb03484ba35d91662f8869a034806e3d084ba3558d767d59e6e1708e3e79d8c523748d9e85444ff2f88cc622944bb034806e3d09e6e13f964a7568ef22258616058954a76f881e12e83f20fd9ada01d814a282819513fcd767d59e6613f8d36282862a798895658044ff33384fe7eb9ada79888ce57d4897034806e3d08d767d58c8e5928ef233d8d6a40c8a0a2c0915e7ce88962a3503379b88e64f1502316793c5294ca5205d4ffb12e9ad93d0c0d240890323d0806e79b8be2034961a3548136551959231b8a6a67e8ff940cc0d2408806e3d080d2170961a59199fa55195923feddbe11c95cd3d0c0d240880d25868f4201b8be23fe959131bcc6e4f14ffb13e8d9240c84de3fe503338c903213789b940cc08a354813686b8446229502b781815a6de85f27974f430348f42408cd565864f43034964a33d8be2170961a354a15204d96fe3d0881d3fece3209389b93f1c22a6de4fa31ae9c013c8d64a322816287285053a7d3ce03b95f52f8c40e1059649170d64a33d85c11cad26253d406f3a780d21ca806e2f88a2a0fd8d928618d352f8c06e1ca8e9e034961a5518d56564863a049881e456840e0fa8fa2229469b31688a501bc81e3a780d21ca8be23c88d5655292da022a50619185ba0fc806e3648a1e2849a56136406f022a5062f88c5a34d8fc68e696f6383a36e1a6806d3f1c08a35d8d3634b8a0a3a581953c8c0d21ca8be23a78f2275e820a207840e0fc88a63168d92284819e3e8c44e3e7c8a21dc4f2355292da311c6425654be35869546355959219092d51cace9e0348c463568d56350961a11ecb9e13784fa13d886e1db87663648a3e2e18af63798a1e284847a111872a843a1b22f84c473a780d238c8f223e78c465644f9f13784fa36e824e3644f230348e9e38c808a3c8961a34f8d521378766002959236ea1ae8d084465009ae13c8ce9e13e886e1db87663648bb32878a1239f44772e78bb228484753a7cf22034964a33d84163558d52170987604d9646229881e3d099fa3db954675e83f60fc94f63a792613dbce7a1c98f57330835209781493d4cb8e5e44f438548ab621b87661db8cc692387b68128f2719c8e7d1edce2604683fa40887b53c8d61a59281620348ef25528f22185881e39e87260fd8076244a04a0654f23586a4ca034964a61d961a3bc954a0588cf63c88d924428d6a3c981962828b8a2889f313c9c01e01d84a61c94f232848a1e27f8ffe0508c8a05d872654f953a42095413bcd64a058881e21b83f67d58af62e18a129074eb37d5886d3a3c41623e4e7b39e84b61319d8d39edd261349de139cc54e76d4e4b08b9b6612d9b5d273c9ce4c14e33164987538bc86e1d9911d23ecd5223e488b35481363518d3e2e9888a5bfa02a2919061371dce21319c6d273c05208993a101bcd7634d89ce22b805219382323d39eba7079ed27e7806d36ecdba6dc85be6d94dbb1718f6d365da4e1719acd34dcc8e3168cd134cdb5e6e186ba6cd4d2f51f9afe08b9a4d208c8226d04d0f48e9d8d33ece0a76647ab1ea8dae1a94c8b33d8c9e) (ReplayFast.packedGroup 6 0x1e981f61968f4e39a847e1c8a28a75c40fb2e389922a08da648340af21b8b8e29387661db964a331894e12c8072157818e03e80ae35d8406131945e7b189c676540af5928be23318cba12c8d8a33d80ae20b897213f939a34b861a1568d6a2e8811a20740fb1779ad902bd64a3628cf67cc815204d80ae4e68d6a1868d2d02bcbe222940730588192851808e2a0a1b23018dd63698556048881d000c05e12c8002364850665380720888aa60939fb617a810219681b23d38f4639a9fa6100843d01cd94e022819e065855e05680ad000c05e13e800101ac782394400301784b25928162000806a35d843a157818201c406b0008222017801a1d9876e592816233382be01b84b2362806a03e855e0608486130c24a20740fb5928126808987602e8e3616e80a61968f4e3a280fa52582a61d49be101add4a4369905000c05e592816233382be12c8cca0678196009802e021852635d806a1308001149c55e017801a1d9875a21b964a3318cba2f884b236281521678e8e2a086ae4e68b562d086963aa8526611459f86c838a352859e34b9ae24e6459f186855a8c8a391149df2e17382327aa44872a982be08884b201c8d76054865e3d39f923a2809a029949622d9b5e7629d862559041026c09a6a8415379b9d5a6b69e6679888ce4d54073362848601c81526a8448775686066b6443b04984b202e80724fd8d890aec0d20ae85ce16f9e290aec0a61938f4e3d28e6a40f84021218bce7b540d379b9e0679a9e623098cde43e40af022800e17a80ae79b9b7a7819e6a0348c2629b8cde7ef40af02b81b1034de6e0348c8279a400f6b69b066b385be1938f4e3d18f4a39a9fa640f843e149815a0038196121894e2f3421f3f19e6507dde4e3e89d59054cd761019b0a6be85d67d98435045c82272a40bb25f9ad9026c4366be40831749fda48e405f01781f6364967601781f63648d820268be202081523558d5204d971a4c0811618f812620788a602e835211385ea2328771054cd561708762054896220783520fe41f70178be208781f635d809a459869a35d91662f885c22078f56261421f02081f6355978507dc05e362890e1ad881d026c0825e1405f0178d921d88099040de6e6b69e6a7988c2623580664ce409b02680825e18d5204d805e8bc971a3648be24c0810276f9ab677882266d98a5e8d09dda33288a62358a9a5d941038bc810204585be1738e3278a41172f89e6e31b88f9040cd5204da2f23648be259285c261d964615788a67cb8c2204085ce2058a5e085811631d8796479410379a9d5a7978c8217f8b4e6de8e0a1c8811679d879679340af7f68401026cd82017c0820179ab676f80ae35d9dde08c80fe026930103fddbe779934a1679d2502bc0820179ab624d934a0499372381406b79b9ada79c80a619240036c19aa225f9b0a7cb8001017c08201a80ae040822207d8d3622b8c5a8e6808a743a506157865e3d380523a280a603f805e1d041f704080ae0208d8a207825a22e86325c6410301a8c5a8e680ae0208be20229d0e0b8a50616486e21da821e0fe85ca82a85ce5c68b9207d862102bc5e201ac08204082ba088806a029807235d8c8e02b9ece76480627ab85ce1968f4e3a280fe22b88ce2889ec102bc22220787520fa824a7609b5e173865a3d38e6a02b8e3e1c7872276687721ba9d7101ccd8a2868f2901ac2226c19aa225f8c3e049a0be062807201a9afa699866a01442bb020810259281621b186020ae8d767b382321dd9ead0aedd92018806e3629ee2101922a7b0946a3c68c4a1578f023ec819e851843a2539c260ae8d65180c6ee1808d76203875315f8751180c0a6130812651186024f846ef5928162065819215786ee35d8752203dd8a76082321ddc5ce4c18d565c647530188c3e6cea0be3c082323d2932a7aa46ef157894e36284063c49d967b19da66ce8f023d294491b1c082040964a0589b066a8897e30f86c6065805a7bf8f023d2932a6bd46c7020810225f9b06592894e1318d766bf9042693861a7cb9719040de6e6b680a60409e72192c6027974103756806204082220299e6e5928be23238cf6797881e09290066de85fe38f9e763148c1e3348da622b9e4e03f87223a1460779b8c3e79c8d8a286824e0689b7a157931a181410379b9d5a30f8062029806e177808e0219e627009e5e1809e7235d9e663d888ce1928fbe3c38e9210e82a60404603336860230b45df79b9d5a30f964a0588196064894e15787763358bd63368b4e79c871e3238e3e79d8c523ee9e4e1c89e5d167c06268f44c76a88d8a1779b09130c08e513426b157819108bd61e13184c26c0408309a8082779822e1b19d2609786b109ac08276f822e6ad87262b0809b7799c6e0fa809a234408308b86ee20384c60208d9209a9ce1020c7521bb822e203859e31699ee8e6855e088825e0988246164818a4428dba0208cd219588ae3d39f9e29842930a4a08d1d4c22e1bb880e12d8b311bbc22e26e86ee)) (q (ReplayFast.packedGroup 6 0xce85ea476800206c8072073875a1d9876e0068212079807d084cbee3178d1a08741cf000807201f8d560ce85ea476807e01c81ce00041e735c916622940832048081073cd724598d1e22941b3000807235c807e45981cd020c4c201f807235580020ce8d6e06c808217a9719073c40e31988a5020c4b201c800235b8bc6141825e091800201c8d6e2f1807e355833a02081e5063c5a206340831578081040c2761ab407f084800201f80720738101089dd8e10d9ebd073cd2235b85ae0734103000807e1688101020dce26d09caa0209c6d084c00201c8d6e460822d050dd3e78d8c3252a410317a8a8901fc0020408142319807e084a33d050c1022048226000807235b886e1db8766339810206b814201d8192095838e0a64227000807235b822d050cd262fb8c5e5e1875a1d9876e0878019040c0022f1800201c8d6e141826101cc1020008cea01c9f36209859634781420899f7204d8eae8868d7a2ad81ae472886e1d9876e4584143000810233a80727cd84162098d1e050406b3138069089c41622f407301c8d8e000810233a82261658c662608d25098c1b25e1422701c80020898982363425700ca265089c0020898072095850636396760958072040818e141425701c822f06b978501cc0722f1800101cc00201c8227168810101cc002040822601c8572040418f058a07901cc002313810206385a2040800221b876e1d98072089c33a207824a18c4073040800233a8d262e38071063c18e5e141b308b9dbe08b8ac26ad414335788a5040c0022f181b20408141087e0223f0831d079cf5e04941cf217850501ad6fe01a4143189814261141b306c8626050971906cc18e06c825e1ac9c5106cc18e189807606c815a836890a279819506cc00206381ae35e8626073807602f81b23ab8c4e17a933239292e206b818e67f9e726de899a2448ec224091d622941cf4e698461909dbe78185ee79c41b379982c277741af39e9dbe51d9e69063c9ba1c99dbd057c62e11d415379c9e066de9e6626681cd04fc13e7cda362412413f1858895048c2fa28d4103396876600240d30d4a231014c9967569ada1359e6900dc9c20408e59000c052000803613b87623644037014822200d800238380d2022a506207a48e74382e215785921d586e267e85ba4f586563d19fa60489b9a6dc9b8a6e187863ea41230488c4238f9e41048de3a1de851d034cc9e592861647f889617084a63228a066c5873e27240530008122137800200d8e0e04f8d920488c9e02b808a05784e212984a20038cca157894e25ea5061d7881e01483fa034925e054415f048808a00080363838412356881e04d815e125874a1d7906e0fe415f000803604880ae022a5063558e0e04f8d9273c80c20038cca157894e25e805203484da27341535e1939a089884504fc122000803616384e635d82e21c0875667e9956355939a34b821e01441230008036327964a18585c20488d9204f876e1d6876612b8cca27b8c8a85487b6207413f1858c9e129889633289ee322412335d84ee18596322258cca2228c8900dc0023608d8a32680361398c5a0488a263344123360803631680021398c9a36282e21d59cc23348a0e33240373628762360800213b964a360800250780367cda3624129326469881e040c33e0fe40373608002592941e00d806f5e1939a611864279c9b7a1829e5d00dcd82000964a5078d5e3268d8a01b841220780363308a0e0678cca14d9cc2307875e10b874a29183fa2ea88f100dd64a5078d5e0588c7a101841283e97864e6810200d84961d7874a0fe906e82b818e1554037592816250797864e681023268cd23148bee7308036003855e14b86a604880f203a813e0fe876a214987d04fe53649941235929ada06b9aa1040cc9a3348c5233281962e09cc202187561d7873e1d286ae0fe83d22d0835e2a0839205d8ed63f5988a419987d03fdd5a6b69e620799e622359e6903ecd966b640bb34b821e6b640a75078d5e10488a5017cc9e942a255003c01e8324003000805e02980760038d9209884f612c964a749934a058886e0658a4e253897a2719dd9029c0027799dbe01784b26ad80a61419de2364886e29380ba0938a1a6d9994e39c40bb309808a02b9db615a8cde1539b660568a5e0659dda25380663ed8849029c00201784fa6ad9dbe12c9d2603f934a08982326d99dde2978d760579de901ec3aa8b69fe9000c05e000807a0988502364407b01780020038d9236084f601d84b25928162403825621b876e1d68766006a1ca1578b8e283897a04f807a00d8e362a0879607d8d32174864e3d39f9239a91ee343400f140805d000c05e12c800225380a63648506286897a022886e1db876602e855e16482ba00340bb0228e9a0b5911d029c05e13e80a502bc1621649051029c05e3318cba0008be212c964a058886e1db87660068a3e2e380ae088818a0618a1a049917e36288b202e99f250b8cf616e8d4e02985564f8923603e8342) (ReplayFast.packedGroup 6 0x86189fe5b28b1a645414300d81760fc8b062f2809e580a18627f95f6420960d048c76a00dc122088809e1f080362df817604181425218b160d9912e06741431f0810636f87ea1fd812634294b63868366393899e42f403705d812205093ce56d8036206886e405a1865528fda41995f5050cb6e1f087ea1fd95ea55c8dbe3868d0a39390b242f9f763fb901a1e291ea58395f627c9f3a8618d5a06a83e6565a20a548413f206a185048c12202789661f0810653641230279601045c3662ef41070aaa52682540ff2e682fe37b821a86240fb2218aea2e682fe37b930e42440d722186cd034cb2a39340c30bd806102ec00a7f18fe5029c3e65f3409f20697cd020c2f637b870d001cb72001407340b8a5501bc90673586d271340678be8e15018c2aa47c403f37ba10100ee1ba62f40372bca20d001cb7a2594003000803a00d803e2078252034400300e803600f8e0e032881e0009fca67596328d88d8e0968756611939a5e1a1be1908061000c03a00d803e2078e0e104800218491820928066126a3d27be874e1d7873e1d2939a5e1805265a8c4e33480066b69e067979e4e03a878652d400735e8eae092939a1c7815a19181263488d1629188ee065808600182321339d89001daa26c29ace6bd81ce6be9aee3128ce2001406700d803a00f800246080ca104a44e7308be630080520cb9785018de6a3829e7500fc06201c803e00e8036032800205684ee1d68766006838612b8d8e2ff898286f819600980860c7406300d803a09384ee1d68386363403f00e84ea00f803a12384b21d984ee137876e006886e00d803a207861e0008d8e260943e000803600e86121878d8e260815a293881e16e855e0188afa29781969078066009808602d8f4e1a5864e07d40632608a2e08183f900fc4c200dc03a00d808200f9a02327999a018a36201b403f00e84ea00dc03e00d8082000809e02e833a4608d7a04880525c6409f0008062020803e027803600e933204f812101fcbe603f403f00d8082018803a104800232799fa129803e35b80a635c80ba4c080523198a6900dc08201880020ce807e04893326118036045407f02080020ce806200e8c9e35b8d7202e933203e807e1d684ae03581c62479ae62359375029d39a35c80b9026cfb23d2407f01f9e69020c09a020806200e800204180c284280a63638982063862d041c09a020803a00091820149786355a226399815d029c75e73c409b00e84ea00e80621048002029939a02e8d72260809a18b40a735591a63578e5e22f8b3e21b80a32ad979d026c5a206740830008d6e3578d7a0208c4e00e8062026939a02e84f218b409b029815d020c4ee00e4063041809a0208106401806200e84120008c9a3139d0230e81060008082027c33a0284083041809a0419006018803a10480023268c4e020a3d280a9cc2394801e00c8df63458ca606840830008c4e00e81064018412020849618b8cea39985a2349853a33b408301897860008c4e00e8c9a3348d7a32a85ba0419006460822210486827309956027826e65a80820fa961a4f98d12262898e25d8ca62468ab62b68afa05d8b7618b8e6681387720d78b220e48db63b5907e409a272384408315785a205486563d19fa611e84ce02041074018002018918200e84123278d6e04199fa68084a6014978629a8d1e34693e5041c00235b80624608d565e1881e097805103fcbfa34940a30489845018c06200e84ee026c7623634083765862a74f4063401803a000806202084de35c8c9e104875a1d9876e00684ae08481c22299f6d020c00235c803a0188d6e3279006088855e34780020ce803a13a84de12c84121d687661db84ae229809e03582b661181c638d92ee6b9808203f40630008d7200e84ea1378d6e3278ce640184b210485ba124848e35586161d9876e006886e2938a3e5868062049988615b8212349898a17c81260888c1e349894e05f81862a5809a3688dae33e84260288f4e1969e761af9e4d028df9e2108e0a7b2409b25399da112828e93b92e60739d866f882a646a406321b8a4e006849216e84ea137900612c8222104855e3478d22345818284c817a09c809a07188762b288ae0289f923a281063688dae055806279a86da75640631948f467e9814206b80621b692226e541af6d79d8275c878614741576a89b0e1af9aed041c55e00687661248412041867a3aa40a33cd8f4e1949e6a7569b7a7819ada79783fe01881561b680a26838efe2f78e61041c48e13a84de12c9f923a281ae3ee8e6e34c81b207381061b690a5073daa269986ba6bb41b37639b020189c5906bdf9236c984a17d8e0a76686da6c3409b0198f4e1949b7a6b680a203f40677e49f9e02682261b69d860198849020cc4a82f407f6e585c678d4073137803b000807201f8d56354808206b803a3478d1a268403b01f80723548d5606b800235c808200e91663518ce68ce41af01c800235b81b206b807e355833a17a971a000807201f8d56)))) (q (q (q (ReplayFast.packedGroup 6 0x2be885902ec00602e92a602e800653587ea00194b250c8ed63f58006448912628088a65388a9a53192fa1d9942102ec0ba03e80061fa936a0d990ee43c87c281c81762e388a637388621bd8a8104fcb8e90c40fb001938102ec15e02e87ea00187c204181761c480fa04f923248b88a62e39a1a373886263b9fea4b4a3025ae413f00187ea1f0810605d871203e94323b58ebe8b3817a27489de04f875635498c505ed4323b890c23b68ea63b58ebe3f58e1a03b87c204181762e38b821fd87ea606823639381aa08ea23610581ae1bd813602a40fb4919242637836650c8ece7dd88a62e39a1a37388626449fea8d9a3025b140bb00183fa1fd87ea1f08b8204181761c48b8e02e80ee03e923248b88a60b19a1a373886260898ee2a0863e277829609040fb03b921a3b58eda3af8ea68b380fa27489de04f8d568fd8eca143863e47d9ac904fd166362a3623978d1a34492125bf40fb74c823606a9326497981d02ed24649098de22982c6686982a06b9912143863e06f83126db409f37a9ae100ddfc2462400703e83f286180ba759817600183ee05e800a4699fc675ea41a02787c200d836204f8b160858dda05d8dbe07093464cd81b24cf41c32c69b56602413f0d88ae22c58362620984e601934261c82fe37b81ca0ed83a100dc0ba03e9d6605d809e001a41a05e9d7a0fca18640089d22b880364c2813e07095264058fea2df87c22c58b260d9812625787ee2cb41c35a18b12876413f02e80fa7598176001817a0029fc675e803602796565a0969a1fba0465ab40fb001817a04f403700d800602e809e1f080fa070855e073836290681e605d8b16514947a4208b1a51c915e4a3413f0029fc604f81c5070c0ba0018036157809e1f081c20739d7a4f7a52a07d41c30c8810607d40fb070800602e803600291a67f1a41a02787c2084821e75983f20fb817686190022b889d203e88ea62040fb0d88b16601984e4d0987207280f9087c36200291a67f1a41a533945652481ca20282fe086c3b23ba8ed20df42130c8945207dc176079dd2e3c941c30019d7a027855e07093ee073c3ee06741c300180360029fc607081c730d8175070c32204fca4e3f9403702e81c205d803600187c204f8106071876a9068d7e36f81ce4a794be2788969073d0822c69295071c1760419d7a906876a045d3f242093e900dc0ba070817628c87ea001a41a0278ae204581c62e681ce0798e1a07da05e0fb915e2cf94ce52e9fc64698886524945637b82fe00d41f71da9299079d4a60fb9361073c55e027822206741c70019d7a027876a4fb41c3157809e7d5943e42d41170019d7a02e809e1f08dbe82582aa3f2901e89b96ad02ec11605e80060fb80b906ccdee0bf838102edd2e02e411705e80060029d7a7f181ce04592c64af92ae86e92c1045c09e05e800675e800a7f181ce07987c290691a608581f6084811606c925a8ae41b3199800a469a41a75e951653f8dc224c89da06f81c2543a1263fd8f667d286d68ff82964458175045c17a0019d7a073809e0029fc6079a41a46981f60848dee08581b254295de55f925a0bf8dc2276880a07081c60454213540959e56a8b9a0da925a2de8e1a24c911a4a193ae28c8207759817507dc00a4699d7a90682167f1950656695ba5718b7a370836a4968e1a24c89da44681c24ec95be7598fe205d41e756995da544a1ba57041cf06c8bd1071caea2219a0a84541c328786723769bb106cc09e7ec417b206817a34e800506bceca12e418f03c88e105ec09e057c7f606741574698b3e5bd411757587ee557410b7d58175035c29642140d30c880ea4cb40373e691e1001c0360fb809e001803674b8b7e05d915e1f08dbe035810a47a883e40490ba03481563768aee04541571f087ea1fd94b60498e1a26d40d3001803674b81761f0809e45780d62df810a47a901242e883e36f82aa03481261fd8dda045c2de05540d334280d205e410b74b817636f8a320fd915e5328a2a8258fca2f2900a5b28aba0f89f1264598e23868115035dd2e05d8dbe28c83f664294da8258fca817900a5b58b420f89f7e64a98be2e580d500dc00600d809e1f093860428ac67d590b67598a1e27f83e64aa937a4e392f60d8a2fe4d487f60498d0a556410b00180362e0809e4e18dbe206a1864de91ea20f90163fa815e2c190024c489d24e38932042a3c22568caa34a96f9057d3864de91ea4078ee220f8dbe2b88a4e1f092aa0aa815e37693520b79c323dc886e4319c0a4c184d270f415f1f087ea057936d05ec83e0aa8a5a7d08399057c3660e6400700d92da74b80364b6915e001809e05d8dda341a3b20fb82de4f3a45a055e19a70c400700d809e1f087ea1fd92da4579d2e001817636f96020498d0a57a95f6386a1fe47a403730d8035054c9fe626414362394da8bf96d5048d2d257d40371f080362c183f205d8bca2b8814204881564658ae227f8152420989a23a96dd055c176027988e23a91965b54153) (ReplayFast.packedGroup 6 0x416f0d898d64c7984503ec7e262940436668f0900cc6fe1c086e28269ff1004c04a00440230249045004c032008804200440db1fba4563898ba609880fa05d80da75583764798b0e53e87721ba86e2396a152439896234a8abe37a81aa05b88fa3548d222a682fa32a830e508a0ee551430f0c3a0ee51892a6538908e531430f4f295924b5960a57c864226a42fb364897a31d42ef11c8735036e22609880da03e81762b882620bb973258e88ea55142ef5918e261fba15237d8f0637a82624a880fa3f9817620783528a982ee1648ec50bbcae238490963dd82d2183968e6048ee661642d3573951e93a9591036c76a1d580d903ec2620b49d5653e877243980f90b4d64688982ee1da87ee915826208288a6207a1522fb8d1e0fa83469448252826a00e009848a94182d10bbc2621dc80db88980d9098c2ee21b9d2e2e182621db87661d687ee038987a1eb852e0be92da4f395d254895967718eee5bd8ebe3a78a390bbc2621db886e58682ee1db8766044ce2604442fb75e82ed044c09604442631db801a1d9886e1fb82622bd8b8674b96f68128e7d0bbc7ee915a22608288a60bb853e347844674b8a123ff42ef08288a6207853e09983f90b4cafe7fb829e29fa09a0b284667c040db00f8e2608292a2854a4560ae881e2b48aca0fe824a09780d907ac03e14ba4221fc86ea1b986e27fc8a8216d8afa07a401391580110b1c33a26442c300f800100ec03a62342af0ab80010afc24622942bb00f86850abc7da049429b65d99f60f341df0f683060f381de4818b623968d5204d836e84c428f5e4904509cc3d605d406742b8065024d38a7fb80922c742631f88001044d1a6044425b0029fc63f441db0768ab62e382573e382532ad8df636641d300291a5044dfc66b88e5a37d8d52076869e24b89be47940970f7a2fa002915a469a2ea7f19ae232ca3021dc8fe637d81d20ee8096102a16a0e28111015ca060948ace0c38055094c1ee7d483c1091c03e2fa844e3479bc5090c7e60a840fb00fa456479a1527cd86ea1b98ab623e8a7a29f8d1e03ea20502ec3de76c80ba285423b49b800108dc7d600040d308880d108ce38223f422f00f845d089c006437421f2d18949017c616017421300f871907dc03e1fe41eb2628c61079c03e48741cf010828d071c4ca4ce41c343a90f506bcc52443419f2e1965905ed9d6127831684e415f1f9800101ac006586403f001806a1fa98fe00f96ea586875621598d503fcaf28ee403f1da806a001961a1fd980200f939a2e087ea63f94f2142921a05d8ed63b68ebe3fa80fe05799228b39961057c06a00187127cf99361e2994103fc00601a87f6600961a2e087ea63f921a3b38f8a3869846478996100fc76a01a80061fd87ea03f984658698fe386980253c875663593224788f923df803e1d98b5903fc766169406b1da806902ecb422ae81e901edfde462403700da0f501cca1a4e9406b1fd8126001806a45b917201c951e22987f61fa807a0f780b20b4815e11586fa0f2817636f919d01ec00601a807254787ea1fd92d620680065798f7a7c895920f295ce143863e05e407301a80064f2806a1fa8006579807a01a800645a916e2bc915a386836a0bc8b9a1f080ba564a3d205380d602a832e5738dea05d960a3088802388a18a81f8a3236f8b726c7851a1458eea19b80fe0ab9f4a4158fde20a888e01c40bb0da90fe884407b001806a1fa95e6001806a1fa839e4b5917244195928f480d657381761d9880214a83a501ac7f6049807a02e87f61fa800652c806a4fe83de0b49f2232c83ca1d9946252699d6290942101ac7ea00194b2386836645687c2067946214388061e38f923e58f7e3bd806a1d5949901ad122456a4ea94c942206a81ca5388a06354a30e3638d8a2508069067c00644887ea52ca3d2035832e52681761d986fa1bc880236f94227689e8a134857e7ba8c4e7bb417b1ff9e09035cd5608080a102ac1f26aa407b02e807a02a80061fa922e342915a1f0810605d80a260880d65ae83de057e2ea8c0a441035c3627958ece3b69f763cfa2d684785da0dc40a335591a6053832e2cf80a102ac07a02e8e1a0d98d0a2538b821f0889281c8ee205d90c23938e0a206915a1fd87ea1d987561bd86de1bc80aa06b8f1e42793e6229849e3139c767269cfa26c9ccd02acd5608080a901ec0ba1fa800603598e600187ea48b807a286815e45687f61fa81ae22987661d586de2f98d1a12882ed01eca1a00187ea48b915a1f083de22996ba01e836281c8175035ce1a0d980061f0a07205d80d605e8a1a057915a01e87661d588a647192121048e76476417b286915a00183de057807a22991da6fb919901ecb8e34688623738079057d1c23558201035c3661f0a07205d8e1a0358006493915a05798326fb96d202ca2ea8c088a61be8441057d15a1bd80a9035c0064938e1a2bc915a2e087c20f796d26fb983203580a902ec0ba1fd894e06740bb1fd80ba04940fb)) (q (ReplayFast.packedGroup 6 0x75e824608281ea083809222941eb1d584b208381fa11c87fe0ae4067004802206c9152091806506cdd7a0018b9e12c88a21dc83f22c191ce2209d662cd8176376a386906a18608a81b236f81e908ac26208f41eb7729e7608a87ca0cc41b356e950a57695de5758dbe06c40a34b695d24f382fe7c7409319090d1019d14e2294023004809200887561d781e9008c09200884b200480a2019823700f823663f40671dc811620698fe49d98d649c98a686ea0465ba81760c1806648140a3024802200480a200f876a000881e0fe82da04d80d31f58e4252c98aa8b480d605d40a30748021024d61a45b91724b5802212c814e0cb91a635580a237d8bea347800a3628d8205d803e1da8c521aa8dbe00093ca2d480d23919b31008c01200887561d7809207ac8a24e698fe0d998a607a94f1024c0221d588a2586402300482fa0bb881a00f84b21dc809260891de61191da6079812811800a229a55205d92a23969ae259c8afe3548ad28bea2ea0a682525e48021024c0920c39399024c4b21dc800a4a88e5a6b88d522ad8ad204d83164d69212631864222981be8e8a2fa32ca2ea0a6a1a2024828e248431704aa0c64da8396231431395496710bec0120bb811609180020be939a611830f19098d612c84724c882b90bec7d648b923222942ef12c92d6573959206d847219082bb770904a67e99d67829e8617e9b7d098c262190957e55da1ba53f42634ab92c686e92bd08fd2c2190957908ad57e1f29575083d1de44e88a507ed14a45188a506dd5ce56487fe579417b57987ca56c416f5739592579887e56c41170058001036d51e57395e686e95b1005c7e207e40130058011007ce0e860401303682261fb801214b87ae036826204587567be868e1cf87ee14b8622056a456353816e347801e1ec8e3a065413b52180324f3411704587ee004852e1eba45603682621dc868a1b885b604e815a3488d1e332920a0839cc2892413b18b8d1e35341171fb801214b80b622080d9004c01203683e6440401300480171fba4ca0364013036826200487561d7a0a60059426552963e8bf9735005c012045813a05e81b6036a0a61d59692036875e1d587ee005803106dc0da0d880ea829875607a981606d8af290d41eb2e087e21a4417b04e811600480da82992f605e8016036418f8bf935105ec1764bfa0a104ec11600480da82987564b6952204e81767d589d256582f203a864206d823e3a88ebe78b413b0bc948a56d41171fb80da00487561d7a0a64f3801600c9485005c75e2e7826228f8af62e19f5681296f627f814a417801500cc1760b7a1cd005c2621fb8b867d5871602f8ffd004c0da44083f209880120058b6a00c81762bd8b867d5a04a5bd89fe1ca81164c1963e0bca2d63bb8ebe27e9769045c17a4a0403355294261cc963d005c0da44083f209887722e787ee005817628f8af62e19f5600ca38681296f63ff814a02fcd7a411401700480da44083f209887721fb81ea00586fe1c086e282687ae5bd8596052822a03a818e0aa9a663919a6d005c1ea03691020048a4e0fc82621dc811608a80ea005813a0aa83263ae9f4a825401712899fa740849e3288d8e005801e2ed80bd04ec7ee411813a239818f311818d08ad2da7d192f507ac0da44083f209887721fb81ea1b885921eb41eb03691020fc80124ff8a4e4aa946606d8642098811607a9d026759b8269284d66d641eb0988a4e44080da0fc87720048116411813a23992aa1fb81ea190946507ad1a2063940603c880a523418f6b68e426ba411704583f20988e96872413b1fba4565bd891632d8cc22d0a09a1a28c55045ca0a2848d222e2887a362910a33c8f39005d392657401303691020fc82621dc87ee9158e268548e5a4a880120ae8ab637a8dfe37d8016082a41a81288a634f8d16113848a3ffa446872808e05d811604e817a7d1a06a58a417b4f494164169419045cb7e0858ec6411a22e2398d7605e81160aa80ea6969a6212d9a5d045c18e04593ed063c36236f91924268ed20e48e4670d9b3208a9bb505ec17a7d1a2ee4ba417b4a7929a4209295005d1028548df637f8dea2b28ab603683f2098877238982ba1fb80124a88e5a915820a906a04a2298d3e345844e3ff848a05da446872808e005872a2878919005d04688b88e635d8212198818e05ea3162b980ea0cd80163ad89d63dd82ee90a95c1063d2ae4b092ba36f80f905ed39e4ef93ba4f0925a063413b4a09f464b740c736aa37902fc04241184be02f80c604e416f14ba29a1888d5a08340fb2028511036c7ee036830e05e80fa05b830e0369d56098877207a817653ca06a635417b1d582f905bc30e03e80da1fb82fa1d59d5653c984609887722d6817a63582f6755826243994f25e1939a19080ea8199ab26518b523a5a43a87240fb03680fa586816e5ba94f28bf82f2629a06607a994505bc7ee036961a1da82f903ec0da09887ee0c3978600080fa1d5816e5ba430f03696190bec0fa) (ReplayFast.packedGroup 6 0x49c818202c407308d806763f98a65baa2fe86e94f21d798d5018c01200c8022018975a1f580660b0975a228973247291c65d387728118271019d1fa0e94063008806200fa32e01887561da803e004803200087d648c80d262a96ba1b29821018c8a2002803200880620f7877203383060f381ee04d8066616921262c83d632b8176027860d019c0225588012077846e480406300291a600280221dc8062033985a62c8dc22ba8cae0629ae239698ba37a8d2a3548e1263181fe4254063002801200c8016008877203392a26b88e5a018836600d8e1a34a818a354831204c968e61f988a3809895018d8de61a96ba6088cae370880a11c9df20e280f900dc8020c64033008803600fa32e58680361d580120e9803e00c80020088e1a3909172573951e0da806202a80d6355960a05d807257f858a862406354795ce56482d23e08f763bd909694c99ba06a81ca57c8aa258240375868f9e58680121d78052008803655892062d08b5e0db903619d816d00dc0121d780d900cc0125794023019802221b9f561db801a1d9875a00d807a004812a62b90b60f9949e0a98fa65a9402300d802202480321d5975100cc022019807a00d809200c80627d583222ec4063024807a0198022004803601887d600c832205d82de0aa94520018dda70a82264c2403300c876a1d5940d00cc00600c9d66509403305480321d79751024c07a00480220198036018836675e91fa58a91b246b87d6024940e51481762bd8b861dc8af290f829605e40931da9d664389721018d73a47e975d00dc06600d886e7d5876e00687661c7807a0018012038812a01883661f186667a4880242d83e62c293fd018d4b661e819500dc07a01980220248036018876a02881762e18af62f083e6215963d028c0c250940631c78772081a0465cd4037024807a019802275e81420bd80a2055917645e806200d81760a58af62e1817b10788a5055c0922158079050c06675e807a0248022028876a21593d1028c0661c781ad024c022004975e0048022019807a75e962e0d880a20c891ba46d871e0248771028d4121da9d665c9a1b605d407b019807a028876e1d6801221b9f561d9812a57440a3019807a21b9f561db801a1d9875a00480a204a90b60f9a1ba548412b2e18a3e2e79d7a0029ae239682520e389262d9896e08740a357a9d7a028407b008807a54c91fa552407b0088066004953601e954a019802244c9136004809302482bd01ed52e86e94f675e9549019c022019807a04a8142004875a62a836600687c60a9921648487662e0a2fe83796a26358002037800a229881a3968cc6111a4be32c41435d38756228978504ac07a00895461d695cd01ec066008801204a81421d9801a0a980360a980162e0a2fe01e98fe00096ba0d7800a2069a41050c2f61c7975a0e987d60188176050800200f881a22682cd050d1ca1ff9786035971904ac0660088012551886e1d9801a0c895e605086660bd961a5798e1a05e8dee28f91721c7800a035812a6b88e5a06d8ad23549e9281f81da206835e8ba872d019c0220198139054d40a1d7972104ec13a1d6876e52640670088012019815221b8766006876e00594b286e93fa00094f2206800a8c0a2fa8ba82566b84153019871e0e994225d683da0c1876a5cc889a81181765e181d28baa02e5c682521ff82e9050e1ba547413b508875e5d340674f280531db954500ed4524bd4023055806600880062e784b20048b8200e87561d7815206383661f5813a03aa0de0a582aa05d8af62e19f560679a0637e9fee395897a014413b1d5818e1f582261d7800604e93fe2bd9f5681289fe4448141063c75e1d581b1054d2aa089818d00ec0662e081560088006004803a05481fa0d987d6089820203aa0de0a582aa05d8af62e19f5646fa03e107870225e8232014c0523ff42031da949e21593fd07ec1520048022019815600e876a08994b603a98ae5af8af20bf89ae81998f28f78175054c0120088066055936e089935e21592f500ec4b21dc83f207e82024739d66400822605d8dda00e96a6811969100eca322748e1a1f583662e0800600e9cee2a78dca0544203759822605d986e8b796bd07ec3f2001936e1f59d6637692fe73b405335e8051063c18e4bd41b300181b242d803261b41b30f994b6065d86e8bf96bd055c02247e819612c8006055419706c802275e8006004820a09188a6011802a10384160658d2216d41eb001881d06cc4b200881af06b8771028d3b64b1950a02881762e19f565bd89fe57592d257740a34ed95ba80e959d019c06606c87561da8022001801243795ea028952106cc066008801208981b24b695ea56d93ce54882f237c948a06e81768f7960d06cc75e57a95b68c48e1a1f295d20eb952106bc0060fc881d019c02200184b2019815720783f23e780931d5800690681564698d560538136387820222f8ab637f80d6345844e8128d8216d848a06b808600987aa0844067019801200881b2))) (q (q (ReplayFast.packedGroup 6 0x14840731578071019c55e0194013004812501fc55e01f41cf1578a9106dc55e3eb41b31579891003c55e00341af157a469069c55e38b41a3157a145067c55e4c5419b1578c7d065c55e35841931578fc1063c55e427418b15793e5061c55e3a64183157a37d05fc55e1c2417b157a04105bc55e06941671579f09056c55e7f94157157a515054c55e33f4143157911d04ec55e8cf4137157998504cc55e86b412f15788c104ac55e808411f1578f31045c55e11a410f157846103ec55e34940ef85181e632f8b8e05940cf1d9886e006855e37980cd035c0625e1404f00481260138012049881a0358fce03640d7035803e001801e62980e358682a653c40d700f801e004812620680d5036c0127cda22634f8551035e02231a402f00b88a5032c02e81340bf00ba0e5024c02e24a405f00b96fd014c02e307402700b8a1a2e38a3e914401f1db802e009805e286876a00a801e2bf88a63468f52364401f014802e0fb801e00981761da802a0178a1a0c8813a5cc8dee1838caa92e88a5014c3ee0078051017c3ee0079785009c76a00983ee00783ea0c880123fc8176551813a5dc97665cca04642097865d6912a5de402700b83ea0048ff22bf83ee007876a1d7802a017802687985220f582760e98a7e0a7a37a2cf8b4202887bd009c02e2bf876a00a875e0fb801e0fa802604782ca0d6a1a202483a5017c02e2bf80121da845a00a83ee0fa812602f85860588fae4f981a23cc90a2023a34a0178a7e0a2a09902fcafe004876a11683ea02f80120498fce06840bf00481f60fb801e0fa811e0b2a1a2024e1525e1405f0078116551401700b8015012c5666a6401f1d7876a00b84b20fa802a0359d56017801e2e9a2268548e262079fe202f804a024810e19e889e8038abe0fb801204981ce0088481024c02e0fa80d6007a2268549f3602f801212c881e7f88df62ad802a229903602440bf2b48026047999619fa1a1012c02e00483ea12c80d6007a2267cd881e7f8a15237d8ab600a88a640d805e0128093411a1a235da37a0f189520688f520b9404b00b801204983ea12ca2262079fe210880928548df62af8e262e9802a043867a227a00e0d2812e00a84b200481263f081ce038a512935a3e23e1401f0fb801e00dc01262982ae586401f02f805e0fb84b20fa8012049801e3fc8fc200d80ca237869e0368c92012815a3cc85629358f861b098a5012c0be004812601784b200780360fb8049036c07e93740cb0fa80123fc83ee12c8126411a0da012c62203b403700493e673c84aa730804a01f824e361401f12c83ea28680da09b801e38380ca7308d8d007c3ea28680da09b818602f805e00a83ee12c801204980ee1898036007a11237680d23e140ef62998461088091036c0d602f805e00a84b20fa810e04ba0da01280e203680120498d6e3c740e300b817e8238a4a061810e19e8a1a00484be0388d921e681cd036c4b204b8a1a363a4e200b8a1a12c805e043812e836804a363862200a817e823830229283ee2f9a0fe32583562b59982611404b0129cf218b40bf12c80127e1405f2a180d61e887921e7802a12c83ea00480da15085460389fe203b826e28693e602f805e4118d7618c405f0179cc236040bf12c80be01f84a903bc02e12c824e45581e21868d8e6568d8a3138d261128a4a2a540bf12c88c202f40e300b834a0a440db12c801202581620ce98763da88b1035c01207d83ee0048126000807b1f98079034c03e001a2a5030e31a15283be7c440bb0048126013c81a3c7404700481f500ac02a02e8006480402b03080ba305802a0118bf61db886e375804e3d6a48653040c303080ba0048126103841210680d2108881a21c40d302e800647140c302e800648480ba1d7881a001801207d9b2e448916e8bf9199013c0120498416103804e00a841a3248f861b082d615840bb030801204980ba033c7de00040c300481263038416103802a0118bf616180c234940bb004812630384161038bf602e85863498c1a08e913d02ec01262440b32cfa325012c76e127402f04d883620c802e49d8012924a222066402f3cb802e36f817500bc0ba02c813600b804a906801249580c3306819102ec0b20018c122fc8dd204d8836302883225389fe004812634991423429e4a7b985667a340b3004812604d883620c926a16c9276413a222459924649489d225a40ab1588c921b08f85028c5a27e6409f2b782f60aa80ee0ca4097166a23d024c63a7579d361799d2101ec7de1f4959d01cca1a3648cc67f940677c28ef9015cb8e0a7403707c81d500cc5323b781be5454023616968e2029811005ce2619e87b9004c012008803221b875a1d9801a1db9d2e01c8b8200580360f78056025813602e98fe53c836689898d619982f64c8a08500dc0160c2807a0d984520a98af242196a21998dee0bd8e1a019a07e035803501ed6ba8bf94b101cdd2e036809658640330088032018c3f607a4033008801200c806201c90d6) (ReplayFast.packedGroup 6 0x389bb9014c04601481f200f8c0637687a20588096206800e017826a7ec8b3a2198ab631aa152038405f00f804e2e3805e0949ae1017c01e0388c69014c792017805205a8136206806e0938d8901bc022068806d014c05e1e4802201d816201487a21e7803e021811e07981a200782b60b78b8e29c881a03e826e21a84068e340fb1408145014c81a017805103ac02201dc81a01b405f7f8805e00f8012059886e2a08b8e653405f206803e004802606587a21e781ae48f886e02b8d8204d826e38a886a2ab805d014c0121e48022364805201d806d028c86e16a409b028809901fc07e00440d700d86fe04f407f1f987d201f409b92b809a7a340a392b85821599e49026c576786409304c8091023d26603a92cd015c38e0158cbd020c792060407f03295e501dcfce068406700782dd018c01e10c405f2e38065009c4fa05e400f00481f21c18dda206800e28f8a4e86f8e6e075802200a85ba01182b60e3808610c812a068827e0a1894e08881da0098a1a375a1b2367805e01881e22b58d8a36488aa18688f65c3406366999aa672842a1088426196809a213400f1c18dda01182ca86f8012007875e1db81a2003813215084aa188405f0a087bd016df366b88ce60174053286804d00dc08a00d401b0048106006403700481161d9810d005c01200580767ec825e06d801e023818a2f18102051a1864618001005c012063808e0629fb201f8126040801631780fa33aa30609d9d2e1d586ea12a803600481260059fb231780fa33a82761d5a30674b80d5005c102004807e7ec801e063808e064818a005819e10c80861b99d2e1d580a212a80361eb8012000961a1f398fd00dcbc68cb87ae0e99046313802d005c102004812601f9fb22f18222063808e064818a020806200d875612a805207080fe7cd801600b800235b8d720168c22012988615b88da07140ff0049fb201880d70049fb22f1808e01f818a04084aa07098d6035918e11c9046092984635b8635014c01201f818a040875612a9fb201881262f1818e33a8162036805231380fd00dc06200787722288035041c0021f69619040c0120498bc67ec801e02381921d9801a1d6812a1a78101020c0821d581f5020c0c61a886ad012c08215e804903fd0465e1404b0129a9d023c08e206803e0049fb2007812a064822e049a0b6008800603f869e591875a03897861089bb903fc81a00f80127ec801e04aa0b601b8021023c03e301808d03ccc5e09da1b21128125032c1ea00c80120fd9fb1031c0ca031822202940cb0328011031c0c6018801e09698a5032c02205795b1031d34e029c0327ec8011027c1a6004408f05b801101ec746031403b922891e33080c900cc0122e2a05e023807a00c8a124b6810a02987e600e408f01e80322e28c1a22092a9020d2f26a7407b0298a0a01e8222284893e2e29f562ee89ea2ac944101ec08200c8b8a2848bba2c1801204287e601e81064ff407b2848b8a2ee8b0601e8012020803202383620df81ba3b39f768d983a20bf949d020c0322e28a127d58bba28281762c18a3201e808202381224f34083545950e4e78082541408f02380322e298ca2208079023c0322e28a125838b820d8801222096f604287e6539809e645407b1d6875601e40332849f5600c8176023801236f81dd023c032306a04a2c18ab69068a1200180f2432929e47080128549d7a085808e4a287e64a4927e07289a503cc01200ca04a2c18ab69069d7a05380fe4f693f206f80f103fe04a2ad814e2c1a41a51680f39068c1a75ea04a2ad814e0858a127d581762e296f600187e636f9ba2865814900ccc1a8128b062ad80f249e8012854814e00c93b644193a903cc0f200ccc1a8128ab62e296f69068a1200180128549d7a053950e4ab950a545821600c87d247440f3306a04a2b68ab62e296f69068a120bc810a854814e2dc8dbe49680f2052883a295900a4079f763a083a20da953603f95d5052e04a3068ab6284801206c80f602c9ae103dcd1a00b40f32848eb101ec0f2054952e4eb80122e28a120019f562ee8a0a56d8dda05d8ab65688c1a8548dbe03d814a01e9b0d054cb8a8178a1204280f200481522e2800629382de3f991fa5f396f655487de07e82b24f341fb6f89a66108932d03cc0122e28a120018c1a5bd9f560b78dda05d80f21f6873903cc14a1f981fa0aa928e502947236f80f26c341fb36f9c29054ca1216a8d020b88d91023cb8a28481520b18162023826907dc6a608440e3008800603841f300f9ffd065c4f606541ef03b9fb1078c1e238a41571e88155078c17239987a211241d72998dd901bc06e2519bd1044d9a666886ba66b402300f800600881d604494827558045077c2aa24e9f4209041130c88022075803e00198a600f81120114023001803e62980460e7800600f80125919f3688995b26168d5200898120d882fe62581ca08641db3468f5286741d700f80065a340cf033801103bc55e03b41d31579079049c55e)) (q (ReplayFast.packedGroup 5 0x380361b88c7201480460198992653400f293800a0288011002c0ca002804e05880020368071002c0160008062346802d001c0a6000800600481620368025001c02a00580320008d1a3448006004800a003803e01780620158976262805a0068022020811a01b804a00e808d008c01600c8022004400f001800e00440231da802100ac006013402300a80f6008406f1f99545001c0a61038006319802f00b8071001c06e00481d2029801202b8006390800901cc026004405b3898059009c02658640070018099006c006006404b001804901bc006033406b0019235019c0062724063001a455017c006676405700180b5014c006826404f001877d011c0061eb4043001881d000c006000403f00189821df4027001815d008c0c60018105000c07e000400f001918d002c002001c006002801207c803e04b807604e400b004803e00180263648166003817e1db800a09e400f00181f200f81660149fe2056808a21b875a2fb809e2a081920118b3e2d090cd002c07204a400720680520048f1e005881a003800a00f806a01080060c8806e3f989822638976530a4120308045001c01600280061f08042262898e008817651496e9008c022003800a0018a762b6a2f65ba4043004881a003800a00194f21db805e5e1400f206807a004804e002803e00180160188086079898a024826a0e380561db875e0d3800e01997860109959024c07a00589820248296013800a09b81aa00780061f0961a5ba94f20a89a6a847406301e801600482822d88b4a00f806203b4093004803e00a808620680be024407b01480b9013c04e0d280de002802200187c2025404f0148012206807a20680120148f1e00f804e3768b8e037800a00880061f0898a377809753c9bde58640833a581cd013c012013800a0348096038835629e8081025c01201485620058b8e530407b0058f1d013c81a014919e004400b004803e00a800a03d8015002c03e0029ae237d8ab601188a201e8ba601480220138186066a00e37680a9013c03e007804e0398fe501ec05200f800a6b8804601e889e0de806200f800a2e981ed020c01e7ec4077005a12e21b406f6cb8045019c03e37880f1014c012014817200581620ce8976263898a02081562aa806e019800e29d4067014801625d898e05c8162055808201b8de22d9803e82d8022019881a044406f00589762638aaa262803e82d9fea03a806701981a1017c0221089c4a008842200186464e6801e) (ReplayFast.packedGroup 2 0x280ca0008012005815a16a8bee1d6800665381921a78045001c0120028016059800e05d8bc600180ca0008042099808a00780b201a8141005c00e05d80ca000800a03586e26538045003c00a2f1800603280020108266)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z314:=zu 6 0 [4,14,22] (by decide)
  have Z317:=zu 6 0 [2,14,22] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z460:=zu 9 0 [8,11,13] (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z470:=zu 9 0 [11,13,1] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z476:=zu 9 0 [13,1,25] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z900:=zu 17 0 [21,25,1] (by decide)
  have Z901:=zu 17 0 [21,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1050:=zu 20 0 [21,28,4] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1270:=zu 24 0 [26,8,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
  have Z1663:=zu 31 1 [29,27,15] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1753:=zl 33 0 [32,35,37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2472:=zu 47 1 [45,43,39] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2744:=zu 53 0 [52,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3069:=zu 59 0 [63,51,43] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3160:=zu 61 0 [60,63,53] (by decide)
  have Z3167:=zu 61 0 [60,53,29] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3401:=zb 8 0 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3455:=zb 13 3 (by decide)
  have Z3456:=zb 13 4 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  intro h16 h60 h62 h64 h70 h78 h88 h92 h95 h96 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u32 := (R u96 (m.sepC 31 (by decide)) 96)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have u63 := (R u64 (R u62 (R u60 (zu 63 0 [62,61,59] (by decide)) 60) 62) 64)
  have u48 := (R u64 (R u62 (R u60 (zu 63 0 [61,59,47] (by decide)) 60) 62) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s29518 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 38 4 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,19,21] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1584,(R (R (zp true [21,47,62] [] 0 0 (by decide)) u48 48) u63 63),Z1584,Z1584⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z165,(zp true [11,14] [16] 1 0 (by decide)),Z165,Z165⟩,⟨(R u92 Z1035 92),(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1877,(zp true [35,37,41] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨Z2734,(R (R (zp false [15,30,54] [] 0 0 (by decide)) u16 16) u95 95),Z2734,Z2734⟩⟩,⟨⟨Z344,(R (zp true [25,47] [16] 1 0 (by decide)) u48 48),Z344,Z344⟩,⟨Z1166,(R (R (zp true [13,37,62] [] 0 0 (by decide)) u63 63) u78 78),Z1166,Z1166⟩,⟨Z2084,(zp false [18,51] [46] 0 1 (by decide)),Z2084,Z2084⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [7,19,47] [] 0 0 (by decide)) u48 48),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u92 Z1348 92),(zp true [19,21,38] [] 0 0 (by decide)),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨bk107.2.1.2.2.2.1,(zp false [3,29,51] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(m.conC 4 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z921,(zp true [11,21,41] [] 0 0 (by decide)),Z921,Z921⟩,⟨Z1753,(R (zp true [22,41,62] [] 0 0 (by decide)) u63 63),Z1753,Z1753⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z190,(R (zp true [13,25] [32] 0 1 (by decide)) u78 78),Z190,Z190⟩,⟨Z1082,(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),Z1082,Z1082⟩,⟨bk109.1.1.2.2.2.2,(R (R (zp true [38,47,62] [] 0 0 (by decide)) u48 48) u63 63),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u120 Z2817 120),(R (zp false [17,20,30] [] 0 0 (by decide)) u95 95),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),(R (zp true [35,47] [16] 1 0 (by decide)) u48 48),(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨Z1207,(zp true [14,21,22] [] 0 0 (by decide)),Z1207,Z1207⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [39,57] [40] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u64 (R u62 Z3171 62) 64),(zp false [20,29,57] [] 0 0 (by decide)),(R u64 (R u62 Z3171 62) 64),(R u64 (R u62 Z3171 62) 64)⟩⟩,⟨⟨(R u92 Z599 92),(zp true [7,25,37] [] 0 0 (by decide)),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 Z1389 92),(zp true [19,26,37] [] 0 0 (by decide)),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨bk109.1.2.2.1.2,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 22 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 54 2 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z958,(R (zp true [11,25,47] [] 0 0 (by decide)) u48 48),Z958,Z958⟩,⟨Z1784,(zp true [25,37,38] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R u70 Z285 70),(zp true [14,25] [32] 0 1 (by decide)),(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1110,(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),Z1110,Z1110⟩,⟨(R u70 Z1985 70),(zp false [6,20] [46] 0 1 (by decide)),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (zp false [17,29,30] [] 0 0 (by decide)) u95 95),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [7,11,19] [] 0 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1280,(zp true [14,25,37] [] 0 0 (by decide)),Z1280,Z1280⟩,⟨Z2206,(R (R (zp false [3,15,30] [] 0 0 (by decide)) u16 16) u95 95),Z2206,Z2206⟩,⟨Z3339,(R (R (zp false [23,30,53] [] 0 0 (by decide)) u88 88) u95 95),Z3339,Z3339⟩⟩,⟨⟨(R Z665 u78 78),(R (zp true [7,37,47] [] 0 0 (by decide)) u48 48),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1471,(R (zp true [19,41,62] [] 0 0 (by decide)) u63 63),Z1471,Z1471⟩,⟨(R u62 bk45.2.2.1.2.1 62),(R (zp false [6,23,51] [] 0 0 (by decide)) u88 88),(R u62 bk45.2.2.1.2.1 62),(R u62 bk45.2.2.1.2.1 62)⟩,(zb 26 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 61 5 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z995,(zp true [11,35,41] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1844,(zp true [26,38,41] [] 0 0 (by decide)),Z1844,Z1844⟩,⟨(R u120 Z2666 120),(R (R (zp false [15,23,54] [] 0 0 (by decide)) u16 16) u88 88),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z314,(zp true [19,41] [32] 0 1 (by decide)),Z314,Z314⟩,⟨Z1150,(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),Z1150,Z1150⟩,⟨Z2044,(R (zp false [15,33] [40] 0 0 (by decide)) u16 16),Z2044,Z2044⟩,⟨(R u62 (R u60 Z2959 60) 62),(R (R (zp false [18,23,30] [] 0 0 (by decide)) u88 88) u95 95),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z489,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),Z489,Z489⟩,⟨Z1317,(zp true [14,35,41] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨bk107.1.2.2.1.1,(zp false [3,18,51] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3436,(zp false [29,33,53] [] 0 0 (by decide)),Z3436,Z3436⟩⟩,⟨⟨Z772,(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),Z772,Z772⟩,⟨Z1519,(R (zp true [21,26,47] [] 0 0 (by decide)) u48 48),Z1519,Z1519⟩,⟨(R Z2484 u128 128),(R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u88 88),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(zb 34 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 41 2 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,19,28] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R (R Z1596 u32 32) u63 63),(R (zp true [22,25,47] [] 0 0 (by decide)) u48 48),(R (R Z1596 u32 32) u63 63),(R (R Z1596 u32 32) u63 63)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [9,24,30] [] 0 0 (by decide)) u95 95),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z173,(zp true [11,35] [32] 0 1 (by decide)),Z173,Z173⟩,⟨Z1045,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),Z1045,Z1045⟩,⟨Z1883,(R (zp true [35,38,47] [] 0 0 (by decide)) u48 48),Z1883,Z1883⟩,⟨(R u120 Z2763 120),(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z349,(R (zp true [26,47] [16] 1 0 (by decide)) u48 48),Z349,Z349⟩,⟨Z1186,(R (R (zp true [13,41,47] [] 0 0 (by decide)) u48 48) u78 78),Z1186,Z1186⟩,⟨(R u120 Z2089 120),(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u60 (R Z3076 u28 28) 60),(R (zp false [20,23,51] [] 0 0 (by decide)) u88 88),(R u60 (R Z3076 u28 28) 60),(R u60 (R Z3076 u28 28) 60)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [7,21,28] [] 0 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1352,(zp true [19,22,35] [] 0 0 (by decide)),Z1352,Z1352⟩,⟨bk45.1.2.2.2.2.2,(R (zp false [3,30,39] [] 0 0 (by decide)) u95 95),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 48 2 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z928,(zp true [11,22,35] [] 0 0 (by decide)),Z928,Z928⟩,⟨Z1768,(zp true [25,26,38] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z194,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),Z194,Z194⟩,⟨Z1091,(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),Z1091,Z1091⟩,⟨Z1949,(zp false [3,17] [40] 1 0 (by decide)),Z1949,Z1949⟩,⟨(R u120 Z2821 120),(zp false [17,20,57] [] 0 0 (by decide)),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z384,(R (zp true [37,47] [32] 0 1 (by decide)) u48 48),Z384,Z384⟩,⟨(R Z1224 u56 56),(zp true [14,21,35] [] 0 0 (by decide)),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2175,(R (zp false [3,6,30] [] 0 0 (by decide)) u95 95),Z2175,Z2175⟩,⟨(R Z3258 u128 128),(R (R (zp false [23,24,30] [] 0 0 (by decide)) u88 88) u95 95),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u92 Z608 92),(R (zp true [7,25,62] [] 0 0 (by decide)) u63 63),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R Z1412 u95 95),(R (zp true [19,26,62] [] 0 0 (by decide)) u63 63),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨bk109.1.2.2.1.1,(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 23 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(m.conC 2 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z968,(zp true [11,26,37] [] 0 0 (by decide)),Z968,Z968⟩,⟨Z1807,(zp true [25,38,41] [] 0 0 (by decide)),Z1807,Z1807⟩,⟨bk113.2.1.2.2.1,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R (R u70 Z294 70) u78 78),(zp true [14,38] [32] 0 1 (by decide)),(R (R u70 Z294 70) u78 78),(R (R u70 Z294 70) u78 78)⟩,⟨(R u70 Z1127 70),(R (R (zp true [13,22,47] [] 0 0 (by decide)) u48 48) u78 78),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1990,(zp false [6,29] [46] 0 1 (by decide)),Z1990,Z1990⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(zp false [17,29,53] [] 0 0 (by decide)),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨Z455,(zp true [7,11,28] [] 0 0 (by decide)),Z455,Z455⟩,⟨Z1299,(R (zp true [14,25,62] [] 0 0 (by decide)) u63 63),Z1299,Z1299⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3359,(R (zp false [24,29,30] [] 0 0 (by decide)) u95 95),Z3359,Z3359⟩⟩,⟨⟨(R (R Z695 u6 6) u16 16),(R (zp true [7,41,47] [] 0 0 (by decide)) u48 48),(R (R Z695 u6 6) u16 16),(R (R Z695 u6 6) u16 16)⟩,⟨Z1497,(zp true [21,22,37] [] 0 0 (by decide)),Z1497,Z1497⟩,⟨(R (R Z2381 u78 78) u126 126),(zp false [6,29,39] [] 0 0 (by decide)),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,(zb 28 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (zp true [7,13] [16] 1 0 (by decide)) u78 78),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1002,(zp true [11,37,41] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1852,(R (zp true [26,41,62] [] 0 0 (by decide)) u63 63),Z1852,Z1852⟩,⟨(R Z2678 u124 124),(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z328,(R (zp true [21,47] [32] 0 1 (by decide)) u48 48),Z328,Z328⟩,⟨Z1154,(R (R (zp true [13,26,62] [] 0 0 (by decide)) u63 63) u78 78),Z1154,Z1154⟩,⟨Z2049,(R (zp false [15,57] [40] 0 0 (by decide)) u16 16),Z2049,Z2049⟩,⟨(R (R Z2993 u124 124) u126 126),(zp false [18,24,57] [] 0 0 (by decide)),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z505,(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),Z505,Z505⟩,⟨Z1327,(R (zp true [14,37,47] [] 0 0 (by decide)) u48 48),Z1327,Z1327⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [3,20,30] [] 0 0 (by decide)) u95 95),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3452,(zp false [29,39,57] [] 0 0 (by decide)),Z3452,Z3452⟩⟩,⟨⟨(R Z776 u95 95),(zp true [11,14,19] [] 0 0 (by decide)),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R u62 Z1528 62),(R (zp true [21,28,47] [] 0 0 (by decide)) u48 48),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨bk49.1.1.1.2.1,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 35 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 42 0 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z894,(R (zp true [11,19,47] [] 0 0 (by decide)) u48 48),Z894,Z894⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [22,28,47] [] 0 0 (by decide)) u48 48),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2522,(zp false [9,29,51] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨Z179,(R (zp true [11,47] [16] 1 0 (by decide)) u48 48),Z179,Z179⟩,⟨Z1064,(R (R (zp true [13,14,62] [] 0 0 (by decide)) u63 63) u78 78),Z1064,Z1064⟩,⟨Z1887,(R (R (zp true [35,47,62] [] 0 0 (by decide)) u48 48) u63 63),Z1887,Z1887⟩,⟨(R u120 Z2776 120),(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z353,(zp true [28,37] [32] 0 1 (by decide)),Z353,Z353⟩,⟨(R (R Z1195 u88 88) u95 95),(zp true [14,19,22] [] 0 0 (by decide)),(R (R Z1195 u88 88) u95 95),(R (R Z1195 u88 88) u95 95)⟩,⟨Z2093,(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),Z2093,Z2093⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [20,24,30] [] 0 0 (by decide)) u95 95),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z565,(R (zp true [7,21,47] [] 0 0 (by decide)) u48 48),Z565,Z565⟩,⟨Z1371,(zp true [19,25,26] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk45.1.2.1.2.2.2,(zp false [3,39,51] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(zb 18 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 51 4 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z932,(R (zp true [11,22,47] [] 0 0 (by decide)) u48 48),Z932,Z932⟩,⟨Z1774,(zp true [25,28,38] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨bk113.1.2.2.2.1,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨Z1096,(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),Z1096,Z1096⟩,⟨(R Z1967 u6 6),(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2831,(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),Z2831,Z2831⟩⟩,⟨⟨(R u70 Z392 70),(R (zp true [38,62] [32] 0 1 (by decide)) u63 63),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1254,(R (zp true [14,21,47] [] 0 0 (by decide)) u48 48),Z1254,Z1254⟩,⟨Z2179,(R (zp false [3,9,23] [] 0 0 (by decide)) u88 88),Z2179,Z2179⟩,⟨Z3317,(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),Z3317,Z3317⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [7,28,37] [] 0 0 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R u92 Z1447 92),(zp true [19,35,41] [] 0 0 (by decide)),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨bk109.2.1.2.1.1,(R (zp false [6,17,30] [] 0 0 (by decide)) u95 95),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 25 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(m.conC 8 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z984,(zp true [11,28,35] [] 0 0 (by decide)),Z984,Z984⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [25,41,62] [] 0 0 (by decide)) u63 63),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R (R u70 Z298 70) u78 78),(zp true [19,21] [16] 1 0 (by decide)),(R (R u70 Z298 70) u78 78),(R (R u70 Z298 70) u78 78)⟩,⟨(R u70 Z1131 70),(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2018,(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),Z2018,Z2018⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [17,30,57] [] 0 0 (by decide)) u95 95),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z470,(zp true [7,11,41] [] 0 0 (by decide)),Z470,Z470⟩,⟨Z1305,(R (zp true [14,26,47] [] 0 0 (by decide)) u48 48),Z1305,Z1305⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,17,29] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3394,(R (zp false [24,30,53] [] 0 0 (by decide)) u95 95),Z3394,Z3394⟩⟩,⟨⟨(R Z746 u16 16),(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1501,(R (zp true [21,22,62] [] 0 0 (by decide)) u63 63),Z1501,Z1501⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [6,29,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 30 3 (by decide))⟩⟩,⟨⟨⟨Z146,(zp true [7,28] [32] 0 1 (by decide)),Z146,Z146⟩,⟨Z1018,(R (zp true [11,38,47] [] 0 0 (by decide)) u48 48),Z1018,Z1018⟩,⟨Z1859,(R (zp true [28,35,62] [] 0 0 (by decide)) u63 63),Z1859,Z1859⟩,⟨bk49.2.2.1.2.1,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z332,(R (zp true [22,62] [16] 1 0 (by decide)) u63 63),Z332,Z332⟩,⟨Z1158,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z1158,Z1158⟩,⟨Z2062,(zp false [17,29] [40] 1 0 (by decide)),Z2062,Z2062⟩,⟨(R Z2997 u126 126),(zp false [18,29,51] [] 0 0 (by decide)),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z509,(zp true [7,14,21] [] 0 0 (by decide)),Z509,Z509⟩,⟨(R u92 Z1335 92),(R (zp true [14,41,47] [] 0 0 (by decide)) u48 48),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u60 bk43.2.1.2.2.1.1 60),(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),(R u60 bk43.2.1.2.2.1.1 60),(R u60 bk43.2.1.2.2.1.1 60)⟩,⟨Z3458,(zp false [29,53,54] [] 0 0 (by decide)),Z3458,Z3458⟩⟩,⟨⟨Z812,(zp true [11,14,26] [] 0 0 (by decide)),Z812,Z812⟩,⟨(R u62 Z1538 62),(R (zp true [21,35,62] [] 0 0 (by decide)) u63 63),(R u62 Z1538 62),(R u62 Z1538 62)⟩,⟨(R u49 Z2505 49),(zp false [9,17,29] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 37 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 42 5 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z905,(zp true [11,21,28] [] 0 0 (by decide)),Z905,Z905⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [22,37,47] [] 0 0 (by decide)) u48 48),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.1.2.1,(zp false [9,33,57] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z186,(R (zp true [13,19] [16] 1 0 (by decide)) u78 78),Z186,Z186⟩,⟨Z1071,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z1071,Z1071⟩,⟨bk45.1.1.2.2.1,(R (zp true [37,41,62] [] 0 0 (by decide)) u63 63),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R Z2810 u56 56),(zp false [17,18,57] [] 0 0 (by decide)),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z372,(R (zp true [28,47] [32] 0 1 (by decide)) u48 48),Z372,Z372⟩,⟨(R (R Z1199 u88 88) u95 95),(zp true [14,19,38] [] 0 0 (by decide)),(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [29,53] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R Z3153 u126 126),(zp false [20,29,39] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R Z589 u28 28),(R (zp true [7,22,47] [] 0 0 (by decide)) u48 48),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1383 u28 28),(R (zp true [19,25,47] [] 0 0 (by decide)) u48 48),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk109.1.2.2.2.2.2,(zp false [3,53,57] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 53 2 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z941,(zp true [11,25,35] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1779,(zp true [25,35,37] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.1.2.1.2.1,(R (R (zp false [15,18,30] [] 0 0 (by decide)) u16 16) u95 95),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (R (zp true [13,47] [32] 0 1 (by decide)) u48 48) u78 78),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1102,(R (R (zp true [13,21,62] [] 0 0 (by decide)) u63 63) u78 78),Z1102,Z1102⟩,⟨(R u70 Z1976 70),(zp false [3,39] [40] 1 0 (by decide)),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u120 Z2869 120),(zp false [17,24,29] [] 0 0 (by decide)),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z406,(R (R (zp true [47,62] [16] 1 0 (by decide)) u48 48) u63 63),Z406,Z406⟩,⟨Z1270,(R (zp true [14,22,47] [] 0 0 (by decide)) u48 48),Z1270,Z1270⟩,⟨Z2202,(zp false [3,9,57] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨Z3325,(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),Z3325,Z3325⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,35,41] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R (R u92 Z1463 92) u124 124),(R (zp true [19,37,47] [] 0 0 (by decide)) u48 48),(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨(R u62 bk45.2.1.2.2.2.1 62),(zp false [6,20,29] [] 0 0 (by decide)),(R u62 bk45.2.1.2.2.2.1 62),(R u62 bk45.2.1.2.2.2.1 62)⟩,(zb 25 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 61 0 (by decide)),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨Z989,(R (zp true [11,28,47] [] 0 0 (by decide)) u48 48),Z989,Z989⟩,⟨Z1838,(R (zp true [26,35,47] [] 0 0 (by decide)) u48 48),Z1838,Z1838⟩,⟨(R Z2651 u56 56),(R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z307,(zp true [19,26] [32] 0 1 (by decide)),Z307,Z307⟩,⟨(R u70 Z1141 70),(R (R (zp true [13,25,47] [] 0 0 (by decide)) u48 48) u78 78),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z2025,(R (zp false [15,29] [40] 0 0 (by decide)) u16 16),Z2025,Z2025⟩,⟨Z2942,(zp false [18,20,24] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z475,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),Z475,Z475⟩,⟨Z1313,(zp true [14,28,38] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3417,(R (zp false [29,30,54] [] 0 0 (by decide)) u95 95),Z3417,Z3417⟩⟩,⟨⟨Z750,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z750,Z750⟩,⟨(R Z1514 u95 95),(R (zp true [21,25,47] [] 0 0 (by decide)) u48 48),(R Z1514 u95 95),(R Z1514 u95 95)⟩,⟨Z2476,(zp false [6,39,57] [] 0 0 (by decide)),Z2476,Z2476⟩,(zb 33 1 (by decide))⟩⟩,⟨⟨⟨Z160,(R (zp true [7,47] [32] 0 1 (by decide)) u48 48),Z160,Z160⟩,⟨Z1025,(R (R (zp true [11,47,62] [] 0 0 (by decide)) u48 48) u63 63),Z1025,Z1025⟩,⟨Z1869,(R (zp true [28,38,62] [] 0 0 (by decide)) u63 63),Z1869,Z1869⟩,⟨bk113.2.2.1.2.2.2,(R (R (zp false [15,30,33] [] 0 0 (by decide)) u16 16) u95 95),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z336,(zp true [25,38] [32] 0 1 (by decide)),Z336,Z336⟩,⟨Z1162,(R (R (zp true [13,35,47] [] 0 0 (by decide)) u48 48) u78 78),Z1162,Z1162⟩,⟨Z2080,(zp false [17,53] [46] 0 1 (by decide)),Z2080,Z2080⟩,⟨bk43.2.2.1.2.2.2,(R (zp false [18,30,51] [] 0 0 (by decide)) u95 95),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [7,14,41] [] 0 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u92 Z1344 92),(zp true [19,21,25] [] 0 0 (by decide)),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u60 bk43.2.2.1.1.1 60),(zp false [3,24,39] [] 0 0 (by decide)),(R u60 bk43.2.2.1.1.1 60),(R u60 bk43.2.2.1.1.1 60)⟩,⟨Z3464,(zp false [33,39,53] [] 0 0 (by decide)),Z3464,Z3464⟩⟩,⟨⟨(R u96 Z822 96),(zp true [11,14,38] [] 0 0 (by decide)),(R u96 Z822 96),(R u96 Z822 96)⟩,⟨Z1550,(R (zp true [21,38,47] [] 0 0 (by decide)) u48 48),Z1550,Z1550⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 38 5 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,19,22] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1586,(zp true [22,25,37] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk113.1.2.1.1.1,(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z166,(zp true [11,14] [32] 0 1 (by decide)),Z166,Z166⟩,⟨(R Z1038 u88 88),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1879,(R (zp true [35,37,47] [] 0 0 (by decide)) u48 48),Z1879,Z1879⟩,⟨Z2744,(R (R (zp false [15,30,57] [] 0 0 (by decide)) u16 16) u95 95),Z2744,Z2744⟩⟩,⟨⟨Z346,(R (zp true [25,47] [32] 0 0 (by decide)) u48 48),Z346,Z346⟩,⟨Z1167,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1167,Z1167⟩,⟨(R u120 Z2085 120),(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R Z3047 u124 124),(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [7,19,62] [] 0 0 (by decide)) u63 63),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u92 Z1349 92),(zp true [19,21,41] [] 0 0 (by decide)),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨bk107.2.1.2.2.1.2,(zp false [3,29,53] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(m.conC 10 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z922,(R (zp true [11,21,47] [] 0 0 (by decide)) u48 48),Z922,Z922⟩,⟨Z1754,(R (R (zp true [22,47,62] [] 0 0 (by decide)) u48 48) u63 63),Z1754,Z1754⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z191,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),Z191,Z191⟩,⟨Z1083,(R (R (zp true [13,19,47] [] 0 0 (by decide)) u48 48) u78 78),Z1083,Z1083⟩,⟨bk109.1.1.2.2.2.1,(R (R (zp true [41,47,62] [] 0 0 (by decide)) u48 48) u63 63),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u120 Z2818 120),(zp false [17,20,39] [] 0 0 (by decide)),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u70 Z380 70),(R (zp true [35,47] [32] 0 1 (by decide)) u48 48),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1213,(zp true [14,21,25] [] 0 0 (by decide)),Z1213,Z1213⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u64 (R u62 Z3173 62) 64),(R (zp false [20,30,53] [] 0 0 (by decide)) u95 95),(R u64 (R u62 Z3173 62) 64),(R u64 (R u62 Z3173 62) 64)⟩⟩,⟨⟨(R u92 Z603 92),(zp true [7,25,38] [] 0 0 (by decide)),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u92 Z1390 92),(zp true [19,26,38] [] 0 0 (by decide)),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk109.2.1.1.2.1,(R (R (zp false [6,15,30] [] 0 0 (by decide)) u16 16) u95 95),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zb 23 0 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(m.conC 3 (by decide)),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z959,(R (zp true [11,25,62] [] 0 0 (by decide)) u63 63),Z959,Z959⟩,⟨bk43.1.1.2.1.2.2,(zp true [25,37,41] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.1.1.2.1,(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u88 88),bk49.2.1.1.2.1,bk49.2.1.1.2.1⟩⟩,⟨⟨(R u70 Z286 70),(zp true [14,28] [32] 0 1 (by decide)),(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1113,(R (zp true [13,22,37] [] 0 0 (by decide)) u78 78),Z1113,Z1113⟩,⟨(R u70 Z1987 70),(R (zp false [6,23] [46] 0 1 (by decide)) u88 88),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R u120 (R Z2889 u88 88) 120),(zp false [17,29,33] [] 0 0 (by decide)),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [7,11,21] [] 0 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1286,(zp true [14,25,38] [] 0 0 (by decide)),Z1286,Z1286⟩,⟨bk43.1.2.2.2.2.1,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨Z3351,(R (R (zp false [23,30,54] [] 0 0 (by decide)) u88 88) u95 95),Z3351,Z3351⟩⟩,⟨⟨(R (R Z692 u6 6) u16 16),(R (zp true [7,37,62] [] 0 0 (by decide)) u63 63),(R (R Z692 u6 6) u16 16),(R (R Z692 u6 6) u16 16)⟩,⟨Z1477,(R (R (zp true [19,47,62] [] 0 0 (by decide)) u48 48) u63 63),Z1477,Z1477⟩,⟨bk109.2.2.1.1.1,(zp false [6,24,29] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 26 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(m.conC 6 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z996,(R (zp true [11,35,47] [] 0 0 (by decide)) u48 48),Z996,Z996⟩,⟨Z1847,(R (zp true [26,38,47] [] 0 0 (by decide)) u48 48),Z1847,Z1847⟩,⟨(R u120 Z2667 120),(R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z317,(R (zp true [19,47] [16] 1 0 (by decide)) u48 48),Z317,Z317⟩,⟨Z1151,(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),Z1151,Z1151⟩,⟨Z2046,(R (zp false [15,33] [46] 0 0 (by decide)) u16 16),Z2046,Z2046⟩,⟨(R u60 Z2962 60),(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z495,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),Z495,Z495⟩,⟨Z1324,(R (zp true [14,35,47] [] 0 0 (by decide)) u48 48),Z1324,Z1324⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,18,57] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3437,(zp false [29,33,54] [] 0 0 (by decide)),Z3437,Z3437⟩⟩,⟨⟨(R Z773 u95 95),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1525,(R (zp true [21,26,62] [] 0 0 (by decide)) u63 63),Z1525,Z1525⟩,⟨(R Z2485 u128 128),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,(zb 34 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 41 3 (by decide)),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [11,19,37] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R (R Z1597 u32 32) u63 63),(R (zp true [22,25,62] [] 0 0 (by decide)) u63 63),(R (R Z1597 u32 32) u63 63),(R (R Z1597 u32 32) u63 63)⟩,⟨bk113.1.2.1.1.2.1,(zp false [9,24,57] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z176,(zp true [11,37] [32] 0 1 (by decide)),Z176,Z176⟩,⟨Z1050,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z1050,Z1050⟩,⟨Z1884,(R (zp true [35,38,62] [] 0 0 (by decide)) u63 63),Z1884,Z1884⟩,⟨(R u120 Z2764 120),(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z350,(R (zp true [26,47] [32] 0 1 (by decide)) u48 48),Z350,Z350⟩,⟨Z1187,(R (R (zp true [13,41,62] [] 0 0 (by decide)) u63 63) u78 78),Z1187,Z1187⟩,⟨Z2090,(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),Z2090,Z2090⟩,⟨Z3105,(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),Z3105,Z3105⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [7,21,35] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1353,(zp true [19,22,38] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [3,30,54] [] 0 0 (by decide)) u95 95),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 48 4 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z929,(zp true [11,22,37] [] 0 0 (by decide)),Z929,Z929⟩,⟨Z1769,(zp true [25,26,41] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨bk113.1.2.1.2.2.2,(R (R (zp false [15,17,30] [] 0 0 (by decide)) u16 16) u95 95),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1093,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z1093,Z1093⟩,⟨Z1955,(zp false [3,17] [46] 0 1 (by decide)),Z1955,Z1955⟩,⟨(R u120 Z2822 120),(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z386,(R (zp true [37,62] [32] 0 1 (by decide)) u63 63),Z386,Z386⟩,⟨(R (R Z1225 u32 32) u56 56),(zp true [14,21,37] [] 0 0 (by decide)),(R (R Z1225 u32 32) u56 56),(R (R Z1225 u32 32) u56 56)⟩,⟨Z2176,(zp false [3,6,39] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨(R (R Z3260 u95 95) u128 128),(R (zp false [23,24,53] [] 0 0 (by decide)) u88 88),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨(R u92 Z611 92),(zp true [7,26,41] [] 0 0 (by decide)),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u96 (R u92 Z1440 92) 96),(zp true [19,28,41] [] 0 0 (by decide)),(R u96 (R u92 Z1440 92) 96),(R u96 (R u92 Z1440 92) 96)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 59 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z979,(zp true [11,26,41] [] 0 0 (by decide)),Z979,Z979⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [25,38,47] [] 0 0 (by decide)) u48 48),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨(R (R u70 Z295 70) u78 78),(zp true [14,41] [32] 0 1 (by decide)),(R (R u70 Z295 70) u78 78),(R (R u70 Z295 70) u78 78)⟩,⟨Z1128,(R (R (zp true [13,22,62] [] 0 0 (by decide)) u63 63) u78 78),Z1128,Z1128⟩,⟨Z1996,(R (zp false [6,30] [40] 0 0 (by decide)) u95 95),Z1996,Z1996⟩,⟨Z2893,(zp false [17,29,54] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨Z459,(zp true [7,11,35] [] 0 0 (by decide)),Z459,Z459⟩,⟨Z1301,(zp true [14,26,28] [] 0 0 (by decide)),Z1301,Z1301⟩,⟨bk43.1.2.2.1.2.1,(zp false [3,17,18] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z3388,(zp false [24,29,53] [] 0 0 (by decide)),Z3388,Z3388⟩⟩,⟨⟨(R Z696 u6 6),(R (zp true [7,41,62] [] 0 0 (by decide)) u63 63),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1498,(zp true [21,22,38] [] 0 0 (by decide)),Z1498,Z1498⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [6,29,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 28 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1005,(R (zp true [11,37,47] [] 0 0 (by decide)) u48 48),Z1005,Z1005⟩,⟨Z1853,(R (R (zp true [26,47,62] [] 0 0 (by decide)) u48 48) u63 63),Z1853,Z1853⟩,⟨Z2681,(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),Z2681,Z2681⟩⟩,⟨⟨Z329,(zp true [22,38] [16] 1 0 (by decide)),Z329,Z329⟩,⟨Z1155,(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),Z1155,Z1155⟩,⟨Z2050,(zp false [17,18] [46] 0 1 (by decide)),Z2050,Z2050⟩,⟨(R (R Z2994 u124 124) u126 126),(R (zp false [18,29,30] [] 0 0 (by decide)) u95 95),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z506 u78 78),(R (R (zp true [7,13,47] [] 0 0 (by decide)) u48 48) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1330 u28 28),(R (zp true [14,37,62] [] 0 0 (by decide)) u63 63),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u107 Z2241 107),(zp false [3,20,39] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3454,(zp false [29,51,53] [] 0 0 (by decide)),Z3454,Z3454⟩⟩,⟨⟨Z808,(zp true [11,14,21] [] 0 0 (by decide)),Z808,Z808⟩,⟨(R u62 Z1529 62),(R (zp true [21,28,62] [] 0 0 (by decide)) u63 63),(R u62 Z1529 62),(R u62 Z1529 62)⟩,⟨bk49.1.1.2.1.2.1,(zp false [9,17,20] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 35 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 42 2 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z900,(R (zp true [11,19,62] [] 0 0 (by decide)) u63 63),Z900,Z900⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [22,35,41] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk49.1.2.1.2.2.2,(zp false [9,29,53] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z180,(R (zp true [11,47] [32] 0 1 (by decide)) u48 48),Z180,Z180⟩,⟨Z1065,(R (zp true [13,19,21] [] 0 0 (by decide)) u78 78),Z1065,Z1065⟩,⟨Z1888,(zp true [37,38,41] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R Z2785 u126 126),(zp false [17,18,29] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z359,(zp true [28,38] [32] 0 1 (by decide)),Z359,Z359⟩,⟨(R (R Z1196 u88 88) u95 95),(zp true [14,19,25] [] 0 0 (by decide)),(R (R Z1196 u88 88) u95 95),(R (R Z1196 u88 88) u95 95)⟩,⟨(R u120 Z2094 120),(R (zp false [23,53] [46] 0 1 (by decide)) u88 88),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨bk109.2.2.2.2.1,(zp false [20,24,53] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (zp true [7,21,62] [] 0 0 (by decide)) u63 63),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1378,(zp true [19,25,28] [] 0 0 (by decide)),Z1378,Z1378⟩,⟨bk45.1.2.1.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 18 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 51 5 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z933,(R (zp true [11,22,62] [] 0 0 (by decide)) u63 63),Z933,Z933⟩,⟨Z1775,(zp true [25,28,41] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨Z1097,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),Z1097,Z1097⟩,⟨(R Z1968 u6 6),(zp false [3,29] [40] 0 0 (by decide)),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨Z2833,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),Z2833,Z2833⟩⟩,⟨⟨(R u70 Z394 70),(R (zp true [41,47] [16] 1 0 (by decide)) u48 48),(R u70 Z394 70),(R u70 Z394 70)⟩,⟨Z1255,(R (zp true [14,21,62] [] 0 0 (by decide)) u63 63),Z1255,Z1255⟩,⟨Z2197,(zp false [3,9,29] [] 0 0 (by decide)),Z2197,Z2197⟩,⟨Z3318,(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),Z3318,Z3318⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [7,28,41] [] 0 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R u96 (R u92 Z1450 92) 96),(R (zp true [19,35,47] [] 0 0 (by decide)) u48 48),(R u96 (R u92 Z1450 92) 96),(R u96 (R u92 Z1450 92) 96)⟩,⟨(R u109 Z2328 109),(zp false [6,18,29] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 25 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 59 5 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z985,(zp true [11,28,37] [] 0 0 (by decide)),Z985,Z985⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u48 48) u63 63),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R (R u70 Z299 70) u78 78),(zp true [19,21] [32] 0 1 (by decide)),(R (R u70 Z299 70) u78 78),(R (R u70 Z299 70) u78 78)⟩,⟨(R u70 Z1138 70),(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z2020,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z2020,Z2020⟩,⟨bk113.2.2.2.1.2.1,(zp false [17,53,54] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z471,(R (zp true [7,11,47] [] 0 0 (by decide)) u48 48),Z471,Z471⟩,⟨Z1306,(R (zp true [14,26,62] [] 0 0 (by decide)) u63 63),Z1306,Z1306⟩,⟨(R u43 Z2225 43),(zp false [3,17,39] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3395,(R (zp false [29,30,33] [] 0 0 (by decide)) u95 95),Z3395,Z3395⟩⟩,⟨⟨(R Z747 u16 16),(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1509,(zp true [21,25,35] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [6,30,39] [] 0 0 (by decide)) u95 95),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨Z152,(zp true [7,41] [16] 1 0 (by decide)),Z152,Z152⟩,⟨Z1019,(R (zp true [11,38,62] [] 0 0 (by decide)) u63 63),Z1019,Z1019⟩,⟨Z1862,(R (zp true [28,37,47] [] 0 0 (by decide)) u48 48),Z1862,Z1862⟩,⟨bk113.2.2.1.2.1,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z333,(R (zp true [22,62] [32] 0 1 (by decide)) u63 63),Z333,Z333⟩,⟨Z1159,(R (R (zp true [13,28,47] [] 0 0 (by decide)) u48 48) u78 78),Z1159,Z1159⟩,⟨Z2076,(zp false [17,29] [46] 0 1 (by decide)),Z2076,Z2076⟩,⟨(R (R Z2998 u124 124) u126 126),(zp false [18,29,53] [] 0 0 (by decide)),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R Z510 u78 78),(zp true [7,14,25] [] 0 0 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u92 Z1336 92),(R (zp true [14,41,62] [] 0 0 (by decide)) u63 63),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨bk43.2.1.2.1.1,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3460,(zp false [29,53,57] [] 0 0 (by decide)),Z3460,Z3460⟩⟩,⟨⟨(R u96 Z813 96),(zp true [11,14,28] [] 0 0 (by decide)),(R u96 Z813 96),(R u96 Z813 96)⟩,⟨(R u62 Z1539 62),(zp true [21,37,41] [] 0 0 (by decide)),(R u62 Z1539 62),(R u62 Z1539 62)⟩,⟨bk113.1.1.1.2.1,(zp false [9,17,51] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 37 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 44 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z906,(zp true [11,21,35] [] 0 0 (by decide)),Z906,Z906⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [22,38,41] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.2.2.1,(zp false [9,39,53] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z187,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),Z187,Z187⟩,⟨Z1072,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),Z1072,Z1072⟩,⟨bk45.1.2.1.1.2.1,(R (R (zp true [37,47,62] [] 0 0 (by decide)) u48 48) u63 63),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨(R (R Z2811 u56 56) u63 63),(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),(R (R Z2811 u56 56) u63 63),(R (R Z2811 u56 56) u63 63)⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),(R (zp true [28,62] [16] 1 0 (by decide)) u63 63),(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨(R Z1200 u95 95),(zp true [14,19,41] [] 0 0 (by decide)),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [29,53] [46] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨(R u64 (R u62 Z3160 62) 64),(zp false [20,29,51] [] 0 0 (by decide)),(R u64 (R u62 Z3160 62) 64),(R u64 (R u62 Z3160 62) 64)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(zp true [7,25,26] [] 0 0 (by decide)),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R Z1384 u28 28),(R (zp true [19,25,62] [] 0 0 (by decide)) u63 63),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨bk109.1.2.2.2.2.1,(zp false [6,9,29] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 53 4 (by decide)),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z953,(zp true [11,25,37] [] 0 0 (by decide)),Z953,Z953⟩,⟨Z1780,(zp true [25,35,38] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨Z2574,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),Z2574,Z2574⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [14,19] [16] 1 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1104,(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),Z1104,Z1104⟩,⟨(R u70 Z1979 70),(zp false [3,39] [46] 0 1 (by decide)),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u120 Z2872 120),(R (zp false [17,24,30] [] 0 0 (by decide)) u95 95),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [47,62] [32] 0 1 (by decide)) u48 48) u63 63),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1275,(zp true [14,25,26] [] 0 0 (by decide)),Z1275,Z1275⟩,⟨Z2203,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Z2203,Z2203⟩,⟨Z3327,(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),Z3327,Z3327⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [7,35,47] [] 0 0 (by decide)) u48 48),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1466,(zp true [19,38,41] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [6,20,30] [] 0 0 (by decide)) u95 95),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(m.conC 7 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z990,(R (zp true [11,28,62] [] 0 0 (by decide)) u63 63),Z990,Z990⟩,⟨Z1840,(zp true [26,37,41] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨(R u120 Z2660 120),(R (R (zp false [15,23,39] [] 0 0 (by decide)) u16 16) u88 88),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z308,(zp true [19,28] [16] 1 0 (by decide)),Z308,Z308⟩,⟨(R Z1143 u88 88),(R (R (zp true [13,25,62] [] 0 0 (by decide)) u63 63) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2032,(R (zp false [15,29] [46] 0 0 (by decide)) u16 16),Z2032,Z2032⟩,⟨Z2946,(zp false [18,20,29] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z476,(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),Z476,Z476⟩,⟨Z1314,(zp true [14,28,41] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨bk107.2.1.1.1.1,(zp false [3,18,29] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3432,(R (zp false [29,30,57] [] 0 0 (by decide)) u95 95),Z3432,Z3432⟩⟩,⟨⟨Z752,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z752,Z752⟩,⟨(R Z1515 u95 95),(R (zp true [21,25,62] [] 0 0 (by decide)) u63 63),(R Z1515 u95 95),(R Z1515 u95 95)⟩,⟨Z2479,(zp false [6,53,57] [] 0 0 (by decide)),Z2479,Z2479⟩,(zb 33 2 (by decide))⟩⟩,⟨⟨⟨Z161,(R (zp true [7,62] [32] 0 1 (by decide)) u63 63),Z161,Z161⟩,⟨(R u92 Z1029 92),(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1873,(R (zp true [28,41,47] [] 0 0 (by decide)) u48 48),Z1873,Z1873⟩,⟨bk113.2.2.1.2.2.1,(R (R (zp false [15,30,39] [] 0 0 (by decide)) u16 16) u95 95),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z340,(zp true [25,41] [16] 1 0 (by decide)),Z340,Z340⟩,⟨Z1163,(R (R (zp true [13,35,62] [] 0 0 (by decide)) u63 63) u78 78),Z1163,Z1163⟩,⟨(R u120 Z2081 120),(zp false [18,20] [46] 0 1 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨bk107.2.2.2.1.1,(R (zp false [18,30,53] [] 0 0 (by decide)) u95 95),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [7,14,62] [] 0 0 (by decide)) u63 63),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u92 Z1345 92),(zp true [19,21,26] [] 0 0 (by decide)),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [3,29,30] [] 0 0 (by decide)) u95 95),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3465,(zp false [33,39,57] [] 0 0 (by decide)),Z3465,Z3465⟩⟩,⟨⟨(R u96 Z823 96),(zp true [11,14,41] [] 0 0 (by decide)),(R u96 Z823 96),(R u96 Z823 96)⟩,⟨(R u96 Z1556 96),(R (zp true [21,38,62] [] 0 0 (by decide)) u63 63),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨bk113.1.1.1.1.2.1,(zp false [9,20,29] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 41 0 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [11,19,25] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1589,(zp true [22,25,38] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [9,23,57] [] 0 0 (by decide)) u88 88),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z167,(zp true [11,25] [16] 1 0 (by decide)),Z167,Z167⟩,⟨Z1042,(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),Z1042,Z1042⟩,⟨Z1880,(R (zp true [35,37,62] [] 0 0 (by decide)) u63 63),Z1880,Z1880⟩,⟨(R u62 Z2754 62),(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z347,(R (zp true [25,47] [32] 0 1 (by decide)) u48 48),Z347,Z347⟩,⟨Z1168,(R (R (zp true [13,38,47] [] 0 0 (by decide)) u48 48) u78 78),Z1168,Z1168⟩,⟨Z2086,(zp false [20,29] [46] 0 1 (by decide)),Z2086,Z2086⟩,⟨(R u64 (R u60 Z3063 60) 64),(R (R (zp false [20,23,30] [] 0 0 (by decide)) u88 88) u95 95),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [7,21,22] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1350,(R (zp true [19,21,47] [] 0 0 (by decide)) u48 48),Z1350,Z1350⟩,⟨bk107.2.1.1.2.2.1,(zp false [3,29,54] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 48 0 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z925,(R (zp true [11,21,62] [] 0 0 (by decide)) u63 63),Z925,Z925⟩,⟨Z1755,(zp true [25,26,35] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk49.1.2.1.1.2.2,(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u88 88),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z192,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),Z192,Z192⟩,⟨Z1089,(R (R (zp true [13,19,62] [] 0 0 (by decide)) u63 63) u78 78),Z1089,Z1089⟩,⟨Z1939,(R (zp false [3,15] [40] 0 0 (by decide)) u16 16),Z1939,Z1939⟩,⟨(R u120 Z2819 120),(zp false [17,20,51] [] 0 0 (by decide)),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u70 Z381 70),(zp true [37,41] [32] 0 1 (by decide)),(R u70 Z381 70),(R u70 Z381 70)⟩,⟨(R Z1222 u32 32),(zp true [14,21,26] [] 0 0 (by decide)),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u62 Z3176 62),(zp false [20,53,57] [] 0 0 (by decide)),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R u92 Z605 92),(zp true [7,25,41] [] 0 0 (by decide)),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 Z1394 92),(zp true [19,26,41] [] 0 0 (by decide)),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk109.2.1.1.1.2,(R (zp false [6,15,33] [] 0 0 (by decide)) u16 16),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zb 23 1 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 54 5 (by decide)),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z960,(zp true [11,26,28] [] 0 0 (by decide)),Z960,Z960⟩,⟨bk43.1.1.2.2.1.2,(R (zp true [25,37,47] [] 0 0 (by decide)) u48 48),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R u70 Z289 70),(zp true [14,35] [32] 0 1 (by decide)),(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R Z1119 u6 6),(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R u70 Z1988 70),(zp false [6,29] [40] 0 0 (by decide)),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(zp false [17,29,39] [] 0 0 (by decide)),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [7,11,22] [] 0 0 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1287,(zp true [14,25,41] [] 0 0 (by decide)),Z1287,Z1287⟩,⟨bk43.1.2.2.2.2.2,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨Z3353,(R (R (zp false [23,30,57] [] 0 0 (by decide)) u88 88) u95 95),Z3353,Z3353⟩⟩,⟨⟨(R (R Z693 u6 6) u16 16),(zp true [7,38,41] [] 0 0 (by decide)),(R (R Z693 u6 6) u16 16),(R (R Z693 u6 6) u16 16)⟩,⟨Z1489,(zp true [21,22,28] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [6,29,30] [] 0 0 (by decide)) u95 95),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(zb 28 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [7,11] [16] 1 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z999,(R (zp true [11,35,62] [] 0 0 (by decide)) u63 63),Z999,Z999⟩,⟨Z1849,(R (zp true [26,38,62] [] 0 0 (by decide)) u63 63),Z1849,Z1849⟩,⟨Z2670,(R (R (zp false [15,24,30] [] 0 0 (by decide)) u16 16) u95 95),Z2670,Z2670⟩⟩,⟨⟨Z320,(R (zp true [19,47] [32] 0 1 (by decide)) u48 48),Z320,Z320⟩,⟨Z1152,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1152,Z1152⟩,⟨Z2047,(R (zp false [15,33] [46] 0 1 (by decide)) u16 16),Z2047,Z2047⟩,⟨(R u62 Z2965 62),(R (zp false [18,23,57] [] 0 0 (by decide)) u88 88),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z500,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),Z500,Z500⟩,⟨Z1325,(R (zp true [14,35,62] [] 0 0 (by decide)) u63 63),Z1325,Z1325⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3439,(zp false [29,33,57] [] 0 0 (by decide)),Z3439,Z3439⟩⟩,⟨⟨(R Z774 u95 95),(R (R (zp true [11,13,47] [] 0 0 (by decide)) u48 48) u78 78),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨(R u62 Z1526 62),(zp true [21,28,38] [] 0 0 (by decide)),(R u62 Z1526 62),(R u62 Z1526 62)⟩,⟨(R Z2486 u128 128),(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(zb 34 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 41 4 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zp true [11,19,38] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u96 (R u92 Z1663 92) 96),(zp true [22,26,28] [] 0 0 (by decide)),(R u96 (R u92 Z1663 92) 96),(R u96 (R u92 Z1663 92) 96)⟩,⟨bk113.1.1.1.1.1,(zp false [9,29,33] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z177,(zp true [11,38] [32] 0 1 (by decide)),Z177,Z177⟩,⟨Z1051,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1051,Z1051⟩,⟨Z1885,(R (zp true [35,41,47] [] 0 0 (by decide)) u48 48),Z1885,Z1885⟩,⟨(R u120 Z2772 120),(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z351,(R (zp true [26,62] [16] 1 0 (by decide)) u63 63),Z351,Z351⟩,⟨Z1190,(R (R (R (zp true [13,47,62] [] 0 0 (by decide)) u48 48) u63 63) u78 78),Z1190,Z1190⟩,⟨(R u120 Z2091 120),(R (R (zp false [23,30] [40] 0 0 (by decide)) u88 88) u95 95),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u62 bk45.2.2.2.1.1 62),(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),(R u62 bk45.2.2.2.1.1 62),(R u62 bk45.2.2.2.1.1 62)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [7,21,38] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1358,(R (zp true [19,22,47] [] 0 0 (by decide)) u48 48),Z1358,Z1358⟩,⟨bk45.2.1.1.1.2.1,(R (zp false [3,30,57] [] 0 0 (by decide)) u95 95),bk45.2.1.1.1.2.1,bk45.2.1.1.1.2.1⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 51 0 (by decide)),Z35,Z35⟩,⟨Z930,(zp true [11,22,38] [] 0 0 (by decide)),Z930,Z930⟩,⟨Z1771,(R (zp true [25,26,47] [] 0 0 (by decide)) u48 48),Z1771,Z1771⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨Z1094,(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),Z1094,Z1094⟩,⟨Z1964,(zp false [3,18] [46] 0 1 (by decide)),Z1964,Z1964⟩,⟨(R u120 Z2823 120),(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨Z388,(zp true [38,41] [32] 0 1 (by decide)),Z388,Z388⟩,⟨(R (R Z1226 u32 32) u56 56),(zp true [14,21,38] [] 0 0 (by decide)),(R (R Z1226 u32 32) u56 56),(R (R Z1226 u32 32) u56 56)⟩,⟨Z2177,(zp false [3,9,17] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨(R (R Z3261 u95 95) u128 128),(R (zp false [23,24,57] [] 0 0 (by decide)) u88 88),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨Z613,(R (zp true [7,26,47] [] 0 0 (by decide)) u48 48),Z613,Z613⟩,⟨(R u96 (R u92 Z1444 92) 96),(R (zp true [19,28,47] [] 0 0 (by decide)) u48 48),(R u96 (R u92 Z1444 92) 96),(R u96 (R u92 Z1444 92) 96)⟩,⟨bk109.1.2.1.2.1,(R (zp false [6,17,23] [] 0 0 (by decide)) u88 88),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 24 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 59 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z980,(R (zp true [11,26,47] [] 0 0 (by decide)) u48 48),Z980,Z980⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [25,38,62] [] 0 0 (by decide)) u63 63),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.2.1.1,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R u70 Z296 70),(R (zp true [14,47] [16] 1 0 (by decide)) u48 48),(R u70 Z296 70),(R u70 Z296 70)⟩,⟨(R u70 Z1129 70),(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z2006,(zp false [6,54] [46] 0 1 (by decide)),Z2006,Z2006⟩,⟨bk49.2.2.2.1.1,(zp false [17,29,57] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z460,(zp true [7,11,37] [] 0 0 (by decide)),Z460,Z460⟩,⟨Z1302,(zp true [14,26,37] [] 0 0 (by decide)),Z1302,Z1302⟩,⟨bk43.2.1.1.1.2.2,(zp false [3,17,20] [] 0 0 (by decide)),bk43.2.1.1.1.2.2,bk43.2.1.1.1.2.2⟩,⟨Z3392,(zp false [24,29,57] [] 0 0 (by decide)),Z3392,Z3392⟩⟩,⟨⟨(R (R Z697 u6 6) u16 16),(R (R (zp true [7,47,62] [] 0 0 (by decide)) u48 48) u63 63),(R (R Z697 u6 6) u16 16),(R (R Z697 u6 6) u16 16)⟩,⟨Z1499,(zp true [21,22,41] [] 0 0 (by decide)),Z1499,Z1499⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [6,29,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 28 5 (by decide))⟩⟩,⟨⟨⟨Z139,(zp true [7,22] [32] 0 1 (by decide)),Z139,Z139⟩,⟨Z1008,(R (zp true [11,37,62] [] 0 0 (by decide)) u63 63),Z1008,Z1008⟩,⟨Z1856,(zp true [28,35,41] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z330,(R (zp true [22,47] [16] 1 0 (by decide)) u48 48),Z330,Z330⟩,⟨Z1156,(R (zp true [13,28,37] [] 0 0 (by decide)) u78 78),Z1156,Z1156⟩,⟨Z2053,(zp false [17,20] [46] 0 1 (by decide)),Z2053,Z2053⟩,⟨(R (R Z2995 u124 124) u126 126),(zp false [18,29,33] [] 0 0 (by decide)),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [7,13,62] [] 0 0 (by decide)) u63 63) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1333 u28 28),(zp true [14,38,41] [] 0 0 (by decide)),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2242,(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),Z2242,Z2242⟩,⟨Z3455,(zp false [29,51,54] [] 0 0 (by decide)),Z3455,Z3455⟩⟩,⟨⟨(R u96 Z809 96),(zp true [11,14,22] [] 0 0 (by decide)),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨Z1536,(zp true [21,35,41] [] 0 0 (by decide)),Z1536,Z1536⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 35 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 42 3 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z901,(zp true [11,21,22] [] 0 0 (by decide)),Z901,Z901⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (zp true [22,35,47] [] 0 0 (by decide)) u48 48),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk49.1.2.2.1.1,(zp false [9,29,57] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z183,(R (zp true [11,62] [32] 0 1 (by decide)) u63 63),Z183,Z183⟩,⟨Z1067,(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),Z1067,Z1067⟩,⟨Z1889,(R (zp true [37,38,62] [] 0 0 (by decide)) u63 63),Z1889,Z1889⟩,⟨Z2787,(R (zp false [17,18,30] [] 0 0 (by decide)) u95 95),Z2787,Z2787⟩⟩,⟨⟨Z360,(zp true [28,41] [32] 0 1 (by decide)),Z360,Z360⟩,⟨(R Z1197 u88 88),(zp true [14,19,26] [] 0 0 (by decide)),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u120 Z2095 120),(R (zp false [23,54] [46] 0 1 (by decide)) u88 88),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [20,29,30] [] 0 0 (by decide)) u95 95),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R Z587 u16 16),(zp true [7,22,25] [] 0 0 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1381 u28 28),(zp true [19,25,37] [] 0 0 (by decide)),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk45.2.1.1.2.2.2,(zp false [3,39,54] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 53 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z934,(zp true [11,25,26] [] 0 0 (by decide)),Z934,Z934⟩,⟨Z1777,(R (zp true [25,28,47] [] 0 0 (by decide)) u48 48),Z1777,Z1777⟩,⟨bk113.2.1.1.1.1,(R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u88 88),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [13,47] [16] 0 0 (by decide)) u48 48) u78 78),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1099,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z1099,Z1099⟩,⟨(R Z1969 u6 6),(zp false [3,29] [46] 0 1 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2839,(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),Z2839,Z2839⟩⟩,⟨⟨Z397,(R (zp true [41,47] [32] 0 1 (by decide)) u48 48),Z397,Z397⟩,⟨Z1261,(zp true [14,22,25] [] 0 0 (by decide)),Z1261,Z1261⟩,⟨Z2199,(zp false [3,9,39] [] 0 0 (by decide)),Z2199,Z2199⟩,⟨Z3320,(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),Z3320,Z3320⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [7,28,47] [] 0 0 (by decide)) u48 48),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u96 (R u92 Z1451 92) 96),(R (zp true [19,35,62] [] 0 0 (by decide)) u63 63),(R u96 (R u92 Z1451 92) 96),(R u96 (R u92 Z1451 92) 96)⟩,⟨Z2329,(R (zp false [6,18,30] [] 0 0 (by decide)) u95 95),Z2329,Z2329⟩,(zb 25 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(m.conC 0 (by decide)),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨Z986,(zp true [11,28,38] [] 0 0 (by decide)),Z986,Z986⟩,⟨Z1833,(R (zp true [26,28,47] [] 0 0 (by decide)) u48 48),Z1833,Z1833⟩,⟨Z2628,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u88 88),Z2628,Z2628⟩⟩,⟨⟨Z300,(zp true [19,25] [32] 0 1 (by decide)),Z300,Z300⟩,⟨Z1139,(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),Z1139,Z1139⟩,⟨Z2021,(R (R (zp false [15,23] [46] 0 1 (by decide)) u16 16) u88 88),Z2021,Z2021⟩,⟨bk113.2.2.2.2.1.2,(zp false [17,53,57] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z472,(R (zp true [7,11,62] [] 0 0 (by decide)) u63 63),Z472,Z472⟩,⟨Z1307,(zp true [14,28,35] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,17,51] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3401,(R (zp false [29,30,39] [] 0 0 (by decide)) u95 95),Z3401,Z3401⟩⟩,⟨⟨(R Z748 u16 16),(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1510,(zp true [21,25,37] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [6,30,54] [] 0 0 (by decide)) u95 95),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨Z158,(zp true [7,41] [32] 0 1 (by decide)),Z158,Z158⟩,⟨(R u92 Z1023 92),(R (zp true [11,41,47] [] 0 0 (by decide)) u48 48),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1863,(zp true [28,38,41] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨bk113.2.2.1.1.1,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z334,(zp true [25,35] [32] 0 1 (by decide)),Z334,Z334⟩,⟨Z1160,(R (R (zp true [13,28,62] [] 0 0 (by decide)) u63 63) u78 78),Z1160,Z1160⟩,⟨Z2077,(zp false [17,51] [40] 1 0 (by decide)),Z2077,Z2077⟩,⟨Z2999,(zp false [18,29,54] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R Z511 u78 78),(zp true [7,14,26] [] 0 0 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 Z1337 92),(R (R (zp true [14,47,62] [] 0 0 (by decide)) u48 48) u63 63),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u60 bk43.2.1.1.2.2.2 60),(R (zp false [3,23,57] [] 0 0 (by decide)) u88 88),(R u60 bk43.2.1.1.2.2.2 60),(R u60 bk43.2.1.1.2.2.2 60)⟩,⟨Z3462,(R (zp false [30,51,57] [] 0 0 (by decide)) u95 95),Z3462,Z3462⟩⟩,⟨⟨(R u96 Z820 96),(zp true [11,14,35] [] 0 0 (by decide)),(R u96 Z820 96),(R u96 Z820 96)⟩,⟨(R u96 Z1546 96),(R (zp true [21,37,47] [] 0 0 (by decide)) u48 48),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨bk113.1.1.1.2.2.1,(zp false [9,17,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 37 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 44 1 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z907,(zp true [11,21,37] [] 0 0 (by decide)),Z907,Z907⟩,⟨Z1731,(R (zp true [22,38,47] [] 0 0 (by decide)) u48 48),Z1731,Z1731⟩,⟨bk49.1.2.2.1.2.2,(zp false [9,39,57] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z188,(R (zp true [13,22] [16] 1 0 (by decide)) u78 78),Z188,Z188⟩,⟨Z1076,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z1076,Z1076⟩,⟨Z1913,(R (zp true [38,41,47] [] 0 0 (by decide)) u48 48),Z1913,Z1913⟩,⟨(R (R Z2812 u56 56) u63 63),(zp false [17,20,24] [] 0 0 (by decide)),(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),(R (zp true [28,62] [32] 0 1 (by decide)) u63 63),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1202,(R (zp true [14,19,47] [] 0 0 (by decide)) u48 48),Z1202,Z1202⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [29,53] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨(R u62 Z3167 62),(zp false [20,29,53] [] 0 0 (by decide)),(R u62 Z3167 62),(R u62 Z3167 62)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(zp true [7,25,28] [] 0 0 (by decide)),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R Z1385 u28 28),(zp true [19,26,28] [] 0 0 (by decide)),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk109.1.2.2.2.1,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 20 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 53 5 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z954,(zp true [11,25,38] [] 0 0 (by decide)),Z954,Z954⟩,⟨Z1781,(zp true [25,35,41] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R u70 Z276 70),(zp true [14,19] [32] 0 1 (by decide)),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1106,(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),Z1106,Z1106⟩,⟨(R u70 Z1982 70),(zp false [3,51] [40] 1 0 (by decide)),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u120 Z2878 120),(zp false [17,24,53] [] 0 0 (by decide)),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z429,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z429,Z429⟩,⟨Z1276,(zp true [14,25,28] [] 0 0 (by decide)),Z1276,Z1276⟩,⟨Z2204,(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u88 88),Z2204,Z2204⟩,⟨Z3328,(R (R (zp false [23,30,33] [] 0 0 (by decide)) u88 88) u95 95),Z3328,Z3328⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [7,35,62] [] 0 0 (by decide)) u63 63),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1467,(R (zp true [19,38,47] [] 0 0 (by decide)) u48 48),Z1467,Z1467⟩,⟨(R u62 bk45.2.1.2.1.2.1 62),(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),(R u62 bk45.2.1.2.1.2.1 62),(R u62 bk45.2.1.2.1.2.1 62)⟩,(zb 26 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 61 2 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z992,(zp true [11,35,37] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1841,(R (zp true [26,37,47] [] 0 0 (by decide)) u48 48),Z1841,Z1841⟩,⟨(R u120 Z2661 120),(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z309,(zp true [19,28] [32] 0 1 (by decide)),Z309,Z309⟩,⟨Z1148,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1148,Z1148⟩,⟨Z2038,(R (R (zp false [15,30] [40] 0 0 (by decide)) u16 16) u95 95),Z2038,Z2038⟩,⟨Z2956,(R (zp false [18,23,24] [] 0 0 (by decide)) u88 88),Z2956,Z2956⟩⟩,⟨⟨Z478,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),Z478,Z478⟩,⟨Z1315,(R (zp true [14,28,47] [] 0 0 (by decide)) u48 48),Z1315,Z1315⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [3,18,30] [] 0 0 (by decide)) u95 95),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3433,(zp false [29,33,39] [] 0 0 (by decide)),Z3433,Z3433⟩⟩,⟨⟨Z755,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z755,Z755⟩,⟨(R Z1516 u95 95),(zp true [21,26,38] [] 0 0 (by decide)),(R Z1516 u95 95),(R Z1516 u95 95)⟩,⟨(R Z2482 u128 128),(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(zb 33 4 (by decide))⟩⟩,⟨⟨⟨Z162,(R (zp true [11,13] [16] 1 0 (by decide)) u78 78),Z162,Z162⟩,⟨(R u92 Z1030 92),(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1875,(R (zp true [28,41,62] [] 0 0 (by decide)) u63 63),Z1875,Z1875⟩,⟨bk113.2.1.2.2.2.2,(R (R (zp false [15,30,51] [] 0 0 (by decide)) u16 16) u95 95),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z341,(zp true [25,41] [32] 0 1 (by decide)),Z341,Z341⟩,⟨Z1164,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),Z1164,Z1164⟩,⟨Z2082,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),Z2082,Z2082⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [18,30,57] [] 0 0 (by decide)) u95 95),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(zp true [7,19,21] [] 0 0 (by decide)),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨(R u92 Z1346 92),(zp true [19,21,28] [] 0 0 (by decide)),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,29,33] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3467,(zp false [39,53,57] [] 0 0 (by decide)),Z3467,Z3467⟩⟩,⟨⟨(R Z825 u78 78),(R (zp true [11,14,47] [] 0 0 (by decide)) u48 48),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R (R Z1570 u78 78) u126 126),(R (zp true [21,41,47] [] 0 0 (by decide)) u48 48),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨bk113.1.1.2.1.2.2,(zp false [9,20,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 38 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 41 1 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [11,19,26] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R (R Z1594 u32 32) u63 63),(zp true [22,25,41] [] 0 0 (by decide)),(R (R Z1594 u32 32) u63 63),(R (R Z1594 u32 32) u63 63)⟩,⟨bk113.1.1.2.2.2.1,(zp false [9,24,29] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z172,(zp true [11,26] [32] 0 1 (by decide)),Z172,Z172⟩,⟨Z1044,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1044,Z1044⟩,⟨Z1882,(zp true [35,38,41] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨(R Z2757 u56 56),(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z348,(zp true [26,38] [32] 0 1 (by decide)),Z348,Z348⟩,⟨Z1173,(R (R (zp true [13,38,62] [] 0 0 (by decide)) u63 63) u78 78),Z1173,Z1173⟩,⟨(R u120 Z2087 120),(zp false [20,54] [46] 0 1 (by decide)),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u64 (R u60 Z3069 60) 64),(R (zp false [20,23,39] [] 0 0 (by decide)) u88 88),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [7,21,26] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1351,(R (zp true [19,21,62] [] 0 0 (by decide)) u63 63),Z1351,Z1351⟩,⟨(R Z2294 u124 124),(zp false [3,29,57] [] 0 0 (by decide)),(R Z2294 u124 124),(R Z2294 u124 124)⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 48 1 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z927,(zp true [11,22,25] [] 0 0 (by decide)),Z927,Z927⟩,⟨Z1756,(zp true [25,26,37] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk113.1.2.2.1.1,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z193,(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),Z193,Z193⟩,⟨Z1090,(R (zp true [13,21,22] [] 0 0 (by decide)) u78 78),Z1090,Z1090⟩,⟨Z1943,(R (zp false [3,15] [46] 0 0 (by decide)) u16 16),Z1943,Z1943⟩,⟨(R u120 Z2820 120),(zp false [17,20,53] [] 0 0 (by decide)),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u70 Z383 70),(R (zp true [37,47] [16] 1 0 (by decide)) u48 48),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R (R Z1223 u32 32) u56 56),(zp true [14,21,28] [] 0 0 (by decide)),(R (R Z1223 u32 32) u56 56),(R (R Z1223 u32 32) u56 56)⟩,⟨Z2155,(zp false [3,6,29] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨(R u62 Z3183 62),(R (zp false [23,24,29] [] 0 0 (by decide)) u88 88),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u92 Z607 92),(R (zp true [7,25,47] [] 0 0 (by decide)) u48 48),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u92 Z1395 92),(R (zp true [19,26,47] [] 0 0 (by decide)) u48 48),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [6,15,51] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 23 2 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(m.conC 9 (by decide)),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z967,(zp true [11,26,35] [] 0 0 (by decide)),Z967,Z967⟩,⟨bk43.1.1.2.2.2.2,(R (zp true [25,37,62] [] 0 0 (by decide)) u63 63),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk113.2.1.2.1.2.2,(R (R (zp false [15,20,30] [] 0 0 (by decide)) u16 16) u95 95),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R u70 Z292 70),(zp true [14,37] [32] 0 1 (by decide)),(R u70 Z292 70),(R u70 Z292 70)⟩,⟨Z1126,(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),Z1126,Z1126⟩,⟨(R u70 Z1989 70),(zp false [6,29] [40] 1 0 (by decide)),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(zp false [17,29,51] [] 0 0 (by decide)),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [7,11,25] [] 0 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1293,(R (zp true [14,25,47] [] 0 0 (by decide)) u48 48),Z1293,Z1293⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3357,(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),Z3357,Z3357⟩⟩,⟨⟨(R Z694 u16 16),(R (zp true [7,38,62] [] 0 0 (by decide)) u63 63),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1490,(zp true [21,22,35] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk109.2.1.2.2.1,(zp false [6,29,33] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zb 28 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [7,11] [32] 0 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1001,(zp true [11,37,38] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1850,(R (zp true [26,41,47] [] 0 0 (by decide)) u48 48),Z1850,Z1850⟩,⟨(R u120 Z2673 120),(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z323,(R (zp true [21,47] [16] 1 0 (by decide)) u48 48),Z323,Z323⟩,⟨Z1153,(R (R (zp true [13,26,47] [] 0 0 (by decide)) u48 48) u78 78),Z1153,Z1153⟩,⟨Z2048,(R (zp false [15,39] [40] 0 0 (by decide)) u16 16),Z2048,Z2048⟩,⟨Z2992,(R (zp false [18,24,30] [] 0 0 (by decide)) u95 95),Z2992,Z2992⟩⟩,⟨⟨Z501,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z501,Z501⟩,⟨Z1326,(zp true [14,37,41] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,20,29] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3451,(zp false [29,39,53] [] 0 0 (by decide)),Z3451,Z3451⟩⟩,⟨⟨(R Z775 u95 95),(R (R (zp true [11,13,62] [] 0 0 (by decide)) u63 63) u78 78),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1527,(zp true [21,28,41] [] 0 0 (by decide)),Z1527,Z1527⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 35 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 41 5 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z883,(zp true [11,19,41] [] 0 0 (by decide)),Z883,Z883⟩,⟨(R (R u96 (R (R Z1675 u88 88) u95 95) 96) u128 128),(R (zp true [22,26,47] [] 0 0 (by decide)) u48 48),(R (R u96 (R (R Z1675 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1675 u88 88) u95 95) 96) u128 128)⟩,⟨(R u113 Z2521 113),(zp false [9,29,39] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z178,(zp true [11,41] [32] 0 1 (by decide)),Z178,Z178⟩,⟨Z1063,(R (R (zp true [13,14,47] [] 0 0 (by decide)) u48 48) u78 78),Z1063,Z1063⟩,⟨Z1886,(R (zp true [35,41,62] [] 0 0 (by decide)) u63 63),Z1886,Z1886⟩,⟨(R u120 Z2773 120),(zp false [17,18,20] [] 0 0 (by decide)),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z352,(zp true [28,35] [32] 0 1 (by decide)),Z352,Z352⟩,⟨Z1193,(zp true [14,19,21] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨(R u120 Z2092 120),(R (R (zp false [23,30] [46] 0 0 (by decide)) u88 88) u95 95),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨bk109.2.2.2.2.2.2,(zp false [20,24,29] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [7,21,41] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1360,(R (zp true [19,22,62] [] 0 0 (by decide)) u63 63),Z1360,Z1360⟩,⟨bk45.1.2.2.1.1,(zp false [3,33,39] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 51 1 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z931,(zp true [11,22,41] [] 0 0 (by decide)),Z931,Z931⟩,⟨Z1772,(zp true [25,28,37] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨Z1095,(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),Z1095,Z1095⟩,⟨(R Z1965 u6 6),(R (zp false [3,23] [40] 1 0 (by decide)) u88 88),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2828,(R (R (zp false [17,23,30] [] 0 0 (by decide)) u88 88) u95 95),Z2828,Z2828⟩⟩,⟨⟨(R u70 Z390 70),(R (zp true [38,47] [32] 0 1 (by decide)) u48 48),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R (R Z1227 u32 32) u56 56),(zp true [14,21,41] [] 0 0 (by decide)),(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,⟨Z2178,(zp false [3,9,18] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨(R (R Z3262 u95 95) u128 128),(R (R (zp false [23,29,30] [] 0 0 (by decide)) u88 88) u95 95),(R (R Z3262 u95 95) u128 128),(R (R Z3262 u95 95) u128 128)⟩⟩,⟨⟨Z618,(R (zp true [7,26,62] [] 0 0 (by decide)) u63 63),Z618,Z618⟩,⟨(R u96 (R u92 Z1445 92) 96),(R (zp true [19,28,62] [] 0 0 (by decide)) u63 63),(R u96 (R u92 Z1445 92) 96),(R u96 (R u92 Z1445 92) 96)⟩,⟨bk109.1.2.1.1.2,(zp false [6,17,29] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 24 2 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 59 2 (by decide)),Z88,Z88⟩,⟨Z983,(R (zp true [11,26,62] [] 0 0 (by decide)) u63 63),Z983,Z983⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [25,41,47] [] 0 0 (by decide)) u48 48),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R (R u70 Z297 70) u78 78),(R (zp true [14,47] [32] 0 1 (by decide)) u48 48),(R (R u70 Z297 70) u78 78),(R (R u70 Z297 70) u78 78)⟩,⟨Z1130,(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),Z1130,Z1130⟩,⟨Z2017,(zp false [6,57] [40] 0 0 (by decide)),Z2017,Z2017⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [17,30,53] [] 0 0 (by decide)) u95 95),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z463,(zp true [7,11,38] [] 0 0 (by decide)),Z463,Z463⟩,⟨Z1304,(zp true [14,26,41] [] 0 0 (by decide)),Z1304,Z1304⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3393,(R (zp false [24,30,33] [] 0 0 (by decide)) u95 95),Z3393,Z3393⟩⟩,⟨⟨Z724,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z724,Z724⟩,⟨Z1500,(R (zp true [21,22,47] [] 0 0 (by decide)) u48 48),Z1500,Z1500⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [6,29,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 30 0 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [7,26] [32] 0 1 (by decide)),Z141,Z141⟩,⟨(R u92 Z1017 92),(zp true [11,38,41] [] 0 0 (by decide)),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1858,(R (zp true [28,35,47] [] 0 0 (by decide)) u48 48),Z1858,Z1858⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z331,(R (zp true [22,47] [32] 0 1 (by decide)) u48 48),Z331,Z331⟩,⟨Z1157,(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),Z1157,Z1157⟩,⟨Z2056,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),Z2056,Z2056⟩,⟨(R Z2996 u124 124),(zp false [18,29,39] [] 0 0 (by decide)),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z508 u78 78),(zp true [7,14,19] [] 0 0 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u92 Z1334 92),(R (zp true [14,38,62] [] 0 0 (by decide)) u63 63),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨bk43.2.1.2.1.2.1,(R (R (zp false [3,23,30] [] 0 0 (by decide)) u88 88) u95 95),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3456,(zp false [29,51,57] [] 0 0 (by decide)),Z3456,Z3456⟩⟩,⟨⟨(R u96 Z811 96),(zp true [11,14,25] [] 0 0 (by decide)),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨(R u62 Z1537 62),(R (zp true [21,35,47] [] 0 0 (by decide)) u48 48),(R u62 Z1537 62),(R u62 Z1537 62)⟩,⟨bk49.1.1.2.2.2.1,(zp false [9,17,24] [] 0 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩,(zb 36 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 42 4 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z904,(zp true [11,21,26] [] 0 0 (by decide)),Z904,Z904⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [22,37,41] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [9,30,57] [] 0 0 (by decide)) u95 95),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z185,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z185,Z185⟩,⟨Z1070,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),Z1070,Z1070⟩,⟨Z1890,(R (zp true [37,41,47] [] 0 0 (by decide)) u48 48),Z1890,Z1890⟩,⟨(R (R Z2809 u56 56) u63 63),(zp false [17,18,51] [] 0 0 (by decide)),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z363,(R (zp true [28,47] [16] 1 0 (by decide)) u48 48),Z363,Z363⟩,⟨(R (R Z1198 u88 88) u95 95),(zp true [14,19,28] [] 0 0 (by decide)),(R (R Z1198 u88 88) u95 95),(R (R Z1198 u88 88) u95 95)⟩,⟨Z2097,(zp false [29,53] [40] 0 0 (by decide)),Z2097,Z2097⟩,⟨bk109.2.2.1.2.1,(zp false [20,29,33] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(zp true [7,22,41] [] 0 0 (by decide)),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R Z1382 u28 28),(zp true [19,25,41] [] 0 0 (by decide)),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2312 45),(zp false [3,39,57] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 53 1 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z936,(zp true [11,25,28] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1778,(R (zp true [25,28,62] [] 0 0 (by decide)) u63 63),Z1778,Z1778⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (R (zp true [13,47] [16] 1 0 (by decide)) u48 48) u78 78),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1100,(R (R (zp true [13,21,47] [] 0 0 (by decide)) u48 48) u78 78),Z1100,Z1100⟩,⟨(R u70 Z1973 70),(R (zp false [3,30] [40] 0 0 (by decide)) u95 95),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u120 Z2867 120),(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z404 u88 88),(R (zp true [41,62] [32] 0 1 (by decide)) u63 63),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1267,(zp true [14,22,41] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨Z2201,(zp false [3,9,53] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨Z3322,(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),Z3322,Z3322⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [7,28,62] [] 0 0 (by decide)) u63 63),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u96 (R u92 Z1456 92) 96),(zp true [19,37,41] [] 0 0 (by decide)),(R u96 (R u92 Z1456 92) 96),(R u96 (R u92 Z1456 92) 96)⟩,⟨bk45.2.1.2.2.1,(R (zp false [6,20,23] [] 0 0 (by decide)) u88 88),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 25 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(m.conC 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z988,(zp true [11,28,41] [] 0 0 (by decide)),Z988,Z988⟩,⟨Z1837,(R (zp true [26,28,62] [] 0 0 (by decide)) u63 63),Z1837,Z1837⟩,⟨(R u60 Z2648 60),(R (R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u88 88) u95 95),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z304,(zp true [19,26] [16] 1 0 (by decide)),Z304,Z304⟩,⟨(R u70 Z1140 70),(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2022,(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),Z2022,Z2022⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z474,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z474,Z474⟩,⟨Z1312,(zp true [14,28,37] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,18,20] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3412,(R (zp false [29,30,53] [] 0 0 (by decide)) u95 95),Z3412,Z3412⟩⟩,⟨⟨(R Z749 u16 16),(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1513 u95 95),(zp true [21,25,41] [] 0 0 (by decide)),(R Z1513 u95 95),(R Z1513 u95 95)⟩,⟨Z2472,(R (zp false [6,30,57] [] 0 0 (by decide)) u95 95),Z2472,Z2472⟩,(zb 33 0 (by decide))⟩⟩,⟨⟨⟨Z159,(R (zp true [7,47] [16] 1 0 (by decide)) u48 48),Z159,Z159⟩,⟨(R u92 Z1024 92),(R (zp true [11,41,62] [] 0 0 (by decide)) u63 63),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1866,(R (zp true [28,38,47] [] 0 0 (by decide)) u48 48),Z1866,Z1866⟩,⟨bk113.2.2.2.1.1,(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z335,(zp true [25,37] [32] 0 1 (by decide)),Z335,Z335⟩,⟨Z1161,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z1161,Z1161⟩,⟨(R u120 Z2078 120),(zp false [17,51] [46] 0 1 (by decide)),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u60 bk43.2.2.2.1.2.1 60),(zp false [18,29,57] [] 0 0 (by decide)),(R u60 bk43.2.2.2.1.2.1 60),(R u60 bk43.2.2.2.1.2.1 60)⟩⟩,⟨⟨Z512,(zp true [7,14,28] [] 0 0 (by decide)),Z512,Z512⟩,⟨Z1342,(zp true [19,21,22] [] 0 0 (by decide)),Z1342,Z1342⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,24,29] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3463,(R (zp false [30,53,57] [] 0 0 (by decide)) u95 95),Z3463,Z3463⟩⟩,⟨⟨Z821,(zp true [11,14,37] [] 0 0 (by decide)),Z821,Z821⟩,⟨(R u96 Z1547 96),(zp true [21,38,41] [] 0 0 (by decide)),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨bk113.1.1.1.2.2.2,(zp false [9,17,57] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 37 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 44 2 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z908,(zp true [11,21,38] [] 0 0 (by decide)),Z908,Z908⟩,⟨Z1742,(R (zp true [22,41,47] [] 0 0 (by decide)) u48 48),Z1742,Z1742⟩,⟨bk49.1.2.2.1.2.1,(zp false [9,51,57] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z189,(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),Z189,Z189⟩,⟨Z1077,(R (zp true [13,19,37] [] 0 0 (by decide)) u78 78),Z1077,Z1077⟩,⟨bk109.1.1.2.1.1,(R (zp true [38,41,62] [] 0 0 (by decide)) u63 63),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u120 Z2815 120),(zp false [17,20,29] [] 0 0 (by decide)),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z378 u16 16),(zp true [35,41] [32] 0 1 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1204,(R (zp true [14,19,62] [] 0 0 (by decide)) u63 63),Z1204,Z1204⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [33,57] [46] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u64 (R u62 Z3169 62) 64),(zp false [20,29,54] [] 0 0 (by decide)),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨(R u92 Z594 92),(zp true [7,25,35] [] 0 0 (by decide)),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u92 Z1388 92),(zp true [19,26,35] [] 0 0 (by decide)),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk109.2.1.1.1.1,(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u88 88),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 21 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 54 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z957,(zp true [11,25,41] [] 0 0 (by decide)),Z957,Z957⟩,⟨Z1782,(R (zp true [25,35,47] [] 0 0 (by decide)) u48 48),Z1782,Z1782⟩,⟨bk49.2.1.2.1.1,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩⟩,⟨⟨(R u70 Z277 70),(zp true [14,25] [16] 1 0 (by decide)),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1108,(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),Z1108,Z1108⟩,⟨(R u70 Z1984 70),(zp false [3,51] [46] 0 1 (by decide)),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R (R u120 Z2887 120) u128 128),(zp false [17,24,57] [] 0 0 (by decide)),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [7,11,14] [] 0 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1279,(zp true [14,25,35] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨Z2205,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),Z2205,Z2205⟩,⟨Z3337,(R (R (zp false [23,30,39] [] 0 0 (by decide)) u88 88) u95 95),Z3337,Z3337⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [7,37,41] [] 0 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1468,(R (zp true [19,41,47] [] 0 0 (by decide)) u48 48),Z1468,Z1468⟩,⟨bk45.2.1.2.1.1,(R (R (zp false [6,23,30] [] 0 0 (by decide)) u88 88) u95 95),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 61 4 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z993,(zp true [11,35,38] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1843,(R (zp true [26,37,62] [] 0 0 (by decide)) u63 63),Z1843,Z1843⟩,⟨Z2664,(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u88 88),Z2664,Z2664⟩⟩,⟨⟨Z310,(zp true [19,38] [32] 0 1 (by decide)),Z310,Z310⟩,⟨Z1149,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z1149,Z1149⟩,⟨Z2043,(R (R (zp false [15,30] [46] 0 0 (by decide)) u16 16) u95 95),Z2043,Z2043⟩,⟨(R u62 (R u60 Z2958 60) 62),(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z484,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),Z484,Z484⟩,⟨Z1316,(R (zp true [14,28,62] [] 0 0 (by decide)) u63 63),Z1316,Z1316⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,18,39] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3434,(zp false [29,33,51] [] 0 0 (by decide)),Z3434,Z3434⟩⟩,⟨⟨Z761,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),Z761,Z761⟩,⟨(R Z1518 u95 95),(zp true [21,26,41] [] 0 0 (by decide)),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨Z2483,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z2483,Z2483⟩,(zb 33 5 (by decide))⟩⟩,⟨⟨⟨Z164,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),Z164,Z164⟩,⟨Z1031,(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),Z1031,Z1031⟩,⟨Z1876,(R (R (zp true [28,47,62] [] 0 0 (by decide)) u48 48) u63 63),Z1876,Z1876⟩,⟨bk113.2.1.2.2.2.1,(R (R (zp false [15,30,53] [] 0 0 (by decide)) u16 16) u95 95),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z343,(R (zp true [25,47] [16] 0 0 (by decide)) u48 48),Z343,Z343⟩,⟨Z1165,(R (R (zp true [13,37,47] [] 0 0 (by decide)) u48 48) u78 78),Z1165,Z1165⟩,⟨(R u120 Z2083 120),(zp false [18,29] [46] 0 1 (by decide)),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨bk107.2.2.2.2.2.2,(zp false [18,39,57] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [7,19,41] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u92 Z1347 92),(zp true [19,21,35] [] 0 0 (by decide)),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨bk107.2.1.2.1.1,(zp false [3,29,39] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zb 17 0 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [11,14,62] [] 0 0 (by decide)) u63 63),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1583,(R (zp true [21,41,62] [] 0 0 (by decide)) u63 63),Z1583,Z1583⟩,⟨bk113.1.1.2.2.1,(zp false [9,20,57] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 38 3 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
