import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s30006 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17047249022) (lf 57349) (lf 57349)) (node (lf 7852204083) (lf 8855365009061525962828) (lf 7852204083) (lf 7852204083)) (node (lf 62127843418185) (lf 1153014972625010702) (lf 62127843418185) (lf 62127843418185)) (lf 16175194319)) (node (node (lf 10671480971) (lf 11275305000) (lf 10671480971) (lf 10671480971)) (node (lf 7010609527555859234970) (lf 140753327874156) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2023647) (lf 828755800662409258) (lf 2023647) (lf 2023647)) (lf 17248985321)) (node (node (lf 10551960982613777399822) (lf 139653010145376) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 141300197728441) (lf 7231952413996934955016) (lf 141300197728441) (lf 141300197728441)) (node (lf 1585320401457315920) (lf 1153022670817132582) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195139)) (node (node (lf 10994736881380117200906) (lf 8855446056262632734764) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8560262142083443753096) (lf 765703198936973324) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789404873) (lf 9002947957855609290808) (lf 132506789404873) (lf 132506789404873)) (lf 3490133))) (node (node (node (lf 872488965) (lf 107213927448620) (lf 872488965) (lf 872488965)) (node (lf 93696104730989123407855638) (lf 950373879711924232) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132505178579145) (lf 828750302298963988) (lf 132505178579145) (lf 132505178579145)) (lf 7584161873)) (node (node (lf 663561) (lf 112162400469046) (lf 663561) (lf 663561)) (node (lf 11658900736126696767532) (lf 720654014831771656) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 761931) (lf 140749435043890) (lf 761931) (lf 761931)) (lf 2056315)) (node (node (lf 123158188531870) (lf 8264961087021922041886) (lf 123158188531870) (lf 123158188531870)) (node (lf 97926681115943859833552900) (lf 1153025967338799112) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 7674674290458467172394) (lf 1876163) (lf 1876163)) (lf 3162407)) (node (node (lf 7315365933) (lf 7600923351756606799930) (lf 7315365933) (lf 7315365933)) (node (lf 59928551661581) (lf 1071950177184858124) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 1153029269363392572) (lf 7449976939) (lf 7449976939)) (lf 3211625))) (node (node (node (lf 11208302727) (lf 107215269625920) (lf 11208302727) (lf 11208302727)) (node (lf 9076653869361651925142) (lf 950367283447365652) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726248130400632900) (lf 9002776801278559600660) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1153054011597586640)) (node (node (lf 12282159251) (lf 109964048269376) (lf 12282159251) (lf 12282159251)) (node (lf 69823216672799) (lf 828750301493657608) (lf 69823216672799) (lf 69823216672799)) (node (lf 1826971) (lf 140750106132540) (lf 1826971) (lf 1826971)) (lf 14020088513050138345532)) (node (node (lf 12282306727) (lf 8265060166213724373022) (lf 12282306727) (lf 12282306727)) (node (lf 13893181639) (lf 828740400519954444) (lf 13893181639) (lf 13893181639)) (node (lf 16443580645) (lf 8707908131370195288106) (lf 16443580645) (lf 16443580645)) (lf 3522869)) (node (node (lf 16040386703) (lf 1008908579434659898) (lf 16040386703) (lf 16040386703)) (node (lf 1062970472097464516) (lf 140749836845068) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68727060930605) (lf 1153051259730493502) (lf 68727060930605) (lf 68727060930605)) (lf 3187075))) (node (node (node (lf 109962438189190) (lf 113260301500446) (lf 109962438189190) (lf 109962438189190)) (node (lf 33539064487979) (lf 1098994318964588586) (lf 33539064487979) (lf 33539064487979)) (node (lf 680007) (lf 8707908119275567382548) (lf 680007) (lf 680007)) (lf 2023543)) (node (node (lf 10805797013) (lf 116561923440716) (lf 10805797013) (lf 10805797013)) (node (lf 17114325179) (lf 6789167505832317108232) (lf 17114325179) (lf 17114325179)) (node (lf 1843421) (lf 1071984265401319528) (lf 1843421) (lf 1843421)) (lf 140204578824383)) (node (node (lf 7046897705) (lf 864783495753891880) (lf 7046897705) (lf 7046897705)) (node (lf 128107132035271) (lf 1062930883167813644) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257831) (lf 8781695112063214223410) (lf 15638257831) (lf 15638257831)) (lf 3178821)) (node (node (lf 1369155863667114024) (lf 9371900858127027437632) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 8191291231262545068174) (lf 1044949469739221004) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1080994218402152620) (lf 9003074085033454960744) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 10603487262)))) (node (node (node (node (lf 1106053) (lf 878307491057238046) (lf 1106053) (lf 1106053)) (node (lf 4094107669) (lf 9371900865823608832078) (lf 4094107669) (lf 4094107669)) (node (lf 7583965261) (lf 7674692289463813898254) (lf 7583965261) (lf 7583965261)) (lf 17114718439)) (node (node (lf 113810124955783) (lf 105564659515436) (lf 113810124955783) (lf 113810124955783)) (node (lf 9224218816401005428890) (lf 87970057125896) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2023575) (lf 936842191719497770) (lf 2023575) (lf 2023575)) (lf 16443580601)) (node (node (lf 105014166282391) (lf 6862945487022662680606) (lf 105014166282391) (lf 105014166282391)) (node (lf 1153027620231151800) (lf 8781478916191355863048) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345375905) (lf 1153029267886997542) (lf 141302345375905) (lf 141302345375905)) (lf 3350935)) (node (node (lf 102815948431499) (lf 7822257256844736544822) (lf 102815948431499) (lf 102815948431499)) (node (lf 15772262603) (lf 1044926379994693644) (lf 15772262603) (lf 15772262603)) (node (lf 128108608430249) (lf 9003056044246666379320) (lf 128108608430249) (lf 128108608430249)) (lf 3318163))) (node (node (node (lf 4630683653) (lf 1144021519950659638) (lf 4630683653) (lf 4630683653)) (node (lf 135802102669491) (lf 14161281036) (lf 135802102669491) (lf 135802102669491)) (node (lf 1008921229322191048) (lf 936836693356052500) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 141303419363561)) (node (node (lf 12013707411) (lf 131953610063926) (lf 12013707411) (lf 12013707411)) (node (lf 12953559213) (lf 7674485120582419595272) (lf 12953559213) (lf 12953559213)) (node (lf 679963) (lf 936849888300892216) (lf 679963) (lf 679963)) (lf 8389615675)) (node (node (lf 11611218053) (lf 8855274911780210950174) (lf 11611218053) (lf 11611218053)) (node (lf 125908377215173) (lf 8707800026287440527368) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990891) (lf 7010609518202224869418) (lf 1990891) (lf 1990891)) (lf 3162411)) (node (node (lf 15906218155) (lf 9371810782835944980538) (lf 15906218155) (lf 15906218155)) (node (lf 100344827939109294114947084) (lf 846774590507466764) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846266603) (lf 8707908141265799938108) (lf 16846266603) (lf 16846266603)) (lf 3178861))) (node (node (node (lf 13355835527) (lf 1144026468625399884) (lf 13355835527) (lf 13355835527)) (node (lf 1515577) (lf 122606956314666) (lf 1515577) (lf 1515577)) (node (lf 119311307415701) (lf 8560090972305744085012) (lf 119311307415701) (lf 119311307415701)) (lf 16846332147)) (node (node (lf 819742003734659206) (lf 123158187999296) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691405471) (lf 936836692550746120) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056395) (lf 1098982773421408318) (lf 2056395) (lf 2056395)) (lf 14093884496544902529118)) (node (node (lf 127005875314855) (lf 8855446048566051340318) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893165191) (lf 1062927584632881164) (lf 13893165191) (lf 13893165191)) (node (lf 15906676933) (lf 6936804531906789441586) (lf 15906676933) (lf 15906676933)) (lf 3359035)) (node (node (lf 130853293572238) (lf 8265042170506912530496) (lf 130853293572238) (lf 130853293572238)) (node (lf 100948774286038799349235726) (lf 1044938474622779404) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110016824881924623630630956) (lf 1153049061109858372) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3416479))) (node (node (node (lf 2885787659) (lf 10604216350) (lf 2885787659) (lf 2885787659)) (node (lf 105016045559987) (lf 1062965522885083192) (lf 105016045559987) (lf 105016045559987)) (node (lf 581655) (lf 9003074038853966594068) (lf 581655) (lf 581655)) (lf 2023655)) (node (node (lf 14832378005) (lf 139651667968076) (lf 14832378005) (lf 14832378005)) (node (lf 140200551833759) (lf 8707628889501600137224) (lf 140200551833759) (lf 140200551833759)) (node (lf 794719) (lf 1099008062188847212) (lf 794719) (lf 794719)) (lf 9445881521099197104318)) (node (node (lf 15637749927) (lf 9371900844932887904296) (lf 15637749927) (lf 15637749927)) (node (lf 114912455598217) (lf 93469226123276) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 1153051258925187122) (lf 16577781927) (lf 16577781927)) (lf 3375433)) (node (node (lf 7718002739) (lf 9372026958916594040896) (lf 7718002739) (lf 7718002739)) (node (lf 1712209) (lf 1062977062656868364) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 1153052362329145452) (lf 1957999) (lf 1957999)) (lf 13087637548)))) (node (node (node (node (lf 1138823) (lf 1144021518340046878) (lf 1138823) (lf 1138823)) (node (lf 11363716799950966112276) (lf 1080987064193646688) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 7584096337) (lf 8707800029585975410702) (lf 7584096337) (lf 7584096337)) (lf 1974385)) (node (node (lf 1006739465) (lf 116559775957036) (lf 1006739465) (lf 1006739465)) (node (lf 68723839311931) (lf 828737101985054728) (lf 68723839311931) (lf 68723839311931)) (node (lf 5973385289) (lf 140748898172970) (lf 5973385289) (lf 5973385289)) (lf 17248755897)) (node (node (lf 8191075032088930599054) (lf 8855193846986918133790) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 565315) (lf 7231970428395444469768) (lf 565315) (lf 565315)) (node (lf 9445746397716005126304) (lf 1153051258119880742) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3244301)) (node (node (lf 15772115115) (lf 9371810780636921724982) (lf 15772115115) (lf 15772115115)) (node (lf 15772246155) (lf 801734195516096524) (lf 15772246155) (lf 15772246155)) (node (lf 15638241449) (lf 1153051259327840312) (lf 15638241449) (lf 15638241449)) (lf 3490145))) (node (node (node (lf 1220741) (lf 1008913531397734458) (lf 1220741) (lf 1220741)) (node (lf 101717107859607) (lf 122607894986764) (lf 101717107859607) (lf 101717107859607)) (node (lf 1080987069898653896) (lf 1098966279941685268) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 132507057856721)) (node (node (lf 1220629) (lf 109963645616186) (lf 1220629) (lf 1220629)) (node (lf 35738356244511) (lf 7231790284410349322248) (lf 35738356244511) (lf 35738356244511)) (node (lf 104576584825608356753915930) (lf 1098979474886524984) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17114816699)) (node (node (lf 15302230184) (lf 7527136360068471586846) (lf 15302230184) (lf 15302230184)) (node (lf 125907840311429) (lf 8707908112678497615880) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876069) (lf 8707709972986590625834) (lf 1876069) (lf 1876069)) (lf 3326251)) (node (node (lf 12819194023) (lf 8265060181606887161914) (lf 12819194023) (lf 12819194023)) (node (lf 130305886871749) (lf 1098976173398310924) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943819) (lf 9003074060844199149628) (lf 16040943819) (lf 16040943819)) (lf 3342701))) (node (node (node (lf 4899282953) (lf 139651063988348) (lf 4899282953) (lf 4899282953)) (node (lf 106115288719529) (lf 129756533358700) (lf 106115288719529) (lf 106115288719529)) (node (lf 9003002018649834406084) (lf 8707691946493453205524) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16846315699)) (node (node (lf 1269907) (lf 112163608428616) (lf 1269907) (lf 1269907)) (node (lf 140200686117047) (lf 1098966279136378888) (lf 140200686117047) (lf 140200686117047)) (node (lf 6510321749) (lf 1098986071956291652) (lf 6510321749) (lf 6510321749)) (lf 115457101795695841518534718)) (node (node (lf 1035927981128999046) (lf 7527046293573482151976) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 57729796874309) (lf 747678904554258444) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876165) (lf 1153022671622438962) (lf 1876165) (lf 1876165)) (lf 3244351)) (node (node (lf 368681) (lf 8855355995265201438784) (lf 368681) (lf 368681)) (node (lf 114912858300615) (lf 140750105313292) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507057873101) (lf 8707908152260916215888) (lf 132507057873101) (lf 132507057873101)) (lf 3539325))) (node (node (node (lf 13624270987) (lf 102265856147496) (lf 13624270987) (lf 13624270987)) (node (lf 138001394393267) (lf 140752455172156) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827033) (lf 801732003874881574) (lf 1827033) (lf 1827033)) (lf 17114783975)) (node (node (lf 120957017735316) (lf 13825441870) (lf 120957017735316) (lf 120957017735316)) (node (lf 4362592317) (lf 7231925392399170682888) (lf 4362592317) (lf 4362592317)) (node (lf 1843423) (lf 6567806593440074252326) (lf 1843423) (lf 1843423)) (lf 17249067233)) (node (node (lf 15637749897) (lf 8855256905078282829868) (lf 15637749897) (lf 15637749897)) (node (lf 128107668971721) (lf 104464342564876) (lf 128107668971721) (lf 128107668971721)) (node (lf 62129453998121) (lf 8707709980683172020280) (lf 62129453998121) (lf 62129453998121)) (lf 3359055)) (node (node (lf 133603213598867) (lf 8855355999663247949896) (lf 133603213598867) (lf 133603213598867)) (node (lf 5436465229) (lf 1099008059235991564) (lf 5436465229) (lf 5436465229)) (lf 140203907735787) (lf 13087801408)))) (node (node (node (node (lf 1597579) (lf 918841537910636588) (lf 1597579) (lf 1597579)) (node (lf 34638441930803) (lf 1004400582565707784) (lf 34638441930803) (lf 34638441930803)) (node (lf 123709085573321) (lf 1153051256509267982) (lf 123709085573321) (lf 123709085573321)) (lf 7584211049)) (node (node (lf 663567) (lf 139649520484396) (lf 663567) (lf 663567)) (node (lf 4362575917) (lf 1044909887320064008) (lf 4362575917) (lf 4362575917)) (node (lf 1777877) (lf 882803394237464626) (lf 1777877) (lf 1777877)) (lf 1153056760913395896)) (node (node (lf 8191210140077751713934) (lf 6863008537417445982238) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1613893) (lf 8781496930589865377800) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 8707664936990316838954) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440927)) (node (node (lf 3020251149) (lf 954863184882860086) (lf 3020251149) (lf 3020251149)) (node (lf 42336231399437) (lf 882798990016725004) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789159081) (lf 1153025970828460092) (lf 132506789159081) (lf 132506789159081)) (lf 3228003))) (node (node (node (lf 2617319431) (lf 918841539252813888) (lf 2617319431) (lf 2617319431)) (node (lf 135802505322675) (lf 17181696012) (lf 135802505322675) (lf 135802505322675)) (node (lf 1990867) (lf 6936741465019331723284) (lf 1990867) (lf 1990867)) (lf 1153054011731837160)) (node (node (lf 116558232961156) (lf 123157785346106) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823350956063) (lf 1153002877594271752) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056413) (lf 936852087324147772) (lf 2056413) (lf 2056413)) (lf 68727329366077)) (node (node (lf 10846928731713944436742) (lf 9371810767442782191646) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8412670172895966150788) (lf 9003083039456151584776) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852630117) (lf 1153025969620500522) (lf 7852630117) (lf 7852630117)) (lf 3326257)) (node (node (lf 16040583339) (lf 8855364999165921312826) (lf 16040583339) (lf 16040583339)) (node (lf 8707854109071898132676) (lf 936849882931986444) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224444023324234301610) (lf 8560226103384309628990) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3342703))) (node (node (node (lf 92368171745412) (lf 102265185058846) (lf 92368171745412) (lf 92368171745412)) (node (lf 105565532897448) (lf 950357389318963242) (lf 105565532897448) (lf 105565532897448)) (node (lf 9003002017000365523092) (lf 8707718968091217477652) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8389566549)) (node (node (lf 10671579275) (lf 131954818023496) (lf 10671579275) (lf 10671579275)) (node (lf 12819325111) (lf 7674593206973476683784) (lf 12819325111) (lf 12819325111)) (node (lf 8389369941) (lf 1071971071261786192) (lf 8389369941) (lf 8389369941)) (lf 141304358953199)) (node (node (lf 7046766631) (lf 7527136365566029725736) (lf 7046766631) (lf 7046766631)) (node (lf 99135164195684672269221896) (lf 846758097832804364) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449927719) (lf 8707746006181656166450) (lf 7449927719) (lf 7449927719)) (lf 3408193)) (node (node (lf 532521) (lf 8855365002464456196160) (lf 532521) (lf 532521)) (node (lf 131405666967695) (lf 1062957271447273484) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057823917) (lf 1153051260938453072) (lf 132507057823917) (lf 132507057823917)) (lf 3441023))) (node (node (node (lf 5167751181) (lf 113260972589096) (lf 5167751181) (lf 5167751181)) (node (lf 105015911211163) (lf 1062965524495695952) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728711) (lf 936839992696242214) (lf 1728711) (lf 1728711)) (lf 16577896681)) (node (node (lf 120958896832660) (lf 14228095060) (lf 120958896832660) (lf 120958896832660)) (node (lf 106115691421881) (lf 8781451894593591590920) (lf 106115691421881) (lf 106115691421881)) (node (lf 1843297) (lf 6936804525309719674918) (lf 1843297) (lf 1843297)) (lf 17248952513)) (node (node (lf 10994520700901422022666) (lf 7600977387255553949740) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 7969930299079227113608) (lf 129753110380556) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282128667113555558440) (lf 8707746009480191049784) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3375445)) (node (node (lf 133053390676114) (lf 9371900862525073948744) (lf 133053390676114) (lf 133053390676114)) (node (lf 62128917192783) (lf 8707529813608332689422) (lf 62128917192783) (lf 62128917192783)) (lf 132507192058063) (lf 14228676692))))) (node (node (node (node (node (lf 90119) (lf 878296495940796446) (lf 90119) (lf 90119)) (node (lf 4094058517) (lf 8855446073854818779212) (lf 4094058517) (lf 4094058517)) (node (lf 5436448841) (lf 8707664921597154050062) (lf 5436448841) (lf 5436448841)) (lf 140203773485263)) (node (node (lf 113810124955787) (lf 139649252048936) (lf 113810124955787) (lf 113810124955787)) (node (lf 9224227824150620029098) (lf 140753462091886) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826967) (lf 846770199171924010) (lf 1826967) (lf 1826967)) (lf 17248985305)) (node (node (lf 10551960982613777367054) (lf 16107143280) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 141300197728417) (lf 7674674271766769500168) (lf 141300197728417) (lf 141300197728417)) (node (lf 141302345441489) (lf 8560136018197622521894) (lf 141302345441489) (lf 141302345441489)) (lf 3219847)) (node (node (lf 12550774955) (lf 9372026947921477763116) (lf 12550774955) (lf 12550774955)) (node (lf 1663051) (lf 801731996492808204) (lf 1663051) (lf 1663051)) (node (lf 132506789404841) (lf 1153035866164822072) (lf 132506789404841) (lf 132506789404841)) (lf 3424599))) (node (node (node (lf 4630585349) (lf 1144021519279570988) (lf 4630585349) (lf 4630585349)) (node (lf 105015777091763) (lf 1004417075240370184) (lf 105015777091763) (lf 105015777091763)) (node (lf 132506252353741) (lf 846764700808478740) (lf 132506252353741) (lf 132506252353741)) (lf 132507192107241)) (node (node (lf 3422724115) (lf 113261912113206) (lf 3422724115) (lf 3422724115)) (node (lf 106115557187757) (lf 6789041405042750504968) (lf 106115557187757) (lf 106115557187757)) (node (lf 1007709) (lf 846777895753318456) (lf 1007709) (lf 1007709)) (lf 8523849851)) (node (node (lf 319523) (lf 9371765731446508404766) (lf 319523) (lf 319523)) (node (lf 117111747322053) (lf 7674728314962298044424) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 8707691958588081111082) (lf 1925351) (lf 1925351)) (lf 3211559)) (node (node (lf 7315234829) (lf 7822284280641524072506) (lf 7315234829) (lf 7315234829)) (node (lf 100344827939109294114947140) (lf 1098971775351734284) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742763) (lf 8560226102284798001212) (lf 7315742763) (lf 7315742763)) (lf 3228009))) (node (node (node (lf 13355786375) (lf 1144021520621748288) (lf 13355786375) (lf 13355786375)) (node (lf 9076626847213796245654) (lf 1004410478975811604) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762089264516544363790356) (lf 1153014973027663892) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1990771)) (node (node (lf 10671546503) (lf 112163071557696) (lf 10671546503) (lf 10671546503)) (node (lf 11732696719620923932726) (lf 846764700003172360) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1728715) (lf 936853186835775550) (lf 1728715) (lf 1728715)) (lf 114852565098911132447113276)) (node (node (lf 11342766215) (lf 8855355976573503766558) (lf 11342766215) (lf 11342766215)) (node (lf 15503794375) (lf 846754799297871884) (lf 15503794375) (lf 15503794375)) (node (lf 15638241477) (lf 9003074050948594499626) (lf 15638241477) (lf 15638241477)) (lf 3359031)) (node (node (lf 16040583311) (lf 9371954898024021098554) (lf 16040583311) (lf 16040583311)) (node (lf 1062970472298815684) (lf 855787287454646284) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 62129722466349) (lf 1153052359242137662) (lf 62129722466349) (lf 62129722466349)) (lf 3219847))) (node (node (node (lf 109962438189188) (lf 116558836432926) (lf 109962438189188) (lf 109962438189188)) (node (lf 34638576115755) (lf 140752455024682) (lf 34638576115755) (lf 34638576115755)) (node (lf 679959) (lf 8781695095570539806740) (lf 679959) (lf 679959)) (lf 8523800631)) (node (node (lf 12684894363) (lf 123158993305676) (lf 12684894363) (lf 12684894363)) (node (lf 140200551866527) (lf 6936741458422261956616) (lf 140200551866527) (lf 140200551866527)) (node (lf 14832804045) (lf 1099005863165591656) (lf 14832804045) (lf 14832804045)) (lf 140204310388927)) (node (node (lf 7046766601) (lf 9371810772940340330536) (lf 7046766601) (lf 7046766601)) (node (lf 114912455614601) (lf 1098959680723648524) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577847527) (lf 1153049059901898802) (lf 16577847527) (lf 16577847527)) (lf 3195205)) (node (node (lf 1466419) (lf 8855446067257749012544) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297806) (lf 1062963868517138444) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1080994218401956012) (lf 1153051262549065832) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 10603749406)))) (node (node (node (node (lf 1138821) (lf 918841536971112478) (lf 1138821) (lf 1138821)) (node (lf 7852236857) (lf 8855446074954330406990) (lf 7852236857) (lf 7852236857)) (node (lf 62128917192777) (lf 8707709957593427836942) (lf 62128917192777) (lf 62128917192777)) (lf 16040911055)) (node (node (lf 13892706439) (lf 109962706092076) (lf 13892706439) (lf 13892706439)) (node (lf 9224227823600260169882) (lf 747672307484426248) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076798002143725928598) (lf 1044928582776586282) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16443449529)) (node (node (lf 105014166282383) (lf 7084306415907579953182) (lf 105014166282383) (lf 105014166282383)) (node (lf 1153027620231151776) (lf 9002839845076273135624) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 9445746397716005191888) (lf 1153035864956862502) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3293449)) (node (node (lf 129205167038635) (lf 8264979114614571089974) (lf 129205167038635) (lf 129205167038635)) (node (lf 13758980235) (lf 1062940778772611084) (lf 13758980235) (lf 13758980235)) (node (lf 16175145189) (lf 1153049060304551992) (lf 16175145189) (lf 16175145189)) (lf 3375457))) (node (node (node (lf 10000343173) (lf 878307492936286266) (lf 10000343173) (lf 10000343173)) (node (lf 105015777091751) (lf 116009885581324) (lf 105015777091751) (lf 105015777091751)) (node (lf 1080978823360118984) (lf 1044923084413141012) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 132507192074449)) (node (node (lf 12013723795) (lf 12214829110) (lf 12013723795) (lf 12013723795)) (node (lf 105565801365676) (lf 1152999579059339272) (lf 105565801365676) (lf 105565801365676)) (node (lf 1007691) (lf 1044936279357980728) (lf 1007691) (lf 1007691)) (lf 8523833403)) (node (node (lf 15369347241) (lf 837756400431480862) (lf 15369347241) (lf 15369347241)) (node (lf 117111478853765) (lf 8781587002582412951560) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925315) (lf 7231970447087142141994) (lf 1925315) (lf 1925315)) (lf 3195179)) (node (node (lf 130304812884139) (lf 7822320309438543102010) (lf 130304812884139) (lf 130304812884139)) (node (lf 100344827939109294114897932) (lf 882803388063301644) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726091) (lf 8781695117560772362300) (lf 15906726091) (lf 15906726091)) (lf 3195245))) (node (node (node (lf 11208417415) (lf 1080987068958376032) (lf 11208417415) (lf 11208417415)) (node (lf 4362543159) (lf 116011094507580) (lf 4362543159) (lf 4362543159)) (node (lf 134704738771093) (lf 8707664924895688933396) (lf 134704738771093) (lf 134704738771093)) (lf 16443662515)) (node (node (lf 1269787) (lf 131954281152576) (lf 1269787) (lf 1269787)) (node (lf 140200686117051) (lf 1044923083607834632) (lf 140200686117051) (lf 140200686117051)) (node (lf 1663131) (lf 140750240350270) (lf 1663131) (lf 1663131)) (lf 14093884496544902398014)) (node (node (lf 12282290311) (lf 1008893186271871006) (lf 12282290311) (lf 12282290311)) (node (lf 15503777927) (lf 1098956382188716044) (lf 15503777927) (lf 15503777927)) (node (lf 1941733) (lf 7231952437086679138354) (lf 1941733) (lf 1941733)) (lf 3391803)) (node (node (lf 130854635782286) (lf 8855337980866691924032) (lf 130854635782286) (lf 130854635782286)) (node (lf 100949364644900102929465358) (lf 1062952873400696844) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110016382146554406048989228) (lf 9003074065242245660740) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3441021))) (node (node (node (lf 2885804043) (lf 139648580960286) (lf 2885804043) (lf 2885804043)) (node (lf 105016045559979) (lf 1062972119954849848) (lf 105016045559979) (lf 105016045559979)) (node (lf 974871) (lf 1153051256911921172) (lf 974871) (lf 974871)) (lf 2023607)) (node (node (lf 14832607393) (lf 116562057658446) (lf 14832607393) (lf 14832607393)) (node (lf 17114325151) (lf 9002776794681489833992) (lf 17114325151) (lf 17114325151)) (node (lf 778319) (lf 140753327358060) (lf 778319) (lf 778319)) (lf 9445881518900173848766)) (node (node (lf 101716168335497) (lf 9371954888128416448552) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107668906181) (lf 97867272699916) (lf 128107668906181) (lf 128107668906181)) (node (lf 15503777959) (lf 1153052358436831282) (lf 15503777959) (lf 15503777959)) (lf 3457353)) (node (node (lf 92487031319406406267060242) (lf 1144019866925105216) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 44535523156041) (lf 1071984262045827084) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826572574799) (lf 1153055660864077932) (lf 69826572574799) (lf 69826572574799)) (lf 13087719478)))) (node (node (node (node (lf 1204359) (lf 878301994438541356) (lf 1204359) (lf 1204359)) (node (lf 1387172460663029780) (lf 9372026976508780085344) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 114912858317001) (lf 8781587005880947834894) (lf 114912858317001) (lf 114912858317001)) (lf 62129856946281)) (node (node (lf 122893) (lf 123156845821996) (lf 122893) (lf 122893)) (node (lf 4094124077) (lf 846751500762972168) (lf 4094124077) (lf 4094124077)) (node (lf 6510288969) (lf 828760198708920370) (lf 6510288969) (lf 6510288969)) (lf 15638143161)) (node (node (lf 8191210140627843104918) (lf 756691607138664478) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1614019) (lf 7674692286165279014920) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 1153055656166457382) (lf 843877) (lf 843877)) (lf 3293453)) (node (node (lf 1053944578930204810) (lf 900819989354315830) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8634004080183119200394) (lf 828755793682972684) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128108474212521) (lf 1153055657374416952) (lf 128108474212521) (lf 128108474212521)) (lf 3514795))) (node (node (node (lf 13221666949) (lf 1080971125435793466) (lf 13221666949) (lf 13221666949)) (node (lf 135802102669479) (lf 116011093688332) (lf 135802102669479) (lf 135802102669479)) (node (lf 696403) (lf 1153012774004375572) (lf 696403) (lf 696403)) (lf 141303419347153)) (node (node (lf 5704425477) (lf 112162668904506) (lf 5704425477) (lf 5704425477)) (node (lf 69823350956091) (lf 7674512142180183867400) (lf 69823350956091) (lf 69823350956091)) (node (lf 1827037) (lf 140749837697080) (lf 1827037) (lf 1827037)) (lf 16846315707)) (node (node (lf 125355869667460) (lf 7822284265248361283614) (lf 125355869667460) (lf 125355869667460)) (node (lf 8412670172896167502018) (lf 1153049057083326472) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315726437) (lf 8781496949281563050026) (lf 7315726437) (lf 7315726437)) (lf 3178801)) (node (node (lf 11476983951) (lf 918836586887086138) (lf 11476983951) (lf 11476983951)) (node (lf 130306155323589) (lf 140749434142732) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943787) (lf 1153051259596275772) (lf 16040943787) (lf 16040943787)) (lf 3162479))) (node (node (node (lf 9740205152082650513412) (lf 92369580261406) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12953526455) (lf 134154579869812) (lf 12953526455) (lf 12953526455)) (node (lf 8117540287063797563540) (lf 1153022669609173012) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9224480056519836713138)) (node (node (lf 1269899) (lf 113263120072776) (lf 1269899) (lf 1269899)) (node (lf 12953575583) (lf 140748226887688) (lf 12953575583) (lf 12953575583)) (node (lf 6510321741) (lf 140750643003460) (lf 6510321741) (lf 6510321741)) (lf 141304358985975)) (node (node (lf 1384489) (lf 7084387486198430908456) (lf 1384489) (lf 1384489)) (node (lf 44535120437257) (lf 765693303332175884) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 8707709977384637136946) (lf 1892455) (lf 1892455)) (lf 3277119)) (node (node (lf 532525) (lf 918839885421969472) (lf 532525) (lf 532525)) (node (lf 131405666967755) (lf 1062953972912341004) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057873069) (lf 8781695128555888640080) (lf 132507057873069) (lf 132507057873069)) (lf 3359103))) (node (node (node (lf 11476885643) (lf 105564391079976) (lf 11476885643) (lf 11476885643)) (node (lf 103916399583387) (lf 950373883738456132) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777863) (lf 828753601639153702) (lf 1777863) (lf 1777863)) (lf 17114783927)) (node (node (lf 990895282853200020) (lf 139651802185806) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 4362592313) (lf 7674647250169005228040) (lf 4362592313) (lf 4362592313)) (node (lf 1827023) (lf 8707628905994274553894) (lf 1827023) (lf 1827023)) (lf 17249067201)) (node (node (lf 128105521160329) (lf 7527172396562072010796) (lf 128105521160329) (lf 128105521160329)) (node (lf 119311039013001) (lf 107762877497356) (lf 119311039013001) (lf 119311039013001)) (node (lf 13282160193960349040712) (lf 1153024871048380472) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3408207)) (node (node (lf 102266796662930) (lf 8265069196502723313736) (lf 102266796662930) (lf 102266796662930)) (node (lf 53331750412361) (lf 140753326931980) (lf 53331750412361) (lf 53331750412361)) (lf 132507192090831) (lf 13423370312)))) (node (node (node (node (lf 1597587) (lf 927848737165393964) (lf 1597587) (lf 1597587)) (node (lf 31339772796967) (lf 950360685572194312) (lf 31339772796967) (lf 31339772796967)) (node (lf 132505178595529) (lf 747685509006147604) (lf 132505178595529) (lf 132505178595529)) (lf 7584211025)) (node (node (lf 106505) (lf 102266795671606) (lf 106505) (lf 106505)) (node (lf 8389140541) (lf 1062924286097981448) (lf 8389140541) (lf 8389140541)) (node (lf 15101272265) (lf 1044932980823097394) (lf 15101272265) (lf 15101272265)) (lf 1108019664322756792)) (node (node (lf 12953329823) (lf 7084369466302363254814) (lf 12953329823) (lf 12953329823)) (node (lf 46734412161093) (lf 1153024867827154952) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 9002812842170206535722) (lf 1892581) (lf 1892581)) (lf 3473695)) (node (node (lf 7315234859) (lf 9371954895824997842998) (lf 7315234859) (lf 7315234859)) (node (lf 59928820162629) (lf 936842186350477324) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638012073) (lf 7674728343549600366652) (lf 15638012073) (lf 15638012073)) (lf 3309923))) (node (node (node (lf 2617368583) (lf 954868679756505152) (lf 2617368583) (lf 2617368583)) (node (lf 100617327796375) (lf 140751649488910) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728659) (lf 7231889370199221420052) (lf 1728659) (lf 1728659)) (lf 1085498367919587536)) (node (node (lf 1237015) (lf 131953878499386) (lf 1237015) (lf 1237015)) (node (lf 34638576148511) (lf 747685508200841224) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810587) (lf 1044938478381236284) (lf 1810587) (lf 1810587)) (lf 14020088513050675347548)) (node (node (lf 10847144912192706764834) (lf 7600959365160463040542) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1630279) (lf 1153052355618258952) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 8707746001783609655338) (lf 7315693637) (lf 7315693637)) (lf 3227955)) (node (node (lf 16040419471) (lf 927843786141843514) (lf 16040419471) (lf 16040419471)) (node (lf 990906280989769924) (lf 1044936275599491084) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1941613) (lf 8707800055974254477374) (lf 1941613) (lf 1941613)) (lf 3482023))) (node (node (node (lf 109960357789828) (lf 105563719991326) (lf 109960357789828) (lf 109960357789828)) (node (lf 1531963) (lf 950367284923760682) (lf 1531963) (lf 1531963)) (node (lf 729159) (lf 8707745989688981749780) (lf 729159) (lf 729159)) (lf 16443662549)) (node (node (lf 12550660251) (lf 13422788680) (lf 12550660251) (lf 12550660251)) (node (lf 105015911309471) (lf 8560036922513145774088) (lf 105015911309471) (lf 105015911309471)) (node (lf 8389369933) (lf 1098992669026058320) (lf 8389369933) (lf 8389369933)) (lf 141304358953151)) (node (node (lf 57728185999399) (lf 7822284270745919422504) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912455614661) (lf 855765297221763084) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040927463) (lf 9002947954557074407474) (lf 16040927463) (lf 16040927463)) (lf 3506497)) (node (node (lf 7583834153) (lf 927847084676726848) (lf 7583834153) (lf 7583834153)) (node (lf 131405532717199) (lf 1071964470836232204) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057627309) (lf 1153052360450097232) (lf 132507057627309) (lf 132507057627309)) (lf 3473791))) (node (node (node (lf 9887797121270128132100) (lf 116559507521576) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 138001528610987) (lf 140753059438696) (lf 138001528610987) (lf 138001528610987)) (node (lf 2023635) (lf 1098969579281874982) (lf 2023635) (lf 2023635)) (lf 16577896633)) (node (node (lf 1302559) (lf 139652204838996) (lf 1302559) (lf 1302559)) (node (lf 141300197744829) (lf 1153019370268934152) (lf 141300197744829) (lf 141300197744829)) (node (lf 12986944728738600517712) (lf 8560118003799113007142) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 17248821441)) (node (node (lf 10994736881380184383522) (lf 8265060173910305767468) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8560226109437932765320) (lf 130852622024716) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282160193960348811304) (lf 9002893914660080746552) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3391829)) (node (node (lf 1089973376620322962) (lf 8855446071655795523656) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 6510223439) (lf 846764700405825550) (lf 6510223439) (lf 6510223439)) (lf 16175194343) (lf 15033983072))))) (node (node (node (node (node (lf 548871) (lf 878301993499017246) (lf 548871) (lf 548871)) (node (lf 7852236851) (lf 1008918475039309900) (lf 7852236851) (lf 7852236851)) (node (lf 62128917192781) (lf 1153019370671587342) (lf 62128917192781) (lf 62128917192781)) (lf 17114718443)) (node (node (lf 13892706443) (lf 100067101294636) (lf 13892706443) (lf 13892706443)) (node (lf 9224227824150620029082) (lf 639585914816921608) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2023623) (lf 855777398426681386) (lf 2023623) (lf 2023623)) (lf 17248985273)) (node (node (lf 86441664369572064459407374) (lf 139654083887216) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 141300197695649) (lf 8560117987306438590472) (lf 141300197695649) (lf 141300197695649)) (node (lf 123709622460577) (lf 8707709970787567370278) (lf 123709622460577) (lf 123709622460577)) (lf 3252619)) (node (node (lf 11611234443) (lf 7084387493895012302902) (lf 11611234443) (lf 11611234443)) (node (lf 5302231115) (lf 846767993437601804) (lf 5302231115) (lf 5302231115)) (node (lf 15638257865) (lf 8707908139066776682552) (lf 15638257865) (lf 15638257865)) (lf 3359067))) (node (node (node (lf 1409392645) (lf 878304194132918326) (lf 1409392645) (lf 1409392645)) (node (lf 101717107957927) (lf 140752454746120) (lf 101717107957927) (lf 101717107957927)) (node (lf 132506252353737) (lf 855771900063236116) (lf 132506252353737) (lf 132506252353737)) (lf 141303419363565)) (node (node (lf 10134659219) (lf 116560447045686) (lf 10134659219) (lf 10134659219)) (node (lf 12953559227) (lf 6936615357632695353352) (lf 12953559227) (lf 12953559227)) (node (lf 761883) (lf 855785095008075832) (lf 761883) (lf 761883)) (lf 8389615731)) (node (node (lf 352291) (lf 7084387480700872769566) (lf 352291) (lf 352291)) (node (lf 125907840344261) (lf 1153029265873731592) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990887) (lf 9002839863767970807850) (lf 1990887) (lf 1990887)) (lf 3227943)) (node (node (lf 59927477723149) (lf 8855301948771138011194) (lf 59927477723149) (lf 59927477723149)) (node (lf 100344237589254090412032012) (lf 140748897206284) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449960491) (lf 8707800054874742849596) (lf 7449960491) (lf 7449960491)) (lf 3309929))) (node (node (node (lf 10134610055) (lf 1080976073842098252) (lf 10134610055) (lf 10134610055)) (node (lf 9076653869361651826838) (lf 1044957719029415956) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726248130400632852) (lf 7231925398996240449556) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7852679219)) (node (node (lf 12282224791) (lf 113262583201856) (lf 12282224791) (lf 12282224791)) (node (lf 106115691405495) (lf 855771899257929736) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056403) (lf 1044939577892864062) (lf 2056403) (lf 2056403)) (lf 14020088509751603462204)) (node (node (lf 15503532199) (lf 8265069173412979130398) (lf 15503532199) (lf 15503532199)) (node (lf 13490512007) (lf 855761998686830604) (lf 13490512007) (lf 13490512007)) (node (lf 1908965) (lf 1153051258388316202) (lf 1908965) (lf 1908965)) (lf 3408183)) (node (node (lf 104465014505614) (lf 9372026955618059157562) (lf 104465014505614) (lf 104465014505614)) (node (lf 1695823) (lf 882808885621522444) (lf 1695823) (lf 1695823)) (node (lf 68726792429645) (lf 1153035866970128452) (lf 68726792429645) (lf 68726792429645)) (lf 3375485))) (node (node (node (lf 1138699) (lf 123155906297886) (lf 1138699) (lf 1138699)) (node (lf 94905178124558541550665754) (lf 950367285460631602) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778263) (lf 1153049057888632852) (lf 778263) (lf 778263)) (lf 2023667)) (node (node (lf 12684845205) (lf 131955086458956) (lf 12684845205) (lf 12684845205)) (node (lf 12819292319) (lf 7674611221371986198536) (lf 12819292319) (lf 12819292319)) (node (lf 1810645) (lf 140753058922600) (lf 1810645) (lf 1810645)) (lf 9445881521099734106334)) (node (node (lf 12416524455) (lf 7822338313941447966760) (lf 12416524455) (lf 12416524455)) (node (lf 128106595147913) (lf 140747420631052) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911047) (lf 8781713126461723738162) (lf 16040911047) (lf 16040911047)) (lf 3227973)) (node (node (lf 3959873587) (lf 1008911877969543232) (lf 3959873587) (lf 3959873587)) (node (lf 8781650092566125265038) (lf 1098992666072973324) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1067481769849749676) (lf 1153052362060709992) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 13087522846)))) (node (node (node (node (lf 1204357) (lf 1080971123556745246) (lf 1204357) (lf 1204357)) (node (lf 7852204053) (lf 9372026969911710318676) (lf 7852204053) (lf 7852204053)) (node (lf 6510223433) (lf 1153024868229808142) (lf 6510223433) (lf 6510223433)) (lf 17114718415)) (node (node (lf 13892837519) (lf 112161729380396) (lf 13892837519) (lf 13892837519)) (node (lf 1548349) (lf 765686706262343688) (lf 1548349) (lf 1548349)) (node (lf 1777753) (lf 1062942981286101034) (lf 1777753) (lf 1777753)) (lf 17248887001)) (node (node (lf 87421577519247) (lf 7822176178857304195102) (lf 87421577519247) (lf 87421577519247)) (node (lf 1153027620231119008) (lf 1153022668803866632) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8302034753247350751392) (lf 1153049059096592422) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3178765)) (node (node (lf 129204227498123) (lf 9371783759039157452854) (lf 129204227498123) (lf 129204227498123)) (node (lf 15772278987) (lf 1098969576328445964) (lf 15772278987) (lf 15772278987)) (node (lf 132506789388489) (lf 8781713129760258621496) (lf 132506789388489) (lf 132506789388489)) (lf 3408225))) (node (node (node (lf 1122437) (lf 900827140340645946) (lf 1122437) (lf 1122437)) (node (lf 105015777091735) (lf 116010422517772) (lf 105015777091735) (lf 105015777091735)) (node (lf 1080987069898670284) (lf 1062937482922655764) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 141303419363537)) (node (node (lf 12013756563) (lf 139650191573046) (lf 12013756563) (lf 12013756563)) (node (lf 1564735) (lf 720657313366704136) (lf 1564735) (lf 1564735)) (node (lf 614427) (lf 1062950677867495480) (lf 614427) (lf 614427)) (lf 17114816755)) (node (node (lf 15369314437) (lf 9371783745845017919518) (lf 15369314437) (lf 15369314437)) (node (lf 125908377247941) (lf 9002947931467330224136) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990851) (lf 7674692304856976687146) (lf 1990851) (lf 1990851)) (lf 3244331)) (node (node (lf 15906349229) (lf 8855337977568157040698) (lf 15906349229) (lf 15906349229)) (node (lf 114912724082885) (lf 1044932977064558604) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726059) (lf 1153049060572987452) (lf 15906726059) (lf 15906726059)) (lf 3244397))) (node (node (node (lf 13356032135) (lf 131954482577520) (lf 13356032135) (lf 13356032135)) (node (lf 3825655849) (lf 122608164274236) (lf 3825655849) (lf 3825655849)) (node (lf 134705007206549) (lf 1153019371074240532) (lf 134705007206549) (lf 134705007206549)) (lf 16846348531)) (node (node (lf 3959676955) (lf 12885917760) (lf 3959676955) (lf 3959676955)) (node (lf 12953575607) (lf 1062937482117349384) (lf 12953575607) (lf 12953575607)) (node (lf 2056347) (lf 1044942876427747396) (lf 2056347) (lf 2056347)) (lf 14093884496544365527102)) (node (node (lf 15503646887) (lf 9371954882630858309662) (lf 15503646887) (lf 15503646887)) (node (lf 8486430125394151096454) (lf 140747017928716) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547845) (lf 7674674294856513683506) (lf 16443547845) (lf 16443547845)) (lf 3506491)) (node (node (lf 130854635749518) (lf 900825486912454720) (lf 130854635749518) (lf 130854635749518)) (node (lf 100949364644900102929432590) (lf 1071960072789655564) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110016824868412175078228012) (lf 1153051260133146692) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3473789))) (node (node (node (lf 10403045515) (lf 94569274638376) (lf 10403045515) (lf 10403045515)) (node (lf 103916399648939) (lf 140750105501756) (lf 103916399648939) (lf 103916399648939)) (node (lf 103367511432038938879508502) (lf 1153055654958497812) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17114783987)) (node (node (lf 14832607381) (lf 123159127523406) (lf 14832607381) (lf 14832607381)) (node (lf 9371810785588751548574) (lf 1153014972222357512) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1040479) (lf 1099009161700474990) (lf 1040479) (lf 1040479)) (lf 9408965512754617893054)) (node (node (lf 12416524425) (lf 6863008545114027376684) (lf 12416524425) (lf 12416524425)) (node (lf 119310502109321) (lf 101165807632396) (lf 119310502109321) (lf 119310502109321)) (node (lf 9076870068535266164902) (lf 7010609525898806263864) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391821)) (node (node (lf 102816619585683) (lf 7600977402648716738632) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750412365) (lf 1099005860212703244) (lf 53331750412365) (lf 53331750412365)) (lf 13503584177088541573222) (lf 12482723875)))) (node (node (node (node (lf 1597575) (lf 900827139401121836) (lf 1597575) (lf 1597575)) (node (lf 1387172460931514388) (lf 1004384089891045384) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 123709085573325) (lf 1153035863346249742) (lf 123709085573325) (lf 123709085573325)) (lf 7584211053)) (node (node (lf 5435940877) (lf 131952938975276) (lf 5435940877) (lf 5435940877)) (node (lf 8389107771) (lf 855758700151930888) (lf 8389107771) (lf 8389107771)) (node (lf 15101272277) (lf 846774597218435122) (lf 15101272277) (lf 15101272277)) (lf 1153056760913527000)) (node (node (lf 8191210140627843104910) (lf 9371702681051725103134) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1630403) (lf 8560136001704948105224) (lf 1630403) (lf 1630403)) (node (lf 876645) (lf 6789203553321033809962) (lf 876645) (lf 876645)) (lf 3359007)) (node (node (lf 1417261) (lf 918834387863830582) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 846770192460890124) (lf 1679437) (lf 1679437)) (node (lf 16175145161) (lf 7674701321951836094524) (lf 16175145161) (lf 16175145161)) (lf 3539297))) (node (node (node (lf 1613957) (lf 107214866972730) (lf 1613957) (lf 1613957)) (node (lf 105015642841255) (lf 134154579509260) (lf 105015642841255) (lf 105015642841255)) (node (lf 1745107) (lf 6567806583544469602324) (lf 1745107) (lf 1745107)) (lf 141303419314385)) (node (node (lf 14295408787) (lf 113262180548666) (lf 14295408787) (lf 14295408787)) (node (lf 35738356211743) (lf 8707529810309797806088) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810643) (lf 855787294031331388) (lf 1810643) (lf 1810643)) (lf 16846250171)) (node (node (lf 15302197380) (lf 8855301933377975222302) (lf 15302197380) (lf 15302197380)) (node (lf 8412634141899923931268) (lf 9003074032256896827400) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 9002857878166480322602) (lf 7852597349) (lf 7852597349)) (lf 3211569)) (node (node (lf 16040419495) (lf 9371864826031473524794) (lf 16040419495) (lf 16040419495)) (node (lf 130306960662733) (lf 846777889042399244) (lf 130306960662733) (lf 130306960662733)) (node (lf 16846250155) (lf 1153052359107919932) (lf 16846250155) (lf 16846250155)) (lf 3211631))) (node (node (node (lf 110512261111943) (lf 94568603549726) (lf 110512261111943) (lf 110512261111943)) (node (lf 12416639145) (lf 17181179987) (lf 12416639145) (lf 12416639145)) (node (lf 9003002018649834406036) (lf 8707709960891962720276) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2007157)) (node (node (lf 1532059) (lf 116561655005256) (lf 1532059) (lf 1532059)) (node (lf 17114341567) (lf 6789149491433807593480) (lf 17114341567) (lf 17114341567)) (node (lf 8389402717) (lf 1044949473497514064) (lf 8389402717) (lf 8389402717)) (lf 141304358985967)) (node (node (lf 3825541159) (lf 7822257249148155150376) (lf 3825541159) (lf 3825541159)) (node (lf 57729259970569) (lf 801722100888010764) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 1153024870645727282) (lf 7449944167) (lf 7449944167)) (lf 3350935)) (node (node (lf 7583834157) (lf 9371864829330008408128) (lf 7583834157) (lf 7583834157)) (node (lf 131405666967751) (lf 140750239547404) (lf 131405666967751) (lf 131405666967751)) (node (lf 130307900154029) (lf 1153049061915164752) (lf 130307900154029) (lf 130307900154029)) (lf 3383707))) (node (node (node (lf 13624500363) (lf 109962437656616) (lf 13624500363) (lf 13624500363)) (node (lf 138001394393259) (lf 1098994320709419076) (lf 138001394393259) (lf 138001394393259)) (node (lf 2023641) (lf 855775199403425830) (lf 2023641) (lf 2023641)) (lf 16577781943)) (node (node (lf 120958896832666) (lf 123159530176596) (lf 120958896832666) (lf 120958896832666)) (node (lf 4362575929) (lf 8560090965708674318344) (lf 4362575929) (lf 4362575929)) (node (lf 2089183) (lf 1153014974235623462) (lf 2089183) (lf 2089183)) (lf 141304358904033)) (node (node (lf 1044936279962468488) (lf 7600959372857044434988) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128107132035209) (lf 114359947362316) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282160193960349040680) (lf 7674701319752812838968) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3457359)) (node (node (lf 133053390700723) (lf 8855365006862502707272) (lf 133053390700723) (lf 133053390700723)) (node (lf 62127843434569) (lf 140753461166092) (lf 62127843434569) (lf 62127843434569)) (lf 16175194347) (lf 13691805772)))) (node (node (node (node (lf 873778601320824964) (lf 1008913530458210348) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 34638441930791) (lf 1004403881100640264) (lf 34638441930791) (lf 34638441930791)) (node (lf 132506252353743) (lf 765699907515662356) (lf 132506252353743) (lf 132506252353743)) (lf 7584194665)) (node (node (lf 5435924489) (lf 105565330604086) (lf 5435924489) (lf 5435924489)) (node (lf 68723839311917) (lf 1098953083653816328) (lf 68723839311917) (lf 68723839311917)) (node (lf 1843417) (lf 1062947379332612146) (lf 1843417) (lf 1843417)) (lf 1153056760108089528)) (node (node (lf 15100813471) (lf 7379517371482252951582) (lf 15100813471) (lf 15100813471)) (node (lf 97926681079912863791333380) (lf 7674701293364533772296) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 1153019372550635562) (lf 1925349) (lf 1925349)) (lf 3490079)) (node (node (lf 59926403964941) (lf 7379562422871689527354) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388872717) (lf 1044928579017981964) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855486620552901755048) (lf 8560172059089269456956) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3342691))) (node (node (node (lf 9597689991) (lf 1008913531800387648) (lf 9597689991) (lf 9597689991)) (node (lf 7010591510958326464662) (lf 116009215361044) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1744981) (lf 8560054943508725055508) (lf 1744981) (lf 1744981)) (lf 1153054011731837136)) (node (node (lf 3691241495) (lf 12483264570) (lf 3691241495) (lf 3691241495)) (node (lf 69823216705591) (lf 765699906710355976) (lf 69823216705591) (lf 69823216705591)) (node (lf 1827019) (lf 1062952876890751036) (lf 1827019) (lf 1827019)) (lf 14020088513050675347516)) (node (node (lf 10847144904496058220550) (lf 8265042151815214858270) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302198343) (lf 1153055654153191432) (lf 5302198343) (lf 5302198343)) (node (lf 7852564549) (lf 1153029268155433002) (lf 7852564549) (lf 7852564549)) (lf 3375413)) (node (node (lf 12819161231) (lf 954865383906115642) (lf 12819161231) (lf 12819161231)) (node (lf 1062963875027697860) (lf 1062950674377408524) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 68727060930661) (lf 1153035866567475262) (lf 68727060930661) (lf 68727060930661)) (lf 3252619))) (node (node (node (lf 900812293645844612) (lf 109961766567966) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 34638710399027) (lf 1044951123436044330) (lf 34638710399027) (lf 34638710399027)) (node (lf 974937) (lf 9002947938064399990804) (lf 974937) (lf 974937)) (lf 16443547861)) (node (node (lf 12550627475) (lf 139651399532616) (lf 12550627475) (lf 12550627475)) (node (lf 140200551866551) (lf 1153012773199069192) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101305045) (lf 140751448309840) (lf 15101305045) (lf 15101305045)) (lf 141304358887615)) (node (node (lf 57727112241161) (lf 8265006128515753967656) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147973) (lf 882786895388639244) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577798375) (lf 1153035865762168882) (lf 16577798375) (lf 16577798375)) (lf 3522881)) (node (node (lf 925737) (lf 8855392024062220468288) (lf 925737) (lf 925737)) (node (lf 131405532684431) (lf 1098986069003108364) (lf 131405532684431) (lf 131405532684431)) (node (lf 130307497500845) (lf 1153055658985029712) (lf 130307497500845) (lf 130307497500845)) (lf 3506559))) (node (node (node (lf 1171471) (lf 123156577386536) (lf 1171471) (lf 1171471)) (node (lf 102816351084699) (lf 1099008065611399276) (lf 102816351084699) (lf 102816351084699)) (node (lf 1728663) (lf 140748629737510) (lf 1728663) (lf 1728663)) (lf 17249001705)) (node (node (lf 10551960965571011592206) (lf 131956428636256) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 141300197744801) (lf 6936804508817045258248) (lf 141300197744801) (lf 141300197744801)) (node (lf 1585320401457348696) (lf 8707691956389057855526) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1157564758318907584)) (node (node (lf 10994736873683535806474) (lf 8855355984270085161004) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8560262138234951729288) (lf 134151156957196) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282160193960214593576) (lf 1153029269094957112) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3424597)) (node (node (lf 4094107699) (lf 9372026963314640552008) (lf 4094107699) (lf 4094107699)) (node (lf 7583965263) (lf 936836692953399310) (lf 7583965263) (lf 7583965263)) (lf 140203907735759) (lf 16107724912))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 878304192522305566) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7852154901) (lf 8265096221399022469198) (lf 7852154901) (lf 7852154901)) (node (lf 6510223437) (lf 7674674275065304383502) (lf 6510223437) (lf 6510223437)) (lf 140203773452495)) (node (node (lf 10671480967) (lf 102266124582956) (lf 10671480967) (lf 10671480967)) (node (lf 9224227824150619963546) (lf 666607512983797768) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1630359) (lf 882798996190953514) (lf 1630359) (lf 1630359)) (lf 16443580633)) (node (node (lf 88521357582479) (lf 17046683772) (lf 88521357582479) (lf 88521357582479)) (node (lf 869299194305118368) (lf 8707691939896383438856) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 141302345441441) (lf 1153024869840420902) (lf 141302345441441) (lf 141302345441441)) (lf 3318163)) (node (node (lf 15772000427) (lf 7379535399074901999670) (lf 15772000427) (lf 15772000427)) (node (lf 13893214411) (lf 882796790993436684) (lf 13893214411) (lf 13893214411)) (node (lf 15638257833) (lf 8781695115361749106744) (lf 15638257833) (lf 15638257833)) (lf 3391835))) (node (node (node (lf 4630618117) (lf 918841538581725238) (lf 4630618117) (lf 4630618117)) (node (lf 101717107957911) (lf 116008409006092) (lf 101717107957911) (lf 101717107957911)) (node (lf 8855446076609906966728) (lf 882793497827508244) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 132507192107217)) (node (node (lf 10403094675) (lf 123157516910646) (lf 10403094675) (lf 10403094675)) (node (lf 12685107373) (lf 7010402333927667777544) (lf 12685107373) (lf 12685107373)) (node (lf 1007699) (lf 882806692772347960) (lf 1007699) (lf 1007699)) (lf 8389615723)) (node (node (lf 417827) (lf 8264979101420431556638) (lf 417827) (lf 417827)) (node (lf 112713432342661) (lf 8560226073697495678984) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 1153022671085568042) (lf 1892547) (lf 1892547)) (lf 3326247)) (node (node (lf 12684992683) (lf 864793391358541882) (lf 12684992683) (lf 12684992683)) (node (lf 100344827885064449117683724) (lf 828760191729549324) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040960235) (lf 1153035866433257532) (lf 16040960235) (lf 16040960235)) (lf 3342697))) (node (node (node (lf 11208351879) (lf 112163273277516) (lf 11208351879) (lf 11208351879)) (node (lf 9076653868811560468630) (lf 1062965520469164052) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704738771141) (lf 7674647256766074994708) (lf 134704738771141) (lf 134704738771141)) (lf 16577896691)) (node (node (lf 12282159239) (lf 116561118134336) (lf 12282159239) (lf 12282159239)) (node (lf 12953575611) (lf 882793497022201864) (lf 12953575611) (lf 12953575611)) (node (lf 1728667) (lf 1062953976402378814) (lf 1728667) (lf 1728667)) (lf 2089087)) (node (node (lf 100616656707719) (lf 8855364983772758523934) (lf 100616656707719) (lf 100616656707719)) (node (lf 15503843527) (lf 936826793187459084) (lf 15503843527) (lf 15503843527)) (node (lf 16443613413) (lf 1153055656434892842) (lf 16443613413) (lf 16443613413)) (lf 3424567)) (node (node (lf 130854635782310) (lf 7600959383852160712768) (lf 130854635782310) (lf 130854635782310)) (node (lf 100949364644900102929465414) (lf 936852081955274764) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68726792233005) (lf 8707908145663846449220) (lf 68726792233005) (lf 68726792233005)) (lf 3391869))) (node (node (node (lf 1006739467) (lf 131951999451166) (lf 1006739467) (lf 1006739467)) (node (lf 94905178124558541550600218) (lf 1062965522482430002) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 974919) (lf 8781713109969049321492) (lf 974919) (lf 974919)) (lf 2089207)) (node (node (lf 12684894357) (lf 13691224140) (lf 12684894357) (lf 12684894357)) (node (lf 17114325175) (lf 8560054936911655288840) (lf 17114325175) (lf 17114325175)) (node (lf 1810637) (lf 1071986464424575084) (lf 1810637) (lf 1810637)) (lf 9445881521099733975230)) (node (node (lf 11342766217) (lf 8265060171711282511912) (lf 11342766217) (lf 11342766217)) (node (lf 128107132035269) (lf 91270202834956) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911015) (lf 9003074055346641010738) (lf 16040911015) (lf 16040911015)) (lf 3293509)) (node (node (lf 7717969971) (lf 1080969472007602240) (lf 7717969971) (lf 7717969971)) (node (lf 8781650092016033906830) (lf 140751447654412) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080994217999302828) (lf 1153055660595642472) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 13087604776)))) (node (node (node (node (lf 1597573) (lf 107212987924510) (lf 1597573) (lf 1597573)) (node (lf 7852236821) (lf 1144030862041382996) (lf 7852236821) (lf 7852236821)) (node (lf 7583965257) (lf 1153025967741452302) (lf 7583965257) (lf 7583965257)) (lf 9372026984762366017742)) (node (node (lf 927828394254614662) (lf 113261241024556) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4362575931) (lf 801715503818178568) (lf 4362575931) (lf 4362575931)) (node (lf 6510288981) (lf 1098971778305130538) (lf 6510288981) (lf 6510288981)) (lf 17248886969)) (node (node (lf 105014031999119) (lf 8264898036627138740254) (lf 105014031999119) (lf 105014031999119)) (node (lf 1153027620096901280) (lf 7010609499510527197192) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 9445746397716005191840) (lf 9003074048749571244070) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3195149)) (node (node (lf 12550758539) (lf 864791192335286326) (lf 12550758539) (lf 12550758539)) (node (lf 13893197963) (lf 140748628738060) (lf 13893197963) (lf 13893197963)) (node (lf 15638241481) (lf 9003074058645175894072) (lf 15638241481) (lf 15638241481)) (lf 3473761))) (node (node (node (lf 13221568645) (lf 918841538850160698) (lf 13221568645) (lf 13221568645)) (node (lf 135802505339063) (lf 116010825220108) (lf 135802505339063) (lf 135802505339063)) (node (lf 1080987069898670280) (lf 1071944682177413140) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 141303419347177)) (node (node (lf 7748434236364146507923) (lf 105565599039546) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356244535) (lf 6272559592575707807752) (lf 35738356244535) (lf 35738356244535)) (node (lf 1007643) (lf 1071957877122252856) (lf 1007643) (lf 1007643)) (lf 17114816747)) (node (node (lf 11544100996) (lf 7379562407478526738462) (lf 11544100996) (lf 11544100996)) (node (lf 117111747289221) (lf 1153035862943596552) (lf 117111747289221) (lf 117111747289221)) (node (lf 1089999768121016514) (lf 8560136020396645777450) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3260715)) (node (node (lf 129754989961386) (lf 900822188377571386) (lf 129754989961386) (lf 129754989961386)) (node (lf 130306155323595) (lf 1062947375842476044) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846282987) (lf 8781713131959281877052) (lf 16846282987) (lf 16846282987)) (lf 3309933))) (node (node (node (lf 7305658333200028598407) (lf 1144046259834699888) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4362543145) (lf 116011631378500) (lf 4362543145) (lf 4362543145)) (node (lf 134704470204565) (lf 7231952420594004721684) (lf 134704470204565) (lf 134704470204565)) (lf 16577880243)) (node (node (lf 1302683) (lf 139650862661696) (lf 1302683) (lf 1302683)) (node (lf 106115691372703) (lf 1071944681372106760) (lf 106115691372703) (lf 106115691372703)) (node (lf 9224371956932425629850) (lf 1062957274937262148) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 14093884494345342271550)) (node (node (lf 127005875298439) (lf 9372026940224896368670) (lf 127005875298439) (lf 127005875298439)) (node (lf 1646665) (lf 87970862497804) (lf 1646665) (lf 1646665)) (node (lf 2007269) (lf 8707691962986127622194) (lf 2007269) (lf 2007269)) (lf 3195197)) (node (node (lf 4362444841) (lf 8265060184905422045248) (lf 4362444841) (lf 4362444841)) (node (lf 100949364644899552838074382) (lf 1098981670956531724) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110016824881924623227781164) (lf 1153052359644790852) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3506557))) (node (node (node (lf 11476787339) (lf 100066832859176) (lf 11476787339) (lf 11476787339)) (node (lf 103916399648923) (lf 140751649865788) (lf 103916399648923) (lf 103916399648923)) (node (lf 1777875) (lf 765703206855852070) (lf 1777875) (lf 1777875)) (lf 16577880247)) (node (node (lf 103364831690900) (lf 131955220676686) (lf 103364831690900) (lf 103364831690900)) (node (lf 1581121) (lf 6936777487219280986120) (lf 1581121) (lf 1581121)) (node (lf 778271) (lf 140753461575790) (lf 778271) (lf 778271)) (lf 17249067249)) (node (node (lf 15637881001) (lf 7600878308063751618604) (lf 15637881001) (lf 15637881001)) (node (lf 128106595131529) (lf 103364830920716) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 8560136028093227171896) (lf 1908841) (lf 1908841)) (lf 3457357)) (node (node (lf 133603213631667) (lf 8265060189303468556360) (lf 133603213631667) (lf 133603213631667)) (node (lf 62127843434573) (lf 140753058463756) (lf 62127843434573) (lf 62127843434573)) (lf 13503521126143666995278) (lf 13087752250)))) (node (node (node (node (lf 1204363) (lf 918828887084204067) (lf 1204363) (lf 1204363)) (node (lf 1499191) (lf 950352988990685192) (lf 1499191) (lf 1499191)) (node (lf 132505178595533) (lf 1153049057485979662) (lf 132505178595533) (lf 132505178595533)) (lf 62129856913489)) (node (node (lf 122889) (lf 11543740460) (lf 122889) (lf 122889)) (node (lf 68723570860077) (lf 936823494652559368) (lf 68723570860077) (lf 68723570860077)) (node (lf 14564368585) (lf 855781796473192498) (lf 14564368585) (lf 14564368585)) (lf 1153056760913526968)) (node (node (lf 8191210140627843072142) (lf 6715389548831227346974) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1663171) (lf 8707709954294892953608) (lf 1663171) (lf 1663171)) (node (lf 876647) (lf 6936777505910978658346) (lf 876647) (lf 876647)) (lf 3408159)) (node (node (lf 4094009387) (lf 927841587118587958) (lf 4094009387) (lf 4094009387)) (node (lf 44535388921925) (lf 855777391849848844) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175145129) (lf 8707718990081450033212) (lf 16175145129) (lf 16175145129)) (lf 3195235))) (node (node (node (lf 1105927) (lf 1144021520219095098) (lf 1105927) (lf 1105927)) (node (lf 105015642841239) (lf 17181597708) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728707) (lf 6789167512429386874900) (lf 1728707) (lf 1728707)) (lf 9445818464107210014928)) (node (node (lf 14295408773) (lf 116560715481146) (lf 14295408773) (lf 14295408773)) (node (lf 69823350956087) (lf 9002677715489687502856) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810635) (lf 882808891795603516) (lf 1810635) (lf 1810635)) (lf 1144052310303654074)) (node (node (lf 15302230148) (lf 864777998195752990) (lf 15302230148) (lf 15302230148)) (node (lf 8412670170696942895236) (lf 1153051256106614792) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 1153024870108856362) (lf 7047258181) (lf 7047258181)) (lf 3244337)) (node (node (lf 12819193999) (lf 7822347331036307374138) (lf 12819193999) (lf 12819193999)) (node (lf 130306960629957) (lf 882806686598234124) (lf 130306960629957) (lf 130306960629957)) (node (lf 15772246187) (lf 1153055657642852412) (lf 15772246187) (lf 15772246187)) (lf 3285391))) (node (node (node (lf 110512261111941) (lf 100066161770526) (lf 110512261111941) (lf 110512261111941)) (node (lf 12953526441) (lf 950352991003951142) (lf 12953526441) (lf 12953526441)) (node (lf 9002984002601856041108) (lf 1153024868632461332) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8389566579)) (node (node (lf 10671579283) (lf 123158724870216) (lf 10671579283) (lf 10671579283)) (node (lf 140200686117023) (lf 6936723444023752441864) (lf 140200686117023) (lf 140200686117023)) (node (lf 6241820749) (lf 1062963872007028816) (lf 6241820749) (lf 6241820749)) (lf 141304358985919)) (node (node (lf 2751782921) (lf 8264979106917989695528) (lf 2751782921) (lf 2751782921)) (node (lf 57729796874249) (lf 828743699054886924) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 1153025970157371442) (lf 7047274535) (lf 7047274535)) (lf 3375425)) (node (node (lf 925741) (lf 8265069192104676802624) (lf 925741) (lf 925741)) (node (lf 114912858267791) (lf 936856480001851404) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057823949) (lf 8781713142954398154832) (lf 132507057823949) (lf 132507057823949)) (lf 3408255))) (node (node (node (lf 909820593553129611) (lf 112161460944936) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 105015911276715) (lf 1044951125986181200) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777815) (lf 882796797167697958) (lf 1777815) (lf 1777815)) (lf 17249001717)) (node (node (lf 120958896783508) (lf 131955623329876) (lf 120958896783508) (lf 120958896783508)) (node (lf 1441187619047702584) (lf 8707664918298619166728) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1826975) (lf 8707664934791293583398) (lf 1826975) (lf 1826975)) (lf 17248952545)) (node (node (lf 1400875) (lf 8265042159511796252716) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443769540) (lf 127554087092236) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807456308923179341512744) (lf 8707718987882426777656) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3539279)) (node (node (lf 133053122240658) (lf 8265096218100487585864) (lf 133053122240658) (lf 133053122240658)) (node (lf 5436465225) (lf 140753863868428) (lf 5436465225) (lf 5436465225)) (lf 140203907735783) (lf 13826023502)))) (node (node (node (node (lf 1089541) (lf 1080971124496269356) (lf 1089541) (lf 1089541)) (node (lf 34638307680295) (lf 950362884595482632) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085556937) (lf 801728704534691860) (lf 123709085556937) (lf 123709085556937)) (lf 7584194641)) (node (node (lf 663565) (lf 109963377180726) (lf 663565) (lf 663565)) (node (lf 8389107757) (lf 140746615259144) (lf 8389107757) (lf 8389107757)) (node (lf 1777865) (lf 1098976176351641650) (lf 1777865) (lf 1777865)) (lf 1153055660596461752)) (node (node (lf 15101075617) (lf 7527091324072197799966) (lf 15101075617) (lf 15101075617)) (node (lf 97926681115941660810297348) (lf 8707718961494147710984) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 6936804527508742930474) (lf 1990885) (lf 1990885)) (lf 3522847)) (node (node (lf 4094009357) (lf 7527136375461634375738) (lf 4094009357) (lf 4094009357)) (node (lf 59928820162573) (lf 1062942977795899404) (lf 59928820162573) (lf 59928820162573)) (node (lf 1925227) (lf 8707746011679214305340) (lf 1925227) (lf 1925227)) (lf 3178857))) (node (node (node (lf 10134560903) (lf 1080971125838446656) (lf 10134560903) (lf 10134560903)) (node (lf 9076653869361651925158) (lf 950352989795991572) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135043605) (lf 8707628896098669903892) (lf 64327135043605) (lf 64327135043605)) (lf 1153054011731804368)) (node (node (lf 10671546515) (lf 139650460008506) (lf 10671546515) (lf 10671546515)) (node (lf 69823216705567) (lf 801728703729385480) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056415) (lf 1098981673909780540) (lf 2056415) (lf 2056415)) (lf 14020088513050675216444)) (node (node (lf 88859811120682653817520134) (lf 8855337962174994251806) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6912860231) (lf 87970459795468) (lf 6912860231) (lf 6912860231)) (node (lf 15906709733) (lf 1153035865225297962) (lf 15906709733) (lf 15906709733)) (lf 3424565)) (node (node (lf 16040583335) (lf 8855446063959214129210) (lf 16040583335) (lf 16040583335)) (node (lf 1062970472298815690) (lf 1098979471933243404) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 68727060930637) (lf 1153049060707205182) (lf 68727060930637) (lf 68727060930637)) (lf 3449251))) (node (node (node (lf 900812293645844612) (lf 112160789856286) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 34638710399019) (lf 1062965521945559082) (lf 34638710399019) (lf 34638710399019)) (node (lf 729111) (lf 1153035863748902932) (lf 729111) (lf 729111)) (lf 134706416615636)) (node (node (lf 12550627467) (lf 113263388508236) (lf 12550627467) (lf 12550627467)) (node (lf 12819325087) (lf 6567806576947399835656) (lf 12819325087) (lf 12819325087)) (node (lf 15101305037) (lf 1062977066146562152) (lf 15101305037) (lf 15101305037)) (lf 140204578889919)) (node (node (lf 3825541129) (lf 8855301938875533361192) (lf 3825541129) (lf 3825541129)) (node (lf 110514274869385) (lf 1044916484389896204) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257863) (lf 8707908135768241799218) (lf 15638257863) (lf 15638257863)) (lf 3547567)) (node (node (lf 925761) (lf 954868682440998976) (lf 925761) (lf 925761)) (node (lf 8781650092566125297862) (lf 140750642249740) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080994218402152652) (lf 8781713156148537688168) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3539327))) (node (node (node (lf 5301854223) (lf 131952670539816) (lf 5301854223) (lf 5301854223)) (node (lf 138001260109995) (lf 140753327775852) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827015) (lf 801734202898137130) (lf 1827015) (lf 1827015)) (lf 17249001657)) (node (node (lf 10551960982613777399830) (lf 15033401440) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115557171361) (lf 7010591485112017682440) (lf 106115557171361) (lf 106115557171361)) (node (lf 1585320401457348688) (lf 9002839861568947552294) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3187075)) (node (node (lf 90068884532266470469812234) (lf 8265069181109560524844) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8560262142083443769480) (lf 17181179916) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16175145191) (lf 8707800052675719594040) (lf 16175145191) (lf 16175145191)) (lf 3473749)) (node (node (lf 3825623061) (lf 8265069198701746569292) (lf 3825623061) (lf 3825623061)) (node (lf 53331750395977) (lf 140748226936846) (lf 53331750395977) (lf 53331750395977)) (lf 17114734831) (lf 1597564))))))
set_option maxRecDepth 524288 in
private def p30006 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c0c3cf87011d7604dc00f803500622a5c5918ab300ce0c4405180069d7705bc593816515b2155c0a985310a962ca430e85749d6b065400581371d672a5c2a581a316513aae0ff8201156611345964e59872a0e847118b22944707f40ff820116262acc596874f834e113601883dd8a9e04da150c31500920f742b2834c84ef09dc55980310152113409b851f0a8a152c2a781f9164e2ca4596861d14460a840cd81a11cb22b92150c15303c21ccc39a86ff0e061ca43a78e4515ca09b458986b9054139162d1817a944709dc5598031089a04dc28f8ded042e153c59680a903f2288c589826d04d22b9458e8e9305e62c0a511c20b05e22c0c1118b1c889b09dc55980a90062054c7558ae51d661134581816502de3ab456c8b27042e3a3c2ab8ded0e561cb429686430c961acc3818705165a1c8c3cc8535027a391400280371552146400e85a50b46037c5958b29035a070c143444d9d663aac572812b032a09dc55980a90062054c5108a231d1e1ca437f870d0e663ad40d68b13152e082c17a8069165a078430880b9089e113406a8b23004e01ec1ca8eb98bbe3ade2d485ab099d3ad67558ae51d1e1ca437f87331d663ad41538b129d6b2ca40ca815304160bd459681e11d2b187474a8b269d673aac572819504ee2acc0548e6103e62cb410b8ead1606082c58981ad152e2ca403485a302fe3ac6394872b0dfe1c0c3998723160602a40fc86510a5a07cc01881531d6208d60b48235164e2c7430e82f303c13ac610b8a2114462b6409c803700760074554807100da3abe07684ce9d5b3a4c5724eab84ee2acc05481a703522c4c59481831cc207cc596820b0d722c0c1288223163a0bc44d34ea983c23a9639087c10e65053e297801d029e14bc00e86751c9f031c122427782a6393c5728e57032a069c0d48b13165208241078b03165a05940b78ad9164e155c299861d1d4a09dc58e82f11d4f078439b87050f4615d2752c64b04aa07d272bce570a3a147c2a78b2d041e2c4c1368ea383f2005c0c94e57826e002c0068e571d4307e429481929caf395c581826d1626083c59682551d313a4654b800b033e068c5898b2904da39e2727ce4f1d17066454b4e4f9d16085c7488e99165a0834581816f164e059456c81531d42152c2a88e4f16522c8c1d08a969d43155c09b800d003e00d40fb8a97164614a472a8395074217945944e998a9e192c09b800d03ed3a460a981951d322c0c0b2816f15b22c9c2ab8e911652168c299861d02f63a7e3948e9d8dfe3a6e3cf85749d2306b4589820f165a1a145974e8b82a63a2c74c8e9116053a660ca8153041208345898b2d035a2a5c59480690b4605fc39486ff0f3e1ea474b8169164e14cc30e85cb072a0e845918e7d069e15ea74bc24902ea3a563408b2e9d173a4c581820d1d162cb2749c1531d2305940b78ad9164e155c09d87230e061cac747ca971d1b01a40cc81789d17054c2a7864b026e0034007801f006a07dc54b8b2300d206640bc87290e561bfc38187231d12050456c4e898276154c2ac8e530a5e2cac1d085a716513a1e3918e858f861caa741c0d505093a06391813a9cff39cc3864e7d862600d42a883349cf70c4c01a8551066d39e62d681929cef048c09d4e758a8a04c2739c7c10e510f0e335824308ee1a6a1dec3c3096e0ef2738c31306720074273838b077d39be70e80f68b9b1734736c07b0f5e1e243894e6b892e39a627284549ccf05fc732c7290dfe394a731c7110f7a1d92730c64b03f1397e01a8551026539760ff8b03026e04c40b78165102e2c9a72dc5b700ea064a72cc26d1625395e10481ff041a2c4c5798b2d04da25462a7864b03f2003409b456f8ade04dc2a58b290376187431d897c902f2b642b7815912a2155c40b800d003e04b454b8e471caa2b940dd8b2b0c3225f431d85ad0bc939560348e530dfe1c84394813b02f2085c0f2825b03e62bca729c70d00f5394638287990a31393e298854b1652168c30e817b1c9b172c725c7290f821ea2724c1f303ea003428f81369c8f2a5c0498aa88bcf137424a850c8bc7178c28e85e69c8b049401d813c9c871f5438a4e3f9c7e390c4f883f113e9390e20483fd13d9390606880d503f138fe207840307ee280271ec0390aae04f271dce1d003a02a40784e3988e211bc71bc0d31c6b01d42674e3380e2133a283c4f10a0e141437284c907bd1dae3dd876a9c6313c421a8495091538be278849d0dee143a716c4f1082a0e1c1f04e11819e04421b5c4f31c210d761b5835d091538ae70f860e9c530a24713c6b50d6614ba712cdff02320e0606c801c86f70e04239837a9c470c4c227854d067138862a881369c3f16c42d784ce9c3b0344069801c8ef71e342bec7c90ef515ee2be85130af5386e06c80769c331f243c643a5870a0e9270bc38f07cd385627a848b0da6133a36fc4f509161b7c267446588d611943654e1389e60d041c3841307c138461a083e49c1f1ac43744e0d89e2107c26f850a9c172b0455d821b157d38263588e078ca207e2702c6cb1c071c743c987dc9c0316dc267428384e601cc0c94281850613341404dff817e035c08c4dfd81b6044a6fdc24b055e0794110421183ca0a3c1084df9856a37ca6fbc4e9091e134427e4df5819e044a6f9c0bd01fd37c628e8def806204da6f6c0a903ed) (ReplayFast.packedGroup 6 0x4d40068531165a079c73081a9035a2bcc5728261162514c609d8277026a00c45598a97003e07a40ca870d16461c041078b13034e06b45728b290e0a01a41d08e6502f909de54b81e9032a04ec2a5827715ca15145938b290c3a1c14298870d16461c0411ac06907421caa0f4c13b0262152c59487990e0d04ee380800704b608d409d8b031d562bcc4a88b2d041a1e7209dc2350e02001c12d813b0a9e04dc00680311cc22acc5798203162607a45728263163a0be415541e98e02001c12d854f026e00347308af300622acc54b80350016064c2d68b290346397209dc16f164e08d43808007165a04ec579870316261c841078ae50ade2aca09dc16f164e14d40b28ad90aae08d40a98701000e07a40f28207156600c409b854b0aa22ca459183110ade2b942d1813b0a321c8c3e187968adf37c40188701000e096c0c98eb50add1c0e11a8701000e096c3818e488f3b2acc394c031015204dc28f81f88e0708d4380800704b60944155423582a61c0400381950f3a2b943818af3046a2c0c0b2816f15b22c9c2ab8721162606b454b8b2900d2168c299861d1d3e05f2390c25b04be2c7411181f503e6192c0548b2d041e2aca11ac70315e61c04003825b046a2ca40d68b130412082c5598b2d0dff02a4730423584921c0c579879d15ca0654380800704b6168c3908b13152e01a411a8b2d041a2acc758817c846b1e7457281950e062bcc54b80690b46054c380800704b6192c0fa817d0e521bfc39982351d2d1c0e3ce8ae5032a1c0400381e504c22c4c0d68a97165201a42d187b11606080459681ff15661c040ca879d000e0794572826116262a5c03481ad1652168c1318b1d025239643818169164e14cc30e872b8b961ea437f872902f91c0e57285a302a62b640be872b0e061c8c09d81390ab200ec59581c315511ec6572815302ca05bc56c8b270aae04ec743817c8f3b04a40ca81530e02001c0d481a716522c4c54b82950e422bcc1018a23040a07945598b03165a05940b78e5915b22c9c2ab813b0a66187439385cf0e131c243d847218e02001c147815304b61e740548ab3041e08245968b030c9605940b781f515b22c9c10b87208f3b1c04003828f02a6096c73081f3165a085c1058b0302ca05bc56c8b270e43155c30e879d03c11c4e3e087208e03048c092812715b22b94579871302ca2c0c4be81a7162608241058ab3165a02a4380497d82462b6438981651606049c579812515ca395c5598031015204dc28f854f03f22cb4136820b16251c4e0928ae50e2609dc40bc54b035204c2389c12715e6049457281951d2204ba13bc1e70e0e09dc5964007800e1c4c0ca8eb302611e660d18a968e27001c3868b230e26152c0988135035a06a4006800f003e00c45898a9715ca2acc034820f0412080c5968b0315e6192c0fb8217044a3a3c56c87290e561bfc38187231d1205643448b268e27001c3868b231652079c59687050e0e09dc5728713026a007c54b80690742399a389c00703ce2cb4383827715ca1c1459485390e1a2c8c2a28b270c3a2a5c0bfc069074239340bf470d806a154409a47079652397c098812f164615145938a97077a18741d0897d1c8e205c0e0863a8e0b2ca42d085a316562b940dd8e4684ef069c5898205041e2bcc5598031015204d428f818303f1079e594854f026204d4006801f006a00c454b8b23077a2acc13b81e70b462b940d38b1304062bcc380c1831cc109de74a8b2883cf2ca429d83a10b961ebc383871300f601a457281a71626082458186890d0a1904472400782a609dc5798007160607f40ff820114463aac5898ab3165a2b940ca8129035a3a3c54b8b290e521cac2d186ff0e061ccc3d487231cb23a540f085cb0496144c299813b164e05a456c400784ee2bcc72a8007035205bc5938b290c3a14cc0b28ad90aae054c74e816f164e2ca430e853302ca2b642ab8153043e2c7474d86ff0e4206dc09e803b1551001e003816f164e059456c855704ee2bcc0a98ae51d5a3a3c0f3872b0e061c8c09e80050e0a2ca429987008e0b059456c816f164e155c0a98e5515ca3a3c39587030e4604f4002800300021cb438287990e521bfc386827715e63ab40f381290256001c0d68b13152e080c1028ab3165a3a045918e23072a01ea740c70d0a6e14642cf85a516563a0403d83950bbd3a063128b2e9cab001c0b78b2702ca2b642ab827715e6054c740800b001a007c01a812d00622a5c5918ab3062214dc1018b131d762b947498e8d1caa079c396839507421c1459487990a32167c2f24ebb964614dc2ab8e5d0b5a064c2f0826b0c222c7410f8e9d82763a2e74e87209cbb2c8c54b8b29077a0e8472e4e81800e05bc593816515b2155c13b8af3026e14c42a585510a9e2ca45918b2d06221914380856f15c91e7639b813b0e4b1c14392456f826e1544591854b16522a5c1de83a10ade391a380ce450b461cc4033c5190e121e72003c0071d162b92003c19502de2c9c0b28ad90aae09dc57981531d6a001c5958067026e1474298854b0aa2153c0c98b2916462cb40d085a106221914589851904d61e5c58e8703043e3a02033c007032a05bc13b8af3025a00c454b8ab30346081c5948b2d0b5a1784342863e800f06540b28ad904ee2bcc0a981bb03722aa458e803b043e04e439087230dfe)) (q (ReplayFast.packedGroup 6 0x1c2e3c4870a8f0f1f043d945198f3614623c2c7970a3112c63c284b08f071e1c258446d8f0611b2793c6ab019a3c9a7adc557027f048c09f4f59817a03fe27780fe89f713a427d4451892e138c22846cf89da1b3a6fcc4ef1bf13bde08d8ef6965710d459543b780520eda58ec2551639384627b8e109c1f13d47074e1789e6385a199c31306650cde18983368ca710e432940af887602ba288c4f10a21143e278850e8a1b13c4286450b89e2142a22cc43508b1114e21a845288af10d422b4393862e0e4a19ac31306690f8627983e0869b0c541a643e389e60f8a1efc4f307bd0f9627983e487cf13cc1f346ed89ea1bb2372c4f50dc91ba627a86e8822f13dc08b4df589ee37d2088c4f70221044e27b8112822b13dc08a46e789ea1b9a375c4f50dd51d9624d87649e4b0b6c79242cf82360b3a779c66d1de5383624d8e0c9bff13dc6ff4f57805e0eea7aac00b011d3d4e24f85950d353d4606282e5023313dc08c4f4f8686122a7a6c4e701e13d2e20285bf1bb13d2600980b89e8f0e1c1df4f45829a15b272fc4f50cce397a3b2c4f109be107c28647058e0a1d923c0c7810f9d108e27884229e8715142ce4f418cce1bbc79fc4f51cbf1ac472f44fd89d213f279ec3eb12f51f4e3ea84ed0fa61b2a76bc4f51dad3cee3ea87d31e731aac27682bd0cc61b2a765cecb1e6f117c22e8e048ea713dc1748752888710cc2214ef98cce1a626f9c4ef058237ca3dbc4f50f6d1e4e1a08ef88f031e4c3c047718faa1dc279ac02b00b13cce2ad860e9e631a547798e5c88a310d4228456b886a15aa797c47709121a62796c6690afe1a52795c48b0d2a16541a6436b88360daa726c4ef1c99392617b8e491d293ca674b87589e4f0afc702c4ed1c093ab62768eac9e4b13dc06280db02313c8e1c384ce9d7f13a426a86a31d7d08fe14a8cc0847b08f4244823e9c0b381407f4eb189ee3ac2790c29105ed1ede16e87b68e8b03343a24e6b886a39aa3a2c22104ca1d143a5c7c90e953c7e219831b08811d0e3ea87428c0b181478ec66d0ce214ba78dc11b09ea3bdc16b84890dcd39a621a8e689e3312bc75a4f1789e2109424d850a8ebb1d7c3ae4f158fb61dd63dd87749e2712141be4e0389de0b047014ebf8d963afc27e4dfd89ee0b8c6fe4f0b89e204747854eb39c4e3aca788c4e701e93c3e16282a5060d0b3e06782ce9e1b10e42674eb385b20a1414381ef1d653c2e06282e51be93c26040801c9e0f19ac34c4edf8d463ad2211c4df0846142a701c6a31c0637ca3c8c493081a13ea38ac7570eb61f543c987150f223b7c07f471f8ebe1c7a782c7191e0708843a3c7bf0e8d3c0633486650a5d3bfe24e84e11ddd399617b86ab019a1d5c3ea8e649c07380c75a4e4d9c9a03fa77ec7570eb61f543c987150f2203fc25284fc9d570adc7558eba9df713dc16f8dfc9df317f41ef4ef789ea0b5c6fa4ecf9d9e1c5277ac6af0d5a14ba779c4390d5a194a778c4f50d620b8c3764455886a138c22a4eef886a1152228c32308a13bb61c383ba9dd714fc2f04ee985ea3292773c43508a13b963c987909dc702a40f9406389ea0bac2ff86ea80c3018400480629dc31ac41554e5d8b16397276fc45f09f93b760f28d549db7196c32e86098c0a18242974ed981aa03da76bc5ff0dc93b561798ca29da71aa414886be9da317c42fb852e9d1f0a6c7474ecb89da3b2a767c7d50f1539962768e64859f13dc16780c502253b3614a86be9d9713f43c587d51ccb1c543e98e648f8f13b43e34ec99bee0bdc763c7910f261d6a762c29b1c8d3b0e24f85950d393a4e278849d1d253b063518df71d6a3afe3c58ebd8faa1f4a75dc4ed0cc60adc3654eb589da198c16086ca9d6706442974eb185b603146fe4e93823e3a4a756c6cb1d571f4c3ea875705ed3a7e15c84ef0f8f13547238e810f8e11743e4878d09f93a7606686a909de02f40f282bb04ca1d2c3e4871701fd3a6e70c86be9d2f1f243e34e9589de0ac406680fe9d27138437d850e9d231e043c987cf0d7d3a3e35f8e191bed1df63df877c9d1310cc24784450ef637da740c4ed0d46391c3658e678f8e1f243eb4e6581fe11ac3654e5f85c21b9a165c6b10cce13d437982cb0dcd386670c87c69cbb199c27a857f0a5e1abc2f886e49cb310d432e8e1f0a5d395e12582f69cab195435f471d8f261c72726c2f71c931c543ea87569c8f1a8c35f45e789e2179a711c4990d312cae24b84e508a515ae271832308a515a62b5856909151ede35887538ce61b9a026c56b009901ce03984ce8e5f1d4c3db872e964f14a42f04b23808a122a283c47308ea141a58ec66b093e166c34d4af381722b9627280f486430c441d0832095b3192c0fb4ab38ca207da3b3c7890ecd2aa628f81f68b93184c2e44a23868a00724bec311087e0c7a2e4c5a10b911ef630885de8f63125c245404d809a054234fc0331c451a5e34b84750d3d1e8e3de87a28f3b169c2f040dd81be037400e4799869e0e5473e473b85ea0782387c7c30e1d1cae2a585e08e431554383c6190ae91c163de87ac876f0c4429e843f06410ec61db83b1099d1c0e26483be8e031cec3de872c8adf151409a45318a9604d219cc049091509de1898338846b013424541e98ab616720f3c5a3024a08d209dc54f0261001e380800704b604ec0f4819504ee) (ReplayFast.packedGroup 6 0x10b2840c385079541fe0c18280a0fb13243744f7181863dc283dc2c706153ece25d84b905ae3ecc16b86e6a0f317fc31c50558546415283bc28d0b761b0283ac5bf0d521b02839c08d022941c60688393099d41be06881f2a07f40fc082506d81a203ca835c0d5054a03ca748ce91088941a60c981bb0d5e1bb23bec77d0f96164a833c5c70d81419605280c89e9300247a450638016005c05c5061806609da1b8c4a309f90d861b88361091515762af855d0915417e3b683a8a0bb198c3e9c7d309f5416e05480b888870c6c22147818f02391a82cc77d0f961b0a288c41d0a21415e25284a31c094156163905383060a1a828c1830511413e3318f030fb13a160f087359d0a1cd2550cb3f01362a82826c41109fd2cae15a80bd0f720bda195c32b016e2caa825c7090b95392e2e58e4b02f94126129866b206d1f4e3e9878aa08f127c2ca8376a08b002c02d4f0784a63c1a821c06f0039410604683e68e5716b439544339112047c219503f9f2a0f3281ecdf7204f3c643c550199bda03da803c317099d3b362ff86ea89d317fc70744339112046c80390191122224c44b889510aa134437c843311323b04442901f04a640e444344338df2134433382cb110e033435484331d9a409c442849f05a2222c375840d0f2217a42fe878b111e1dc419e807f079910ce27a84d109d210cc38b8e430f061e2c1c190330f220fec4458793111d40261299008a0771be41299039854a40d281bc6f91d8540d61638308a067134427d4ecf9d9e37da80cc889023e4062818c6590b253b367608fc91d9a2262817c2d50c1a1baa816c55b1de940ae2448118a053052c00e50278fd21bcc33382cb110e3f2444282d11df3094c37386eb1df2409634e86af0d5a156c2a0852ea0473bd43724df38fb237ca810c887203f033415f86ab1d9540762a385a70a5d406680c88909df31bcc77c5019912e222426c8659112637dc3c68e970b26221c80380d5054a15f422280b12032226435186bb0b7e223480dc4e701ed406626c86591bee1e3474b85931d9b0b2c44345938d523b3228cc5190ece0c72192c593064a0dda80ac00b2029405e3588284a02b139c7374fc380fe3f0c1e550138b361a72808c5bf1b99403e0c88286a01b01fc07e500b89ce133a804c2cd0611401e448848f1125181e2cb86968c07181c301852e9fff1dd41e441118dca1b9c2f482ad1ffe0f3206cc0d901060442802c34d09153d9605e8f64a0071f1435d4f7580fe3e021d2c4d7074a3dd422050018d5212c27ffc7770e3e04027fec31907813f2e7e580fc9ff715341994ff98de23be27fbc38b07813fd677284fc9fe71ac43764ff186820f7a7f7c4ab07513fb677284fe9fd719943294fe989960efa7f3c07f02013f9619e8e8c9fc7134424783ff06363dca7f0c3370a920efa7efc1191fbb0204043801c9fb71bbc333869c9fb3050c0274fd78cce1b927eac1ef0ca53f4e3318f6e9fa316442974fcf8aa209da7e6c7750f1d3f2e23483c89f930aec0668f589f8f17ac7e2c3cd079611a47e1c4ad01f93f0675e87710d4617ac364846707993efe24283e69f7b0ba40894fbb8ca237b27dcc4410f021aea7dbc3c71e2a1b227dac4e101e93ece24481129f631094270849b0a193ebe0678fad818a0b940894fab806603c27d4c4c907813e9e0a486750ad93e96335869c9f4700bc02d4329892e19741948ee69f4301f408c4f9f8b36164419a4f65819a3d927cec03d00b53e6e1758f998d621b9a1e9c0d50d620f4a7cbc6e70dca0ab42f4810307963e563ba871a9f271a8c3644f91890a1a727c7c02f07793bf61728efc9f1b12ac3644f8b895e1b2a78cce431d7a37ce78c8df29f131e5c3d04f8781b604627c2c02b00b53de61608f791d690f6e70f83db07253e0e1c583ba9f030cf41e44f7f8f0a1e827bec1c10dd93dee2a385e08f87031c3e14f798fba1c740814f77893a1bdc285477b8ef611027bac76f0efd0f4e37283d3099d3dce221857d0f1a13ea7b8c0bf00393dbe35186ca9edb1e242ba4f6b8caa16ec3614f69870e0f7a7b3c49d09c214327b2c6ab057638127b1c38507913d8625683c8815f02fc0574f5f8a860cd27aec14103993bf60a082449c9f051c7274e8f828205d2710c0351c413a361c283c69d133b9c738c033066939760a0823c9cb30ebc2674e458cd61a6a71ec6550d753896015802f08a51f56021848a8f930cb477347c3818200723e0c0331ce11efe32d8e5882ff14ec0bf47bb89aa3a3a3dcc4e91df91c5627487148f6713dc71247ab8dde39723d3c4d11d11079e0ce81e68423092c108479388361e4a3c8c4e90f21172629985c8864314ec190479b82ba38f23afc1251d1914060928e44820313bc0804139824604e2275c4e90a0107ae09381ea827b048c09e417d824a05f20bcc12502f105ee092817a830304940c0431d86220c7218fc311063d0f2627583c8888b10cc22244418866110227fc4e909fd1b2e27686ca820b13bc08240fd89de03f2081c4ef02051b3627686cc8d9313b436446d189da1b421e7c4eb079d0f3627583cc878f13ac1e343cb89d60f2a3a0c75f0e811e163e187848ec71f0c3b147978f861eaa3b7c7bb0edd11b63df846c8e7f1efc39f47838f921e0a3b6c7c90ed912c63ea84b08e931f543a447558eaa1ee23c4c7550f4d))) (q (q (ReplayFast.packedGroup 6 0x46fe29185dea37b00c405c51bb8d72378a8dcc477048146de32486b6a36b01fc1e451b3807a0162060c23d048a03040fc51b1829609126c6cd850c3236328d7c6730dd546b623884cea357147c29485dea3530a5445c500189de400285fc3ed217d469e2a58136a34b060c7dd51a3829205d28d0c54f026946262728df39cd6462238cc7191be5467e1a483e6a33b1394267519b8306072a8ccc183038d022e045801ca32f38642c946718ce23b328c7c6a9231d46562e9852ea1a3434431c519385aa3b328c8c2cd060d24ce0e689330395463e14b90668753171c03c83a8a2d3106c8b4518d80fa0f9a8c5c6a30fa51dee1ff831b0ef613ea1f1c3e307ce0d042184e3589ea1ac471a8286a1373a5c3b684db0b8e426a8c4ce7d08b109461288e8ea29b11d423b9024931b035415380f4925b0ad4158898c923324648a6892ca30f32d42848d9490db07640e9886c8f0b1e143da5185870a01fc07e8f95079145f68be8cbc9fdf128c7f7518383f2091a8c0c0b5016e00728bfc5bf0d7945f66d985091b4945ee17086b122f303541539052a2ef034c07a51758326147409b5173862a10dc2455071802e10ec83851719afa36441d08bc0a2df068c0cc8d3aa2db12e426680f0871f034c1c78076a29b0ac48a6516b8fae1d2c13251698c023fc2800c0cd2001459e0428e16900b201400e516585be423a8b1c5eb1f6d4586339866d03ed110e26b8442a29b0abc1598922a0eb136c83a506980de41a21edc4b707b53de605e8f788f7719643dd514584ae4512885c2b72215439e0cc90e693eb27b44fa50e187f24382876c5ad21d944de3518ebaa19b137c8664083871e020a7c1c4e71f053fe624e8ff89f7b03147de479389ea1e4a190c02706413dce24784d11ee53b4624a91368e9b1a8c15c8eca8dd309943a6874b0e3a1f5c8a646718ce219b477a8ed10dd11ec621a87b0a2bf0fcc19e83c68963390c27786a91d2a033423184b0a2bb133c1edc07107b543961c290e4a1af1aac86b4ee9852241d2748c2f11dd1211e37c830e9043456441088470b8621323bec6591d211116268848f0cb21df4222515b893242e28acd1590b7e171c40f5159908a170440c515789ce0f028aace971c8d454e1568306a2a3125426e8ee69037206c41185eb103d453e35b84ce9ba70c4c18b83c09ba3374430a8dd2a29b03348a5c2bf22931b2c8a3c46b01fd45162cb817484f309e42674fe7857e3f9a3c7c76f0f1d450e5de819b1725411e1898315208d450624c913f89ca114a89ec49908a544ee3778fd6a273437c2ef85a90dc944de26e8452a04b050416c82449fa3161c7e845af8ab616bc29746c5893a1bc43338ff90dd6409437346bd8d7a128c36251358bf617d429751338282090a898c5b90a5d1e6e091879aa25f010402c512d89a6407a535c1a314d544ae27b8120a25328e40cc8a62a24f13d427891258b2e1bf2891c54502e200b40995121898212fc82945678ace054288fc3850d46435a88ec37500b940a6020803d039124ce0c29028925f24cc18d892ea237442449c4985857e26120f3c53b03cd44660208150a22f168c0be51158b42172a7b2c6631ec9444e30c81e0a2230d3c213491985720adc1598918a21f13d427886fca0a3130425f84f509ee4144176510d857e258a48ac2b31229442e16082bd124943fe01c90fea2130aec4d45107843a39da035c06b02f904fe01c813ea20b16940be51038c3215542bb5101807643fe2ac813ca1fb184486f50fb8baa14ba87cc03b21ef155c09e50f589fe13ac250845b079140ce2479032a1e715dc878c7890e4d43be24f805ea1db152c0d485e4a1d70da473e50e98a26145c2e550e780d205f2872c33d07e60f22871c08d1e4927d64fa89f107e628024f6c40513d943861f783f513dd27b61fc840b13d927d61f683ff13e9437e2d385de8bf317e41a383de8773138c1c384170bae0cb41dc40838106386a1b7c36f0a8600bc19b50dd8a7e151c34a50db89260fcc27d40a7814e01b400e50b7892642da86cc49309d5435e1fc85eb21aa1b2422e846709f63f341e350d58fb61f743ba8ee5078e116c27d50d389ca03c2670cce70c3a3382868c5fd08521902867c2611a71433620a850aa19706645d350c98a9604c2863c40708222392862c11b2145430e1e584a109f5430637486eb0ce23bd285fc4d309f502260448083003942f60188458a17700c401a8452a17313947735027a04e13f282fd05f0f1942de26a84fa9c1f183470750b581aa03d2859c1170996121c1f350b19636025c6064f09a112427c6fa80cf022a02dc0618f08a15f12e425d8286a15b05142b650ab86820f641bf50a9885e15ac21650a79bfe429c08c87b309960d241f050a7890e030c1f0838f003942961f283e3090e132c08c456b892e15aa07cc4e5016e03e2851c0cf01e93eee1438fbb05012b9670e8ae48703422408b811501860e02850cf1d0dd5427e27280cf01e103be07784bb01f1427677a86058dce1814374509b8d7601e47f7509981362f9a84bc2a50615425628f81f4a127033c7a650918d561f4a847c0db0229423623b848706f93b3e7678f58a117104445d4ebf8cc63afa74ec2951d39088632c87a681af081411040af81ae02ba844c0bf1be903ce06780f2a10f060c0d750859156079445e508387b2) (ReplayFast.packedGroup 6 0x16bc2ce814f068e459a826c8ab2452198c1608f190f16415c27f4e3d893202dc21a82a501aa139c26a8e3d10022414826878b0f1a49a474b929b1132469412992cea5370a7c94d4e3d89aa02dc35192c12596094c964904d0f1a3a5c05b825309320a940c192cf035e0c4c2dd8e3d22b54b2626a849925a213fc3c883fb25914b463fe86a30f1a3a5c967c2a501aa41540c184c9035e3fc42dd8531259b38f495852cb854a03548d2c2c723494b2646c926711dd4b0e18c915aa57b19a434e503d91f240f445552a789aa4a4c3c68e97254e23ec48292278cb2489a953c6a3053e391c36086590b8223da949cdf7252613fa04ac2a5255a02c496192bd012a0a7c9538432812b088447d86f917a21a8c96390350d46135494f88a50fba3de4772809509fd4b1e26a848f0ef94b163c584fea5870a9495392c1816e113409b832d22b54afe0d18bd0a57b23e424784d1206a241c81388aaa2ab45543c652bb815246f295cc031035202e40f68280a56f15146f751b9a3721a6a95ac14502e94a562279294a567151c32f52b18d661ad47e88e270cd21a6a957c6bb04161b02956c2a501aa406a955c6a30d814aa604d8b46a54f176c84352a58caa391a951c43b087207da950c02d07b93a3e2cb8e8ea53f229476f88faa4b30c64936524d870e467a4e5d259249a272a92cc40b24b14a763318e04a537170436052998cd6165c8a6869a88ab126422a52978b2a0dea2c8c38709e619ac12982c5054a0354273914d0282393c2c8823d02ea1a6c0f7802d0a9e016c933865e9fdb3fb43ee52959ef60f022c8c5870b22389c8078f0ca527104447b50358df2094c81a4f618ee2390c03f8103020211a47b0528b83fa35722c6c58d25154a4623b8246a51f0924120528da2f22222945c5810a5d4a261c58076a00f10dc803528789aa1b02507d2111bee283a942c07f13754a0e20884eaa503499c478527f8536369a93ec3fb138d49ee1e083bd070e10ba93ccdb1033634d28e9c63323a549de14989a6a4eb13547235273853622aa900c0d5240149c635484d5242249be70c86c0a4db1344220521b870e486c1f3522d8d521704916497183be074c4b8526b884218ea2fcc0b5016e1f0c8eb43b9886a13cc1c384170bf20ee2934c6a11f9623cc791c4f31e453f2e1fd807f0ee2390c25784ab1f9545a61c39168a4cf0e1c209922a9f8f01fc7e3525f9b4e1ae46ec408b810a022a7fec4e709960f027b9c4e701623ff47b9404f890a013a7e1d25f1f8549962bb831d24c71d8c3d04fc387f63f0a930c07f1f89497e23483cc9fe3139c2ee855107813d5e7ab80f689df0e1c2098ff087730ee42774f0d8a5e389c786525d894a13ea92dc67305a21baa915c4e72455430e38d8e430eea1e2c86151e1a3c20eea926c40b249949661fc89c6a4af132c0785255868e122a926c3f313b144264c29109132132ce9268cb2a4a70c6c47a5251828e013a927c40b09d5493617a8cc0a4971d54393519b85b2466a924c031025d47468e888b2a48f02f415a81029d8f3b1c6fb492d857224b2922c15721fd490e22888b2a4833a4465a523f8062468291ec4b90dcd48ee19e83eb06b148e62a485471dcd03f63bb871f01f948de3bc8440a46b148c2f052338b5a0a0a7abc4e709963d5c70e5231899603d2917c5bb0346450a913c29f244d48b614b86c0a4570c8c1dd4b2380922c8a914c0bd11553f867f083baa41f1ac490751eba3d61e327f3c0cd1fcd489e2e086bc8a0f141c2fe841d096e12e41ef84850dc93f961f58fe4a44b18248c252239176488623088eea43f3d247c2521d851e270290dc479099d0cae191856b1f060caa90cc4d91da5485e20a850ca42b0e0c1e347b181aa133a195c32b0f624602909c5db077d484626a84fca41f17fc8c2520d87fa103c469520b91b20fdc47752098c1a46127f7c5c700f23fbc83343a389b61b0425583a2a40f0a842454f6387da3d8a902c0bd24070cf48fa4985858226128f8c38523e11e0e3c184ce9ebb0b647ae51f580fe0e148fa518d9c8602f406682bb200204141c1918ca4030a9c07b42dd8ce60b747f951ff8a920cca8fec2d922f1419e26d829d20cd47ee26d8ed2a3f3080413251f78936106428551f582063e548f84f298ce60b9c2884e359da63ca417b47838d6238d414385b78b6e0e4a277ce27099d118e45f82a71131118603f838509b613bc06682b10d520404230871708c61e0a8f9c5e91fe547c61f883c89eeb100c1c28f74a3df089c24544e985c213a28f6c08f0389288e18a8a22a3d73a5c35e51e98b761af28f3c07917e5461633982e70dd93b3633982e71d99144637a8ecc8a0f1bd42fe841d0a22141c285446189de0e1403f83f1230a03f423087830e2d479637a8f16a3c719cc17386ea93531a8c35489a8a3bf477c11e518f89b6463a8edc4b923b5478626580f6a3bf050443e51dd81a6133a8edc4cd01ed1ec63e187b0a37f146c8df514f8a5a14ac18b914ea3b30f9c31683e0a3af091411e866f03f14756028887a9f9f00d47e751d38c4e1b928e8c31b116d473e0188134a39b00c48d351cb8a3a147c35b51c9815207e23d8c3450f61471e72d84ce87570aa42f143a7874e12841d551c5a38a0afc15d899aa38b270c160898a9aa3080c6a84f5f86ce3d7a8e1c165038d470615485e319d1)) (q (ReplayFast.packedGroup 6 0x4a6e2da8192a51f13dc0679006a5031e2c3ca87490eba099417b81e3251d40963358255204949b63b88ebd07953be616886730de6126477c5267893a13842855261a27a197a92ec1a704da3a840fc801722e9017e016856e808301040b3805ea4b3033c08a522d8ad24012912d1350c7146d615183069f1b134c20384fe9e0f10d421c865e8da319cc37643cb879a0f2c2338f8c81fb0fec774878b25a203f21e7c103020211a423584ad095e0f3c78a86d09d830fec94f8ec10f163c1a8cbc11d1be9464e35886e4a2d3003400481f70a4a0542750c00d001609b40d38ea093570e844d550c386aa0c7283bc1a9234d3f560228049091612647a44fcb84ae0c3a790c2af1e413f1624e86f10a1d1df63be845d1d013cae15c8f2a9f8319542c94fbf9dea489279bc58f0b0a3bd279ac0cd0d563cdc2754f2b9d7a390c9564f078206040422f925c9dd31dc472192609d831c6c861877508b60f3207ec4ff09d6128407e4e5589aa13fa729c07f1c861dc47b082ad0dd617a47e24e1385722b961fd8a0f9ec21e2c8da492d9fa21a723e4c65d09321f2248cc92d12310f6e26583da93f319bc7ea44438922110a4dccf2d1e550f4e27983d29357009c729474d89aa1d3207cc0f915c905fe092817e9333136c77445f98cce1bcc8c944ef9f7e1baa196c34707cd0c96192832d09de17e44834989871216e22fcc989064a0cb427789050822266447d85f91bed26662288655120e13548cb84fe8bf313443c68e97206113be80f82bf22961354268878b236a4a0447c432d864a13bc48380fb09f204844c4832509de025448288dd254e1e3474b878b1c863f24456832d11f61344818432d920e094c166880109aa1aa414a8593245a1b0432a88990b7611548ad82a9035e02dc1968185026a05042fc44efa03e452c26a878b254e236a192c989012a266419288be8827166c1be4325893e03ec27c8121012a26ac45b88bb091e13446fb8411204e1e2c44d8e430ee2094c7e388b5059a077470984ef0682104c43881c1163a0c9411e89ad8c96197a4d5c09524ce26ac45d88b5117a01fc26a8fc1258926ae20883fb1371266604a88bf012a262496a8999116e1344247878d1d2e15f427c84e7117a1a8c32c926d25961aea4ccc095131222fc04a899925aa1e3474b878b0ee2390c07d84f902423c6445d889b1f8e22d41c388bd0cd6094c3f7849909ce1354351929b110e0b3415489ab135a11548ad83b3035e1c340c28e4f230126b633586550cb61aec06085bb02821c341e049ab87760efc2dd86bb255e19545dc869b01361c340b880069333104420689ac931303ec27c812113121e2c6fb89ab13f23cd4824899908be117479388fa933337dc90889991eca283a4fcc9ab13121e2c9538f07203e135446d49ab93121e2c6fb80fb09f2048404a92d51e6a22da4c4c0fb09f204847218e551312452c7e489ab209222b24d5c9ab1bee4a9c4fc49ab8f1a3a5c47d84d12062241a4c4ce55012a26ac8b489891bee22da4c4c4210f1a15f445f88b7091e03ec27c8121117a4a7476082ff093e165437c90370d2e1214335865506ee49644c449ab9caa02547e58df7254e26aa7e5c09501f613e40908e551f96105c3c68e97117a22fc45b84d10df23c6444d86a304a60b34300830920ee18f27c8c4731f213f2e45f92d50f1a3a5c45b88bd253a134414686591c8d395607d84f902421be404a84991e6a4b4c8a58f071caa105c96c88dd120e0a542068da69e0f4a9c46e4e559c863f248a5878d1d2e23cc45689071f960a5478384d51ca93cd624c86f908421654191856b06f60ddc24280430d3a095c79a52d381f613e4090809525a64b5c96cc417070e10d427380e701c6115479183bf0ba246da96bc6f9117e3c64804889aa5a7025496992d5a54e22c2969c095117e03ec27c81210f1a4a7474b828d01ce115432a927511794a7678c86f9113622d4129929f055a0c228a5c0cd1d7a390c355914aa53302f494e51b580fe0fec94c84eb094a128422d81011f2a46d207ec45f01f94b4625284fe81fb01fc07e83caa59f1e543ae8e56a5970c642dd927aa59318348a34fc380fe0fec94c84ff055a1e2c3768e430ee217a47e152c19e324b1295cc58b0d350dbe1b7802f066e153434d52ad8202040c2578464a54f103486c529f87f63d8294cc3fb09fe3d843c552958c6a18bc1de52938bb610841df526981aa0a9c80d51678bb6060c15381ae9657092c59551638932122a8a3c2e11fe541362ff913aa07b165c34e4095812a13e407d82cb0241025627c80fb012a0bbc09046cf9c863af436686cf095e451a7b9c64b0f73153c32f437185721d5c3ad87b91d7a3b941b884649c7b1a8c14d85af84963aaa2c8c2550d35053e12a9298812b025407d84f9024102561528095255a053c2c88903120e40f471e85af0f161dc472184111f8e0a94162841111f223c41c392b91ee538f60eb84328b5f37dc47c4591816213549538221252610cc3c58ebd253e0b140c192b9035d053e15280b71c7a241c3ff8903082241342d7878b1c861dc40a78fc711e2060c2c890578a6206ba2d7c4eb09fe436422d845d0946128446d926722c623c20a7c66b04a60b1448187ff093202d405b843501aa139c72187711f8e23c4279838724ce133c35a86b3252a456c34d8591065a) (q (ReplayFast.packedGroup 6 0xfe482387fc84230c4c24c915b09ca195422980b11da608443a087d08fa7096c3fb852b0a5a1ffc35484d50d6e200415980cf251e139427387f90fea123c1f68385217e41743e9878b0fd6119c17287711f41108e24e86f708453e861e480c51f413a3e12a8e8e9dfb095477e539f885e001a9cec66727371bbc0315399893a1bc4980500789e2138406a9006a72f12643359172a72b035417653938d461eea02fc17100bd4e46335939085a31bcc12982d106114e4627b80c522e54e3e26284bf09154e361528280938b0ac44e25195a17615ba397c5d923290606161872f030100a629a835500514e2e24e86f10d294e260d3826d22e94e1e0db8308a70b05b48d050e78b46439a9c1c09318194b2e26a92cb20614e060498a88a6ff468434a537da42211747b74f6b9ed618e2033c1230ab2019a84ad09502694dee2ab92d294470dfc1bd832714454d96335825520790e3e335859704aa1a72042c4e501aa03dc8c0818f010a0e3a37ac2d10ce6094c37993650dcd141e37a85068cdf19bc0f782409fe7199c7f94ecd8dde3b3281ec49d0dee40f29bac3fd26e94de624c8e68a6ef3a4c444537585724dca1f7c3ef0b7e1a8c95585eb1d1a1f129b9c5eb079601fc1e75371811a459277ec0c50cd63bf291dc09124754dbe32a9236a45b42ec1ee4235846a48b2700ce0105154db63348665203b190480e863ea6d712647d24dfb816203ba3a1c7431bf519b633681f4a187008c8615369802a006c0649172a6cf126434e53658cce127c79b869ca05b199c97a902d0dcd4cfe26380f4a12f0b9c16a82589e7b00ac05c43b989c60ee2784c11b212d25de08d82d31e1108ce44280bd10a908c61188233267d1d160f2874492e725cc1f98f3c92e725dc1f68972a6c714fc31185e092fb14dc1a8861712fa0c729a4c5550aee4d243cf5361843639da4bec76712f94d7e00981f8a1e705742ab8355004614ec962879b0b8643ca9aec195025d25f63d28572805300a44be535b832a38829acc5bb1c0d4d5e0ca802d025d4d5601f8058a6834d042b94e8b8aae3a2a9a9d1c91c8203c29a8c4850d294d3e34a866b269719940fb50f1832a47340774579a1e215e29a4c7130f354d1e2a78195093204dc27290ba93bb4d2c01689dd0332026c55e49dda69600b401a801f1c0e152c0ca8b73151227745be813b0bc617940a986110a52197c2cb843d268e2dda4eed34b005a2a2401a8b73032a381c2a58def169e10fc864934f03a6075c0508b752692277412b820d16d94d3e32a934d8a9637bc8c44b69832e2da29a5c195234e381a9a4c63316fd4d1e29b8355063e498e931857aa68b14a42f244479bde0f7432f9261088e42ea9a1c34f00b54d063d1872c9c0f4d0c9a0427184e2381a9a1c1a3033232329a0cb7903362da299fc14b2459461e8c38d988fbf0ae436743cb8e3e1f7c38d877500fe17ac1e544658fae1c5c35584651d294cf624f866b04aa404a99dcf8501e142f601a90bca6733dc424543a780f2171c1d343cd867a0fdc1e646cd8d561b321d4c38507513cc63338f30a66f199c37792ff0d2941f606d84ce89df41f427753358cce1bc47cd53098bd21b32763cec7051e4c22999c5b107254cc62c987c50f9e390c7728e9508be4842997c5430d294cb628d855b0cbe1a52972c4e725c92636273898ca657139c91883c0a65342bc85a523d8cce48f47e250c38a6e430a993c0db0d620b8c14352eb8ab216949754e8b9d1604f26e7cb3b1bca0d546e753258a7e177a31bd2ff0c6d486e27984e724354c8e175808d0dda132426683e7090e0462892ce23224a1a6a039ce5b0b5a01cc0c95321885a1144217492b851e0a6c495531f8b4601a403d8e7f02f94c7621c81f8a6371b740e4531990da22240e881d712bd398e731807aa46b146c91a531789320cda801c4a520053b7614a8edca37746ec6f3503f867a0fdc03f903ea62b18ac97f5313a4c615e2746c7711d7a3a3423386c8a42f137c90b53118cbe1a6a987c2d306154c36169811b060d1ba635580cd057e1ba2985c6ab057a45ae0f2916b1e714a860a092a102e93fd622e8ff4a6130acc17b52818f16390c06682b11d2a02ec9405307883a3dda79fc6670de23cfa982c6f726014c0e24e930189c2047428752ff8f561ab489d52fd84963c8297dc2e70d8939261478e489f17048466543718eae0dc438a8ebd08ba3e2a97cc0c5232d4b8e17292e29e6b3cd48a5878aa5ef029405c502ba0561bb2920c5d70a5d3b5629f86968a330c4428c4e91a4823a4476a52f58cce1baa1c8c3910b72133403b5131886e10e426184c522614bce9798c23197e083465152f3a5e630841058c30a5e708241078cb0a3ab475446a406b8b4601aa978cc85196a09741318c82990b09741308c8497ff2ffc0498b7ea5df185488a52ed8e4e1cc4975c13d000605f2974c0bd02054b9e24d850aa5cb0aa4862507385a641ca971c0c5011a4b860678118a5bf088c0f952dd96360d546d052db86860df296cc49f093a10c296bc38d07cd4b5630c861d1bd146d616391b4a4db17ac936505f870a0fb42df905f09fd4b4e0bc8e871ced4b4629881af025d4b2e3e78ee52065484e32581f4820b033405e82bb0209105e2738387082e484a962c5370f360c743b18722a55b0fec72a529d892e42ea883c155220d) (ReplayFast.packedGroup 6 0x3243f844539d26114a064c0c90fde1c743ee88008e3b03243f7880b0572114c38e85270fee006400a808f00fe0b6460786f70ff9202e9ba87f68e3b1c743f5480587fa4dca3eecf3f08a51c762298527019220144058835106e0ad42788437226e1f7438e84e1229e032c7ac480b893a13c43339368900b114c79f87ff1c7a2002229c4530ff50f2e1fe83ca8a4f114c29387fa8a5701e45f14527823a149c29588010de20bac91e452b893a4e440ef86c705de138471790da8a4f2014749880701921fdc29585270a4220ac41f811d1082401c35888430c1e17ac0eb8889131a20e42ef85bf19cd201e24e9304900b114c41e811b08a6032441888050192114c41882c9059614ac293860f0df23c22402c2c91d62201440e81d710960a946e948058a4e00548da911f2331200e26992c08ff301f47ae47cd89263f943b88e4c88a71fe406487f700320054229808f101a1f3440185e9100a03f440348058bd21fdc1fd88050cce1bbc7cc82ad1d82202c40790811f9a4ab2402c5e90fee0fec07e880b101e2044351881e90070fec401880f106a202442888132072210415c8a0e9007200c40288071022202633386ef2325201640484d507f62b9472a878d0eda2012409c3fb055a283a404c82f1e822122402c2ad0752201440482b510262094766883690273d04411919b10512026415888922f6210a402c5f9039620dc0c18822900713543e683fb0d46200c5078e551ef20ab415c878b0f1a1dc43b688051eea20240e58183105a2094824882a900b201441748099eea0ea440a881320922222402c3fb141e0ae4413903b1071200e29585211016201c40288030bca171c03c8b488f9b0fec03f880b100e203c7a084d310221a8c40d881f0bd2201440183a90b8e01e43b78bf30f9a1be48338808903f134c1c290d51d1a1b243c5845d09f5206e03f880f07f614ac29085e5103220160c1800f0036006400a919b039620141568fd30fba3b9495648198c4e18940498be6901b207c27c842d002a006404787f707f6032429585210bbe206c40c86670d6220846088833101a21142698fc290670fec4198a0f01fa0ab48f94833901616fc407482180fe20340ef88089033148429585df09f210b400a8019011e1fdc1fd90e510321bf47a58c1500fe203240fc4f9085a005400c808f0fee0fec064852b0a4e206c165860f103e01fc405880d1022402c407481f8a4214ac2ef83fb1822304c4108615101a213c42686a31ef2466c454481b8a4214ac2ef882f106a201c419807f0b7e3042229c7f908a5206642886fd1fda2132229c7ff217e148429584530bbe13e421687f707f620647588cd722b2206c40f86fd19b9207e06d905c90370a8c65c86b9236a33743428cda9033046c40c845309aa1fdc41c883f2016417c42180790d620bac94648198a56114c27c842d0fee0fec29382ef255a1e343b68e9710323fbc40f860f0dfa376c40d82a724fd207e8bd81df103d206642290e522f6075c40c50e5908a1bf47f6884888a74a043f887f701921fbc26a83fb1f3613fc3c5877121ca114a947c49f06f943963fb93911e4a127c03e87f521ca1fca940d0bf054a45ce08d8dd2a073073437c8527002a0a9481c9035223f095c0a8500b89a6447a6e9c6f9261d146614f92c6867f0cfc28c47f98fee0fec85f900b1002374c3fc90330f1a3a5c3ff900b10021fe4007801b017219649349275053e1fa26e9c4e70626126477387ff0caa135435184ff0f1a3a5c35d85bb1ba5436e454884f109a38f441f50bf81921fba85bc4e3227941760c182e10d6214b400d905c88a71ffc22987eb10021e2c75e91369f37199c3778f9aa0171ac427a8317086e0354805505d83ee0a2a823c11b261d40de2178fe09f430314970474183322dfa375cd37033636ca108ced1089a4542064c2110fe23e8433384f5019245cc24c87f720ba0fec37540c98e823e8482e90370cce1bcc064904708ee1a742f4800f002a016c3fb83fb0ffe1fcc85f8597085e001c85b80970f161dc41e650bf8a4e14842fc859ca08f003c00a903700b61fdc82e83fb1f421d0412b87f30fce014482346eb8ffe4b2c3fc40c98036005492d86eb05ae032281bcfa10cce13d424f91730de640dc80987fd03ba1f9a809c49f202541763a087faa027095c8095037893e0c4c0078315206e165412b935506f9411e2fc939e8ef7123c3bd4fed8fee14ac29386110bd6183c2168dda990b32d46428c969f431fdc3a0880104b614ac29687ff0d6e1fec1fd84d5203e1f94965928f09ca1fe2757c29520e939363c590be85ab0b541844df981ca3aba3e9cfed1e711d061088e930fe108463ff82110e821f943fb84610fea108c3e8c1df0ff9084610887fa8e83084412d87fb093a13dc21b84e1019e4c04378914e8e2f1c5438b82f708be48443c5878d0e921d023a6d2cf25591c5e26a82910d520ac40668e4d1d2a1c5c3a587419d2e09941008ed2842308443fb87e5019a1ffc354829109aa1d34400866708a61e2c3a08e431bf21faa229d0db08a613fa3a0c2e7250108463fb87d30ffe13dc354829109aa08443f580c5272e1fe43a0878d1d2e1b042dd939d0fa21ff2108c4d505221aa433382110ff21d043c68e970d8216ec3e8939b0ff91f4618983171332455c3fa4741a1b640cc229c7f307d2))))) (q (q (q (ReplayFast.packedGroup 6 0xa1216ac6f305a9471634b86650cbd46d603f833d07ee0442793c4c909964152364c5eb0d91315e6b98c57189a08347308db69e13135435482951e1111768a5878b2506117c22e8f26a35f12e426483baa35b10443e945d18ba249028cece731355356e2a28d5aa3270f9c06451838baa061c0d7516b8bb618e282fc6670dd90c9e193908c9e1f0afc06686ab20bd317e1298f0e909321246d38d83041248fc62f505f852a45aa3a1c45f08ba1d0c3ab4eb5a0be21d23a3c07504f1035e3518663017a0b0475a87d70fb23a5c3a386bb0d824abc06b515984ea09cc8a7c075099d29ce85d8a73234237ca83ec4f703ee07cc951865120f9450e1ff90d89d4b0b7c75250a590e6092c4374ea58c0242926aac4bb0511313662681fd1d4931366aa8209189944d65f88207175d445687c9114a23f12dc25d80769a6b06640cf8d2e9a37346c69b819f174934c669281c692ff0c5418b83df019125364a6819f03422ef24a6cbb5034635c2493d1c51242249c15e894c82e705cc31c497988e64d42427c4d7109d25d68e888b092e725cc4bf897907fe25d2692c601019244d25d1cba3179e066469a4ba3833e065c5d14d1b8332065c5e84adb9a3634940cc8ada9a4b346c698819f173d346e0d081a303362e5268ac5250cea460a646cfdd070131069ac8c8c986f00b489183dd0d2d04be0168167025d30d661a8c371a4a081c68a4c35986a31040ff8d1a986b08341008c34a22b30fc0d18b52a2272e8c0d18d42a1ff08345e050f98332066c5b050e59d463a8409b4ee7a45a3b9a86dc66b04893a8e28e851f1d4543566938199178142fe0b48e74a133426459750a183322d9284ec0a1012e4aa2840ccdf199e0d4466b4cbf8aa20ecc86f4ca381aa0a1a64ac6ad0c8e1bb2102d081040a328c64a909d041648fc64f4ca3840207f40ff8cbf247e308a102cca31926080c1028c21247e32c284ecc93192a082460f4ab385022acc14350819e3e4bcc730800d23413c7e01891c90a3e04d2642cc8525e23c7c12f8c7ea0cf199c373505f90ee0c6c43d46e189921b841f3505d89c61264773450d893a143222bc33508ad412675e8ee526f940ee30e81e685070a0c8e3503981ce37d2818d15d02311c5606682b10e2a0bda815c0c505ca3f7a80bc47b1c3e3c0241ec2e3107940563099114a00f14ec013831c9feb2b2404d8b749fdb3c1c34a4fe18d463de27e3c22d09153e2624f83789eb7032484e860e9e97152c0d68dee9e6b1ab4357860921413c7e9788c949e2b36646aa82631a6d354e2df8d529c5f48fc7174149829209122a1c4990a86197434a4f09a4de13ea778c40d2595150e2a185411dcd3b0605290049d4b07fc62b4e8d8a5e05340604e4d9db61a148d74e2f8e1a153c9304ce1806215ba66ec43b2639298635582b305ee3ab47fa875a94bf14ec30a85a10742172a52ec4c3086a12d47e78e7b06ce0efa52dc15921f129662aa853502c21c1a52bc5591ced05560aa93608eab169488286190aaa1cc43aa85ec947f05848894a2b804e01a450bce63076d259650b805f142e00b42618439086a10ec25a8a5d19ba296c5158de714c238bc670816d147e14c421f8a5f07820e844b28159040e295c52c822503ed38be6f3846f08f61a6a6f3c439086a1ee26edc02d1b0305b402c4cdd886a39ec50b83691f9e337426184b5077e06b47104a17942e28aa66eca2b19ba338450bc09b142d35de0b7856e9ab7153c34d4d13886a10ec05c4cfb869e0182673c62b2105338621a843b1e7920de1aa883699bb131c25a80f699b711bc8d64c1389ce0efa5abc4e3077d2d262ac9101249617ba56dc19717952b560ca819b1bde2d4a53bd22f228606646914a739cfa48fc773470f8f3e1e84389870f1eb6000403d4a0f85361f1a4fcc5471e0d27c6539835514ed26e6206841113e1261621a919c90a3344c6f3815d1679213e2488f1e909b139c7f0484b881210444f746e3890a1b8c1ef439b87362f7c6e2839f1b9921266c18da7041637721cdc39b1bb20e745f9439b87360e845f34845939a0c6c4ef4843a4f610c2420c4df21bd20fe2d290ff1d0e05f213cc27b04f113ae27584d524dd20f606d901686670ccc7fd932e863f0d5418f48398a6615542e48f890aed0dc615c8370906f008c962483585623cd2419c1a7101d0ea626d83a88ef7134c3bd4019803240520bfc19d02fd01ae0cd806a8e5706a439548319d424e22417c667271520b62d39362808300b402043db89860f6a2dbc02d270906ae0d5923280eb01d42db47c989c61f22415c0c9137120a61fe8fc6904f4834905417f8b4605fa412c4d92061208e249924e90430ae44c246c98d923c541e6481f8a361494334858726ce197a382c14d0489173e35989f884ef139c2728276864314dc1d083210c3a1c142e740ad84de02b4730481d9a9e087c6bb481b903620740b0815f15b5207640d8ad502c633ea40dc15502ae0564582481589ee133c23e8112902714a428e865e9023431c47e840911c5203e098812f0a3a002c0c9480d9ab631740ff8d8090172d5c5b1820116a90ea61f883a88fef338430a861919bd1f761df842f064e0f0238ec1e11d4a39da369c34f0699149e6fe84891de113be306932288a70bac306808d09de4c8c369902a886f10dc8a740c98192149c3f240c988a6) (ReplayFast.packedGroup 6 0x1d644c5c11d1981100687089f3080227fa4b3c185223d1d6641c803b0eb24cbc4b389e3137e284c1598d9905ca26fc50986ab13c616bc45449678eb2077c464492f9316270c157899a907310b46d3883914060fc45054839885a369c20489d48eb3046c660403b8076259c9d184e11e2e1d6449789e9140a499c9b2841d00c22c6c50892c700a220e443c8f9510ed28460ec8874940b138478b936500c22c6c4f7c8c100a221ca4f4c4e11e2e4d944d0c0611636250642e805110a524be3ac8f2927451d663ac9351128224ba3acd3a309c23c5c66085070bfe032424e92f5055a27a44d092ff266e3f6c9258655049216ec17b87570eb2390c74b86bd24523a549428102934327a42ff92f5055a141c4f7499f933e47d44d049ef9182230c44e9205118927a62ff92f5055a1274283885b10b203242ff885f10d2136c97f93371fb619541248e34938b238c92988d692cf259c4e290091d2622e44808f65114d2716749886492cf17e401d494b80a2235a4a0c2ed22123662497c93905da246c8858d98872f19646db403b99820e5c497803b023e252c4a48941270e259a1cbc92f00760e5c660497b8bc625ec6d94397823e0e5c5088a050812369c333902f08590e5e47e8397136216fc4b3c4091b66369c33392d924150e5e536896709b616fc83a8db30f8a4004333913921ba152496c8da1072e369a4b3c9671389275621689ff07fa369a4b3c667202607744b349c5886227bc2078da6934f217c431831b10b924be01d892f134e26d60ef8866934f077c481894f056222ea4a7c8bb1b323a744a749a583be23924a7c2e7115124be9d188c3125e232a498ce3f0856369a497c8cd0b7e36cc333849d241500ee9d2922d198200ec49481df007624a45e884e1129e24c449c81dd0812026c049910b1216369c58d8c0d1236141499e8f9d005e38944978da0807700ec4d28867120a239445d914b0f8a24d448149a59b3200ec6d989a503be2f4417685e303ba026c049890b1636303401e933d0252016a4d2c1df119e230c03587c5119a24d626d92aa80d7452c457403b807624a449a81df126216fc49b403b9b3200ec43388cb120a22ec2dd80cd0d5611943a5826702ee066c0d7889480770bb410b86151b6a070c0df81b9181a341c69b803b00d61cb439281dd0271253e46782bf115d24a649489a5138a27a249ac9350b7e269c4834935a74e275415889b4925324d44a782b31251269615c82bf1349269e15f82b9134d4e9e15c82bf133d4e969169241823e3302916d22d0b7649045e8809f0126026c6d38c0d163610c484183751b6a18646d652419426280c4df89491422136c8a59240a45b4e8c6d9922d12f54e1e4a485bf128148b65e881af0126026c6068b1b270e376e01e8dda92f725ec508922d14094e8e0908cc0a74306dc6cc4e7f9cfe44129cbc61d130314cc745497ba72e26042df897a964f147c593539f8b6a1ada9cdcc8f03322df2497c92f12614e5e2e085c714054d160d18b6c8e0b147c9a246758cea1c1294cd2991206171c47252998b82170c47349e793ce17042e189d293cf279c2e389d0a01b171c5f9482985824a621e5c3cb0bd64034414846b0eea1f6c7c950b385a641cc04690b2a7230f640e2538b8df20c229c0c5bf1185052633a8148a06313dc818526b8bb649aa9a4c19916dd4cfe0a28d309b7336fc6dc850919894b1e02888829073014443846138c2620e21f7c4db07dd18de37786369d4b023475250158a66405218fc537063d484625a933ea0d306dc8345007862a4b1a3a2c6b1242117de1d090068033004400c43db897a0f6a2f8c5f70be217f4064852e85770aec3a2497f82ba4d2231bc97f0c6d3cc63778f308643068c19044478a9e111a232c2bf08c92a86550809727014e2606f838b1e192aae0498aaaa70b0b9c72e517da2fa18746d642119c4208429b9c2eb0c090ec61d89150a6473dc499153698126303a2f9c5f3031648f292ac4f30cea49529b3c3d709153e061c28f80a58f148429692c6a3273bd43764f35862a0c5c8c946059e6a18129b1c3230779115e22a8456828f031c0a382429c03389c700852e90831bc4333849d21ba21027f2ca071fca27da9b0c1d911013a2620392c08b7316e44c484b71d123bba95cc4990cba4ae27c0c3eb1f014d5671e88a8a6a30bb448c8d98a48718248c2482389fe208c202924311614cbe33384eea647036c16f8fdea63b3bcc304513b8bfa44ea892c66b093209548925239886a48e475c4cfd806a0dea1f0c3e10191207640e8cfca61f3adc2f05305836e365a979c72f24494bc6135826d04814b3e33486650e5d262e15b82b313154b1e692831720820322962c4772553122434a528d83b221fa941c4151ed1414e06d82df20a543ee2ee90faa50336641798d729e8f10547a3411785d6045c84480c91919045e17584ef011a122408b527f85d60732908c2e301b60a2a4bec55512f93ef612588aa9d37092c4534d6d9d364842304c60d019218226a4cef51fad33e66a48cf9043e35b23a9c753099a3ef293dc3f311b149be0a28ef4a49f1dd47c0524b8c76142431c4fe59fca2382920c7c5255548f61c685b8a4673b947c64f959eea3e547f3522f969a02645f3522d8b86225a906c6672417437489c51f387c610b28e8cbb5060a2f428e3c4c90996)) (q (ReplayFast.packedGroup 6 0x24c6044f5789ce3d5a7d4c02d1f513fa67f480eea0272d645e2843f179d40265ac81ff17511b8e1ef86e3068e408a800c9c907d6275a4b9cf1d12e53b562a38ed492ff00ac4bf4fe981ee033c090409181222b0a7d4d0ef26fd013e244804e9f4b155c001813c8f5f0d543d74bfb869e10c2048cb6f01222fea19ac61506691f5601f87d49f2b00b48d04f4380722602754c499093e39ea381c4b90e053a5625c8fa89cff12ec7f44e6d893e0182731c54503d138ae2738f229097103c4254d9d9cda40521abce2b1b3a0d5c5884e3580d20c72715c35106a62c52707c43522c52a962a28aa49adf06e43024d038aae15d25a4c68709152a9630680c9037240b2498c65b1c4509fe13f893094e314942b1932c94df207c34b4a57893e295c01a849f25b600b452b4a6d89ee4ce252bd1a11e5927ce7b88e1093d33dc408c427f8142026c5e341fb84fe19440fd49c384aa3e924dcc02d225d090e3e18242930700d41e045f78cd6096219cc08f0bee0ce215dc0bd057525fe7a4805892e715b48114971823e03ba498ca93013e001a3c1c7831526024c5524783812e026c5a1471181a202e22fbc045011d16360858120866b3aa4922415f866a2c540af8d6e866b058c0b08afc83630d3c21541738aaa15646814133869e0cd203dce27253501060ca882c807717dc0d88173005a1c1c0b981b1005a00ec5e883b31b42009c1ca81331b6a14046d685370f0634dc034807b063a1c441a787250082341c52d858c8f0704cc6da897117a104ce0b9854b036200b401d8bd107663684013839502fe34dc0d4813302da1e0c0db938282ff01a473f807a82e717dc6d989311b5a14cc30e81b100760e545e881a302e605fc6da80411a0e05642ab88391a6e25c60dd938282ff36cc01d81b112622f440b981a31b5a18741ca85a10aaa40543d487090e2639cc3c387390082341c0ac8a5b25d6295c2f681e1181a34dc15b93a082e706c40bf817292af153c692493180be06c202ec03d00b914061ba85009073168c82592ec8f5f498c8614783a5020c24444476786ce39f2280c62b0a011d1e20389b88dd7155c2bb878925d900ee01d8da10dd62f440d883690f0508a61148bd080771bac5e881b1005a05fc6d987070dd606c41a78bd102fe36cc2fb83751b5a14dc01d84f90e8e34dc0348093181a20e46da86190aaa4d048824747805a41da2fbc78317a105fe1a7817f0a7617dc0d18767013e0c7404987af1b4e01a460687471a6d20e63139082863b009c731831c8f07027c6d3474786ea06ec6d690151b691bae0d886eb17a11c1e0ca91a68dd700b4049858d9f3a3032280c55b02e23d0a274c1950bc508a604e8b1a82ff0e7c1d08da702e70da46d0403b845200ec0b9817f09c23c5c03081b19636026c5e8417f82fe490498c417fa10e138406a8a6f14e2152c75c41738452138401d80d514de29c428084e90b1a05cc444817f03621baa0bfc4e91112064495f817f1b6505ce01d82290a02163427080d514de29c40b981b19d6e05fe2a585e482e708a401d850109c23c5c308815304b636cc0bf81b12502096c308817f17a2024c606809b037605cc58d417f9b6634dc73e8da102fe2f420d8ca6f14e21d1c1e281b08b1b060c69b819509c23c5c0a9825b24ce165c6d687831b66189c6da85550b4a05ec39687a30e0e14dc73e8da08a0308a401d8501023e41ea280c58d02a6138406a825b14de29c441c8195030645ec69b893112e636cc2808e730e66078430a861f22fa36d46d381690ab64e4471549318306138412d897f1a6e06540a985011ce61ccc0f0861d0c2a36b46da8171038642c241cc8890bc6279c6d9458d8b1a0b6412a92808b1b138406a8a6f14e220e46cc928103a624c48fb858d12ae25c2498c8391b32074c94084e11262255c707897192e2077c15b898292af096c0c189569073054c270825b14de29c441c834f23ee1d1c69b859b1b5a27a42f18db30dd6270a4f4cd3702a6138412d819512fe270e280861d0e5a1e8c2bd483982a6138449883c51072178c6d981b10dd6262e0ef8894836306dc0dc8c0d1b6a18540d8483984b6060c41c895792ae25fe6d9897381aa29bc538812b1d71255e69b81950a021cb40b2816f02da1c946838dad0f362c6a41cc18301aa29bc53887831b663adc9928eb90a8e1a5a3c1c5bb035d06c60dc81b11b6a341c2d08b488b1b1ac43c144e9823e3f2a114c83912ae00ec27482cf119225cc4e1886d05b6401c82981830d661ad4140858d250208a424f82250d2a153c6984973a1c60b6c10b861102a60504683897f12e60d3c2cc8dad0aae39dc39387890aee14dc7108da092e710a46d381d312e525fe82991990d6604ac69244e99072255c01d904709d223224bdc34f085113a616f8d9909d2229c15b89009073255c01d897b21c620e24bdc03b12ae25ec41c80d505be02340c18dff1565255e01d8957274613a41638d9910ca40d448082c1114d25ae01691b292af00ec9d1900912f6060c1638759a71a035482a86b3215e406201dc03b13161d62497c53712fd1d6601d8759125e0b946cc90471192076477e896b0566255a497c759007627cc4978d9913d22816606809317a127ce660811b119127a60858cc08eb300ec9ce875893ab06ec31c49c380c221f44a58b1a93374b746d647598076) (ReplayFast.packedGroup 6 0x74c49682b913ce0a9c55581d91c7a21e41c788a295570ae423083591161279e4458359111d24b6035849d12334c0471e885726ca0764429482190d2233446d88f105720cf48fa81d924524d9444043cd89b60f322f1c8890bc6279c8f347fd854e2c7a3edcaab153d1e065928a9f07422cda3b4c07920190f3e18c8769118623a471e88a1079e4d943bac1d910ed0f3e18c83ce8ed30c6447343cf934a230a1e6c31b092219643c0844086b30cf47ba91f50eea11ac3ed8f6e86333a4c3fe88cd0ffa01ac9338415118a0fa470688c10846127498084df079a216c3338e530ed20cf43f88e5f115e03348da8e9d113a208497d854321ba09544638e9510e6124418c805106b10f3642d88c500fe232c46785eb079a1ddc38f83cf2216430a3fec1df123201ac706828d24ce1274211866707d2105498087fd11b223bc4338e530eae076443f86fb1176033415891b505ee1ab435782491259274679488a292332464035828d2606499c24e842307d21054481890510ce23bc35182b900fe3de47b088a90eae1f1433582f703a6092444a8699054e195445d8ed31fce1284927871a923301ac706842311b1208617386048df701ac72f456b8126027c60a432b9232208204ecbd5013e36f2035c6f1051a0cac37d88cf00d6230c4668d7f126a1f1475e809d054e2f9478589d0813b1bec195910880d71bc4035856b09c2127404e8e251d8603ec19586fb1afe3d1c02d8f9d1b76010c716406b9d860cac37d828d119a233c46384d90cb2391c3e2806b1e8f1bec195910b1afd3b0e19586fb013a3b0c42d49ed89b227b22b5c56b01ce1d92761c4e1023a1d9400a432b8de20caa62ec4951c4a12b402d4ab783be2412195c1df0dee241437b8ab71d8602741468c5d1b720acc4da914b0dd23d943ab87c505ee077c12481e3093a138427887fd115219ac0ec8201104a21fc8fd88f7028e2394712805b083e0caa6dcc1df11752ade6dc809d09c2047400a8fb103be2ada6dcc11d09c2027400a8fb10b852c7e0e9898a9253182c85644ad807e010c7184015819e12b400a933a895b033c99d9023001200f44f9409d92523a4c37b88cb0de212b408e8e9312520a3404e8b1f198f0a9c4e8c8af119e36e4466409d963e0a9c74984ad023a138404e8929051a22bc46788cd10b61ba48a58cc704021f148f48f46895b1bc474989290dee232c4948e93095a3edc4e8828d054e22bc46788cd118641d43e28ebd1f5e2f924e8c9291d26222425686f7163e274403c888913ce178c5bc4fb79d2624a437b88cb0de240fc2568e93125223344948e93119e24a474982a7051a22bc6dccdb910b526a65bc809b159912b674989290dee1bc481f88cb054e127490b84e10a1a0fa43b2828d21c23c2c46688cf135222bc46088c5113a0cf42f58663261612b47db50e1854e36ea81fce9312521bdc58f88ca9b77233c86188cf115e1aac81f4db9a296230c3e2893497cb22bc79c889c813b1bc404e4b2d97ca026c5964d7f8dee232a04ec09d12521bdc74988ca813b3a4c89c8e93055606b46bf809d023a1a3c6dc92f9018a38440e187f69b733a4c6bf809d0d1e033c27084f1086e0aac12c8129023a32343fb81c31541331e861912e97a7131c591409d963e0a9c6bf8e930d1e24a46638509035a233c8618db905da027430f8bd2998f2c7c0d68cc6958b2dc404d8ac4998f24a47498d7f0d1e2c7c15384e10a1a331c6dcc25521c1242e485910d12a5331e1f482ed1042331c5e9c61d1b712c7e4948e932211027658f8bd3013a36ea8d3c4db01ad45f642d82c11139458e2e088cca29f4e0446651399252442a6bfc9291d26442c749891b0a1235fc15550e183ba21ca6bfc1ad21c235fa897c85b100a231281fc85b1182231481f807f08d61b2281fc8af10b6033442d88c1118a17ac81f511b915e0af444e510b854e44260eb8888a1c3187c581809b17712086410911b132135fe6bf8b07013a2ef248dcac101362db2410c8211235430e45782bf10b542c60dd908e991b4224646491ba216246a1d1c76d1d2e0e8a843c275229d24a60ef8928a0031954961492992521bdc3788904925324a4761c1df1d8524d62df89349d870a9c37b81d3112924a60ef892887df21841f7885e9253317437b8929156f38f4761492985de317437b86c712522adc45d8867051a3c3c45481d90dd2452c43f875704aa050417b817504021a04568809b16f92ade62e86f7051a14240738e3d11524004124824f1176219c43f86e9028205d40ff82010d022ada800c2ef0d8e24a417b87571176452c4334fc7832a0aaa761cf0b1151317637b85c383be240a117c22f1f8d14ae20485c30a550f6e06786b105c6149c40a83db24b12ade62e80a1156d2a1642c88bb26ea22d24f6c4db11c1273e04c809f15090d5e1ab89ec938f3b547808ec287db273c80083ff07da271a18fc023063d41ee239848521b935be30680c91add27d64fa89fb14060fac5054da3a5ee122a6cdc0ab03e52c4e74e88ba8f631ec403949ed9b462c4c1aa8d9a880327b4200402f80c246cc24f802f06ed30265c28bc9152620dc5e24b4398122d0a825c02d0269411e0cc8bc6a08b139c8f050358932196c34a502f819e4e521f0c315062e0f825a1cb4301322f1a811c0112089406600681f2a02b165c40b4c09813e))) (q (q (ReplayFast.packedGroup 6 0x25d64ba848706921eca4bace1707ce132c4f4492d88424d8a3f3c23f125917e648388bd1eca21a2198c49f12e90b5611f82d4857f018494e91b2857b0cc41de42538d620374143423f85520af48b989bf13da0924129823f0bf222f44349229120e22ac15f86631f92421478245f98bf20af211fc2bd047e17e43f382a913da216437c8b1e8fcf3a4c12989ed0fce26665908999064a0afc58947e79d26094c4f6830b96420c94537423f857a1be40a982a913da1f9c185823f10b10c2e37c830b055a3a4c12985f916262c8645c89011e1e229a589c4d514de1aa40668ecb133129be26a88bf11363a2445947e78bb61c3499542bd93da095c15e8a6f25ca22044388e9310fa1f9c40892cb12ee21ea537c2bd137f27b412b888104a6095c4378a6f10e10af64df8e9311fe2c4c4df92e502363a4c12982a913da092445e88ab11ce204484284d3191a241c3318f39057a35b24dfcb1325ca0aa44f68b21137e3a4c47e811b1d2646a46bf88e320ea32343e28f3b120126fe59089ed1d2607744df4b2184a6331c5904d7f84a62c82663cb1325ca3a4c4088cc709aa046c1548249191a077448286631e720af40f28d6da1221f6422fc45f1e05331e06792e5023627b445d88b3198e22fc80590731169331e154811b191b033c3798fb301e92c860ee88a8963f0a5401d4b1384a627b40ee88a915aa240a509ca851db925264a489bf1e1e284a56acb1310cd2ade47f88bd10d211744834aab914e215c456845d11352a16771906d03e5250e203894294ff406484a42bb8d56198c15d4a6f9d3a214a52fd0cf1aad0e5e14a839693eb132c25d83ba88570d0c1a3842a91a32c8404d8bd481bf037c00b88d093db094c15147598eb248024f3d01b0eb300c482b42a3858e0a8c0c1875893b32fcc35c8bf693a302f4160904f1dbd26e62df91a6936b02544c6418b835e06240c581290a5e1f0c0a449a795862b4435c8acc934b33540ac8c7893333a7445649978b4e183a4a1c411128524b6163892c91d7022c38f45f38e5e17cc4754995881a49f24c9c3fb13b10b4e1698c8c92eb19a47a7493395a624c604d8b7e925b0a8c18448eb825614ba468c1891565213e42783f924f5213e477840b11a520860a281b52325149e29390b1264d0cd60ab83348ffb161c537417f833205fa37dc47b0df51e3e0d18ad487c30f848534401880227d23bfc0c724a117ce35a85f28ef3068c52f47778cca40d23b9c16713711dbe33289308b7314742dc476b85ce39323a9c67926d91c7e79a89328df711bc7f646c38902405a2f1c06b230d170e7e8869a89af02340648fdc89631ad4807437185720dc2234cebd26110fbe0e1863a87a71f1482487ce86e31d5c1b88e431d7a12942519148879f123c26a8d6c874f126434a43a59326265c7c0899487333ba43c543679f1a38647c684070f1a1db47f742e985d23e82199c78f07510c660cc8d4482232f040d18d9080d73a4c18c828d074a0444199806b1186232c46088cd118e453c1f789ed0cb222bc42786a920b10cce18c8111093a0f3c2708fc501ce135a035c3190b8627b41b383cf0cce01ac088849d0666499c1d2842b241a13841f48469074e16fc5f98a7f1b9a0f4c1cc8975133212c43e243a7863227b403583cf11b223dc248831b0cb211043bf876f074e225415388bb1d3a22a4257c60d23c511a618c83a513490d9e1e7866700d6044424e831906660e94906930110d2269c433901110bd04461e78667051a01ac18c926707d213847e283a523ee1bec24e88cd0e3e0444073913f06b60d9c34e8eff0a8603242f141118cce27b446188cb118a231c8a7807f1ca619643e287530d8611a425786a102211d4e03f8e53070a1f147cb86a10d851c7e035849d2602216c37dc6fb0b86138403591f706320f3c1d28f3f134a077c91146fb80d612741d293011369178e3338edb0c0a3f5c6a4909724de15b22e1c5c3074b13841e78fc501ce01ac93383e9093a4c0418c8f17074a135c28388cd1186216c4f68667118223144638e530cb20c6c2489236874b0f3c03584e11e2e3f14073849d06320e9426bce7d227d0e9603584e11e2e0f3c283926707d21274980831909ae0e942f186fb0ea623ac7ba846100fe1ddc45b871f0f6e491c45247538df6196418d884f0ef21dfc3b783cf0a0e01ac93383e90cce394c1d3888f054e22d474e89d08df701ac2708f17079e141c469846111620a9c0e9888a8bc70c64035849d2602499c1f483cf0a0e138478b83a513da199c47088df11a2196472984910ef207642208eb5071e228474e81d312ea0a9c44643a590ba217c4d3886110c6124432c884f074a1de43bf87710ed648ec7c044d78a0e03241f4866711f2236c43488e711e2135c18d8491262a394c9b7882e88c704743a943ef8df60f3e74983cf08c6178c55b84630bc60fbc3b945e380d612749808319051a232c66385e287df01ac24e84e10a1e039c980828d07de47dc4da87fd03be136c46c88bb079a452c47b87c5254a3bfa1f7c06b093a4c0418c828d07de1ff454281df24410fbe1f788668ee7170c466446380d6499c20e849d26021dcc467890711e621ac0e9846108c51dce0359267083a138478b849d2602208449688c110b623147ba83590ee6430c3b682a707522222496c06b24ce10742708f17093a) (ReplayFast.packedGroup 6 0xaac44488971132221c3798233110a3a740f2885502363bdc6cd8ca084671fa4219889904663be437a88911de2222a155c5c305a20bbc15545c3886622642e188550cce1ac4119889709aa3f0c43645c3922e0b4415288891f36262a293c2550b850b5e26a933085a310cc44c82d711120b440ef939d11290b5e219889905a2046c1678ef705ae122405f92590a4e41a444381f3190921b6964888e85a321b4168494b85362caa168c91705a222241658855110e221474e889685a3245c43682d1111121b6436823305de13e409088971bf6088248bc4331131224e27287bf1cd122361b882b905ed10ce219886d9122139424c832e90071954892460b8236033c83980c912ed170e2e7914d0b8517ae16c86751d6510ce219888904664e4c44b4433887a0bbc219860b110a08cc24784d1204e215444b880310da1e2c75e88850cc60a947c985e92166223c2f58dd3112921b66fb82329007221c4a5896d0466134480f8917019e41cc4b783fb2596225a305cc5f059e215411984d1204108ce449823326ed118e30592828467224c23188031316127427086f708463ddc20e8f1704660e3c4364233857203ec119888d111e480c44548039126261442a88031125265684484d724b1118e2318898930b047442a446391261bc444984e1112e01ac4ca8887130a2154231811d142622124c2c893132a221c4c28889112e0a6c03582b11b323a741738884932b26144448893112e0a6c03587b7266a221442a82b505c236624c2ce931125259e15880bd049639222d7c6ab051e16ba4a5cf390fae3a5c41288969293046c293471589aa0a4438a4265894a128c132494389aa462a431cf8f1445212e0c79322908f0474401c4e100d6428a3f3c7570eb61dc477290f48e831d0430d474786be0db4245415b82b6340a30dcdd10c36187c6ef47418c3218846eb471f8e3e024c04c8bb88e3f301c04f8b4087db26541f646bb832e2d4c21f8b988bf30e241df44378e8232421e7c659079d0f2e0b18ac0865f38847734325a44e22a2189ccff02ae0564585805f1b110c1e25b923085ab259c8bb401b801a006c0548242859b252c43e42a98b0e468a11fc587256907b662b8c4d14dd062e251882881971d1c0f64085847e021406582a9023e4642042c0cb059e062c04288688317032c0c5823f05520b349c5418b810a032c16788650196021416782a9169a062c4a182cd10ce21ac42f8e550f1a3a5c49a85f9052a21620c5c4d501960b3c43384111caa1e3474b82a92306032c11f9191059a0b3c43586a30fca19ac16a885910c60a542c984990d8219542dd869b08a206bc02f818b03761e0a16ac2cd09ce0aa411f81831e4e45e40d787591fe216ec8a692cc810b021416a88fe83df0b1465141ed909627ec2018a028317139c0c584f303da0c4c21b80e1228107b63e4866b1d1a196c8ad8455065e02d4475418b8f92126433580c91d1a149432d915b08aa1a6c19780b50b3a1c7c0a08e4f011e06140e3408585aa032c154823f060e0b349c588fd010a22e48d482cd0dd207740f191de810b032c16682a905aa08fc9c588fd0ff60c1c351866b01aa060c793907f096245e42fc90af13ce3fc40f681ef0a5e49a40a0914d1c9e4ac4646818b038a42ec00e8655089e02142dd807d1f0623b41f483cb24da400a183c30705ab1aec16a86c70fce0c94401901f1179200e26988e6864b032c16782a9047e0c944238ab712050b5635d82a905aa241a3f3c0cb055208fc16289b50fcd1aee0658b4d055208fc166919127160c9435d47e7a71617e235dc66b09aa431c72a878d1d2e1f9c351901f0bf222ec45985bf0d76195432c88b709ca12648ad869b1cd200cc7cf91948fcf23a448285f91d5e22fa2fcc0d5030612c485781af0eb204ac2ef430b80e22612151d01f10cd032e7498cc7019622ac06588a701962d3418584d5054622a437c87e710ae407c44d42a385462aaa185c0cb169a22b2065c0cb11fe331c0658b4d06161be448088650fce3d9445c430b81962d3418585f910ca1a8c1548803058e41fc0f18e031e32238c47e89d1094a1f142df92ae9007252478789b9136117e64328b2105523542185c0cb060f2d3448040cb998e0c1c0658868860f0a8c06582a9047e0c1c18586f92716211c156811b1d7e21642468c6c8617331c18382a309aa032c42c91ad15a90c1e0658b4d055208fc1838847023621aa183c2a301962d34154886b09ee046c97280cf060e139424c9239150a22fc48288e9052a07946a94307917e204496588fa8197032c4018b4d01f617e2065c803169a0aa411f80cb0616211a065c803169a0aa411f80cb0616454c58940cb89aa0aa411f84e7064a3c4418380cb09960ab47018f591d9e390c3c5879109fe0fa420883bb141a0c8c4fe4803969a0aa406a89b50fce0b1c82a86f909721a844088999120e200c4734999830626d406a84d51caa4b043c688e9120a3a5c2df86bb0caa3eec32c8df311f50c2e4cc830a969b0aa416a47db8fb6025c04d8b4c90c7218c412885898db31b476e4d5181aa46949344cc7855208fc98645f98bf222aa646c5250b0e19a49884c6d83ea484c3278698814f137403584f1014e48e40d74b1f8b0e4af2537cd5118a527b68e2869c937f0824636476f8ede1974979418b8256062a234c4690f89)) (q (ReplayFast.packedGroup 6 0x48d23d8c1950f612c9e0ca8b2680f7065403d4211832a0842710d26b046538768b58232950b2a141194a6f94de08ca70cc195261d385e82982329c07460c1194e01832a3a8a6fdc195256d1ca60ca8728986f065461b4073832a01ca6f8c1951dd537be0ca93189bbf065473c480f832a203a397c72f0465375e0ca92489ba7065473a4447832a111a6e8c195269904ee0ca813a9b7706549504d9f832a3b824c6c98d0465363e0ca929a882f105c1194d89a33208ca1eec19507b935fe0ca8f7a9adb49a41194d53a2ce08ca6a8d2010465353e8cd82329a9306548e64d3d832a45d2681c195224533fe828823299b744841194cc7832a4322226c195089932860ca8dee991b065472d4951832a2542641c1951d3117562ea8232835b06b41194129825208ca09bc195026d06a60d48232834f069c1194187830e08ca0c2c185046506360c682328263065409845d38ba608ca2edc5db046517960ca85e4832706540c945dd8bba08ca095c12b046517662ec82328bc306542f04189831208ca636ce9311f931a60428233053e00ea62fc2930075315626b89f298a347f41194c4d85b246c23bec4d90cb20ae4351877c982329ac34d40f381e60caa603c20316a52ee60d08b78975f067c0cb8b9096a321c402888b0906f2d745a88a87106e2d7a21fcbaf033e06845ec8bf1087e2d8235dcba30d76404c0cc8c39087e34aa35dc19f0d752ebe80981a318aa367c21f8db0969b16cc29748938cd61f0c122400f801e224a293c00f0a4d17ae00785ea9097003c4254b47801e4c8a475c00f11d52d060078e8c8edf003c3b7408b801e022a4bac00f12e9029e00780a68be7003c2f94089801e0222169c00f05a52cae0078fbe9043003c4104973801e25ca4e3c00f138d1b8e00786e29653003c7ab4b21801e49ba589c00f218101ee007807a8487003c1214a6d801e29b24f9c00f13e527a600789e895b7003c6a44ad5801e4dca55bc00f27112aae0078e00950b003c9674a6f801e43ea2e8c00f0ba129ae0078f0094ab003c81546c3801e1b0a518c00f1fbd19c600786708c0b003c302476b801e1daa3a9c00f0ea51cbe007872e8deb003c37a4a23801e40b2509c00f203928360078eda9417003c7b84a03801e3cc2500c00f25fd27fe007931493fb003c91249fb801e3cda4f1c00f256127460078f0c8773003c1dc49cb801e46023e1c00f0f8527260078fd08d8b003c36240dd801e037207cc00f01f10e0600783808c07003c30147bf801e1efa3d5c00f0f5526e60078f1c936b003c77a49b1801e38ea4ccc00f1cdd262e0078e1c930b003c71347b3801e1eca4bbc00f1c5114be007852e803b003c00e48999e72399c8c74253801e094a0a8c51b0a3a064c0088150912f203c153489580d61bf20c1c18304650936852824d049e22722cec34f0b39120e007848308fa011406e8e33003920b64e589c913ae0fd44f14437801e122c53681071c350bee2a389ac8507021421b82831dd616b417d882d11290a0e0428b27086e0c0c09784e7054a4d4c14182331e96111c9cd85ab986a226444b4481a1123ac40fb8744850710dc0428b27025e16b47bd86f30b5a021427382a51cf21adc71c869b08f612041414437810a04bc395854b0bc216a42d5843692df351c621843f1a7910de042823312da44a427384cf01c610da4b6c965033228da48bc00f1ee237d244cc20d040e432a44bc1991015225685f81c6911f0c0412c488b801e14a495991811109221e00792350bc2169c6a4412f810a222c097478f840e32c21d5c19b075607fc3c743ab83462e42097c88f075633ac15280851c420eac1198301025e153c22683dd12a2002c442819307c729dc1f181ff110d221629491410cbd1fce44287f31a9e081c6c7412f8602223c1d58cad025e223c1d58895041a30b244ac88f23811fce442820d03fe359a097c2a5075602141198729112a04bc1f1820117e206646a143e3975e066468c412f810a37c41528def05f60c041d5806b1cb6064c0378897039a0f8c8f9812f0fe22ca404b87f2912f147c28d80ed01ca225c35b860f19b613cc6ad847b1bf1225e03584f50c1a1b5421687f114f237e244ac301111e0eac65647ff8ffe31aa447c3ab111e0c0c17f8d91010a0a940738c6b041a07fc6f589511ad1224604281a30465223e042888ba53208ca444c1ff175d221e87c8c3e910b31a4625820118a120062a292b7026e31ac75087ff83fe35a23fdca6b14611fd625984c101e11fce0428233075630440d18b468fe31fcc3f883f107f6280a3f9c3fd081210444ff47f19416101c50047ef83462e023f5d16f17311f9605784d68fa33eac1de47938492388a296c35b0699148608e8fc4862f45e411940f389c201ac08e80f2862b003c82142a7a19210ca064c2a70465003e3ff88850fca003c3f880c90fa221b43fd83151002074c11984170fea3e343c58f2b0c0201f479a431581921f44007886d0ff6135444287e502420c5c29683150a421bbc3c9913b0be229543f986b123c64a9c3f787eb231a1e2a442d0070fa121b627093068fa3003c3e887f090ab06ec21947e9a5c60482007c085001e148409b45c380d63ed227ed17b046510ce56d81af835e08ca168c6590ef50aae9a48c8284cb0abc0f282f70eae1d6c3a48ee504ca13f2119c5c30866) (q (ReplayFast.packedGroup 6 0x19cc96485e901fa23c21d1cdf70f160ad415c86cf27263cac2f488ab0ff22202081c06b11ea03241b8806b051a23fc32c84d907460ae40818e46874701ac06483710746075c47e43a3a41e2402173c2e70165040e74087c508d6390c36781030bd2073c03e8f5d10f90dc615a833f80d6229a173c49901920aee272832e844309546dd414b83aa052a0a6ceb70a921792059c28d057617c4059814d014e22f445985bf080a39543c68e97074640048bf414d816617c415d88bb051a22f445988b70b7e0a8a059c5f105760ad414683951136029c3f688bd09aa053445b9393091e37dc3dd82a30442196445f878b0f1a12ac35086a70d4a16f405987710afa461422085e90c1a22d4845915f067e0f1a0a6c5f1117a135415d82b51136053415a889b05de17c445e866b057601ac14686fd06e222fa0a6c499086a029c27384f505ce05348c285e9141a18344118eef08a2213c45a878b1bf222c419e87712429053635786ad0ce61f243048b2b0c0a2d040a6876b0d1e15b422a8487016a345215dc5f105760ad4177806b051a226c45f88bd111a3a7c9c9824f0caa22dc89288708be301ac45c42bb9d9a226c15ac2ef051a085c15a824b03a6032415d86bf12ce1bd476488b70dde199c76b86ad0f561abc25c806b0932150c7ed89b50be209640a289731c3a0d0c1a384290c7d1bd64b381d3019236e235fc6bf00d63a7447f46bf80d6074c06488b88577074c064824b00d60a3435f82bb111a38f44e046bf83a6032412580bd056a392445f461b89321efc734454d9b3e41321b7c54d06de3c1c3a3460b856239922f1c4d91c8d148644281928a3332341e044eb81ce02d426b8e10895f14cc2ab815d0aed114e2d981928733152c2f043338a9e1a143408175005a04da16bc54b0f390b4e0098a5503e50b3e3a0861d0c350b2e5358e0e8583165c31d42af97860664694429d8a6e0d442aa926484f72ecc5b2820717ed029e48180a709c2139427388fd11ee052c45d88112595052e13d82c0814f029c0a588fc814f03ec43380a70a4224120a5c27b010a03ec433814b04f6029c48282cb04f60214465890301f6219c067829d014e241415784530e9a23ba13dc0fb10ce029c48280cf04f601ac0e988cb02363bdc09784770912139c3798f1b15aa0b4c22984c921ba1f7213dc2cf053a03ec43380a7120a046c13d82c9819e3c4214ec0fb10ce029c482828d05ae240c14b829d1176232c164894885af029c482808511960a3c165c4fd11750b0605384fd12090a8e6fb865923d509ee27492990de636ca07dc27b01f631b213dc8cb014e241407d88fd04f60ac479f88ba84f7240c14d806b014e24143788f3f129d03ee48180fb014e241427c82a31196048416084fd11760ac474e82d70e2a09ec57288a90402083447b88ef05ce325c61280b70c1a02a447542c1859e0a8e05389051206135416586f311763a74454925b0dea12bc2f488d9104e23bc1cc879084f737dc3c68e970f161d2406682b105221aa438a91f92431029e13d886712060b0445d8f651152029c26c82a28583240c04a88cb26aa240c05384d9012a232c13d886705720a6c9c9865911fa391c74087c508d6390c16c81030132178a151c6a304f6219c04a88cb1eca119414888a91d2e1afc32c80a684f70a8c160827b012a332a13dc27b11760b7c0678333019235b40c18fba86670254167c1d311950b0604a88cb11ca3e343c58ebd058222a415b8fd312050b0604a88968547211c47e427b812a232c2d7814b912e22a204ac90318da0214351814b09ce0a8c1678867012a09ec83582c1016222a428c80a6859f0a9427390c484f7052c15182a501aa139c63684d50d46021404a8ae507a623bc908829f1e4632d4360827b26b10a8e63684d5010a22ec14b82a311523ce43eb8e971c8e196478788f70c16219a151c8bb18da135416782a2829731b40a588a9014e123c04292990d46431c14f84ea82972394042814b113222ea0a5cc6d09aa431c0a58c6d218e1e4c47280d5010a182c83988f711de0ccc819479398da135408d814ba582219a053c79311fa31b448186a3119601ac14d884710ce0ae40538d9905b222ec06686e9229611943ab87c50e960bdc133820102ee1af42dd8432814f21fc3c988fd11ee19ac28480a71dfe1a146118e330012004c063814b189a39841214e338f2623f447b887f0a12029c76884e100d600d44cc4c2389c201ac008800b1331029e3c988fd18da232c48188f70536125403580b7184600440e98b43030a01c4053922b1f3a09fa611c79311fa31b447b80b7119619ac481829b00d6272c3e184ad1c6201243c1487f8f2623f463688cb120623dc14d866b108e219c15c84e100d632d416c88bb0dd2452c0f1875703b20bdc8bb887f049207fc0a389cb184538b6024801c8f2738b447b43719d3e0dc415c86550f260bda716c4e51996021424c832e9997240c26a86c709f2232c37e889710ce048480f82b919960b6445d489791963bf49464195832a225a443c19521c905460ca815090030654400479d832a1e72382c1950e090b560ca8886854f0654153423385aa08ca475c8eb04650cbe0ca832e9c534a4c119476f8ede08ca713d07f0465029e05382328be717cc11947598eb208ca4f3c9e70465037e06f8232810b02141194e23832a) (ReplayFast.packedGroup 6 0xa2e0a98c4b188a1b3c38286110b2e0e543d78c48843f4d1c3dc85291ee6044405d844d03fe0a2c1d58d7f043d191e34088008757113408893471ee61ee405d81ff05160eac268c705043f026c10f43ab827602ec2cb935b268e3dcc0ff828b02a60eaa145d3470442153c783811107ba00b47b987b915ee2864547864903322b7c0d5c1ab0c8e133a110c0bb049204ec0a983dd005a007c9ad844d0a9e12dc232844704421b3c3828597072a0ebc0ba828b03fe0eac0038af515e22a3c4be819915f206d456f43ab83fe18441ca809b175a1ebc5d5428b82760f7401680bb049211349ad82210d9e165c0ba84b7088e1c141d783950c22054c145863f036a0c3419987af187606645ae4333955e0664543430d987a06645af428ba6b60f74016813b044212dc2238705075e02ec124844d0d9e165c0ba854f08ca132c26486f91f8e0c3414581bd047d0c360d9823f8e3642740034221896e153c226935b08ca044405d824907ba00b409d83e30ffe0ccc0d9822103fe2ad404b8bf884432bdc04b8c02843f22245b04111861a02ec12483dd005a002c09d844d106208840ba821f0221088622683dd001620c42dd80bb049206d409d81690ce60c64016854f0caa08fc0a081910a5e088432d85bb00d60a941d586fd0c760fa42684747932202cc49144d1851a01ac3a3824b119a233c46384d111911d1e035828d114a22b445388ab09a313448aa9032875716ec1b5c639014d0c661b58fc6861b02ec2a783ab089a192c9ad874a843f1a0444881d5976607fc5b2411187ba04ec01680bb049205d42cb80a703aa458a05dc13b02a60f74016935b089a02ec0b781111f8e1d2c325831904d60c34342874703462fbc30e85330aae4e5c2ba80390f3e2a545478713043e39da3a3c0bb02760594342830d03462e3a18cc0bb0d0a0c62186c13b0176059418686851a2202ec34283dd061a00b43a38b368e9745043dc4747827602ec0b7830d0e8e026c5f44747a6b60c3409d81530dea026c5ec46f58f361c9c3c485570a6e0d540eb85768d7f43cc5c74319861a14840d183188a432e940cd8bf285f311d4948411181760bfc180830d16fe068c67540bb85f2044418180ba86d70f74005935b089a153c152852081770c3405d42f987ba0c3453b87fb0e2e0be409d8153005a4d6c035844d02223f1c3a386fd0c22165c8a081750d7e06d40d98395017603ac843836b0dea2c1c04d8bbc8e8f153c226935b110a3f1c135813b137220841994111861a044238bca2f034629a237ad35b0dea068c5db46f58b8e074c42246bf8d7e068c5488bb70f5e2eea35fcb071af21ebc6c24647a6b60f7400580090a9e1afa186c9f905f20c3407584470c921c141ee935b005a04ec035844d0d9e153c23286470dea3f1c38b828b05be048238bc13b07ba00b4226935b0d9e0be418680eb088e192403589f90e0a191c37a874b0e2e0ccc3a3474ba2560ed23a3c5970c7e1d060dd87da8e3742744e7471782ca06cc09084f7076a1c7a37ac5970df20bfc8a2869d08e20ed431f81b521a90c369ad83dd001600242a786bf06191b3e2748b27216e4aca35fc4e711161792186c2f9089a03c217cd35b027612ec26586bf0356111c3828b27077618cc31380e30d9e0be48e1830c85f30be486a46e583361fbc3f58b9d21e62a3235fc13b0d7e095c367c0d51f8d1afe07180ba8d7b156c5a646a782da4d5a132c28f04c90fae1f58dc48d4b19744fe46738ce6185430e8c631ac207fc6c346739b1a19cc0ff8c610c32319a339cd5f0c323592327c0c51b35182e32886b68c13096434b45f191c2281c1f589f68b7b031416d8246895701ac46388cd115e4b2c46444a18c9e4722235c027142d119e541861914f50ed61da8e5884df09bc83744658c96498222ac2250446071a228c26905d9040e12c8103039511061958ac4881718cc49943fd93722c8437243f9930a0a2a1fbc6850d1648321fac1cf07ea02cc4b0895b2596254a1fac913121a4b2c48443f381920bb21e3c06b02410e8e34287da86e3127c214432596ea024c5fe42ef898a4a8c14542e780d6232216ec5db014d0ad61fd88de84cf05dc4c942219372451a0f1c407081223f20e7c06b121e02cc4ae417788220ff44eb40fb88220ff407d40ff80d620b405980ff11fa24fc1f9894681ff01ac07f80fb07ea24f207fc40b07f224ea07dc06b128a275c059c2b501fe02cc45540bba68a32b2059c0b304b60bbc7e380ff01760ac457281df01f623c47668417120e44b447340ff817602cc06682b1051a1aa426a8716817701ac05d81df11f902ee059806b051a02ec07f88ff02ee24043be860b03fe1ba20bbcecd06e103fe03588f481770dc476680b300d623fc354849909ca0bbc12d8fc706e219ac06682b1051a240430586e922961194124824f03c608043e2874b10fa391c8fd86bd04ce051c89990bb0942238c2dd8177131602ec3e18417125a03fc702928911da235c38d846700fa0fdc7ff414b8c5e2252081c22b039103f60168d5b026d02ce05982e701fa032408182b5051a229447c814b11f63a7c0ea81cf0caa029c0a7887a82971edc377814a81fb032408182b51bee1e3474b81cf074603f445688ab1e820c9207ec103019237dc0e783a30f1a3a5c07e9227014e483c44185970442053a07ec90705ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x84c0358e2f027606bc2928aa515b5084e10986f1093a02f4866920c84271bc424e82d50cce040403582130d3a140435686af139248fc8ed450185aa084c362849d0cce1bc434e850b0c2e14040e187da85ab02f425c88410c2d084e08082130cb638bc12a93991d2602f479f80a703be0b5226ec2d5042b0a6c10a43fd874a273414a899c874b0a6c14789ae84271bc424e81010b6e084c33390dd017a483495985d50a4a2b6c7ad81c30de21f6a16ac8cd10b6227474e88ae842b0a3c45e42138de2127433390dd017a0b52080cff9105e05bc37880bd105e040410990971ff1084e73192f4820b236c0288880820302f4417858f0b0a1bc45118adb03721274706920d00d610ca05ecf3f0de2499c4ff882f0caa18dc124849d09c2479474993010846141c333806b209a17fc7668511212e1ab43579213055a18e486e85e525660ff44b984dd0676476c0d480b1039201f40808105017a085439e8e4325d2216205ec213017a0e9414d899e874b26ec8fa89b2842724ac492410583ca084c39e8e43020a0e9414a828f126d0e965d4809b15dd040682686a11d9a226c40a82150e7a1cfc72187710f960e9440884a509b6040448f4815852a0a3c4c748118bfe280c4ff8f6a8bc719642f147ff898e1f544c547fb855a40e239dc5b30c711c5e035897088f700e40ac437986f210d47e7871726b6130c25a81ad14ba38a40d380850e1a01ac01a8551098e10e421d847b08de197c34d8695163a059437e92a3017203c4090931d05d6071a38bc379006a10d47e784c7087602e480d45818b4618741f5441382c21cea1bcc76b06f200b420983dd0e0e1a9c38b87fb0346289c1068a3488271dac1a78439087612d43ff8de7035a069c4b28d5103f2104c3f68581100f14ec1d08e34900301dc00e47ff896a131c3b580f686f311bc23c837d06f2166c6e947fb8e2e291c1068a7c8fdb289c51a8207145916065238a7d040e299a209ca751482081c532437988de11e41be83790a8a12d4263876b01ee06b40d38581010a01ac2098439085a161489890830c061bf43ed45818c561604898476b887610d48de429d92ca28a45288a4f07420a72209c76b098611e425a846f07821c1c663802d08251dae26384c3096a0f040d6901b0062131c689901a853b28a45278a53145628f20f7c1ef0b5a1df404241ef8fda1dac042844d23b607bc3fd8baf053a301c042819f0ff70a743f6876b010a11348ed81ef01de2e5469b8d170ff60c140ff8d1e853b1fb43b58085089a476c0f780ef053a1fbc0cb8b5903fe47420f7c08512a207bc641429d83320212093c0270c6618bc3128199033e1f74697829d1a65048e0918125024e33c23b5c0850fda0c643f68085174637447e786bb11c201e4153c085054e095c3b5820b041a2d623f6c085054a1c142a58f4b0176331c09b800d04ae07e42d5cc35033216ac3f68bbe8ff7066461c47f98332067c69547ef975e2ea23f6c5ab101607fc5d847538ea62e021cec39d17411fae5ce819717911d4e0cb8b84873b065c5e642af8ea60aba14ec39d05391f768238d2c8ea7067c0cb8b9685571d4c15547d19bea121c06784e7070e3da436a88148703422404483808f9306745da47b78faa01623d5c03101dd1e4e6c784ce8f2303bc788802b13151e162d6877d8a9617923b5cb93032e2ed23a9c19f16d104c69ae8131001a2aa23a6ccdd09151c6e19289848e33375c07746378dde199c270849d1eee27fc34e45c58b7e16842e287850bdd0e3e89d84c90dde17f431b83df20f60e3a30bc6f11fad137626e8c5c82b305649cb429d8c2e0a7207ec6a701f91bae27387d088af126422b46e38a3a2212240c2e30901006e00b801a89db161452b44d18d4e30da254c08519fd129e44381a688db262c07a445b8c9614ba20ec19b10710fae0ac86ea871f1b8c58943598cee1d4a19ec31b07d50a4619e8291100e21a219ec33d06b20a449b288aa867b0ae414886f709c2108c05e833d091a116c285841d11ce47d4478433d817a0e3c14886f709c23c5c43688db067a23c21c7c38f0952129c414438f89da198c236871886b34d84148c6f709c23c5c2688291071e0ae41ac886d0ce64d9471e88a28ce7076443c438f893a1bdc48c42918dee127443686a3084601ac339829100fa3de445081d9071e21da339c8070846217a148c6a30572237c03f8c0d1ef2303c14888a105b222ca323c141025634c22c1c4b91aa91346403806b0dee21b424e84d1053638f448e838f1341134635188d300fe3de444f838f14210f8e005800d10c50eae0038333813e2a42192c5250a364cfa18ccd4908650c3658d8b3d0d722cda145c03d062902661928099013e2cfa114cf8501ed08861148da6843f160c7d342199bbe06a20d5c1a117c5044606e8288817711342a783dd005a04447838221268e1ee4324821f01762ad450a81ab066502ee226813b26b604449a38f730f72087c1458529017609241ee802d061a35fc1f1831904d6316472e82191152191c0ba81b50ce50c369a387b91ee6044405d844d061a0e54268430d8276165c308821f0222054c9ad844d061a316c3d78c60861b04ec2cb8611043e4d1c3dc86490442153c783815326b6113418687af14862d740cc81ab18750c3610f93470f721924110854f1e0e11341868a450355) (ReplayFast.packedGroup 6 0x461211bc0ab1b3608dc70486d08477052c36a86dd0082032466e868f0cfa13d4340823b01523b8c07380ed1e3e00c46fc8e4f017226c48ad838b1f3d08ee020814b0daa1b740d680c90cfa1a34340937905420d7411d853b89ce495c1e0423b80be052c346867d0dde010406481ad0dba1b541ae806b047609a621880cb1fe908ee02f814b0d1a19f402080c9035a1b7436a868126f20a8427a8269094e3374035859b14fe15bc004800b0a760d8411d8ce7038914ee7c48341011e08fa1aec4f504d20f1a150c53b0e1909a666e80cf0c9e122c08992e101d60a848ae836106ba0ef2020c14b1f8e09b41348ff3008218a20a5c14b00d61bf42cb86350b2a018441742d3851a093c45788cf0dd2216a0a5c0cf029609b4169806b0cfa1a3c327868d09ee33742ae848b0dfa18d42cb8595069a4b8c126808d0e3d0b4e00482d2829719f434684f700d6052c0648cdd0c9e1bf42ae848b0b2e16542b78a7f00124b8c1a6414b829618a66fd8130833701a40cd45cd80d2467488b45b18fe23fd211bc2371b35156e37686d10cd914ee2cd8e7a804f009c29d83a10b9914866bd8c4f040e352a213c06b0b3627244c4923d084d142e3f981a308d71bd44054453860218bc141440185424b820f4c6290a8a07a43408249080237ec23584528803151431481e90ab61a040358085224e1bf436a8ef30a5e180c2d884010ed637e2200c1ad00d64de473d9157084e1004257c249101a08341008c4688a715146fd81370b56002c229446b8d1a1a042a289e301923fac35e85aa83370e842354053806235dc1d380b88047187401c802306aa12bc3d2870b00a504fe285852117e606845e880bb26b62fdc0cd813f17be04dc28f854524ba2fbc5d9820117821a9c0b286bf153d142e0d1819f033236cc6a280bb1bd61fb40188ea10a151fb60d1819f1b6602ec6f581991a8a04dc28f925d1ad208046c886a70a33026c59b413f806204fa0cdd35d1bae04fe750827a825f02bc4f48e2d14d900a609f819b025e1fb49ad80bb0a3200a23f6c13f03361fb418185208fdb066c097935b027e146237ac6f5176207fc5df46f5841a081c5d34519854a03ac28c419b817604fc7e380d501ce03ac098826b04da09d40cd87ed109e13d47f984cf04da02ec0c78761263a06d43069333072a15149ad86f5106e219c1038bac8deb01ac37a4867906e44d4103886397562e0c8798a8e909f01ac37e827a8ec34d6c5f88bb116c62f740ff8bbf0d4e2a743728bed21e62e340d980971695066e0d1819a8deb00b409082ff815e2d1a0cdcfc7027e039c05d935b026209b43f986a71bde1fcc0a9816f02ca0bfc0cd8b351bc2343c37a8dca85ff026c55a419b840e35646af8cf70dea2bda098d35b017600a417f90f9033644d45ec8bf1041a29dc3538a9b02622e2c0ab86f517d21b960b78dd2826308940b2813085ff02ec014935b173e444c5a98207041a2e4453b86a705fe374c09882250dc90bfe0b781650dc900a60cc81a3005104fe035813f1f8e035407380eb0e560e642a582d701760bfc3b08eb70fda06644b2476189ea1bf489442ff9f8e035403582691fe61bf44b691291c3104fe17f82828053350c0148c3f01ce3102014d35b1a7608341038d231a321a9c574884f1ba604c46a08217044a00a467987610aae0574389813e909f054c0b781651a821bd4679432780d6033c0468113132a10bc193842c908b02ec21943f79faa401218fc3550a6e4c4c18f4213889a48fc4228685017a209c431816504260fdc82685ff097207242c680f487ef2114413884f07ed218e0c381851082192434486850a9e05943dc8d6f136a272c1a58972909f1a1405e854f15aa0482422c685099a03447eb8a0d23790fde07a8f1109720fdc21988418d0a419c0dc8fd6907306cc550483182ca48fa413c0e70d121a1422681ad0a9e16dc8e7816508f733ac6728c7d08f62b4a3e1c7c3048d1df62d6877d03591cfe2d486b68907022c8cf801c859b1ac41718dfd090649620bfc0a109aa1f4c1468e550f1a3a5c93a809b114a0b940629039118e0a341598a61041a2d6a082c4f7018a19ac17286f925c2021c7d7806b0fd219d41a68e0f048a06cc0e0824120721bbc7478611035a032466e870d1ee6209c214839502fe27bc39f91d516a21aac08287bb059905fe4188841004a20e4584817f15c121065578ab503ce2ac241cc025041a2ce40bf8aea90632a44543820d153920be0358121105220b6003809f151120a64f780b31281209e37c8e8f00d61fa42c68827198e06b2413c66b104609140e082350d1a18ea411c68f0d22481c31d4821805a33f240ac4e11db1204684682f91e26091a3e5c6ef25e91cfe96388dc8e7b476c6514717819e2952378c47508e63d12362c601011a0f9231bcdb31b5a368468390f31635185e14c81008bef0fb42fb46059f5a09622fbc06113de001a2c7c4990a231a542fb86968a1735a41038c6a8a0f347462182071a8d1406124824d018a436a215c78902b50b566eb87168427153c3024101853e49da05ec4e10de212742858213020202f4333806b0a9e0b5434e85010c2e2b6c26484cd0d5a1abc32f8e2f02ca25cc21583c1089e406a280c1010de2153c109806b1ade10ca16ac1010a9e1bc4109806b05aa161c56d8aa508650b56080854f0de2)) (q (ReplayFast.packedGroup 6 0x1d6c3f38ebd1dca23c49be88f281db0724316823e819704ac0078d25087217d4300862d002a069c0b280710d0a1a4433f86ef025205b406481ad019e13dc02081c5132a041c04080eb01ce208c245812f1dde0d3c19d860b099e0e0c06588cd120e22ac2d788bc8197184401781a7019206b406580a1013e2a645468a9b151614cc2d183ea819701f40038e55165a1e2c32c8771079228240bf89b680e3095400a402f80d60b9c19f8e3d120100560078041002a031433580711f8e00bc1728241048a3dcc3b980ca805f3f1c0d684991c8a196c33592b9018a033c27b8fad05ca3d4433a80871a4a039c017863a80e3005406280cf09ee01040648eb105b603ac07380ec802b01c400a814b00d60a3446488cd119e1a8c13388cf09ca1264466806b1192052444e866322362f944578ebf0fb2079422f414b80e201ac00a800f0082052c4808907115a074c06488bf04ca1d0c790414b819e01ac146817711fe22ac15b814b1d5616bc764875b094622f447c8ee509fe0fec20388f10772239a0bbc06b02ee38f445341778d4605dc3e28ebd1d760b320bbc28d24ea178c32a81771c7a22920bbc6a3051a12649bc869b091219843fd8eac80e301ac00a800f00820a34038817704963a6c45588ad2726229424c84e521760b3493a86550d364de424484ea859b1f3c1e98ee505664ab472a889b11460fa4752417780d60a3446688cf0d4623240bb8267879e231a0bbc8cf119a2274331806b11921a8c146849902ee1b2c3eb8e9724ea195434d90b926f2122401984ea82ef139424c911b02930cbc064407185ca01c208bcf8d11cd043608688ce821f126427292b9217604d2086c8af0d5623347e381ad0956231c1f4882508d218ea082c88110f621dc1e6888280e3031406784f7008237d481c80eb00e20324076c66f0cd64bc42238e4508de04c475b8cc70a960522038cfc7018a19ac12290390482003c3b980710e1a45047b980cb9ea60412038c66b018a09143b98e8e805f383c8a083d70a590056377800f805e01ac37e800f002a3f1c06782eb25c20bac33384ef00d604a40d38a0b038a4a240b3842d047d00be03586fd001e0ba401780eb002a3f1c3338041111e0bac970847701861a6c1758071192a38ba038c567034e0712017c06b0dfa003c1759258802b03241718029211d003e007810f020e01ac37e804100e213246cf81ad002a00bc21784310702424c0199156805f043c05f810700d600bc84680cb070210b48b683230171032e019916c805f06b4264806b06d2455c2168381005645b200ac06b0dfa01c46cf81ad0daa12e400780bf020e121c23b86670082032c00a802f06ee015c8b6870301721a7c194869b136a05ac2b640cb801e032c0838ff480e3032c007810f021a02fc0628107090e11f423b806b0dfa199c02086ed01da0324327811709ee0f64217908309ce424c2678071075a245c015928e822f265403586fd0cce1bb406481bb00822084094802d000e09344478b511a9a35d41318d2081db199c3768fc703761d1456c869b04b2045c1c083d901d9045e035811701da0c9c02b842e81db3f1c2408b270dd60f6c07681308197003c087810d017e041c243847700d61bf433383e904ce1bb406587f10662139c7e381bb059a120459386ea81970fa4020806b0fa20e04065817721550cc60d683e9021a041c03587f109ce1bac1df80711415099e1f4806b0dfa132436a8d9f07be06b438187f082ef015c017400f80d61bf433384ef00d61bf4252800f094e12ac133817711f9003e03586fd094a3f1c0d680cf0cce13dc21a84e50932383c17590391cd24504007865d0dda13244da8347066242a41df8e7c801f12642b2800e894f077c05344a5819200a46fe42ef898e0bba235c0b300d60a3449087c70e8d05260a4852e88a7338c1038c9a884f324c3c78c20878f43cc668436190c62eb2137c26d094d07a61de915d0c75062e48580b3122a24220a5c28d1cad030696084a5031501063408040811302244f940418d1e03040a5834f0b3633847358361035a01043f981a7054230d423588070a41052e0f480ed01ce03940a586ef00823bcc27a80c106c206b40d380310ed615bc4e486af1c3e109c91e89891c7e32a20f4c0c106c206b402087f326f2069c73d8c3508d61734290414b818209bc020806b0dfa18d42ca859700c2052c235809b0755052e03080e712350306137806b0182052c37e867d1ea5052e0208ef304de03042a285850b362cac12640c186c201040d381ad078e13d477980c10ed600c42b7868d0cfa07a44e485870d5e16e491e8f491d8202e2060c3c706c201040d6806b0dde4de473d80c1029610c2060c06b018212ba1e3c04104de01ac37e86350b2e15bc018846b013e12ba1b0c0410dca02ec6fd846b0b56068c3f9835d8c5e1caa137c4530602021402080bb047737ec285404180820a94253804108a60c0c7038084846f232405988648297139c42140c1877a032a020c041019233740a5868d09ea08ec11b855d018215144da918484d301241b083d70699030606080410192052c377806b04de3b8c02f8a7f01e2166c27382688183052c02080c9047603040fa86510ab60bac1e340c1829613d402080c919ba08ec11b868d0d1e19f4035835d0d5a1b5c4fd80c10fd208d21aec14b0476) (ReplayFast.packedGroup 6 0x326207fcc9d185a081c67440dd81e2139c4ee4015819601047a58031002a09bc82d8e0701923b8c37f84a10932164200ac76b1e96032c007804101fe1d3c06e882702ea005427a810d0d0619dc3ea80a70fee1b74506860d038a418c047410d8dde005607f882701ba1d3c2268f4b0196054c007804100d61bf43088677002a31cc6558cad1902155c29985a31eda4bb200ac44d01921844413874f0caa3d2c086832b05da0052086c61102ea153c226803102a6051c899801b0486121c05c8065089e196c4ab821f0a5e3e142cf834f021a052e6458cdf16ee079c666410d8af61e7c3898e7302fa31fc637855702a900560a98e5d198a31d464b80150aae086c235871c81bb032c0b380dd037a2a8206ec0cb028a050c0a0816701fe1d3c2a78031001e037408689b50881043601880ff0a9e1d3c0658143028a0374065814102ce003c33b8ac515423df419540dd81ba0fe207fc0cb0296059c41c80cb02963d2c703812b031a032c0b2800f0282051408680ff029e0cac98e89b520bd03fe0658141001e03fc176418d9e96381c064417f930a15949c7414f992e33241008ca482973d2c065800f00d6052c7e3935b02fe1bf40a7915b1e9241940c6817782ee068c9a28b6b04022df20c6cf4900d61bf47a58e071f8e063c135876b0196003c33f869102da06340e682c1025e023a0c6c1bb154105fe7a5814b1c0e3f1c13580cb001e1bbc7f981bb02fe05b4550417f82ee029c2e0801482ef327467482011959052e065812b1e960434053800f00821bbc0bb814b0c5a34947f586b306560bb45b8809f198505de12a83c28297069c0e3800f07e504be2799366821b010403586110fee4c7437e4105830a272a07dc65b0cba272c0c6852e819703ec0658dd7019103ee08280fb01ff1bbc05340fb81963f1c0d6800f01ce041427a804100d618443fb86d90c1a03fc21a8499016e283499080fb0f6e3fd207fc00f01fe0fd407f800f025d03fe06581051f8e06b400780e700821fdc30680fa81970414007804100d61c3408680cb1f8e06b40a59141014e03fc30680fb025f04bc0ed885a825f02cc2554021872a008498f40ff82421fda065c1050dde04141708ff301960b5c0d640cb820a0b847f9860d0e1a003c020812f019603fc1bd9357019104be064810500d60b847f9860d0e1a00a429d842c8197032408282e11fe6043402080cb005206d44d2410d8e1a0414007806b025e05dc06486b10176331c065826d0a16223c2a692090052043429d85c1085a1fc466b4177820a1bbc7e381ad001e073c386810d2282214c1fa80b307d210141de895882971bbc082412f922602cc4b0410f815a434a086c9110166257a082c10f021a04147e380bb198e032c136850a821f375c0864105821a375c08680cb021a1a143488e69021e3f1c44782d900820a34136812f0e1a331c9ab853b107220440828874825f01ac0078120821f0744086c70d00d6003c09086fd008204343428677021e32ac0a58f950795043e0a580c9049e05dc087802f119a231c22288ae821b01ac00781210082052c0868691093e01844148ac102c22b2a086c041021a0924722824c821b0104007806b024206b408681a7025d043633f81a700d61bf48ad800f029604840d681d902fe2a8408684e7082e14ec7fb8f49011d0436064806b0dfa01040d6810d0c5a180494b85f682ff06b44bf802d0fea0a743db417783fe0b4a0a5c853016621ca097ccab195a2db4640903b194d04b63a68246805f01ac11b4015919a02cc434400f819e00540178fc7001e223c302867f01ce01c4065ccc7026101c6792826d036616f2007c01504aa00bc7e382df001e033c00a80410d0a032c07580711f0e37fc23e812d029604bc3168165039904be752863b0bf604ba0a5c165038904be16f84f704ea09b48ac884b1fd60af4555412d85be3e1c23e84f70c66189475281cb039a09d41369159028a3fac2eb8aaa80e3032c00a86910cfe00bc7e382df001e13dc0468087020e01c419282ef09160d3402086a726b605941bd862d038d01c60658081011a0054348868501ce03ac777867f001e00bc7e380cf09ee010413a826d036606ec17f812d0c6601c423c9159099e0e541d680ed03461d843538361040e20da096c1bb0c7616ec076c0ed03a6231a076c28d03a60b9c15188cc81970054342867f001e00bc7e382df019e010477d9165132a121c06580ed0c4a04b413a826d03663fac2b685d10ef904b67e382df238503b631d86eb03762772065c4870d0a19fc020862d238601c613a826d032206cc7f5856d025a14ba017c00f002a00bc03580cf111e3eb43f480710d221a1407380eb1dde3d44043808105ca031433f80c9035a13dc02080cb14aa03b40e0810d8c760fa425540718dde01c40ec888280e3033c4478fad01ce03ac34886851dde01ac0ec807081db091c68a8cdd03f2122c2948651069a133c1c9842107c5032e4478f510dde13dc020800d087602bc419870d026a11548e5862d03d101c643e8881272621ea017c0c9001e0054035816d034e059409480710dde1a14076807d011a135c0658149021a00bc47f410d801e18b40e382ad002a09243778041025e04320a4c0b526f1032e007801502da069c0b280ed035a010431d83ef019504be14683e90c5a071c15682f70eae))) (q (q (ReplayFast.packedGroup 6 0x1c4c39c81da83cf1cb473987250e66076e73b824b03c1056e0ad81e103b61cda0adc24b0e1e056a0f1c1ad00be003c035839521d619040f18dd8833b08ec0cc816d034e059c0a9805f001e079c873872d0e6239cc39287090e6607841258e770a260674874423b833206b4034816d034e059c02f800f1a1a344430e85330b46079c725819d8b4606741ca839f1cfa43ac1a78dd507d6342a0f3c05f001e059c0f38dc91a1214cc873872d03b71e8c0ad41a78052003c6938199035a364402f8d8b0c3a069c38681e71af9069e6c885330c3a168c0a981671a02155c1f5841d069e0e5473e91708323003c87f8b64823305b48254113801e04fa065d2d51bca18546f14071801e458496f86e68053069c05d807100523f1a038c071054a377c005907680e3003c05d80cb00e21a5a065c2a504ae203a038cdfb019500a6064826d04ea3fac0ed8071005205bc11d4029801e064413682751fd603240ed92c5019209cc135800f022604644ea802880e30644064800f1ba61a5c0fa825908ea01c20c8c26d04ea3fac06481db00d604840c841db801e16b42a58cc7073240544bc8250832309ac064800f09a209b413a8feb0322076c6e9869703ea096441c82f883b7003c26889c90d2e05940ed42519a4a29ac856852e83eb003c28840e589ca003c07286670a8605940d68085001e01ac56a812108f50396042800f0eee0324072826703ea0bb4817826904b2069c2728499001e42ec1288827255213aa128c4e5093242ec9bc80af09ae427c33d84f709ca0424707816504a20722134c0e504ce032417684f7205e003c3bb81f509ca12640d6869d0d2e3e4424486690cba0b2c3df8187217638bc07f84eb213e02bc08583910039099e2728499001e1ddc13340e589ca1264007877701ca099e33589c31c5e1a52072c00f035a099c6e08dbf0c3a0392133c0c904ce039607280a684cf077c88d88ce81cb003c3bb81ad0d4a06b4007863909ca126434a858f26f2039409586c284a311fc2b287be842300c46bb41478cd6149a091c66b23dd01e637b849d1d2601e46e9813b0a2101e637b80790a9604fa03cc6f7093a165c108824704a21a540b2815326b6108c749806b194204dc535800d0b3e4d3c13285ad1746051c35d81230a6a238403c87530fde074c322883b04ce169c1ce42678ab23dfc39042658e7610ca128c211084601ac409844d07ba153c2f2800b086620540c942478b2e27b42a78606848703bc38880f4848312744f64237833e2fba10fc19f17bd086e6c9820f18a507a65f9861d17dd07966e6861d1b91076e007847a83a309a424541cf93b6274c4f287cd13990636200848a82ef32343c9415583462f3a0a7cda90c3236ba0a5d2790342065c6a141479a6a1faa07fc14301fd04c6042800f0556003c042810f03de049e27380f5216a034c10c410f821e32f40cf8b78821f043c0d28bb8821f068c5b7410d9f9e1d9473d40ffa05205d2039c08503de03fc007935b1a92331c0a9810d164e043c039901a821f02140078ba3054e049c3fc410d810a1c1c0068d49001e07e40fb82c50e7a0214383802d198e0d7412840ff889a192c3dc935b216d03c694a8df080e7133426084c7097609f403940dd9c8203d2017c6b11b1d003e0078085060200bc14183030176381c1378176819702ec285826f026100be37c800e802b196c9bc400f801e01ac090801501fe00bc7e380bb01aa03c413780dc808300b4383402f81fe00540658153008206b40d3802f021a043c0a3820d195632b429a861d16da32042d1806903ce445c65387310e12172c1ca839f123643ac654414799c633a430e8146821f30ac6168c25169e3074610861d021d051e6748c8f19622df4664810f80d20bcc7429116821b005407f802f01e2069c0658129008204340a3820d16da32ac64080690296043c04f8ca882971b1c36e8755195d051e00a80ff005e03c40d380cb025201046158b4f183a01a404f8c29021e1b1c36e8755185d043e065800f00d61bf42288e8f0c5a19ac7a9902900b5043600a80ff005e03c40d380cb025204ac0d6800f008201ac6718ce9191e2df430e8069021a1bf4228866b1ea64de419b81e719a1043636386dd0eaa33b2078c42701e230c40ff8c9e81e308041068c1e8167043c4d6402f81fe0054065800f008201ac34186770192043437e802f24260bb41958c25194a07fc64b402f8c221fd40958f070caa069c09481ad02a63a3c0a087d51316434c0788f7304ee3974121814b055a447c7ce834f0af61e2439c81e1016600bc4348a0f10d5043600a80cb22da032409581ad01fe0104377810d270a192c921410da42604346158cab03fe326a086d213021a029c30e8c9d03fe30b2086ccad0c3a029a07fc68501fe069c0658129025606b40b68165002a01044d48147069e04340a7861d031a055463b418d8c3a05546438b73158e439c743879a82ab0d5454481e71579053e6458b770b9a33320a3c0cb02da01040a38b7701362b2a0a3c0ff034e032c0b681650a66051c55e85811575051e29980cb02ca051c04d8b66828f032c0a9879b0aae15e2086c457066d03fe065816d02ca00540208fc726b602ec06a80dd04de064408680ff0a963d342f2410d821a30ac60d8aad21e6309a086c453021a081c63d83c715a1043655f8c7121e6) (ReplayFast.packedGroup 6 0x352400c8dde82630a7c14989c0812b003c68d4025812a04c4007808526b6009414f806b03de01cc3838d49001641146ef86330d9e16aa035c00f00d601c2098c00f18d202560078095010a317c45e40958262046c43488bd03221be422e809480d70564035813707ba147c700814b2392066c10691148337003c3e48d1e83231bcc483417d801e05f20c5c18b001e06440d18bc6832306940d5418b80e2067c5f1417d82620c3a0bdc00f03462f220adc00f02b501ae0ac83dd001e2534035820102b7068c5d44159801e002c0068031086625340c9852903f2068c8044157801e28120aace5d124d053e17e813082270e2c8ee40ed801e328a075c00f1971039e1a3892881cb003c155403b801e00ea071c0d32511012e1a5848b009615b2064c00f059102ee0078ffd203502b62ff863c80e3003c0388daf10aa003c05640b3801e10ca038c00f00e2369404f8bca80e3003c0388b1701362f2a038c00f0866003c5e580bb1a0a01c46ed80b28177003c5e580930366302a038c00f179601c4059c093181501c600780b301761c4c3998d71005a01c42f4803d036e365c17981e1029e05c488e40bb801e15646b88071220e44046cb81b7181502ce007802d1a0636a42aa935702da059c6b88d050166302c05d8db114b21e7c3899107260902ee01683dc8167003c52d87270f1229641ee8db080e3003c03880ad9816024c5e54071801e02b458b8071086502b60a9896a815719ac24540a38a82116a038c00f02ae06cc682406b801e05546d840678c4e0cb42144029801e32ea012c3050261008e2cb8dd28043003c00c401f9616026c5df4015960e2c041d08a90801f00540428021002a021405d801f002a0214014800f0226352401181991a8d008e00a80710109007e00a8085003e00860898257198d007e00f800f17ee0054042817d0321007e00a80bb0109005600a80e7001e2dfc00a80e702b6003c04d8ad2802b056c00780c9035a008428c8021003e019c00a80c900461c3401240238046009604d81ad02b600a40078aed15721e04012931e804705bc09480ed0a9e056c014800f01362bb455c8add1666168c01285330c3a4c7c1f583950265008600f80c9035a00540ad8029001e2a7c5d28bf3171e168c0ab802102de07a45f785330aae008c1f5841d0f322f7a010c0c9001e056c54f801f171e055c0d68bf300ce0054076870d0d122f7c0118bee803f019c00a80c901da06b4014800f02ca1c3412c874b042e08941158643003e2e945f98b6517aa2ecc2d18263014607ac380817a803f00540b28067019203b48d0801f0e1a026c0d6815b0052003c5768b370f024c7a00ac0151f8e038c00780e500ce038c07580ed0cf215140d6801502b600a4007806b135a02cc9098e61015a450434384e5232a0034055881f02d23e7c122858d02b2298c51c8a2500422a020acc4e50052186c0e440ed82b6003c07640eb82b6003c07580ed967a026c5fb40eb802a003c0758f7326d6484a075c00f01cb075404d815b001e03b455c40e382b6003c586809b178101c60388199032101c600a8029001e349c106820118861ca468e406780ce056c0078071161a083455c80e715a501c6033807101ce026c0c84071801e24c2033c15b001e24cc32a800f01ce0394033822503b5019e07380c9035a19540ad8029001e019c5768ab9153e2cdc012931f072a1e048c48fce80cf039c064806702a61c340ab819a80cf039407580e70192195400a8029001e05646bb816f001a42f401a819b00ce141c4b7822304e201c44aa895b12d20acc69c40678072039410b80e301d6039c06481ad0caa005400781390e461c9c3b1809b146e09ec5b28bf317be089c111827100e207e429c85a306220edc5ea818b0c86019c1ca903117e9066e0d68029001e33d46888c33171e066c6844159833a00e40d6800f01362fcc0ac8bee81cb03240ad825902a605bc0b280e5034d076e13d809b02b6003c55c820715f5069e07381ad02b600a400781db15da2ae454f8b37004a069c98f8fcf0f01076e0ce8039035a003c04d8bf317de07a429c8e8a834f0e5498f419d82b6003c56e809b171d03267e38015819200540becf4b0225005600a80c90052003c8508c4281db056c0078b0d03fe2bea00ac17d019216ec00a82a501d905f608980c8802b02c406484e5002a4d6c22c401589ca02c40648015088d05867e6914282b706740ad8029001e2e945e0802d00be05f45f781ad17e607a40b08b8f02ce468434b41618a66168c0b0855708564bb20cec19d02b6003c0b681a7005a017c35381190b6e147c13d81f501924d7c877419d833a069e042825726ad0676413800f02da0964335805f1f52004c029415b82b600b48d0817d010a017c73681f482b700a4007816d034e056c0498c01007a32440738c43041a07fc6a38d1d03b6067404f8d3e83b7192c073874a833b0da47d1417d8e0e044a0adc05f001e06640d6815b0c22032c0be861d0c4237640d6816d034e003c035809319d6306407383d918d642a410681ff1bd63dcc6b4417d8c2206640d68069001e01ac6f190e70c3e39cc6ea8093182e0f6421789ab06d207920adc23b033206b4034816d034e054c02f800f00d606746f180930aae30640f3817d220a14546f4815b072a078c1cd83d908520d3c2bb879f0f12)) (q (ReplayFast.packedGroup 6 0x640b28129038e0724121810b05d902be057807b89ce0ebc2eb822902620c6403d87b081cf19943348a850ba202be3c28094809709542cb863f0c72018c34a90dd009613dc0679301026e38742e986fb0576484c8db80e72566149417182f7099e0c2c187808d07ce121c1a48e1101d202bc094801c861f18fc70e86390ba60bdc18586391c3a06a427b861102da05940948fcf03921f94505810b07ee0d3c5698c7d19de334c4978ce4861702040c28e1a85ef12dc17b813107250bde25b80cf09ee0f44245810901e90b8e2cb86950c7243740259301026e06a48e1410182020d5a15dc2df03061c6c19f4137889a04dc114c01909ce0cb209bc5970c7217942d680948097012c2cb86390d2a01e412a8063026e0354114870505764aca114c019068d04de00c832b05da185c09b404b8252165c31c86950096039c959852521ba26b40b2822884a300647c54229803209540319077038e40bc13a82ec828b048407a40e78b2e18e42e98e1d21ba13943bb852f04a2039c1a5814508fe41c40bcc4e5217641dc4c5801d06160722025c5970c72437434a815300c6184425c84c5097e133432485a9256614bc35b8251087a154c02580e7028a096c1a1822921760cbc83b8e1d039239f419c806502f2026c109831f170e2e6441f8bda84272e745f5883f171105e6599821302f22bb2109c72d0f4615d429b8b2480c7006433386ef00c60b8c2cb86950d3a413410982a485c700641718ecd04b10b8e0318fdb0bfe2802151c627016505f606a827480cf0064126825902f9018e00c830f00ce02f417b806305320d5c7cd82a280c702f4377866700c60b8a17bc381061e019c05e838f0bd223fc14d830f00ce127c24c86ef0cce02f419288b9241e3e6474d82ad02fa0bdc345875702aa1dc432c8fe4871f0e041878067093e126437780bd10120d5c45c88ff064b0c942f8842903290c961928ffb138a09a21c0c019061e019c23986ef017a44ec2fe84c90d621f2c1f3858d02960d5e14d921c861f4e7400c8067093e126437780bd209a1334358830f068f048414442e380320b8a187c01902020b8e090814a82030a6c147810113790a8e090898c820300641fe829b051e00944d940678dde397c03340ad80322322033c019017a12640338101091a02b42dd88cd0032232400c92710546268a0dec019118102b600c849f0dde18440388ea909a209a40ac89ef02a6165c0c883610f5e171c4e640678dde019c0de85db015906f600c8067071e127c05e83ed05c5019e4ff849f08e61bbc33380bd061e17642ed91d30c4e174c33889b512e613240de8066861f1bbc83c42e389321bbc171830f0d160bec0ca928b1b050c3e00c86ef05c6127c24c91ff032a37146ee83fd05aa0c6c32c89d285c7127c37780bd21a2165c34982e285ab00644d1829513bd0996542826514d50b1e0c1830e84db00641264257868e118a100c01904b107f60a7829b1101053e00c887282630044005906304f5047e26580f6810b12e426680f4804b1dec1078fe28033021400c82d5004901ce1d78c8d0165006603982c70032053c08f838080e701cc12b813082b706840d1815b040209b208dc2e90236082c0fe844d1acd003e0078356878f003c8224127801e049a087c00f021d0996007826481bb003c06e4243801e090a1e1c00f19650ee60078636876f003c3ee4221801e08821d0c00f08d90e7e0078e82873b003c604439b801e1e42186c00f061908a600782288633003c18c4399801e1eaa1cbc00f0b05044600781108723003c8784383801e1c621c0c00f1f950d86007899a86bb003c21f433f801e385a119c00f04650cc6007917684a7003c129432d801e3fa2193c00f0bd507b600781ec860f003c1834325801e0e5a188c00f1c4d0c3e00787588613003c4f34305801e269a06fc00f01bd0c0e00784b084ff003c13f4301801e2d0a0afc00f02bd0bfe00787828123003c04842fd801e2ca20b9c00f02e50be600791c685e7003c67c41af801e06ba177c00f18ad0ba6007894c85cf003c70142e3801e2122169c00f21690b360078ab2840b003c10242c9801e4b42162c00f1e290b06007883c857b003c64242af801e4842155c00f26510a9e007932a854b003c8ed429d801e406a149c00f24bd0a360078e908513003c7884287801e12a2142c00f19b50a0e0078fba8503003c85740f9801e03e213ec00f15e509ee007899884eb003c4bb4273801e2e12138c00f146509be0078bc884db003c5e7426b801e2f12134c00f1b41099e0078b1084c7003c65b4245801e2c6211dc00f1b5508ae0078db4844f003c6ca420d801e32d2103c00f149507fe0078a1e83eb003c52640f5801e03d207bc00f01ed03be00780ee83df003c14341eb801e0a120f4c00f161d079e0078b1483cb003c54941e3801e2dba0edc00f15ad07560078ac2835b003c14441ab801e0a020d3c00f15c506960078bb4833b003c57e419b801e2f420cac00f1b4d06460078dac82fb003c6b94159801e2c6a0aac00f1b6d052e0078cc0826f003c6cc4131801e0c2208dc20903fa067c5aa4025810a006406a8025027e01ce04286f900d7075c0534025801e02140f78d49203500660078085004a04c40ca825702fa046c01d814f00d601cc00c82af0de60552035c13100d50066007808503de) (q (ReplayFast.packedGroup 6 0x88600c88c28437006444e42058032233a101c019115d07f600c86fc83e300644f541ed803224e20e7c01910b5073600c82ec837f0a4c6ee41bd893e4c5a0d7c43506f239ea0c6c391021d058e00c88cc82770c143198ac8826f0614059411186f601ea081c5091665039e05980818a96177a03dc07b00c604da03dc8dd0222006446d80810d8e1bf403d81bd0536052a040c8db020606f4148808101cd040e0818111837a077c057410380320ff400c81030d8e1bf403d814a820700640de83a500f61b1c088813b02062354272820d205e03d209dc1bd056e0acc4c34111837a0e94088813b0206235209dc25500f612640a586850e1a42e2088c019037a0a4446b807b0d8e0a34156810311aa236c1028803141d040e0de829111ae06f49c988da80f706f403d8111026e1844081813b116207642d788751dfa227a09dc07b10b904de25381bc822306f4148811d03be24fa03dc1bd03be06f4088824b0d8e02bc03d889e822300640de8111015e235c08183fd111904460ef81bc820706f4053808111b6039e71e889e815f0a4405340a394de3a52040c66b00c6235c46d86a300f6217427b82db018a3c943dd88d5086a12649719025010e02040c682351396362409d937880f7006446d829b0d46235c74f888d0f76195412788d5224a21d2033c2d90519012e37b800b8096002c663813e8017012c05185d300162a14033849f0d2a176405784ed247e116c073807b032204066b1820318c9039e57d8ab90406056203dc16303fa014e04d819a8017019c05185d9015e012c029800b0c4e349493387770bb617642e985fb08b6189c300881702fa006411081010bed002e00c804b0146176c542806700a61764783863f01ce192c3bb8531102e48fc005800d00f609040e6810280f710a400c80ef0fd20cb412c807a81cf028c2ec80530bb6012c32f84e5093229ca029c0670146176402580e71a4a014c39740e78032012c05780a30bb62a140338695093a0e9c30486970bb2173c8e78817054a3fac11284550bd21804313827f02020b5407381cf0cb22142033c0a30bb2176c2ca857f0e5e019c24c865b1cd239c485c40678032028c2bf872f0c46012c033868904b24054670845503e1039e00c895d12c225644ad8953037a0ffc96540678096028c2bf85d901ce3cbc03381a90592003467082ef0436082c4df406780320354193818304ea019c12682c9257645a409b8c5281cf028c02582fb0222039c16341118146012c91f82fb03da14c2051c04b022206bc0c38183037e15fc34480a30ade33840f6c00d03d906fe05781af0e8218e2088c04b037e044424e8078822306fc31c86010222012c118822d024300643868121054d08c634b80cf048e06ec184822d86e201e20dfc111009616542c5857f0c5606bc0c38183030a29ac2978439037e073411680cf011a10a4670829c845b012c0d781850b16061c535857f0a5e10e4088862b030606fc0e6814504a10736278849d260221b419c41bf803210e42ca804b037e13c424e886d0d32096411881cd045a20ac0048d76837f012c0df8019048e0484128c3990add091e00c80cf1ea209620dfc1bf019e3d4453f8ce103e30a947f541bf80320484102413783fa08241078312822318f40d781bb047e02be02580610b2a127c7ca807980321442029c0191e5a1bc4304404b80f2165c02585fb00c6014c3139267015e1cbc3bb816d015e176c31386011f9e0dec0888137015a0a6c13f41379f9e00641bd813711aa23049c988dc826f0064007829b118e230c19e88c4822323e447388f1067a236a057c6270bea152c9ad8d49078e179203cc0190096014c12a816d015e127498080790166060c0dd84dd05fd02be02985970c82012c2fa82550c0202bc088812b1a4a29ac34a849f1d5210a405d8d531d2a3b8c7f541118032165c029816502da4d6c1dc829f05322332057c01900a605940b6804b0bf617d42cb854f12ae116c32480af108a4d6c0dc83b9073e185a057c0b30252012c029825500c6060c0dd8185037202bc02dc0cf13d1014e02585fb0b2e181c029805b0ede153c120804b0bf6181c2cb805300b61dbc123849f1d5202cc3208601036a05d4214921f0175016e3038597108a13440da817480a7012c2fd85f50c0e165c03186271daa271c93383591426116c34e86490cb6014c22685e51d520f1a029c477025206a402981750032487c02d832d002601ee1cb81ec80a704a40df81c10286050418b87b3015d012e2cb863900963b54029807904ca40f2029c04b0b2e181c3fe805309ca1264197876e80a7165c31c863f0096181c76a87fd0df627b4409847100f6014a073c183072d014e2cb8e1d0c0e18e4959864905f6014c31f8063025206a421480ff00b6044474780af011a1f6a057c01906560bb4128407b80f61792029ced5093e27b2025c5970c7218fc12a80e700961a2c23990ad08de11c424c849d093e02bc397813709723fac25b8e1d00a63b8c0778145208210a20a2c0190241014e00c85970c7218fc073804b0d1611cc856846f08e2126424e80af0e5e04dc25c8feb0bb20aec0f88053024203ba09bc0190b2e18e431f80e7009611cc856846f08e2126424e80af0bb204dc06a82bb028904de2cb86390c7e0954073804b0932018c2378471093a11cc85680af0352) (ReplayFast.packedGroup 6 0xde56581d51512067c075839303522af456980690aae067c5508633014e186419683d903862b1412f80190ebe4b4c39682170e4a037c87b8037003a0606844808e81d70104050882c81cb01ec08883551f9d026628681fc80830104030839301ca3224075818116ea02647fa8069038607040b8816d198631e466a8ca904be08749bd418199b2010403080e5191203ac5ba8ff500d205c40b6910519aa32a473982f50e6628fa072c0991fea018402081bb035205c416740418302018408780e50e560dcc9ad804102210606087818121da03920c0c18101d6067c5ba418187924d6c1a981a10302340c0174353a102333c681835315990f2609380e4845b0a3c14a822c876320e4059439382a60182167c2cf0c76029a15ec2bd065f06ac00c42bf89660cba154c2550551093e1b880a6823f12dc08f405d867e0172101c70d227e48fc85c414989b23ee2081c423014d02be028840f0206001a031c0a706e20e8200cc1491166139c10180af0762226c45c83c9014e018c45e88bf049e21640679393116e3d4477e801f057e00620a4c8bd0792029c0a48063117d052605788b904060e4c42c8f8d0f1a3a5c26983b111361a8c3dd8ec5116e19542728499029242ec38b43938726093e45f86a304060ae405788b90762226c3dd829b141e22dc4468655049e09d4438439384060ec444d83c9072502be1e48203015e02f445f43c983be080a1e1c0ef019e05121dcc601014d006600c802e876f12d426380f68763129c45e80631c7a22fa1d2c063014d0e861ba839f847a0dda1c9cecd014d0e46505801d068a3f621c7c43503310e0e1a8823d00f50e060468f50847308e49a5437f87160c2a146c2550519007e2ed801e86fb13043ff42f389e20bca1bdc9d903350de6939821a8227139c089434f869e10ba19bc34f066d01ee1bf807a86ef0ddc03d4375883601ea1b4c36900f50c8e191807a86c70d8c03d435f86be01ea1adc35b00f50dce2cc807a86e3165403d405780ae01ea1b6c58900f50d961b2807a86c30dd403d435986e601ea1abc36d00f50d5624b807a868b0d1403d4343868601ea1a8c49f00f50d36067827c8697060c0d6432b86562cba1a3c4c9099601d40f743418b3601ea19fc42500f50cf620f807a812f0cf404b809b16890cf654a8093154d061e0c380b2865f130407b432d959e026c5bd4105820a09ea0cbc3b7033e065c5cd41cda636073210fc02f043e0d541964237846e0642196c19f153d0cae6ea83551b890ca66f18325966e0d546e6430597ae2a5c5f0837b06090c4e706807a85af106403d42a38546072215bc785027d09c61e18d770c7109be24c80b884d72bec04d8bb2848b03540d641e996620d4c6e341e5819e03bc015827c83b707a4038415d89ea05720d2c27b026e272a0d1c4e707320e820ccc4991646272a0c9c1a5013606720bdc37d00f5057635880d5076900be0cc8053033205ec017827f048a057417f81930a96039416b81fd1c4626d4148905e832716b403781bb032606dc135415d8a12026c0f1402f85fe09fc05981db021e14240ae81fd036e0bfc05981bb00de00bc82f417b85fe09fc0d180b302f6043c09f81bb00de14240fe802f036e417a0aec0b302ba0bfa0edc053033105ee17f81a3016605760cc80530366076c038819904fe18d401c815d02f5068e0d184e8834f026c13841a3833209fc3198052833309fc0f281a3033201c40d387850e5609161d986310c660912135cff303f9099e210807a848b10841b0807a84771b540fe41e98c2a187411d402983aa00a41aa8262807309fc31980710c5a1844059826b03b607a401c809b130209ba0f4c2ff0c22079c12285330aae168413383131cfa0d3c88181b70f3e1e240f487130f0e1ce473b85ed056e0782189c5a10a6618441ca83130b95099e122853304ce0c4e3d682738f461c82135c27f0c6601c4316827300f609ac0d1c1a303c909ae319807102f60d5404d935b04d509ce038817b0a6618441a7935b03b6155c2bb879f0f421c4c3cb879b04cf099c0f287790489076e0ed809b04e5018618980ef005625fc03084e5065204d218fc60307cd0c4e18f8aa1064a2a84077831300de20e4100866b0706060c78f83990f850c9e31981fc863f0c7c5508325836e0c4a18fc91b154203bc189806f063e272c1368399247e15bc95d866b23710c7e0048047112609b2189c3990591022e550808b085a16c2187c18714d50c2601781fc8587199c0fe418181d6098c1a88028801f0dec007807a821b179c086413985861d443928e770272145c0018180860b0d5403d42f3886a0ec202ac05500f50b8e0fe803a847b0d0403d412da6b6176a090c49b00f50176973807a803f007c3868ce10175007e05984170846354c0dd8e1d1c421c3405d9157247e00c478f84bd22b6017409a92f70a36048405981b70366021c171834d003e0804348867f0259007e40d823d10de2074179801f0d72220217dc4e7086a130c2638379109a0a24284903685ef48bc04f881918290bbe31d82ed837602ca00cc0190c2d0b8e00c850081e7006407942d58032446a152c01922f90a4e00c8be4852300642c642758032449212cc019221d094600c895c849b00644c8424780322312120c01913c108d600c88c6846300644e9422d80322582112c01912c5))))) (q (q (q (ReplayFast.packedGroup 6 0x44e0188053014a0d3203ac0530186029403a8031062901d6078807500a603140528489090e11f423b80cf09ee045407484cf03f6044c0ab87db021e0544015825d14da006415b81888227211c078807500a61224243847d08ee044c0158a6d030a00ac02980c300b2122423b816d02e2113434d4113847e25ec216863502f600c49ad830b14d903c602980c5014a11f427b80f10192041c08d811303f6038a078c0530912121c23e847701e20324083803b010e1f6c087815100560974536818f003105469b48bd4821f30140498bb2810f021c19740f180a61224243847d08ee03c40198a6d26b60dfa078c0cf021e045408e84e700a60314244848708fa11dc27b815b0226038c7fb8f830b6a18cc193834f02ba1b541bf927f089a03c42f0869b02f605ac0a8415b80a6046e0188a0a821f014c08380c880a74b8401c802b236605b408d810f00a5046e9708039007a00ac9a183412365043e97080390056059c8d94053a5c2023408781f9257600e4970802b2366014c0af8633032a04ac2a7815b023601c20adc15b05d106566fa803925c200ac029810f02be18cc059803d2686099c03a80cf01d213dc3b584cf0b6a0d640ca8a6b0915057e01c92e10056057c0294195821e00e4970802b007a4d0c029836302bf0bbc3129077038d043e0fc803925c200ac01e934300a6465c05880a71e7a005c21d8351021e121434d865503be02b43d38234821f0b0c536403983f24aec067919700a600e40af9063024a06ac0f58309021d057e01c8df5019e037c00c81950532057a0cacdf50072037c00c80cf02c60a7c0afc0e9062e060c16386b30c8e0a0a0acc37106ea0e0a04ec1fd06a2385201cc15903fe00bc02981f9232e4b8406784f704fe0234051809d03ce19fc348815f0916029c216834f0072187417383430c1e01c436a83b482b307e4029919725c2033c0d3827f09ee0234051809d0cfe1a44245815f069e0d6c0ac415fa0c618cc00280b302a606cc01892bb0f8608020acc27f085a00e41ca81c101360e72051c68d0cfa15740e8409d84fe057c002842d00720b8c36a81bb076a02ca01cc27f014e02740ed8667064d0016319800500710276017842d069e0d44171905f271e1ab41ad83430145014e0188052810f082452f4053833e4b840298019010e08540d540878306352409f4053813a085c0dd82150456021c029819b02b206549a1836104ce08740c84217842a0b1204ec217013a34e413082151aad02760dd8dc3010e234404e934306c2099c10e8dbe842f097410b81bb042a2ecc6b5808704d64d0c04f819506c2099c6b1821d8c32029a10bc25d04be347410ac0a909ad082612f825d1a39067e970808d001608220cac1950139066e04f819a832b2f9c0ca8d5d033e097408780188413465c21687f1032a36f410480a91aba097400c810f09d2062a104c4d725c107e606780b5016e28c206fc28f01bd07d621a89cb0332015433f8174806f07d428d818103f204b42248523041230440538323016e138c01b8847017a038417986a10a6205b413f82a9047e0de412b807d042a081414d8906842b198c7bc86c910c1082e3ea823e8413060429180b70a4a272429841f9a0ba07d62278f8309c60eec25e89cb086a19a422587d5071e08fa0c0c5250a36060432f84e31cfe0ef422780f683030ef40fa85250302148c4e441f5a6b6060409485230a3606f4608816d03e702cc16781bb047d078e0908495066d07561de8011002e0e2c5ab87c083031c341de416986860db40bd41658c5a0f641a7413d85c2006209dc4fd003104e60159342821f0b7c18840eb83060062036c6310ac2167201bc0ef0bce00cc1214027814e05ec2078bfb0655000609d80eb000200dc036832d004e0e4c030810f0252184404d8b7916ce0cd41388635027104ee013840b01d5009e00080a71266026c0f1806d065a0184000809b004e05bc340891b04162df209ccf4316ed049600c821501bf0a540b1406d806e01840758aa101be152c313879d025206a449981c3158a04e409183510386189c3ce85a707b201b414281251e66183c2b2817a8247189c65f406d857a006403681f504be2922036c3d9024601b400b818080db337431381f9003a194403683b521bd048e66e8013009201140f9812323ad04e655086270a961e7409485a707b206c41a784f10a06068c17d8a6b1645049636a86d904a62f4c0f740df85da2a8201bcaa1038224cc0308169000203ac19683b10c66029c013c09b0c322dda002c1b30165000e065836a800301840ea8a89033e2a84094800103522af40348003159600dc55d81c102ca0cb448d8619220a1cd42094003951207540cf800103522af40348125025203ac1c9816f02d2246c55d82f500060cb42ac85a5220a1cb4392813d1cee001410b8e0b004e2b1c06f86430c96394429e8ad081bf07546f682091559009e1d98f5e800718c455083d90386169c7998ac50d8e097c10e813880032b4c56680b301d62a8400081bb0c6a0cb430a80a680032b3405981d51512067c094812b01d60fa41c98acb0a661874053862d10720cb455d81750ab2009c21e8ea703aa067c14d86130b920c843d48ac70e2604cc87b83950002000c6ce40278b42187405381d5033e037c30985c9066e1ea456387131f4a009a06fc6850275) (ReplayFast.packedGroup 6 0x1ee2d392d6808f1394023407789ca033c07a810701ed017621a9061076d011e0a280f4807f15c405740358c3a064200fc035006e1c347cf8047003e00dc87680350aa209dc7e781330e1a06bc02e803e80d3262c400403f807e01a404b808b00aa03e2034d0df235607240e581430282262c0fb82871d710176023801f006e43b401a855104ee3f3c01f81330e1a01ec0418069131609ec00e809700ee132404e90eb00b902761aa823f02ce05e431282f680d3050c03482a3012f135c0a2407b81f20154000405d8c660514027c1070fb5011e01b8047006a3e7c3864047808e007c01a855104ee00dc7e7813306aa1c340d7804f006e154401a827702661bdc02e4069868a0154072404f89e243b486f8eb9131603840a180ff1be6072433d8b22808f00dc7e78551006a04cc278835504ee1c3419880f901de043428780550ece2a8402381f4807f004c05a827a803f00fc01b8fcf0aa200d4099835504ee1c3405980690022004c1a2807b014e007c04e8aa1047e1dfc3b38509019606d402780bd074e1a7c0c181b9012d027627880371f9e154401a813306aa06bc1878b22803f0044009801e80f70dcc03d833f003f007c0008145020e0e42034c0b3006e3f3c2a8803504ee041201fc0371f9e154401a813304ee1c3402a81a4806f1c3401a8551013a00dc077829d019e028c02a8043007e051419b80691c61028e05180f1076608fa078c037053a033c0778145014603bc14e84cb1826038e28487da812f03cc04b40a3806e0a7406782bf01de02742a880350e1a06bc023814503c62c8c05183371cd219e433d817481470cf473f80398baa29aa01bc09d0aa200d47a48449006e00e41d9801304fa00041be830f016500e604e80371e920c8c01c80a7081e010201bc0e1013a3d241918449007200442a8803504ee06bc0418037023a282c0fc810b01c60eb41a784cf06924934051848a81c702747a48449089e154438681af01c60e24535820a81c7304c2ea823f02e204646084037813a3d2404180e10892113c2a8803504ee1c340d7814501c600dc08d812501e2048a092c09d0aa206bc1c48a6b02472c8c11f411b82e2046425680f107123042078cc1302ba133a071c1450106038404e8f49089200e40538551006a09dc38681af07660eb428484cf01c605c425680cb0147193405140e3816616d43ed8b230c9a26e40c1939e807302740718f4900720c8a071c423045100e62a88035066e176c0598423013a004c01c828b01c6041c0a240e38bb602cc1458000807311242ed80b3082e027400980350aa200e413e8aa1061e0df201cc4490166108c0088551006a09dc0d780e10072010c01f8083028a122c0788075071229aa03ac48b099e09e436f80748073108c2a8803504ee06bc11f83ad0106051417f8a0b007209e4092409d806a154413b827b013a0cdc4e581a302364d0c0ea81a901c61754083814509e209fc01b8ab70249041e0838150823700d42a8827704f6027419b89cb076604da089c2eb03f902760d180350aa209dc13d898b035e0c8c97b811302360cf41d6835b06d2051404e81510fb5046e01a855104ee09ec19192f70226046c2ea81230262056a0aec64d14dd056e01a855104ee09ec0d1832325ee08fc0a8808f05420e0a0a8c10b0071048e191870d0aa206bc0b8835706be0464091408389ee020a091ca6b13da0964245411b806a154413b827b06464bdc38681af182612f41c4811b06be29ac1ab848a82370d040f9411386464aec2a8803504ee1c342ed826706e602cc32082cf1826044c38185b3097a29ac32981bd0d0a06d41b78174822b2c8c3ed411383020efc1c4852e821f0dd405340e9872e0062051ce1f0ac614ba043c57100a22bd40f3826115cd01a61738a6a803f0f0c07b401586662c0c5868087002a0ccc5818b0d143a286c548891b01262a8c0518107028900561d58b05002a03a4053872b03ae18645708b09161a2a4448d8123012601a42848b01154614dc1ec8165085a0e5418e4015960a043c0898153160e18740538b0d0c5a2c2400f8555160e14cc30e819d034215cc00a87a0803f2c1c30e80a7161a18b458485a10aaa054c299801f12f60f142f787b5160e06740d080158f2e4bbc3868014803f029c0ce8b070342007c54880931545044e0438b0c821f2c14583810f0c3a029c586862d161214cc30e819d034207841398736821f06741788aff152202cc04981b7154503a63198b0c814b05f400c40878a122b02041c4f1028901d6326939e80a7014c2438075108e021c00c810f0226020c16082f923b207f2041c0cf021e0454074808300a60314052847d09ee07ec71b811a8227021c00c808300a61224243847d08ee044c0c78a6c8227043c01587da821f023403a408780ea023402980c5021e096c7718086821f01d4029848708fa033c08a80e90106211c244847709ee00c453683e112ea38dc316823a818701d402980c3090e023408781130fb6189431983e4822700ac9a1837507c1043e3958082810f055c087825d02a1020e03a80530106046a03ac07501e2014c0528489090e11f423b80cf09ee00c453680870226041c13e41138166152c88f8eb8810f01d4059803101e2014c0628489090e11f423b84f70226041c21b83471dc6056c043815682b7006431980df0601)) (q (ReplayFast.packedGroup 6 0xa5c00c8144819300ac14e40a1802e4d6c2738eec813f074c0b1409d805600e402c4073819e032404e829c8047008c039801724cd01ce07a802300e6005c04f9099007a0e6c08382fc813f077c0ee84110142027c1288171153d041e04e814481eb008c00b80e3a45e005c2b5403789e213d4035402380e6075c011853f09ce005c0578a6b006e27d47c18105235e0eec1e382891e4612f434680e3047e027419c40e5803e0eea071c02b14d602ac01c83651396368a011c01701ea008c00b80b301c6304a039c02301ca041c00b812d05ba3e0c0c48094804701cc00b80a700e6008a083c017027e029a06dc017003e06a41de407383ae01ca054c04f00a501ce03980da813b042c0294073824a139c091806d002e06a401b8031077604148d78f83097a01d4039805f015208fc00e8239020e2c8c04e92ba81b7005c07a40a7821a029a00cc0db0031039607280a68347184488841a18c2206c2025c04b014d05660ac80a6833f184421640998c2202620cec34b003104b609680a6804f18440134005800a029a0cdc3a1014d066612d81cc81cf1844073419584ca029a033c0670031002e00580a68323006415d80a68103184404040238046029a0a3c147003105de12d8176831f1b14053418984b608620c2c647014d03b6076801883071844274418198a200620bfd371003105f6964801882f30c4400c416b814e17cc00c4165860600620afc25b05a9057612d829282b7397c00c415785a600620a8c2cd003104de3088eb882674e74053413185560062093c611264904964c680188247354400c411b9a9e006208ad1d9014d044e30891be81ff18448d540f3a1c60062078c2810031038e12d8c8c81ab1ad400c40cb8d66006205dc6b10031025e2e980a6812718cc05340878b2e029a041c6110c1d01d60f7801880e706b400c406d81aa0062035c61103f9019616c8018809f0b7c00c404985b60062022d1bb032100e653587d4802f00e400b806b003e0b9c02285090a060a2415380ef0bba025a022c06b00720cf400b8cfb05ce10544238045084613c40498bff0a0a012405985dd005a05c40b69343015603fc4dc8563132d012601c833d002e33ec0358415108e01145ff850501260b9c21184f1009204a40b8812b0156000c0dc85631eb501261d7806b003e139c0d483c0808b00f47aa9342802b0804136801500a24b1c0a788811c7a21ba010ca6b0671005e01c84f109ce01ac00f80450a12141400b80bb076e17742ea8021025209ec5358114804301ac00f8017017606a42ee8039076e008402285090a0a211c20a833d084613c4273804f0b3a01b402485250abe38bc79782c90402002411791ec809f01ac00f8017017617542ee8a6b1ada00640d480210072011428485050846029c4238415067a139c9bf8695001211940478087045a0bfa00bc039008a1424282841509e201ac00f801722ae3a542618389009e1514108803114d61a6491f881f1392116c32d92f71e9203c2027c0170166011401c85090846029c3a080ca802f00c400b8530809315742ce40178072211c20a80490026005c047803901c60112024c03909e20114070806b0ed60ed40a981a90baa177401885090a0a108c053833d003e02e48a8864914de02f458f89c914d60aa439f8831059a1f6c0cc81c300ca012430c8dce80932ccc04d8212808b00e4035801f05120a9c0778399131617742ea8aa1008a01247a48a6b1c6100e6027803900c201d400040398452013c13381450106014c084829101e60d641b18113012601ac027807304520514041805302120a44079835906c6122c05985dd0071044e0fe86db0ed6122a079c7db04ce044a04bc02b012d01ce035801f00e6049c153407580aa0e6a039c229009e099c273814501060384029810905220bac0dc807303fa1f6c1b0800280e70ebc03982eb064d01ce3ed835906c6024c03a404f80d6139c00f8073069e0e1c1e085dd009e03cc0a280cf053a014c015810b26860d2408d83270246049400c829502ad0496273806b003e01cc1a78387078217740798145019e0a74029810b009e00ac9a1834902360c9c92680130212175427989d10ac604c4092824502fe00ac137412380e6048a098c279012728dc0498a3a824b033c14e805305b60e1c273907c8247029c0ef816282370e1c370831f087238aa079c04f00d6139c00f8073069e0e1c1e080ef00564d0c1a4803d07ce03cc306832681e7013c077802b268600f45ff404f8002139c035801f00e60d3c1c383c1028a033c14e80530216013c19386d70dba486a027c145019e013c14e407380e601ac00f85db028a0a9a039c06b003e176c05d80311aa600641539157071212f42738ff700a6282c085807301be0bfa039c03119f64d0c095804301e501ae273806b0236048c14480f726b60f04039814505be014a091c06b0166139c091411b80d602cc273811b0247132c06980d5130634f208dc06b0512142409f406b80d60ecc21182670c6618c404a8237024e087c0169343028a004401e80db1bbd04362ed80f481b70b7c06d89e8820b12d426183ba81eb007c1de40f385963d22078ca6b0b0e27241a08feb0da62d22072d295018f4d6c00f40af89ce17542fc40ab8faa4d0a051c1450081027624a8144812f29ac1be405d8a920172045c0c70155) (ReplayFast.packedGroup 6 0x260ef8004800f005c2e3829f029a01c2002c005000e002401680588013001c0338009002200f402d82e5002200240338007007a016c00280c10142013401c800b26c1001e009800501821b1c00a80170142004c003800500ce033c0ec88771ea201f404a838110f1004e00b8007000a1dd4003800526c200143868007018202840ac801301921e2c75e9137049e0d44002817b06760064050800702b2004c064878b0ee2001403380cf1ea201f48f88672803305ec1a18019004621ba003c0170182028403380cf0442058c7c6878b0f1a1dc475e876d000e0d441278159048e0ea400f817b090e0cec7b1807d25c23d440ae804e800f005c002814f00a2028411084070096058c06086c700ce13dc01782d1002a001c11a80c50cd6007c4bd843509ca1264707913d22b604bc92a834907a202dc05a80fb00d1004e00b84070569001600280c100ce004c0108efd014e037c18080410216089c159815e8043005c00280130142101c20683fb0062237a009c0170142019c0108407081a0fec46f823d031d0016012802d00260094002810f00e6012408f9343008600f408a4049802e009400990eb000a043c226915b00a5004e0948067019e021c002810f004a13dc00f804900ee12dc9a180110026027a03bc0f70056014e7a49342809310d4272849922b63894055865d0cee0652012c005021e019c017801f00fe000403b80250092139489e810900a501de05080670182092412a8077001623e476380a680ef456c03b83a2809300140878067005e01fc00f808709ee05d401284350932456c03b865b0ad20bfc06f816a804b028403380c11dfa005c00588f911ce3ef40128192801738f40574005802e002c2448487000a012c4bd80870185002e00b8067009625ec002835109ee00bc02a805706d20d8c024800b0126014c05a81d30071024e1ee91410cd601cc049867f05d20d7411a824b1149002e332866b005e00740fb800b07ba1c1c0b6850a8017418c8ad8677001501262458e0f087602e41db4005802e012c4bd8351010e007c024800508f210ec21a83b71e7a05ea024c01f06a2021c0338487017e05ec02b8a0b03ca0424029811f061500160028097030d001600b8067009625ec043835102a613dc0958a6b09160d8c00580a701be001417f4039802e0ab406080a100ce08840b18235080e123c96589430092198c10d402f807200bc14f816281870d449ad80fd02f501fe00b80a10926103402580c10d8e019c03f822102c613ec3c5878d1d7a0b4411a80c30caa4de413a805304360ab47e940c3802e3a5c0b18221014201fc033909b0b26029a060c0c1074a0812060c0670266241c00b80a103b20e944748f8d0f2a1d741b3888300ce3bf445692fd014f04ac0c840a180ce012c05081331201028602580a1114e23fc71e80ac8143012c03380ad1dfa076443e409f8772120a03fc01709aa134c1184067802e012c0a283a500ce02b40e782050442134c2038f8d203e03043c6821b1d2e0e4c0a781630d4601fc2e3829f250d01fe03280eb0302032c0c24067802e0e94025814500ce219447181d300fe0fc420188ed0063007c018407f802e012c47f88e312020ae40e98041003e027c10680a111da01fc2308fe100ca229a050c0170296098c103804b072621f404388e309e6043c014831b005a23d49a1849922b619dc3ea409f80960a6c47f406780960284064878b014e0e940a28393013e019c0c680c28193005c72a81168187390c06188f300fe4a7c92382ad051a22b2061c7df0bd2030a033c017074a029c02581450726027c050804112f60d44127885f10d621a42698f8d0f161e3475e8e97226e215c12a80671f823912053c017009605140508041074a043c24990d90f161e3474b83b9031a0324053885e8193005c06480c309a623a2064c3930e92030c4418907129622b412a80670536164c06686a90e2a0ac48fc40c3872620d40608f2b01d601f408d81c910de22ac0a180f9015f4e4c45240a789a6012c0a283930142010408790d90f1a3a5c3c58ebd09260f141d287e10fc621ac4348853226e021c42b82550282019c14d859305661b3478481730cae1712050c017080e10341fd824f06a2237c0cd81d3003d027e43c88531c26220a04ec06502f102560b08f8080e7005c15b809480c70a7c017404d8932080a01cc299005d00c61a880628047080440d4021802e065c876818a803733ec02c834506ed0066026911902f5005e04f80190046005c00f801b081e0084003809b0609008600d80a1002e006400f83c700620ef42ee8105015e029a00dc0730142005c00c801f078e00c41de85dd235e137c08289f51e463e0c06d80af09e2008c1898121022229ac01c8021013a04644e5816700364aec0e281990339029e9a18013014e125405c40a7814213c401c409d802e006405080af09e2041404e83c6814301cc00c8017028a139c18380e4813f006400b80a680e7006400f80730032005c1de82dd108e01ac17580c3078d01ce00b807301c5006e00d801c8033027c9ad8023002e006414f800e8033028400b935b1f06006401e808f019e0324050801726b63e0c00c803d011e033c27b84e709ae10ec07a817706320f1a07ad35b002e013c02983c68033005c0eb935b1f06139c04f810307760f1c18083070056))) (q (q (ReplayFast.packedGroup 5 0xabc16b801b00c6007c007401b8faa04e4077400f802e001c7b382d7001a1a3c2708157052a00a2003c0170006003400288470046136c01e86910d1e1384284800700d60e7c01a800f006e006c06f80d5071a01b4267401b817a00fc0078295029e08140e7814701ae086a003c003086a456c0039378802f000c0068005017a138400b843522b64de400d8099000f0384003801e8037028400f836900c5005e006802701de003401388470d1e14240188033001a14240028023007a19fc348868f09c200ec01687b70036005c53c403b80ae015413d4031806a02f401f814f040a091c0e78255054a01a2013c8470d1e418c7a4808f004e14240188139047d00c67a480311b0200ce031801f022100c6019802b0221009e83188471e92023c27082430056024414a81568023024c0208010801b009c006802f81260042006c00d000600bc022854b02322fbc04d8b32805f000c0068027005e152c028811900962fd404d8b3a805f007c01781bf00620c9401ac16d19f500c61bd803102da00d2018c37b006200d604d830c80630d6403c4027801a000c2dd804300890036001800d0b76017c186809b06f5003600180271bd6055402d805900ce14fc2d685a90019009e013805b00b2019c29f85ad0b5200ec006c295014a03b411181f7001a05bc09a402780e2083c1088c6a803303c407482231bd9000e345867b0006024c34286890a8e014400f80950a8e00e402c92b31e0e1b8c27280b700e6034c070837d071e2a82001c685027e007c3428689004e1a2c89f8f73000600d402181008007031c34286890b6e009c001868b227e1b8c3a5832914e219240bd823d0032210405940279bce16dc2a786850d1219ec345804d247e009c02e8111005e00c40f44027800601bc0598003014e0f5401340a78b66029c0b48d6f003101be278926726061f6c059806f07b20ce202ec32b022100de4f88a20800b00dc0024017802e017201fc03f000900d601a8004814f001400b81a28143001400b81a0813f001400b819e813302640024027802e009c0024097802e039c0024081800a005c040409588ce0012049c01703060012043c52b0009020e49a800480ff11740024077a0160012039c005002e04da035c0171f9d01a6402800480cf005c093800480b7001400b811280b3005c07f800480a7435c0024051800a005c87e404d802e1a7a025c619000901260ee80048087187400240418b82001201ec5bf000900e600b87bd000900c630f8004805f18840024025880a0012011c4090009008620880048033020c0024015802e0882009c06b0009004614f80708017001400b84090442) (ReplayFast.packedGroup 4 0x140ad800780020812002c01509f201b40098005010e001a002c4f90026199c0024007817603ac09e8074800b05f404f4001802a00340008005023a073c8a587c502c6037c0414005802a003400580ad09a6004480f87d3048e073c971821a800300540068023000a08d400080ad00fe40cc0e7878b019e3af47d6815c800300542708005046a058c0008659000d001621a8017003602b427884950bce0004050800501f1006e00b80ef016a02dc006807f0022073c12380c501b2022200bc21b002e0054006815d0fae3a5c07780b5016e135c62a8233231e058a008c01509a60e14029400d82c60054006803d09b6004410d801b01ae073a00dc00d02fe211c00e401180ca00440758181013a03c406580dc801b01b40b1800d0436004400d400d801a211c00bc1cf0042058a006c145002a1b1c009806d009e058c00e800d011a03cc07580168043005426d803d01ad007600a8163015a01dc123400189c20cc407785c300020184068802b00aa007200dc0eb00ca059404b40158012005200bcdff02a1003e03d8ed5007100360498768800b0d240454003801200140568003002a00f4017800d003e456a006c00d000a004c00a803d005e008411a92cb0275001e248803d063605243548156800b005400680050cfe1a4400b80071ece)) (q (ReplayFast.packedGroup 2 0x24c00f801509f2002c000914104823f8c18d877b0026083c134400b802a02a427c80250016027c051400b815213e40a28015000a000405481ed09f201b40058093047a03ac7c6878b1c86055c042813100b2004c0c082ad00320934974807d001d002e00a84f900023e343c6857d0162110c0238240800b) (q (ReplayFast.packedGroup 1 0x2f40564001800a024c09d800509f20004005800d001e0204001834100920892001c51d000207c4009914106a2000c4f6400f800a024c00f400d800a) (ReplayFast.packedGroup 0 0x2400a800102c6000c35484db007a0a5436092330f9d00060008003800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30006 : (runProg 6 (evenMask 217) (s30006,get4 s30006 0) p30006).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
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
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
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
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h24 h26 h64 h70 h76 h78 h82 h87 h88 h90 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u18 := (R u82 Z883 82)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s30006 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4120 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u26 Z1311 26),Z5819,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2061,(R Z7106 u64 64),Z2061,Z2061⟩,(R u87 Z2823 87)⟩,⟨⟨(R u87 Z340 87),(R (R (R Z4950 u12 12) u76 76) u126 126),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1513,(R Z6700 u64 64),Z1513,Z1513⟩,⟨(R u107 Z2236 107),(R Z7322 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u124 Z3089 124)⟩,⟨⟨(R Z748 u16 16),(R (R Z5050 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1664,Z6841,Z1664,Z1664⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7530 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3319⟩,⟨⟨(R Z1068 u23 23),Z5499,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1889,(R Z6946 u70 70),Z1889,Z1889⟩,⟨Z2660,Z7757,Z2660,Z2660⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4364 u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1383,Z6006,Z1383,Z1383⟩,⟨Z2087,(R Z7178 u16 16),Z2087,Z2087⟩,(R u24 Z2859 24)⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R (R Z4994 u12 12) u76 76),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R Z1543 u14 14),(R Z6732 u16 16),(R Z1543 u14 14),(R Z1543 u14 14)⟩,⟨(R u45 Z2299 45),(R (R Z7352 u16 16) u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3105⟩,⟨⟨(R (R Z828 u72 72) u76 76),Z5253,(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨Z1756,(R Z6862 u64 64),Z1756,Z1756⟩,⟨(R u113 Z2509 113),Z7591,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3498⟩,⟨⟨(R u24 Z1110 24),Z5710,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z1962,(R Z6968 u70 70),Z1962,Z1962⟩,⟨(R u49 Z2682 49),(R Z7781 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4584 u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1409,Z6206,Z1409,Z1409⟩,⟨Z2176,Z7225,Z2176,Z2176⟩,(R Z2892 u88 88)⟩,⟨⟨(R u107 Z554 107),(R (R Z5012 u12 12) u76 76),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1591,(R Z6769 u16 16),Z1591,Z1591⟩,⟨(R u109 Z2321 109),(R (R Z7369 u16 16) u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u87 Z967 87),Z5287,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u107 Z1815 107),(R Z6891 u70 70),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2550 113),Z7623,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3570⟩,⟨⟨(R u87 Z1193 87),(R Z5745 u126 126),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z1994 u70 70),(R (R Z7000 u64 64) u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2749,(R Z7814 u64 64),Z2749,Z2749⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R (R Z4930 u12 12) u76 76),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1471,Z6442,Z1471,Z1471⟩,⟨(R u43 Z2216 43),Z7283,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2999⟩,⟨⟨(R u78 Z698 78),(R (R Z5030 u12 12) u76 76),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u87 Z1613 87),Z6808,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7389 u16 16),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3252⟩,⟨⟨(R u24 Z1007 24),(R Z5380 u126 126),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1869,(R Z6913 u70 70),Z1869,Z1869⟩,⟨(R u113 Z2605 113),Z7724,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3632⟩,⟨⟨(R u24 (R Z1223 u23 23) 24),Z5778,(R u24 (R Z1223 u23 23) 24),(R u24 (R Z1223 u23 23) 24)⟩,⟨Z2044,(R Z7022 u70 70),Z2044,Z2044⟩,⟨(R Z2782 u126 126),Z7844,(R Z2782 u126 126),(R Z2782 u126 126)⟩,(R (R Z4053 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4216,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u26 Z1319 26),Z5842,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u8 Z2065 8),Z7139,(R u8 Z2065 8),(R u8 Z2065 8)⟩,(R u87 Z2831 87)⟩,⟨⟨Z344,(R (R Z4956 u12 12) u76 76),Z344,Z344⟩,⟨Z1517,(R (R Z6715 u16 16) u70 70),Z1517,Z1517⟩,⟨(R u107 Z2240 107),(R Z7326 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u124 Z3093 124)⟩,⟨⟨Z756,Z5197,Z756,Z756⟩,⟨(R Z1673 u88 88),Z6845,(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨Z2481,(R Z7551 u64 64),Z2481,Z2481⟩,Z3328⟩,⟨⟨Z1076,Z5657,Z1076,Z1076⟩,⟨(R u109 Z1924 109),(R Z6954 u70 70),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2664,Z7761,Z2664,Z2664⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4512,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1390,(R (R Z6038 u16 16) u70 70),Z1390,Z1390⟩,⟨(R Z2097 u72 72),(R Z7182 u16 16),(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z2871⟩,⟨⟨(R u65 Z440 65),(R (R Z4998 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u78 Z1559 78),Z6742,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2308 45),(R Z7356 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u82 Z921 82),Z5264,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1771,Z6870,Z1771,Z1771⟩,⟨(R u113 Z2515 113),Z7597,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3517⟩,⟨⟨(R u82 Z1128 82),Z5716,(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨Z1967,(R Z6983 u70 70),Z1967,Z1967⟩,⟨(R u113 Z2712 113),Z7787,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4648,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1413,(R Z6244 u16 16),Z1413,Z1413⟩,⟨Z2196,Z7243,Z2196,Z2196⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z559 u76 76),(R (R Z5016 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1601,(R Z6773 u16 16),Z1601,Z1601⟩,⟨(R u109 Z2325 109),(R Z7375 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3232 u64 64)⟩,⟨⟨Z971,Z5303,Z971,Z971⟩,⟨(R u107 Z1828 107),(R Z6897 u70 70),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2554 113),Z7688,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3589⟩,⟨⟨(R (R u87 Z1197 87) u88 88),Z5756,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2018,(R Z7004 u70 70),Z2018,Z2018⟩,⟨Z2756,(R Z7826 u64 64),Z2756,Z2756⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z4935 u12 12) u76 76) u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1493,Z6554,Z1493,Z1493⟩,⟨(R u43 Z2223 43),Z7288,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R u78 Z710 78),(R (R Z5035 u12 12) u76 76),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1617,Z6814,Z1617,Z1617⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7393 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3261⟩,⟨⟨(R u82 Z1019 82),Z5407,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1876,(R (R Z6919 u16 16) u70 70),Z1876,Z1876⟩,⟨(R u113 Z2616 113),(R Z7729 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3652⟩,⟨⟨(R u26 Z1261 26),Z5785,(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2049,(R Z7027 u70 70),Z2049,Z2049⟩,⟨Z2787,(R Z7850 u64 64),Z2787,Z2787⟩,(R (R Z4064 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4252,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u26 Z1330 26),(R Z5864 u126 126),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u8 Z2069 8),Z7159,(R u8 Z2069 8),(R u8 Z2069 8)⟩,Z2840⟩,⟨⟨(R u8 Z354 8),(R (R Z4960 u12 12) u76 76),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1523,(R Z6721 u70 70),Z1523,Z1523⟩,⟨(R u43 Z2244 43),(R (R Z7331 u16 16) u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u124 Z3097 124)⟩,⟨⟨Z772,Z5204,Z772,Z772⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6849,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2485,(R Z7563 u64 64),Z2485,Z2485⟩,Z3375⟩,⟨⟨(R u87 Z1083 87),Z5671,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u109 Z1936 109),(R Z6960 u70 70),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u124 Z2669 124),(R Z7765 u64 64),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3762⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4536,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1394,(R Z6064 u70 70),Z1394,Z1394⟩,⟨(R Z2101 u72 72),(R Z7186 u16 16),(R Z2101 u72 72),(R Z2101 u72 72)⟩,Z2878⟩,⟨⟨Z459,(R (R Z5003 u12 12) u76 76),Z459,Z459⟩,⟨Z1575,Z6757,Z1575,Z1575⟩,⟨(R u45 Z2312 45),(R Z7360 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u109 Z3147 109)⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u90 90),Z5269,(R (R u82 (R Z931 u81 81) 82) u90 90),(R (R u82 (R Z931 u81 81) 82) u90 90)⟩,⟨Z1776,Z6874,Z1776,Z1776⟩,⟨Z2522,Z7601,Z2522,Z2522⟩,Z3525⟩,⟨⟨(R u87 Z1185 87),Z5727,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1975,(R Z6990 u70 70),Z1975,Z1975⟩,⟨(R u113 Z2719 113),Z7792,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4732 u126 126),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1444,(R Z6278 u16 16),Z1444,Z1444⟩,⟨Z2202,Z7253,Z2202,Z2202⟩,(R u113 Z2937 113)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z5021 u12 12) u76 76),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1605,(R Z6777 u16 16),Z1605,Z1605⟩,⟨(R u45 Z2330 45),(R Z7381 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3237⟩,⟨⟨(R Z986 u81 81),Z5319,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1849,(R Z6903 u70 70),Z1849,Z1849⟩,⟨(R u113 (R u82 Z2558 82) 113),(R Z7696 u64 64),(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩,Z3609⟩,⟨⟨(R u24 (R u8 Z1213 8) 24),Z5764,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2023,(R (R Z7008 u64 64) u70 70),Z2023,Z2023⟩,⟨Z2763,Z7833,Z2763,Z2763⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4941 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1499,(R Z6600 u64 64),Z1499,Z1499⟩,⟨(R u107 Z2227 107),(R Z7309 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u78 (R Z719 u70 70) 78),(R (R (R Z5040 u12 12) u76 76) u126 126),(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨(R u24 Z1627 24),Z6832,(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7490,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u124 Z3296 124)⟩,⟨⟨(R u82 Z1031 82),Z5450,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1880,(R (R Z6924 u16 16) u70 70),Z1880,Z1880⟩,⟨Z2647,Z7737,Z2647,Z2647⟩,Z3680⟩,⟨⟨Z1299,Z5792,Z1299,Z1299⟩,⟨(R u8 Z2053 8),(R Z7032 u70 70),(R u8 Z2053 8),(R u8 Z2053 8)⟩,Z2815,(R (R Z4084 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4340,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1361,Z5988,Z1361,Z1361⟩,⟨Z2080,(R Z7169 u64 64),Z2080,Z2080⟩,(R u24 Z2847 24)⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R (R Z4965 u12 12) u76 76),(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u26 Z1530 26),(R Z6726 u70 70),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7346 u16 16),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R u124 Z3101 124)⟩,⟨⟨Z776,Z5247,Z776,Z776⟩,⟨Z1731,Z6853,Z1731,Z1731⟩,⟨(R u49 Z2505 49),Z7584,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3463⟩,⟨⟨(R u24 Z1098 24),(R Z5696 u126 126),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1950,(R Z6964 u70 70),Z1950,Z1950⟩,⟨Z2673,(R Z7775 u64 64),Z2673,Z2673⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4560,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1399,(R (R Z6100 u64 64) u70 70),Z1399,Z1399⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7218,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2888 u88 88)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5007 u12 12) u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1582,(R Z6763 u64 64),Z1582,Z1582⟩,⟨(R u109 Z2316 109),(R Z7364 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3176⟩,⟨⟨(R Z957 u23 23),Z5276,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1782,Z6881,Z1782,Z1782⟩,⟨(R u49 Z2527 49),(R Z7611 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3551⟩,⟨⟨(R u87 Z1189 87),Z5734,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1990,(R Z6995 u70 70),Z1990,Z1990⟩,⟨Z2731,Z7803,Z2731,Z2731⟩,Z3825⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z4926 u12 12) u76 76),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R (R Z1460 u76 76) u90 90),Z6406,(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨Z2206,Z7268,Z2206,Z2206⟩,(R u26 Z2965 26)⟩,⟨⟨(R u109 Z659 109),(R (R Z5025 u12 12) u76 76),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u87 Z1609 87),Z6800,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2335 45),(R Z7385 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3242⟩,⟨⟨(R u24 Z996 24),Z5374,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1859,(R Z6908 u70 70),Z1859,Z1859⟩,⟨(R u49 Z2588 49),Z7714,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3615⟩,⟨⟨(R u24 (R u8 Z1218 8) 24),Z5770,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2032,(R Z7018 u70 70),Z2032,Z2032⟩,⟨Z2773,(R Z7839 u64 64),Z2773,Z2773⟩,Z3883⟩⟩,⟨⟨⟨(R u8 Z263 8),(R (R Z4945 u12 12) u76 76),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1506,Z6658,Z1506,Z1506⟩,⟨(R u107 Z2232 107),(R Z7314 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u124 Z3080 124)⟩,⟨⟨(R u78 (R Z723 u70 70) 78),(R (R (R Z5045 u12 12) u76 76) u126 126),(R u78 (R Z723 u70 70) 78),(R u78 (R Z723 u70 70) 78)⟩,⟨Z1652,Z6836,Z1652,Z1652⟩,⟨Z2435,Z7522,Z2435,Z2435⟩,(R u124 Z3308 124)⟩,⟨⟨(R Z1063 u23 23),Z5481,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1885,(R (R Z6928 u16 16) u70 70),Z1885,Z1885⟩,⟨(R Z2652 u60 60),Z7750,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3707⟩,⟨⟨(R (R Z1305 u81 81) u90 90),Z5806,(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z2057,Z7049,Z2057,Z2057⟩,Z2819,(R (R Z4100 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4196,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u26 Z1313 26),Z5828,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u8 Z2062 8),Z7124,(R u8 Z2062 8),(R u8 Z2062 8)⟩,Z2827⟩,⟨⟨Z341,(R (R Z4951 u12 12) u76 76),Z341,Z341⟩,⟨Z1514,(R Z6708 u64 64),Z1514,Z1514⟩,⟨(R u107 Z2237 107),(R Z7323 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u124 Z3090 124)⟩,⟨⟨(R Z749 u16 16),(R (R (R Z5052 u12 12) u76 76) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1667,Z6842,Z1667,Z1667⟩,⟨Z2478,Z7534,Z2478,Z2478⟩,Z3320⟩,⟨⟨(R u87 Z1070 87),Z5505,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1890,(R Z6948 u70 70),Z1890,Z1890⟩,⟨Z2661,(R Z7758 u64 64),Z2661,Z2661⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4368,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1387,Z6008,Z1387,Z1387⟩,⟨Z2089,(R Z7179 u16 16),Z2089,Z2089⟩,Z2867⟩,⟨⟨(R u1 Z414 1),(R (R Z4995 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1547,Z6738,Z1547,Z1547⟩,⟨(R u45 Z2300 45),(R Z7353 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5257,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1768,Z6863,Z1768,Z1768⟩,⟨(R u113 Z2511 113),Z7593,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3500⟩,⟨⟨(R u24 Z1111 24),Z5711,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1964,(R Z6969 u70 70),Z1964,Z1964⟩,⟨(R u49 Z2688 49),Z7782,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4588,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1410,Z6208,Z1410,Z1410⟩,⟨Z2177,(R Z7226 u64 64),Z2177,Z2177⟩,Z2893⟩,⟨⟨(R u107 Z556 107),(R (R Z5013 u12 12) u76 76),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1594 u23 23),(R Z6770 u16 16),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2322 109),(R Z7371 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3183⟩,⟨⟨(R u87 Z968 87),Z5288,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u107 Z1818 107),(R Z6892 u70 70),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2551 113),Z7628,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3572⟩,⟨⟨(R u87 Z1194 87),Z5746,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R Z1995 u70 70),(R Z7001 u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2750,(R Z7816 u64 64),Z2750,Z2750⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R (R Z4931 u12 12) u76 76),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1477,(R Z6448 u64 64),Z1477,Z1477⟩,⟨(R u43 Z2218 43),Z7284,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u78 Z700 78),(R (R Z5031 u12 12) u76 76),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1614,Z6809,Z1614,Z1614⟩,⟨(R u109 Z2360 109),(R Z7390 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3255⟩,⟨⟨(R u24 Z1008 24),Z5381,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1870,(R Z6915 u70 70),Z1870,Z1870⟩,⟨(R u113 Z2612 113),(R Z7726 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3633⟩,⟨⟨Z1254,Z5779,Z1254,Z1254⟩,⟨Z2046,(R Z7023 u70 70),Z2046,Z2046⟩,⟨(R Z2784 u126 126),(R Z7845 u64 64),(R Z2784 u126 126),(R Z2784 u126 126)⟩,(R (R Z4055 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4224,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u26 Z1320 26),Z5843,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2066,Z7141,Z2066,Z2066⟩,(R u87 Z2832 87)⟩,⟨⟨(R u87 Z345 87),(R (R Z4957 u12 12) u76 76),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1518,(R Z6717 u70 70),Z1518,Z1518⟩,⟨(R u107 Z2241 107),(R Z7327 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u124 Z3094 124)⟩,⟨⟨Z758,Z5198,Z758,Z758⟩,⟨(R Z1675 u88 88),Z6846,(R Z1675 u88 88),(R Z1675 u88 88)⟩,⟨Z2482,(R Z7556 u64 64),Z2482,Z2482⟩,Z3357⟩,⟨⟨Z1077,Z5658,Z1077,Z1077⟩,⟨(R u109 Z1925 109),(R Z6955 u70 70),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u124 Z2665 124),(R Z7762 u64 64),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4516,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1391,(R Z6050 u70 70),Z1391,Z1391⟩,⟨(R Z2098 u72 72),(R Z7183 u16 16),(R Z2098 u72 72),(R Z2098 u72 72)⟩,Z2872⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5000 u12 12) u76 76) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z6747 u64 64),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u45 Z2309 45),(R Z7357 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u82 Z922 82),(R Z5266 u126 126),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1772,Z6871,Z1772,Z1772⟩,⟨(R u113 Z2516 113),Z7598,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3519⟩,⟨⟨Z1130,Z5719,Z1130,Z1130⟩,⟨Z1969,(R Z6985 u70 70),Z1969,Z1969⟩,⟨(R u113 Z2713 113),Z7788,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4696,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1414 26),(R Z6258 u16 16),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2197,Z7244,Z2197,Z2197⟩,(R u113 Z2928 113)⟩,⟨⟨Z618,(R (R Z5017 u12 12) u76 76),Z618,Z618⟩,⟨Z1602,(R Z6774 u16 16),Z1602,Z1602⟩,⟨(R u109 Z2326 109),(R (R Z7376 u16 16) u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u87 Z979 87),(R Z5305 u126 126),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u107 Z1830 107),(R Z6899 u70 70),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 (R u82 Z2555 82) 113),Z7690,(R u113 (R u82 Z2555 82) 113),(R u113 (R u82 Z2555 82) 113)⟩,Z3591⟩,⟨⟨(R (R u87 Z1198 87) u88 88),Z5757,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2020,(R Z7005 u70 70),Z2020,Z2020⟩,⟨Z2757,Z7828,Z2757,Z2757⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4936 u12 12) u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1494,Z6556,Z1494,Z1494⟩,⟨(R u43 Z2224 43),(R Z7289 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨(R u78 Z713 78),(R (R Z5036 u12 12) u76 76),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R u87 Z1618 87),Z6816,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7394 u16 16) u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3262⟩,⟨⟨Z1023,Z5411,Z1023,Z1023⟩,⟨Z1877,(R (R Z6921 u16 16) u70 70),Z1877,Z1877⟩,⟨(R u113 Z2617 113),(R Z7731 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3656⟩,⟨⟨Z1280,(R Z5788 u126 126),Z1280,Z1280⟩,⟨Z2050,(R Z7028 u70 70),Z2050,Z2050⟩,⟨Z2795,(R Z7851 u64 64),Z2795,Z2795⟩,(R (R Z4076 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4324,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 (R Z1331 u18 18) 26),Z5865,(R u26 (R Z1331 u18 18) 26),(R u26 (R Z1331 u18 18) 26)⟩,⟨Z2076,Z7160,Z2076,Z2076⟩,Z2841⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R (R Z4961 u12 12) u76 76),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u26 Z1524 26),(R Z6722 u70 70),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u43 Z2247 43),(R Z7343 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u124 Z3098 124)⟩,⟨⟨Z773,(R Z5206 u126 126),Z773,Z773⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6850,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2490 49),(R Z7566 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3378⟩,⟨⟨(R Z1093 u81 81),(R Z5678 u126 126),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1939,(R Z6961 u70 70),Z1939,Z1939⟩,⟨Z2670,(R Z7768 u64 64),Z2670,Z2670⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4540,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1395,(R Z6066 u70 70),Z1395,Z1395⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7214 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2880⟩,⟨⟨(R u26 Z479 26),(R (R Z5004 u12 12) u76 76),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1576,Z6758,Z1576,Z1576⟩,⟨(R u109 Z2313 109),(R (R Z7361 u16 16) u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u82 (R Z932 u81 81) 82),Z5271,(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨Z1778,(R Z6877 u64 64),Z1778,Z1778⟩,⟨(R u49 Z2523 49),Z7602,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3545⟩,⟨⟨(R u87 Z1186 87),(R Z5730 u126 126),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1981,(R (R Z6991 u64 64) u70 70),Z1981,Z1981⟩,⟨(R u113 Z2720 113),(R Z7793 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3818⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4921 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u124 Z1446 124),(R Z6286 u16 16),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2203,(R Z7256 u64 64),Z2203,Z2203⟩,Z2942⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z5022 u12 12) u76 76),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u87 Z1606 87),(R (R Z6778 u16 16) u64 64),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2331 45),(R (R Z7382 u16 16) u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3238⟩,⟨⟨Z989,Z5363,Z989,Z989⟩,⟨Z1850,(R Z6904 u70 70),Z1850,Z1850⟩,⟨Z2575,Z7701,Z2575,Z2575⟩,Z3610⟩,⟨⟨(R u24 (R u8 Z1215 8) 24),(R Z5766 u126 126),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2025,(R Z7012 u70 70),Z2025,Z2025⟩,⟨Z2764,Z7834,Z2764,Z2764⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4942 u12 12) u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1500,Z6630,Z1500,Z1500⟩,⟨(R u107 Z2228 107),(R Z7310 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u78 Z720 78),(R (R Z5041 u12 12) u76 76),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R u24 Z1630 24),Z6833,(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7497,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u124 Z3297 124)⟩,⟨⟨Z1035,Z5473,Z1035,Z1035⟩,⟨Z1881,(R (R Z6925 u16 16) u70 70),Z1881,Z1881⟩,⟨(R Z2649 u60 60),(R Z7740 u64 64),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3682⟩,⟨⟨(R (R Z1301 u81 81) u90 90),Z5797,(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z2054,(R (R Z7033 u64 64) u70 70),Z2054,Z2054⟩,Z2816,(R (R Z4088 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4344,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1362,Z5990,Z1362,Z1362⟩,⟨Z2081,(R Z7174 u16 16),Z2081,Z2081⟩,(R u24 Z2850 24)⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R (R Z4991 u12 12) u76 76),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u26 Z1532 26),(R Z6727 u70 70),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u107 Z2273 107),(R Z7348 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u124 Z3102 124)⟩,⟨⟨(R u78 Z806 78),Z5248,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1742,(R Z6855 u64 64),Z1742,Z1742⟩,⟨(R u113 Z2506 113),Z7586,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3464⟩,⟨⟨(R u24 Z1099 24),Z5701,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1955,(R Z6965 u70 70),Z1955,Z1955⟩,⟨(R u124 Z2674 124),Z7776,(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4567,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1400,(R Z6166 u64 64),Z1400,Z1400⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7220,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z2889 u88 88)⟩,⟨⟨Z512,(R (R Z5008 u12 12) u76 76),Z512,Z512⟩,⟨Z1584,(R Z6765 u16 16),Z1584,Z1584⟩,⟨(R u109 Z2317 109),(R Z7365 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z958 u23 23),Z5278,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1784,(R Z6882 u64 64),Z1784,Z1784⟩,⟨(R u49 Z2528 49),Z7614,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3557⟩,⟨⟨(R u87 Z1190 87),(R Z5736 u126 126),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z1991 u70 70),(R Z6996 u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2734,Z7804,Z2734,Z2734⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4927 u12 12) u76 76),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1466,Z6422,Z1466,Z1466⟩,⟨(R u43 Z2212 43),Z7274,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u124 Z2975 124)⟩,⟨⟨(R u109 Z660 109),(R (R (R Z5027 u12 12) u76 76) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1610,Z6801,Z1610,Z1610⟩,⟨(R u45 Z2337 45),(R Z7386 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3244⟩,⟨⟨Z998,Z5376,Z998,Z998⟩,⟨Z1864,(R Z6909 u70 70),Z1864,Z1864⟩,⟨(R u113 Z2602 113),Z7721,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3618⟩,⟨⟨(R u24 Z1219 24),(R Z5772 u126 126),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2038,(R Z7019 u70 70),Z2038,Z2038⟩,⟨Z2776,(R Z7841 u64 64),Z2776,Z2776⟩,Z3884⟩⟩,⟨⟨⟨(R Z272 u14 14),(R (R Z4946 u12 12) u76 76),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1507,(R Z6688 u64 64),Z1507,Z1507⟩,⟨(R u107 Z2233 107),(R Z7318 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u124 Z3082 124)⟩,⟨⟨Z724,(R (R Z5046 u12 12) u76 76),Z724,Z724⟩,⟨Z1655,(R Z6838 u64 64),Z1655,Z1655⟩,⟨(R Z2457 u16 16),Z7526,(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R u124 Z3309 124)⟩,⟨⟨(R Z1064 u23 23),Z5483,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1886,(R (R Z6929 u16 16) u70 70),Z1886,Z1886⟩,⟨(R Z2653 u60 60),Z7752,(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3708⟩,⟨⟨(R Z1306 u81 81),Z5807,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u8 Z2058 8),(R Z7059 u16 16),(R u8 Z2058 8),(R u8 Z2058 8)⟩,(R u87 Z2820 87),(R (R Z4104 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4208,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u26 Z1314 26),(R Z5830 u126 126),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2063,(R Z7127 u64 64),Z2063,Z2063⟩,(R u87 Z2828 87)⟩,⟨⟨(R u87 Z342 87),(R (R Z4954 u12 12) u76 76),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1515,(R Z6713 u70 70),Z1515,Z1515⟩,⟨(R u107 Z2238 107),(R Z7324 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u124 Z3091 124)⟩,⟨⟨Z750,(R (R Z5053 u12 12) u76 76),Z750,Z750⟩,⟨Z1670,Z6843,Z1670,Z1670⟩,⟨Z2479,Z7535,Z2479,Z2479⟩,Z3322⟩,⟨⟨(R u87 Z1071 87),Z5653,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u45 Z1892 45),(R Z6950 u70 70),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2662 124),Z7759,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4472,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1388,(R Z6028 u64 64),Z1388,Z1388⟩,⟨Z2092,(R Z7180 u16 16),Z2092,Z2092⟩,Z2868⟩,⟨⟨(R u65 Z434 65),(R (R Z4996 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u78 Z1548 78),Z6739,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2301 45),(R Z7354 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u45 Z3111 45)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5258,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1769,(R Z6868 u64 64),Z1769,Z1769⟩,⟨(R u113 Z2512 113),Z7595,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3501⟩,⟨⟨Z1115,Z5713,Z1115,Z1115⟩,⟨Z1965,(R (R Z6970 u64 64) u70 70),Z1965,Z1965⟩,⟨(R u49 Z2694 49),Z7783,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4636,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1411,Z6216,Z1411,Z1411⟩,⟨Z2178,Z7241,Z2178,Z2178⟩,(R u49 Z2902 49)⟩,⟨⟨(R u107 Z557 107),(R (R Z5014 u12 12) u76 76),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1599,(R Z6771 u16 16),Z1599,Z1599⟩,⟨(R u109 Z2323 109),(R Z7372 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u87 Z969 87),Z5293,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u107 Z1819 107),(R Z6893 u70 70),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 (R u82 Z2552 82) 113),(R Z7629 u64 64),(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩,Z3574⟩,⟨⟨(R (R u87 Z1195 87) u88 88),Z5749,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z1996,(R Z7002 u70 70),Z1996,Z1996⟩,⟨Z2751,(R Z7822 u64 64),Z2751,Z2751⟩,Z3873⟩⟩,⟨⟨⟨Z194,(R (R Z4932 u12 12) u76 76),Z194,Z194⟩,⟨Z1489,Z6506,Z1489,Z1489⟩,⟨(R u43 Z2221 43),(R Z7286 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨(R u78 Z703 78),(R (R Z5032 u12 12) u76 76),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u87 Z1615 87),Z6812,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z7391 u16 16) u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3258⟩,⟨⟨(R u82 Z1017 82),Z5391,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1873,(R (R Z6916 u64 64) u70 70),Z1873,Z1873⟩,⟨(R u113 Z2613 113),Z7727,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3635⟩,⟨⟨(R u26 Z1255 26),(R Z5781 u126 126),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2047,(R Z7025 u70 70),Z2047,Z2047⟩,⟨(R Z2785 u126 126),(R Z7847 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩,(R (R Z4056 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4240,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 Z1323 26),Z5859,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u8 Z2067 8),(R Z7144 u64 64),(R u8 Z2067 8),(R u8 Z2067 8)⟩,(R u87 Z2833 87)⟩,⟨⟨(R u87 Z346 87),(R (R Z4958 u12 12) u76 76),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1519,(R Z6718 u70 70),Z1519,Z1519⟩,⟨Z2242,(R Z7328 u16 16),Z2242,Z2242⟩,(R u124 Z3095 124)⟩,⟨⟨Z761,Z5202,Z761,Z761⟩,⟨(R Z1676 u88 88),(R Z6847 u64 64),(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨Z2483,(R Z7560 u64 64),Z2483,Z2483⟩,Z3372⟩,⟨⟨Z1078,Z5662,Z1078,Z1078⟩,⟨(R u109 Z1930 109),(R Z6957 u70 70),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2666,Z7763,Z2666,Z2666⟩,Z3759⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4520,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1392,(R Z6058 u70 70),Z1392,Z1392⟩,⟨(R Z2099 u72 72),(R Z7184 u16 16),(R Z2099 u72 72),(R Z2099 u72 72)⟩,Z2874⟩,⟨⟨(R u65 Z449 65),(R (R Z5001 u12 12) u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1572,(R Z6748 u16 16),Z1572,Z1572⟩,⟨(R u45 Z2310 45),(R Z7358 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u82 Z925 82),Z5267,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1774,Z6872,Z1774,Z1774⟩,⟨(R u113 Z2518 113),Z7599,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3521⟩,⟨⟨(R u82 Z1139 82),Z5721,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1970,(R Z6987 u70 70),Z1970,Z1970⟩,⟨(R u113 Z2714 113),(R Z7790 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4716 u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1415 26),(R Z6260 u16 16),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨Z2200,(R Z7247 u64 64),Z2200,Z2200⟩,(R u113 Z2930 113)⟩,⟨⟨(R u45 Z634 45),(R (R (R Z5019 u12 12) u76 76) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u87 Z1603 87),(R Z6775 u16 16),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2327 109),(R Z7378 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u87 Z980 87),Z5306,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1833,(R (R Z6900 u64 64) u70 70),Z1833,Z1833⟩,⟨(R u113 Z2556 113),Z7691,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3595⟩,⟨⟨(R (R u87 Z1199 87) u88 88),(R Z5759 u126 126),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2021,(R Z7006 u70 70),Z2021,Z2021⟩,⟨Z2759,(R Z7829 u64 64),Z2759,Z2759⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z4937 u12 12) u76 76),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1497,(R Z6597 u64 64),Z1497,Z1497⟩,⟨(R u43 Z2225 43),(R Z7292 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u78 Z716 78),(R (R Z5037 u12 12) u76 76),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1621,(R Z6817 u64 64),Z1621,Z1621⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7395 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3263⟩,⟨⟨(R u82 Z1029 82),Z5443,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1878,(R (R Z6922 u16 16) u70 70),Z1878,Z1878⟩,⟨Z2626,Z7733,Z2626,Z2626⟩,Z3672⟩,⟨⟨Z1292,Z5789,Z1292,Z1292⟩,⟨Z2051,(R Z7029 u70 70),Z2051,Z2051⟩,(R Z2809 u23 23),(R (R Z4077 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4336,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 (R Z1333 u18 18) 26),Z5964,(R u26 (R Z1333 u18 18) 26),(R u26 (R Z1333 u18 18) 26)⟩,⟨Z2077,(R Z7162 u64 64),Z2077,Z2077⟩,(R u24 Z2844 24)⟩,⟨⟨(R u8 Z357 8),(R (R Z4962 u12 12) u76 76),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u26 Z1526 26),(R Z6723 u70 70),(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u107 Z2269 107),(R Z7344 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u124 Z3099 124)⟩,⟨⟨Z774,Z5207,Z774,Z774⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6851,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2491 49),Z7578,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3460⟩,⟨⟨Z1095,(R Z5685 u126 126),Z1095,Z1095⟩,⟨Z1943,(R Z6962 u70 70),Z1943,Z1943⟩,⟨(R u124 Z2671 124),Z7770,(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3764⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4548 u126 126),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1397,(R Z6094 u70 70),Z1397,Z1397⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7216,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2883⟩,⟨⟨(R u78 Z492 78),(R (R Z5005 u12 12) u76 76),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1578,Z6760,Z1578,Z1578⟩,⟨(R u109 Z2314 109),(R Z7362 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R (R u82 (R Z933 u81 81) 82) u90 90),Z5273,(R (R u82 (R Z933 u81 81) 82) u90 90),(R (R u82 (R Z933 u81 81) 82) u90 90)⟩,⟨Z1780,Z6879,Z1780,Z1780⟩,⟨(R u49 Z2524 49),Z7603,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3546⟩,⟨⟨(R u87 Z1187 87),Z5731,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1983,(R Z6992 u70 70),Z1983,Z1983⟩,⟨(R u113 Z2725 113),(R Z7795 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3820⟩⟩,⟨⟨⟨Z177,(R (R Z4922 u12 12) u76 76),Z177,Z177⟩,⟨(R u124 Z1448 124),(R (R Z6289 u16 16) u64 64),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2204,Z7261,Z2204,Z2204⟩,Z2946⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z5023 u12 12) u76 76),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u87 Z1607 87),Z6796,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2332 45),(R Z7383 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3239⟩,⟨⟨(R u24 Z994 24),Z5367,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1853,(R Z6906 u70 70),Z1853,Z1853⟩,⟨(R u49 Z2576 49),(R Z7704 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3613⟩,⟨⟨(R u24 Z1216 24),Z5767,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2028,(R (R Z7015 u64 64) u70 70),Z2028,Z2028⟩,⟨Z2770,(R Z7836 u64 64),Z2770,Z2770⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4943 u12 12) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1501,Z6646,Z1501,Z1501⟩,⟨(R u107 Z2229 107),(R Z7312 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u78 (R Z721 u70 70) 78),(R (R Z5042 u12 12) u76 76),(R u78 (R Z721 u70 70) 78),(R u78 (R Z721 u70 70) 78)⟩,⟨(R u24 Z1636 24),Z6834,(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7500 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3298⟩,⟨⟨(R Z1040 u88 88),Z5474,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1882,(R (R Z6926 u16 16) u70 70),Z1882,Z1882⟩,⟨(R Z2650 u60 60),Z7742,(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3684⟩,⟨⟨(R (R Z1302 u81 81) u90 90),Z5798,(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z2055,(R (R Z7035 u64 64) u70 70),Z2055,Z2055⟩,(R u87 Z2817 87),(R (R Z4092 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4352,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1365,Z5992,Z1365,Z1365⟩,⟨Z2083,(R Z7175 u16 16),Z2083,Z2083⟩,(R u24 Z2853 24)⟩,⟨⟨(R u8 Z366 8),(R (R Z4992 u12 12) u76 76),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1534,(R Z6729 u70 70),Z1534,Z1534⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z7349 u16 16),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,(R u124 Z3103 124)⟩,⟨⟨(R u78 Z807 78),Z5249,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1754,Z6857,Z1754,Z1754⟩,⟨(R u113 Z2507 113),(R Z7587 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3465⟩,⟨⟨Z1105,Z5708,Z1105,Z1105⟩,⟨Z1956,(R Z6966 u70 70),Z1956,Z1956⟩,⟨Z2677,Z7777,Z2677,Z2677⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4572,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1407,(R Z6170 u16 16),Z1407,Z1407⟩,⟨Z2155,Z7222,Z2155,Z2155⟩,(R Z2890 u88 88)⟩,⟨⟨(R u43 Z531 43),(R (R (R Z5010 u12 12) u76 76) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1585,(R Z6766 u16 16),Z1585,Z1585⟩,⟨(R u109 Z2319 109),(R Z7366 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z959 u23 23),Z5280,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u43 Z1789 43),(R Z6883 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2530 49),(R Z7617 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3563⟩,⟨⟨(R u87 Z1191 87),(R Z5741 u126 126),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R Z1992 u70 70),(R Z6997 u70 70),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2745,(R Z7807 u64 64),Z2745,Z2745⟩,Z3854⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4928 u12 12) u76 76),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1467,Z6430,Z1467,Z1467⟩,⟨(R u43 Z2213 43),Z7281,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u124 Z2986 124)⟩,⟨⟨(R u109 Z663 109),(R (R Z5028 u12 12) u76 76),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1611,(R Z6805 u64 64),Z1611,Z1611⟩,⟨(R u109 Z2356 109),(R (R Z7387 u16 16) u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3246⟩,⟨⟨Z999,Z5377,Z999,Z999⟩,⟨Z1866,(R Z6910 u70 70),Z1866,Z1866⟩,⟨(R u113 Z2603 113),(R Z7722 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3619⟩,⟨⟨(R u24 (R u8 Z1220 8) 24),Z5775,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z2041,(R Z7020 u70 70),Z2041,Z2041⟩,⟨Z2779,(R Z7842 u64 64),Z2779,Z2779⟩,Z3885⟩⟩,⟨⟨⟨Z300,(R (R Z4947 u12 12) u76 76),Z300,Z300⟩,⟨Z1509,Z6694,Z1509,Z1509⟩,⟨(R u107 Z2234 107),(R (R Z7319 u16 16) u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u124 Z3083 124)⟩,⟨⟨(R Z746 u16 16),(R (R Z5047 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1661,Z6839,Z1661,Z1661⟩,⟨(R (R Z2458 u16 16) u64 64),Z7527,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3314 u126 126)⟩,⟨⟨(R Z1065 u23 23),Z5484,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1887,(R (R Z6930 u16 16) u70 70),Z1887,Z1887⟩,⟨(R Z2654 u60 60),(R Z7753 u64 64),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3710⟩,⟨⟨(R u26 Z1308 26),Z5813,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u8 Z2059 8),(R Z7062 u16 16),(R u8 Z2059 8),(R u8 Z2059 8)⟩,Z2821,(R (R Z4108 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4212,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u26 Z1317 26),Z5838,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u8 Z2064 8),Z7131,(R u8 Z2064 8),(R u8 Z2064 8)⟩,Z2830⟩,⟨⟨(R u87 Z343 87),(R (R Z4955 u12 12) u76 76),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1516,(R Z6714 u70 70),Z1516,Z1516⟩,⟨(R u107 Z2239 107),(R Z7325 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u124 Z3092 124)⟩,⟨⟨Z755,(R (R (R Z5056 u12 12) u76 76) u126 126),Z755,Z755⟩,⟨(R Z1672 u88 88),Z6844,(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨Z2480,(R Z7538 u64 64),Z2480,Z2480⟩,Z3326⟩,⟨⟨(R u87 Z1072 87),Z5654,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u109 Z1918 109),(R Z6952 u70 70),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u124 Z2663 124),Z7760,(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4484,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1389,(R Z6034 u70 70),Z1389,Z1389⟩,⟨Z2096,(R Z7181 u16 16),Z2096,Z2096⟩,Z2869⟩,⟨⟨(R u65 Z437 65),(R (R Z4997 u12 12) u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u78 Z1553 78),Z6740,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2307 45),(R Z7355 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5263,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1770,Z6869,Z1770,Z1770⟩,⟨(R u113 Z2513 113),(R Z7596 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3506⟩,⟨⟨(R u82 Z1126 82),(R Z5715 u126 126),(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨Z1966,(R Z6982 u70 70),Z1966,Z1966⟩,⟨(R u113 Z2708 113),(R Z7786 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4644 u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1412,Z6218,Z1412,Z1412⟩,⟨Z2195,Z7242,Z2195,Z2195⟩,(R u113 Z2921 113)⟩,⟨⟨(R u107 Z558 107),(R (R Z5015 u12 12) u76 76),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u87 Z1600 87),(R Z6772 u16 16),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2324 109),(R Z7373 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3211⟩,⟨⟨Z970,Z5294,Z970,Z970⟩,⟨(R u107 Z1827 107),(R Z6895 u70 70),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2553 113),(R Z7632 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3575⟩,⟨⟨(R (R u87 Z1196 87) u88 88),Z5754,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2017,(R Z7003 u70 70),Z2017,Z2017⟩,⟨Z2754,Z7823,Z2754,Z2754⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4933 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1490,Z6518,Z1490,Z1490⟩,⟨(R u43 Z2222 43),Z7287,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨(R u78 Z709 78),(R (R (R Z5034 u12 12) u76 76) u126 126),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u87 Z1616 87),Z6813,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7392 u16 16),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3260⟩,⟨⟨(R u82 Z1018 82),Z5392,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1875,(R (R Z6918 u16 16) u70 70),Z1875,Z1875⟩,⟨(R u113 Z2614 113),Z7728,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3639⟩,⟨⟨(R u26 Z1258 26),(R Z5784 u126 126),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2048,(R (R Z7026 u64 64) u70 70),Z2048,Z2048⟩,⟨(R Z2786 u126 126),(R Z7848 u64 64),(R Z2786 u126 126),(R Z2786 u126 126)⟩,(R (R Z4060 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4248 u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u26 Z1326 26),(R Z5862 u126 126),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u8 Z2068 8),(R Z7151 u64 64),(R u8 Z2068 8),(R u8 Z2068 8)⟩,Z2834⟩,⟨⟨(R Z348 u72 72),(R (R Z4959 u12 12) u76 76),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u26 Z1520 26),(R Z6720 u70 70),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u43 Z2243 43),(R Z7330 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u124 Z3096 124)⟩,⟨⟨Z767,Z5203,Z767,Z767⟩,⟨(R Z1677 u88 88),Z6848,(R Z1677 u88 88),(R Z1677 u88 88)⟩,⟨Z2484,Z7562,Z2484,Z2484⟩,Z3373⟩,⟨⟨(R u87 Z1082 87),(R Z5670 u126 126),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u109 Z1931 109),(R (R Z6958 u64 64) u70 70),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u124 Z2668 124),Z7764,(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4524,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1393,(R Z6062 u70 70),Z1393,Z1393⟩,⟨(R Z2100 u72 72),(R Z7185 u16 16),(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2877⟩,⟨⟨Z455,(R (R Z5002 u12 12) u76 76),Z455,Z455⟩,⟨Z1573,Z6751,Z1573,Z1573⟩,⟨(R u45 Z2311 45),(R Z7359 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R (R u82 (R Z930 u81 81) 82) u90 90),Z5268,(R (R u82 (R Z930 u81 81) 82) u90 90),(R (R u82 (R Z930 u81 81) 82) u90 90)⟩,⟨Z1775,(R Z6873 u64 64),Z1775,Z1775⟩,⟨(R u113 (R Z2521 u81 81) 113),Z7600,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,Z3522⟩,⟨⟨(R (R Z1145 u70 70) u88 88),(R Z5723 u126 126),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1972,(R Z6988 u70 70),Z1972,Z1972⟩,⟨(R u113 Z2718 113),Z7791,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3816⟩⟩,⟨⟨⟨Z139,Z4720,Z139,Z139⟩,⟨(R u26 Z1424 26),(R Z6266 u16 16),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨Z2201,Z7250,Z2201,Z2201⟩,(R u113 Z2934 113)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z5020 u12 12) u76 76),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1604,(R Z6776 u16 16),Z1604,Z1604⟩,⟨(R u109 Z2328 109),(R Z7379 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3236 u64 64)⟩,⟨⟨Z982,Z5309,Z982,Z982⟩,⟨Z1837,(R (R Z6901 u16 16) u70 70),Z1837,Z1837⟩,⟨(R u113 (R u82 Z2557 82) 113),Z7693,(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩,Z3599⟩,⟨⟨(R u24 Z1212 24),Z5763,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2022,(R Z7007 u70 70),Z2022,Z2022⟩,⟨Z2760,(R Z7831 u64 64),Z2760,Z2760⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4940 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1498,(R Z6598 u64 64),Z1498,Z1498⟩,⟨(R u107 Z2226 107),(R Z7307 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u78 (R Z718 u70 70) 78),(R (R Z5038 u12 12) u76 76),(R u78 (R Z718 u70 70) 78),(R u78 (R Z718 u70 70) 78)⟩,⟨Z1625,Z6830,Z1625,Z1625⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7396 u16 16) u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u124 Z3295 124)⟩,⟨⟨(R u82 Z1030 82),Z5447,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1879,(R (R Z6923 u16 16) u70 70),Z1879,Z1879⟩,⟨Z2628,Z7736,Z2628,Z2628⟩,Z3675⟩,⟨⟨Z1293,Z5791,Z1293,Z1293⟩,⟨Z2052,(R (R Z7030 u64 64) u70 70),Z2052,Z2052⟩,(R Z2810 u23 23),(R (R Z4080 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4337,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1360,Z5978,Z1360,Z1360⟩,⟨Z2078,(R Z7166 u64 64),Z2078,Z2078⟩,Z2846⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R (R (R Z4964 u12 12) u76 76) u126 126),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1528,(R Z6725 u70 70),Z1528,Z1528⟩,⟨(R u107 Z2270 107),(R Z7345 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u124 Z3100 124)⟩,⟨⟨Z775,Z5210,Z775,Z775⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6852,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2495 49),Z7579,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3462⟩,⟨⟨(R u24 Z1097 24),(R Z5691 u126 126),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z1944,(R Z6963 u70 70),Z1944,Z1944⟩,⟨(R u124 Z2672 124),Z7772,(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3767⟩⟩,⟨⟨⟨Z88,Z4552,Z88,Z88⟩,⟨Z1398,(R (R Z6098 u64 64) u70 70),Z1398,Z1398⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7217,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2887⟩,⟨⟨(R u78 Z503 78),(R (R Z5006 u12 12) u76 76),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1579,Z6762,Z1579,Z1579⟩,⟨(R u109 Z2315 109),(R Z7363 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3153 u126 126)⟩,⟨⟨(R (R u82 (R Z934 u81 81) 82) u90 90),(R Z5275 u126 126),(R (R u82 (R Z934 u81 81) 82) u90 90),(R (R u82 (R Z934 u81 81) 82) u90 90)⟩,⟨Z1781,(R Z6880 u64 64),Z1781,Z1781⟩,⟨(R u49 Z2525 49),(R Z7604 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3547⟩,⟨⟨(R u87 Z1188 87),Z5732,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1986,(R Z6994 u70 70),Z1986,Z1986⟩,⟨(R u113 Z2726 113),(R Z7796 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3823⟩⟩,⟨⟨⟨Z183,(R (R Z4925 u12 12) u76 76),Z183,Z183⟩,⟨(R u124 Z1457 124),Z6350,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2205,(R Z7264 u64 64),Z2205,Z2205⟩,(R u26 Z2953 26)⟩,⟨⟨(R u109 Z657 109),(R (R Z5024 u12 12) u76 76),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1608,Z6797,Z1608,Z1608⟩,⟨(R u45 Z2334 45),(R Z7384 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3241⟩,⟨⟨(R u24 Z995 24),Z5368,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1856,(R Z6907 u70 70),Z1856,Z1856⟩,⟨(R u49 Z2579 49),(R Z7711 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3614⟩,⟨⟨(R u24 (R u8 Z1217 8) 24),Z5769,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z2029,(R Z7016 u70 70),Z2029,Z2029⟩,⟨Z2772,Z7837,Z2772,Z2772⟩,Z3882⟩⟩,⟨⟨⟨(R Z244 u70 70),(R (R Z4944 u12 12) u76 76),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1503,Z6654,Z1503,Z1503⟩,⟨(R u107 Z2230 107),(R Z7313 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u124 Z3079 124)⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R Z5043 u12 12) u76 76),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R (R Z1648 u16 16) u64 64),Z6835,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7518,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R u124 Z3307 124)⟩,⟨⟨Z1042,Z5476,Z1042,Z1042⟩,⟨Z1884,(R (R Z6927 u16 16) u70 70),Z1884,Z1884⟩,⟨Z2651,Z7744,Z2651,Z2651⟩,Z3688⟩,⟨⟨(R (R Z1304 u81 81) u90 90),Z5802,(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨(R u8 Z2056 8),(R (R Z7036 u64 64) u70 70),(R u8 Z2056 8),(R u8 Z2056 8)⟩,Z2818,(R (R Z4096 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4356,Z35,Z35⟩,⟨Z1371,Z5994,Z1371,Z1371⟩,⟨Z2086,(R Z7177 u16 16),Z2086,Z2086⟩,(R u24 Z2856 24)⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R (R Z4993 u12 12) u76 76),(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u26 Z1537 26),(R (R Z6730 u64 64) u70 70),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z7351 u16 16),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R u124 Z3104 124)⟩,⟨⟨(R u78 Z819 78),Z5250,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1755,Z6859,Z1755,Z1755⟩,⟨(R u113 Z2508 113),Z7588,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3467⟩,⟨⟨(R u24 Z1109 24),Z5709,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1959,(R Z6967 u70 70),Z1959,Z1959⟩,⟨Z2681,Z7778,Z2681,Z2681⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4576,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1408,Z6182,Z1408,Z1408⟩,⟨Z2175,Z7223,Z2175,Z2175⟩,(R Z2891 u88 88)⟩,⟨⟨(R u107 Z551 107),(R (R Z5011 u12 12) u76 76),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1588,(R Z6768 u16 16),Z1588,Z1588⟩,⟨(R u109 Z2320 109),(R Z7368 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3181 u64 64)⟩,⟨⟨Z960,Z5281,Z960,Z960⟩,⟨(R u43 Z1801 43),(R (R Z6885 u16 16) u70 70),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2549 113),(R Z7622 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3566⟩,⟨⟨(R u87 Z1192 87),Z5743,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R Z1993 u70 70),(R Z6999 u70 70),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2748,(R Z7811 u64 64),Z2748,Z2748⟩,Z3861⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z4929 u12 12) u76 76),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1468,Z6434,Z1468,Z1468⟩,⟨(R u43 Z2214 43),(R Z7282 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨(R u109 Z664 109),(R (R Z5029 u12 12) u76 76),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u87 Z1612 87),Z6807,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2357 109),(R Z7388 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3250⟩,⟨⟨(R u24 Z1006 24),Z5378,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1867,(R Z6912 u70 70),Z1867,Z1867⟩,⟨(R u113 Z2604 113),Z7723,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3620⟩,⟨⟨(R u24 (R u8 Z1221 8) 24),(R Z5777 u126 126),(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z2043,(R (R Z7021 u64 64) u70 70),Z2043,Z2043⟩,⟨(R Z2781 u126 126),Z7843,(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z3886⟩⟩,⟨⟨⟨(R u8 Z309 8),(R (R Z4948 u12 12) u76 76),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1510,(R Z6698 u64 64),Z1510,Z1510⟩,⟨(R u107 Z2235 107),(R Z7321 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u124 Z3085 124)⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5049 u12 12) u76 76) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1663,Z6840,Z1663,Z1663⟩,⟨(R (R Z2459 u16 16) u64 64),Z7529,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3318⟩,⟨⟨Z1067,Z5489,Z1067,Z1067⟩,⟨Z1888,(R (R (R Z6931 u16 16) u64 64) u70 70),Z1888,Z1888⟩,⟨(R u124 Z2659 124),Z7755,(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3712⟩,⟨⟨(R u26 Z1310 26),Z5818,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2060,(R (R Z7067 u16 16) u64 64),Z2060,Z2060⟩,(R u87 Z2822 87),(R (R (R Z4116 u12 12) u76 76) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30006 ok30006)
