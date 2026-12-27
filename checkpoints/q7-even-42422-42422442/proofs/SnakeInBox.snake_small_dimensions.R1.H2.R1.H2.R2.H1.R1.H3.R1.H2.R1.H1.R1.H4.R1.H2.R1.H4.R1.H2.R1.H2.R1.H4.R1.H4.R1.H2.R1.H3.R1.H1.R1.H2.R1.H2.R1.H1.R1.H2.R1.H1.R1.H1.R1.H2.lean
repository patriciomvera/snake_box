import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s34425 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309867) (lf 8560136005003482988558) (lf 57349)) (node (lf 8412490009117514285188) (lf 1008911880586788928) (lf 936849889374634032) (lf 8412490009117514285188)) (node (lf 35738356211743) (lf 6862963506918730334248) (lf 35738356211743) (lf 35738356211743)) (node (lf 193520556769360) (lf 950349690858405902) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 110511187370119) (lf 3359067) (lf 12349423658) (lf 110511187370119)) (node (lf 26941055131661) (lf 7600815242275805528080) (lf 1153029269363392572) (lf 26941055131661)) (node (lf 15503794375) (lf 7084387488397454164012) (lf 15503794375) (lf 15503794375)) (node (lf 128108608430249) (lf 6051171642093026263048) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 927828394254614662) (lf 107212048007184) (lf 130857722298476) (lf 927828394254614662)) (node (lf 62125695688749) (lf 6862945483724127797272) (lf 62125695688749) (lf 62125695688749)) (node (lf 8191291231262545068174) (lf 5637767214) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129722695729) (lf 7231979435594699227144) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10330573011789929414664) (lf 107213927055404) (lf 1153014974235623462) (lf 10330573011789929414664)) (node (lf 101717107859607) (lf 7084306415907579953182) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827033) (lf 102262635135034) (lf 1827033) (lf 1827033)) (node (lf 25502253148) (lf 936849886958714892) (lf 25502253148) (lf 25502253148)))) (node (node (node (lf 1335443) (lf 3359035) (lf 91269397528596) (lf 1335443)) (node (lf 22542605918217) (lf 123156241842252) (lf 8560172052492199690288) (lf 22542605918217)) (node (lf 106115691405471) (lf 92367030173736) (lf 106115691405471) (lf 106115691405471)) (node (lf 1892515) (lf 14161576004) (lf 1892515) (lf 1892515))) (node (node (lf 2885804043) (lf 3211625) (lf 127555160834096) (lf 2885804043)) (node (lf 59926403915789) (lf 864770297587679248) (lf 8560172060188781084734) (lf 59926403915789)) (node (lf 128106595147973) (lf 7600959372857044434988) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 104462731952136) (lf 16040960235) (lf 16040960235))) (node (node (lf 10035389090457605734408) (lf 107212584943640) (lf 7674611236765148987428) (lf 10035389090457605734408)) (node (lf 97318390276241) (lf 774702706844860440) (lf 97318390276241) (lf 97318390276241)) (node (lf 62127843418185) (lf 837769591886659638) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419347177) (lf 78074720927756) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1302683) (lf 109962102112302) (lf 8560136018197622521894) (lf 1302683)) (node (lf 105565532897432) (lf 774706005379743774) (lf 105565532897432) (lf 105565532897432)) (node (lf 5973385289) (lf 8855365002464456196160) (lf 5973385289) (lf 5973385289)) (node (lf 141303352131776) (lf 1099008060846604300) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 11074117765) (lf 3293509) (lf 1098981673104015380) (lf 11074117765)) (node (lf 128104984289447) (lf 1080987068958376032) (lf 140753864359984) (lf 128104984289447)) (node (lf 141300197744829) (lf 864783495485456424) (lf 141300197744829) (lf 141300197744829)) (node (lf 15638241477) (lf 1044957720237375526) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887797105876965343236) (lf 3391859) (lf 15839199340) (lf 9887797105876965343236)) (node (lf 103915728511117) (lf 7600923328666862616592) (lf 8707908152260916215888) (lf 103915728511117)) (node (lf 8560262142083443753096) (lf 94566053740588) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 110016382146554406048989228) (lf 6494001586253917896712) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 936845489248239752) (lf 1008913529518686238) (lf 846777896021753892) (lf 936845489248239752)) (node (lf 3959873587) (lf 7600896311467144855576) (lf 3959873587) (lf 3959873587)) (node (lf 132506252353743) (lf 1008906378532192310) (lf 132506252353743) (lf 132506252353743)) (node (lf 1990771) (lf 107761535320076) (lf 1990771) (lf 1990771))) (node (node (lf 120956615032972) (lf 900827140072210486) (lf 8707655929791062081578) (lf 120956615032972)) (node (lf 138001394393259) (lf 7379535385880762466334) (lf 138001394393259) (lf 138001394393259)) (node (lf 1558296054108602394) (lf 1080973869248577608) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3326221) (lf 16375726094) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355835527) (lf 3490127) (lf 16375906340) (lf 13355835527)) (node (lf 8560118009301034123400) (lf 711647909048991760) (lf 134153170780222) (lf 8560118009301034123400)) (node (lf 1630403) (lf 864785690750468140) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 134154580115518) (lf 15638257831) (lf 15638257831))) (node (node (lf 43433863553039) (lf 3539325) (lf 16376119358) (lf 43433863553039)) (node (lf 26941189316623) (lf 1008885489422041104) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827885064449117683724) (lf 1080966172666970158) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507192090831) (lf 7674638242969750470664) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3691192343) (lf 927848736896958504) (lf 1153025969217847332) (lf 3691192343)) (node (lf 169328817618980) (lf 927825091357147160) (lf 169328817618980) (lf 169328817618980)) (node (lf 1728659) (lf 8265006138411358617658) (lf 1728659) (lf 1728659)) (node (lf 974963) (lf 6936723446222775697420) (lf 974963) (lf 974963))) (node (node (lf 999903581552427150) (lf 927848738104918074) (lf 7674728333653995716650) (lf 999903581552427150)) (node (lf 4094124077) (lf 8265042151815214858270) (lf 4094124077) (lf 4094124077)) (node (lf 1810525) (lf 1080987063388209236) (lf 1810525) (lf 1810525)) (node (lf 3473695) (lf 828755799454334990) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1106053) (lf 3211569) (lf 1153025967741452302) (lf 1106053)) (node (lf 88859811120685952419553314) (lf 107215269593152) (lf 7010609521500759752752) (lf 88859811120685952419553314)) (node (lf 4362592287) (lf 7600833269868454576168) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564942040) (lf 116010825973780) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 92919001391241) (lf 3375457) (lf 114360618450986) (lf 92919001391241)) (node (lf 59926403964965) (lf 6715389541134645952528) (lf 1098992670904811580) (lf 59926403964965)) (node (lf 8486430125394151096454) (lf 837764094328520748) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789159081) (lf 6936615357632695353352) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 44531361898509) (lf 1080971122617221136) (lf 17181818990) (lf 44531361898509)) (node (lf 62126769446959) (lf 8264898033328603856920) (lf 62126769446959) (lf 62126769446959)) (node (lf 1712209) (lf 113255335444526) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510795824) (lf 1153025967338799112) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 101715094462601) (lf 107213927120940) (lf 7010564480006927826982) (lf 101715094462601)) (node (lf 7010591510958326464662) (lf 8855193846986918133790) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728711) (lf 900825483691229248) (lf 1728711) (lf 1728711)) (node (lf 208914457788476) (lf 7231970430594467725324) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 872488965) (lf 3522875) (lf 103364025614356) (lf 872488965)) (node (lf 57727112241161) (lf 113260637093966) (lf 8707800048277673082928) (lf 57727112241161)) (node (lf 864796144299327646) (lf 8264961092519480180776) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1990851) (lf 15839518828) (lf 1990851) (lf 1990851))) (node (node (lf 11476770955) (lf 3195245) (lf 17181311024) (lf 11476770955)) (node (lf 97318390292645) (lf 79172890640400) (lf 1099005865178759230) (lf 97318390292645)) (node (lf 114912455598217) (lf 900814491527741484) (lf 114912455598217) (lf 114912455598217)) (node (lf 16846282987) (lf 129751499767816) (lf 16846282987) (lf 16846282987))) (node (node (lf 97316511015049) (lf 83570937061400) (lf 1098971778572959780) (lf 97316511015049)) (node (lf 132503030833297) (lf 83567984361496) (lf 132503030833297) (lf 132503030833297)) (node (lf 62127843418129) (lf 864791189114060854) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419347121) (lf 6936615359831718608908) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10671579283) (lf 113262784528430) (lf 1098982773823619110) (lf 10671579283)) (node (lf 1531963) (lf 86866519244830) (lf 1531963) (lf 1531963)) (node (lf 8120967257) (lf 105561170018368) (lf 8120967257) (lf 8120967257)) (node (lf 3252619) (lf 81373390077966) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221798021) (lf 3408201) (lf 91270471270436) (lf 13221798021)) (node (lf 97318121808009) (lf 5829855753602429288464) (lf 134152768077874) (lf 97318121808009)) (node (lf 106115557171377) (lf 927833887450169384) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906676901) (lf 140751649767472) (lf 15906676901) (lf 15906676901))) (node (node (lf 9887797121270329483268) (lf 3424633) (lf 104466221613116) (lf 9887797121270329483268)) (node (lf 130303739076749) (lf 864770301345923088) (lf 8781713156148537688168) (lf 130303739076749)) (node (lf 5167996939) (lf 900819985864507438) (lf 5167996939) (lf 5167996939)) (node (lf 1080994218402152620) (lf 8781397851398063046664) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 12013707411) (lf 878296496611885096) (lf 1062950678135930916) (lf 12013707411)) (node (lf 133603213631667) (lf 837753101628162072) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709085524113) (lf 8855364996966898057270) (lf 123709085524113) (lf 123709085524113)) (node (lf 16846315699) (lf 130851279847436) (lf 16846315699) (lf 16846315699))) (node (node (lf 120958896734348) (lf 100066497560630) (lf 846777896424407082) (lf 120958896734348)) (node (lf 138001260109995) (lf 8855274911780210950174) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056413) (lf 113255335444556) (lf 2056413) (lf 2056413)) (node (lf 3408145) (lf 6493992582353198022670) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1122313) (lf 3342673) (lf 97867675353126) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 7379409277394614468624) (lf 1071984267011932264) (lf 90068884478223274941366282)) (node (lf 46734143692805) (lf 94563637510188) (lf 46734143692805) (lf 46734143692805)) (node (lf 15503777959) (lf 1062965524495695952) (lf 15503777959) (lf 15503777959))) (node (node (lf 87420906365067) (lf 3441023) (lf 129755526299716) (lf 87420906365067)) (node (lf 34637770743847) (lf 711652307095502872) (lf 34637770743847) (lf 34637770743847)) (node (lf 1695823) (lf 927847081589604398) (lf 1695823) (lf 1695823)) (node (lf 1080995317913796814) (lf 1153018270757289992) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10268893319) (lf 107213658980392) (lf 8707800041680603316260) (lf 10268893319)) (node (lf 1499191) (lf 83570937397272) (lf 1499191) (lf 1499191)) (node (lf 729171) (lf 900822185693216826) (lf 729171) (lf 729171)) (node (lf 7986798647) (lf 7674611223571009454092) (lf 7986798647) (lf 7986798647))) (node (node (lf 417827) (lf 1008913531397734458) (lf 8707800044979138199594) (lf 417827)) (node (lf 499757) (lf 1008893184392658974) (lf 499757) (lf 499757)) (node (lf 6241820749) (lf 950349690455752712) (lf 6241820749) (lf 6241820749)) (node (lf 3195173) (lf 8707628892800135020558) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 8560226076996030562318) (lf 1597573)) (node (lf 127005875298439) (lf 109964249694280) (lf 8707709976285125509168) (lf 127005875298439)) (node (lf 34638576082975) (lf 774711502937882664) (lf 34638576082975) (lf 34638576082975)) (node (lf 1892581) (lf 14966669354) (lf 1892581) (lf 1892581))) (node (node (lf 6198790635083801870468) (lf 3490145) (lf 16375955498) (lf 6198790635083801870468)) (node (lf 33538393350181) (lf 774698305845559312) (lf 1099005865044541500) (lf 33538393350181)) (node (lf 57729796874311) (lf 7379562415175108132908) (lf 57729796874311) (lf 57729796874311)) (node (lf 1049465172316979368) (lf 81372987424776) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 26939175837705) (lf 878296495538143256) (lf 828753601907441700) (lf 26939175837705)) (node (lf 35737416572945) (lf 6862963498122637312024) (lf 35737416572945) (lf 35737416572945)) (node (lf 44535523155985) (lf 123151745450030) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507192107217) (lf 1153029265873731592) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 828746454143238280) (lf 1080971124496269356) (lf 846777896155971622) (lf 828746454143238280)) (node (lf 9076653869361651826838) (lf 6862963501421172195358) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023647) (lf 900825486644019264) (lf 2023647) (lf 2023647)) (node (lf 25636487230) (lf 8781496932788888633356) (lf 25636487230) (lf 25636487230)))) (node (node (node (lf 4630618117) (lf 3440961) (lf 130851816718356) (lf 4630618117)) (node (lf 57727649128457) (lf 123151745450019) (lf 8781695110963702595632) (lf 57727649128457)) (node (lf 35738356260913) (lf 837761895305265192) (lf 35738356260913) (lf 35738356260913)) (node (lf 7315726437) (lf 1004399484933111844) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624270987) (lf 3162479) (lf 114361155321906) (lf 13624270987)) (node (lf 103915460059301) (lf 8855256889685120040976) (lf 140753864474686) (lf 103915460059301)) (node (lf 119311039013001) (lf 1080958476085723180) (lf 119311039013001) (lf 119311039013001)) (node (lf 15772246187) (lf 6125057697579801018376) (lf 15772246187) (lf 15772246187))) (node (node (lf 114908697043081) (lf 107212987285534) (lf 7674638258362913259556) (lf 114908697043081)) (node (lf 132504104607889) (lf 6863008534118911098904) (lf 132504104607889) (lf 132504104607889)) (node (lf 62128917192721) (lf 864791192066850870) (lf 62128917192721) (lf 62128917192721)) (node (lf 132506789224625) (lf 8781289767206029213708) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12550627467) (lf 123158389325870) (lf 8781695105466144456742) (lf 12550627467)) (node (lf 34638576115755) (lf 1080950779504082974) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901657) (lf 109956800544840) (lf 8120901657) (lf 8120901657)) (node (lf 3547567) (lf 96766553096206) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 3391821) (lf 12349374500) (lf 4764803079)) (node (lf 128104447385737) (lf 7084234350616960499728) (lf 8707718984583891894322) (lf 128104447385737)) (node (lf 869299194305118384) (lf 92367030419496) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9003074085041038983332) (lf 127557510299752) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9731940485) (lf 3539321) (lf 129754989428796) (lf 9731940485)) (node (lf 8707709976289488486540) (lf 79170474967056) (lf 1153052362060709992) (lf 8707709976289488486540)) (node (lf 44535388921925) (lf 1008906378532012078) (lf 44535388921925) (lf 44535388921925)) (node (lf 131957302001836) (lf 7231889363602151653384) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 5704425491) (lf 878301994170105896) (lf 8560136017098110894116) (lf 5704425491)) (node (lf 1089973376620322978) (lf 864774696976515096) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1008921229322158224) (lf 100063611879478) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007282) (lf 6493992581253686394892) (lf 2007282) (lf 2007282))) (node (node (lf 1288063580369010702) (lf 1080963977066709046) (lf 7674692304856976687146) (lf 1288063580369010702)) (node (lf 9224227824150619963546) (lf 7600923336363444011038) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826971) (lf 8053751884) (lf 1826971) (lf 1826971)) (node (lf 3375385) (lf 7674584203072756809742) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40134926016521) (lf 3473749) (lf 114360350015526) (lf 40134926016521)) (node (lf 837764100167843978) (lf 8855148803294062952464) (lf 17181868216) (lf 837764100167843978)) (node (lf 109964384813188) (lf 6863008545114027376684) (lf 109964384813188) (lf 109964384813188)) (node (lf 66528037642281) (lf 140753327874156) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 113810124972175) (lf 878288798419763216) (lf 129756331606096) (lf 113810124972175)) (node (lf 61027123585067) (lf 7379409281792660979736) (lf 61027123585067) (lf 61027123585067)) (node (lf 12322920481182758551566) (lf 105561169854510) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1974385) (lf 134152767733768) (lf 1974385) (lf 1974385))) (node (node (lf 10671546503) (lf 878301994438541356) (lf 8781713118765142343716) (lf 10671546503)) (node (lf 11437512784544503578646) (lf 83570937462808) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 680007) (lf 102260219150394) (lf 680007) (lf 680007)) (node (lf 1693419988264484952) (lf 1098971776962347020) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1466531) (lf 107214866939962) (lf 8781695107665167712298) (lf 1466531)) (node (lf 12953559213) (lf 927828392710619166) (lf 12953559213) (lf 12953559213)) (node (lf 1843423) (lf 116010825875464) (lf 1843423) (lf 1843423)) (node (lf 3162407) (lf 8707655914397899292686) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597575) (lf 3408183) (lf 8781695092272004923406) (lf 1597575)) (node (lf 8486322021408760414342) (lf 109964249989192) (lf 8707718983484380266544) (lf 8486322021408760414342)) (node (lf 4228309039) (lf 900812289283047464) (lf 4228309039) (lf 4228309039)) (node (lf 1876131) (lf 1728696) (lf 1876131) (lf 1876131))) (node (node (lf 7379454317793767399558) (lf 3195235) (lf 103365904662576) (lf 7379454317793767399558)) (node (lf 59927477755949) (lf 8855211853688846254096) (lf 1153051259596275772) (lf 59927477755949)) (node (lf 57729796874249) (lf 8265006130714777223212) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976939) (lf 96766150443016) (lf 7449976939) (lf 7449976939))) (node (node (lf 10035389073414974177288) (lf 878307490654584856) (lf 8781397866791225835556) (lf 10035389073414974177288)) (node (lf 91882494649641645491191848) (lf 7600833261072361553944) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 62128917192783) (lf 123153356161070) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192074417) (lf 8707908112678497615880) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 972878684850667656) (lf 107214597963822) (lf 140749837746214) (lf 972878684850667656)) (node (lf 101717107875993) (lf 7600833264370896437278) (lf 101717107875993) (lf 101717107875993)) (node (lf 2023575) (lf 1080969471202000960) (lf 2023575) (lf 2023575)) (node (lf 17248944352) (lf 8707800028486463782924) (lf 17248944352) (lf 17248944352)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 1098975076034150420) (lf 10000343173)) (node (lf 92919941079177) (lf 131952334995540) (lf 1099008063262523440) (lf 92919941079177)) (node (lf 175926223028272) (lf 864783492532666408) (lf 175926223028272) (lf 175926223028272)) (node (lf 7315693605) (lf 1071972720797663268) (lf 7315693605) (lf 7315693605))) (node (node (lf 1155085) (lf 3441009) (lf 12752191550) (lf 1155085)) (node (lf 130303739125901) (lf 8264979093723850162192) (lf 8707908145663846449220) (lf 130303739125901)) (node (lf 7969930299079227113608) (lf 8855364991469339918380) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7584194605) (lf 7231862342004387381256) (lf 7584194605) (lf 7584194605))) (node (node (lf 936828446616682632) (lf 107212987531294) (lf 1153018272636338212) (lf 936828446616682632)) (node (lf 1080969475564863632) (lf 819738703118647320) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 101553901350691461164236816) (lf 8265042165009354391606) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8892402629997261095088) (lf 96766418878476) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14832279693) (lf 837769597188259894) (lf 6936768498711723900970) (lf 14832279693)) (node (lf 105016045559979) (lf 8264961087021922041886) (lf 105016045559979) (lf 105016045559979)) (node (lf 761931) (lf 927851480038883400) (lf 761931) (lf 761931)) (node (lf 3326217) (lf 107761669537806) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208302727) (lf 3359055) (lf 114360215797796) (lf 11208302727)) (node (lf 128105521160329) (lf 8855121781696298680336) (lf 936852088934760508) (lf 128105521160329)) (node (lf 1153027620096901296) (lf 1008898683561574440) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6912794663) (lf 17181597880) (lf 6912794663) (lf 6912794663))) (node (node (lf 774698310208405636) (lf 3391869) (lf 107764890763326) (lf 774698310208405636)) (node (lf 34637904994347) (lf 927820696129224720) (lf 140753864867950) (lf 34637904994347)) (node (lf 59928820162573) (lf 102259682132014) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129856700463) (lf 1153014972222357512) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10268876933) (lf 878307491728326696) (lf 1153024869706203172) (lf 10268876933)) (node (lf 4094058533) (lf 7600959361861928157208) (lf 4094058533) (lf 4094058533)) (node (lf 696403) (lf 7379562422871689527354) (lf 696403) (lf 696403)) (node (lf 2023543) (lf 8560027917512914272268) (lf 2023543) (lf 2023543))) (node (node (lf 105014031999119) (lf 878307492936286266) (lf 1098981674580410410) (lf 105014031999119)) (node (lf 4362575931) (lf 864777997927317534) (lf 4362575931) (lf 4362575931)) (node (lf 2056395) (lf 1008919572671791182) (lf 2056395) (lf 2056395)) (node (lf 3522841) (lf 6936723447322287325198) (lf 3522841) (lf 3522841)))) (node (node (node (lf 84122371432583) (lf 3408215) (lf 16375922726) (lf 84122371432583)) (node (lf 1053944578863022218) (lf 6715371526736136437776) (lf 7674728343549600366652) (lf 1053944578863022218)) (node (lf 1630279) (lf 819749695819005996) (lf 1630279) (lf 1630279)) (node (lf 108807456308923179341512744) (lf 6936606350433440595976) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7600770206283894702214) (lf 878301992559493136) (lf 129757942218856) (lf 7600770206283894702214)) (node (lf 61027123585039) (lf 8264852997332330070040) (lf 61027123585039) (lf 61027123585039)) (node (lf 131405666967695) (lf 1008916274136809518) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856913489) (lf 8707709954294892953608) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13745439023113) (lf 878307491996762156) (lf 6494019617145101828134) (lf 13745439023113)) (node (lf 101717107957927) (lf 6346436652957855711262) (lf 101717107957927) (lf 101717107957927)) (node (lf 581655) (lf 927843783457488954) (lf 581655) (lf 581655)) (node (lf 206716307046488) (lf 7231916387398939181068) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 95119098552453) (lf 107215269232704) (lf 1099009162371514410) (lf 95119098552453)) (node (lf 35738356244527) (lf 1008893186003435550) (lf 35738356244527) (lf 35738356244527)) (node (lf 1585320401323098192) (lf 14161117196) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3326247) (lf 134152767782926) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 90117) (lf 3326251) (lf 8707709957593427836942) (lf 90117)) (node (lf 1026913085091496068) (lf 1008913531800387648) (lf 1044936280431722544) (lf 1026913085091496068)) (node (lf 4362592311) (lf 7084324435803647606824) (lf 4362592311) (lf 4362592311)) (node (lf 141302345441489) (lf 950362884998135822) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 84122371432581) (lf 3391835) (lf 103365502009386) (lf 84122371432581)) (node (lf 59926672416811) (lf 756683907872915472) (lf 8560226102284798001212) (lf 59926672416811)) (node (lf 13490512007) (lf 7379535393577343860780) (lf 13490512007) (lf 13490512007)) (node (lf 132506789388489) (lf 6272532570977943535624) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1187857) (lf 89619862028304) (lf 16376496236) (lf 1187857)) (node (lf 35737416622121) (lf 7084306412609045069848) (lf 35737416622121) (lf 35737416622121)) (node (lf 8781650092566125297806) (lf 123151745384494) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129722499121) (lf 7674701293364533772296) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1261056275853262856) (lf 927836092177694764) (lf 828759099599880230) (lf 1261056275853262856)) (node (lf 135802102669479) (lf 7379454321087469649950) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777863) (lf 8855446063959214129210) (lf 1777863) (lf 1777863)) (node (lf 25502253116) (lf 1044936278015803404) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 1597587) (lf 3391803) (lf 96766955749396) (lf 1597587)) (node (lf 57727112241189) (lf 123158389325900) (lf 8707746005082144538672) (lf 57727112241189)) (node (lf 106115691372703) (lf 6863008542915004121128) (lf 106115691372703) (lf 106115691372703)) (node (lf 1990891) (lf 14161674320) (lf 1990891) (lf 1990891))) (node (node (lf 5033287691) (lf 3309929) (lf 129754184122416) (lf 5033287691)) (node (lf 59927477723149) (lf 900799095143514128) (lf 8560226103384309628990) (lf 59927477723149)) (node (lf 128107132035271) (lf 900814489111822380) (lf 128107132035271) (lf 128107132035271)) (node (lf 16846266603) (lf 107761266884616) (lf 16846266603) (lf 16846266603))) (node (node (lf 79724190736521) (lf 1008895936929988632) (lf 8560054952304818077732) (lf 79724190736521)) (node (lf 132503030833321) (lf 819738698689396760) (lf 132503030833321) (lf 132503030833321)) (node (lf 44535388905489) (lf 8264979114614571089974) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057856721) (lf 6051171644292049518604) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1269907) (lf 109964249595950) (lf 8781496947082539794470) (lf 1269907)) (node (lf 101717040758936) (lf 837756396002197534) (lf 101717040758936) (lf 101717040758936)) (node (lf 8120901717) (lf 927847084408291392) (lf 8120901717) (lf 8120901717)) (node (lf 141303352131776) (lf 1153051256375050252) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 1098982772615659540) (lf 13221601413)) (node (lf 101716168335497) (lf 123156242038880) (lf 846777896961278002) (lf 101716168335497)) (node (lf 106115691389105) (lf 900812289551695912) (lf 106115691389105) (lf 106115691389105)) (node (lf 15638241445) (lf 116010826203184) (lf 15638241445) (lf 15638241445))) (node (node (lf 81000834017446539126980612) (lf 3252619) (lf 15973417070) (lf 81000834017446539126980612)) (node (lf 130304007577741) (lf 864770298930003984) (lf 8781695128555888640080) (lf 130304007577741)) (node (lf 1663051) (lf 1008900882584829996) (lf 1663051) (lf 1663051)) (node (lf 132507057873069) (lf 828753600028393480) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3422724115) (lf 1080971123556745246) (lf 855785095276511268) (lf 3422724115)) (node (lf 63225610002451) (lf 837753099212242968) (lf 63225610002451) (lf 63225610002451)) (node (lf 123709085573265) (lf 1080963973643862070) (lf 123709085573265) (lf 123709085573265)) (node (lf 1666396741031313458) (lf 114358605185036) (lf 1666396741031313458) (lf 1666396741031313458))) (node (node (lf 120958896783508) (lf 100066497495094) (lf 1098975077510545450) (lf 120958896783508)) (node (lf 105015911276715) (lf 837756397210255390) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827037) (lf 109959216529480) (lf 1827037) (lf 1827037)) (node (lf 3293455) (lf 17181032462) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11208417415) (lf 3539279) (lf 17181212708) (lf 11208417415)) (node (lf 8560118009301034107016) (lf 6715326490739862650896) (lf 1044942878038360132) (lf 8560118009301034107016)) (node (lf 1663171) (lf 900814488306303020) (lf 1663171) (lf 1663171)) (node (lf 16577847527) (lf 134155385421886) (lf 16577847527) (lf 16577847527))) (node (node (lf 43433863667727) (lf 3359103) (lf 17181425726) (lf 43433863667727)) (node (lf 61026184060967) (lf 1080943083460100112) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939109294114947084) (lf 102262634922030) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507192058063) (lf 8560081958509419560968) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3691241495) (lf 92369916166184) (lf 7674728330355460833316) (lf 3691241495)) (node (lf 169328817618964) (lf 83568521478168) (lf 169328817618964) (lf 169328817618964)) (node (lf 12544200349672429731908) (lf 864793391090106426) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 7986896951) (lf 6494019602851450667020) (lf 7986896951) (lf 7986896951))) (node (node (lf 303139) (lf 102265520816186) (lf 8560172049193664806954) (lf 303139)) (node (lf 4362575917) (lf 8855337962174994251806) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 123153356161108) (lf 6510321749) (lf 6510321749)) (node (lf 3490079) (lf 6936741461720796839950) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138821) (lf 3244337) (lf 7674728318260832927758) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 109964249628744) (lf 7231970450385677025328) (lf 88859811084653856798556166)) (node (lf 34638576148527) (lf 774711500521963560) (lf 34638576148527) (lf 34638576148527)) (node (lf 1153045214564942032) (lf 14161313828) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 110511187435657) (lf 3408225) (lf 127554758180906) (lf 110511187435657)) (node (lf 33538124898317) (lf 6862963493724590800912) (lf 1153035866433257532) (lf 33538124898317)) (node (lf 1646665) (lf 8264979109117012951084) (lf 1646665) (lf 1646665)) (node (lf 1080992019110461640) (lf 7674485120582419595272) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 26939175854089) (lf 107212048367632) (lf 2097396) (lf 26939175854089)) (node (lf 62125695688721) (lf 756688308335345688) (lf 62125695688721) (lf 62125695688721)) (node (lf 44535523156041) (lf 1008919572671741998) (lf 44535523156041) (lf 44535523156041)) (node (lf 13577312604388730732592) (lf 7674728314962298044424) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 101715094446217) (lf 1008900885470511148) (lf 8560090982201348735014) (lf 101715094446217)) (node (lf 9076653869361651925158) (lf 756691606870229022) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2023635) (lf 7600959383852160712768) (lf 2023635) (lf 2023635)) (node (lf 208914457788476) (lf 7674692288364302270476) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 107762072190996) (lf 2483101701)) (node (lf 26940786647049) (lf 113262784577614) (lf 8781587024572645507120) (lf 26940786647049)) (node (lf 105565935583390) (lf 819747499211669544) (lf 105565935583390) (lf 105565935583390)) (node (lf 1990819) (lf 1999071) (lf 1990819) (lf 1990819))) (node (node (lf 13624254603) (lf 3244397) (lf 12349489202) (lf 13624254603)) (node (lf 103915728511147) (lf 6863008529720864587792) (lf 1153049060707205182) (lf 103915728511147)) (node (lf 128107668906181) (lf 927836086473424940) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943819) (lf 130851011411976) (lf 16040943819) (lf 16040943819))) (node (node (lf 114908697059465) (lf 89620399194136) (lf 1153014974101405732) (lf 114908697059465)) (node (lf 106114751733905) (lf 1008889885857529880) (lf 106114751733905) (lf 106114751733905)) (node (lf 62128917192777) (lf 864791189650931766) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057660081) (lf 7674485122781442850828) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10671579275) (lf 10939433006) (lf 1153025969352065062) (lf 10671579275)) (node (lf 34638710399027) (lf 927828389891784734) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510288921) (lf 1008911877701107776) (lf 6510288921) (lf 6510288921)) (node (lf 3293443) (lf 90169483231246) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7231862348606289805445) (lf 3424585) (lf 93469494558756) (lf 7231862348606289805445)) (node (lf 128104984289445) (lf 6198790635077291409424) (lf 8707709977384637136946) (lf 128104984289445)) (node (lf 141300197728441) (lf 92364614500392) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443547845) (lf 134154580017202) (lf 16443547845) (lf 16443547845))) (node (node (lf 9731940491) (lf 3449251) (lf 107764756545596) (lf 9731940491)) (node (lf 6936768500368374268044) (lf 900799095412162576) (lf 1099008067020619880) (lf 6936768500368374268044)) (node (lf 15772278987) (lf 100060658843694) (lf 15772278987) (lf 15772278987)) (node (lf 1080994218402152620) (lf 1153012773199069192) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7748434236364146507923) (lf 92369915854888) (lf 1071957877390688292) (lf 7748434236364146507923)) (node (lf 133602945163411) (lf 7379562404179991855128) (lf 133602945163411) (lf 133602945163411)) (node (lf 132505178546321) (lf 927841586850152502) (lf 132505178546321) (lf 132505178546321)) (node (lf 9224480056519836713138) (lf 16375709708) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1302559) (lf 107214598209590) (lf 1062950678538584106) (lf 1302559)) (node (lf 7010609527555859234970) (lf 837756400163045406) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810587) (lf 1008919572671742028) (lf 1810587) (lf 1810587)) (node (lf 3440913) (lf 828752500919402510) (lf 3440913) (lf 3440913)))) (node (node (node (lf 40133315338247) (lf 3375445) (lf 12349390886) (lf 40133315338247)) (node (lf 90068884532266470469812234) (lf 711647911062257680) (lf 134155989352552) (lf 90068884532266470469812234)) (node (lf 97926681079912863791333380) (lf 1008900880973807660) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266164902) (lf 140751650029648) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113809185431691) (lf 3473791) (lf 16376168516) (lf 113809185431691)) (node (lf 25841409253391) (lf 6715326495137909162008) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028331806735) (lf 105558753935406) (lf 61028331806735) (lf 61028331806735)) (node (lf 131957436268750) (lf 855785093397463048) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 12282175639) (lf 94568939110444) (lf 8781587017975575740452) (lf 12282175639)) (node (lf 34638307680295) (lf 927825094175735832) (lf 34638307680295) (lf 34638307680295)) (node (lf 729159) (lf 8265042167208377647162) (lf 729159) (lf 729159)) (node (lf 16577880247) (lf 8560054939110678544396) (lf 16577880247) (lf 16577880247))) (node (node (lf 1351843) (lf 1080971125435793466) (lf 8781587021274110623786) (lf 1351843)) (node (lf 106115557187757) (lf 1080950779504328734) (lf 106115557187757) (lf 106115557187757)) (node (lf 761941) (lf 1004392885984198664) (lf 761941) (lf 761941)) (node (lf 3227941) (lf 8781415869095107444750) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138823) (lf 3506485) (lf 8707800029585975410702) (lf 1138823)) (node (lf 819747502366670982) (lf 1008916280780783688) (lf 8781496952580097933360) (lf 819747502366670982)) (node (lf 4228341807) (lf 819747494782418984) (lf 4228341807) (lf 4228341807)) (node (lf 1925349) (lf 14161412144) (lf 1925349) (lf 1925349))) (node (node (lf 7379382255801213173892) (lf 3514795) (lf 17181261866) (lf 7379382255801213173892)) (node (lf 26941055082509) (lf 7600833256674315042832) (lf 1153049060572987452) (lf 26941055082509)) (node (lf 57729796874309) (lf 864785691555921964) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080992019110232232) (lf 90169080578056) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 44531361882121) (lf 107212584632344) (lf 6936723459416915230756) (lf 44531361882121)) (node (lf 62125695639569) (lf 7084324427007554584600) (lf 62125695639569) (lf 62125695639569)) (node (lf 53331750412361) (lf 131948912214062) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192107185) (lf 8560226073697495678984) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 972861642219094152) (lf 94568939716652) (lf 855785095410728998) (lf 972861642219094152)) (node (lf 9076653868811560468630) (lf 7084324430306089467934) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826967) (lf 927847081589702720) (lf 1826967) (lf 1826967)) (node (lf 210014640652350) (lf 1153024868095590412) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 4630683653) (lf 3473729) (lf 16375775252) (lf 4630683653)) (node (lf 10920688686960707141640) (lf 123156241842260) (lf 1099005864239235120) (lf 10920688686960707141640)) (node (lf 1441187619047702576) (lf 8264979106917989695528) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7047258181) (lf 950373881590972452) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476885643) (lf 3342703) (lf 16376021042) (lf 11476885643)) (node (lf 95119232770189) (lf 819734305072136208) (lf 8707800059272789360708) (lf 95119232770189)) (node (lf 128107132035209) (lf 94566053675052) (lf 128107132035209) (lf 128107132035209)) (node (lf 9224444023324234301610) (lf 6272631650169745866760) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114910844559501) (lf 864780749256523806) (lf 8560081973902582349860) (lf 114910844559501)) (node (lf 864788446778294416) (lf 819738700702728216) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 101553901283135817486237712) (lf 900819986133090358) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303419117745) (lf 90169349013516) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10403094669) (lf 131954482479150) (lf 1153049059096592422) (lf 10403094669)) (node (lf 11584834534455804051498) (lf 86869472034846) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 15101272265) (lf 1008916274136842312) (lf 15101272265) (lf 15101272265)) (node (lf 3178761) (lf 97866064740366) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617368583) (lf 3440973) (lf 103365099356196) (lf 2617368583)) (node (lf 101716705222793) (lf 684626313297985552) (lf 1098982774628925490) (lf 101716705222793)) (node (lf 1153027620231151800) (lf 1008898681950863400) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449944167) (lf 129756533555308) (lf 7449944167) (lf 7449944167))) (node (node (lf 95117487743109) (lf 3187075) (lf 130854501072956) (lf 95117487743109)) (node (lf 8707709974640019669132) (lf 1008885487811264528) (lf 140753864818792) (lf 8707709974640019669132)) (node (lf 59928551710789) (lf 1080963973643681838) (lf 59928551710789) (lf 59928551710789)) (node (lf 1957999) (lf 7674611221371986198536) (lf 1957999) (lf 1957999))) (node (node (lf 5704458261) (lf 837761900606865448) (lf 8707709969688055742500) (lf 5704458261)) (node (lf 1089971177395601554) (lf 8855301930079440338968) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1080978823360086160) (lf 8855446061760190873654) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16443654372) (lf 828752500785184780) (lf 16443654372) (lf 16443654372))) (node (node (lf 1288063580368977934) (lf 1080971125167358006) (lf 8560136020396645777450) (lf 1288063580368977934)) (node (lf 9224218816401005428890) (lf 864777995511398430) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1728715) (lf 1080987063388209228) (lf 1728715) (lf 1728715)) (node (lf 3408153) (lf 8560027918612425900046) (lf 3408153) (lf 3408153)))) (node (node (node (lf 40134926082057) (lf 3490133) (lf 127554489745446) (lf 40134926082057)) (node (lf 1053944578930204834) (lf 711647914015047696) (lf 8707718990081450033212) (lf 1053944578930204834)) (node (lf 1026930679425286276) (lf 7084369473998944649260) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129453998121) (lf 17181868243) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113810124955787) (lf 774708755769425936) (lf 130855843250256) (lf 113810124955787)) (node (lf 61026049810447) (lf 711652309108768792) (lf 61026049810447) (lf 61026049810447)) (node (lf 12322920481182758518798) (lf 109956263641134) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 62129856946281) (lf 7231970428395444469768) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12282224791) (lf 837764099630121004) (lf 1099008062457217060) (lf 12282224791)) (node (lf 11437512780695877238806) (lf 8855446045267516456984) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 974931) (lf 1008908577555447866) (lf 974931) (lf 974931)) (node (lf 206716307161192) (lf 1153014972490792972) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1351717) (lf 900825489529700416) (lf 8781713122063677227050) (lf 1351717)) (node (lf 105565801365676) (lf 1008893184392724510) (lf 105565801365676) (lf 105565801365676)) (node (lf 1827023) (lf 950373879711924232) (lf 1827023) (lf 1827023)) (node (lf 3211559) (lf 846777894545358862) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204363) (lf 3424567) (lf 1099005861957533710) (lf 1204363)) (node (lf 1035927981061849222) (lf 113262784528460) (lf 1098982774494707760) (lf 1035927981061849222)) (node (lf 4228309023) (lf 92364077383720) (lf 4228309023) (lf 4228309023)) (node (lf 1925351) (lf 1827000) (lf 1925351) (lf 1925351))) (node (node (lf 7379454317793767399556) (lf 3309923) (lf 104465416306736) (lf 7379454317793767399556)) (node (lf 59926672416781) (lf 774698308798349328) (lf 1153052359107919932) (lf 59926672416781)) (node (lf 99135754527527676485877828) (lf 8855301941074556616748) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315742795) (lf 97865662087176) (lf 7315742795) (lf 7315742795))) (node (node (lf 82209907429028706310520840) (lf 900827138058944536) (lf 6494019616045590200356) (lf 82209907429028706310520840)) (node (lf 91882494582086001678942224) (lf 774702704428941336) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53331750412305) (lf 131949449314350) (lf 53331750412305) (lf 53331750412305)) (node (lf 141303419363537) (lf 8781695088973470040072) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 972878684850651272) (lf 102265520603182) (lf 7010609516003201613862) (lf 972878684850651272)) (node (lf 106115288604825) (lf 774706002963824670) (lf 106115288604825) (lf 106115288604825)) (node (lf 9076798002143725928598) (lf 105561169952832) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17248944320) (lf 8781587004781436207116) (lf 17248944320) (lf 17248944320)))) (node (node (node (lf 11074084997) (lf 3178821) (lf 1098976175545794580) (lf 11074084997)) (node (lf 128104447402149) (lf 131954482479188) (lf 1153051258790969392) (lf 128104447402149)) (node (lf 175926223011888) (lf 7600923341861002149928) (lf 175926223011888) (lf 175926223011888)) (node (lf 6778560549) (lf 140751649669156) (lf 6778560549) (lf 6778560549))) (node (node (lf 42332338626571) (lf 3457393) (lf 13154844740) (lf 42332338626571)) (node (lf 103915728511141) (lf 837748703581650960) (lf 1099009164116344900) (lf 103915728511141)) (node (lf 8560226109437932765320) (lf 927836089292013612) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129722466349) (lf 8560027915313891016712) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7674638247921714299016) (lf 927848736225869854) (lf 828760198977306660) (lf 7674638247921714299016)) (node (lf 1080969475564830864) (lf 7084387477402337886232) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 123709085573321) (lf 8855337975369133785142) (lf 123709085573321) (lf 123709085573321)) (node (lf 9445818464107209818288) (lf 12349177868) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14832607381) (lf 878304194132918326) (lf 7010555475006696325162) (lf 14832607381)) (node (lf 138001528627387) (lf 8855256897381701435422) (lf 138001528627387) (lf 138001528627387)) (node (lf 761883) (lf 8265069196502723313736) (lf 761883) (lf 761883)) (node (lf 3178765) (lf 114358739402766) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355786375) (lf 3408207) (lf 127554355527716) (lf 13355786375)) (node (lf 6789194545579406164104) (lf 684626316250775568) (lf 1062952878501363772) (lf 6789194545579406164104)) (node (lf 565315) (lf 1080956277599633448) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 134154580099132) (lf 16040927463) (lf 16040927463))) (node (node (lf 1171471) (lf 3416479) (lf 114361960628286) (lf 1171471)) (node (lf 26941189349391) (lf 1008885487811330064) (lf 26941189349391) (lf 26941189349391)) (node (lf 59928551661581) (lf 927843783054671918) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960495) (lf 828759097586614280) (lf 7449960495) (lf 7449960495))) (node (node (lf 83572884127876) (lf 900812295390167080) (lf 7674701308757696561188) (lf 83572884127876)) (node (lf 4094058517) (lf 900803493995544600) (lf 4094058517) (lf 4094058517)) (node (lf 942163) (lf 864793388137316410) (lf 942163) (lf 942163)) (node (lf 8121147507) (lf 8707601870102859120652) (lf 8121147507) (lf 8121147507))) (node (node (lf 999886538786652302) (lf 900822190994817082) (lf 1153024870108856362) (lf 999886538786652302)) (node (lf 4362575931) (lf 900806791993557022) (lf 4362575931) (lf 4362575931)) (node (lf 1663131) (lf 113257751412814) (lf 1663131) (lf 1663131)) (node (lf 3359007) (lf 8560036925811680657422) (lf 3359007) (lf 3359007)))) (node (node (node (lf 92918464454791) (lf 3424599) (lf 17181229094) (lf 92918464454791)) (node (lf 1417261) (lf 7084306408210998558736) (lf 8560172059089269456956) (lf 1417261)) (node (lf 5302198343) (lf 8264961094718503436332) (lf 5302198343) (lf 5302198343)) (node (lf 108807751456828358694338600) (lf 7231754255613330292744) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 927820697673220230) (lf 864780748316999696) (lf 130857453863016) (lf 927820697673220230)) (node (lf 1450033) (lf 8855148807692109463576) (lf 1450033) (lf 1450033)) (node (lf 113813078204559) (lf 1080973869248479278) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856913457) (lf 8781496930589865377800) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1261021641035644936) (lf 900814494413422636) (lf 6936741474914936373286) (lf 1261021641035644936)) (node (lf 135802102669491) (lf 756691601904173086) (lf 135802102669491) (lf 135802102669491)) (node (lf 974871) (lf 927843785873408058) (lf 974871) (lf 974871)) (node (lf 16846315707) (lf 8560081960708442816524) (lf 16846315707) (lf 16846315707))) (node (node (lf 125905692598437) (lf 927848738507571264) (lf 140753864310826) (lf 125905692598437)) (node (lf 35738356244511) (lf 1080950780041494558) (lf 35738356244511) (lf 35738356244511)) (node (lf 1585320401323098192) (lf 116010825908236) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3424553) (lf 7010609502809062080526) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 90119) (lf 3391789) (lf 8781496933888400261134) (lf 90119)) (node (lf 1026915284114751620) (lf 1080971125838446656) (lf 1062950678941237296) (lf 1026915284114751620)) (node (lf 35738356146207) (lf 7379472340983537303592) (lf 35738356146207) (lf 35738356146207)) (node (lf 9445746397716005191888) (lf 14161182740) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 92918464454789) (lf 3490139) (lf 104465013653546) (lf 92918464454789)) (node (lf 33538124898341) (lf 756683910288834576) (lf 8707800054874742849596) (lf 33538124898341)) (node (lf 15503843527) (lf 837764093791649836) (lf 15503843527) (lf 15503843527)) (node (lf 132506789388457) (lf 6493893499862860808200) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9346855575561) (lf 107212048072720) (lf 17181802604) (lf 9346855575561)) (node (lf 26941189333009) (lf 756688305382555672) (lf 26941189333009) (lf 26941189333009)) (node (lf 8781650092566125265038) (lf 131948912148526) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129454063665) (lf 8560145008904202862600) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1261056275853246472) (lf 927848737165393964) (lf 6936768496512700645414) (lf 1261056275853246472)) (node (lf 105015642742935) (lf 756691604454309918) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023641) (lf 1008908579166224442) (lf 2023641) (lf 2023641)) (node (lf 25502122044) (lf 1062950676525318156) (lf 25502122044) (lf 25502122044)))) (node (node (node (lf 7158066364012550996100) (lf 3440955) (lf 97866467393556) (lf 7158066364012550996100)) (node (lf 26940786663433) (lf 131954482479180) (lf 1153029268558086192) (lf 26940786663433)) (node (lf 105015911309471) (lf 819747496258879528) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925315) (lf 14966980688) (lf 1925315) (lf 1925315))) (node (node (lf 9597722763) (lf 3342697) (lf 130853695766576) (lf 9597722763)) (node (lf 90671650296583557193433100) (lf 79169937850384) (lf 8707800055974254477374) (lf 90671650296583557193433100)) (node (lf 114912455614601) (lf 8265042159511796252716) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726091) (lf 114358336749576) (lf 15906726091) (lf 15906726091))) (node (node (lf 97316511015053) (lf 1008913529116033048) (lf 8707628904894762926116) (lf 97316511015053)) (node (lf 106114751766673) (lf 837753097467314200) (lf 106114751766673) (lf 106114751766673)) (node (lf 62128917192781) (lf 8855274924974350483510) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057856689) (lf 6272532573176966791180) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1269899) (lf 13086851118) (lf 1153024869840420902) (lf 1269899)) (node (lf 864792845495894168) (lf 864777994169073694) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 5973385241) (lf 1008911876090396736) (lf 5973385241) (lf 5973385241)) (node (lf 3162371) (lf 1153052355886694412) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074183301) (lf 3293511) (lf 1099008061383475220) (lf 11074183301)) (node (lf 128105521160359) (lf 123158389522528) (lf 855785096216035378) (lf 128105521160359)) (node (lf 141300197744825) (lf 900812290088566824) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443613413) (lf 1044957720908464176) (lf 16443613413) (lf 16443613413))) (node (node (lf 9887797121270329483274) (lf 3375481) (lf 1999032) (lf 9887797121270329483274)) (node (lf 103915460010125) (lf 8265006115321614434320) (lf 8781713142954398154832) (lf 103915460010125)) (node (lf 5302231115) (lf 1080958476622889004) (lf 5302231115) (lf 5302231115)) (node (lf 132507057823917) (lf 6936723444023752441864) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10134659219) (lf 107212987891742) (lf 936849888569327652) (lf 10134659219)) (node (lf 63225878437907) (lf 8264979098121896673304) (lf 63225878437907) (lf 63225878437907)) (node (lf 132505178595473) (lf 100063611813942) (lf 132505178595473) (lf 132505178595473)) (node (lf 16443662515) (lf 127552744914956) (lf 16443662515) (lf 16443662515))) (node (node (lf 120958896783500) (lf 107214598144054) (lf 1153018273038991402) (lf 120958896783500)) (node (lf 105015911211163) (lf 837756397747126302) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810643) (lf 1008916275747618888) (lf 1810643) (lf 1810643)) (node (lf 3326223) (lf 6125057700878335901710) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13356032135) (lf 3178833) (lf 93469628776486) (lf 13356032135)) (node (lf 1400875) (lf 6862900443329807499280) (lf 134153573433412) (lf 1400875)) (node (lf 1613893) (lf 94563100639276) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 134154580164676) (lf 16040911015) (lf 16040911015))) (node (node (lf 81604190059559036492267526) (lf 3383707) (lf 114362363281476) (lf 81604190059559036492267526)) (node (lf 61027123601455) (lf 6198817661073102192664) (lf 61027123601455) (lf 61027123601455)) (node (lf 100344827939107644646129676) (lf 900825483422728238) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1080995317913796814) (lf 8707655911099364409352) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10268893331) (lf 107213658685480) (lf 8560172045895129923620) (lf 10268893331)) (node (lf 169328146415636) (lf 1008889885857775640) (lf 169328146415636) (lf 169328146415636)) (node (lf 102762089264516544363790356) (lf 900822185156345914) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 974951) (lf 828755799320117260) (lf 974951) (lf 974951))) (node (node (lf 319523) (lf 107214866645050) (lf 1153029268155433002) (lf 319523)) (node (lf 532541) (lf 900806794946347038) (lf 532541) (lf 532541)) (node (lf 6510321741) (lf 131949449314388) (lf 6510321741) (lf 6510321741)) (node (lf 3522847) (lf 7674611224670521081870) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204357) (lf 3375413) (lf 8560172033800502018062) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 927851487487967304) (lf 7674692308155511570480) (lf 88859811120682653817520134)) (node (lf 34638576148511) (lf 8264916056523206393896) (lf 34638576148511) (lf 34638576148511)) (node (lf 1153045214564909264) (lf 14966620196) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 110512261177481) (lf 3440993) (lf 129753781469226) (lf 110512261177481)) (node (lf 59927477723179) (lf 7084324422609508073488) (lf 8707908141265799938108) (lf 59927477723179)) (node (lf 44535120453701) (lf 8855274919476792344620) (lf 44535120453701) (lf 44535120453701)) (node (lf 1080992019110461608) (lf 8559928836122088685576) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 44531361898505) (lf 878288798956634136) (lf 6272640672762163413028) (lf 44531361898505)) (node (lf 35737416605713) (lf 774702701878804504) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750412365) (lf 1080977167783411758) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192107241) (lf 8707745983091911983112) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 119309428007061) (lf 1008913530458210348) (lf 1098976176753754150) (lf 119309428007061)) (node (lf 9076653869361651925142) (lf 774706000413687838) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728663) (lf 900825484228100160) (lf 1728663) (lf 1728663)) (node (lf 25636552814) (lf 8560136003903971360780) (lf 25636552814) (lf 25636552814)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 114359142055956) (lf 4630585349)) (node (lf 57727649128485) (lf 1008919579315667022) (lf 1153035865627951152) (lf 57727649128485)) (node (lf 105565935550622) (lf 7379535391378320605224) (lf 105565935550622) (lf 105565935550622)) (node (lf 8929278100447367282850) (lf 2097363) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10403045515) (lf 3309933) (lf 103366038880306) (lf 10403045515)) (node (lf 97318390292621) (lf 819734302656217104) (lf 1099008064202047550) (lf 97318390292621)) (node (lf 128106595131529) (lf 94563637755948) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 16375676936) (lf 16040943787) (lf 16040943787))) (node (node (lf 114910844559503) (lf 83570937323544) (lf 828759099465662500) (lf 114910844559503)) (node (lf 132504104607913) (lf 1080947480969199640) (lf 132504104607913) (lf 132504104607913)) (node (lf 53331750363153) (lf 8265006136212335362102) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419314385) (lf 8559928838321111941132) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12550660251) (lf 13086916654) (lf 1153029267886997542) (lf 12550660251)) (node (lf 34638710399019) (lf 86867056115742) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120901705) (lf 1080969471739166784) (lf 8120901705) (lf 8120901705)) (node (lf 3350935) (lf 91268994875406) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 3457353) (lf 96768029491236) (lf 1006706695)) (node (lf 101716168319113) (lf 684626311284719632) (lf 1098981675117281330) (lf 101716168319113)) (node (lf 141300197728433) (lf 1008898681950797864) (lf 141300197728433) (lf 141300197728433)) (node (lf 16443547813) (lf 116011094704188) (lf 16443547813) (lf 16443547813))) (node (node (lf 95117487743115) (lf 3473785) (lf 114361826410556) (lf 95117487743115)) (node (lf 8707709976289488486564) (lf 900799095949033488) (lf 1153051262549065832) (lf 8707709976289488486564)) (node (lf 13893197963) (lf 927841584031383598) (lf 13893197963) (lf 13893197963)) (node (lf 131957302050988) (lf 6494019600652427411464) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 1220629) (lf 107213658374184) (lf 134152767963172) (lf 1220629)) (node (lf 133603213598867) (lf 864774696439644184) (lf 133603213598867) (lf 133603213598867)) (node (lf 132506252353681) (lf 1008906378532257846) (lf 132506252353681) (lf 132506252353681)) (node (lf 16443654372) (lf 17181016076) (lf 16443654372) (lf 16443654372))) (node (node (lf 1288046537603203086) (lf 1008906383028650038) (lf 7010609518202224869418) (lf 1288046537603203086)) (node (lf 9224227824150620029098) (lf 7379562407478526738462) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827019) (lf 123151745450060) (lf 1827019) (lf 1827019)) (node (lf 3457297) (lf 6936714440123032567822) (lf 3457297) (lf 3457297)))) (node (node (node (lf 22541666230281) (lf 3391829) (lf 103365233573926) (lf 22541666230281)) (node (lf 102815948431499) (lf 711647911599128592) (lf 140753059119208) (lf 102815948431499)) (node (lf 97926681115941660810297348) (lf 1080958476085477420) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908841) (lf 134156258009196) (lf 1908841) (lf 1908841))) (node (node (lf 87420906365063) (lf 3506559) (lf 17181474884) (lf 87420906365063)) (node (lf 61026049810471) (lf 6862900447727854010392) (lf 61026049810471) (lf 61026049810471)) (node (lf 12322920481182758551622) (lf 1008911876090232878) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 131957436235982) (lf 1044936277747367944) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10671546515) (lf 107213926809644) (lf 8707908128071660404772) (lf 10671546515)) (node (lf 11437260579116744491030) (lf 1008889885857841176) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 974937) (lf 8855337977568157040698) (lf 974937) (lf 974937)) (node (lf 16577781943) (lf 8707628891700623392780) (lf 16577781943) (lf 16577781943))) (node (node (lf 1368227) (lf 102262634922019) (lf 1153035865225297962) (lf 1368227)) (node (lf 12953559227) (lf 86869472280606) (lf 12953559227) (lf 12953559227)) (node (lf 761933) (lf 1004393985495842824) (lf 761933) (lf 761933)) (node (lf 3309861) (lf 828759097989267470) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3522869) (lf 8781587005880947834894) (lf 1204359)) (node (lf 1035927981128999074) (lf 1080973874818842696) (lf 1098981674983063600) (lf 1035927981128999074)) (node (lf 4228341791) (lf 837761893560336424) (lf 4228341791) (lf 4228341791)) (node (lf 1990885) (lf 14966718512) (lf 1990885) (lf 1990885))) (node (node (lf 7379454313395251101828) (lf 3539297) (lf 97868346441776) (lf 7379454313395251101828)) (node (lf 59926672416805) (lf 774698306382430224) (lf 8781713131959281877052) (lf 59926672416805)) (node (lf 44535120437257) (lf 7600923344060025405484) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080992018976014504) (lf 91268592222216) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 44533509398541) (lf 837759151089598488) (lf 7674593222366639472676) (lf 44533509398541)) (node (lf 62126769446929) (lf 7379472332187444281368) (lf 62126769446929) (lf 62126769446929)) (node (lf 62127843434569) (lf 8053751854) (lf 62127843434569) (lf 62127843434569)) (node (lf 141303419363561) (lf 8707800026287440527368) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 972878684850667668) (lf 107213927415852) (lf 1044936279760633894) (lf 972878684850667668)) (node (lf 106115288719529) (lf 7379472335485979164702) (lf 106115288719529) (lf 106115288719529)) (node (lf 2023623) (lf 105558754033728) (lf 2023623) (lf 2023623)) (node (lf 210014640652350) (lf 8707745985290935238668) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 4630814725) (lf 3506497) (lf 17181081620) (lf 4630814725)) (node (lf 97318121824421) (lf 123151745450051) (lf 1153049059767681072) (lf 97318121824421)) (node (lf 175926223028284) (lf 837761897721184296) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047258149) (lf 1044951123033391140) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624500363) (lf 3375473) (lf 17181327410) (lf 13624500363)) (node (lf 130303739125925) (lf 7379535378184181071888) (lf 1098992671441682500) (lf 130303739125925)) (node (lf 128107668906121) (lf 927836086876094508) (lf 128107668906121) (lf 128107668906121)) (node (lf 1941613) (lf 6493992579054663139336) (lf 1941613) (lf 1941613))) (node (node (lf 114910844559497) (lf 878307491057238046) (lf 8707655926492527198244) (lf 114910844559497)) (node (lf 1080969475564863656) (lf 8264961083723387158552) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 101553901350691461298487312) (lf 7600959378354602573878) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 9445818464107210014928) (lf 91268860657676) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12684845197) (lf 10939727918) (lf 140753864278054) (lf 12684845197)) (node (lf 11584834534455804051482) (lf 6863008537417445982238) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15101272217) (lf 1080973869248512072) (lf 15101272217) (lf 15101272217)) (node (lf 3227913) (lf 103363622961166) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9597689991) (lf 3457357) (lf 104464611000356) (lf 9597689991)) (node (lf 128105521225897) (lf 7600743184681767469072) (lf 140753864376370) (lf 128105521225897)) (node (lf 1153027620231151792) (lf 1080956277062533160) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047274535) (lf 16376070227) (lf 7047274535) (lf 7047274535))) (node (node (lf 11611021453) (lf 3219847) (lf 16376102972) (lf 11611021453)) (node (lf 8707709976289488437388) (lf 79172890886160) (lf 1153052362329145452) (lf 8707709976289488437388)) (node (lf 59928820162629) (lf 100063611633710) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584211023) (lf 8560054936911655288840) (lf 7584211023) (lf 7584211023))) (node (node (lf 5704425477) (lf 864783498371137576) (lf 8781496945983028166692) (lf 5704425477)) (node (lf 1089973376418857106) (lf 864774699392434200) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1080987069898670224) (lf 1008906380142968886) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16443654372) (lf 6936714439023520940044) (lf 16443654372) (lf 16443654372))) (node (node (lf 10551816850382935736334) (lf 107214598504502) (lf 8707709972986590625834) (lf 10551816850382935736334)) (node (lf 9224227823600260169882) (lf 8265006123018195828766) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056403) (lf 123153356161100) (lf 2056403) (lf 2056403)) (node (lf 3424537) (lf 8707601871202370748430) (lf 3424537) (lf 3424537)))) (node (node (node (lf 79791760605864921497911300) (lf 3539285) (lf 129753513033766) (lf 79791760605864921497911300)) (node (lf 1053936882281627786) (lf 6346436645261274316816) (lf 1098982775300014140) (lf 1053936882281627786)) (node (lf 1026930679425286276) (lf 7379517379178834346028) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500509225) (lf 76974940848136) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113810124955783) (lf 878296495001272336) (lf 16376266832) (lf 113810124955783)) (node (lf 61027123585063) (lf 7600770210677578252312) (lf 61027123585063) (lf 61027123585063)) (node (lf 12322920480632667160590) (lf 927851479636181038) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 62129856946257) (lf 7674692286165279014920) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12282159239) (lf 878304193461829676) (lf 1153051257985663012) (lf 12282159239)) (node (lf 11437512784544503480342) (lf 1008889887468552216) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 679959) (lf 1080966172667117626) (lf 679959) (lf 679959)) (node (lf 206716307161176) (lf 828759097855049740) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 3020234789) (lf 900827140743299136) (lf 1099008062859870250) (lf 3020234789)) (node (lf 1564735) (lf 1080950779504394270) (lf 1564735) (lf 1564735)) (node (lf 1826975) (lf 1044951121154342920) (lf 1826975) (lf 1826975)) (node (lf 3227943) (lf 936849887092932622) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335435) (lf 3506487) (lf 1099008060980822030) (lf 1335435)) (node (lf 1384489) (lf 10939433036) (lf 1153025970023153712) (lf 1384489)) (node (lf 4228243487) (lf 92364614254632) (lf 4228243487) (lf 4228243487)) (node (lf 1990887) (lf 14161510460) (lf 1990887) (lf 1990887))) (node (node (lf 1006739467) (lf 3342691) (lf 107763951239216) (lf 1006739467)) (node (lf 33538124849165) (lf 819734300642885648) (lf 140753864458300) (lf 33538124849165)) (node (lf 99135164195684672269221896) (lf 864785694508711980) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315742763) (lf 12349145096) (lf 7315742763) (lf 7315742763))) (node (node (lf 10035389090457605750796) (lf 107212584878104) (lf 828755800930730020) (lf 10035389090457605750796)) (node (lf 91882494649641645491159056) (lf 8264916047727113371672) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 62127843434513) (lf 7379535399074901999670) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419363505) (lf 1099008060578168840) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1269787) (lf 107214866432046) (lf 7231970444888118886438) (lf 1269787)) (node (lf 864792845495894168) (lf 8264916051025648255006) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1777753) (lf 927847081992372288) (lf 1777753) (lf 1777753)) (node (lf 17248813248) (lf 8707908114877520871436) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 13221568645) (lf 3195205) (lf 1062950677062189076) (lf 13221568645)) (node (lf 101716705222823) (lf 10939727956) (lf 1099009162774167600) (lf 101716705222823)) (node (lf 106115691421881) (lf 864783493069537320) (lf 106115691421881) (lf 106115691421881)) (node (lf 15906709733) (lf 140752454975524) (lf 15906709733) (lf 15906709733))) (node (node (lf 42334217707533) (lf 3482023) (lf 13960151120) (lf 42334217707533)) (node (lf 97318390243469) (lf 7379562399781945344016) (lf 1153052359644790852) (lf 97318390243469)) (node (lf 8560262138234951729288) (lf 1008900880974118956) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315693645) (lf 8707601867903835865096) (lf 7315693645) (lf 7315693645))) (node (node (lf 936845489248256140) (lf 107212987596830) (lf 6936777502612443775012) (lf 936845489248256140)) (node (lf 8855301943827363070096) (lf 7379535382582227583000) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 132505178595529) (lf 900819989085880374) (lf 132505178595529) (lf 132505178595529)) (node (lf 9445818464106941382832) (lf 103363488743436) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14832607373) (lf 878307492667850806) (lf 7674638261661448142890) (lf 14832607373)) (node (lf 103916399648939) (lf 819742001653530654) (lf 103916399648939) (lf 103916399648939)) (node (lf 679963) (lf 927851482454802504) (lf 679963) (lf 679963)) (node (lf 3244301) (lf 129751902421006) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134610055) (lf 3440975) (lf 129753378816036) (lf 10134610055)) (node (lf 8560118009301034123428) (lf 6198817656675055681552) (lf 134153036562492) (lf 8560118009301034123428)) (node (lf 581699) (lf 819749693805674540) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 140751649865788) (lf 16577798375) (lf 16577798375))) (node (node (lf 25840603766799) (lf 3441021) (lf 127556100358206) (lf 25840603766799)) (node (lf 61026184060971) (lf 1080943082922999824) (lf 61026184060971) (lf 61026184060971)) (node (lf 100344827939109294114947140) (lf 102260219002926) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449731119) (lf 6936768480020026228744) (lf 7449731119) (lf 7449731119))) (node (node (lf 1237015) (lf 900827139132686376) (lf 8781505953182282924068) (lf 1237015)) (node (lf 3422855189) (lf 8265042148516679974936) (lf 3422855189) (lf 3422855189)) (node (lf 1728707) (lf 7600923351756606799930) (lf 1728707) (lf 1728707)) (node (lf 991351) (lf 8781388846397831544844) (lf 991351) (lf 991351))) (node (node (lf 999903581552459926) (lf 900827140340645946) (lf 8707718980185845383210) (lf 999903581552459926)) (node (lf 4094124077) (lf 7600959365160463040542) (lf 4094124077) (lf 4094124077)) (node (lf 2056347) (lf 1008919574282502222) (lf 2056347) (lf 2056347)) (node (lf 3408159) (lf 1098969578073276430) (lf 3408159) (lf 3408159)))) (node (node (node (lf 110510650499207) (lf 3473751) (lf 96768432144426) (lf 110510650499207)) (node (lf 26941055131685) (lf 7379454313390888255504) (lf 8781532987974186729532) (lf 26941055131685)) (node (lf 98531217785703672605851654) (lf 8855256905078282829868) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404873) (lf 8707493781512778776584) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 927828394321764490) (lf 878307490117713936) (lf 16376463464) (lf 927828394321764490)) (node (lf 35737416622125) (lf 711652312061558808) (lf 35737416622125) (lf 35737416622125)) (node (lf 131405532717199) (lf 109959216431150) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856716849) (lf 1098981672298709000) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10330573011789929414664) (lf 900827139401121836) (lf 7010528451209908797478) (lf 10330573011789929414664)) (node (lf 105015777091751) (lf 6715371534432717832222) (lf 105015777091751) (lf 105015777091751)) (node (lf 12618104419557378146326) (lf 1008908577555513402) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 16846250171) (lf 8707655913298387664908) (lf 16846250171) (lf 16846250171))) (node (node (lf 774711505958748292) (lf 105564055699520) (lf 846777896827060272) (lf 774711505958748292)) (node (lf 4362592315) (lf 774711497971826728) (lf 4362592315) (lf 4362592315)) (node (lf 193520556802136) (lf 134154579705868) (lf 193520556802136) (lf 193520556802136)) (node (lf 3162411) (lf 7231970431693979353102) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178801) (lf 1153024868229808142) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 105564055994432) (lf 134152768061488) (lf 30239724216359)) (node (lf 4362592303) (lf 774711499985092648) (lf 4362592303) (lf 4362592303)) (node (lf 1013431976714764496) (lf 14966489108) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 110511187370117) (lf 3318163) (lf 107763548586026) (lf 110511187370117)) (node (lf 24741897609229) (lf 774698303832293392) (lf 8781587031169715273788) (lf 24741897609229)) (node (lf 13893165191) (lf 7600896322462261133356) (lf 13893165191) (lf 13893165191)) (node (lf 128108474212521) (lf 828740405888663560) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 26939175854093) (lf 1008913528579162128) (lf 16376512622) (lf 26939175854093)) (node (lf 35737416622097) (lf 756688305919426584) (lf 35737416622097) (lf 35737416622097)) (node (lf 8781650092016033906830) (lf 8053686318) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577312605488510992464) (lf 1098982771810353160) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 101715094462613) (lf 94568939421740) (lf 8560081975002093977638) (lf 101715094462613)) (node (lf 135802505322663) (lf 8264898036627138740254) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777815) (lf 1080966173204283450) (lf 1777815) (lf 1777815)) (node (lf 208914457788476) (lf 134152767766540) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 1089541) (lf 3506491) (lf 12349243412) (lf 1089541)) (node (lf 57727649128487) (lf 13087211596) (lf 8560226095687728234544) (lf 57727649128487)) (node (lf 105565935583414) (lf 819747496795750440) (lf 105565935583414) (lf 105565935583414)) (node (lf 1925283) (lf 15839420524) (lf 1925283) (lf 1925283))) (node (node (lf 10403029131) (lf 3178861) (lf 16376004656) (lf 10403029131)) (node (lf 90673421238059478307602444) (lf 79170474721296) (lf 1153035866567475262) (lf 90673421238059478307602444)) (node (lf 128107132035269) (lf 8855337969871575646252) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726059) (lf 127552476479496) (lf 15906726059) (lf 15906726059))) (node (node (lf 114908697059469) (lf 1080971123154092056) (lf 8781415881189735350308) (lf 114908697059469)) (node (lf 132504104607917) (lf 864774695634190360) (lf 132504104607917) (lf 132504104607917)) (node (lf 53331750395921) (lf 837769594302578742) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419347153) (lf 828740406157099020) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1532059) (lf 113260637044782) (lf 8560145025396877279270) (lf 1532059)) (node (lf 105565532782744) (lf 900806791724908574) (lf 105565532782744) (lf 105565532782744)) (node (lf 6510288969) (lf 1080969471202066496) (lf 6510288969) (lf 6510288969)) (node (lf 3195139) (lf 140753864065036) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221666949) (lf 3375433) (lf 140753864130580) (lf 13221666949)) (node (lf 101716705222821) (lf 131954482544752) (lf 1062950679075455026) (lf 101716705222821)) (node (lf 141300197744817) (lf 900812292504485928) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906676933) (lf 134154580000816) (lf 15906676933) (lf 15906676933))) (node (node (lf 9887797121270128132100) (lf 3408249) (lf 2097336) (lf 9887797121270128132100)) (node (lf 130304812884133) (lf 8855301925681393827856) (lf 140753864622160) (lf 130304812884133)) (node (lf 7181279307) (lf 837769590141796398) (lf 7181279307) (lf 7181279307)) (node (lf 131957302051044) (lf 8560036922513145774088) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 10403094675) (lf 774711505823563816) (lf 1044936279626416164) (lf 10403094675)) (node (lf 102816619585683) (lf 8855274908481676066840) (lf 102816619585683) (lf 102816619585683)) (node (lf 132506252353737) (lf 927841584434233398) (lf 132506252353737) (lf 132506252353737)) (node (lf 16577880243) (lf 129751768203276) (lf 16577880243) (lf 16577880243))) (node (node (lf 990895282450497676) (lf 927848737836482614) (lf 8707664936990316838954) (lf 990895282450497676)) (node (lf 138001528610987) (lf 8264979101420431556638) (lf 138001528610987) (lf 138001528610987)) (node (lf 1810635) (lf 1080973869785677896) (lf 1810635) (lf 1810635)) (node (lf 3375377) (lf 6272631653468280750094) (lf 3375377) (lf 3375377)))) (node (node (node (lf 7305658333200028598407) (lf 3244369) (lf 96768163708966) (lf 7305658333200028598407)) (node (lf 25841543503883) (lf 7084261372214724771856) (lf 1062977067757174888) (lf 25841543503883)) (node (lf 46734412161093) (lf 927836086473179180) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 140751649931332) (lf 16577781927) (lf 16577781927))) (node (node (lf 81605370723237347941498886) (lf 3408255) (lf 127556503011396) (lf 81605370723237347941498886)) (node (lf 61026184060943) (lf 6346391613663047041048) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939109294114897932) (lf 105558217064494) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131957436268774) (lf 1098975075228844040) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 10671562903) (lf 1008913530189774888) (lf 8560226089090658467876) (lf 10671562903)) (node (lf 169328817504276) (lf 1080947480969445400) (lf 169328817504276) (lf 169328817504276)) (node (lf 12544200349672429731860) (lf 7600959380553625829434) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 974903) (lf 6936741460621285212172) (lf 974903) (lf 974903))) (node (node (lf 352291) (lf 1008908582051905594) (lf 8560226092389193351210) (lf 352291)) (node (lf 4362575917) (lf 86867056361502) (lf 4362575917) (lf 4362575917)) (node (lf 794717) (lf 1080987063925211232) (lf 794717) (lf 794717)) (node (lf 3178789) (lf 8560054940210190172174) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335429) (lf 3391797) (lf 1098986070747938830) (lf 1335429)) (node (lf 127005875314855) (lf 109962102210632) (lf 8560136023695180660784) (lf 127005875314855)) (node (lf 4228341815) (lf 8855211866882985787432) (lf 4228341815) (lf 4228341815)) (node (lf 106994141370981130044981282) (lf 14161362986) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110512261243017) (lf 3473761) (lf 130853293113386) (lf 110512261243017)) (node (lf 59926403964941) (lf 7379472327789397770256) (lf 8781695117560772362300) (lf 59926403964941)) (node (lf 40136939708425) (lf 837764096744439852) (lf 40136939708425) (lf 40136939708425)) (node (lf 8855486620552901755048) (lf 1098956383530893320) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 44533509398543) (lf 774708756306296856) (lf 6494001601647080685604) (lf 44533509398543)) (node (lf 62125695672337) (lf 6715389545532692463640) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843434573) (lf 113257751363630) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419363565) (lf 1098986070345285640) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 119309428007049) (lf 1080958479508570156) (lf 1153019372282200102) (lf 119309428007049)) (node (lf 9076626847213796245654) (lf 6715389548831227346974) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827015) (lf 8265042170506912530496) (lf 1827015) (lf 1827015)) (node (lf 25636552766) (lf 8707709956493916209164) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 2483134469) (lf 3408193) (lf 129752305074196) (lf 2483134469)) (node (lf 57727112224777) (lf 113262784872526) (lf 8707908134668730171440) (lf 57727112224777)) (node (lf 1581121) (lf 837761894768394280) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 1004393987374891044) (lf 1876069) (lf 1876069))) (node (node (lf 11476787339) (lf 3342701) (lf 104465550524466) (lf 11476787339)) (node (lf 130304007577771) (lf 8264961079325340647440) (lf 1099009163713691710) (lf 130304007577771)) (node (lf 128107668971721) (lf 1008900880974053420) (lf 128107668971721) (lf 128107668971721)) (node (lf 16846250155) (lf 17180983304) (lf 16846250155) (lf 16846250155))) (node (node (lf 97316510998665) (lf 107212585238552) (lf 6936768495413189017636) (lf 97316510998665)) (node (lf 132503030800529) (lf 83570937151512) (lf 132503030800529) (lf 132503030800529)) (node (lf 62127843385361) (lf 8855301946572114755638) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419314353) (lf 8707502790911056789516) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12550627475) (lf 123156241842222) (lf 8560226090190170095654) (lf 12550627475)) (node (lf 33539064487979) (lf 1008893184392413214) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973286937) (lf 927851479636213832) (lf 5973286937) (lf 5973286937)) (node (lf 3514795) (lf 93468018163726) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617319431) (lf 3375437) (lf 97867541135396) (lf 2617319431)) (node (lf 128105521160357) (lf 6862873421732043227152) (lf 1153024870645727282) (lf 128105521160357)) (node (lf 141300197695665) (lf 1080956277062467624) (lf 141300197695665) (lf 141300197695665)) (node (lf 15369543845) (lf 116011631575108) (lf 15369543845) (lf 15369543845))) (node (node (lf 11610988683) (lf 3506553) (lf 127555966140476) (lf 11610988683)) (node (lf 8707655931444491223180) (lf 900799098364952592) (lf 1099009166532264040) (lf 8707655931444491223180)) (node (lf 1053955576127045770) (lf 100061195714606) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 130307833233580) (lf 6936741458422261956616) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 46730922074131) (lf 819747502097350696) (lf 7674692301558441803812) (lf 46730922074131)) (node (lf 837769598262853778) (lf 7600923333064909127704) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1080987069898670280) (lf 1080963973643927606) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16443654372) (lf 6272631652368769122316) (lf 16443654372) (lf 16443654372))) (node (node (lf 1288063580369010710) (lf 1008913531129298998) (lf 7231970447087142141994) (lf 1288063580369010710)) (node (lf 9224227824150620029082) (lf 864777994974527518) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2056415) (lf 131948912214092) (lf 2056415) (lf 2056415)) (node (lf 3522833) (lf 7010501416418004992014) (lf 3522833) (lf 3522833)))) (node (node (node (lf 40133852274697) (lf 3424597) (lf 107763280150566) (lf 40133852274697)) (node (lf 129205167038635) (lf 8264852992934283558928) (lf 134156257788012) (lf 129205167038635)) (node (lf 125357748953282) (lf 94566053429292) (lf 125357748953282) (lf 125357748953282)) (node (lf 66528037642313) (lf 140753327775852) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113809185431687) (lf 3539327) (lf 127557308317776) (lf 113809185431687)) (node (lf 34637770743823) (lf 7084261376612771282968) (lf 34637770743823) (lf 34637770743823)) (node (lf 12322785372643846045710) (lf 1080969471201902638) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 131407344877774) (lf 1071957875511640072) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 12282159251) (lf 819749701120606252) (lf 8781695104366632828964) (lf 12282159251)) (node (lf 11437512784544503578662) (lf 1080947480969510936) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 729111) (lf 900822188109135930) (lf 729111) (lf 729111)) (node (lf 135805928259766) (lf 8781415867995595816972) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1400995) (lf 102262634995770) (lf 8707908131370195288106) (lf 1400995)) (node (lf 12685107373) (lf 927828390294700062) (lf 12685107373) (lf 12685107373)) (node (lf 1843421) (lf 1004399483054063624) (lf 1843421) (lf 1843421)) (node (lf 3326245) (lf 6936768483318561112078) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 8707908115977032499214) (lf 1335431)) (node (lf 1035920284480454790) (lf 109962102505544) (lf 1153024870511509552) (lf 1035920284480454790)) (node (lf 34638307647519) (lf 864783491727212584) (lf 34638307647519) (lf 34638307647519)) (node (lf 1876163) (lf 14966734898) (lf 1876163) (lf 1876163))) (node (node (lf 7379454317793297612932) (lf 3162467) (lf 12349472816) (lf 7379454317793297612932)) (node (lf 33538393350157) (lf 8264916043329066860560) (lf 1099008064067829820) (lf 33538393350157)) (node (lf 57729259970569) (lf 864785692092792876) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 93467615510536) (lf 1925227) (lf 1925227))) (node (node (lf 44533509398537) (lf 878304192119652376) (lf 8560036937906308562980) (lf 44533509398537)) (node (lf 91880723694654925561987088) (lf 774702703892070424) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 44535523123217) (lf 1080987063388209198) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507192074449) (lf 1153035862943596552) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7969822186296669536392) (lf 100066497314862) (lf 134152767979558) (lf 7969822186296669536392)) (node (lf 106115288719513) (lf 774706002426953758) (lf 106115288719513) (lf 106115288719513)) (node (lf 1630359) (lf 1008911876090331200) (lf 1630359) (lf 1630359)) (node (lf 141303419248833) (lf 8560226075896518934540) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 9463472261) (lf 3522881) (lf 1098968478964285460) (lf 9463472261)) (node (lf 101716168335525) (lf 123158389325908) (lf 8781713125362212110384) (lf 101716168335525)) (node (lf 1441187619047702576) (lf 7379562412976084877352) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7315693637) (lf 1044957720103157796) (lf 7315693637) (lf 7315693637))) (node (node (lf 7453250302387237781643) (lf 3408241) (lf 12617973820) (lf 7453250302387237781643)) (node (lf 103915460059277) (lf 837748701165731856) (lf 1153035866970128452) (lf 103915460059277)) (node (lf 8560262142083443769540) (lf 8265069181109560524844) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7584194637) (lf 6936714436824497684488) (lf 7584194637) (lf 7584194637))) (node (node (lf 792713258540826760) (lf 900827138461597726) (lf 1098975077107892260) (lf 792713258540826760)) (node (lf 1080961228892078224) (lf 8855256894083166552088) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 101553901350691461298454544) (lf 900819986669961270) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 9445818464107210014896) (lf 93467883945996) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12684796045) (lf 13087211566) (lf 828759099868315690) (lf 12684796045)) (node (lf 105016045559987) (lf 819741999237611550) (lf 105016045559987) (lf 105016045559987)) (node (lf 14564270233) (lf 109959216463944) (lf 14564270233) (lf 14564270233)) (node (lf 3293449) (lf 104463134605326) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10134560903) (lf 3490125) (lf 107763145932836) (lf 10134560903)) (node (lf 128104984289417) (lf 684626313834856464) (lf 855787295641944124) (lf 128104984289417)) (node (lf 1153027620231119024) (lf 92367030485032) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7449927719) (lf 16376291512) (lf 7449927719) (lf 7449927719))) (node (node (lf 11610988677) (lf 3375485) (lf 17181409340) (lf 11610988677)) (node (lf 26941189349415) (lf 927820693713305616) (lf 140753864851564) (lf 26941189349415)) (node (lf 44535388872717) (lf 864793387331960878) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584210991) (lf 8707628889501600137224) (lf 7584210991) (lf 7584210991))) (node (node (lf 10268876947) (lf 864783491928686632) (lf 1098981674177757220) (lf 10268876947)) (node (lf 8929061901273685835922) (lf 900803493458673688) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1080987069898621072) (lf 1080963974181027894) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2007268) (lf 7674584201973245181964) (lf 2007268) (lf 2007268))) (node (node (lf 105014032031887) (lf 864793393975787578) (lf 8781496949281563050026) (lf 105014032031887)) (node (lf 1548349) (lf 8855301933377975222302) (lf 1548349) (lf 1548349)) (node (lf 1728667) (lf 131949449314380) (lf 1728667) (lf 1728667)) (node (lf 3490073) (lf 8781388847497343172622) (lf 3490073) (lf 3490073)))) (node (node (node (lf 79791760605869319544422404) (lf 3359063) (lf 130853024677926) (lf 79791760605869319544422404)) (node (lf 8633913990596238000266) (lf 756683905322778640) (lf 1153025970828460092) (lf 8633913990596238000266)) (node (lf 125357547602052) (lf 819749695282135084) (lf 125357547602052) (lf 125357547602052)) (node (lf 108807751488355205487820840) (lf 6493884492663606050824) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 711647915559436422) (lf 107212047761424) (lf 17181573200) (lf 711647915559436422)) (node (lf 61026049777679) (lf 711652309645639704) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858300559) (lf 109956800512046) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856946225) (lf 8560136001704948105224) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1253401) (lf 864785697394393132) (lf 140753864261668) (lf 1253401)) (node (lf 105015777091763) (lf 1080947481506611224) (lf 105015777091763) (lf 105015777091763)) (node (lf 974919) (lf 102262635069498) (lf 974919) (lf 974919)) (node (lf 1693419988264484952) (lf 6936768482219049484300) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 88255274378863047984037892) (lf 105564055633984) (lf 1153051258388316202) (lf 88255274378863047984037892)) (node (lf 35738356244535) (lf 86869472346142) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843297) (lf 1044957718224109576) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 1071957875914293262) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597579) (lf 3522871) (lf 90169885884436) (lf 1597579)) (node (lf 26940786663461) (lf 13086916684) (lf 7674728336952530599984) (lf 26940786663461)) (node (lf 106115691405495) (lf 1008898681950552104) (lf 106115691405495) (lf 106115691405495)) (node (lf 1892547) (lf 14966816828) (lf 1892547) (lf 1892547))) (node (node (lf 2885787659) (lf 3178857) (lf 114361021104176) (lf 2885787659)) (node (lf 59927477723173) (lf 837748699420803088) (lf 7674728344649111994430) (lf 59927477723173)) (node (lf 99135754527527676485877768) (lf 900814488574951468) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449960491) (lf 103363220307976) (lf 7449960491) (lf 7449960491))) (node (node (lf 10035389090457605750792) (lf 927848735823216664) (lf 6936741473815424745508) (lf 10035389090457605750792)) (node (lf 106114751766697) (lf 8855211858086892765208) (lf 106114751766697) (lf 106114751766697)) (node (lf 53331750395977) (lf 837769591349788726) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507191877809) (lf 140753864032264) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3959676955) (lf 107215269134382) (lf 7674692302657953431590) (lf 3959676955)) (node (lf 105565532897448) (lf 8855211861385427648542) (lf 105565532897448) (lf 105565532897448)) (node (lf 6510288981) (lf 8265069192104676802624) (lf 6510288981) (lf 6510288981)) (node (lf 141303352131776) (lf 8781695091172493295628) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 10000375941) (lf 3227973) (lf 134152767832084) (lf 10000375941)) (node (lf 97318121824393) (lf 13087211604) (lf 1153052358302613552) (lf 97318121824393)) (node (lf 106115691421873) (lf 8265006128515753967656) (lf 106115691421873) (lf 106115691421873)) (node (lf 16443580645) (lf 1004399485067329574) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887652990688889487364) (lf 3506545) (lf 15570763880) (lf 9887652990688889487364)) (node (lf 130304007577765) (lf 864770298393133072) (lf 140753864523844) (lf 130304007577765)) (node (lf 8560262142083443769480) (lf 1080958476085788716) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315497005) (lf 8781388844198808289288) (lf 7315497005) (lf 7315497005))) (node (node (lf 936845489248256136) (lf 1008895937332641822) (lf 1098976176619536420) (lf 936845489248256136)) (node (lf 1466419) (lf 837753098675372056) (lf 1466419) (lf 1466419)) (node (lf 114912858284177) (lf 100061195894838) (lf 114912858284177) (lf 114912858284177)) (node (lf 9445818463007429755056) (lf 104463000387596) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 103364428988556) (lf 900819991971561526) (lf 8560081977201117233194) (lf 103364428988556)) (node (lf 103916399583387) (lf 7084387480700872769566) (lf 103916399583387) (lf 103916399583387)) (node (lf 614427) (lf 1008916274136907848) (lf 614427) (lf 614427)) (node (lf 3293453) (lf 130851414065166) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208351879) (lf 3457359) (lf 130852890460196) (lf 11208351879)) (node (lf 8560081976655523119240) (lf 6346391609265000529936) (lf 140750106329148) (lf 8560081976655523119240)) (node (lf 1614019) (lf 837764092583591980) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 140752455172156) (lf 15638257863) (lf 15638257863))) (node (node (lf 43432789811215) (lf 3506557) (lf 129755123646526) (lf 43432789811215)) (node (lf 34637904994343) (lf 79172890951696) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344237589254090412032012) (lf 1008908577555300398) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 110620845065368920025317422) (lf 7231916385199915925512) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2080579607) (lf 107213658619944) (lf 1098982773689401380) (lf 2080579607)) (node (lf 4093943829) (lf 900803496411463704) (lf 4093943829) (lf 4093943829)) (node (lf 1990867) (lf 864793388674187322) (lf 1990867) (lf 1990867)) (node (lf 8121147447) (lf 1153011673955860492) (lf 8121147447) (lf 8121147447))) (node (node (lf 999903581552459918) (lf 107214866579514) (lf 1098982774092054570) (lf 999903581552459918)) (node (lf 499771) (lf 900806792530427934) (lf 499771) (lf 499771)) (node (lf 9224371956932425629850) (lf 1080977168320561230) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3440927) (lf 6494019603950962294798) (lf 3440927) (lf 3440927)))) (node (node (node (lf 92919001325703) (lf 3490135) (lf 97867943788586) (lf 92919001325703)) (node (lf 33538393350187) (lf 756683907336044560) (lf 1098986073834946620) (lf 33538393350187)) (node (lf 13893181639) (lf 819749698234925100) (lf 13893181639) (lf 13893181639)) (node (lf 132506789404841) (lf 78074452492296) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 927828394321764486) (lf 900827137522073616) (lf 17181769832) (lf 927828394321764486)) (node (lf 26941189365777) (lf 6346436649659320827928) (lf 26941189365777) (lf 26941189365777)) (node (lf 8781650092566125297862) (lf 113254932774958) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722695761) (lf 1153024867827154952) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1261056275853262868) (lf 94568939356204) (lf 8560054953404329705510) (lf 1261056275853262868)) (node (lf 135802505339063) (lf 6862945487022662680606) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777875) (lf 1080966172667183162) (lf 1777875) (lf 1777875)) (node (lf 138004951548090) (lf 1153018271025725452) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 1026915284316102818) (lf 107215269298240) (lf 855785096081817648) (lf 1026915284316102818)) (node (lf 35738356211759) (lf 6715389554328785485864) (lf 35738356211759) (lf 35738356211759)) (node (lf 193520556802128) (lf 140751649472524) (lf 193520556802128) (lf 193520556802128)) (node (lf 3244331) (lf 7674692289463813898254) (lf 3244331) (lf 3244331)))))))
set_option maxRecDepth 524288 in
private def p34425 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a62a2cc5450a092ff63b38bfca8af119c87254538bea514aa20d44125c951562d3852d0bf516462c8859928a71084978545191ca238ca02542b905a20d447288930fb62244a1581cea89f4fd40af8895039e1f9641c87e4a89b1094978544b825606625fecbfd0f1d51261b8881b9196206aa23c88d288b232c3ea54438d6e4b5aa0dc435033e506c41653f7862a037c9fb5433a866510697b93fca7734ee40e75439a87250fe416883511ca224c3ed8891039e50f62dd85fca7e3100c9f89404a76b4ed4471543b905a10caa1cc3e5086950de28f85faa8231f8ca088436a4270bcc909543581e21402a19c16327b950c641a93c103a150be4498890a85b05241a7409b82be4f7204cc0990012026aa15c56f0bf950a62ac81530acd4f9e9f38438a84f0f6c3c253d387ca4f4aa12c6d70f21508e0cc80a500aa4fa2a10c5f5084605cc0ee541f87be1e12a0ec5fd1112506e47294198fb6238c9e2532d82e24cb2a0bc1ab01d2076aa0ac5ef03854f262d285592791207e41c881ea82710d44489411912620d2a07c3e50f091f4e2ac85a502be054c0bf87d10fa6239446d87db10da073c2dd8566a7974f2c436540da5d2502e9fe94099112501e47288e2a80b1d9c201878ea80705340e15401835a17d497883cf02da05cc1a94bfd88322ff29ffc88925d14ff63b3841b0f1d4fee212817325e14fe62dd8784a7ef30242a08c0ea7eb16ac2fe53f38f1e4fc647193ef91ca4fb64168434a7d71d9c20193cca7d305640ab8024a7cf0c245fe53e58be217bc30453e388fe12fa9f0c8db11b14f7e2d285590bd6054c9e453db8b4a15642f193daa7bb0fec0cf81cea7b7054c9e753d986820d8a9ebc8731126237c3c253d590da212646d8848a7a71e1498792e890df232c43753d18ab2167c9e7c56726264ba29e6c7850f1e23649e5c8db11cd4f262b3817f278f21b446d87d2a78b4c1c0e753c38f0a17f4987d30f11b14f0644987e2a77f01a408f53bd8eea4eee4488893119d4ee621a93b78fb64ed6472882ca767100485c53b1880a2ff29d7c16725e107de01a81f68fe302a49a0466980ea1fc446987b28ccf19a4333859aa75b1ab4373538383da19a49c153ab8c4e186c02c8216a753233c3ebc8930fad4e9e31e868c894319042508690a74b18f436553a38d4e02a415c8276a74302cc2ef539f8d4e09ca9cec7250c7a1984120868c915f07c4457539b8d3e0bcc0508268a7331984120936ea72f02841758268a72b02bc13a53938ffa1f9a9c8c1f10e920d4a420c88710814e3e9b587e6a71b0ab40548270a7170ab413b5389890600929c3c09f018d4e160f8801506a54d9631f9364a707019410c464b808e192a9c0c74506a14dfe35086c8836306c40d78024a6fb2394462537b8ffe1ea499f47a58f4a001a9bcc05f04ea186c10d43178fe2234c40383168f4f1e9c00353778df619da9b3c6af0bbd22ae46188aa863b4d9c18e52df83d64b7a3ecc1830f631ec43ec420383d6190c10153758c924dce0f5820288ef117c23b537180ca166a0fec1eb00820b140fe536f80be085a9b6c64d03ff07ac0ff48af82924d3a3d6c7ad115d4dae46987f08da3027c26d86d104d51fd60f580490c9e080a3d4c7a90fe9227630787ad11394da636386a38d461a942ef53678fe2234c40342118c5a0094108862d004a1db40ba8390a6cb1d143a75359846a07ac9b282010c22184c9ac53658012002c10b861b04e94d8e3538274a6c31ca4364420583d6002c102535f834e0f3a9aec1eb040911d622f80490c9e11d29adc1eb0c8607fa3fec8d30ff94d6610b801304e94d5e98b81c6a6ab22b43dfc8870f7d4d4e3de9351918620fa9a7c74506a94d3604f828f018d4d2e0f581fca69307ac024864f04014d1e45587eb91861faa9a2c6b1016a09da9a1c7bb018d4d0635682748da31b043fe88d3114d1b3636686130da14cfe0f3805305d6082a43dc8e50fb503fe2be87df119621ea07ec0fd002603fa99ec1f10346069c1aa533b809e19541054673982219cc65453398b0215fc0d29337816a177a056c5810afe02b405885dea66b02bc3538278a6672c340a98c68a6630ca406a813c909b22f4426532f8be216cc2a48606a65b03b499246958e5a1a4e34a86110d254cae18582ff19354ca6113821f1d754c9e00a800902b60702992c1a103b54c0e2f99302894312ac250859aa6471ab437453218d5e09d298fc6a90dc94c761e9931b8efa1dec31644c18356009225dc4c10b0612ea325c45f0c9611da355c1eb0c9e0812354c6ab0d52177a98cc4cb0bbe1aa428353178346069401253158b6e0662989c88b2623236c436530f91b6222a986c4c509bd4c2e82b82472139218679982471e711ebe3d78860a61316cc29d847f26024c1425f84cb0cb61a2437353078af61e3a982c5f10a764c0e23f8504a60311fc2f8853b0a014bfe1cd8b8a8ddb1ab413c46eb8dda186c37552fd83061f6c47287d0a5f7067c0e892f98f1e4bde3f1889311d90f361388275034e1abc0cdc6b10bbd06460cd858703210f2e1e685dd07954bd6329869f0dbd4bce1ec8434a5e306b40ee52ef86820dc2976c08f09794bae2d88774a5d3167c2f185fca5cf06840ee52e582c6073a971c5ab0bf1029e05380ab0bbd4b86313861325bf011410252dd82920d4a96dc1e303ed) (ReplayFast.packedGroup 6 0x2314200c8e5080152c620794af8ece1e3aa0ed41d0ade15b460154ad8b521054a0e54358bea11fc29f9434a9571d7c3bb54a9860a081c83354a78172138aa52c859108d15962ac8564a94719c433a8ca6a60711ec24f48b98e16232446588b88f5710243ae815f0b624c0c2004007800e221c3d5534183de4d02a50c15f02fd527e10f9096a937022c2a5813ea92b01b40c14c738eb21d7c2cd816b18e5523e0c89481832605ac1cf547989724d8e2cb819290e7224c4394ec98d2643fa3e7c8390f9d3afe78d8ebf04463b2242cc8e510b106160f7936282f706142b7817a98231064608546d82fe51a6a228830a89b2254a1cc837087550c62018434917722f445d542b8606101c21c5419905a10e2a01c069097d4c0e472882d118a1f4421c87770462060a608c20706e9303e29e930298171d745bc48d98eea0e2e1c588d898030c1c06e9431086d2ff69f0882e96f3105460148e38b622ff23f1c3db27851f562d4947888a7179ca36440191c61e3a090cc0b0242114c1f68c0118221004a2f8b79033e0f5c3ea875d082a50643c790e311ca23b43cb844d118a235c4498c0f21361e0c3f18701039e15bc3b84c0b8242114c1f68c010802517c5bc87d50bde17c42208c0b0c12057ca344aff87be435a229caff08a63004090840128be2de49fdc41507be432257fc45318020484200945f16f21f54605941902ba057c4728aff10d616d41cb942b0329302e090840128be2de40cf8c1107ea073c3f1875d112623b43c74453824210043ea85ef1822107c0d381c3029a1d749fd84530f2e303c6058c0d8bd630329fdc1210802517c5bc8c11072e2bfc9fbc5b102be2ff29f3d3a90ee90e2e46d88c687130e242cc838a981b1d742ac85a3291d1f560908401181a1f54600945f16f230449d8c5a90bce17f44448c0591ca5062601d2f9039d1f56090840128be2de46018aff02be303460885a90bce17f444688cb0faa05fc0a98c0a980704841f68401083e0e5c6018a7506921d448624c0382420fb40d381c32806303253ac5c90b960f3a2b3c5590acd1f6e2fa93fa82434f9c5bc812115fe057c9ef8c0a82434f9c5bc8c031822048460083fb25e620b441888e511961f6c46493dd112315bc436c57b0ee9048660193e716f20f949d89495112217c42da8607180a29d40d38509080205ac9f38b79180620bc41988db117a21b43e6942b0382064c05c806902324fdc090542b98220534a4053e7912217c4601840102e651349738c0107ea4f9ca1c4891a92a300c6088c0d0b52179c2fe888911222234472889311961f6c47188350faa50ac57f943916f2057c9ee817f180205340d3949f038550e62008173293550ae60885a90bce17f444488e511c610040b5949b16f250e4a158c00a873304460185a90bce17f444488e511c610040b5949b16f222444498835034e50e4a4fc3d72761526e2fa949b25cd50ae0cf8c0307f64bcca1585e3181550e6a4a9438a7cf4f9c47153b78eba0ff49f94c07a76e10e2602cc11265e15346028693181e301c366866f0d6e43e2a4ed3b5086d526e608949987ea525e3ae878ea92b300c2f085ef181a4f4c60553b1a76210d2a49c08b262952462f8879728d5523e2b3886d10e6236c44988c711ce237ca46c7710f1a1bcc3c05381a62e07025ffd311118d252604180790049251e2fa81a103b64cb4074812b27d2064a2dec75d27991006608894712922ffc3af84010b7a0f5c1f68c0106824f0c606938116f2058c206819f29114e06a1183a3218a4e0485553c38b52179c9e14bfd82fe4ea497545bda91a30342f78bfd16f22ffc6089441033a16ec2de93fd0386238c0a68c0b11ca168c435856697fb52345fe8c0ca91b30442d485e70bfa224444988cf17fe522e3af8774a9130dc4a43c3b51032208e46d8822a90b15642338562a90700dc06c5481981651f62ac85a30bd6159a40bc8e5102d51de43688db28df231c3ba5245868249125fec949128e1004a118aff18222ffc3af92eb17fa2312a11c5ef034217d40b385b525ce4c943048441088a0714a1181c2a873070ca01c14d182216a460593cf8ab2178c9e7537d8eea4df440b53efa80e23129d9c47b10ef239443b857c981317c42a385b30c0910065ff8c11180651dc5bc81630802302457f83a50b624ecc9f785ef0852069ca0153ef981251f29f3c3db27dd3026a1c8c0d0be216d42f78bff180651dc5bc86071812303c608875f27ce1dd42d68c050a920e7ca4053e788022324465883127cd3026604854d0a8251baa1ccbff180651dc5bc840102c630442d49438a8ff0d6482853d18bc64f42a3bcbff1822300c0d0947715fe05842d8947f0bde51462019403a8a2500aa40ca751806303c19e8315212d51fea3b947d874a51ee3ce90c6906f20e441b5403905a1f4421a817f07ae500aa3bc5f518062ffc0b3932501b651dc2f785b50c12181c604879aa8f34ef497454778f3a0e7c8634c098a1215042a38c09180e301423d84c5280a13bca3ac8eb10bf22f442f5473918a4baaa38c06f0305510620d9440a8df29d406f8c08a5df1d7c977546d8f1e50242fe546b8a9a182aa34c5b515fd2ff647288e317f9519e2d694658cde1ddaa31c41d2849506620a819f2831518620f83ed08a1517e0d094208bf3169c29585f8a8bb157c2ef545b80de)) (q (ReplayFast.packedGroup 6 0x17ecabac88d2ae7225cab8c75d0ee955a6877907104464162ab2c85f111d537e0b3819898e7325c2f1859f192631ccab19311118e327458985b70b3e5594293850d0ef22a3464a866d29bd31ce58985b718e61424ab44c738bc6167c64e8b130b6e064c2c685930b2e31cc25c877508ca1d5a972c40d033e4b92ab7c0d9038155b60b494f489e71b5427984f10af216fc0e6556b8daa1e342bb84f2aad3559464e5567881a4bba4a3c167128d55962f1859f162617eca75888d029a225c0c9858d0b26165c6398774aac705342b3556180b20972aa4c043014d11e623c95489183037c460555fa8ee159aaaec415297d556e0b08180aab3010c23955578e924b72aaad4cb0f0153c605c94f0aa6f54dc475555389da51d43c6555182be037c0be952ba88a54aaaa7c1c10392069c1f9554d81ea4c92aa5c0a501b151662f781c48d37054ca2c9428800f1a6c00354298bd650a2aa4c0690979541e0cf9506aa8f015404955418eba5502a71c0df29c5551642f87e0aa8721b40bf55418daa1e329e3d3c702f5029e05380d8aa7f501c9fe553d82a6238aa9dc4cb0dc213faa9cc6990c6219e43608899114154de42f84f0a56f548495b55358eba1e32a99c0dd083a4be40e95531a7fa4fbca7c53a9aa4e4ea4a55552f8072024a9ead3d50ac554b60579340aa571f7c42e94e2a99f533c2b1551f8836547c9fe46a9806e0364009809289fb1aa427e84ceaa53119ca8d552782c2060aa92c75d08a5548e23d84ee910319dc44088a0aa4300f423841758bde4cba0b7c17502dd547e476951da782074a640c1a71901546e2f192e926274c4c2b1551988ce159426e951790aa21c2a89d32d024e032c0689512aa2b13cca3a8790917f1594988888b0bf51ebe3d788be828f051c0ed53818bde4e02a89d3252a2305b4012550f83b606b4213550d8d6e1c2299dc58726491d5e5ff85628ea31d5c30a875096274cec5898c97193a542e2d285eb28df159c9e493110af651baa84c5ef0c0d541e2068c02891f1d7c2d285590bd653e446288c710ee4c442478562aa0b11ec26284eeaa0718d496d54eb8bc653262fd93130acd531e0b6814aa95b4f5424e4007800e220aa2cd3c702f94f4e0af94ea8d570124355539f90f622243005397898a13b299dd33b192d4e2e36a84eca6f31904237533b82a62c4a995c1752653016c2cd416f82de009298cc50f0d6e4bee26e84ed1823216442746d18c6e1b42605c5e7298d23962f393d2879b07bc1e648db8b6e532246ac19f1815234e0cf94ac91971d9c60848c98be64c62461c0410d55230620a92fa917b17cca2c41f78c7607da459c1ef26f122c60f7939e915307bc9c548a583ca4e5a44dc2252651224e183932a907308a499d420b83ca082a104c1e5041109a60f3826884d7079c135446b88b611aa236c45b08d9158e2ac8562905320e44144815907220522e0c8930b8121e644988788f6b230c3da488191aa22023d3c8d50f4d20f646a883c8fd323543f4489991aa22a242ac8bd10a91f3645e87cc8ff7232c3fd489791962322408c8cb10211d0e46d874290fb236c43e485191b62142407c8db101d201646d880490ff239443f482191ca2082415c82b1165221e41588a490d320ac43448439056210a23ec88708f91f0e44387c28f6f221c3db460f91a6183a3d2c8d30f49221646988b08e8723043a1460f912e183a441c89b0c1d220644c860e8b8322142e0487f9102170243ec8830b8115f643e857c90f321fc2be484590f215f223ec84508f954063ae8b79833e2de2a7fc655041b079410654fd834253ee0b381dca9f31d7c97554b58b6e52d2a16c1f128594ebe2fa93aea737079c9cd539583de4e529b7c1ed26dd1fc60f787f0a65b17d499653258bea4c9299ac1ef26694d3e0f8934ea64307bc99046ed83de1bb2237c45f08dd1d2e2af874a829715840a5420183d6080210cc1ed0431086e0f6821a84e307bc138460b8be2182a304c5f10c11181e2f886068c0b17c4302421783da085a10ac1ed0429084e0f68212899f118c267447188be11c2239c45f08e514062f985008c1b17c4306448988c2122213cc1ef04f109ce0f7827284ef07bc13b427583de09d2281c5f30a0513fe2f984fe8a0b17cc28245078be6141a1aac1f106a90d5e0f8835686a707c41a9434f83e20d3a1a8c1f106a14b760f892dc83c317d40f041db8bea076a978c5f525e107762fa81dc83bf17d40ef53a383de4e8a9ccc1ed27314d160f79344a6b30aa49ac54f781a2032ca7ac02527d205940c9546b8bde17c4a3554f38bde17c42d985470c0d53c60a681c0a9df178c9e452e78bea4b9aa76c6cd0d6e4302a75c15302fd53a6240859aa9cf119c24e54e58bea4cb40658123004a05b499254e3839a53862df84eea9bf11fc29f84bea9bb00540ad54db8b56060ca2392e28fb31f6444a54d9a7de1dd2a6bc0370121535630e868ca9a7054c9e454d181960092a0bc5f5282d533e23284b891571b0441fc8ab107d533646f88579126215aa65c87311bd212623d930d093a212442840ed81d203b401254c98a96022c0c98597097d531e2d494c2a98b0e2c3c24c0b82be302aa61c8d90f0953064638770a97f057c0e754bda88a060aa5dd3b5087152e6338875d0eed212e465884aa96f15b49f954b582ce022c0c954b38eee) (q (ReplayFast.packedGroup 6 0x1d44028839b07da053401f815b028a0524a2983cb2a620accae3d0d52b8e42caa98c75107360e54afc90d507d231e4a988b9a902f05240ad4051872a0e6c0a680510ea2205caff90e0902f203c20d8afd2b6e2fda407cb392b6e3542028c39b07da069c21081dd02da056c0078011007e07142e485ef14ea500440786150c3a01442d2881680a3053402855ff888a57f63a8910aabf7432422290d6abf31d74af255f78b4657d62f4955eaa6354c420d95f5163515962338564abeb0fa493a55f3883610746674a3596da3534a988bf2946353643c7489d8eba557a1b1cb6d1a9a05841b140519bc616ac0284817872a4b74314861d0c2a07c40a68050901f0e6c1ca92dd0c52187430a81f10bde05345b88b750b3e01421b9c77506cb4eec2fd43638eba16c4aaf8d4d146a28c4a7c88c5118e205ca03880f27c20dcc3c6836306ca1e0432b83e90c724b6c34c889cabe31d1c96e55ef8e8a4b72af6c3cf26420f2aaf5c00b04e957a61f485a30bd6159c43a886f102a23741b382950f11578e1f486bf252d56de2f595b72792057c5de55dd8bd656daae7c4672b3d571e1ac9060ab8b1504305555b85720612a24c5bb1805014602886598bd617b46e8405187360e54ae295c70ea20e6c1ca805116e22ce43b3856710d6501c3c78419165d01461ca80511aa205843b3865904f6556c19f8d15083251243c7555b9aa205841f681a72bc6573a32cccc107d2556c32c8786aab70584aee88de8cb31afc6e8405187360fb40d38395043a1564a14886b10ea21bc40b9407102a1ec446e87850f020fa435a95cf067e05241b2815b03e618e4013803f25b61f9c9b595e918fe0584aad876706e621dc028878f0f1a0bd432c820aabd30c7c16a55cf87a60f3c1fa878f0eb21d9c3a58c7f04de18b2ae2c39b072a4c6cae2880d901a571ea1687512b8e0534ae785a50bd650a443788dd283e56dc69355e7807e056a40fc81f11dd20360a6875d101a57962d195c98bd6557a406c75d07360e544068b331a4216c43ba88c5118e501c9f095c8abc723a4a22817e901b1d740a6839b101a2d0c0b088e2901b4f64a5894071019578646e941e902721cc40955df88ce43aa44ec89d0fdd4bbe20792eea7b30f7c9ec55dd8fae05faaedc5b30c115766304843d0b0e0772aebd4f92bab4fbca5855d3892e43b2ae8d4b10ece103ca2455c796920f7cae348d991b2507aae2c7512b89573e6c08d512b9b52c420795cb82c20d043b39448ab8b17742e495c4ab93507ca5885ed1a7d5126a2488e8ab8f2ce4207834124a610f492655c5a216112c0e155c39e4239fc0888fb0ab8314c42ff55bf811e0e640b59314ab7b160c30255a7ab4e12daaddc401111156e6036817aab6f05849e455b58cc2086aad9c00b012554662d09518ab634f843c255af815e0092459c0af116556b620e8c68ab57104c3c755a9815209d2a6bc05929ad569e01e8476ab4b118c2ef55a3a9f24eec97455a1992e31c295dc41d2575564e2f185faaabb160c27f53a980de19bc9d454db88265092a46c7670f1e10645c6541d882e4aee06e81d2993b1ac405a82749937206c47493fc992f067c20a941c992b1924343c04126b91a0634086870c59220e441884108d5324e03694b9119e1f5c0c14c918eba5232640c0b9038d31ce06f811898c3037c0e64c11833e55725c9c2010012085a589c15f29b52a3642187ee835706ac07981da92f312242cd4893962631cc2da889327c925de0b1950691272c4c6088b9302ce325c64985e918e616d44bb89790bde06849928607128e32040a68c9d192e2c4c63985b518222e4c0b385ef03424c944bb89790c0e251c6408159151a324c2f4887110de22ec46e8c611126324423884672b26326c2a0871b0ea2325436e92ba91272c4c63985b50bde181c28494f30a76326c4498c950d6e1b643844c818326070401b954a9823324c64b8c11029a17a45898c730b6a17bc3038c81192a14ec2a08c911936168435b9555aaaa159a640c5e9190232762b385a31939553e46b8780990313145898c730b6a17bc303850910d6216464086b7193615342a38a8d1922407606f9522990321bc46e887110aa2c4c63985b50bde181c28484e30f1602e41eb83df19020712608cc97192617a45898c730b6a17bcaa78607017240742b585a1192214ec6088c94a03b2c4c63985b50bde181c284954f0172325c64985e9203a325429d85411922326c23386b70ac6545c273501d962631cc2da85ef0c0e1424aa780b9192e072c64984e90ea2567c2338c91265e151c5468c9b0d9a037c35b901d014a036400480f8ab3f17a498695170ac53046262850918e64cbc2a38a8d1936037c35b84ef1822138aacec85711d9566e5ff8770ab33225c3bb48798ef221e44674829876a20a4470559782d60662acac47f09fd564e35b8780ab23022c0c845998b0a16640c9558f808611c2ac6c5990329562e06f81d0ab1311ec9cb48bf8bc6167c28f8467117d561e0778024aac7178c2cf9562993319d4a554c7398e6324464c8c970bc6167c64993138a3e119c98985faa9c711eca71558581120642ac1c167282e4cb49f4558181120662abfc3490e9555f623392b2aaf71a242a5832f0976098c02395798c9e11daabbc167264931ce5898c9918e6022c5468c970bc6167c6498527193a) (ReplayFast.packedGroup 6 0x514c2109477037e17240b883cf03be0f441a98dd1015e1854311802501ae330436783e90d7e434220bc007072a0e6c0a896031aa2248c5fb8741082e34523a0c76708a5001e1ca839b00a2248c003874116721d440d383ed205206fc2e48789281a2bf23c4cb69125624bc0d383ed28a61084a3b940102e2077c30a8623014a009406b95d916411d0602894e286cf0344a6840079246178c2cf805107360e543a8800702a650a443a886f102a23741b387411a4d0d9e1ef93d920820d9c3c4844907e240e414a8c7e800f2ce45a4800707be494c21e84452539494e5a48b390682494c2058b2e92470544028839b072a248c6aa8b752bba378c0a995b6abbb378c2d28153148629140d08751285221d440a962507da514c2109477037e41040b881df07d2029466180d70049576636795e2aacf1afc51a4a8d951a11aaa93c54b0281531e0d494c6a4a74b9c929816d069d20762068163104e067c40e93c103a951de0b69452946b1dd41c5878a92470544028839b072a28d459a892315f20d845a2839b02a201443a883ed034e06fc81990d506be0fa48308b1d046e091c1599079214e2cac16b909092472494491956728ee549c5a2556783420fb42109453037e1d440ef817102da40cc86a80a5004a0d7c0209060946b05440288395146a559ca718a33146e2fcc0d383ed0842514c0df875103be05c40b680a5004a435406b83e91979559ea718bf32c5e35f4a93c75107be42cc86a834f087a54460b692e6aa0f06840e154e382a61d448194a35839605441cd8395279228d2a3bcb3506822d12a20c67927f701d43db88a2a75313e42aa538b898a13c2972c353079d0d86413836125c94ac60b895109a8f1484262847b27152d6e2d185ad16b52ede36e8fbe966716cc2a484be95d716cc2a4860c925b131443e47698d6e1e1a180c5b30a8e18320aac46721d905461cd8051060205440aa88210ed124a6a3b8562904f058cab348218ebe168c2f588d88ed357642f790290b461d7c3b48aed101e1dd23b4c1532bb90556180815100a257642f7902907360e540aa932f29221da45e28b431afe35a42d8866f2956203ea9f88c48ed31d442f795d920520d0440783df0ed1203e2f785f1089610f430586090a8615fc4078351069e188c3a4801b1023068c26785de901f0d04b1c840d24a51da60e1924d03460d3a0aac39b00a257640aa85ef20520c040a88af70b622f142e0c75f2c45055618080510bde055422581c3033a51020aac30102c605443af80510bde40a4aed81552a0e35a21b0d3c1103905562f786090b3a182c284830102c605440289029073605545a18ab700de549c3e8887b10b2538c6bc95c5275235fa0aac30102c605443af950682a305441cd80510bde576418090291b022fdc206819f06822dc4b06876706e220749e094be82a30e6c02883010ea217bc81495d92c86001a051c1a30385001e2ac960d125a24a45a48afd0682067c20685eb07be0ed441288271042204440d93c10b82235c9ec836106da0dc40ea878902aa05443b187690146014c31c800686030e541808d5107362ce40a980512bb2203a180c0512bb217bc814839515d634845db8301088a112c9fd4301872a0e6c02895d915d62ccc2d88bb70bde40a4690819f0c16576c69b92b1039257a41fa8443199e5914a4880d5024e150c6a78c791a8e0f7418080e31fdd5916599815f155a073c03792fcabd30e541cd8b3302be1154195875d155a54cc66752b18bde57645db90291a4210f43a892b0abb317bc0d081c308965762575c0510bde40a457552b1882a4ac2814c1a707da070a598d02906b2407a575c05107360e543a88aeb07360e54af48b312c87054c81955e987360e541ef93c92bd2590c22784492539590e1ef839b072a590c58783f121a9590e1ef85ef04f658ec0e181c9242a06940d1834f249a0d748ab804129de4d7494b8613050609dc8ec563b8896442aaf4d04108920fc481c95e9161d4f260a993c895d72ed457583df02a6410422483f12c7640e2b20c0d505a958fe1ef93c2ac7b179c46c5639ac722f12b1dd5e9171d4f260af85eb279158e61a09254aaa311ecaa856378bd64f5e9eb8566ac6b04042a180f6ac671d7caf256318fd61ef2b17cd7d06823532b16c5a52c5717aca1495e190de5782b14c6bf0f0d204e165933505a920362d2881280a301441cd83951019589e344854b097558969ec8d8490274f644099428ac47103c518561dac3a5894b1191b9053a3d8ab12c27d05260a447b35623850a0a1c7bb561dac3a44bc7a8828b22355876b0e8f4f052e447ab10c27d052a0a448ea561f850a0a24908561d850209fc7aa54dd80125372b0dc0452c3319349ae56178016006c0ad560b8b52582ab0ac04708ed55460379550ac27206c47494b0ac231e4cb07d4090bf558360b1816115f9582e2d185b116d958262f48566894712bc251859aac0f197c32e859aac0b178c2b34b5d8b3e16942d08b5cac072dc42d58de297ff2ffc2b355178bd2138ca8b8566ab77167cadd5601850a0a448e255bb8ece54c6add85faa9df1924164935c8e830584a7743638bc6557a028c75100a21114885405180a20e6c1f681a7029a0e5410e9531038a17842f78a75067e4b740a4874102b6009cafc875d06c616a49ded3bd0bf957fe0b0817eaa63)))) (q (q (ReplayFast.packedGroup 6 0x1894230861f0a865c6a88cc45f08c2187c30b85b30a9212dc25c808d0d193c6e23386bf1f293afe78d8ebf045208bc88c57278efe177ab92c5a10b5a28fab91d67b2e43222cb8fd3e1283d5c7696092270dee4b0ab8dc6e709fd5c6620d92a8ae2f1b9c283565d849208028d8c6d50dba26ca78dcf1b236208848b75133acba290288bc5e32a613b1e2a5970a91373ac4899889b222e08ac763571588be11842db84bcae270c9422c571183e6595414f9664878b0f142ef570fae1a472c14a91b6ae1b09f41449204ace359c416652ed8b6e117c230868925d9562e20a958a941b5c34286851f14195c3650d851314155c2e22f8461011616dc25c46838b6e1a0ab84cf751f0a0a0c7b251339d623b8c8998221230d5c1e12596e2ae0b0abc365513b868244eab81c9f908ce27fa454c0a911515c0607584cd0a015bfe2a1860aaaab17acaaa550d8a525432b7ec30f0d721c22b7dc5ef23f153ae2d494eaa73f16a49cf56f991de1e42aead5d529555bde20d841518e15bd6004801301b137aeb6d8deaade7010cb78c64708ed5bbe004800b020139c636e8cba9727198411a86431725397e36e8da29c7b09c4139800b2dcd38a67388e5f053e38f2706ce1f1c520a7c706555b83e207bc1e948398152556a0f2c1e51071535e09783329bdf04bca6b4deb9bd637bab76c61b04e95bae2e885cf0bea5b741e756e9a4a619dab2dc0412cb55b9e30982009c23384470656e5815209c2708ce1504fa3842b71c6432dc3010410056df80b204e2b6ec37d08595b6e3308214adb308b41498120adaf19841be8214adab067ca5f56d38c860944b68c03b040139162048e3787fa2f0a6fbc0750f6e1fb26f5cdeb1bee08ac71b4deb845a37aa718c721274d37be7188def045e3912b67c69d04d1234e2f188d29bd708c46f54e3f8cca0852717c05f042537b66f68e3f1bde08847184ded9bda087c1128dea9bdb37b41158e2ead9b33a406f8aa0ad971a6436056c989d64bd2b63c03901295b1602c8216ad87016410956c180b2198410b4e41ad825b0c717822d1c815b0e113821f1c6d5b067188e45044638fab5fc105017d5af620e841916f925de3b38976ad77169c6c656b98bce325ab5bc7ed0f7e02fab54c04f2d515ad611f80592d67199410b420d809e0832b58c69f04d15abe37d96ad8ca619e2b55c05305ee5aa632b820aad4f029407c56a58e361baab51c0af0dd95a862ff86010b7215ac27755938b3e564ab4fc6792d3b221c3fc569b80aa03e2b4cc66526dd4abe9c98268a47b02bc02f8100a3f316d430442e585ca486c8e182f12479477e8a6926b045a481a1b7c413083a2e42172c2e5255e0b748ef42e585b20b948fc436d86de15ec1b640c1806211ac9a980c0ad2f00ac96d56958c920ad436756938d4e0abc9ca53478c725a3c9a386c0ad23194c31a92ef2d1f00bc96d568d895211d2b45c0d5037d4e7e06f851b273e0742b44c6dd0f215a1e23d851309dd5a1650f8a1d00495a0e2da8194a48f45241ae9246ad031a84363567f8dc6121427f4c738a2231ca341c08b11b6064c341859708ee12e2b3ec5a70a2617eab3dc5a70c0159e60b9842303c159de28c86d52cea1e342b685770bf65594276567591d623b442f942f09da15ac2fd56739eee44bc1509210ace309cc13c80a905a912b601e8641095a11cab37c6a70c920ad4365566da202429438090faacd7081c20c9192ab6f1d74adb564f864e1b9a760c67502413ac6760822d044e08c47584ec1ac9e08bc1118ec0a947528cb359216ac9f593c75a566ba2720a747bf54a3a94645641498f92a9470a4414b8f5ea247448c8e9915104fa483a891d4a304fe0a4489154a3a2660a148df46738242528c3398cc4acd300e404b56679e9a0a748315655acce59547b382891ea959561479654accf3e3c8a9828723a95996b32828b053a4492b32cf6d050a3d6ab31c28f2509598609281330a01597e38693a6acbb29143378a12acb7192410054c98b3e5322b2cc96f068225cab2bcf37050a3ccab2ac2a1223d594e020934aaca3001c1d151378682323a894d12922e60a0c89b436586ca1ddab27c229221d5936124934aac9736141a08d54ac93192496f56478c9207fab22c65d0edd590e3c383d729c558e62f285faac5f179429285faac4f228c33c562583da07ac12f56238cda40e2b06c1630ebe16a420d9449a892502ea0585fcabd3069c0e2559d898a1b54271959d0f19578e3a295dd8c8a1d3aaecc5c90b960f42adbc77527de1e32aabc59702e21404a77c4cd0049539635284ce8e7709d435686a70e75538e0d081c481db544407654d187a2555c1e540ed81da1306a8881e103be05c4260546f834a068c042c08500f600920e4c04129dd06fe0df85cb0391500605280faa7b303c409e813f01a253929c7c08d027d4bbe33c9253910e1fba85ac42108a9413e0d681dea073161c2cb84bca04b121c0778500966318d496d938f041528f60a9946e9257149459f49238eba1f5243ac6230ea5207e0469626902b1d741b147898f122cc41ae835b20a51e2681290ad06be413a20bc3f514610546a58881f25dd001e1cd8151000e582c49185e700a355d42fe4007800e0e540288d51082e1e246c083df068220541fa843d2bf52056a88834f215a112c85a4789834228f451f83ed2052) (ReplayFast.packedGroup 6 0xa4489554958fbe5114a4a405180a25fe457c875d2ea22fcabfcc0512c4f589c59557f786621142595d60b0eba28c420e8b2aac4f0144b1357f5a06641841af90d4afe74f9c0c156278eba16c43ba88c5280e525c20e94d31a21117622e9626afe30f7ca615561aac2098abf7c3f12d151e2e1f8878aafdb34740378aaaafd75f0ca0f57e9af7e239ca4b57e7860a4902028c5e50b520142bf2c4132a615f8e361862caac3558404957e1882a525a1f0c3e12c515f7e293850d15ad5cd635f9734afbb1afc05e84e2afb7560ca5a41458342051497357d981e24c920a2c1df014a0512aa1c5a90bfa223444b94452a855f5eadf9480afab2234be9c89729155f463af85a90ee95f3e3a8879924e15f363cc95fcaf9711fcbbf57c9806e11441c8812f047e016404a57bfa7c24c442f685a30ac65efcafa4a118d7e2842be3c64d0e9d5f160a69028af87235c20a97c1a80e525aa55d4d3197d21fe2f685a90bfa1564a55888b27c222242f6819f10fe5efe2698780af7b016410d57bba7c25ee62f686bf0f015ede04585b7037e5d8ca7b57b58a125dfa6b6cd3b06c235b2bd9c4832efd5ec62f293f4af5f0e541959460af5b5284a2393f4af57069c06a83ef03890e2e1c58772af530f649db4b7982be2de2bd3d3e1281d5e9620394bba976525a3d7c6d92f461ebc38454d3aea215eca6957a38db24e2abd0cbfd086d5e7e004800b01ed4f8e2d9853b27c5301e06e8405180e074abcec4c501be0734aa284ee917322e43bb579587b61da45fe843aa8e71d74a3994072f295e6e1f1830d08755e6620493f282ff05840bf953f0fa1534e2f494d2af2f23143ba44018eba102421c840110595e562049496af270ff4a5d9744af231d742f686b70ee25e3e1c58780abcf131423d975ca70307bc9c080a9004949460e195e70389492e0d280cf0389471e8e391dd24a20ebc93951c7a49647541d591c6a4970ec41d6924aaf1b11842ae859a9023006c2b088108bf317942fc40d3819a034c012556d8b0e55b2bc5c24f094e012a894d1292f160a5413e91f4af1748e414491c2af13184c30d8690af0f05940a557858afe16340ca558d8b0a5632a40c5b701165204ac8578383e207b41c757818b16157c1aa838ea6c7160c9b157158906019aaf0c08b2bc25c52bbfc4bf097219063208476aefb015401b8094aef716dc0c98195011e0e7abbcc5a30ee95dde473882307695dd630486070a8e1e6aafac5590bd221f2a67c5ad0bda119c9ead3d509351de62d195f50eea053446381932622165ca6747738ee615b43bc57738eba17b41f293ccaee31b54bb7c7932edb51d49c547578bd2168c3ab576b9a6e0d846b447578cde119c3ab8778a6fb067c43f48278ebe4df4413576982d60224bb3c3990331588e2d185630ef21194b1157658b465552bb1c1690102064abb0c5ad2ea55d6e1fe83db2eb521d63098874aebf1d7420493ccae6b17b42d485fb11164f84b9a575d8eba1b54aa9575b8eba17a49e657598b6614ec30357578d6e1afc5cf575587ca530aba9c5ed08ce24a2ba8c5b102a657d2ba7c1e103be161c2e58606ae9b160c303538f8a964e3aba5c5430c0e160c2c385012e93176c0ed45658bd215920a2c171028a00929a3c2a1268d20562d488148ed317b43b4469b8b4a1a6aa4ac5b1292954a62d39528ae0b16c4a5c44fd8b8e13f2a8fc1632a3d30062028c00ad2b1a9cb8254c98bc65322b0fc6a72d29580e13e961eaa37582cb01541d82c65072a55c59f2a351d0e2d894aa88fb156c3a1445d88ba11f2b7fc5ef2dfd37be11f8deeacbf196cb2f564d807659325adc5b116b550a6057827083ef1694a1441e383c607da9c6c1ef271922c615788b0ae8f059ca29574587fa525aba1c39702d65a0aa77c5050a06121ca7757418bf214ac44788bb0e1513f605884fca9871d74a6152fb898a4bea98cc4c50bda4c62b9fc1ad03b55cf60b38199282e2522b9dc4c52d0d59061929640ae730f6c3b45713a17210c484b564187e2477e06a82d0942347a4914827f25091e2e192964084c30984508475587e25c4a130c6170022118c230801f0c3e00643aa83f1064a035422881bf0f1651840d38421038a086c2f7879904c24dcc16a870f0e4e13fc080813c84c30224130872d02811d5630b80110c3e00649ae875501125614195825b0f16518410d4755abc2185c31286cf0c521d548ef83312e6649ba8efc6170c4a1b3c8ef812112be1afc93751df8c2e00449ae91deabc3187c30b86911d8e1a32508c6290c2e1d54938478babc205341f48a1113ca5ce42f5856710de23743c586bf13bd28460a6973b147e28442f68a1e9423507c46b88df280e50bc5088a370bde16d43038543292228acaa08a3a942316a42fd85092e16284428f8a1eae7717ac9eb97398b3e168c2d08a45143253cc88c57378b3e58daaf0c14d2bc226244ba83df2e715786af08625003e09e4008861707e25cdc19280d505964dcc04481410e4e1b1aaf0c625003e09e400886172bc20fc419280d508b20b2c1cd9372abc35bec0a6898912ea26342f1859f2bc2159ab9cc5eb0f0a237c43985670b462652b9bc625003e0c9406a83f104f20b42b9ac5ed0f015cceb9986b70d7e2642b99ca250d722602b98c8e72e5f4f843c0572d8d6e5676287959cae5756c4473572988c6)) (q (ReplayFast.packedGroup 6 0x176c2eb81bf089e17c498f80a724ce062404a977d00b6141c2cd8663248e1dbc30a9373208b1adc8225267a82a06940d185b5032605a4ab6932b270218646b6c6270d8e0b324b1c75d1ada5d84933495badf661142259415034a06fc227839b0f2e17bc2da860702ea5fbc09880d10d264d2c0c9931f2ada07b444d875d12b65d844b14c55abca3152a8bc667043153b630b861f0d19491e923876f27ef18449fb532b83d64dcc30b94f4a63f185c9b98788a59f187c314876f2f1945ce314862508c65c9a8afc6170c3e1a2a7dbc463099a4fa27c1cb0711931adc956431fadf61e5c2f785b50c0e17c41cb816b2e8606643a8815911920fb40d3841f28c2071409a9831306e0f2c1e881f10baa17643be831f1f065d6404084a50966166c3b6931f1f6e440c88386f321f93edeb7d87970bde072c19b80fd24964fa44d98fb712113e0e09a977d2d8e154cbe4801300b61db406c964f0a0d0c7e20f83ed072e5184c1b83cb03e2069c1e8816b2b7e0c7c124825730ee5f2406c86510eda007c98d48c9ae8605640ab814d072e1d440b585b5033217bc30396fb0f2e45cc8af88c9088e04d4c3c8059012a12cc7c195172fd13e0e0f6924b27d2187c10b48c9adf61e5c1cb9743029a457c2da85ef0c0e45cc2f8816b033223240e292cf0eb253b43b68595034a176c0ac81570ea23e0c25995169f071d440e598770d264cacc3d85530a0e1b9c30986a126e60b547c1532b84c2252430c81eb03de189c36396411f054b3e0d285d702d65e0cbc6932b27d123260ab814d0ea205ac2da81990bde181c2f881b3119212cc9679517aa2e168cb8bc6b72aa9545ec1d867124d54b3e0a692338eba53b2464c131017205343a885090d265b1cbbe855300b60164bc0932b11921d643b686e70a0e130ca7698032e2e168c91992cf0dee545ab8bcd690b5a5e42a76d5f724cf602c6bf515f8b6a5bec2f786070f2e5d0c8b9815702d60e5c0cc81cb2b7e5da403f85532fea457cb8b926729d95fd6223823f30f15c5eb7d87972b7e17bc2da86072ed2154c1cb974322e605ac0cc807f029a072c8af97e924cf492cb1a93e924c7187c230862508c65c5a8b9c159029a0e5c3a8816b03320f5c1f8844d09ce06dcbfa934b2fd260b425484b31f0745cc9338f8309b6498a8b9c67102421aec8b99238b077602c618582d829a5fa43a8869321fa600e3378671181a3112bfad5bf2fd25fd42d6866f2f215fd66b485a32c1221bc46e87689ad3602c6b4481d9866207461451a98c321884346515f8c3218840f681eb0d160972821c5a32abd3c1e00480d89cc31d44730910a9cc70294c3d4e61af9a1e04c228751088a113c1cb839b0eba410c0a6818d031657946a68c5308363984731921b1e0e0894c3291a8a08760b43c098450ea211141cb9803037e60f4bfa82b330a249d4821835f22bd5fd6c2284450f02600cc16983d03de06fc3ae8751073660ecc0780412fe960ee0df85ed01a260ec35f898d197a5d84bdb8ca4b07760ecc0887270d06609ac16c781308a1d441cb982d30bd61fe0cf97beb0fb0af4b26587b80aa03dac01d5fd0882112c3a883ed300561e61c883890ed60d52c01d80324c1549e045952688b3001c18f84589f6f037420e8fb6aaf30124abc587788e2563c02381beb0eb01bc75758738eba1054a595871808a4dca64dcc9b08360dc2c37c4b30d2561b605280f6b0d7184c30a877eb0d305241aa585d890e166a9f3c5b127ce6172c33c15f2a656196109821500c6199ab22d6450945618e0d985deb0c30c3c05e8f7cb0bf1114870585d8b62057c0c0585b816a09e2c2cc29122e9615e3538276b0ab07ac0f782cab0a70d648a65851883a106c66844e787e21b32270c4e10b72139ac16c4150836348abb2c1c9038d2c1e20a841b1a4122763cc84588f0360b444e86b70bda61440a697650f0223743ae889730221dcc2d88671160d61460039844b087168c2b356d98c7a4fdc71844f789ee177a8b9cfa12db245cac15c6a70d8d4fde30d86c6913b60acc21814d0bda4fdc44e8b6eb09f01140ad48d591aa2dbac25c797064e1162c24c3df21a90e362c2858707195fa62f698490d7e32340cf97e8b0935d946bf8415306560d620e9832b05b5fe43a898350bde612c0e181a3037e1adc814982b309260b4881584d80aa0242c16d247059260b2c24d82b3091612ec1583f130931b34c23c6b7220560d6bfc85ef205260ac2f698350eba602cba88d7eb08b1d4486257e9882a5fa465f58438b4616c45b757538eba5d4ac20c2bf0d9960fe92e835f22995ef612e97bd04c560f6aec9028b0774d2c822d045252e0d7c8b95839861e48e2c1bc2ad301d31860af8c60b06b5fac5a3554fa6fa553ac19d731292d60c616186ccb05f16042ef582d86aa1e223a2c7452f8d491e30a86230d8d40f6923903cb057072c02898298f2e57f2c13c5a30b5a36fac12c5a33001608e0fa914cb043131428686dd2cea1e4ac0fc6dd01c24e2ac0ec75d2bca2fcac0dc50d2c7155ee046957ab033106cc0058178c924d72471c75f11c56056bfb981387ea6002c08d78f0ee9603e05480d8ab0f03acac3580d8ade6002c05c5ed2fd54fde3ae93f6b0131074c0058078c9a4dcac02c7270279600e20a841d19bd60063ae8a30afff112486357fd8ea249c2bfdd1db238a) (q (ReplayFast.packedGroup 6 0x5fd423284d7103e0e9c58181f51f0e49740fe914cac5716a4595962b07da5eb40a697ef037e1d4406890c521aa001c1af934b20c158ae2f393f511164f8498885a9165623340fb97ad029a5e8c44997b91b292caeb158b2b2c565fe4c4b589f8bb60712c4ed42f2cf9625e2f397eb167d58aebfc85b1312e35ccb158dccb1371ad4b84828f053646dac4cc415300107360af92fd0399625e2f39895a7ea624e4468897312316c4ab852678bd6499ac47c3f507ae1142a27c5e7289d62363ae988c9abb14346ae56339a8258cc6e6588d92520dccc08c4d53021622e39486ccaf5b179cbd64c998b5a3262adac42d2171096e04483210332098c12d81692b694c062e39300adcf010405482b32dce09d2c44c6bf0d6e31f2ac5c19f2b15621e1f3830d086d621606f80fd1f85620e1eb81beb1030534af25879811a0502a08c05f01ed073ea0881ceb0bf2d042858b3cab13142cac4543d911250f460158438b5260f2ad3c6750ee5557e1218392a6075374a9748cd87ca569a426c7730bd616b446388cd26222134c219303029a01a40c94a359a822b4c6e98dcd0ebe0d842d185eb2abe35cc51a814d2f461ae465748799252123443c58518d2649aa6dad8511b6a19d462758518ce219bc621583d8bce17f2c1dc5e706e716a41b95439a8722342c1bccdd03ee2c92a85c1532a155d7e1f284351062225c448975eb05b42a4757822b20c5554e18a8a9c8e1715bc3855045880a2c92518c79d22150c7e337987282374114518831f0236553c2da85ef0c0e5becb278d8d0f3614242a08d9d0eba131423d95530dba33aab27c5b52c9d582618a8309154d4b2e2d6980094631d7408d8a312a9e16d42f786072df60c7c3cd85e90b4617bc2a38775118e2364b0492cab017119cbfa4a318b461d742048a30b007168cbaa5609834e168c98897bb2c12224c0a69790afeb168c2f48562a9d31db4a7452a981be131495457f38566603abf4c3070622307abe4c27b014d35b66d285a31ada6002bdfc3ef038d11be323846ea4ab0d3c92a835b06ba4a748bb83f3049e07ec0fc847720715e961949526af470fbcb4556fd88fe14fcbbf5629a71212f246dd4810d12236ab13c3992b09567e2f683e72c51509e2f69426aa9f0c7c3ce95fc91831d744605545898621f208dc31f0236589aa53c0e314994efe41b92f28c0b03440df453b8b6614ec3025305859a0b2c35a94a6a553074caa297e8990319c43b94bfda84e2ff421a486d8d62133a3e4c3071649046e822811a8f5f17b4baa457181be13142f6819f07f607442b887dd0aea21f2385c89710d911e618397a48237477cbd18a512fe62d4c35b87af0bde477cbd18a512fe62d4cbe48b510236224c2d986b70a5217b423f853b08f22cec0d383ef164e037418593050e16214498884e31902610a385c7c9116e047c954870aa60b16fcc0597bf0da622dca8644798ab21adc2f6987f2a9e22dcc0586d33006543208dc5a30b6614a405e830f2f765fd442d87c9116e19b4b7e86d330164c145a780df2b3e13bc08d846508f11ebe5a780df0f5e2c9a982d30527c6036c9df580b898613145a7853b2b29600e1858b26afeb1adc294830f2f7622dc38557f3a9e65f22bf4c51109dd407629184c520395f268ef8b2723be2d2c2d685ed0eba10743c788e7262252145a857a3a3be05d45a585ad0bda2d44233856310d6501ca4b841d164d5e6636683390d6e428a3a1c66d0e855e461f781c2af0717bcbd5577d8bde4942bbac3a130895d7e21a93b92e4f20bc2dd95b0a80716cc23f853b09714e262309388a3bf477ca01875107ca4352a01d1df07ae569a640c14d19011ebe294830b0f5d4aa63369402a3bf5b648ef85b125525c9ca69815f0b62363403797538eba5fcab93d801083a2a82954c5ef2f56224c1f492a8ae330ce485156d98b66593e2f79774a55316c495455a78eba5e62a7cc53b08fe16ccad393e2a987191c31e84b6a70309541d35337906210e2995c7cd023d477e8ef931f8bda16c4baa52e5af4e231a2b8c4c501be1444bce81cd0ae221f43ee52cb9abe5d4c6ac52a98bda530a8efd4d323bd499e0a993d6a48f09f48ac52338a9a1e6a8efd80b1abd46a699b83cc87c317b41f0466983ca013c33450458bda0f94baf4f8381aa1fc2603c307180d398619491de9adb10746764c559062225ca7c4b078a1e038cbd149638a1e038c0ea95452f45256e30c862b0e9d20a603981828f0320a4a0f46638c2e18a43a7431f8f023984b7d87970bde16d42f881cb063e61141cd844b088a198c0d3902929a207140a6815702b2061c0c581ef01524b3ca7a895b265e5d6407e971530ca157c2ea92e492b7256cc018693034e07143a888390d6e4b2a4adc75d0d261d44afb8c551b82353c33a97188cc75becc228751088a0e6c18f87970cc6053491989631f065b644ad49638eba57da4add83b160e19c49544663adf66114225844f07360c7c2da8797282a06fc0d1834f12b6198cbb18963235253b498b80410f11258e2da9763282a06940d185dd0bae06fcb7d87971ada00dc02189629adb17bc2f8931f014e00949c0861903d635b24b1d0390325198eb7d8797063e61144b1844b037e1d4433180d700821b348224663adf60c7cc228751089650540d1834f0f2e0e6c4b1895b0bde16d430385530bba) (ReplayFast.packedGroup 6 0x179ca0f52658be659fc92ac62d26365172823c4851179395633e84ba9b67178c9fa4d79ab264eecad34d75aaca59f26b6cf1322ce08848d74d69ab36159a677c6dd19dd34de97b81d49a671794c104bff8b52178c5ff8c809a5317ec9dd8c8093b702e44ed4d218bc6054caa14d1d8a3e339264cc28921053246831821f20f530be15090a2985b160c2804c27874242e2612c82b0ff1302e08d8c4c96571d74a594a3d808a4d2a51ac3a7217128a67579063044241ea4f1c137028214fc080439383e207b41c949db826e050406d850909dd209e2d1882691b71d74a6c974490f31bf485e484d844a5aa240ac32f271d1a0e0f881ef07950e2e022980680a30e2c46680510d062d346ca85b50ab2168c0ba8d89101e366433788151a52058c3af8771118a21dc23d8d930a86542240acd990cde16d40b595090b6a14242a1884d1b25203e2da854d2a111de623d850b09391a0e02885f702350e2e466838b2792046c6ca438b8bee0e2a268c41d19c912363ae841d0f1d0146246838b2a9e014426886832b22524c0a6816b2c651a0e5108a2302060e5cb19814d0d065edc1eb8a3489a312341c5954f00a236cc2688dcd0bd61d443bc8dd30cde203c6b983ed113a0cacc28480f8bd616b41ef941f27ae23740a688972b0a569c62647799b6616b43bc83ed30291de6bf58d7289a312341c5954f00a20e5c1cd8d41189a203c64c448d919a35b41c5c051091a0e2c045875d10f10e2e028848d011616dc1c584d107da179c3bc8a1f143a5edc0ac88152926165c0b5977f1a7e142451e47798bce1de443fc75d06e51de604585b70a121434be683310d06549c0ac815701965dfcb7e8a2927111236028838b0ea213441f685e70b5212343bc887f13b6236c69989e30bf653ac446814d112e5614ad38c2491b71d7c46d95e524ba05341f497ef193d278e1f685a91a6614acc0a8d4293b70fb420f97af2fee1a4c6da926a90ff0fb41cb839b10fe0e6c3af88db2bca310c0a697ef037e327c06883e903ea4d2c8ab487f9a663094ad39897119d1de62f385a92626276c43f87790bf653acb9a888d029a225cbf7948b18e9276e2f385a926260e5c3bc94eb2e6a0dcc0a6875f2fde31d23bcc5e70b521d74c088928891b01441c584d107da61dc3a885e70b521de46d8881513b634fc3af816329160dcc72a848d24c9276e6d883ed0bce107cbd794612fee0bec1928dcf1b6a5d0435c8cac902b16a41cb98191a7d1de6028838b09a20fb42f385a9102a21fc3bc85fb1112222c446940727c2225cbdc948b18f20c946b4487f87da107cbfb97cc902b179c2d4839707361de42fd8373111a1d7c44b8d372b4e309a3bcc5a90a3e606469b438b89a201441c585b7011620543bc887f2b22524c0a681590b2e5ed4a75487f8b6e179c2d4839710f21d7c68f83df283e4f5c46f88dd029a21cc44b9623032521e62db85e70b5257944948373029a119428494788ef320542f3877929d6053434197cc8ef3022c2db85090eba1de240ac815072e21e46484815811616dc2f385a92b22524c0ac859702d65dfc284881490f3179cbf5839b2bc20e5c04585b713c634843af83732f9a14242868331293605046bc80ef29ed0e2e26885e700a22cac3a8887f0716276c43c48db8ab2179c2d488da93b7179cbf585e70b52276c2fd94eb111a053444b95852b4e30ba4edc52b1aea0cc42d493c3311e600243cd7eb1ac90e2e2f383970736276c1c58d1f10f228f21c5c361283e0e2c61248798ab2179c2d48d1f185e1d7c0b1867510f1276e6b283611a6521fe2f385a9262621fc4ee89db1a3a30b419297ef01aa05340ab94eb0a1214340a08d67181604f2616cc832f72237c439947d029a0644ac28083185a4d2cc114d1d872e34743af8361291657dc463814d27c25fbcbdc8c829657179c59597eb1ae1324669f83611ae12cae26885e70b5201445958c910bf62224445940727c2507cbdc8c89064a0fc46b4d49908a1324628f8d689657179c2d483972ed6147c40ac5fb06e6222c3af93e1283e3482341c3310a96549c068868289a3014446684d1029a056440a8b2a981703ac4a44b2b8bce16a46ca8b2b1b1a16dc04596fd1b3a14342fd888b111a4f8444b97b92916224c69580d52b7e5e9461e8c811b4d2cae2f385a90a3e17ec444888b111a2164a0393e1112e5ee444980d52b4e30f40448b2b1922369a595c329028204dc2a280db2e763672268c8cd09a25e8c605889291b71d7c0b1948b06e624a4246c8c5091a21da268c051119a2caca1b88db09a2356c1b08d2891b71d4404588db29025644bbd87a302ca495482354378bce589cbeb84d11ab6362461c941f071719d41c544d18ab2179c2d493131ab2507cc3f88d711be222c9be88730bf61344bfa4b2b8bce16a46af8d9506c2507c69588df2fae50bca1b8d8c947b1d7c1b9405180a2553c5b280512a9e16c46e685eb14790146b158b2b029a0142b97c5fb2e5e222a028c1cb00a22ca420e8b631f0f525c9e5947c965758ac59597ef0396014458b8c0b8eba0fa46054b2bac562cac4668f86b12f50bcc214f879f0e2d340a685e70b522d44989947d29d62d2c435886f0a121434a0388dd169e5ee444997ab0b8e565436995349f0f179c2d497a311262d341f497b911be50bc43985fb0a3e5f345a5875116a2))))) (q (q (q (ReplayFast.packedGroup 6 0x14fc0ea85a9064a0504284819107e209840ac867d262e071435a85e12e5d07560038191029a5da40ea8bfb17da2fdc2cf971683ab05a40ae85e7064a17dc44e81410a1204dc06d8191029a0fc413081590cfa114435a83f51bbe24b46bd81d51a9524b649681d5033e35144b18cd4925b36042cf9554890362fc04585b72bc212040b2816901a615a619281372fde0fc40ac962929e907560cf81d50fba21ec44485fb2b2615a46e8892d1bb5377e6f28d871bbe375c5fd85592b2613149be88888903022c2db819302b25784c5f808b064a16dc24093892de212f424180d507e253d409b9629815e5ed29c4d8bf0f17022c2db8193064a03543c5964102ae04dcc5c80af271119f619280d52c8253d4057813689031204321863d0f15120604585b7032658549b99629090212f433e93f70f1558a604583250b6e064cb0a98bf01aa0fc40ab97a5026e5ed434680af2c5162fe19281eb03de03541f882caac7b1d7cb1e58bd93d2273c522836112810d962d48364b1771d7cc1d4deb9bd66192c5cc7f526e6190c25e54f1833e258a44ec3eb113915e62bc9050a5574dd4168934a9e133c242249276a2c3237ca1795929e1348748d58227044a087c9558f0928ea458226fc4670aca53c426f58b782ce505c0ed813f035225220eac19f02c610340ea58b5809a00a40828074b16718c432a84990dfe19e2c58c63303ca11ac41e87f2b15f414c13e9082b15b204c022937526e60b443099553815e09e24bcd55319a51fde4bc87f6b0a701c42918ea4a96717bca83549ba492614c92e4593832206640ac858d0b2605a4a4d513b8bea0684a5941f583ea44eac55c3dd068207d489e460582b21812300c5a90c0152fe204879125ee52fa0f0c5ef03c15d2e0d094e32a96076ab39c4ff0a06121c07b550fa682004c10b54758076080a9a1c05305c2082a979c0590472025a8a3d12d228e089c8884f558342077a4bcc9791eaa0a441498f8e9eab25e47be829d2ce525e614f82a1052a3dda3fbc7f712f23d44151967292f30a647aa47f7a26a3d6c14b91528af3425c11690be89eb199c4bc42c78d5e09ca158c167262907a62f285270bfd01260b3950f009107860d0947707da49420e9c0f12e96171c2e5850103a3165c0ed4143872e524a05dc1d303a215e42bd85bf09ea51d43ca404982ce0782013c049213a116c0208f3900763a640229023004e00240f4814306b6425c85390990c9a02ec83e809f056207fc13d82c721461a749a187fd0f4a09ac02783b120ce426c3d3c37d25e50ac60208f39008a408c84b835b2132429c32680bb20fa027c024909d00763a64013821d049e08dcc5590a120ce1ecc41d84970c66013c03b815308d902ee0229023028607a4024909d00823ce401d8e99004e002c15881ff043a093c11b90a120ce125c319804f017662b41b5909b077209c205dc45b0fe61fdc41e87a70f6e11ac05d8074b15b087412794ff214162ae024909d08b600ec74c80452046009c0f48143212e1e9411b804f20cd4d0e26d9342b14f00a431884db314b125c23554ad856a605a979c2370425319ea4e940487ef0fdc9794a8798ca629c54385ef18d216c4c5288930f2e0c04ae2860b18c6319c2848467301601bc23d94acb14f629c44998a98bde5242c52c5a3119a5d6cc528b8cb14f31942178c6f00a22e3463485a32eb6629662f87db312e3172ae0c6d52201513618a944d2b81628e21798a3171a059cc52977318dd62961fa83fd25e2317ac51c893119a31ba9e6d3d70ada4f32c50c3e5081210d2c47c6a7272958f62d4963ca66716a4c478b0d26665eb2c47d88f119a224ac47c75d311e31ac3ea8c68b12f522c9f79404990331942f686b718d25e3c2d1948b0eae320462e8c632b7e0482c47d88f18dd5666aa0959911d1623e2fb896d12d6319408d9423171961fe0bb8c69266630321fdc19f07f60742c2dc4092fe7501c43d97f2b0a3005c00e80f6b04f59441d044fd8bb613f2b02c59f2c09158e2cf8562aaff1dacabf58238b52609a2b2c5a10ac95d8e2db97628d631ac4c2d55998b5a5662649c5b11925123e0b0848ea68700c49a1555782da555a1b1c5a306c5212628588488da3079c36857398bda5ce2b90c5e72e4260f2c10c6dd1551605606f80dd1a1d60460579410afeb038c554576b87ca10daa9fd53f2ed55fce98381d2afd714b4b3d57d5829a4f42bdfc0dd2a3d5ee6a038790a87f1024416943f280e4c1abdbc3e527e15ed6168937505955deea03887b083a4c1c95d4f5585363d52bb5c8890bfd5d06011801102b5511e0a4984e82fb511c0be456f883a15bab9dca8500de311ab9ac5610abe0d4a2b7d6892a3a23b42b7942f30795476b4488ed01c65472a24c5ab02be106c3b39448ad5316acbd65633883a5a22b15c019003e118407b8500ac4f216443d80df29c3074c0e8857929c1588e0af81d2abef16acc1e55a7860e2ac2a1ec15f0b521d74be0943cab4b0104bf9559b860a047aac8c6bf09c5553e202975eaa870c541838ce0a9671574ad254a785164712a4dd3170bbd1c1e3378706a3b34a5c8ec8283242952662f38784a903069c0e35479834e5efa2b1c5e30ac5517618a830d18f950de186831102412956a538a54a77b1d742d485e727794eee34484b6a71f16a4bea983ca6271804445926ba7c2) (ReplayFast.packedGroup 6 0x664b9e8129028d2b7603685a525fa5b5256dc42108460d5a56bd83f207d2b46125935a955b062c5564acd834e0f048d44ac3848e4e2255bc2bb2c992ab601c825302526132553c3bd06a92a5631c82a12d1d2a0e17186de94db059cb9f4a578dba0384a9b878c916b1b5428e950d116a241642c9407272e15dc3c649038d7e1adc65f48e38bde22cea7181c30f6300fc0a243658b56114a0b8cab726fa2b0c1f6836502e217bc56d436586ca2b6c0b8cadf0b5205c455b937d15861d443d88a572e8e29b4c00927108360e5c55647b18bce625456f436582e22adc9be8ac306ca107c3a887b1253a2b741f48a95064e11523d8cadf02e247e452b85b1227e56da1b2c17123f2609cbfe4171a6fa2b0c55b81712e8e29b43d88aad15be22cc56d841b07da0d949658acc91672b7c2d487b1155a1d7cbcb940726fa2b0c55b81712e8e29b43d893fd155905c60b88adf0f622ab452b816111c50d969be8ac30f2e2b7456f87b1155a1d7c55b81a70bde5d640e28ad715a202e42f6972c82e305343d88ab726fa2b0c482890307da069c5538a6d08423d54a3b81dd205206fc0528ad10b2e05c42e385e10bde57640128adb01ae010401b8a95116654b435f879906ca1144b4990c086cb2b7c3d88aad0ebe4df45618007089e2a0c758889b06ca1cb427f97de954f2adc9be8ac3029a58a456f47b195be2adc9be8ac3154e1f6c53687b12c5340a42f797f915a11ec655b937d158661143ed8a6d000e2a0c5538a57029a1ec2a5cc39728c12a9e553937d15860e5c55b841f0ea25d1c53694a1883a49823d8cadf0b624df456197ad29422b6c3d8879711a252e456e56098a4a17faae8c797060154962d3851f07c24c3e9879638956f54945368ab715be58fc56f811b15a15496a92937d28be2b0aa92d5d12c1254945365609955a2adc1b08adeaba32ab452b8161156e0d04ae8557b86825ddca585525956e4df456189051206508ca2f8adb155a5416a58926ba4d6239aa7ac6dd098a59d4b44537d954e101c9be8adb15be51c62d49524a827179c2d593c7a82617f29c1c3db07f210d29becadf270629b49be975ea7074f1c9c18acca78f4f1c2f795db287f10bc3cd538395be4e0c55693c715ba1d7c2d6866f15a2148435b960911714f1e56f9383155a53cc56685ad312d4e0e56f87db156e1d74ba288e9112e4e0c9758a56a7071f6c55b8adf2e8a23ac42f842f27054e760328216a707059cb7d937b264a1e6c284854101b653cc5688ad72a0a2b329bec405154d4dee2da9508a6cb20b4a1f94070ada1e3a89fc6d7154d41a621294fca06305cc973502fa532456414491daa057585ca6e80fa9f531024748d7b92875220e22d8882914b5c4c85b4789a6f62292251c66126dd018e26a849508d5009e89f80272706018c2518661042a085c1bc8789089242cc1d3863f2ec61a42251c4a320d138162da860c89474d9483c44a186f20852031d13f26fa009c9c193c7203e4084031939d205d018e9cc8fa91c0a381c33080630c72085c02c8e910056128c250902d2056125408684d508d64d44433853320621c64346863f206514ce37a8532a78f44fc0139383278e5064330863f0d1a1cbca3854f19f564154177904aa8e30d74831453389d614ca251c73109461a4a031c5870702018aa0cc35d20c14fde84290c907560ec484153c7804e44fc9c1835d20914e2615d81fea10b0eac1d7908484d71a7413553838c864dcc0ff8041057606fa013d13f20ce4e24b6d8379212a190c013937280c74e0c10c80630b354e26811904d20ce44fc9c4837906ba42529c4c66104320e8cbb186910c7e429a9bed13f0cba4df41c18214a6fb44fc833937d0cba1a3431f9078a6fb1cbc83d53638e4a4e9a89fc255048a419a820c0130016025281dd099043e41b281bd0371bce41041ac903aa06f40dc8ab835b227d41068208de786be0d749264ddf82123ce26eec013001602426ead6552cca0a8c1468f4e9ad31bd4b6544af895e1a4a6a5c0a12736039c3e1880084d31fe44018005841600141344d238b5e51c264dc7972b8931460a69742989f15343cb860c93c70154a0044df90a24c4426f496382ce0664b9e892d825606a60d481da913b4f1c2b2481d82a64f1c0fb41d38a86074a3c5c4092ef60c1ca0c467d8ece326a2b4c50f2ee1152621e83a0894f3bfc24b92808903007c00880d88563007400780d884b7005400d80fa81a71bec38092d48097022c2db8325317e034c1cd804b2e8e0fac06a97a5026e07544f1800900c205a43c5825b2de212f20eac00b2c51012e06a804a82cb313c6288c0d1895012e04583250282152409b80db2f4a034c1cd95e1072e0754c5f85b7056252d4bb1936303260594240804b3172002c4f1404b8096084c44d404b894e096c02595af059d12065c3881d18b10ac6069839b317e061c192808b026e0fc40ac878b266a5ed212dd3f7274d034e045931502ca62fc0b4825b2bc2034c2db856884b7022c0c8814d262a05ac0b4859702ba0ac40ea98bf064a16dcabd825b03f607e4b0a96fd2efe40e42a480d507e2098498b81c50cda11442f0889d07ea12045fc8ddd1baa34646f394f11b0912062408bf302363732240c5a30ace35a4437875f11ba507c69141d581aa12040458325000e0644abd931502d20ac42db98bf0282)) (q (ReplayFast.packedGroup 6 0x1174b4f93dd051e0a0cbdc827b06860dc4269d04d049a425a22ec21d27ba0a3c34e828303ce5ee413d826705d60bb4174820d068638441b8c2491e663eac01b812f2a950d0e7498e99048e3a72106c63708b6013c1a1889f1142228c9b5860f107a1edc106855b00c65d7c236807700ea05843b186bb09a6169408e87c70f9a2164278845d0af90d0e027863708b619ec33c98b30d765d7c441883b10861d6c9b587a50f72083403b807502c20d0c08e837110361f2aa2ed3dd05060a34bdc86b504f65cf4a8a90990082517410e8249049608d474f90cf20da5a7c1758fb52f2f0294bcb569f8caa125c01686373162079435d969ea8bb1ad4bdc945d2e79594e020952f84f64d2aa2ec27b2ca65452355c27b0d554f76bdc904b27ba54bcbdc904b04f64db484853dd84f65ee482586b527ba51749eb58898c861a1ac41c27b00764d2ac3fc27b2c9960fe22497df84a60ccabeec05703120242bdcc2890ea24242bcbc12501b15dde828828921015dae41e888708d61aec33c5515aa2a3cf479b828d1e8d5cf6825905d051a414a64cd73d053e3262b9ed08d050a4342b97c6552e795a1e129818b074d597601d965ca9eb191413d94f52d0e0a3c143905d3116418ab43d4f50c8a09ec82582a1211a622c849567dacfa412c14e9082acfb0a2c1439052ab9f112419954f584f61914ae794f52cfa02e4b2481beacfb19245619080a9eb573ca7a86452b9e0a2c32490d515864312ae7c75122060a3c84854f58c9a09eca7a556ba1160a2c867552f848e4202a8ad515211a0a2c868551585460a3c841464584f651a43228e1129c2545414090910c9253d2a8ac6451c225384a34864904f63d2ca7ac8750d9d5386a708f3704fa3ccaa70c2930502412a708c64528d241f479c827b050e413432486cf10ea429a322d46904f6538470894f52a2a54bc0de81b50c8a1a8c367552fae5e09fcc5755159c2609f470546458c8a545485355198916024aa8ac64504fa4182a7ad4e11c2209eca348e0f20fa412c1489083037a06d435186cf0c8a4242a70c1c928d309ec9ee93d7287651a4846827d20ba0104b0c9102a8d309ec14a8283209651760209619212150ee13d93dd27ae41f48518289209a0104b0c90a6a7bb4f7414d828f20f94f76846828121454f5e79c8f4705063cda983d32d06cd300e2d292668aeb1024bdc45738aea15cc60147e18fca23bc3f0885f01be55aa3eec8e70fba4c1c9ee538390b61f74a704d4388f6350a6abc56d0305354ea978093006e07026a7c409180a0f6ca1d49db88f613144ed930c9a9302f435f84e09a871b74a8a4d3b898a5f72697c307086d16e628985b92d0e217c47594968b7316a43ae85b92a61349618394ba99a74c9400c801f01f531f60d085f50aba44ec1dd9172977759f436e8889280e1e3259bd46902f52ac624584670a463d0cac790e4929316b4ae7492d82ce505c496894893a7101c6994145a9ea05143d18b37156234bc6a99797112a20dc9c18d252f3631f41f789d187ca435a385c5eb0b424f5a0a2c5ef17762cdc9c18d25034e53d469789d113a6334c1f79621038a00fc0a283f50e165dac41694072eed334e59b8ab129ea34bc69d840719a534ee63e83e728ba10dc41793e12b3e350a5ddd4f5177634ba59bd4f51a5e2cdc5ddcd5717752cdebef8b371a8634ec0a98d4e9a774e0c692983f1aa65e0c0e98d4902ea34ec2f69889098a142ca8c8d4eb07f5f7c59b85ab307a222c98881f71a9d5f7ea7a94270f4657f2bd6c4672f4b1afc8744d57919a355a99bd445266d5e5e0f48d42a84f1e6cb7d5383a9ea34bca1388e1106e4e0c6695427a9ea34bca138d42aeef525c6ab54f59a860784bbb8bba98cb319444541e183c25f328ffc5e50a1a53d2471c1a107da108447141e1a3fe2cdc6ab85b119a607846928413300147fe4e889d31a865dc46a991ff28462eeabc8d56d03315dde8ff97718bee5f328ffc11b1aad464e20986dd0f29450e8a19193043e47fabb4c4f90dd55d8eaec95e8871307c40f68388aebf18ccc5240058cae1a7c1768004a22b4454290850b1a19445667d850f19e935b6baf9115045235b2bafc1f3045e35b2b9ec20b2d3a19da3c9c75d0f253b4e8f084971da5458e24b9162ae5f41f484c828520995cb631e86c6ae271d7482145bd8bd616f2b7ed73525ba1d242ef56d5811e4c52aa6c1692a994d169a286a7274209dab63d5bf29162e3ab47c3db07ce323ab3cc14d27ad59d62f486b72ccb5e3cbbc5655829a620aad3c69304aa095c0c8548980b25b1a6d6c16703b50ed62dd83b48f071bdc3c14979829a58da412c0d5059d1c2ead38978876b1d7c1da94890e1620925ebcd9917ae046c6d6562995c623345385621834e5e42b01ca6702362afaa9bc0b101f551de79c81051d314d4eb8189f4899f189c26740c7a6a6031a8a6c35d229924ce0d0893512664c5a9c4c169265136d608d8db4a6fb4df4826511b851e446a9bed07d050e3ce297ec75d2ef1454e399833899031b5c36e8cb889ef075c27b4c6b950e31aa636c8c718cb4c440fb4a8798de31b46328a87161931b66328b0d18de61fc6364c6598de31946408c6c98cb16d463285ef0c121e5cc518892a27f16d4bb4512f824a076a65fccbf2c42580c8dc4cbfa25e454c141911e95bf03c4b3c414782ce) (q (ReplayFast.packedGroup 6 0x31d43ed97a9190521860b094508ff30c543fc45698ad213cc43047f998d65a9419c87f9214921860ba86f10d9a218454888930bee220c1848c6a91071adc378971890c305d42f7975910c2224c18a86f12f3121866558893062a1b541f28fa9172e3a441fa840325ce05cc63b4569a9e615a2415c57725f115a658f8cb129563312279c82b09e6517c2b48cb318ee2c5c4c0897f02c2238c0a88c848ad313cc2d985ef29e605d4bac86070a1217dc2b48cb9198a1d7454c8849898a295c63545698bda517c35b88491536264c4ca8c7f197622d44718767191e567420781070ad121262f685ef0eba20ec4c189851632238c2d888d9190d20ee3ae86b70bda5504ace88e701724f84b2144f389e62e5c2f794f30bda5d645d08b9f2eae2e64b98954089e716cc41d85ef02ea53ccbac860719662a446588cab0a1213ca41dc849107513ce06f95410fc223ac42f84f2909316cc2fb85ef02ea53cc08d97590c0e2a6c6628cbb0a12037c3f088b52a3e304417d831318fe323c090839528c120ee2fb8b1702362c82415c82b162920364068b94905732a44bd897d10562e54a2f88e318ea575c641482b995217dc406c11b193d1fe62748c808fe71de403489da8f9b037c28b847b02be54ac69147cb973e2e843378b9489eb4dc427a43d58b42119c285847b27a9066e0cd83d48acf17ac2b347c582c2232a3b1c419081e317a3add0ab28fe42da365c02d2ebd1aee0a9880c8cf7465411691828acf16842b3464f88ce21222add049045a41ca278c22b2091134e103840b22fa0ebc8cd4371840e0dc2260c5610bae4942255c03902b511b6023847088cb521c1b6445d831a061c2cd445b842a38bc109861f001213021b8c40b23110cf629e959484cf0684a71974b007e070a0e6c06d033e07320f2c4d9268d053e037889c81cf1a8438986ca806759cc07e4027804e00ccbbb40778a021bba019c02700661aac85d402780664f741478283051a5ee435a827b004e5cf48659099048e4d22013c02700ee3d04430934880ef1a1c0fe864f2615009e0138631209a3ccc82b84490086053c073905901b202947d5807708b6087411e90490caa0bac0f287f9110e11c424586790de21e6c83140e7829e039cc1f8e92847f166c1c1951681cf1bfc0a784490c6212640738fab04ce08fc824834320be0cf419c43438ca619e444f936b05da079211fc23d047d099e10e8229047e4122073c06901b60284026810d01cd053e3188103025e04940998e931f564164050804d0dfe039e0a7905f05e613ac97a826701cd053e7498fab0932053c824823d08920cd419ec71d20c5053e32a82290cf25a7499f4027829e0d0c799905b004e415a133c82b0f89009e826844904aa1a7401382670679009e826844904aa0dc482c8069020604947d580a1009a1174378871920be0bcc27580e70f8a20ac36f8657036e009a22ec45d04aa11240db95a70956523a22ec44927010d0e232909d11863ce2019d3dd051e0a0cbdc827b28ba00cc1a1845d08ca3ce4c4490a088cb091c56881fd1e891176826905b08920954133833486e31cc4099833c86875ddc01990bf27ba0a3c35a827b066e2b449eb433784f66222133c72f20c5053e133904d1e663a4c224825329ad00cea2e93dd051e0a0cbdc827b0066125c249814f00ef01dc133c26703fa4d2c01d8e7484cf091c1268e9880ef41347998e93089201dcbef414faf724f740a7803328ba124c24b828f1e66416413d8283209a01dc2ad9062829f00cc24b945d27ba0a0c84b8ab71d3901de09781331d4900cea2e93dd051e0a0cbdc8077006641340fe8f38806701dca2e93dd00660a3c13d814f03fa4d2c55b81ff001239d430882171e6a0836114969e829f099c147869d0506079c13d81fd029e3cfc21f8333066a0cdc79a865505d60bb479081291cea00b4114820c866f053c79f83371e420bcc7a486650e3e5b7c10b43379c5e0df479d414f85d20bc41778f351e925a64790403380ee51749ee828f2f7209ec799814f209208fc7d5803305e653c482f8e3f06fa5dda019c66d066e085c3328032866f1194004801300b203640999059097613546794033806608fc7d5905f0686135482c813306e20cda22dc449067a0dc63999062868718dc23586f31076221497a906309d611343cd873320b108fe052812528220ccca2f8e2e829f4f74147869d0506079cbdc8655029e08fc749822908ba5a7c99f826705da0ba4106423faf724f741478f3300ee517413d812f2b9e41420a7d7b927ba0a3c799945d006700cc3e54077a8ba4f7414797b900ee00b401987cd029e0a0c1248342829f0a0c2698e9880ef4f7414197b900ee19543ad80770caa13c4bdc80770caa053a03bd3dd05065ee403b83710eb601dc1b893dd051e09ec11f82351e6a3eb40209796847f5ee403b8371029f412411e977680ef087422e945d0c6e116c9ee828f0506079cbdc80a1267e19ec44f88a1114620f43db846d0d7608fc02680770f4a053c3b182350f9b3ccc3e5c1b7203d1d8e79a81b720411aee9ee82831c2119ee10e863704f619e435d86ff08d6210c3dc867b0eb741348338237212d19ee10e823f009a01d408184f120c641642adc44d22a513c6123823520d508fe11f8e95046a3a4a11fc23f0492412222ec6370fe65dac3fc4371843a) (ReplayFast.packedGroup 6 0x338c21183b5198d051e269816708460fd40a38cd513324c94bec97db2846036c6668cc90b7233420a3c4d3028e0fd43a087671032178c2cf836303ea54c21b1c9b70736560c1b14819936e508c68c47419042051a1dac16708424c941da8443087a0e6c0dd80d5315a5fba1dac75f028e168c1fa81f5222e0ed2269c1470842108c4cb899b104226d20a3c3f5028e51c468a41479a22051c1f0c4452df5051e2fa842302ce16d496789ab02ce5a0c2da814702ce16d40cc80832b025a0c2108905125a048c70284410f2e62b43668c6b26961fda1dac167264a09841a889af2b0656141b1d7ef03750d462da944b26f507d60b39493087e0f840fa8cf91a16142c68141f5887e059ca4981f506620d4467a851919f50d4629585131a1907d60b39493087e0d442698509084662dc0fa83b5028202241b18513037633321b1c423037633220fad493024606440a681f50e82144c664836319ed1d0666683631a11134e4d08513134d10fe0b397d887c314240b394931c0a5a0c3cb814d222a34146838c0d1a010ed6284816729260c940a0813d011203c41da83e109a610fc4d1850b1349134e0f581ef135e0b2c2208e04887f059c1928509027a03c41da81410112524c1fa843f0b3a16d468c8cf9183e19d4595443f82ce560c0ca43e1864a03c40b384211a163814b41844131590ed6a4983b519ea147c67f43b5a92614342898cf286a3268c28989a883eb33f42898d0e837710841b881bb06a207c40f5894b133662ac0f581f1087a07d20ddc42106e2185c00f80230c521894008894d040209c456d83b5087a10fc63e81bd31361b3c0dd903c876b10844ce80230c522b6cc55435186d24cb40d0842106e20ed40b393252b06505ca1483e126960094bc383510c2a188c36784d3037e44bc339c3e9197d134e3a8843f22510f863028083087a06421dac42107ea0dc43b3878f11ce4c44c1b83758ece1e3c47393e107c222d45944371876a0dd41b883f508422c3445a8c5e86e30dd41b883b512da03b400580092a220da4269876303420fb433995ed04ea188c1a9467387da0d9cbb144d398d62c3422dc5ab0e810dd6090837506d20dc422d820720d60ed41b483a286eb04841da83f508420dd458881611196115e40d88e9295d0dd61fa8121040e52c4474881b06820db21b8c3b50242243c0b089930ebe25ac103837107ea10841ba961312e50dc64b5812103de07ac0f681f108ae25cc339837109a6113440c445792d604840f684570d06112cb3548198ce6102c269844b228519ce103840b2332463c8c091ab075e10f48d24457824200740f681f1035a10844b595ed2cd611240f68121084242d44b5845707ae106478443b58ce65d1c090897b040e258c3af83b52ba23b1ca5a814d2bca3224bed963d13150ed6090974712f6081c4b183b5190616b43b19800876b081c205834107be0ed41b6971f1031258eba38c8f226e102cb09836c8ce75d1c090836912f6081c3398019004626444ba95e122be2654109834f0ce20d048c5467382425d1c0b3897b040e505c138836912c625f433994b5285a25fc8c796592fb525fe22294fc8ce71a4c339917f2366111422791a705b2461a4bec3691c5e55da4b1c16729261a4c33989630b6a1e64936497b98d6317cb1e8c6e92c7059ca49869302420da40cc80832d864d2c4b186190c5625ac3a78207232d258e0b38195028e15e2482c963028e62da461c4191a6522d6ae594b0913b23ac42f9588910701bc2d79337030521860af8c06901b046c4c047f9998a046c65843638ebe0d8a3f0ca29024119463b389d28ad715d49ff45698b6a1e5c9f242b18a3a15a2055c4f3101a0ac444980ab0bde5d640ba94f326f65bec2fb856b0ca21f844308b9e8fc3224c2f7975902ea218452f8b99062a22d2328c89319622a443fc8caa8ad74dec284856b19622a442b48caa8ad74dec284856b191a2a642b88cb88ad715ac5458c0511ae5ce22b5c3150ad2353c64342b181564dec28485ef2eb205d4b7d85f7113a0ac4328856b11061f84ac58c850236323a441c883195519460b394fd0882099a2b5c175056222749bd85090bde5d645cb8b991742131436a88b52eba2414189856b118a5b1c09042b18bee23d447988c32846297a055c1750bee02ac15888932e8e143e4618a5e8563143c055c5ef26f61424bac94f30156227465c897b11261024b13882d07ca5edc21b81452b7e50da055c1a70bde5d640ba94f326f65bec2da85f10bee25f4449902907da1b343a88159038a120415880d9301e02ac32894d1088e31acb52830b19024292328c39702d656fc20f931526960f4425484b30baa1df432894e924a925f6217964e8ad310242b4497ba6f614242fb8b9f196232e4a7e906914da05141fa80db18d61d9c640976e8a1f17bca7981752eb22a645488a930bda0f9428786b70f0e1b5448288d691872a4408d8a9a913b17dca798cc51962263c4c8811b28462e7a441c5f7130a260c65d942302362e62430c16703424c941f99507038a0564aa54849ae8a23a444b92fc901b32a44bd897d09e617dc424889328462032424cca909e61d749bd85090bee2184653854d0a82327c54788491941218621784f30de2509a2b4c6d50fc2037c05d44f38bde13cc4498569162a32a42d885f7193e046c5ca81a110c2)))) (q (q (ReplayFast.packedGroup 6 0x6742f7821907521894314877f227615cc513890b0ae225122b9c5ef0c520ea4312877f2276233449a89388aa311ec513890b128a142c4d0419d8be20ea42ae8551098a17bc8b9819d0342256451f8573128925660288935aeb624f22a8c3a90be215742f79173144e01440d0893884cb046c505415d9182057450987e31431057610c826502b913be1408f4c8937476c90b82832531099628985e72e45057651182191182142c0ae89070aa2099427784970936117c00f801901f6402a277c219148a241c285847b09de16b442e884b126a1272277c50b098a11ec277849b81c226c2132ca370bd20f520aec61f0c2e09943488967148a19d428585ad08f6057442e884b093624d62338a3682bb291433a850b098a11ec27780db0236250499290ff21de1ccc0ae4265865e142c2628a4508f6046c4a0815d264a4b9c06d83f509de4efc431415d948a16b40ae8173139e1d7c1328a369267024425c48c1941224d450185a9043226ac47e851b126625642f385fb112a1f3c4608997123123064d58963118124d64d788c1935623f45048219118224d20e6c5b1039926ae50489ab1406276c4d7c3a912c3189431489609357086450d850d13f124ce10c893311fa26bc48c89fb1406271c10c893311fa26bc48c89fb140626ac5024a1b941228362d4931293f728242f885b5227e014449a89e182ce4b3a4d7c93311fa086422f89af140a207c4fa89e1140627e42a6845f0c52185c28597030e9a4ad24f0ca05138f27e422f881f13ea17942899722935f26bc37882190c4a187c4e3848b22be267c37486d921f5271e50485b1126623f44e389f493b7014449a49c784321bc488c8a030a32282436a953511da50bcb1c89f8935f1bc449988fd1412086433789f52232280c4d5c9ff13f2178c262967693531e149f094c0926728241d48219135223042f785f10022157400c893322e526a6504875d1406146c4fc84c514ae267a4d3c45f08c216cc2a393ba9343067c0af979c932f01b44cf80e12b3525f600c801f12f90786a2f81e0930b432484290ae9303040c10c8625003e187c00c814701c21b7437780fb1fed25fe0cf8c6092fb03ec7aa497b884e4b9a4b5d7111ba9258e0b38cd28ae717a42b949618efe17bc89d43f987fa0fe243ec17319a515ce1fe87dd0ae621f248fd5d321fd0fe636a879086a30fe44d84219945608644fd83511276247a4a5c4671e2124ee2d283e524cd24b60d3842886a308644fd8a2f06a2233449d4351925a28b42da85f102ce5e344a589c720624c94669837f06a1252e4968a2d0be216d40b38369259d24b6517821913f6233449d94fd07ea51c210cca2f145608645168a1b120b179c2d4988c8433086451785ef205205343ae95e51455086651580230c520d544f0861f0032198c48289c70682492400389610432463410389a8920b28bc2d180230c520d544f085eb07be2414b3c86630022185c487935d07e24972487d249229a40fa482c9e107be28bc2d1839724ce247a45ac25128e921de64c973c908f1424b858a0c908b3d4c7b282891f09108e1f683ca86030aec9b6425b8d8a5f8a0ddc47b08ce4c620b0c24d300d051e12d85e70376108421183f5028e05146708161295d051e12d81470842108c1808cc7153a14c466788198bce4584a0f430184b6179c0a3842107ea0c0454f8cdd0a6256ea180c30104b70fd412d81bb1a2e108c66887670f1e239c9f0842119be20646814823a7c220862f5941e8ef355ac7a247418b46522a12dc77903760fd412d98251a25096e3bc825b07ea525c473931127c21d04a3e85eb029a1e141eb94b28e8334042f7883b2eb2342212dc7790e82096c0dd83f519f633cca4b88e727c220661ef87688ef334540dd85eb1a36341c3a084230d6e06842f78cfd19aa576cbac87670882343c0e280b92b391d063a081bb08460fd440c814519aa525c3ae93ef0ef1206612d94b104b61d043f9c5eb02c11de62d094648e83096c0dd84231a26333c3b394b111d2225ca338d1484b706ec21083f519c2338c66c86b70bda60ca0ddc1bb04b617bc64d425b8342096a2ddc1071ce9096e0dd879704b6076c2dcc58727c9134e2f7860a84b7134c0a3825b037615a421e977c89a706ec3cb96fb09a515f67ba8f5304fa3d92269c1bb0f2e051c0d085ef27ca326c2c3932509a615f481581c08afb0294783940089a70fc4c2543b5ab1e11b40e043b388f6119c2628779294a13ba0ddc42107ea06ec66f947119c506ee0dd830188460fd4180926b292d0c06a828cd483770fd468c98251a210586b8f88e6828f06ec0b0842119be108c668814707ea22d20b0c1470846074c1da83b319aa058468d83310f2e15341808d0f0c1a33f468387671a2a167413243b583a6108c1da8ccd19aa17bc41d8cca876b051c21083f5076622d467143b3828e0dd61fa83638b626002132c50b08f615642f48467108a21dc2be8851108e217c3f941f58daa44220a3c14708422c942118b2307ea0f7ca58957b11ce16ecb8f41bb828e10841fa81f50bce06ec592834107be52bc473882327c20ecc3c382650d6a59041ba8b0c837707d41fa94af11da50bc3b385ab0bce54c42848421116a26744cd81bb27b23364c0d8cda83770cac19281ba83eb051c2118b230b56108466383df24ce333a0a3c421028e) (ReplayFast.packedGroup 6 0x1d3482783ed28be16a410c93cf029a06fc2ae850d06a243d2331c0df0136245c4f2945f2b4626ea328c66301be1d7410c86d90ca1198e31486170e9a17dc3ce8663133d1b6649180de8cc70864312861f0dba1bbc96c4651943e274c4d6455d938a2474ad18a1e88b3037c22c82188aa3101c2de4459927a168c22c95b68a33038c47b44f38bd60f949f544818a1a17942b685770bf655949cb44598dba24c21ffc8950f9e04621fbc6331101086e39490f681bf037c513821b013627c410c8459148a17c42da84811432142c1fb894502ce1f6c96743f78436086404d89f1136e0ffc312801f0c3e00640e581011f76153452386e907ed1206763911888b3086404d89f10436037c4db83ff144e117c00f8019108e11640808a3f1f72564c23388891432216428c4459ae8e28243ed865113a90ffe06d80e314da251206fca27013627c410d8459148a120450c82190a1a179449785ab098a086c04d89f130362224445888d112a21644289445106e037c50485190fb627544db95ff07fe053421a83d72f4613cc0df40df843216acc0d888910b2143404d89f101be1462279c4f3132914664a2821b0432007c00c89b70202038c5838fbb0a96291a06fc421209e26dc06d86dd01bd12062408a3e89e702e4ac8435da1560d74828448188b2291451388bf144e119c22f86250c2e0534bd189950d9e5e9222cca2708be189430b978302ea26543678a192f5a28fa10dc90b0432189400f861f003226dc07d86ef01c22eda06fc5e725c6222442c938b144d026e06f809b04321164522821b128a517c4ea8a27136e102c8ff421b8902037c22c8a450432067c10d892f289e10444db421b8436206451f4459813611642b4848088b3037c49784590903037c52382190c4a187c30b8a270d8e1adc37295c088b3026c2f780df04321e5c4d7946b1812154450c421b8a36144c4858ec7143107d63ae85a92fc9073600c861f0436004430b839b031e1a449b9889b12ba25343ae8bba82bb50844f040df81360ea410c86290aba187c30b815d03ea146436c86630be217bc158879728d6182c3a6850922e6073405c81b509020c9c22c84550d221d541fa80de839b0ac45ad801100460734279815b037d13ce31486170e9a0044312801f07e209dc367935d225220320e6c5ef0f2e182c284946b0022189400f8617064e0cb4395827704025ffc0df896b029a13cc488955111e9037e06f81cd123623fc0af8adc839b19d487e40df82e2248406f81cc8eab25744b2894912bd198e33186d9a7620572331c26502b9146631486170e9a07d40ae82190c4a187c37291070eba1b545bc892683eb057404d861f0c2e07d436c826107361a34af086630a3217dc6da90fc8a33026c36c8261073657841cb81f502ba072c1d48219317a1464b1e89ca8a33209c0a28951138214646bc46d982ba072c04d8219003e006407c86d9072e18a430b874d21891b664bb83fb11f1155606f8fc087f7037c3318fc083eb026c2b4815d033e086420a83fb03ea4e7c20a8569033e28dc51180df098a1444afa938287f7026c2b4815d1d8e0984c11839707f60d844e743fb908e5f84a04893483eb241c469817082bb026c10c81f502ba0fec2b489410aaa143449c4555927a15a44a085e30b4615522e0c79723f115563ae9531082624c21fdc15d121a24c43ae85b1043253648c9415d813605744d7945f2c160fec2e089ce87f7600420789cb120a27121fcc50d143d0d5e8e891bd052244821a8c01f0032049c07d41f5875215741a885f10bde0fe40fa435184320d444a089430a3228321a8c15d0136517c1a883a32f9d0d4604d945f0c4a18a430b80070ea61e6436383570eaa0d421abc007043215544be83570fc643da1fbc6d91f7d0d5e4c0890686a35cccc13926e82bb0ea401186290136517c1ab85f50022185ca7e816712c609849678007087a06349b98753206d026e04d88c1043205741a880df07f61f94477974486a3057408183f706a221f40fac9391286189431486170e9a1b1cc23415d87ee24cc1a8809b02ba0864312861f12b2265c47886e50f4207d2478d11910fa23c24cbc11b1446446448043f792660d440ae88c107ee05144e7911911f20c54bca89c487ef23040ae809b12665b641fb4959921244645204935ac72564c50f47e38a36146448443519182026c3f1815d126a0ac4460835102ba24d41588a3711820f6c2f58bfc926b026c0ae88c129e64bb47638967120e0c44bc943f78ebe0fdc41888972ef228da158c175056124ce04d87e311810ac622f801108c200642d989a70a8e24ca04dc8c10136291410c8a3f25d22224a0383fd2d1226da04dc2191182057404d892f02ea53cc4858a4712c60ac44a2409b918205740ba893511ae238443d88370136251443e83f713a924d61ed94f3148e1da451345159282099608d8a2282bb23040ae82650f46086428a8a151482144c2f3967b0ae75e9c4454515843214545228a190a3259ec44593e12e72289a28ac3db22be198c96993c3226509962f883a90aba17bc13283f9834245ca132c5f702ba09944a18a4702362892132c8c10432099450c83f911d6217c6a38a2684cb086413289370a2a579c49c42658c4a057430f86e522be099410c866f0daa43ea132c5f704c9067631286170d8d0576460821902ba)) (q (ReplayFast.packedGroup 6 0x106c5bd44a98952548234ac61b26dd12ce259869492bb1bdc34c84db0d8125664ac822d045637d24accde9046238d24a8d3932d9d253627c96a492930b74b58484d90861f040644317909a0b8c1128316928b06640ad49438bae17140e249418b1a15fc0cc493d849e080a49ac655268524ce01e96f0926318d411186550cf124a62458098909b0b8c42649278b8a15fc0998606924b062c255492386fa5b0a490c5d70b8a071a1aac55f0ac20edc1aa491d8afe60ba0a5c1b7004a06d40a54533821a135429946df8cae5aac61286de923709fc7c749199232246c7b1828d1eed246e151828f237124667be91c10516484248bd89b2e120a048e54913b1364812488c91105260a6c1409124922324447ad827d1ed9244614182951e9d2426b4b849925dd23de30886130dcd22ee0529410911f006400f80f690cf2b5c1db890e8ee31684a42474397ca01bc57e469b82be01bc34d47078b8e13fa27dc5f30b1213ec2ef45f9815e03da2bec439276a1e4200ac015003603da1e3d6a3078b0f1c1e2453380c612549a888670a6514ae2be852b225a0a0488e452b85260a1c8db4451a9c24df208fc09b023e14ac29e89a3134a26dc22889b10b5214242f385fb11164c44c0589ac8ae7179c2d4960f2a6914ae04d846108c613fc3698451136226dc2d4983d281254d2228c09b023e26dc3ae846108c6150427f86d30c2e54d447388e92622225c4d685a30ee22694336980b29f2268a08fc9a5023e26cc04d89b70bde5d644d687571345051e24b8f14823f047c30f86250136118c23081470a7e5c6a0a3c9a3023e185c31289b30136118c23086c7028e13fc283812d22be123a0a3c6d3136626c44d285f9111e22ec29586b7028d047e04d84630c4a118430f811f0aae5c6a0a3c707136d047e00f8019023e03dc43e411f8ae6051c4d988f7023e0c4c4a6830f12da0bec1f88450823f047c4db4601828e53f208fc573136226cc47b85310c02223444a888f112e1f3c45d88f71366242447b845f003e006406d80f7023e051ca2f81a100d253f40ee899920721d0c48949098136118c23085070da654344d24573936226cc47b8531136e26c42f3899f0ae61802228c00708a123f64848a05133e0c2c47e4909922226cc183890892230c2418a88f6921b1c94c18490588124d9247cc2f31a95075605281d491e34ccc635480d8bd62032372c0350dc914662f6851887f316bc1fc40638c6e018a3f1c5610fc51b4614786d09183048c731488180764bca122c2452dad1dbe231876e90fb498c04d486dae52026a27ec5d309f9058601d8160908f0af4b83483b8592596a05ac0b510d90bfe18382ff11250e269b7861b272908461c48210904f0964bc5480d8b4624a233ec1630cf91f8e2c697808da31a74368476fac56026a3aac77b2afd1ba604f80c68dcb18ec54681e28db3148c29786c08cf718e496d40c3818658c454a40c3805e136408480c28cc70a5414d8f328ca31944761918304624652328c651044a089c77646519db608a4901456f8ca215bc8a346518cf644422b7c21f0446480a2aed0f109b643922aac6392d2d14662888d3a891f59b424786f70df643e2247d0a30de64282043c5b7010e064a22cc80906310fee0d080452a2253ec0ad43d587aa41dc16e906487ab0b8c16b908e86a341b484c82e321a5099688490f70dea4412130c61529a9086621080f1209d0576203942481bf1074a8e409b86a2037c0ae826504c2116404d821907aa5fe42ae43d587da069c00886250046007c20f925102b65764bf78274843318a430b874d02ba072c10c801f003203e42aa85191f81099622c815d04ca037a130c45901be08641fd8261000e57842478a371446259c50985ed0cea0f52247c0df08b20fec13080072bc2608c423957512690fee22c815d0396037c10c801f003203e41fd8907120216a4c0d8889280e123447b445982ba037c10c86250c52187c30b85f70e9a11642b486e50236441c36a8a2488b3026c2f783ed034e008c92843f98a2e55421a8c15d01be19441a8811b13f10d460ae88cd01bd026e04d821902ba0ac41a883f90f2e27a42b7899c87f3189404d82190c3e27ac37286d50c52185c3a6910686a3026c0ae80df119a2762158c6290c2e1d3488541cd8b664f920aec09b039a11640ae896113d10736158815d01be073449285b106a2273c3af8a3702a657221a8c7db08b10ac622c87db08b2037c10c83510b0e0ac42f793e50f3640a40a683f9091e30344e5448f8bde1d7caf2883b143d0fe63ae95e514750ac61fc80df08b207341a88587035a117c3148617003217bc9f282b10c0e1e5c4fa874d13fe153448c89bd2e06354c2478f0e87f311640e683510b0e06b4008802307f217bc303854d02b6004400f96212add0fe621782190c4a187c372879b236244221a8c0df08b217d4967859d30264bc20e6c459039a059c2fa80df0fb64ebc96783f50b3a60020e6c45902ba026c4f485ef0c3e059c2fa85b52f1a18a43b786070342059c2fa85b52f1a007c00c81dd03b60dfc07d812b29bd057622c85f5013619441a89747039a27742db81a102b9073604d83512e8e122c2fa80df04320fe40d0945f29fa09840ae89e50886178c0e643f992c60d46a2f80df04320d444e5875f0bce0fe41b943518cc6108431480df0c2e) (q (ReplayFast.packedGroup 6 0x72c4a38d95146605c456f89f70f2e1504c428dc893ef27dc5b196fb1b9e251c6ca8b8907e2251c6ca8a3302e227dc5b18751172a309490a83df1ae252e469f841b243611149034c25888e113ca508d00972b0c2c6804b89928e36546e78a3302e232b436686b9061e1d441f49239089a4a5a56fc9f726f62d8a519c9471b2a27dc5b185b5189e373c6e889f716c61d740ba937b1b62150c33795991b9127de6e889471b2a27dc0b898a913ee05c456f8aeb1b6228cc62586751d912b7e5198c4b128e36543cb8dd11b9e16c43388b2b14db10746804a3382be251c6ca8dd12a0235c42d889f702e217bcbd790291a7e05340bf49f79ba2057c3ae95331a0127264a389bf97ce34044df81d102e1251e4668dd083a307444a349bf87ca271c6e841d18da61b5c36e8dcf03a237224a3ca1f143a2724476942f128e37344fb983d16c6169cbed8db0928f287c50e89bf16c616d44a3937a937f05d46d885af137d27de4e488ed285e57da4e4d4050f2234fc1fa90309387627447649bfab6e37424ddc3f507fa4ebc6b8490f8a325334acf44f589ea243c8a882a31eb1243e14f82a11f1913d67ce916d053a4a321c3c0b507890e161c2838709e921162da89d889f701842c485df09f654da3f0c6e3208d15be2b7865100764dd2279c041040510fe28f967a84333bfc8ac822f2525077e0ef80f10a8a074437182190012003c422881506521c4c38e9341042e10fc422964d008204e221fc43d037e00dc43b87e0887b00fc01c8138843310fc0ef80f11232151421e815b0c3218ac3a781eb03e240da0efc0f1264a059c07882190a8a24640ef843d264a165c53685db0b8e074440a83a701a2070401c84f2908b04fc01b813c902b24641978085027d13ce09f871d218d077e31581eb0c3207c410c80f10a8a077c09c813f065e4c940b98167073a06dc48741df83a20864078854503be04f4197871d264a05cc0b3839d218d130e4dd91cb108a0a1c8a441df83a2086407881d32fb2165c0b9816714da171c26185db03be20544e68a0109e628ca40ac12f03d607b44df8815073a270c2b789552f6e253a4e1c71512b649c24dfc6d307ea270c4e48a0f137e13cc4f949c3801e005c4fb968509e6270a4e4c5a70bca147cb1c961111161d9c26f89c8843303c448c8545066204fc09e8037043210f20e8c0f10a8a140c45e85db03a110f607880252aae5d2481242198a8a03c4198813d036e18ac0f5861915be08641a780f11eaa10f4487c74f121d172e2e583d286af0d5c5ca828517112e565ca914e982b0e6cac2493581a2022c2db97b329ed0c76170831d1269304e02786552881301e76e82851d9919ae2c185850cd52ff68eb82e71fc51dae3b59217294e3dfa48cc463123102de2e385cb016d2ede8df8f7b0516483a5ccc281052e474a3b5c76b23b60a5c7b94b9586ae09fc8984b89a3a209f49064b2396462e24142829120f92e26826827f20952c8e829908304fa426258fd7fb163e491c90b4b1fac0209fc89c4b1988c2118c27f809a960f1184231809b0a8a2b6a56ec0a904ed2b6e27f8a9faa5a327428047718bd21dc254eca9d2282472413e91fc953b2a748db829122392a76142827f22592a66886910f04fe444a48dc91b22f609f48c2491b85220a148bc491988c229b404d476b850209fc7c9474b92321d2c3b5828112351dae3a591d5052e3db23a5c29905360a0c7b3434b8c561dac012834b0e952a4e64890a894db15142804a2f94da28ba546c027218128be517912c81074d2c51e8082922f009c4ea891721452756013908c922f09f482e4663922e198c82e82931e8d245e8268c2f1e71244648889d483b709c4a1480b38166076a139d1c31ee20a6c8fa420584e609c430982049227605c48b891293ab275454682a122352a367a882891ec529b6b87911d050645224a8c09f12a22a5252bc29b1c8528ee3268686945f5c348db4a2d834e0f42515d06b217e088c8284a2580de2e0a50dc6d72b6d26065c48c0d170922beb7d815a8eb70d6c3ad90c5115e28323adc98106b742dc855875b06b6409c1c590c4942b0f2c9c883d093f727ecc224a0da16e41441af9026930b307c20e8b86930343149a7800d300d0eb64c293f713020eb483f49fb889e57f24f8c9f11826103c60a49e993d230d24f8c4130832308a4b0d6bd12c2304a041c083032127ae3cd860a93d316a4c1e9721111a5f4c61149a7934e26923cac4ff0a021b4c06d8d370f292786078813c93b7130c27f49d982ce064a1ffc3ff2b252756488913523820a1c7be49d38bd6273e3ae89cba98a5de24e3c307138b101c4e0d49d292d26f637a86fd2145030e15080c29377211414782a1223926de22590a893671bccb6549b18c6e00c423549af8de654e24d6c0af01f526ae4d38ea51f76042c84f49a7934e043c08b8e7e934f3a640868fb0934b427c75281111e85268e38c871f097d26862038409174d267e27c8552933b18d411792da8cd300a4334455d8aba3d0a4ccc5d90b9255743034997aa36582c2cf85a516e91e2632a878885d349dc8ed82e9234926069fb90ac88cb49dc232924e88170d0420544658762476a205c40b040e11923b4c525261e1da24b3c9671d8925f62988818828705ac0a1496792ce46824b6c0450405259e117911292c7175c2e281c092c3) (ReplayFast.packedGroup 6 0x32484c4f8ba3a2598c7c549b18aaa494c4d84e918cb63a4283fc0572651082e000820aa0cb013c7c2504f9d3e3cf408990cc83ff07fc9a586132bd5411e53a95e8a087472492d8289228140ae19a80d50675407e8aa828923ad310e53f8c4300de2c1277cc2f318313bce77c927b09323bca77cc493092a3bda75bceb71df20a247675003a03e4a124b3d02b12cd3f368018f2905423f3281fc213042a004cb76503d8c2611da815d02b044608a475b50398c6a08bcb74899ca057454477b822123414096942914f05423e2a80fd1d10512453a805c90303a1031e26d80c69a1334247bb4fff821a3fba7fbc65b27593dfe009800b012d35c66b88f7e9ecb4ac49924d71822e04447c546ad8cb6190c3484077ad461ab4358807697fb3d9477a810f1d1103265fe8fb4818b35c41314003818a000c0644fa9a9ba02427c2c02900e93dfe73c8f7d822a3a927b9cf731cf2041c7444f73821604447944f718346056a0e6d6fb039a026207cc6990dbd017602e80f8800b1ff40024bfd82163a7a16dcbfd05ba0b6c802423f80b200dc098823e8dcb124c3724f6d891611ca7b3d2532d5d3d9608b810b1ffd3d8e08180f693670a1c4d94f5b8d5a20fa7acc499068526ce0179386907f0ab4ad4446b9ad200d441f846a915b227c450936b107a082c000846a8aaf18c44d98557115a000c3df80c49ea70acc3f84f51831659a24a4c02b2d6e267218ec705063924c611682d70c6a1954498889f11424dac3f4820b00024b6a443c94900064b6a3f7c71126fd12c61c1859a894b1fbc4438f40847f5f7404a84a5096208fa372c4d50dc909a616b86550cf2221c1344f4981aa09d27a0c6f32d593cfe15480af07993c5632482bf2cb9031e01880c708d52136018829b09b621343d34f1184f6605a787c5c7313d3c260c581be8aaf03249aa8d68826b04d42ab4f0784f61b32776c6472ab13b6e10e84a29d9b0274b5f4ec98d7e310a268c4d117993b1e474889725d53b0e2d293d29a07340c08d8d189d2313e49914e638c2661c2721c27b01b138fe01b984c894f129c94946af8d5e554a581ca51169601c45814a25944a2bc40388ae4944b01b45124e359c6a5b3406e80e3158138d65338bd101c22e92708cb4902362cfa605cc0b18b137d62a589352a4d2b4e570811b15a5313e5f68c4f17ed37a65a6811b16a9294e52d811b14a53756594811b165d374e35386b1274209e26e8c5ed0f0d373e6e78bc307fa2f3a6e7c409082a356a6e6c6b126cd2d965b28af902362dd26e4c6af0efd36d63ae89a89b63424485382811e95368601391009b2b16846478c8d0eba19bc4d449cf9abe273c6b14d75804e4342149c29320a532468688c9120a50ce613d83389ae300dcab04d6d8d721afc6e94d4f883252ba6a5c6b90d7e2d9a69fd4cb301534eeafd90b69a675dec6784d2f9a5e29ec0398abc9a5f01bc0368c3699df33bc36b86d519d133be6778da0919723a440d88ca9a4b113c86b4d1788262272689c75d0cde5662688c67513513436070892a9a17026c078891910f9342676e81051fdd325613d827d0502414c64a8f3c8eeb50e43ba4c5598aa50c2682c3fd2ee52a0e20397728caf195c5414d01963253ba4d9c631136526de22489b692a30a244a84533805a14ca061c09d01852b3637c8d008983171426049b1845262ca4cec02b13391e9e26d89b080c700b403145cd80be1e9a27ec5cd09f9137e2f484de868708a41a145f387de2b3227bc5f309ed050e0a197d69a030bccb644cfb80d235b23eec4150fb933e60a99042935f194c4d74cf3919a29222ddd5c328ee042c2dd4ce1880e0ff459246df89d60bdc36f4cdd95da553c5924cdbb02a2ecc0708bf099b31b7420383071d21132e370826f0995334e6ba892b898a24aa668c09b0a8a2c62173c2e730b5333e0af93b89257142ca9145ff925617fa666c4071759332e18a83071a25077eb8081de8adb4fcc21a857b0ada51b244ec6dd113a5a22664c50101350ece2d0850b0765331e20383fd19c532fe5d08bf1121e2fb2658c1a903bd32b62038409176532ae1fe84091795328620383fd1745326617e943a99230a8479e4c5f880e34ba2bac40718bd0b9e173857499034c0429d4c7d8b363186333939c98bf0ff466f4833a65620ca627c46717c9312e625830706223082625caa906062a125c4c323171130be7f792132371309683390a104523a62059c6ed2d4602ca5f3c2cd09e60b425cad85f167d0dae921919106d6495a0d5c1ab01ea00925c4c6c50d0a1cfa5b1c75d080e4fca56fc6dd0a225db4a9a4a6d906215eca5e44cb89961aca519d10505863d3250fc1690331287638090ee91871d9c46149f782821c9c16a49c98bb2176c1e74795833e10543ca49bf888e42624ddc3fd07b6504a4a3c5a90eba1074229445ba94620e458f41d19392116c5f381d11ae226fc6e6945f1a7e58f46e8445b83a235c44df96b91b9907466e889f71b2a251c0e8845b17ce05c45b189bb1a4a34024fbc9bf1b9a37444fb8be70fb634fc519947093ef37444df8dcd13ee583469f8397308927de4df8dcd1ba22d8c536943c88b726fc6e6894717ce1f6c69f840308b507464a38be703a234024e4c9c91b2926fe4fb8be7143e28744df8d952846517c4718b631a7e57346b84a33883234024dfc9bf13ef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14de4e28a608a6b10244e040498e661e5c024937b094b0e9c74e447d93a605c2177c2ef0a090e0e5648d910a46366a1c0c67502190d160288b7b0aa22e1217cc0510cea0bc64e98bde85df140c2c181e78b8e181a072ce5f19e102865e886dd17490126399879701420124072833280e3079c036807116bd079e567807314b503960fe8138809302843cb80490665030e5298a488093012406180a10e661cbc39485f107ae079c0908139124e17bc0ba80d10196039423883cd0556125487742aba572459414491e283cf0124399872f0e3a1e5c0f3926926f60e9a0f3c17500920284399872f0e521c742f8937b0bde542409c857f0b06161c06880cb0a0a4c9423883cd0556404496081e722cd0aae2f885ef01960f342fb82ab068a403424a80aa855713ac1c082f319ea2eac0398dd483cf479c14482f3150d012606180a10e661ca43cb83d70092079c19942a5ae762c2a0f3c1210be204e449385ef01960f34997813901a2039424c849720b211c48f082892565039660c8c47080e16f4622404981421e5c199822f01861ccc397871d0f2e079c75f914b1c7245ac1528499009203948ae404986fa5b7402483a483cf08bc05087330e5e0f5c0f38cfb1c663f448a282a505560bcc17c912122b60df481f42ab855619d4039937b165d0aae67b89d319f90a962f885b31666165c63041e7845e08a406180a10e6612640f387970be20aac7e28fcb0b6616d41d2837d01ca3f3a0f3c1030e660bec37885f707ae13ac29b8865110a2b340ba80ab027202e41528805105e10cc1fa80e5ae9e2682061c0a10e661cbc394879707ae079c0618301269212ec17780e505e20e0c6208c3d186e16b41e0c5eb1b690e0e0388d8d077e3642178c2f1186e126424b92b485e301c408642efa69212ec51e83d705e20bbc1e0838320220bcc17b91e726b246ba1c1c30120364d2417982f705f20e049ac8e3d0772469a1c0d1ef0a66478a177c10d0cea01cc5aa85b5291d04366c689d31b21030e0f380a10f2e224c399872f0e520f5c061810d124e0bc417783c1068a0bcc17c838123ce4a8c1dc96e4868b3f4c80b8289068a3f9a1c0c3d707820bcc1c08382878333c467583bf8bd6168c6da4383a3de14cc0ba958f23c50e06493834485e3310460b80510dba2e040e98c3a85df08bc1778fd1068a05d489082f319e219d467242ef845e1264177834502ea3f1c6728d8d1b220bc4c1242ef8932040c44986f10bee13ac29b8865110a2b341a289d4855738047e28fcb30ca0e0c1c08c7c83cf02843cb88930e661ca438e80c303ce04e4b708613107e36820f3c0c301421ccc39787290e3a1e5c1eb810d124e0bbc15581e7068b17c4b728c9d07820efc2f785de8557224c15592c9051245ba177cc41187a54d42f5972a855708bc7eb916b093205d46728d8d1b220bbcc12410d81861ccc09c40e594f62b240b88abd0eba16842f58d10818702843cb833281431ccc39787290e3a1e5c37885f704f60ca416082ab0576030c072810d1ede29ec05081e7a3e208bc893410da03240547988fd7022608bc53d40e584f61bc42fb853501ca0bcc60b8aa1021a04147ab822f1f2d03960f38aa105da03920f3c1e72022044c79641e78d3e079c32984a520263cac7e886310052027c1178951133a40e44ab969105e21f9c3ae949700d61ff43d2860f11ce09ac1a2847c894b12640898f231e5e08bc31a84a5133903962f88a7b15922a8436e8ac127c6141455e85830b2e16542c4867518fa3f6a061c2bb05560b04194827b0e661cbc394871d0de217dc07280a123e2449c11780c28143155c0508f6f0a7245ac96189491f3514e602685391eba3e7c015822f093237dc4ce4539814200a476687c10f5a21a429c92c922de18e426c869d0d8114e624c89490a7213648b84557a03240547988fd7013e044c4a440e58e661cbc394871d0bee14d42ab804d27361ffc3f580e5021a04147cc8f571f2e08bc2aa40e5a73620043e180a105e623e453b8aa901ca13a49bd87ab14a9155e399872f0e521c7437885f70aae24245408f231e5a08bc24c8a770dba29f2540c029013e02fc3de87c10fd61eb44348a81202e3f4c31c84d91ad12a064ce84991faa136429c49099e563f44808809f1291155e39787290de2155c0898f231e5a3cbc11786310ca624222abc7331f7514d63788a810aae3c9427585351e9e3dac117849914f914d60148ecd0f8221a429b8535093213648f74f25a242479c8468f688aaf3fa47f38fe51e4a13642ab4f6f821a04147cd40c3a3e63fac7b791eb0186449a540ca811ed204347924a81820a044c7f24a7d94fa303c5404ef39de64212855c611215512c61c084b0a15b192416486cea157186c3674fff9ffe147c2868d8aa11f03543664d9f8a22149c6cf4d1d99ce3474676508d813a25224f1c12313c53dde15c8f76a10b4a0c77a849724f140ee01d937280b7016c25b41a982da06a2496c1a11259332623084631991004e00995b29eef02a4a414d719ae23b747bb811324193ffe6c7850b1b3d065e2c681969f5359f479e488780723ea2405d03b20a5201e2938c3886330a847c942dd85ba0c6440588070fd61ff44434c2f85665b9216dc2db185d2ff65fe8fff1db93dce332950e9d2309ec13a47178e2e3a42684cf731a113ffe7ff920c8193) (ReplayFast.packedGroup 6 0xd121c0c9d31a55029e1b180ac80bb029c02487970de20f5ca79838126f615342a087270e5a0174a7e884507ea053432c93cd03a2370c1c2cddb113a3452035c653159d01769bd85090b6a17bc2f883d70a6a0fbc3ba87a519561eac1c2806b076a563c23681a500ba16ea035c4dd060e0c44035438588ce376c20b8c4e80d743648748e211d46439c21486bd070a01acb97906e8f572fb46bb81d110461f723d2cbe51ade36dc2b88dbc8eeb29cc5678abb12ee2acc0b58193029a194e38581708a6b4dec28485ef076e15b43a883f30a6a069c1da453589ba0c34272ccc12bbe32ca26ece99213a125c85043b7959e2b6456a8a9b098a17b4acf86bf11be215c26e846702e10e062f780490f2e13940d083b70701052e1f985870136052a26fcb5f16d62cbc44e8b68870313940d094f3014e01243ba85350a12150438d87270e5a137c2f783b5070209ec3d2806f1d323a8c7558ea91d4e0c4431b865326ee22843f4889903c6257474982c51ce90e062b6806f07023a8c6608467196515b60558db7121e36f226fcad5159e2b640b884c5034217bc26f885b3042562229ac0490ada1d4429a47a59276370a3bad4f314b62d7c3ba854116d22dac4878b2107de2d241fe889d165d1dd6a798b5f034217bc5b883b516d2148ca2b44e5814e012427287748eef0c3432283b921351396a79854d2a12050409f85830172035406d84e50eee1024b11887b105a6282272c65915fa2dc45b48b5f16421024233959f0d7e235c46f8859280e215c495879109ca2dac36989da8eeb16f434f87750eef24ec5fb477587ae1d0e2048ccf2e4e628234fc3d715fa2dc42f587850812235c4708c05106e2d24c4383ef164116f652d856d927605c220bc4092c4e4fb2053c3d7014e105c2a4d4fd07ea14de2de977303a114d687a90a7022e3ab220bc0a729e614d42a684168a6b029ca79879707ae14d43ed97748a6b1d7429a93b718aa4fcc1fa903107425fb474e453599c25dcc5ab8b3f0b5a236a267c9d303a1105e3ae853916b6105a1dbc54d03a64cb4a848141027e14e404d8587014a035406883f302970edc1dd814b099e2472252cd3f0c690e06186945a85e305acbb340a78092029c9bd85b50a9a150417842f987ae0be41f789d3178a34140e842f993a607445f7890f17350bc61eb847d0ea23ab4853811102163d2c7e080a5036e017602e8192839f17b40e840a780922334a7985ef07ae029c2a68141036a1d441da8ead21ea43ac24a82f0814f0f5c466875d27e64edca7980a707de2bb471b92eb0bda4b92053c3d716c61d7405382f9061a2a1a053c8cd19e6297c53580738b6217b4ab340498f2e1ccc039804926f636a41eb8c0316a9012603980490e661ca43cb85f126f617bc05381a10c0e15fc0e7832f024a0ca407481c111260f341d38a3d0985073e1eb937b0a720fd405694f3039e0c8c1c043c180de3bc21c0c5ef0c0e15fc2f8889307e61d442f98027220502b62de8b50814f1ccc039879707ae029c19781752a1201442ce8b8117a60e041e040a78bde1ccc9bd807300921cbc38e87970be217dc07e979f27c6183c3038999039e15fc2c180ad0646029c27f80f70bb64c9a219d86719cd0d161a28bd329a62f3a1a2c11b02be54f40e841cf9a5e1292039c0490e3a1ccc39787290f2e17c42fb937b0bde073c1a294f30342181c2bf8433065e049419481d301d207041e68a3d074e14d4261812118d632a473880731ddd14d62618b2088670d1429c83f5034253cc2f783d70a6a10cc16081c1029a15b2219c5390a6a0f5c1fa82fb086620b44189407288a50143c7857b0a6e348c1f984251a7914de41793e11536567c56a45358bde181c2ce81a126f60f5c5b88535058214da29ad37b0a720fd417d85348a6f25e40e04345a6f60d14197832902ea54242ce80db05f60f5c6568537086e20b4418887b280e5114b11878f17162f942bd88288a6f32b429ac3d7164210cc41793e12b3e2da21a2c0db01fa4f8c17d83d7195a0d1429a83230aae10dc5d0882f27c2567c5f6453586660fbc1d3842b1dd601c4b9d434595fa102421b97f31059073e3998797039e4dec29c834506460fcc21287510a9243121a2c3a73089073e024872f05f6073c19780fd27c614dc17cc75d07ae14d44e38ba70b5a1dd20e7c7330f2e0bec1eb875d039e05d4a8488cd0b3a0d1417c877711a220dc219840713a62eb20e7c2fb07ae0ccc1f781cf0a6a4edc4e38ba2839f4dec0e745398bde4b9c2c38606839f1d741eb8535149216c43ba40498e661ca438e879700920cbc19181cf0a7118d62f587848a734dec2ca853919e22b245ec8b5502be037406f8da3261236441c1806f1d1514e69bd85950a720bbc71a85ef1126181c2bf82ef29e61d742ca937b0be217dc7df860f1f7a39fc05080270d7e01bc5bc85f31ac9183e6f48aee8a7314e452845958bde4cec30345398eba2a845338ec7091908f6bbd882d18bd073e024832f0e661c7417d83d726f617bc11e94f305de181c2c393250a72073c2ab87428a7311f4466853900de11e45d3455787ae32b421b8551905a20bc43d940727c24fe49e241cf87ae2aa452d8a73080e057c21b9727039d14de1eb85350a6d08f639980490e521c74378821d1d563a947548e7f0d321b7c74a823d1d3914e65748cd915e9)) (q (ReplayFast.packedGroup 6 0x5934197812f074e130a041c3d700d60be40a5854d26f6060420495090b0e16142bf81750bde01242f880830be619641c7812305de1b4cb958790871f0f5c1f7830f034e04f40e080550072205cb3481e108a10c7eb1b8b708107102403483d70106137a0c0c52b15f9052e035804902964dec09595768297012403586bd07ea074c99681a102ea0be42f7805700d20f5c0a583ef01aa1e6c0e0854d0652053401c881702b659a4a84859502da16142ce897b09be19640c087870d6a078441280b50d5e24720f0c24d11020e3a0c0c8d711be501c3eb878f0af606020a5c06b03a6012435e81a105f217bc02b83d70f360fcc2a687db077216541d089e30252070401c81e1061d01ae02b879b07660c7c9bd85b505f2015c1eb94f30e6615041db8cab00d60534215814b18960f5423e8a73156650cc55d447d860e2ecc671897719a90f560b583990329052e3a8921a80d732ac035814b17ee36046ed857103a10ede02482f907660c7ca79937b0a8212a4399850907de0edc3a8856d197e10243bb84e48767015c3cd847d063e4deca7e9577129a012402a80db07ea068428482f90bde015c03483d729e61ccc2a0872707e626b407d9401076641040e082cf029a08e403583d50a6d0ece6838d1519fa0ecc6874537906610da23ec31f26f653f417c805707de1f6c1dc91532f6e191463f431f863e11f417c804907ae32ac29b8b4928362bf229bccab00d2020a23ec47d05f20fbc1eb85bd061e0c3434f85570a57300c5fb447d8bde012400c94f3287d0be602b853726f648cc29b937b0a56015c1eb879b0a82233417c847c8a6f015c29b80510a560f5c3cd854d2a121674ab888c5280e274c66694968a6f1d741eb93f30a5614dc2a4c409194114de02481a70bde015c3cd94f307de4c0c35481c08a570f5c2a48049063e1af41fa83d70a6d0c7e2f7805700920064a79879a83c3244c29540198342078400c8d5283c306846a980130012005c02a8f64810752dc21a8a6d27e5015e04180570f2e0fb4225844107ae0c7c32981e113a61e94ae68d7e8ca7194c6bf88d517e9194e2fb8c0302190c7e3cb87c328be1f02041c7510f2e015c22094fd07da0f5c04189d31afe2fd420a90e081071d443cb8057088253f41f6878321c1015e024844100ae1af43a8817507e20fb43cb844b07ae020c3298b5b063e1ae4273926e863f1d74055866f135217ac18f8c888ca7020c024844100ae1af40ba83f107da1e5c1eb830f0d72139c32c878711ae237c42c88730ca51af67aa812b0a71194e35c865303ee07446e18d8117ee14846a384151bb6150c952430f91062c82041c05702ea0fc41f687970896113422080490bee0f5c044937b29fa020c2a184e7061e23240e8811b11c10c3e385937b0262198a02bc3f107da1e5c225844d088201241eb88d10d7a219402b848b0156139c35c8751307205c202bc0570ea22d6c0b8830f0eea2d0a187c751063e0c3c903431f81560c7c5cd48658ea21b3448446bd888211343cb88d107e20fb41eb84e70d7a2dc46c088652b9a517c6a848659b0233045fb86b9082a21a235ec7970d7a517c601886480af17bc0d092e700ae354a35ecc030d7923461f885f707ae53f446884e70ea224240e8890302e2046cc1c8b9a9213168c2f586351b6a235c3379407015654d435c86fb247123865f78d1317bd2346a7e83f107da0f5c27388d10e171c2c66048d1a9fa0fb435c886911a2106c20a8d271aee2aecba181b730c123463a8983914e521a63a892ac8e1717ac055886918a21c2a464c5eb0b4618d46da88d70cde501caa08bdd2fc2359a44cd4f51e8d220e6018cc08ca71d4432988c916d121a65d08cc1015636544bb8c7e8f871f0c0a246bd8ea22ddc32986bd243521963a88b7716922ce435e840f2435211608d81d09063300c6d4482fa5624b9a414d4192165208e309986b10211ffe74c90a1045e41323fccc0317a51f766cd8051179d1eaeb018ac8898717cc2614417882a105a024c7ab00911f0e6c395cd16ed1f063c190b88f57112cc2247a593a62dba3c1cd87082a2fea3bac5b10eba4bac90395b70eea231a329c65315f91dd69f087828d7b296c1878b208ca710545a4464f99ba2d2227dc8cd1b0113760b98426821b04345bb44cf8ff22e7a252d3f30af6220a244c06109f612241e0c61b0c3a1dfa1c0c6b7086e20bc9f08dd0829717ac9e6410d95f6046c5b3404980921e6a02ec70f1631012602e879707ae01240a58bd929e636440868b55108a05343858da8829701743cb804907ae04345aa937b2c9e15342a08d911b362b246d185ed203a56c442d410d80ba1e5c02480739b520f5c601404980ba1e5c1eb80492c9e01cca7e83f525960432039d64f0bee0f5c267811b0bda2f345e98d3f0f0901262f7805d00921e5c1eb80730a9a54240ba814101aa034406581b5068a4cb40e9814b0a710d160288bcd17a612945e7407380ba1e5c1eb834509ba01cc1f7836307ea40c41c095d7139e356c2f48d5e80e71e5c02e834509ba53cc1eb889300e60f5c1f987510fb60e841e0810c80e71d740398abe8a6b17a432744dda9e61d741eb8a5116962d342d685ed09ba224c1f788d91675137635f8dd111ae237ca038857292e14641fa8b4f0a8214e21a2c05d0f2e0d1220bc41317490d162fb860f0eba) (q (ReplayFast.packedGroup 6 0x1d645374775829a340c3d287751aa91ae602580070d721e643e1c98506c631623ccc6b90096187630e878794de01b440e8bf28c3b012c30e87868f1b3774c3d47879a061074871461d8096113c681841d21360c145694215842a084c30e93848eef1e1c44d8e412fba4ca404847758eba046caf281d08d73012c35c839716c91ae602581a7000e0fac81495e92496534415680d7056611541d186b90e8f302c5c346b98ea206340c586b92db61e1c4ac8e468d73055c0c6818b030e069ca68814d0d0637b444d8eb10f324b3c3968715004a115c4e480332e2a1ae43a38baf0eb31ddc5dc47478e8e35543d28d188e8f1d74c118b2b2bca57ca35ccae114de2abcc11981888af06340c3973525ba5bf43a3985d0169012e0258233a8be5d1cb28404b88ae0fac025841f0d060e5c35c87590b56001c1198b8b0e17624cc1e423387d61c2c5d9823314e51c2e2d5870b0bce1d7467c81708e1701b4c1e888d112e511444881828d73115c00386b90e165fba35cc15f0bce4fd4444887b0d7215ec9de92bb18411ae62f386bd00da15ee0af93df02e1115e025839708ae2ba457e85a90eba56dcab8983b0da61b74467850915ea50bc35c8af32b2a149c2e397ab1491115e1f5804b083e1a0c1cb857b08ae1d6619280d52fde5eac22a976314ea1e64136974129ba0d1c0128039008a27da2bdc57b165e2ca43ae87748af715ec0f4977b111115ee4a38b6888af296c4a38a4c88a7115c5d9404b93f6001c22983a32f5617142e197ef07d60354c2a80070c0a012c0c3818b031a5ed40a0813704da142496793e900c2166c3ac857b307635446a295291a7915ee2f3857b307654fc5c5457bb17615ec5fb8bed2a522f922bdc5e708361e94a98859f1a29114e003845312c215ec9de8c2a8af752bc47488ed112e4f04be88c211716507454244538ea215ec9de8cd508a62aca2bdc57b0b021ddc5d9940d1a291dde3a88419060a486c22292408b032aa43d28a728af71d9c2f385a90af61ddcab88373118a149ca0393fd175115ee3b385e702e2609440687c106e6106c20c84d51751114e18290a685eb16a469442338b5660f444694450ff62224a03830500da56e42c0818306be15ec119878d05ea114a3e0c75d2cc9115e3e2841908ad1e960b188cb27f91e1eb618dea8f0b089c74a47838ffe08b41158ea68eef1064c0047758a4e60ea385c14d2d511ba6447887c8da30d4ca4d46bd8b56057c3ec93f482fb16ac0af817d27e91ae6579843f15e11abe5768d21179514de29b925e8be707d45c644cb84b6132c2f9469f8dae1e32334c313136e160232cc6f32455194ec5681368be707ec31641df8a8a17cc2cb816d03bd17ce0789417196116f636296708b03349484c42cf8b020b3a2b8c6f91eb108fe121823e8adf09f4498456d80924342056c50b0159155e3188f4089971df42654537888226fa29ac0490f4514ae0918e3e89cb0124b4544df8092505226ec1310246332406880cb1ec9130e090832d11250fee22283fa895308a46094489ae1624d20cdc77d033511f614786e888a3012486440e181c22b7a1a5c629069510a648d8a98882f08742b743f3845219a21f7c32506560dc21ddd4db18b90ede2a289e08767104c62e43a98a36364a1c9c27b08a2615c331438f87fa105a1c6d32509ba3d520d5c59f2d75021e0b394c7010e06aa1a2c02722090c3e35f8fa0859f15fc1e682c7267109ce08d8b6a847303741858ff0815b119c2f480ac83031adc0a2414ba6f211bc39f40fb8b4214d2058ce671cde136c6ff40ad88f64bea053c5ad2ea901ce2d7806f0a46539a024c0492bf901ae2a084d280af17ac4e54049814e0f5c024805700d601cc056923326f502b62fb860f16aa1af41fa80ac814f02c4053937b0b6a01ac2f78057009217c42fb83d7284e593c39985410e4e0fcc07d81cf0f0a235c46f940710e6052c0c0811b1b9e525a0c0cd9b1b221dc46d440fba9fa0fd40e7878511ae501c07d9497295e34c207dd4fd07ea55dc02a8167034203ec4d689e309124104167839904721f8c2cd87590f1d02c6035805707de224c02480a726f612a42f785f10bee0f5ca13964f0ea21bc439985410e4e02c43d581cf0f0a237c46e885710e6225c0a581811b3614646d1418182361d74bbc81d082970e345e740b1834e0ea4abb94fd00aa0eec1dc80fb13c609cc05885df1bfa39b43688e64814f01cc0358057009217dc3078181029501ce187817500d6015c2fb83d7014e1f741a2811b00e5029e187817700d6015c02483d70d7a0fd40538830868b0d145ec41cf8bd6073a187c0570f3605dc0358057009201a42fb83d703021eac3fc815f071e366c1c98d63061e2de43e88d56872701ac02b8d9b07ae0fbc44986bf1ba234cc46b438f82be16c4ba9438d97a61dc45e6430f823630146b142f98a864aca0c0c5ef29e60062035c06b0297015c3cd40838d721afc5f5406b829601ac17c805707ae15349bd81810812020c1878429184d0c3e17c806b0a9a4dec1eb814b00ae0604204838d009205d42f7808307e603549988055061e54221c6c92f0fa628fa187c42b0b0e16141c9830f0072205cb34955f07190c3e0e0946f1469020e1eb82f9029601ac2a6937b00ae060420495090afe17bc02485f107de0c3c1c78083074256d21c7c3ef0e52) (ReplayFast.packedGroup 6 0x57443cb809908aa1d441be92411e3e08948da41838b5660f44469445112e179c0ea806d0d7a060c4488bca83ab624455d417f80ae012c0bf85ef193657442b48b41167a2e545a48b3f08f619d4a678b4282ff012c0bf839716924ef45a2417f80960cfc2f3817f1a4e2aac68f852710fd05fe11c817f0a4e07542f3953e84732aecb068a6483ab62ec5e5417fa71e35da086c34f1601015ebe68057021a517cc13410d87c253f202bc10d00ae0e541cb817f17162c2c0af93df18ad05fe17a810d00ae0e541cb83f1009605fc1f885ef24960c9406a97ef02ea08e20bfc17f1b0e2fec1b081ac82ff0e5c0bf81d507be58b4334817083ab2aec33e8d8082ff2d245bb8a5b06260f7c3a881d502fd0bd60868057072a0e5c02582f5186a2c2cb168c5686c30f7c6c342f5821a015c1cb804b06c25fbc0a682f5077e58b41cb89971bca58b41ef8de30ed207421dfc04b00ae0e5c08697ef029a0bd45ba83df2e6e2dc21b0c36107d60efc6f243eb82a658b417a43bf82e2378c5fb806d0a62179c589436196922ddc5b88a5b12fa2dd21a7cc332d522dfa086c10d2fde03541928057072a0e5cbe681752c2e08e6a6e8f51026e58d40a0418db1322972086c10d00ae0e541f8804b0ea261240c68bc514ca19f45bf418d84720634a858c308473542c6bf418d82be324c0b88c6d2e09043602b8395072e012c0868afb15da2b941ef8671077e2bda086c2390bee046c02b839700961d440c68b3f021a17dc08d8395072e2c141f8831307be4a740eac44f242906361ca839706d205c40ea8a4f07be063211cc04b00ae0e5c1ca834f047258fc1b08787170d0d86b16815f02e2314c6498de0847358fc1cb836904722db41b08b72869f0d3c1f58bc50d5e2f1a1f5c15f07d62ae46c18c9318650fae0af96a902a605c46bf8c9318610d3e4cb8b43149e2d145808b470bc614c469442f585ea361202bc057304d0bd65a496a91795015e1cd83f10096015c2fb85ef2df6492c222844f01460bd406a97ef0c0a062cbda813704f2398c40942f58ea20bd420583eb156630ac0a2831307be4852051d42d01460d3a205c151028a0f7c90a9275082a298c1898b7c85eb1d4417a8abb186a349c6c3840b17950bd63a882f5176a046c68f42f58ebe0bd45e48bc52cea2f0a17ac2f5186205c46bf840b8626106c90d42f58b46606202bc39b07e2012c02b82f5064a0354bf783fb8316194a1f5c3410ea20f7c926405780960cfc02b8d552c962fe46f183df033e10342f5878080af05dc02b8239028a35341b0c67107be0efa02bc75f07be0d8402b8bf2867f2f1c182cd85023635ca17ac75107e261243a8839b00960bd455d8c351b0e0c4c885844f214d0bd61cd804b271e2aac61181450bce14c417a426d8816346211cc239072a0e6c59a423996120e5c61441d594960e5c53c41ad882a34ea0c6ca5914b619c41df41819822057ca4a417f87be4a720a8c40f301a05420bdc7ff0f063a4c118905a82cb168cadb404b8096001c1f581650fb65d1c0d684210d061644a2985870b1a238cbc185ef031a070c9f286170c3e004408f83fb0f2e1a343bb896912be25942f698250f8210640c041658096001c1f59783031a05fc2f781a7038605340b2817b171657e45c2417b8bee057c0ea8a8518424aec3ef87e5288a23bc0bd94632e7653cc62d41d58eba046c53f9867183505960b28ae525fe15a44c041658bee0594585811b160905962fb83970ad2059408d8c2b150a5efc610418d87d617bc0d381c501ae070c221844f055a108c0a488ae82ff012c1f585ef034e070cbc1800702fe063419f841f08aa1e5c0ea8bf71a2a05dc11c817083ab05342fb85b10eba0754136830517622ea41898774860b01b40bb83050ea2221c773426d94e2286c53041d58eba16c40ea806d27cd075608d9809154906360bf804b0bee0fac19f841f072e11543cb810d16e219c43b988c5280e54d436b8ae902362ca20bfc3eb009617bc0d381c3029a5e0c003818d02ee16940bf841f08aa1d4444387972bf207540368eac83ab2b8cb8b8ad482ff06342d283eb009617bc0d381c3029a5e0c00395f904da05dc229806d02fe075466a44538b022aca11cc06d03a906361f5804b0bde069c0e1814d038a5e0c2fb800708a6107c1cb845529ba49443cb818d068e030c08683cb0572303457e8b69165e1adc11c445380960cfe2f783eb2496069c0e281c32f0617c400383a326f615a4b7d85b502ae061c0c586e9088a285434182b327d2115c1e785d50ef6619444d96450d2509be2d9977e84db114c5de42338eba619a0eac30501ba3a643c68fb0831b075407b404b8466012c00383eb067e0c9406a97ef2f56063420f839714ea576422a814906f209bc0ad8747007201140a082d511361c9cb96418d800e012c19f83eb0e8e5eac2e285c32fde0c9406a9855074618140ab818703160634bda8137259e09b401280610b3657c453a83f50eb21874681433f867e107c1fa804b000e1ae43accbf9304a2fca35ccd030e8e18763d28798867f012c003833f072e2d943e1804b067e0e5c30e8b648cfb01b440e433f8096001c3a3804b0d720fac53a833f0cfa27ec22a467d889e1d64681841d0cfa1e666aa98251a991dd633886b70a5222e235cc04b000e1ae420f844320521d1c3ba8759975e)))) (q (q (ReplayFast.packedGroup 6 0x48410388930bde0bfc59085c1198a001c0e5814d2aaa1adc65942ff82420be45d08007039603cc34d80aa85f3001c0908207112626544c981a1284650844718b2118fe1aec64741cb824202ac2d0800681e704841038893015617bc07983f50396524400383d905f20bfc267811b0cde61cc60697c519090f662f7804929c614e40938f54839704842f7804911e623d428781a1116503ce0e58121040e224c2f7804905fe06840e1814d07b2524407943d995363e1c00340f3824201242f781a10386053405581d3000e3e1c6598cc501e632ea17fc121040e224c05585ef1742297c5cb800729221d5c5cf41cb8242081c44981cb05fe62a428742ff83960be409080ab099e19bc59542f98242081c44980ab091617bc0248a9b2922133c65986cd30ee001c29086b701e6119c17c8cba840f048410382ff07ee2a6c2a6937b000e24ec59042ff824202ac24582ff040e10bc0909427164233143cd85ef009218244f590d70a125a3c1f895e91976150c35483d887e310241f843f785fe1e2c63543f18daa11ec3c894bf11d616fc42f84ec87b302ac3018b2130ea2a6a17fc3e50242081c05580070b4217bc0248ba112f2541a103c0070bd6600a0fbc04913a1048666181f702422c74657820702e631ec3af9751000d081e97383f502420d8c58e412182422a5c4c5898d040e5f6cabb8caf194a036c0788007196e24ac42d93110ee107de0fb8b9c8243048464582ff11265ea466142ff8242322c17f8b9d28be001c63d83418fe652c217fc1211916330c00397c3104104860908b1d06820bfa1b6c41d1f0d0d06ba38207840e2e7217fc89306822e741b68c6b05fe0f946009727086d0db61a08b9d11261014635434182422c7463582ff034e53ec1fa906918f6224c1f28c66840f330c0fbc11b195d06ee97588c7262207dc0034121800e542c66140f38daa06ec00340bb8bce54c2043d63325ee02ea00cc01907ca3a7a003c007010e2e6a003ccc1000e32f42f780490342070c4c48987038a1ec41fa92cb0155021e1f88007800e0fdc5cd87db18f24e3c66040079912001c58d80871376224a043c00716360fdc5cd945f2b9a31e2003c3f7173655dca7e80db07ea001c449820702e20d046518087196a146c0798435000e0f6444940f3905a20d442c942f2d41021e2db820702e20fdc5cd816729fa55dc4c489872a9a03cc63493e9032a064c043808f06ee04841998e2f295231e21a0c0071126081c0b883f7173653f41fa97eb112a20dc63482ff0871081e1fb8b9b2aee036c4c489872fb603c465181d100ae334c65a400787ee2e6ca7e83f502ce517c3008c7929620d0447488ed103650bc1fd8ca3000e0484103836c800f001cb6a43fb930e26241fb8b9b28be31e41b897eb02e10dc6ac18c1506e10fde66095ad28e10fc64228cc0872b0bec1ca839a87d723c463743e1893609fc14c91f6877f40bc1df9175051a44aa1dfc285053e47da032c06509610ade15b95a887470e8c913922f0dea48c21d1c3a30dfe1be491b43a38cb248a21cdd71d0dfa1c0c96443958df61c14962436186c2041c0878f8086c33fd408a8f26869f0d3c79182a31fa90d3e14f829d1e5d0c9e193829f053a3d1a193cf3305464172192c4ef21250c7ea1d827f13a90bd617a8291053e428a17ad04d05324172150cf391e7a0a44799426da12e08c474e4239815e327499085de83ab59f4b2b8fa8839b418c88282a11e9906b68bb92d705423e9a0c6c5092991060e44b8740818f18dc063406d8b6a01b49f4418198ca4fd20a8c06d0eb50436037849f07ee1272025c04b308901fe6e6827880e31bfc907406d80fe287a02bc5e50bc60742025c05700da517c0258071304d012e00383f100ae0c9c036945f00960e8c2b494fd088a0fd43008aff0ea2043461997e7157104363a89471186a5f9c55d406d800e015c0a898a900da01c4bf7814d009604343a38181064a2b92038c32707365fbc06a83f100e10546036804b02a20e540c18b8b16fe0f7c4e98b848307015c0368151072a0c9c1f8804b030617bc64d87970c12073422a859d07ea03f40d6818d07be03220c6c18d150906b6c008c348307012c0368151072a1d1c2f38c97277a30d20a8c00702a105fe30981fb0b790546036805700960e8c2b481510e8e5ae44f4415197162e1c5be963d16fd01b603697ef029a015cc54804b02a20e5c0c08183035a0c940bf41ad95fa57e457b4183979657e45e24181b152265c0a6818103062d9420a962d3002378a0c1c14d31525aa40a68415132e0f7cc00831e83030cfcb548b492bf22d0a0a8c06d00ae08740a883a282ff60745fc4151864e0fc406a97ef043a01c602583fa80db05fc02b83f100da05441cb807107be06b417a8afc80e301c410e818107be060cae88797039a289477f418395f22fa42d885ed2fe106060c0879715fd06060c08b6480e30874061818315c257443cb81cd07be01c477f41838b621d74c0088d9082a17b4535415180da08741d1856902a235545fc819f07be09b20a8c569030605445dc4183823625dc6a0406d8bce060c1cb81d5047201b435e8325ac7e0bd6b168bf68473179cb1f8c9714e507562f3963f192e2bf20c1d63f03065ae45f6852710322fda0c1cab312ee29ca0bfc17f00ae0c9c1f8804b043a05dc1d18183067e) (ReplayFast.packedGroup 6 0x1d5c502418382ba026c2a08b190da6060c0d68797141227fc4fa81f5aa6a4f2cc0541ad8306026c0ae85410c52185c3a6845f0c4a4afc96384d525ae1b3c0259352830753cc0aec09b08c6060c0d6815d141227fc4fc952913ea0b4c19e81f5023d0b4e0c1815d13f218a430b874d0c4a1b1c3d194431409057608f815d035a16a4c1e8889280e0b46203949683eb1b4c3ce81ad0ae6117c31486170e9a4afc0d685e709ae13547d392d710720b4c8fd82d9306505760d68a3f144e167c0fa8a472c5e2224a03815c83eb06b451f859f144e026c231983d1112501c0fa833d2a5228620fac6d3080e1e420d6c183146e06b44838a030c52185c3a68a2303ea047c18382d305a21e7404d845f257e135423392c70a7a284a169c1830c52185c3a6879d05f24902168c1830c52185c3a6879d25ad07d651181830c52185c3a6862514821b1c3d19442835b291404d846306de288c07894351232284c3ab8a408307060c0d68d0b06dd06b60c18907035a012c00386290c2e1d340088625003e288c06c86cf017a3e820d6c04b000e1afc5114183809606b4b9982d30096189430b81ad0d92004400f81f504ea0c3c168832b089a060a187c6250096007c16981ad0c2e1b2413a80070c521d3404d801108c61184b30935d22510b4e02581ad003e004406c86250c2e1b2416981ad0096189430b86c9003e004406c973303ea001c22682752a2907d631486170e9a4b5a0d6c1f50096001c31486170e9a026c00884630c4a007c187833d04ea036436782d10e3a0cb410081ac861f0c3c02580070022189400f861701b21b3c1cb845f147e289c1b9890a872f0e5c0b8952912010e5e025801f00220364b9285e70a5a17ec44593e1072e0744a75965529310e5e02597bb000d0c3e02580070c52185c3a680110c4a007c47f80d90d9e282c05e830e83eb026c685811f19a21b4c0258b070662151400386250c2e1b3c1dd8397144e074449c8a0b0b5207d42b9841d0ac6124c59543978bce012c003845f0d7e0e5c28f9525076628441f689e487772c1c31486170e9a117c008881f040244a21d9c51f2af90e5e50c9835126d0dce05e8f1a86e306840dd436f8a2a29120c1c20103050d060258663000d0c7e2498f0485ff0a7c89c42f98e561c4c58c42d384ea0b4602580070022185c9ae8910840f0c7c6ba41cb809243520ddc04928b1060e312801f04ea02ea0c0c74b05a2001a0b1c3e109364714146923a828b009c8689083192a426205dc2d312d6001a055c0ab1746102466b40ab883a101c5df4007800e02ec44988e5015504862cf85e30bfa2234a228ec28177058c0a281210156167c2f180bb151e17f4444977b18c502ee0b181210176060c58a40bb8242058c0a280bb0156178c1cb8ca90eba234c1b98c9f190614941f6841f2fee329a0b1c0bb02c60e5c0b585b7037606520b1c181028a02ac0b1848d07d5058e2cf957311d1051605d945f03962e8205dc1450156167c2f1940b0176058c4449407291a051205dc0bb2e8e058c4449407028a353c0c18b0c82c74ba4055414581564ba40a28a89017622246328b0f2e8e3174bbd8b8e828b25c44b7812118ea058c0a283311bea2c3c0c1cc651b6602aa0b1c20718ee02ac2cf962f1112501c34f8c5c8177060c05d816318e20ecc10380bb0306058c63887f30f1d058e0b183410ece02ac2cf85e30ec654c42868c8482c70484055859f0bc6058c2fd8889280e52c46468c830662152c17c4163824202ac2f185590a120bfc4c78991194e323465c94b108fe239c0b18b9f07de4f620b1c76702c50bfe284812106620d0417cc0ab12ea25cc6418c8727b22e44a248b110912549a05dc0ab05f21d9c17f8a8b0ec602ec2938c84817702ac2cf80ba85ff0d0417c416382c6067caa2879485f302ac63892e91112501c62e95ab040f1d7463f41838156167c2f1820718e2060c54485310bf62224a0383ba8307081c638897112de048463a8183171e5f6cb168b0e830702ac2f18182840f0d043b380ab0b3e178c3b195310a4a32120fac75d2622231cbbc41218242072e3ae87d50155048609081818156178c0c08b208307568405541218242060c0e581f50156167c47893d1083a05345958c151d8107d605595291965072e0c180ab0bc6072ca2a88892ef60faa0e5c0ab2a522a420c1c18303960684a10974703ea2a2454594b111d2225c3a08a9a83eb55dc06d94fd07ea180405581df1a1654a40fa89830a26350a0fac1a128420dc463b41cb815654a45cb418383962e840e580ab0bc6167c29685fb03ea2e3c0c1888c83eb072c05585e30a5a10bc0fa94b9098635e45d041f581562e442f98ba0839702ac2f1859f0a5a17ec444940703425084ba386011a9e31c40fa8c7e83775f540554121aee202ae17c8007015603ce0a695f8815704841038893009217bc0e181a120520be40e580ab091606ec5c880f30b825d0c3e595d5171d03ce0908207112601242f781c3034206ec81482f9039602ac24580f30f962cac1b78c6a81e7072c0798121040e224c05580490bde070c0d08ae700de06fc003810309161e5cc3b86a912962e5a0ddc2f902360bfc58b82f90eba06ea17fc12105f2081c44985ef2052001cba196f730490be60908207112617bc17c8ba105fe2c841ec9743205231fc4bb8c8e87b3)) (q (ReplayFast.packedGroup 6 0x168613d8f7283ff09ec0ff459b84f65bd22c9c27b2da1164613d96e08b0309ec3f745739466001a0c2c27b030915b65f380068ad32e24003456384f62a7a2a1c27b15b514de13d8a3a83b709ec0ed452584f64d12290c27b2749146e13d96e4871309ec1c4425b84b6001a28ac27b1479144e13d935a8a1f09ecc4740e784f6039a286c27b2cb9142e13d954884cf09ec13344efa60a001a276c27b15a1139e13d936c89cb09ec34344d784f6454a163c27b058d134613d8c9c899f09ecb0c44cb84f657b2261d479000d12c67308006893f1394003449daf06001a24dc27b2351119613d964888c75eac003446184f62e4a22fc27b2da5115e13d96e288ab09eca96445384f64d02227c27b2c8d113613d873a889709eca14444984f6586a223c27b0d51111613d92de888709ec9ca444184f61fc221ad331000d108e13d9348884309ec990441f84f64b82164c2c9000d0afe15f800683f307e4003441b84f64d7215dc2bb000d0b16162800685670acc00342bd857a001a160c2c1000d0b0e161800685730ae400340d781ae001a15ac2b5000d0aa61548006855f0abc00342ad855a001a067c0cf000d080613d8200866709ec199433584f60cd2138c27b04e11066361800686530ca400343238646001a1e6c27b0d9d09de13d827685ab0b5400341fb83f6001a190c6c5000d0b2e165800682f309ec1e641558642001a066c0cd000d03ee28584670bd2156407d930d109e214c9d9886f02f21592028c32d2f9a1e6c20c8051009205d4c3b8dd71b8e05546f240518eba2bac028841b083e0d069f284d30b0e0d0220fcbe32ec22faa1a0c34106e1106e5fa8a3909a60ecc1b84419958e2b8c3ae8ae32c520364c408170882f17ac20493cc882b003c1cb440f85323e72206cf3905323d1a205c28d2375101613f829923dd00169b5800480bb07fc02e42f58372618a036c2f521a2414c14a90988023004403643fd80224c1a1fdc01109950fde0088f6484b7004412d4085802202121f8c0112f210fbe008958687d7004495843e18022164a1b3c01106cd0f76008926487b300443d843d7802255b20b7c01102dd06c600881b081db004407643bb80221a021d9c0112a250ec60089582872f00449f4437380224d5a1b7c011262d0dae008931a86bb004498e435b802218b2012c01100490d060939324865b012c00398450ea20fa4b1d90d486570d6c86295ef14190c9e1f491d884bb097481243258096593212ec25d053e0a8c7ab431984fe3aca187d22f241e0a8c7bd42f989161a3a174c35d204d0b6619290a885a7383c72482811bfd0b36008882e85632684268427584ea45647af82a322e909d613a8319253109d614f8274850f081445881d484eb0a747d1425da2d20a747cc4205864e32420ced0cd05463d0a00fc01f00960fb4102804b000e009c0ce41f1892e0fca0cec4e7220a112c27390c0803f0fb40ce801f0892139c0258a8d000d06760258007003e139c48b401f833a139c00f419d80965b920aec02721e1003e007819d02ba256c0f581f113fa20a49e842118bce16a4baa419d833a0f5c0ae82112786101c4da421182ba06741eb94b70bce0f5c9e341ada126418c1438f4c82bb0574024819d8c5607ac30c81f10ea6571a0c1c371024a04cc2ca415d801e28040c1800f02ba28020c1c40908060ff449f89cd0fb6279a0aeca212ee6290a010c1ef03d66154b0e8006803b0b343398006801f0044313802102ba060c225800f003a186431584410422113402581eb03da07c41f6819d0d921c8412e841712a627c4922894e833b05740c1844b089a012c00381ef03d628ba0c1c183009618ac31386190e9e1b3c025800703de07ac8944183affe0576025800703de07c40ce83e90c4e07ac30c81ad04ea05740c18465227a0a249b091c684eb00440f781f1079618ac3138021001e00740f68619133609d4227821106d626e213ac1ef03da0ba20cec04b000e18ac0f781eb03e209d4339819d088a5774a4d419d8096067400342758096001c223819d87d206720d6c04b000e189c0f781eb0c321b3c339419d8096001c0f781eb22b2476c58f827d088614da0c1c15d0096001c1ee83b124ae113c93b415d8096001c1ee81ef03e247242278464823f492c00340d98bde0124a8340d581aa001a04dc01103de56ba02ed647269601040c04023802201240dd81bf02b24c5a00fc04b000e0d0422681cc80230ac40ae809b0022007c2a0805c803f0674008c011085e1e6c0ae801f002218a430b874d0136117c2a08b190e2a53e406c83db0046047c0c195df12025e0c4ef418391fe5e0c4ee411f82ba05c4bc189e48047026c0ae854102061dbc02480230bde4dec0d0925081b3026c0ae854116321c5430b815d013653e402486290e9a117c944929124fe124c50584d5252d007e008815d0c2e026c231862508c2001c367801f0a822b6c58c871d1932047a00fc0112e66185c31286cf000e05741f3856c80230364008815d009218a430b874d0c4a007c4fc804b000e1e5c13a86cf253a47ec14692d68023036400889f881b3185c31281830d8e0574314874d0136117c0088a05035a1adc88c940329f223f4a7682572471004630b86250d8e057402486290e9a004400f804b000e5ccc13a929723ea0a2c7d0886d01b106b650489ff13ea) (q (ReplayFast.packedGroup 6 0x3542a6880f030654242ca857f02fe0e842228a9d0c22184c37785e8859f17bc02485f108a203641b881a10032074c06a854d03065424167857f0aca0ff441184448a375dcc1d244518a9215441d285492ee610bc5e583db0856114220bc0490eb50f562e485ca874b0e94a79880f00321d4402485b503a210bc2f88417029a137c0df81a71c8a43840cac5d7125a05ac1ea8193032a00dc04a837f2711105eafc841717d9146621694d0874b17bc21780490be2146406c837103420064068854d0306074c06a95090b2a15fc0bf856507fa111430886130c2a1bbc408851b0efe19cc3ed863d07425ef41d24445809217c422286730d460f322b2c61903d6189c1e686728a33074428c8bed304a101c133451983a21024c128b6917da0e161f2874284cf17dc2bd8d0728e62ea20e7d4f301c103cebbd8cfc81c300645f2804b8812154200cc0d906e253cc0a6804b01c200640e780f31b86285c1ec83f507ca4f32079c0190096038406c837129e603cc0e88a0f07b20fd4bb940f381e603620fbc00f034236b4b0b83f6803300640e7804b01c203640a6856710de2374a07401982e207dc00c8b7126f653f42a081d107ea0e1200cc04b01c217bca79804902ee01bc00c41f7809603842d681cf2ea903d602581f701c1012e2f7804900961e5c2dc826681c303846d485ef01c2366c2f694f31b22281c1c1861f01b20dc401f80b9029a06842b2846708e221c442a8d49261a033c6d183f70a8203d49bd8b551aa601bc78540e18c3e03640a6837101c23e1c1fa800f07b1038606c8371007e53cc0e889fd07b20fd4a4b88e711d6214442f80e11b3a15049bd836316a103860708519019e0fdc06d892b19c9187e1b880d911f60f641fa8ac9029a3e1c0b8461d9b223e1c6c64617980e3ad21a3c347074118160c084652c39037e0af80de8c07180c3028e851fda3f7c12682851f9118163028fe11d0e0a141248fca8c0b091c1298e81050a3a0a301cfef1d12094c7f9406780ce00921d2c049074a2a722a1cd2f160514e68218539223a0a7c8e54539850a0a348a44401879237221b0c1d10a463632152cf4b21ea0454853429d86c23dd47f68109240105962e38c2c820f041c0b28f21022a3ec20b2c10f1bbd052e26884532ce503de0a580af0a72150402485f126f617bc1b980f70bb61ac424e801524a103de2f88541029602bc2f7837326f614e4024825f2d4605940d3849d055a071ca6e80f684bf10d427f416582ca17c42a0814b015e17bc1b9937b0a725a8c24e854301ed05962f88541029602bc2f783730a72230406a95a5302259ccae286d30a821c5412f889b0bee4f8c9bd80d5085e0a74152958f02ca0c1c77084011dc6124c76f4543a9ba130a1b9c4d102f216242a1414b8a8201240f7814b09a21404281848708a61104005937b0bde585c1b9455187ca1544c50414b829618062a084358b0654220a5c5410a02052c2a081e68607035c0fc82d485c316c4a3987af175105962fb857b02ca2ecc9e48d148297150428085c70a0a1b4c3588539009217dc2d985b5029610d4af4857b017205945548d0719fa2ac468a414b8a8214140a587150e1e1c742da85b30a02171c36986b10a72012421a95e92b4a101c0249877085e0c0c3018601213e3eec17090bd2dba41c2301c42f213a3ee417090bb2dba41ba300c4070afa10bc2fb83070c02030c40e81708607426c86f90dd20aa436c86c83030dc9052e2a085050da614e402496ff0c06052c20383e524ed180e2fb85b50af616cc0b28aa91a0e33f468a806f0a46119c95b8f1682cb51cc0b28bac8af73754574414b8a82141429c83f50b6a5bfc36985f70296030c183857c82970fd42a085390a0a5bfc369814b05f615f20a5c3f50b66052c2bd86030c0a0c1c21c882d280e1e4a302c16502e115ee430857a8c0729cc6278307244914e62178541009217c49bd85ef0b2a0dc406c85390c0e02bc07a803f0afe160c0bc809b0ea254ec159814904f210941d0949a854b2894621811b054910065c18401188d0a8661b852318710a7653d8a4b14ba51cc5424293853a0a8414b8292853b0a8484c829d2099180608b849501861eac5349473159d17f674a8e99043e3a4a2f4c6490bd1146e20d8f110bd1095e12b812906750fb60d883d2877b3d34882829b21510ee66fd8a571ca5065e2bf8196867b0934c4142e9a19a3d0c14e9058858361ec07e84cd067a004a15bc7510092012c518421583a205c429385111bb106f61bc8214836b20a48194107a13e3d0c0838fba83370b040cd802707da146a0cdc2c1004e06d416083bd03360ba42728613056d06d61dc938c8337091c0da81bd0582012441f851b0f3a38b40cd88751c0e506470b43bd877a4e322f9c6a30c8e0f32205c54b30f10e8e32184ed09ca06021cdc39b0746486413f91dc87470a64205439ba4e647341419208872b0e8c1ca8701073517ae020803b027517a632187388bc718cc24b84a88b830cb45a985e315f60f942e0441787ca105a2f1cb672f9a03640a685e30bd25c4c5bb45c18b8201422f1d7cd065a509c5b745c1847a2cb21ccc399002109ee13d8adc80bb09ec02e45bf84f6402a11cc27b26fd05fe13d8238800f05fc00345bd9026001a1fdc3fb000d012e02580068b4b09ec85545a384f6552a167c27b059d) (ReplayFast.packedGroup 6 0x11d473241278b8a019c2eb812700ce054c15d892082a708ec0cb801f08ea13b47278dfb1be2382472884db092e054c5ab40678bae171403381b703fa066c0e141fd8476394a0dbc2bd036e107c15b4067857a019c70781fd089239b414681b71c3907f60338e0f057a01040fe84cf1cd907f615e819b051a0b12033c2bd008207ac9ac80a91152112c309850d00cd066e0cd81fc858b0af402084cf1cb508ee11d82bd048e17140fe85d70a2a070a15bc5d70baa20fc1e9423b848e08544a183011cda37f44a18247057654bc0058ac30c260a3c7488e0e842b113c15f401faaf2007a018ce651bfa00c426d847d0f4d031e067802481030854735401f8102031c00f803b056e3c4419e83b8803f15fc2c484bd0c8612e411d80c70102175c2e281c7056e106c28988270d120ee400f966f0a6a0b4a15bc5c50102175c11d82b7038d08ee0f585d50ba615842c485c50afe01140ad823b097a24f41f0423b8ac201140ad818b1c31031e04085d70b8a031c55b81c4818f031c02285890afe12f412598b8818f02042c4857f047612f427682a9057e383c2458df91c4e388404f80c6847702042eb85c5024f2adc0e340818b1215fc0408127108e0af4c3f84bc810301042b085890b1a15fc0ad8081011e5b5412784bc81031584020815b036e07ac2c485c50afe594cc5c811f01020e5a093c1c9008207ac2ea85d30abe16242bf82c5097a12e4c5c86890c860eec11d84e505661acc27c8127019a019a27cc549275213e406c80fc8a93033c03342c58b1215fc45a84b70262152416285518bae17140e14549ab4a191229cc7511b61149612a9362870f3dac1c38f8c8a37189c1e6451995ae0524a4d4319ade612ea103c61705220c6475a4145840e0512242c5010a06121438e86e68997389c705829f1c3909c62f781bb2bd2069413844a5a1124334142905888df430485b82a31e7511460228041037d11168b3829f258110be82c90f1053e4332033c58d0b1215840334429a00610a4146829f224110a68f4828522d1102e759828d1d79101e7cc828b23d1100601c836e87b319240228200876b0ed47b582a323dd0ed6146828b1f390e968f99295050a45c21ccc3d901b10e1e13f8f7a858f134416393a104e10dee0ea852504090d3e1a78fcc801b006c0068e4286d3072423281be840f081c1b48297052209fc82581c91e6d0da683e828b050a3ce40e4904c85bb0b7458f431d806e00fc0c842fd830a002ca5642e18e621c8c08042dd82c607243b542dba1ae441414f906285ab02a474842cf816a539400e427d8bca5822134cb37087103ee2d780fa800f0c8c0034267844e0c7211ed2ab02fd082601685e2839f0cbc20541838e9210020bfd61d059503861bd95f081bf089c13440c384fa0b72053c46f2af2563c080408781c61b74043404b80a651ac07a96fb0bee029c06180df009629ca06fd47314c22a0c53540a780a651ac07a96fb0bee029c06f811b08f2099a06fc0df0af62a0c57940df88f20b82053c0530bde3024a3580f52df603840538bb315fa101c18383e50949029e02996fb070a1e2c5974053814e03dc029842f059e05fc2f783a5009217c42fb83e501be102408d80fd0412380c1c38ffa81bf53cc1d280a701ee014c21782cf02fe037a080c7f705a9037e1f285ed016a069c2f780490be21d4472d83870bbe49d43bd8401080e57a4ad2958f22ae49fc6f38c4f2e262eb2053c053085e0b3c0bf81a7074a01240538a2d07a60fd4216837701be04040c18a73039e0f9444e852317e2150492c4183820210bc167817f0092029c516842d034e0f4c1bb80530bde17dc1f2823d0e86030c2da937b2b2e1c6c2a087332bd2278c16d410181be10bc167817f0092029c51683f50aa22eca06fc049059e029c51683f50a35029e2fb83a501be046c21782cf02fe04042f694f3014e2e9a080ca830749037e0808053085e0b3c0bf81a70092037c26f800f0a321d440c1420999b62b64bfa8a72830717bc0248645023e0e6462590a681bf0404029842f059e05fc2fb81830a82151c07e80df19b63ec4183857b1766343c3e68cfc830710bc167817f00a617dc1d281830202012410480df19b60bf4183857b1766343c0af962310564aa217ec0fd19b60f947f74209885e0b3c0bf80530bee0e940c181010ef61df42ec81a70bde0124b3f82fd0a061b4c3878791003a239c0f593e107ba567c10442fdacfe6144bcf83dd0412168c0c086492c39082612d801d03f617a462586d30af904062ec8053085e0b3c0bf81a70bde0e942fb87290e3a1ccc9bd81830202160c2d984ff076a03f410480df19b63eec7dc84d51f79082617d94ba83071024203857b263e2eca080c7332a11037e0618ad914e6037c5544053809217bc16795e901a21534a848583034e070c231880f02b6052402980f707a617644cc96610e1e081a029c5ef059e069c02481c30a9a57a440780cb2a1215fc231842f0be205e4029832f0e520e9c28a853880a7012421782cf02fe17bc0d381c32bd2032c23185f10a9a54242bf81790a320da4068880f02b6052426594dd020216742c3858502ea1bc409f844500d259a4317868503c2448c10e83f5085e012454e96dd08521954c008677113e4daca7f820900a60bf4301417f834e17bc02485f101b20dc400c81d30fb6))))) (q (q (q (ReplayFast.packedGroup 6 0x35410c84e504d60efc0bc82751d22134421087350c460bd443a8ad7056e0e9c0a197888433012406a861305ba20fc197965310ee0124097812502660cbc309883f01aa1c4c392864706320fa48ed900725363bcc10c8ef885bb0b7430980cb1e910b7602482dd01a90d1e02483470a3109d602483bf088209d2205c049219d0b5632a88ad0cf1051602480410836184c16a8144880b012459143e18092058a036c32d05b601b43ce4179809238a2036c2050bde01b42f883e1015239cc0bc406d80320cb400885f7040a0b14029860f080e101402486bf08161ccc036440b809217bc2f884291cd202a40bc4407865a366c5e7875d0865101619685f70032014c008860f058a17bc2888523080a477c6d1975907051016a798bcc87e30d24c1342db80920b6a102c04904090f8602483be87bf012443b43bb809201b20e5cfb103963eba058c037014a02c21dcc12f06650ebe126903a81a7034c96892cd0dee48d2024c7510092442a069c0d324761bcc380923e874b011449e4127824e0afa147c5ef051d0e461968010801b51ac00642c7837e3dc40e241af803613441638421035e177a1c3cf8b080e0a8c1468f6886cf458c752431f863e3a9494f849725450c7e18f8f0109324a8218fc495063d0d560f78564863b09342c9411f823e04fa172c2971cf90b5e14c82a31ced0b4e309859080e30b4c381807085a74a0c380920c85970e1c5cc8bb685630ac486890a3052e3d1a158c2b105461032158d09905363cf2147d33d03860524928425785fa19120e5c2d71f59065e3a881b4832b088c3c441919da20a3c73d41878d3a037a0b4cd9f1b2d054624381b0823f115439c40fd8aea33b42098d6081c31c6412b40b7a65a06841fb81a906ce02dc0e240b58c6e136c36093550005012619680490f39028e0708598804717bc02485f101aa118c0e285d70bba008c0408451009217bc06a81c50346127c008815a81030b2c6e981008047055401185ef08c6055420b4023874e0046b7d937b0b6a17bc02494270a9a0b4c393854101fa028c00880810ea202d4ad295e902a2008a05ac0492936395c05a40818b6a17bc02485f1037e070cbc2958d03220c7404040118092509c16996fb26f61c9c07e80a30b6a17bc2f88181063a00440e197852b1a02040c8401180921d4486a942705a61d44853937b284e153402482d32df61c9c07e80a302d2229438d964f0ea20b940c0831d0a821cb400c85b50bde0ac408f83f100225a6ca448197182e406c1138fdc82d3509cb278751029a012416996fb26f61c9c07e80a303020c74c3b872d0b6a17bc1fa819500d205a41f8818721d6072c08f8497080906563a8804921aa06540e5d4270ea2012416996fb26f61c9c07e80a3240d06569bd94270a9a1d4402482d32df61c9c07e80a303020c742a08019032a0ac40cb81ca85630a6488141cba84e1d4402482d32df64dec39380fd014615042a680190bde047cb4d8ff8832b16d42f780491e3a0fc414c811e81fb07ac0f7801c814703f43a880a3032a055c4928eac832b4deca13854d2c9e16d42f780490be206fc0ca81c2814701a407e83f5284e0124b27987726f65bec39685b50ea2028c0c9814d02d2061c1c890ea830f593c1f2861c82d31d440e540fda84e4dec2a0854d003201243a88187034e137c0ab892501fa05a477e81971d1d05a60b4937b2df6509c396964f0ea2153400c82b100921504c3b83550723125c87e435581fa403c0cb927e830f4deca13854d003205a40c1c38f015505a63a890e0814717bc024816b02d2061c0e181a706de028c2289036816b17bc02485f1020200740d980b50306177a0b8c17106aa2b142cf92e9111a225cab88ac886ab17dc1aa4087883a021a1aacac50c3e1eaa1a9c5ef290109de3098276867b012c2a143258082168a180c5b7097612fc2c7850a858b00642fb82c4850b3adc205829f050a3b5a169d37b0e665bea162c04b0f550976399872904b90aee7e181091e990ade1cf828a80b700ec04c80910a8e16cc02d428b8a321b42135ce5d1c760a7c737423ba29e1ccc8ac41fda03e0e920e0cf611f2203e47c741b7900e30fa013c0271131067e19684d6817b125c45088a3107a1edc36580bd20c9066e145909283330f941ef8d58832f0f9471a415387320dc2058c0550049020683f836e80cf067c8c980e31a6d00c63f286d32df1007e2c6857f0476007c0cc823b0bae157c2e284c12f8e00c40e0819b039249ba018c561309d007e192801f057a61fc00f8041047615844a0815b0476007c03385510336394a00fc01f0bae06ea00fc067006207443ce801f08ea02c2033c0810bae17140339764824f092c19a40818476020429a8e588103085402480310ba6162438987290e560cbc27f8080806300c409381c912c5049e018806788ca0afa018c56100ce00c40a98197057a049c2728e5b0c260a3441f8e0e832f2484018c153006208ec2af85610b16163415d819b154e0d541a98e0f07220a3c11a84e71bf9054e01887451cd9049e29b82bc80cf01140ad80670476175c2e2894130fa0712033c23b0b1a15fc55b81988063389c11d85610b1a15fc0938045128a049c03382490a2a08ec55b824902a60e2c00f84750552383c018846908ce39346fe809f269a1eec3fe826b075e392a0a9c38b003e) (ReplayFast.packedGroup 6 0x6aec0281008333129c3938048823b0cb467840f3893a0062069c32d01a606ac3cd86a881a7034c0d5804b042203ca069c32d06ea06643cd85ef0c12161c20181a103ba0fd499289eb068217c42bf8371133e154c27b83c130d61a2c9b480d305f6036c05c85090732047416e87c72f820f6a069c32d0f36034c6e398251b81100e19683750f3606ac2018be517822f6cbad8bde880706ac46683db05b90e661ba8ab503560144565973911ae501ca6d8aa283330cb40cc839887b706ac1ed8d6e87330cb43628375865a06ac02582110f3a1b0c6b742e7865a109a0ebc32d0096075a0d5c32d05ce100c6c681ab25d2223444b95711b210b9e1968d8905ce2f340088b4b23be3642173c32d1b220cb40088b4b13e60dc41ba83988423084420140f38806285c0d386bd17ca0b9c0798acf1b864ba42b588890da6616c06d84390d721b7467e44398a8a22f428184870b8e3edc0e140f3887203cc444443983d236da173cbe516be100c21c8db72f6222241738cfc8d7b0f949f887db1a79100e1968d8f08061b2c5f044038d9235ac20187db1a71100e1968d8f08061af46e246cb919a3712364cdc5065a363cc1188da818f035c0634339865a0ce2362c79f05b91b0e1ed82dc8d830f6c21046bdb04a36fa029c0530f351ae61968dbd0d7236ec0088b591b161af4a398bdc8d7b1ae46dd8dbd01b20534afc8db88d7336f435e8d670d722f746dc938f1a6a41a49ed8b588d7b36f41968d8b1b725d6c6d746b9865a362c4668dbc8c571c8439186b886af00dc01d8100840f0d5c3158499040e012235dd1b3092e46b235cc61108c6125424f420388a2080a0c3d1032122429c83c818721f91ace0a0871103010ea60d3835c82d30cb40b4852707511ac61968022866b0cb419a439f865a0e7a357c1eb03de146c1ef44398812241421c46a987ca0b721cec32d07391a7e9fd85568b930614748887500da184c0688477077601b4099812f065e1cbc25d83e9218a09ac02481bd0d3e3b2228dc6190a3516662e485dd03890bfe28a81cc852b104c35482ff052a166217fc2ff30b11aa622d82ff24751a8e41d94688d4302bc01943d587aa198a024c0491de50a3e024828e80e30124038435580920d52193c049064d0ac602482b0858f012416340b7809202da0fec04903f90b2e02482ca81030124040428b80920a2a34fc04912cd081e024820684bb012412e438780920e1a0e0c049038108ee024823a86a701241a9469b80924d7a1bdc04906f510be024842e85d30124174429380920a4a170c04905c10c0e02483028d1f012478444cb8092132a142c04905090d3e024834e88df012423742cf80920b3a053c049014d1a1e0248bfc8d0701243bc4429809210a2302c0490c0909c6024827088a3012422843d580920f52340c049208d0fb602483ec86d301241b443a380920e8a253c049094d19f60248a2c873701241cd405d809201720cec04903390c3e024830e850f012414340218092008233cc0491e1d001e02480068b7b01242de46778092202a339c0491ae119c60248d088cdf012482740c980920322334c0491ae915b6024856c89eb012427a4663809257a211ec04904790606024818086a301241a8435780920d5a1d6c049075913be02484ee8203012408046598092556a258c0490961194e02492508c670124706462d80925baa315c049224505fe024817e86bb01241ae462980923d82312c0491f19187e02491508c3b01247c4461780923ff2308c0492501180e02491ce8bd3012490545e38092432a2efc04924f51756024919c8ba7012493c45cb809249f22e2c049250d16e60248efa8b6b01247c845af80924a6a2cfc0492009167602490d28b3301248ac45918092447a05dc0490175163e0249052803b012400e458d809238722c5c0491c3d071602481c4838f01240e341c38092070a1e8c04907a10f3e02483ce8b130124941458580923bda2bec049241d15ee024919e8aeb012473c456580923bd22a8c0491fb115260248ec48a87012484c453580923a7a28cc049216d144e0248edc8a1b012480044f980923ca21e9c04907a50f2e02483ca89cf01248eb44e58092474226fc0491fc5136e02491d289af01248ed44cf80923b3a260c0491d1112f60248fb4894b01247c9449f80924a2a23ec049252511a602491a488cb012492f446380923bfa22ec049200d116e02492168883012493b429b852e0a6c1354295852a09aa219c2d71dc90b4e169827a85ff0a6417f44218092433220fc0490949106e02495c683ab01240ea44178e3a1baa195c049073e0caa0dfc049037d082e32a87eb0f52082ca8144138092116a206c40d092a3b6413f8ee884cf043c133440da44a09fc8f243c5a45a09fc8f642c5b0520b121dfc049037e07142e2845c83cb012488991a3233e07947b0433180924554943928f13623bea0f2c69903c90bd6024906c85e7012486a42dd8092435a16ac3972f0d0ade196879a83af00442e041098c660b52000d39b10021efc04e84eb021202fc00088f880ff02bc0eb83c500fd09d622b82b284d7012486841638092058c58f86a1215905e66b08d5d1ab5039e02480d501ce04bc092813301a2423c48683cd0e520c6435386a508e6140c1f491db200e4a6c779928b05e613ac67a41438092032c099832f0662)) (q (ReplayFast.packedGroup 6 0xcb409341b7865a06da0b8c32d02e112761968bd686c30cb41b0438f865a0e3a055c32d0155126e196947a871b0cb41c64383865a0e0a050c32d0141039619680e4890f0cb43074485865a3ffa239c32d1a3911be196902a888f0cb46774439865a477a21ac32d0c5910b61968c3e86670cb4199433b865a0cea215c32d187110661968d9288270cb45e74403865a366a1fdc32d1b310fc61968d9687df0cb46d143d1865a36721e7c32d19d10f261968bd087830cb46af43af865a34aa1d4c32d1b490e9e1968da887470cb461e43a1865a2d321cdc32d16a90dee1968d6286b70cb46ad434d865a2cea1a4c32d1ac10cf619689d686570cb41d34321865a1e8218fc32d08550c661968cd686030cb467342a5865a305a150c32d19d50a761968cec84c70cb4593425f865a2f620f3c32d17a9071e1968bd2835f0cb45df4183865a2e920b2c32d15dd05461968daa81eb0cb46d340c5865a34b2052c0230016150402d87390dc2001c0f580a503f607e4062850102a20f72062c32d000e008c005854100b61ce437181eb014a0fec0fd836b0bb6133400b8f530ea21d5421683cf069a205415282c4814b008c2a080330d62021619680d300b6008c2a082c500ee0214008867530a6012c6cd4011865a0b142a08011067a3a9402582a0810b0cb4162854100220cf47718e8d021e3c4a03bc32d0022026202dc0070a8201dc02d80a505520cb400881a7010a130a052c32d00b615040038077003e17c400881a706a6126c042d44707a5016e2a0800700ee007c2f88041057a016cbe440778bb21df428084852b79016e2a0946b0e3a0bba003c0070a82016c38e860a80b7150417740078046150400587390dc6001c0c0974d00ed001e0058541185e001c1968595030610ac1cd4007804615046178007006611d419680d30016150400884b10b2a026400d403388fe16cc3fa84b6800f53cc196847501a6008c2a080070b2a060c00d842b0ea20ebc93040238a82016c0118033058a0214128824b1355021632186910d5a197c28240338046016c32185410fc21a441978251027d008e2a080230e2a182a011c5410046181c2c1867909fd008e0118541014a006400a80330bb60cb4008865280470cb40f5800b0be2021402083ef018a0e8c01140c58ac206bc15940858a82021445a8140810b1cbc305405b98121c542a0847f09fe1a2427985db0d1225b40e3400b8a82002c390870d0c1a182c2c1870680370cb42158183063d005e19683d307a20d24216400b8a82002c269400d8d42140a005c00b0e1e19e42a0825e80171c3c394800b27c61504776800d1072081c85686a504bd0036196800b0e1e1ca42a082c9001a029400b860109fe171c2ec85db01ae035400880190036070c02d808504b653743a8834a810b22ec335405b8016035439482c9065a00449f1982704c60cf474e401b8a821c3c30081e709fd005e19681ed2c4a226c0258954801b150438782ee80170cb42a0800b006e0034387801700360044049401b80160034387801b064253e200dc541002e00dc16d85a3181d005e09182ee801b002c2a0801b002e53e40f582c910760b6c00680852e02160c306401b8a821864190800d01623204b7f82da80171504005801b06420314a7c805b01ea004c04c83230e7a05fc376930306a503d62a08e0480b7006c190893300163c541968541007653e4162801100b6551c126829c818b0cb400d83210016150438780c500760044a7c80938126551c2438504818b1ca4387801b001615040bf82ef00aa4cd407985f88037150400d860d0c16160c2e3953b09fe0f3432480c480371504394870f05de006c324850f02fd006e2a0801a8017150400586490d62006e1e684352a75002e19696ff0e520084387854102fe008c3538e910a1e002c00d8d00818b1c4c20940178a82005c091860d02ca182a00bc32d0a8253e47bb82db08320b0c00885410e7a1b8c162803729f20264aa38093018a03d400b835b06020fc41d44301865a10ac0c18541243a402408792a685b74dec223419b83363d3213dc6ab02fd06ce3908412832f0cb43ce408f832e06d435582db0366071419586ab1c5606d420d82db0366071413d8319036a1aac16d81b3038a0c04285854b011d09ee35598690c4609ecb7983de8367175c2e885dd03650c0635582db008e0c0430a847286031aac16d841b036a4cf4c3481c51dda0f7c26586330792126a047c6ab05b6431420d81b5011e4cf4c3492dd038a0ddc180832bade6132a180c3010b9e0c661e485f307bd0c060e2867d093620e4319408f8d560b6c20d81b50abe1d2404785d10367069c0d9837a811f0cb4355841b0e92188c2af82db218a06d40e2808f0eaa09ec32283df0e4a5a1c18c408f865a06d40e2800f06560e84344808f09120c020cbc1b50d56192c0e181970346069c9a742db85e641841af9032836b0f0420183c1087206d443a8537107e0f7a0dad0c5087206e41e0846f07be02a416d806d036a17240a142db865a17bc3d182da88df091cb294439878206fc1028515048e11ba213c87500d9100e783872907b70fa416e43c1878205161dd814505610f063228369073320e4149433d865a0cf21bac9c32d11022e04580d286830cb419982a8840f081c108c4bb01a5077687f90f7092643b2029c32d00a5) (q (ReplayFast.packedGroup 6 0x5b6024827b002f3c1c0b68157002e06442a580d3052a11d403b41918276115439e401782da055c393801682db1a9c0ab850f02761c8c2904157802a0ac4338850f0a7103ce1c885c0814f005422d8463052a042c192845c8057029c393871b0e66055c1dd858f05ea14d41a8840b005603ca0abc0a7032e151c0698475026f14d420584970bc5021628980850af903e614180f8823f18741048624802f04ec287801681f318c406f40a7832e03e402480a701f205d42d984bf090600543438673000e0064b5340f98e3a1ca407c8157066609ac0b6848b026e055c199801504d6064417a8113023e16d415e8330823f044c08f80310c3e1894015867b055a1f9c00284da823f26c408f419186661bc42bd85c50b1218c42ab8343114213943f483410aaa08ea0b8c47d08c608a4234416d82da11c4024416d8092010c337801482af01240478322826f15242c285b90aca155c4d7889f09b200142ba82ad099d047e3378631057a0ab419885710b21041e04784a681f30cbc19480490846040c37880930e3a1ca405d825d09ea03e422181bf0c26585207cc26b03ca18c4051834f0932070401484a8814715242dc856501f21302040c72f05b90186040819700c2431a04dc13d020e0052030c0610d1e0caa030d845065603dc0df815702b2047c04d8061026e05b433181a70b860efc051868106fe0e7a0b6c5bd1cc6554a0a5c727064104de02e850f0201047e11e845102fd03fe080933502fd03de09b811e810306ec2eb80f7034e17bc2f885dd01fe020208fc5bb002903fe22883910bde0b1a07bc1a7034a06fc1c9845107b2080413b818081e7013c32a82231661024e04980d501de03cc41c83ba81e70354068952e81df1a8c20240a58c6e135445580628133180c29984de812704cc09780d101aa11bc394872f0cd2012481e883e810b125c2f4407f8842178c249840a80ef18ac0cc406d836a070a024c4bb0092034a035c0cb00d6034416683f707fa049407884dd07660fac06a806d03920614202406d80da55e419b84bb01a60fa4024406d8ac217d4167801d00fe076c1e181b9298d01ae35780d480b7152c06940338a7e5f64a1a858702da19e406a80d107fa5f2c0978354806300c419984231e8a04cc09784bb01a600cc02d849521cd016e01883331e8a04cc877403380620ccc7a2812f1d4d00c615e8f448047125c069401f820260ac0bf401b87ca0c8416e4015802205c2009c47f01a500461f2875105e500362d980d28017065c16e40078a82002c003800d00220b140099509003e1ac42c184d109fd004e00e812f0175004600894f301a50046081848b002a03dc008800d001615041c880190132004c1cd811d04be052c0af841d06460c0c95d80310125005600680070016150400e80bb05b60c8c03b40118916040c00680070016150400881770026006400a82db029602ea00ac103091600440bb8019001a026400585410bee0c8c18180930da6005408d81f5038d005620982330601004608185f707220064243400d8a8217c42fb801501ee003400d83910bde007c16280190022008c24380d30b5a01bc75283610a4612442ac841306021d740af80ff2575008e06983830736047412f806f01ba10746f98e8b1e0613f41e34011802a003400f82c50722006c06980f70a820044201838307360e9c03784671e264de47854011802a003400f80110589007e3588f8304e1004600f83910036005407b85410bee040c00c80d30b5a121c0378f130a46104c0088300803f00342a0871509a5006e00680070016150423f85b328065dfc4d180430201003600a85410be217bc00686b12a120dcc4cc9338801b17bc2a08015003200342ed8391038a070c17794dd30d90056003800b0176150400a958f008611fc13740158ea2001c005801d002a0c8c194806b0e3a1cbca0180d3017615041c880cf01ae0064b39801b0bb2176c33e83d3068e0cac0ad8866802b500c069800700160a14003800b017600742a0806d0852049424c849505de1c6415540078bde001a008c41d1655001e0f5800b0a82008c003801f0066005415e87390722006437084fd118222ec9f1957901a6006c0d383dd03f60cac3288010802b002c0118033000e0e4400c8015010a4f8c02a82c10bf2016a042c033000e0064bcf83912a8e11d406980330032008c2a086630035005601980190722001c01185410a7655e400a979f01a6551c00d815b06a5016e38e818080671ac400fc007004615040f5800b003e03bc0198041024a048c08f836f038611241934033803e001c011800b0a82005c197812908464f8c30380d30b0600cca9d8442803f001c011800b0a820c9400b833304924f8c2a0800b0046001c19280170666092400f85f101a611d479f803380920e1c1da84930932064478640178e7211540c04007804615040f5800b000e016c39c86e1014a005c01980411ea6166c72181b1099a0f7432683268067005c16280a50046002c2a0805b0e721b840c089a70ac63a4423f83910025005e01980230016150402d8739000e04f42f581eb1ea604fc0e9808900f606c430385830a0217641f68017051d00ce052854100b600cc2f5952e8067008c2a080330109029600380f30149038619680e087730cb41dc4179865a05e21a3c32d068d03f619680fc824f) (ReplayFast.packedGroup 6 0x490418b8f1e808719241ea8043056901360358033004e024c0e781bf00420ec41db801f029a06840dd810102fe1ad488581ab266a1f6c0538b5d2aa900ce03580aa803f068403581bb037e19e403b97d901e2077c01985970a02141c19080d308da23dcb40801f026a020c02680ba810701dc0ef806b034206ec33c97d90b2e03c428080330642141c47b801f026a16641c68659037e11b40698045016e01367fb804c803f01ac04980f7218e093400f4077817a01ac03b8141027a031407f87db034206ec0cb8083218d03160358093028206840dd824d093502f6013806b034206ec00d407780d601dc069854b015706840dd97cc80ef01ac0df81a10376122c2a7802700420ec405580bd00ee1f6cc13849a80ef01ac01381a1037606fc245846d00420ec402280770302585c1f580b3032e431c49e873680ef0f9403b40bd804e01ac05581a1037e122c23681bb02020b840a5804c815701ac0df8039025607da051c093034e01ac2cc86590762198cb0b85e103761f6c0a680452af2511c1f581f701da0f54bec83f5295a028c005c3e50015028e05380ab0282023406980a308e612141f88375083102ae08185090146122c2a583212ed2111c91f92bd1f4a213496a40a783a20ea41d783d111860a82051c0d316ba159c4359311280e222c2fd94af018902668268e9302163eaa04bc83901dd024e0358060810b16dc0694083873e0224c1340758486248a026c91f1d5d011e85490f70e0a43fa018d0f121e61bdc84f40278652011c3948031004e0ca419781ff065200c40238729040900c602387330e5e1c743948329065e0494049803100ea20fc309804c80eb011c3948329065e1c743978733024a024c018842307bd00c61dc80b90976034c04280832dce01d40184085877212ec06980b9012e5b9c0188ed3051a021204bc4bb01a61114042829f06cd02160a392b28107020c24c84931d720a7c786408381060a7c8b2916f1d7614cc7e940839e32125495c40758932124c786828d1da101360688476808f0ca403a8047063e01341f4844080eb01d404183450651020e03a8329065e050c0ff81cc80eb01d41948839036a198a040d66705b901d61978215065206b410c80e6809b0e3c055404786520cbc03581bf0a2a011c03a806b037e0ca419780bb03de112c22183b10fb6188c43a839d0515011e03581bf06520cbc023844f0762013203ac329065e0204227807481030cbc03581bf0652020439982fe81030ca4035832f264a04e4abb932d037e10f404b82050b2e161c211845f096d01d6035872b027204a4097872b0e520ca419780750b0e165c0b381ad0d4e06147bf94c3079901d6b9f8286809b1cac194804d025206a425581be809b04e4b4981d4808f186431380210a360ca436340438b4a146c1e686a706b900b635d8eca8057487c24b9226802f010c00b802d008e211c02481330672005c023802d0086211c024813300560cca023c017005a011c7ad804d0e3219a431e8238809b005c016804700860124099871f0671011e00b802d008601340248133008e20e419c8427107d013600b804d01020ce2026c017005a0494099804700ea0874120883904d6013405185b90dea1592026c047002e00b40998075107e1a5c41c826b0482087409280430b3a01342e986170baa1bd436f407581260b72026c26b024a04cc21085330979011e0268047002e0ce4023908f005901362c7802d002e09ac0fe828909ae0134099819e809b09ac1448017008600b414284d7009213943978099024a0ce2016c02d009a3c1a016c02d040901360168017008e013439981cc809b00b402380170086012439781cc808f010c0268016805b010c00b8047005a01363958725009100b60218017014e00b42768048805b142400b82fb03e6011c35a804d054e201445b8535010618a402780430c3a00b4081812d09f20214312811f092e08a403a87b326d65aac384404d802e14d40418047009a049c02180170092192419c8103025a185c28685512d2a16040f884df05da167a026c535008e19240418043009a02f402481070b020bd409082f705d6139a090c10507e61a0a083c043026d02f60238085824e005a026d66f008f14d40418043008e005c1358049010a0b7409b804d0c3a17542ef83390452013c01480d3020614fc34f84170b9501360698339020604b429f804d0f4e210c3dc80bd0a1a15441149064817b1e9c42187b9316a087419a404d805a13e43128629009a08a434f84170b69021602180470092005c38f873304d6020c29a8171020e184423e84a508d216bc05e8556808f005c0408047002d020e00b93590cd2005c11a8043066a11843958048808f092c19a402b843a08d4123824b00561192021c043002e023c19c4043811e020c0218047037d020e238808504d6005c3558205001e05d4099848900d616fc6b680830242352a053c339002d02160478f06802f051400b96f3028a005c053908f014e051400b807701a6152c72a8085103e01247188294814f055c0a28017014e3c1c0a240a78e4e029a0abc015084214d408b8542810b012440f8456802f0ac400b817f02ae11d40ab80d3002e064416580850332125c0d2415782da055c2a58f0682db05b40c8c01703223c1a0d2c5750502133a0ccc61d0502180a0c8c72105b1)))) (q (q (ReplayFast.packedGroup 6 0x1d403c40ff843a018207ed3ab04f103ae0768009043a03f40c080f7015e38bc9b780eb0c361f6caa940fd843a0104c038ead046243f202ec21d00b903b601d80ed001103d6004803b043a06f4076c0ed02c241e411390fc81db03b4118878481db41cc1128ea6801300ec8508009184a419c111904d02c2429a004ce131c2a00ec10e80d900120df403c80ed02f60164b5980f307320ae403040f3820208fc06240edadce0182075c05f2d3248f47b1848f018a03760ad801a80130874b61821302f60024c0390a681b300ec10e837902765b0c0bd403ba12e15e410e803b016b20ec030403b8af2087428c90c1217e0a64113870104da41ac02c803b2d66031486181310d323cecb4680b5217500ee2bc821d217e09b401d822720d6016470c8e1b0122025404280d9043a42fc113906b2d8a09b206cc66702d65b0a06bc2c901ee00ec11e40c5872a1ce400d4079875a0f2c007406d80da1a54aa9406d83da01b402c8061006e04dc9d180a9004a0eec0a1809101a901b67d990951d3603dc085813727460eec06a405ba1ba4154116909a807f10d42c58e170756003e007805b00f200fcafb8895106e035c00f979b001e01e401f95f7111a225cc4880d7001e016c03c803f2bee225441b819700da006c062832319c650ac61a40c5803e006c00795f71aee149c4f689ef112a20dc446884b1112501c42c85ab19c6331c062830728560d943c88d7b245a15dc3b087650db6043409540d780b601e406b800f070a2f2a06bc00f007e57dc4449407119a0b445d1407980b601b4025c04b0035016e036801b06f601e42fb801900b606ba03cc37b001e16c4385803e80db01b41bd800f06b61adc2f6978f312101b637882b70d51016e08d835a802300f409a400f80da003c1c8803e801f01b4008833d07820d6c00780d900f205340df80d7019e0f5c02d819280f34f441e0400f87824f440a6835b037e02e40348079035e003c29383ff01ba0c6203cc00f2aee036c1e092e91116225498887cf06b6149c03c8069023202e4ab181be80f30d6c1e092e911164c44b02814d2a5202144ec406d96920d34036803f119a2bb400f9843112a20dc1a683e50f9210ea036c06d003617dc00c8e1115d901b6036834d07ca2cfc1a680eb062a01e41c040eb803e03fa03cc915069a0fd4204815315d901b601f834d07ca179ca26800f003e2bb4822800f07ca179c0368437106a50bc2ff406d86122c9202dd5290109014602d801a801f0e4401f801f001e2f1402880d901aa2f2c0df814d29d6142400a802702aa006c5ff8b7e80a3003c00f8391178a00fc04595291785003e036800f037e05341c8803f27a213ea007c1bf02b205340078391007e0f0403c835b01d622fc1cb8085023e063402840eb837e053401f94c90a1205e4075813881b30fa400b407987820e4401f808b117e0d6a036c00f01aa032c06883e9002e01e41cb836f00d900fe01f8b451b0a03f41b1403f860a2f1c01f834901b20c1c66f40d99afa53f41fa834907ca5e8431a403f803e0cfa00dc03f003603d2069d54d082901460698641025900fe079875101da03641b8803f029a17bc0d080f500a205dc329810702920fd420d814f057a4314853805101ea0c1c07680d906e200fc0839827084a550c66588491a35053e18683e3002e01a413440f580a20adc07683fb2f9a0e449f280d90b8200340a6814f01e9040e0819518812b040c04a4091820602420b6c1031c85059e081892882c7040c19d414182060cca00ac141002904e609c8014827f04fc00a405b80b60052046c08d002901f603e80148117022c00a40d581aa00520adc54500290496092801482af153400a412f825e0052098c131002905560aa801480f701ec00a412382460052068c0d10029033606680148197032c00a407980f20052075c0eb002904a60948014803f007c00a4027804e00520a5c16305b1024e049840a80d701ac21040f98e0203e20a3c19b05b9050e0d182d480cf104403340ef81de14e2029c053032d04f6111820a827708dc0de413785a60aca00cc01f003102562458094826b122c238413389161a4a069c4bf01a504b625c80d2825714f406941278d12034a046c08d01a5048625a80d280fb01f4069411f8906034a083d51102b503fe327834c81e30964c3740edaf9a03b42fb849c81db03b4be68391070a1702076c05117f611e45d840e9b05a1cb40bd40e78a8e034a044c08900290316288981e80e301c413540bd8276005205dce99134a044c79c40b79072081a059ced30926126476840aba3ce478c24a8ed4805712ec06980ab016600ac77040b38926126476f40ab8976034c9138ee3092a488203bc077002d028e14890568127416c14890a080d74164148909e8087010c035829b0bd1020e187829b081e189203bc43305ae0b92035c04305360a8c911404d881a005a022c3c5093d010e7bc8f9505321872011c4bb004500ce2fb804b090d00b614a82fd0779007e3a8806b0066009c01081bf009a0114076801f01460b9a00fc06b0066009c00f8181009a068404981bb0fb605cc05981970e6e093cbfe401f80d600cc0138021037e013402280ed07620684a238093039e11b4069801f03761664996810300860e3417380e9266a07641a5860504b6083c33f876d03c2065c359802d25b2) (q (ReplayFast.packedGroup 6 0x10602d80a9055a5a4c092842f008205b202dcfbb00b601e403e405b8842427c02d803b0566416403fc35906be42c481690bd0292249203ec2ad00fa4d6441c842e80fb3d6c87982ad20e220e4878842f108e61f48778ea50de6083400d808f21c901e641c82ad1eb610bc879935905ee41c2038c095020601c4057809b04a642f2038d059084207bc1af8397205900f603690591e8600ec0048647007a01c42568f6d2d2243ba038c6fb095a43ba036c9a5002901ae3818a1c80bb011c39f801a807700ec32288390a1e026a01dc03b004a0ac4a3480a908a600c40628049824e006a01fc257080a0a4c1dd80a90d4e3c1c1e681270c8e02dc01b816d011900ee012803f007610141dd86a71e0e0f3434280488077051401f961f0c9214e40208f6d00ba09fc01d405da10e124c24a908b08be3a5a01fc42100d60a6413f90f12c3e422201dc07f08be005a012c025007e10141dd86a7079a009401f806b077600ec31e80498c8e024c03f8493014500fe01d800900c202e406a805d060e306c5588c1c80770094004800d007600fc00e8049060e01b40388c1b0a4e307a038c6c1001d01b61838c1b183e149c21090590862436c1e18359216101260128009007600340db905900120034216842b03d2222c98881b708420d7cb0283a2807f0024030803f004a00ec00680b90d6a0ae4024801b062a0c2c216842b036e09f42f290592112222c42884ef09c2131c26492af03c501260048061007e009401d96f30092019682c90f721ca1c8438781e30c7643bc7b390f2809300340db83072fd2149c60d403f804a00ec004800d00d60c340db403b80c200ec06a402580c220ec01290c1004a0024030803f0092035422b8423053201fa024c049217901762158ab10745012638185230a5a145c00d8c4d000e312201fc025007e080c85f400d8bde0034303403f80c220ec33680c5007e012406a80cb08a603ba024c061107619b40628025009203bc2d0829908aa0c3421082f504ce12f2024c2b3210100fe030883b0cda0314012804920d65a64332806c804b018441d8451300e00940de82030fea54bc9b982b30c5e00fc88140498d3a03e201fd0fd21d643d43808493030d0096228980700c220ec8818451300e018401f90f50532033c06a81eb022e043c75680251f8100fe101800900c220ec22881eb0b161634205807108421fd4a97807f0092178c06a80cf0566031c26a810f004a3eb40e58108804b02c4295805502850026004821d007e03bc2b6802500ba087405a4031806226f4852870322010096004803f00ca007445a802480cb01e4004821d0266025c03c807d004a002400d8313011604c410e965f0656019203ec21d012e009401b80090c7a01e401f80ef1c2a384c84b80f1213e0264090868d0cba581c03e907f0312024203ec08b00fa0484310960700ea0e7204cc09700f2006c10e803f01de14bc06a40978012009401f88b502fd019643c90c2804b08740128065016a3a6403c801b062602ea03cc21d004a002403c809900ca13cc04b4099843a00fc077800901321c842b640bb807e060410e80ef01a902660128a93116a002203cc21d007e03bc00487230ad900fe0128009043a00fc032827501ee01e429a8e991cea0a5c15a8ea9012e1c5c75586f700361cb475740979cea3a647be801480f300fc10e8009004a019413a80f700f2419c17a8f35052e044415a801520ea1c5c83b86f700361cb483d4079844a00fc10e8009004a019413a807921521cb413097c7214d01e605d801480cb17f402ec05d04420894826405d804a13c4833403f804a002410e805d007e0194090807920d6063c09981671526025c004407980120194090805d007e087404c818f0266059c03c80978e420354080406580ba009433b821d00ca026404b904d06be0cac0c59022812f0874004809700ba0194259803f043e4164064801b0e421c54080905d20be1a64a8484ad20ae18dc26a8d69114e221432b84e909d63eac091831102d1032637e870320be597c82e4099a93e414204bc05d00f30094549406580ba009483590490cee0874195818b06be408202ec009043a09d403040258012019410e8009004a017427980f680cb198410e96c4804b0094032909680eb00dc0b5816f01220332032c0251c2638540048661043a128cb6d96c5042e016c03280e9095d00960048661043a009402e806dad8a016a02ecedb001100960048025003a08743308723274d016e4d5813e807f00241dd86a703661482012c21d00c2009401dc09707750096012821d00c20024251866101aa5b1404c822b1d39009610e80090cc212840128009048a087403084a30cc207b401d869b06d618fc31e83bb01aa02641158eac807700940048245043a018425193a30776035404c80c9045601b47504025843a5b04004c21d0076002402e817b01d6156c03c807500b603641ab805903da007408080a9004a158401f96b301e501e606b8078818f00dc02c81ed01aa031c1b7809103165e1c0c7818906f2545a03cc05d02f60024075855b007601d402e800901d6156c06c807881d7089c10f905a81af035c15c80fe80db003c1d5806c81af0e6402ec03b043a03d4076805d1076192406b80ef07120c7407b40d7843a0ad403c85cd01ad017602e80ed01ea00ec07580ff0566) (ReplayFast.packedGroup 6 0xa54a9883a10a12000c01b81350099010601182b10a72587c1494039800203540df814d00620fc49e881d08067008c0a24001803e008c0188041007206fc06a80cb0002006c0cb843f0a3e222442c9407008a0374019848d0791011601b8044808300c40cb80298046014402080d501960a5401b83e10296113c0248028808301040304039829a00c400f8001003610fc45f8889280e12340e3401b8036079a010c35501aa0082019c92b2b12038c0504001806205442f2800101ba01441f780e509022eea000c031032e0002018c01f0bee010c00385ef07220034019804f006200e40e180b901aa0534029805501ca0fbc1d386bf0159015621c875d079203ec0e340538826100c1b681d0809f013c20984030832057c3ae8066809f345c023c3c902360fba008c0b70021006e1f8811b02a1005e00b801a8007000c00d404382ae006a019c033003500f60d9801a801f0d4c00740198032006a01cc663001d00de226801a806b1c9c00d4031834e003a015c6f1056d005e03b8043077a125c3968082802302f428780108007022422f80028023005c015827f0021000e39f8003052900beb778039017900a639e801a804f065c885402580f60052011c0270035004600882108027039c00d4011816602aa003c0070035001601d8542800719242c94001803a00048548035004a001408b81151d5e3d3401b800321fe011c02e801b05720b242b4909320c600c42b7907b0486431a001d0a9022e000c7574005800242a4012803501aa0054046801103ba000e12c90c68003004c01380011d5e000c0118f4d027200a4b499093028e027c0aa82bf017e418c3de87bb12921ed487f863d273241ec5148005009e3e14884865b05f1008e01398308007004c013801b0006014c06a4003803a004c88280011d5e0b747a681bf0546136400187bd26a2018c876864b22150006009802700360b7400e812f02523d347e1809d0002099488286ff0546136487f81550cb612b487686370182008c17c4001825e3d340948fc3013a3c548318081005e0abc05f90930f7a000488496b520f60bac09e90ff0cb614948634013803a0f6c00986b5058600f42b94013803a004c7a6803d837e0aec0898eaf155a431a009d10507b6004c16e801d057a0ab483190930d3a00f475780a521da442c3258054807b0f6c15e9063019e004c00d832305ba00f47e188c10a56278c069805586be40d201ed10507b60ab4849869d057a418c31c80130036007402a91090e6a4e6c256880321da1eb436c803c80ab1c64b5a90ff032a41ea009c01d0de2004c13291050dfe43fc02a846f04aa431a02acf4d0576044c0708eae8027007429785290a62134c28e8dcb00260f6c35a82bf055e0b0c2b99063212606fc33c82bb022600bc4d984ff1d5e1ef4b5a80e1155a1fac515950321fd014e1328f5b068901060468014807b18e426a846a806b00ec85440319eda0772011c63f2215007687b82b7007a416402a90e50c7600c484486f10046002484f801d21ee1c3c87980530185008e02d90f700aa008c018803d083e0c8c01386f11c46389439480410e3a00dc879803503da01646f78213042e025404280750ccd00d6877803d20b2015487280350062107c84490712ad200143f3950280ab00f482c842106be43d4325902c807b00c401e805502ba086cc20405b8e5e43da02ac03d00aa092415e81bf071643d202ad0bd007a0af402a8023074a06fa02ac03d048e1fd2011d0ef1d4a008c872403d8062422484f8025007607ec0fc803d00da3a9416490f10d3a42f449e823721de01ac838863101be125c7b690e4807b427c02a80248063108401e805b20b200c41ac90f52bc642c2018c03d00b641640188f4321e204040388ea500f23eec03e8a950062019401e805b0202017c87782552179017e3f6884100623d0c0df80711d4a43c4c53805f21c901963f687bf007a016c01881011e860ba4378816300ca000a03ec221045e41c49cc90ee80cb00c4032407981b6041409c4071807a016c82c807f0841016e378803100b60aa415a909f00da43c4012825100d5016e018819d2cde43c201ec0311e86006c01e8fbb0136009c0828ea500b60aa4124814080b700c47a1803d1f76006c04d8027020a3a9417482af21ee0106878801b05d20c8c7a1905908421cbc38e90f30d3243d402093472ad20d6402c8213217a0de485840418aba192c0df403d803600c47a18421007a427cb49802721e20a8c154832320b20104879869921ee1cbc02d934700cb06fc2ae805f8c9643d202dd0ef20b202bcab4822f00be38bc7528f630fb603f2020c71d21ed00f601e803105f601b4012804100ab093485e404185f6006c080870f21ed00f601882fb00da002401d8025003643cc0329059020200f487281e30fd22024020831b05c641c412190bc80830bec012803b006201b4032804121e6015402d4065856a0944062405b80620bec036800900760404038803d00c9010617d806d007206fa018c041213e009401d82b90606010484f803b057243c415990590c72002402d80a903de1084018807d21b610c403c407d8082427c01d82b320b210841ac835f21ea42c481690bd06ee57ba03cc0d507ea0b344608f631d4a017cb4b90710fd20b7c22c40318082427c01d82b921e21bc40188ff700d5))) (q (ReplayFast.packedGroup 4 0xe4400c80070002000c20984190f9a0e82001c007000617dc00c80468007004c00c80010006407468681828007004c1c880190bee218c3f287cf000a121c000806f12fe000a002c85d1096004c23d8391003200040b28073038d000e1fc8c73029a02e400740018002008c00480430006001406a400980160002002c3e7000900060048001304e6112001c0230086000a004c0230012003400a801102620fa4002401180460034b798369052a00f401a8010802b00cc004400d804601840df808902b2181400a802d00a200d409a801680130e44011801f0002035403081bf0112053400a850901ba014400d80570b4e17ec44593112c0a029a001c02100c206fc0dd8015004a1002000c0230042007c00081830006035403081bf029a0024131800d0086001c0dd8025005e0dba006c30100460a742f297b102fa22240348859002a03dc06e805101b624ac1e7400986020e4404482f105420a7445f808480070004180800307220a8414e81972a5200a2001c0410172000418086bf0bda008c1318003053a4fd4004888b054a2144006850901ba138c26283ce801b008c00e803b0a3e00fc8514003808202e40008301003e010c003800d00aa0472000c0010072007c209802300620fc420e85e70082032c0688403032e1d742d4943d0052) (q (ReplayFast.packedGroup 2 0xe4400c85f70002075c2434001809617dc00180050002046c043811c8003000400c804b080d000e00c80030096104a001c003000a0004288801c800b0064003800500960f22002c007000a012c1f740058012001c2fb80010236001420c40098722006400385f715ea09cc5b0400590c233fa001c04b0026) (ReplayFast.packedGroup 0 0x15fd005600043a880268003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34425 : (runProg 6 (evenMask 217) (s34425,get4 s34425 0) p34425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6561 := (m.poolC false [27, 57] [40] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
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
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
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
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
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
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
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
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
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
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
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
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h58 h62 h63 h64 h78 h80 h87 h90 h102 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u62 (R u45 Z3108 45) 62) 63)
  have good : Claims4 f s34425 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3524,Z7140,(R u1 Z3 1)⟩,⟨Z932,Z4570,(R Z7646 u28 28),Z932⟩,⟨Z1578,Z5316,Z1578,Z1578⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6110,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z176,Z3733,(R (R (R Z7322 u16 16) u28 28) u80 80),Z176⟩,⟨Z1098,Z4792,(R Z7781 u64 64),Z1098⟩,⟨(R u107 Z1818 107),Z5454,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2664,Z6733,Z2664,Z2664⟩⟩,⟨⟨(R Z352 u87 87),(R Z4020 u102 102),(R (R Z7392 u16 16) u80 80),(R Z352 u87 87)⟩,⟨Z1205,Z4941,Z1205,Z1205⟩,⟨Z2044,(R (R (R Z5560 u87 87) u102 102) u106 106),Z2044,Z2044⟩,⟨Z2853,Z6856,Z2853,Z2853⟩⟩,⟨⟨(R Z589 u28 28),(R Z4340 u102 102),(R Z7500 u64 64),(R Z589 u28 28)⟩,⟨Z1394,Z5198,Z1394,Z1394⟩,⟨(R u107 Z2227 107),(R (R Z5740 u106 106) u124 124),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R Z6995 u28 28),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,(R (R Z7174 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z992,(R Z4630 u102 102),Z7668,Z992⟩,⟨Z1601,(R (R Z5337 u87 87) u124 124),Z1601,Z1601⟩,⟨(R u113 Z2514 113),(R (R Z6266 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3794,(R (R Z7338 u16 16) u80 80),(R u1 Z206 1)⟩,⟨Z1114,(R Z4816 u87 87),Z7798,Z1114⟩,⟨Z1866,Z5474,Z1866,Z1866⟩,⟨(R u113 Z2708 113),(R (R Z6771 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4100 u106 106),Z7417,(R Z379 u16 16)⟩,⟨Z1239,(R Z4963 u124 124),Z1239,Z1239⟩,⟨Z2061,(R Z5657 u106 106),Z2061,Z2061⟩,⟨Z2877,(R (R Z6885 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4386 u87 87),Z7534,(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z5219 u124 124),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u43 Z2244 43),Z5770,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7032 u58 58),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,(R Z7263 u58 58),(R u65 Z67 65)⟩,⟨Z1022,Z4696,(R (R Z7687 u58 58) u64 64),Z1022⟩,⟨Z1655,(R Z5379 u124 124),Z1655,Z1655⟩,⟨(R u113 Z2551 113),Z6384,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3835,(R (R (R Z7358 u16 16) u28 28) u80 80),(R Z269 u14 14)⟩,⟨Z1135,Z4861,Z7833,Z1135⟩,⟨Z1889,(R (R Z5496 u106 106) u124 124),Z1889,Z1889⟩,⟨Z2757,Z6794,Z2757,Z2757⟩⟩,⟨⟨(R Z405 u80 80),Z4236,(R Z7444 u28 28),(R Z405 u80 80)⟩,⟨(R u26 Z1255 26),Z5005,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2083,(R Z5682 u102 102),Z2083,Z2083⟩,⟨Z2893,(R (R Z6925 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R (R u78 Z719 78) u80 80),Z4480,Z7574,(R (R u78 Z719 78) u80 80)⟩,⟨Z1501,Z5259,Z1501,Z1501⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R Z5803 u106 106),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3380,(R (R (R Z7066 u16 16) u58 58) u80 80),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3686,(R (R (R Z7305 u16 16) u58 58) u80 80),(R u65 Z127 65)⟩,⟨Z1040,(R Z4770 u87 87),(R (R Z7746 u28 28) u58 58),Z1040⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5421 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2605 113),(R Z6622 u58 58),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z310,Z3879,(R (R (R Z7375 u16 16) u58 58) u80 80),Z310⟩,⟨Z1154,(R Z4895 u124 124),Z1154,Z1154⟩,⟨Z1966,(R Z5538 u87 87),Z1966,Z1966⟩,⟨Z2816,Z6823,Z2816,Z2816⟩⟩,⟨⟨(R u43 Z522 43),Z4288,(R Z7467 u64 64),(R u43 Z522 43)⟩,⟨(R (R (R u26 Z1329 26) u28 28) u58 58),(R Z5029 u102 102),(R (R (R u26 Z1329 26) u28 28) u58 58),(R (R (R u26 Z1329 26) u28 28) u58 58)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5712,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u63 (R u43 Z3011 43) 63),Z6950,(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨(R Z775 u80 80),Z4528,Z7612,(R Z775 u80 80)⟩,⟨(R u62 Z1528 62),Z5280,(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨Z2329,(R Z5853 u106 106),Z2329,Z2329⟩,⟨Z3464,(R Z7097 u28 28),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3546,(R Z7151 u64 64),(R u65 Z19 65)⟩,⟨Z958,(R Z4580 u124 124),Z7652,Z958⟩,⟨(R u63 Z1582 63),Z5320,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R Z2484 u80 80),(R Z6194 u28 28),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z184,Z3758,(R (R Z7326 u16 16) u80 80),Z184⟩,⟨Z1102,Z4801,(R Z7785 u58 58),Z1102⟩,⟨Z1833,(R Z5458 u106 106),Z1833,Z1833⟩,⟨Z2673,Z6739,Z2673,Z2673⟩⟩,⟨⟨Z357,Z4036,(R (R (R Z7396 u16 16) u64 64) u80 80),Z357⟩,⟨Z1210,Z4947,Z1210,Z1210⟩,⟨Z2049,(R (R Z5566 u87 87) u106 106),Z2049,Z2049⟩,⟨(R Z2864 u64 64),(R Z6862 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z599,(R Z4348 u106 106),Z7514,Z599⟩,⟨Z1407,Z5204,Z1407,Z1407⟩,⟨(R u107 Z2232 107),(R Z5753 u102 102),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u62 (R (R Z3183 u58 58) u61 61) 62),Z7002,(R u62 (R (R Z3183 u58 58) u61 61) 62),(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3596,(R (R Z7179 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z999,(R Z4650 u106 106),Z7674,Z999⟩,⟨(R Z1621 u127 127),Z5358,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2518 113),(R (R Z6280 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3811,(R (R (R Z7342 u16 16) u64 64) u80 80),(R u65 Z226 65)⟩,⟨Z1122,(R (R Z4823 u87 87) u124 124),(R Z7810 u58 58),Z1122⟩,⟨Z1876,(R Z5478 u124 124),Z1876,Z1876⟩,⟨(R u113 Z2718 113),(R (R Z6775 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z385,(R Z4109 u124 124),(R Z7421 u58 58),Z385⟩,⟨Z1243,(R (R Z4971 u87 87) u102 102),Z1243,Z1243⟩,⟨Z2065,(R Z5664 u102 102),Z2065,Z2065⟩,⟨Z2881,Z6892,Z2881,Z2881⟩⟩,⟨⟨(R u109 Z657 109),(R Z4396 u87 87),(R Z7544 u58 58),(R u109 Z657 109)⟩,⟨Z1466,(R (R Z5227 u87 87) u102 102),Z1466,Z1466⟩,⟨(R u43 Z2248 43),(R (R Z5776 u106 106) u124 124),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3322,(R (R Z7037 u16 16) u80 80),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3653,(R (R Z7293 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z1027,Z4734,(R (R Z7695 u28 28) u58 58),Z1027⟩,⟨Z1662,(R Z5390 u102 102),Z1662,Z1662⟩,⟨(R u113 Z2555 113),(R Z6490 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3860,(R (R Z7362 u16 16) u80 80),(R Z273 u14 14)⟩,⟨Z1140,(R Z4865 u124 124),Z7843,Z1140⟩,⟨(R u45 Z1899 45),(R Z5523 u87 87),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R Z2782 u126 126),Z6803,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4256,(R Z7449 u28 28),(R u65 Z440 65)⟩,⟨Z1293,(R Z5009 u124 124),Z1293,Z1293⟩,⟨Z2093,Z5689,Z2093,Z2093⟩,⟨(R u113 Z2937 113),(R (R Z6929 u16 16) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R u78 Z723 78) u80 80),(R Z4490 u106 106),(R Z7588 u28 28),(R (R u78 Z723 78) u80 80)⟩,⟨Z1510,Z5264,Z1510,Z1510⟩,⟨(R u109 Z2316 109),(R (R Z5817 u102 102) u106 106),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3393,Z7070,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z141,Z3696,(R (R Z7309 u16 16) u80 80),Z141⟩,⟨Z1065,Z4775,(R Z7760 u28 28),Z1065⟩,⟨Z1746,(R (R Z5425 u87 87) u106 106),Z1746,Z1746⟩,⟨(R u113 Z2617 113),Z6658,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z328,Z3883,(R (R Z7379 u16 16) u80 80),Z328⟩,⟨Z1159,(R Z4923 u87 87),Z1159,Z1159⟩,⟨Z1996,(R Z5544 u87 87),Z1996,Z1996⟩,⟨(R Z2836 u87 87),(R Z6828 u64 64),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4304 u124 124),Z7475,(R u107 Z547 107)⟩,⟨Z1360,(R (R Z5033 u102 102) u124 124),Z1360,Z1360⟩,⟨(R u43 Z2210 43),(R Z5719 u106 106),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u43 Z3019 43),Z6965,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4536,Z7619,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u62 (R u26 Z1537 26) 62),(R Z5287 u102 102),(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u45 Z2334 45),Z5970,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3489,Z7103,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,Z7158,(R u65 Z23 65)⟩,⟨Z982,(R Z4600 u106 106),Z7656,Z982⟩,⟨Z1586,(R Z5324 u124 124),Z1586,Z1586⟩,⟨(R u113 Z2506 113),(R (R Z6244 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z188,Z3762,(R (R (R Z7330 u16 16) u58 58) u80 80),Z188⟩,⟨Z1106,(R Z4805 u102 102),(R Z7789 u58 58),Z1106⟩,⟨Z1843,Z5464,Z1843,Z1843⟩,⟨(R Z2678 u124 124),(R (R Z6748 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z365,Z4064,(R Z7401 u28 28),Z365⟩,⟨Z1218,Z4955,Z1218,Z1218⟩,⟨Z2053,(R (R Z5572 u87 87) u106 106),Z2053,Z2053⟩,⟨Z2869,(R Z6868 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R Z612 u80 80),Z4356,(R Z7522 u28 28),(R Z612 u80 80)⟩,⟨Z1411,Z5211,Z1411,Z1411⟩,⟨(R u107 Z2236 107),(R Z5758 u124 124),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z7006,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,(R (R Z7185 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z1008,(R Z4673 u106 106),Z7679,Z1008⟩,⟨Z1627,(R Z5367 u106 106),Z1627,Z1627⟩,⟨(R u49 Z2523 49),Z6304,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3818,(R (R Z7347 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1126,Z4845,(R (R Z7817 u58 58) u64 64),Z1126⟩,⟨Z1881,(R Z5484 u102 102),Z1881,Z1881⟩,⟨(R u113 Z2726 113),Z6779,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z392,(R Z4200 u87 87),Z7428,Z392⟩,⟨Z1247,Z4991,Z1247,Z1247⟩,⟨Z2069,(R Z5669 u124 124),Z2069,Z2069⟩,⟨Z2885,Z6898,Z2885,Z2885⟩⟩,⟨⟨(R u109 Z664 109),(R Z4404 u87 87),Z7558,(R u109 Z664 109)⟩,⟨Z1477,(R Z5231 u87 87),Z1477,Z1477⟩,⟨(R u43 Z2252 43),(R (R Z5790 u102 102) u106 106),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3339,(R (R Z7056 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3672,(R (R (R Z7297 u16 16) u28 28) u80 80),(R u1 Z92 1)⟩,⟨Z1031,Z4741,Z7708,Z1031⟩,⟨(R Z1672 u80 80),(R (R Z5394 u102 102) u124 124),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨Z2574,(R Z6550 u28 28),Z2574,Z2574⟩⟩,⟨⟨(R u78 Z284 78),Z3864,(R (R Z7366 u16 16) u80 80),(R u78 Z284 78)⟩,⟨Z1145,(R (R Z4877 u102 102) u106 106),(R Z7847 u64 64),Z1145⟩,⟨Z1944,(R Z5527 u87 87),Z1944,Z1944⟩,⟨(R (R Z2786 u102 102) u126 126),Z6811,(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨(R u26 Z469 26),Z4268,Z7456,(R u26 Z469 26)⟩,⟨(R Z1302 u90 90),(R Z5015 u106 106),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R Z2097 u102 102),(R (R Z5695 u106 106) u124 124),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R (R (R (R Z2995 u90 90) u106 106) u124 124) u126 126),Z6934,(R (R (R (R Z2995 u90 90) u106 106) u124 124) u126 126),(R (R (R (R Z2995 u90 90) u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4498,Z7599,(R (R Z748 u16 16) u47 47)⟩,⟨Z1516,Z5270,Z1516,Z1516⟩,⟨(R u109 Z2321 109),(R (R (R Z5825 u102 102) u106 106) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3432,Z7076,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z160,Z3712,(R (R Z7314 u16 16) u80 80),Z160⟩,⟨(R Z1089 u87 87),Z4780,(R (R (R Z7768 u28 28) u58 58) u64 64),(R Z1089 u87 87)⟩,⟨(R (R Z1779 u102 102) u106 106),Z5443,(R (R Z1779 u102 102) u106 106),(R (R Z1779 u102 102) u106 106)⟩,⟨Z2646,(R Z6700 u64 64),Z2646,Z2646⟩⟩,⟨⟨Z335,Z3984,(R (R Z7384 u16 16) u80 80),Z335⟩,⟨Z1163,Z4928,Z1163,Z1163⟩,⟨(R Z2020 u47 47),(R (R Z5548 u87 87) u124 124),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2840,(R (R Z6846 u28 28) u58 58),Z2840,Z2840⟩⟩,⟨⟨(R u107 Z556 107),Z4324,Z7483,(R u107 Z556 107)⟩,⟨(R Z1383 u28 28),(R (R Z5044 u106 106) u124 124),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2216 43),(R (R Z5726 u102 102) u106 106),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z3073 u58 58) u64 64),(R Z6969 u58 58),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4544 u124 124),Z7624,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u78 Z1559 78),(R Z5295 u124 124),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5990 u28 28),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3498,Z7114,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3574,Z7164,(R u65 Z27 65)⟩,⟨Z986,(R Z4612 u124 124),Z7663,Z986⟩,⟨(R u63 Z1590 63),(R Z5331 u87 87),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u113 Z2510 113),(R (R (R Z6254 u16 16) u28 28) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z192,Z3767,(R (R Z7334 u16 16) u80 80),Z192⟩,⟨Z1110,Z4809,(R Z7793 u64 64),Z1110⟩,⟨Z1856,Z5468,Z1856,Z1856⟩,⟨(R u49 Z2682 49),(R (R Z6767 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z375 u16 16),Z4084,Z7408,(R Z375 u16 16)⟩,⟨Z1223,Z4959,Z1223,Z1223⟩,⟨Z2057,(R (R Z5578 u87 87) u124 124),Z2057,Z2057⟩,⟨Z2873,Z6874,Z2873,Z2873⟩⟩,⟨⟨(R Z616 u80 80),(R Z4376 u87 87),(R (R Z7530 u28 28) u64 64),(R Z616 u80 80)⟩,⟨Z1447,Z5215,Z1447,Z1447⟩,⟨(R u107 Z2240 107),(R Z5764 u102 102),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),Z7023,(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,(R Z7236 u58 58),(R u65 Z63 65)⟩,⟨Z1018,(R Z4678 u106 106),(R Z7683 u58 58),Z1018⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z5374 u102 102),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2529 49),Z6338,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z247,Z3828,(R (R (R Z7354 u16 16) u28 28) u80 80),Z247⟩,⟨Z1131,Z4854,Z7823,Z1131⟩,⟨Z1885,Z5490,Z1885,Z1885⟩,⟨(R u62 Z2749 62),Z6786,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4224 u102 102),(R Z7433 u64 64),(R Z401 u80 80)⟩,⟨(R Z1251 u87 87),(R Z4999 u124 124),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2075,Z5675,Z2075,Z2075⟩,⟨Z2889,(R (R Z6920 u16 16) u80 80),Z2889,Z2889⟩⟩,⟨⟨(R u78 Z715 78),Z4470,Z7569,(R u78 Z715 78)⟩,⟨Z1494,Z5253,Z1494,Z1494⟩,⟨(R u45 Z2299 45),(R Z5796 u106 106),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3359,(R (R Z7061 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3680,(R (R Z7301 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1035,Z4747,(R Z7735 u28 28),Z1035⟩,⟨(R Z1677 u80 80),(R Z5409 u124 124),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u49 Z2591 49),(R (R Z6566 u28 28) u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z296 u102 102),Z3874,(R (R Z7370 u16 16) u80 80),(R Z296 u102 102)⟩,⟨Z1150,(R Z4886 u124 124),(R (R Z7852 u58 58) u64 64),Z1150⟩,⟨Z1959,(R (R Z5534 u87 87) u102 102),Z1959,Z1959⟩,⟨Z2797,(R Z6817 u64 64),Z2797,Z2797⟩⟩,⟨⟨(R u78 Z496 78),Z4276,(R Z7460 u64 64),(R u78 Z496 78)⟩,⟨(R u26 Z1312 26),Z5022,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5708,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2999,Z6941,Z2999,Z2999⟩⟩,⟨⟨Z767,Z4516,(R Z7603 u58 58),Z767⟩,⟨(R u26 Z1520 26),(R Z5274 u124 124),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u109 Z2325 109),(R Z5838 u106 106),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3439,Z7086,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z172,Z3718,(R (R (R Z7318 u16 16) u58 58) u80 80),Z172⟩,⟨(R Z1094 u87 87),Z4787,Z7776,(R Z1094 u87 87)⟩,⟨Z1784,(R Z5448 u106 106),Z1784,Z1784⟩,⟨Z2651,Z6722,Z2651,Z2651⟩⟩,⟨⟨Z348,Z4004,(R (R Z7388 u16 16) u80 80),Z348⟩,⟨Z1168,Z4932,Z1168,Z1168⟩,⟨Z2032,(R Z5554 u87 87),Z2032,Z2032⟩,⟨Z2846,Z6852,Z2846,Z2846⟩⟩,⟨⟨Z567,Z4332,Z7489,Z567⟩,⟨Z1388,Z5193,Z1388,Z1388⟩,⟨(R u43 Z2223 43),(R Z5732 u106 106),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R (R Z3078 u28 28) u58 58) u64 64),Z6975,(R (R (R Z3078 u28 28) u58 58) u64 64),(R (R (R Z3078 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z921,(R Z4560 u102 102),(R Z7630 u58 58),Z921⟩,⟨Z1574,(R Z5304 u124 124),Z1574,Z1574⟩,⟨(R (R Z2456 u47 47) u64 64),(R (R Z6038 u16 16) u80 80),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3506,(R (R Z7135 u28 28) u58 58),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3525,Z7141,(R u1 Z4 1)⟩,⟨(R Z933 u90 90),Z4572,(R Z7647 u28 28),(R Z933 u90 90)⟩,⟨(R u63 Z1579 63),Z5317,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨Z2478,Z6134,Z2478,Z2478⟩⟩,⟨⟨Z178,Z3735,(R (R Z7323 u16 16) u80 80),Z178⟩,⟨Z1099,(R Z4793 u106 106),Z7782,Z1099⟩,⟨(R u107 Z1819 107),Z5455,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2666,Z6735,Z2666,Z2666⟩⟩,⟨⟨Z353,(R Z4026 u106 106),(R (R (R Z7393 u16 16) u58 58) u80 80),Z353⟩,⟨Z1206,Z4942,Z1206,Z1206⟩,⟨Z2046,(R (R Z5561 u87 87) u102 102),Z2046,Z2046⟩,⟨Z2856,Z6857,Z2856,Z2856⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4342,(R Z7502 u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1395,Z5199,Z1395,Z1395⟩,⟨(R u107 Z2228 107),Z5743,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R Z6996 u28 28),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,(R (R Z7176 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z993,(R Z4632 u102 102),Z7669,Z993⟩,⟨Z1604,Z5352,Z1604,Z1604⟩,⟨(R u113 Z2515 113),(R (R Z6270 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3799,(R (R Z7339 u16 16) u80 80),(R u1 Z207 1)⟩,⟨Z1115,(R Z4817 u87 87),Z7803,Z1115⟩,⟨Z1869,(R Z5475 u106 106),Z1869,Z1869⟩,⟨(R u113 Z2712 113),(R (R Z6772 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z380,Z4102,Z7418,Z380⟩,⟨Z1240,(R Z4967 u87 87),Z1240,Z1240⟩,⟨Z2062,Z5658,Z2062,Z2062⟩,⟨Z2878,Z6886,Z2878,Z2878⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4388 u87 87),Z7536,(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z5224 u87 87),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u43 Z2245 43),(R Z5771 u124 124),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7033 u64 64),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R Z7270 u58 58),(R u65 Z68 65)⟩,⟨Z1023,(R Z4698 u124 124),(R Z7688 u28 28),Z1023⟩,⟨Z1656,(R Z5382 u102 102),Z1656,Z1656⟩,⟨(R u113 Z2552 113),(R Z6454 u28 28),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z270,Z3854,(R (R (R Z7359 u16 16) u28 28) u80 80),Z270⟩,⟨Z1137,(R Z4862 u106 106),Z7834,Z1137⟩,⟨Z1890,(R Z5500 u124 124),Z1890,Z1890⟩,⟨Z2764,(R Z6796 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z414 1),Z4240,(R Z7445 u28 28),(R u1 Z414 1)⟩,⟨Z1270,(R Z5006 u106 106),Z1270,Z1270⟩,⟨Z2084,(R Z5683 u102 102),Z2084,Z2084⟩,⟨(R (R Z2916 u58 58) u61 61),(R (R Z6926 u16 16) u80 80),(R (R Z2916 u58 58) u61 61),(R (R Z2916 u58 58) u61 61)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z4482 u102 102),(R Z7576 u58 58),(R (R u78 Z720 78) u80 80)⟩,⟨Z1503,(R Z5260 u102 102),Z1503,Z1503⟩,⟨(R u109 Z2313 109),(R (R Z5804 u106 106) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3388,(R (R (R Z7067 u16 16) u64 64) u80 80),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3688,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z128 65)⟩,⟨Z1041,Z4772,(R Z7749 u28 28),Z1041⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5422 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2612 113),(R Z6624 u58 58),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z320,Z3880,(R (R (R Z7376 u16 16) u64 64) u80 80),Z320⟩,⟨Z1155,(R Z4898 u124 124),Z1155,Z1155⟩,⟨Z1967,(R (R Z5539 u87 87) u124 124),Z1967,Z1967⟩,⟨Z2819,Z6824,Z2819,Z2819⟩⟩,⟨⟨(R u43 Z531 43),(R Z4290 u106 106),Z7468,(R u43 Z531 43)⟩,⟨(R (R (R u26 Z1330 26) u28 28) u58 58),(R (R Z5030 u102 102) u106 106),(R (R (R u26 Z1330 26) u28 28) u58 58),(R (R (R u26 Z1330 26) u28 28) u58 58)⟩,⟨(R Z2176 u58 58),(R Z5714 u124 124),(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨(R u43 Z3015 43),Z6959,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4530 u106 106),Z7613,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u26 Z1530 26),Z5281,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 Z2330 45),(R (R Z5854 u106 106) u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3465,Z7098,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3547,Z7152,(R u65 Z20 65)⟩,⟨Z959,(R Z4592 u102 102),Z7653,Z959⟩,⟨Z1583,(R Z5321 u106 106),Z1583,Z1583⟩,⟨(R Z2485 u80 80),(R (R Z6234 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z185,Z3759,(R (R Z7327 u16 16) u80 80),Z185⟩,⟨Z1103,Z4802,(R Z7786 u64 64),Z1103⟩,⟨Z1837,Z5459,Z1837,Z1837⟩,⟨(R Z2675 u124 124),Z6742,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z359,(R Z4040 u124 124),(R (R (R (R Z7397 u16 16) u58 58) u64 64) u80 80),Z359⟩,⟨Z1211,(R Z4949 u124 124),Z1211,Z1211⟩,⟨Z2050,(R Z5567 u87 87),Z2050,Z2050⟩,⟨(R Z2866 u64 64),Z6863,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z605,Z4350,Z7517,Z605⟩,⟨Z1408,(R Z5205 u124 124),Z1408,Z1408⟩,⟨(R u107 Z2233 107),Z5754,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R u62 (R Z3184 u58 58) 62) u64 64),Z7003,(R (R u62 (R Z3184 u58 58) 62) u64 64),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R (R Z7181 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z1001,(R Z4652 u106 106),Z7675,Z1001⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z5360 u124 124),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u113 Z2519 113),(R (R (R Z6288 u16 16) u58 58) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3813,(R (R (R Z7343 u16 16) u28 28) u80 80),(R u65 Z227 65)⟩,⟨Z1123,Z4838,(R Z7811 u64 64),Z1123⟩,⟨Z1877,(R Z5481 u102 102),Z1877,Z1877⟩,⟨(R u113 Z2719 113),(R (R Z6776 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z386,(R Z4110 u124 124),(R Z7422 u64 64),Z386⟩,⟨Z1244,(R Z4974 u87 87),Z1244,Z1244⟩,⟨Z2066,(R Z5666 u106 106),Z2066,Z2066⟩,⟨Z2882,Z6895,Z2882,Z2882⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4398 u87 87) u106 106),(R Z7545 u64 64),(R u109 Z659 109)⟩,⟨Z1467,(R Z5228 u87 87),Z1467,Z1467⟩,⟨(R u43 Z2249 43),(R Z5780 u124 124),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3325,(R (R Z7053 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z87,Z3654,(R (R Z7294 u16 16) u80 80),Z87⟩,⟨Z1028,Z4735,Z7701,Z1028⟩,⟨Z1664,(R (R Z5391 u102 102) u106 106),Z1664,Z1664⟩,⟨(R u113 Z2556 113),(R Z6526 u58 58),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u78 Z275 78),Z3861,(R (R Z7363 u16 16) u80 80),(R u78 Z275 78)⟩,⟨Z1142,(R Z4868 u102 102),(R Z7844 u58 58),Z1142⟩,⟨(R u109 Z1930 109),(R (R Z5524 u87 87) u102 102),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2783 u102 102),(R Z6805 u64 64),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z455,(R Z4258 u87 87),(R Z7450 u28 28),Z455⟩,⟨Z1296,Z5012,Z1296,Z1296⟩,⟨Z2094,(R Z5690 u124 124),Z2094,Z2094⟩,⟨Z2942,(R (R (R Z6930 u16 16) u58 58) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z724,(R Z4492 u106 106),(R Z7593 u28 28),Z724⟩,⟨Z1513,(R Z5265 u124 124),Z1513,Z1513⟩,⟨(R u109 Z2317 109),(R Z5818 u102 102),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3394,(R Z7072 u28 28),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z148,Z3707,(R (R (R Z7310 u16 16) u28 28) u80 80),Z148⟩,⟨Z1067,(R Z4776 u102 102),(R (R Z7761 u28 28) u58 58),Z1067⟩,⟨Z1754,(R Z5426 u87 87),Z1754,Z1754⟩,⟨Z2626,(R Z6670 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z330,Z3884,(R (R (R Z7381 u16 16) u58 58) u80 80),Z330⟩,⟨Z1160,Z4925,Z1160,Z1160⟩,⟨Z2006,(R (R Z5545 u87 87) u106 106),Z2006,Z2006⟩,⟨(R (R Z2837 u87 87) u127 127),(R Z6840 u28 28),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4314 u87 87),Z7476,(R u107 Z548 107)⟩,⟨Z1371,(R Z5039 u124 124),Z1371,Z1371⟩,⟨(R u43 Z2212 43),Z5720,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3041 107),Z6966,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4540,Z7620,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1547,(R Z5288 u102 102),Z1547,Z1547⟩,⟨(R u62 (R u45 Z2335 45) 62),Z5972,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3491,Z7104,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3569,Z7159,(R u65 Z24 65)⟩,⟨(R Z983 u87 87),Z4604,Z7657,(R Z983 u87 87)⟩,⟨(R u63 Z1587 63),(R Z5328 u87 87),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u113 Z2507 113),(R (R Z6246 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z189,Z3763,(R (R (R Z7331 u16 16) u64 64) u80 80),Z189⟩,⟨Z1107,Z4806,(R Z7790 u64 64),Z1107⟩,⟨Z1849,(R Z5465 u102 102),Z1849,Z1849⟩,⟨(R Z2679 u124 124),(R (R Z6764 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z366,(R Z4068 u87 87),Z7402,Z366⟩,⟨Z1220,Z4956,Z1220,Z1220⟩,⟨Z2054,(R (R Z5573 u87 87) u106 106),Z2054,Z2054⟩,⟨Z2870,Z6869,Z2870,Z2870⟩⟩,⟨⟨(R Z613 u80 80),(R Z4358 u124 124),(R Z7523 u28 28),(R Z613 u80 80)⟩,⟨Z1412,Z5212,Z1412,Z1412⟩,⟨(R u107 Z2237 107),(R Z5761 u102 102),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),(R Z7008 u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3617,(R (R (R Z7186 u16 16) u58 58) u80 80),(R u1 Z44 1)⟩,⟨(R Z1010 u28 28),(R Z4674 u106 106),(R Z7680 u58 58),(R Z1010 u28 28)⟩,⟨(R (R Z1647 u28 28) u64 64),Z5368,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u49 Z2525 49),Z6326,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3825,(R (R (R Z7351 u16 16) u58 58) u80 80),(R u65 Z237 65)⟩,⟨Z1127,(R Z4846 u124 124),Z7819,Z1127⟩,⟨Z1882,(R (R Z5485 u102 102) u124 124),Z1882,Z1882⟩,⟨Z2731,Z6780,Z2731,Z2731⟩⟩,⟨⟨Z395,Z4214,Z7429,Z395⟩,⟨(R Z1248 u87 87),(R Z4996 u106 106),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2072,(R Z5672 u102 102),Z2072,Z2072⟩,⟨Z2886,(R (R Z6917 u16 16) u80 80),Z2886,Z2886⟩⟩,⟨⟨(R u78 Z702 78),(R Z4408 u87 87),(R Z7560 u64 64),(R u78 Z702 78)⟩,⟨(R Z1488 u61 61),(R (R Z5232 u87 87) u124 124),(R Z1488 u61 61),(R Z1488 u61 61)⟩,⟨(R u107 Z2273 107),(R Z5791 u102 102),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3351,(R (R Z7057 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3674,(R (R Z7298 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z1032,(R Z4743 u102 102),(R Z7710 u58 58),Z1032⟩,⟨(R Z1674 u80 80),(R Z5403 u106 106),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u49 Z2576 49),(R Z6554 u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z285,Z3866,(R (R Z7367 u16 16) u80 80),Z285⟩,⟨Z1146,(R Z4878 u102 102),(R (R Z7848 u58 58) u64 64),Z1146⟩,⟨Z1949,(R Z5528 u87 87),Z1949,Z1949⟩,⟨Z2787,Z6812,Z2787,Z2787⟩⟩,⟨⟨(R u26 Z475 26),Z4270,Z7457,(R u26 Z475 26)⟩,⟨(R Z1304 u90 90),Z5017,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R Z2098 u102 102),Z5698,(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨(R (R (R Z2996 u90 90) u106 106) u124 124),(R Z6936 u28 28),(R (R (R Z2996 u90 90) u106 106) u124 124),(R (R (R Z2996 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4500,Z7600,(R (R Z749 u16 16) u47 47)⟩,⟨Z1517,(R Z5271 u106 106),Z1517,Z1517⟩,⟨(R u109 Z2322 109),(R Z5828 u102 102),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3433,Z7077,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z161,Z3713,(R (R Z7315 u16 16) u80 80),Z161⟩,⟨(R Z1090 u87 87),(R Z4781 u124 124),Z7772,(R Z1090 u87 87)⟩,⟨(R Z1780 u102 102),Z5444,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2647,(R (R Z6710 u58 58) u64 64),Z2647,Z2647⟩⟩,⟨⟨Z341,Z3990,(R (R Z7385 u16 16) u80 80),Z341⟩,⟨Z1164,(R Z4929 u102 102),Z1164,Z1164⟩,⟨(R Z2021 u47 47),(R (R Z5551 u87 87) u102 102),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2841,Z6849,Z2841,Z2841⟩⟩,⟨⟨(R u107 Z557 107),Z4326,(R Z7484 u58 58),(R u107 Z557 107)⟩,⟨(R Z1384 u28 28),Z5047,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u43 Z2217 43),(R Z5727 u102 102),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R (R (R Z3074 u28 28) u58 58) u64 64),(R Z6970 u64 64),(R (R (R Z3074 u28 28) u58 58) u64 64),(R (R (R Z3074 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z883,Z4554,Z7627,Z883⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z5298 u106 106),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6006,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3500,(R Z7128 u28 28),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3575,(R Z7165 u58 58),(R u65 Z28 65)⟩,⟨(R Z988 u87 87),(R Z4624 u102 102),(R Z7665 u58 58),(R Z988 u87 87)⟩,⟨(R u63 Z1591 63),(R (R Z5332 u87 87) u102 102),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u113 Z2511 113),(R (R (R Z6256 u16 16) u28 28) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z193,Z3773,(R (R Z7335 u16 16) u80 80),Z193⟩,⟨Z1111,(R Z4810 u124 124),(R Z7795 u64 64),Z1111⟩,⟨Z1858,Z5469,Z1858,Z1858⟩,⟨(R u49 Z2687 49),(R (R Z6768 u16 16) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z376,Z4088,Z7411,Z376⟩,⟨Z1224,(R Z4960 u106 106),Z1224,Z1224⟩,⟨Z2058,(R (R Z5581 u87 87) u124 124),Z2058,Z2058⟩,⟨Z2874,Z6875,Z2874,Z2874⟩⟩,⟨⟨(R Z617 u80 80),(R Z4378 u87 87),Z7531,(R Z617 u80 80)⟩,⟨Z1456,(R Z5216 u106 106),Z1456,Z1456⟩,⟨(R u107 Z2241 107),(R (R Z5765 u102 102) u124 124),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),Z7024,(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3632,(R Z7246 u58 58),(R u65 Z64 65)⟩,⟨Z1019,(R Z4680 u106 106),(R Z7684 u64 64),Z1019⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z5375,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2532 49),(R Z6346 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z251,Z3829,(R (R (R Z7355 u16 16) u28 28) u80 80),Z251⟩,⟨Z1132,(R Z4856 u124 124),(R Z7830 u58 58),Z1132⟩,⟨Z1886,(R Z5491 u124 124),Z1886,Z1886⟩,⟨Z2750,Z6788,Z2750,Z2750⟩⟩,⟨⟨Z402,Z4228,(R Z7434 u28 28),Z402⟩,⟨(R Z1252 u87 87),Z5002,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2080,Z5676,Z2080,Z2080⟩,⟨Z2890,(R (R (R Z6922 u16 16) u28 28) u80 80),Z2890,Z2890⟩⟩,⟨⟨(R u78 Z716 78),Z4472,Z7570,(R u78 Z716 78)⟩,⟨Z1496,Z5254,Z1496,Z1496⟩,⟨(R u45 Z2301 45),Z5797,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3372,(R (R Z7062 u16 16) u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3682,(R (R Z7302 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1036,(R Z4748 u124 124),(R Z7737 u28 28),Z1036⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5412 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2602 113),(R Z6594 u58 58),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z300,Z3875,(R (R Z7371 u16 16) u80 80),Z300⟩,⟨Z1151,(R Z4889 u106 106),Z1151,Z1151⟩,⟨Z1962,(R Z5535 u87 87),Z1962,Z1962⟩,⟨(R u63 Z2802 63),(R Z6819 u28 28),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4278,Z7462,(R (R Z509 u90 90) u106 106)⟩,⟨(R u26 Z1313 26),(R Z5023 u106 106),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5709 u102 102),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u43 Z3002 43),Z6942,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R Z772 u80 80),Z4518,(R Z7604 u64 64),(R Z772 u80 80)⟩,⟨(R u62 Z1523 62),(R Z5277 u102 102),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u109 Z2326 109),(R (R Z5840 u106 106) u124 124),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3460,Z7090,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z173,Z3719,(R (R (R Z7319 u16 16) u64 64) u80 80),Z173⟩,⟨Z1095,Z4789,Z7777,Z1095⟩,⟨(R u43 Z1789 43),Z5449,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2652,Z6724,Z2652,Z2652⟩⟩,⟨⟨(R Z349 u87 87),Z4010,(R (R Z7389 u16 16) u80 80),(R Z349 u87 87)⟩,⟨Z1201,Z4933,Z1201,Z1201⟩,⟨Z2035,(R Z5555 u87 87),Z2035,Z2035⟩,⟨Z2847,Z6853,Z2847,Z2847⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4334,Z7492,(R (R Z586 u16 16) u28 28)⟩,⟨Z1390,(R Z5194 u87 87),Z1390,Z1390⟩,⟨(R u43 Z2224 43),(R Z5735 u124 124),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 Z3150 109),Z6977,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z922,Z4564,(R (R Z7632 u58 58) u64 64),Z922⟩,⟨Z1575,(R Z5307 u124 124),Z1575,Z1575⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z6062 u28 28),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3510,Z7137,Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3528,Z7142,(R u1 Z8 1)⟩,⟨(R Z934 u90 90),Z4576,(R Z7648 u28 28),(R Z934 u90 90)⟩,⟨Z1580,Z5318,Z1580,Z1580⟩,⟨Z2482,(R (R Z6170 u16 16) u80 80),Z2482,Z2482⟩⟩,⟨⟨Z179,Z3739,(R (R Z7324 u16 16) u80 80),Z179⟩,⟨Z1100,(R Z4796 u124 124),Z7783,Z1100⟩,⟨(R u107 Z1827 107),(R Z5456 u102 102),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2667,Z6736,Z2667,Z2667⟩⟩,⟨⟨Z354,(R Z4028 u106 106),(R (R (R Z7394 u16 16) u64 64) u80 80),Z354⟩,⟨Z1207,(R Z4944 u102 102),Z1207,Z1207⟩,⟨Z2047,(R (R Z5562 u87 87) u102 102),Z2047,Z2047⟩,⟨Z2859,Z6858,Z2859,Z2859⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4344,Z7503,(R (R Z591 u16 16) u28 28)⟩,⟨Z1403,(R Z5202 u106 106),Z1403,Z1403⟩,⟨(R u107 Z2229 107),(R Z5744 u124 124),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),(R Z6997 u28 28),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3593,(R (R Z7177 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z995,(R Z4636 u102 102),(R Z7672 u64 64),Z995⟩,⟨Z1610,(R Z5355 u102 102),Z1610,Z1610⟩,⟨(R u113 Z2516 113),(R (R Z6272 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3800,(R (R Z7340 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1116,(R (R Z4818 u87 87) u102 102),Z7804,Z1116⟩,⟨Z1870,Z5476,Z1870,Z1870⟩,⟨(R u113 Z2713 113),(R (R Z6773 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z382,Z4104,Z7419,Z382⟩,⟨Z1241,(R Z4968 u87 87),Z1241,Z1241⟩,⟨Z2063,Z5659,Z2063,Z2063⟩,⟨Z2879,Z6888,Z2879,Z2879⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4392 u87 87) u102 102),(R Z7538 u64 64),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1464 u124 124),(R Z5225 u87 87),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u43 Z2246 43),(R Z5774 u106 106),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3317,(R Z7035 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3649,(R Z7288 u58 58),(R u65 Z69 65)⟩,⟨Z1024,(R Z4700 u124 124),(R Z7689 u28 28),Z1024⟩,⟨Z1658,(R Z5384 u106 106),Z1658,Z1658⟩,⟨(R u113 Z2553 113),Z6476,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z271 u14 14),Z3858,(R (R (R (R Z7360 u16 16) u28 28) u58 58) u80 80),(R Z271 u14 14)⟩,⟨Z1138,Z4863,Z7837,Z1138⟩,⟨(R u45 Z1892 45),(R Z5503 u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2773,Z6797,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z434 65),(R Z4244 u124 124),(R Z7447 u28 28),(R u65 Z434 65)⟩,⟨Z1273,Z5007,Z1273,Z1273⟩,⟨Z2085,(R (R Z5684 u102 102) u124 124),Z2085,Z2085⟩,⟨(R u113 Z2928 113),(R (R Z6927 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u78 Z721 78) u80 80),(R Z4484 u102 102),(R Z7577 u64 64),(R (R u78 Z721 78) u80 80)⟩,⟨Z1506,(R Z5262 u106 106),Z1506,Z1506⟩,⟨(R u109 Z2314 109),(R Z5808 u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3390,Z7068,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3689,(R (R Z7307 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1042,Z4773,(R (R Z7752 u28 28) u58 58),Z1042⟩,⟨Z1731,(R (R Z5423 u87 87) u102 102),Z1731,Z1731⟩,⟨(R u113 Z2614 113),(R Z6646 u58 58),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z321,Z3881,(R (R Z7377 u16 16) u80 80),Z321⟩,⟨Z1157,Z4921,Z1157,Z1157⟩,⟨Z1968,(R Z5542 u87 87),Z1968,Z1968⟩,⟨(R Z2834 u127 127),Z6825,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4292 u106 106),Z7469,(R u107 Z542 107)⟩,⟨(R (R (R u26 Z1331 26) u28 28) u58 58),(R Z5031 u102 102),(R (R (R u26 Z1331 26) u28 28) u58 58),(R (R (R u26 Z1331 26) u28 28) u58 58)⟩,⟨Z2177,(R Z5717 u102 102),Z2177,Z2177⟩,⟨(R u63 (R u43 Z3016 43) 63),(R Z6961 u28 28),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4532 u106 106),(R Z7617 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u62 (R u26 Z1532 26) 62),(R Z5282 u124 124),(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u45 Z2331 45),(R (R Z5857 u106 106) u124 124),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3467,Z7101,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3563,Z7153,(R u65 Z21 65)⟩,⟨Z960,Z4596,Z7654,Z960⟩,⟨Z1584,Z5322,Z1584,Z1584⟩,⟨(R Z2486 u80 80),(R (R Z6236 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z186,Z3760,(R (R Z7328 u16 16) u80 80),Z186⟩,⟨Z1104,Z4803,Z7787,Z1104⟩,⟨Z1838,Z5460,Z1838,Z1838⟩,⟨(R Z2676 u124 124),Z6743,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z360,Z4056,Z7398,Z360⟩,⟨Z1215,(R Z4952 u87 87),Z1215,Z1215⟩,⟨Z2051,(R Z5568 u87 87),Z2051,Z2051⟩,⟨Z2867,Z6865,Z2867,Z2867⟩⟩,⟨⟨Z607,Z4352,(R Z7520 u58 58),Z607⟩,⟨Z1409,(R Z5208 u87 87),Z1409,Z1409⟩,⟨(R u107 Z2234 107),(R Z5755 u106 106),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z7004,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,(R (R Z7182 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z1002,Z4656,(R Z7677 u64 64),Z1002⟩,⟨(R (R Z1623 u87 87) u127 127),Z5364,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u113 Z2521 113),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3816,(R (R Z7344 u16 16) u80 80),(R u65 Z231 65)⟩,⟨Z1124,(R Z4843 u106 106),(R Z7813 u58 58),Z1124⟩,⟨Z1879,(R (R Z5482 u102 102) u106 106),Z1879,Z1879⟩,⟨(R u113 Z2720 113),(R (R (R Z6777 u16 16) u58 58) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z389,(R Z4111 u124 124),(R Z7424 u28 28),Z389⟩,⟨Z1245,(R Z4975 u87 87),Z1245,Z1245⟩,⟨Z2067,Z5667,Z2067,Z2067⟩,⟨Z2883,Z6896,Z2883,Z2883⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4400 u87 87) u106 106),(R Z7551 u64 64),(R u109 Z660 109)⟩,⟨Z1468,(R (R Z5229 u87 87) u106 106),Z1468,Z1468⟩,⟨(R u43 Z2250 43),(R Z5783 u124 124),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3328,(R (R Z7054 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3656,(R (R Z7295 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z1029,(R Z4737 u87 87),(R Z7703 u58 58),Z1029⟩,⟨Z1666,(R Z5392 u102 102),Z1666,Z1666⟩,⟨(R u113 Z2557 113),(R Z6534 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z276,Z3862,(R (R Z7364 u16 16) u80 80),Z276⟩,⟨Z1143,(R Z4870 u106 106),(R Z7845 u64 64),Z1143⟩,⟨(R u109 Z1931 109),(R Z5525 u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2784 u102 102) u126 126),Z6806,(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨Z459,(R Z4260 u87 87),(R (R Z7451 u28 28) u58 58),Z459⟩,⟨Z1299,(R Z5013 u102 102),Z1299,Z1299⟩,⟨Z2095,(R Z5693 u106 106),Z2095,Z2095⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z6931 u16 16) u64 64) u80 80),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4494,Z7597,(R (R Z746 u16 16) u47 47)⟩,⟨Z1514,Z5268,Z1514,Z1514⟩,⟨(R u109 Z2319 109),(R (R Z5823 u102 102) u106 106),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3395,Z7073,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z158,Z3708,(R (R Z7311 u16 16) u80 80),Z158⟩,⟨Z1076,(R Z4778 u106 106),(R (R Z7762 u28 28) u64 64),Z1076⟩,⟨Z1755,(R Z5427 u87 87),Z1755,Z1755⟩,⟨Z2628,(R Z6694 u58 58),Z2628,Z2628⟩⟩,⟨⟨Z331,Z3885,(R (R (R Z7382 u16 16) u64 64) u80 80),Z331⟩,⟨Z1161,Z4926,Z1161,Z1161⟩,⟨(R Z2017 u47 47),(R Z5546 u87 87),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R (R Z2838 u87 87) u127 127),(R Z6843 u28 28),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4316 u87 87),Z7479,(R u107 Z551 107)⟩,⟨(R Z1381 u28 28),(R Z5042 u106 106),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2213 43),Z5721,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3045 107),Z6967,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4541 u124 124),(R Z7622 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u78 Z1548 78),(R (R Z5289 u102 102) u124 124),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z5976,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3495,(R Z7108 u28 28),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3570,Z7160,(R u65 Z25 65)⟩,⟨(R Z984 u87 87),Z4608,(R Z7658 u58 58),(R Z984 u87 87)⟩,⟨(R u63 Z1588 63),(R Z5329 u87 87),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u113 Z2508 113),(R (R Z6248 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z190,Z3764,(R (R Z7332 u16 16) u80 80),Z190⟩,⟨Z1108,(R Z4807 u106 106),Z7791,Z1108⟩,⟨Z1850,Z5466,Z1850,Z1850⟩,⟨(R Z2680 u124 124),(R (R Z6765 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z369,Z4078,Z7405,Z369⟩,⟨Z1221,Z4957,Z1221,Z1221⟩,⟨Z2055,(R (R (R Z5574 u87 87) u106 106) u124 124),Z2055,Z2055⟩,⟨Z2871,Z6870,Z2871,Z2871⟩⟩,⟨⟨(R Z614 u80 80),(R Z4360 u124 124),(R Z7526 u28 28),(R Z614 u80 80)⟩,⟨Z1444,Z5213,Z1444,Z1444⟩,⟨(R u107 Z2238 107),(R (R Z5762 u102 102) u106 106),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),Z7018,(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3618,(R (R (R Z7187 u16 16) u64 64) u80 80),(R u1 Z45 1)⟩,⟨Z1016,(R Z4675 u106 106),(R Z7681 u64 64),Z1016⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z5370 u124 124),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2526 49),Z6330,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3826,(R (R (R Z7352 u16 16) u64 64) u80 80),(R u65 Z239 65)⟩,⟨Z1128,Z4850,(R Z7821 u58 58),Z1128⟩,⟨Z1883,(R Z5488 u106 106),Z1883,Z1883⟩,⟨Z2734,Z6781,Z2734,Z2734⟩⟩,⟨⟨Z398,Z4216,Z7430,Z398⟩,⟨(R Z1249 u87 87),Z4997,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2073,Z5673,Z2073,Z2073⟩,⟨Z2887,(R (R Z6918 u16 16) u80 80),Z2887,Z2887⟩⟩,⟨⟨(R u78 Z705 78),(R (R Z4410 u87 87) u124 124),(R (R Z7566 u58 58) u64 64),(R u78 Z705 78)⟩,⟨(R Z1489 u61 61),Z5247,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u107 Z2275 107),(R Z5792 u102 102),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3353,(R (R Z7059 u16 16) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3675,(R (R Z7299 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1033,Z4744,(R (R Z7732 u58 58) u64 64),Z1033⟩,⟨(R Z1675 u80 80),(R Z5404 u106 106),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u49 Z2579 49),(R (R Z6561 u28 28) u58 58),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u78 Z287 78),Z3868,(R (R (R Z7368 u16 16) u58 58) u80 80),(R u78 Z287 78)⟩,⟨Z1147,(R (R Z4880 u102 102) u124 124),(R Z7850 u64 64),Z1147⟩,⟨Z1955,(R (R Z5529 u87 87) u124 124),Z1955,Z1955⟩,⟨(R u63 Z2795 63),Z6813,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u26 Z479 26),Z4274,Z7458,(R u26 Z479 26)⟩,⟨(R Z1305 u90 90),(R Z5018 u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R Z2099 u102 102),(R Z5699 u124 124),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨(R (R (R Z2997 u90 90) u106 106) u126 126),Z6937,(R (R (R Z2997 u90 90) u106 106) u126 126),(R (R (R Z2997 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R Z750 u47 47),(R Z4504 u124 124),Z7601,(R Z750 u47 47)⟩,⟨Z1518,Z5272,Z1518,Z1518⟩,⟨(R u109 Z2323 109),(R (R Z5829 u102 102) u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3434,Z7078,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z164,Z3715,(R (R Z7316 u16 16) u80 80),Z164⟩,⟨(R Z1091 u87 87),Z4784,(R Z7774 u58 58),(R Z1091 u87 87)⟩,⟨(R Z1781 u106 106),Z5445,(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨Z2648,(R (R Z6715 u16 16) u80 80),Z2648,Z2648⟩⟩,⟨⟨Z344,Z3992,(R (R (R Z7386 u16 16) u58 58) u80 80),Z344⟩,⟨Z1166,Z4930,Z1166,Z1166⟩,⟨(R Z2022 u47 47),(R Z5552 u87 87),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2843,Z6850,Z2843,Z2843⟩⟩,⟨⟨(R u107 Z558 107),Z4328,(R Z7485 u64 64),(R u107 Z558 107)⟩,⟨(R Z1385 u28 28),(R Z5048 u124 124),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2218 43),(R Z5728 u102 102),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R (R (R Z3075 u28 28) u58 58) u64 64),(R Z6972 u28 28),(R (R (R Z3075 u28 28) u58 58) u64 64),(R (R (R Z3075 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z894 26),Z4556,(R Z7628 u58 58),(R u26 Z894 26)⟩,⟨Z1572,(R Z5299 u106 106),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6010,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3501,(R Z7131 u28 28),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3578,(R Z7168 u58 58),(R u65 Z29 65)⟩,⟨Z989,(R (R Z4626 u102 102) u106 106),(R Z7666 u64 64),Z989⟩,⟨(R u63 Z1592 63),(R (R Z5334 u87 87) u106 106),(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u113 Z2512 113),(R (R Z6258 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3774,(R (R Z7336 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1112,(R Z4814 u87 87),(R (R Z7796 u58 58) u64 64),Z1112⟩,⟨Z1859,(R Z5470 u124 124),Z1859,Z1859⟩,⟨(R u49 Z2688 49),(R (R (R Z6769 u16 16) u28 28) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4092 u102 102),(R Z7413 u28 28),(R Z377 u16 16)⟩,⟨Z1226,Z4961,Z1226,Z1226⟩,⟨Z2059,Z5654,Z2059,Z2059⟩,⟨Z2875,(R Z6879 u58 58),Z2875,Z2875⟩⟩,⟨⟨Z618,(R Z4380 u87 87),Z7532,Z618⟩,⟨(R Z1460 u90 90),Z5217,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨Z2242,(R Z5768 u106 106),Z2242,Z2242⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),Z7027,(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,(R Z7253 u28 28),(R u65 Z65 65)⟩,⟨Z1020,(R (R Z4682 u106 106) u124 124),(R Z7685 u58 58),Z1020⟩,⟨Z1652,(R Z5376 u106 106),Z1652,Z1652⟩,⟨(R u113 Z2549 113),(R Z6348 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z263,Z3830,(R (R (R Z7356 u16 16) u28 28) u80 80),Z263⟩,⟨Z1133,Z4859,(R Z7831 u64 64),Z1133⟩,⟨Z1887,(R Z5494 u106 106),Z1887,Z1887⟩,⟨(R u62 Z2751 62),Z6789,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4232 u106 106),Z7435,(R Z403 u80 80)⟩,⟨Z1253,Z5003,Z1253,Z1253⟩,⟨Z2081,(R Z5677 u124 124),Z2081,Z2081⟩,⟨Z2891,(R (R Z6923 u16 16) u80 80),Z2891,Z2891⟩⟩,⟨⟨(R u78 Z717 78),Z4476,Z7572,(R u78 Z717 78)⟩,⟨Z1497,(R Z5255 u124 124),Z1497,Z1497⟩,⟨(R u45 Z2308 45),(R Z5799 u124 124),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3375,(R (R Z7064 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3683,(R (R Z7303 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1037,Z4768,(R (R Z7739 u28 28) u58 58),Z1037⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5419 u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2603 113),(R Z6598 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z308,Z3876,(R (R Z7372 u16 16) u80 80),Z308⟩,⟨Z1152,(R Z4890 u106 106),Z1152,Z1152⟩,⟨Z1964,(R (R Z5536 u87 87) u106 106),Z1964,Z1964⟩,⟨(R u63 Z2807 63),Z6820,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z512,Z4280,Z7465,Z512⟩,⟨(R u26 Z1315 26),Z5024,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5710,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u63 (R u43 Z3005 43) 63),Z6943,(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨(R Z773 u80 80),Z4520,Z7608,(R Z773 u80 80)⟩,⟨(R u26 Z1524 26),Z5278,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 Z2327 109),(R Z5844 u124 124),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3462,(R Z7093 u58 58),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z174,Z3721,(R (R Z7320 u16 16) u80 80),Z174⟩,⟨Z1096,Z4790,Z7779,Z1096⟩,⟨Z1807,Z5450,Z1807,Z1807⟩,⟨Z2660,Z6727,Z2660,Z2660⟩⟩,⟨⟨(R Z350 u87 87),Z4012,(R (R (R Z7390 u16 16) u58 58) u80 80),(R Z350 u87 87)⟩,⟨Z1203,(R Z4934 u124 124),Z1203,Z1203⟩,⟨Z2038,(R (R Z5556 u87 87) u124 124),Z2038,Z2038⟩,⟨Z2850,(R Z6854 u58 58),Z2850,Z2850⟩⟩,⟨⟨(R Z587 u16 16),Z4336,Z7493,(R Z587 u16 16)⟩,⟨Z1391,Z5196,Z1391,Z1391⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z5738 u106 106),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u109 Z3151 109),Z6978,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z930 u90 90),(R Z4566 u106 106),(R Z7643 u28 28),(R Z930 u90 90)⟩,⟨(R u63 Z1576 63),(R Z5313 u87 87),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z6094 u58 58),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3517,Z7138,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3545,(R Z7144 u64 64),(R u1 Z18 1)⟩,⟨Z941,(R Z4578 u124 124),(R (R Z7650 u28 28) u58 58),Z941⟩,⟨(R u63 Z1581 63),(R Z5319 u102 102),(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R Z2483 u80 80),(R (R Z6172 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z182,Z3756,(R (R Z7325 u16 16) u80 80),Z182⟩,⟨Z1101,(R Z4799 u87 87),Z7784,Z1101⟩,⟨(R u107 Z1828 107),Z5457,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2670,(R Z6738 u28 28),Z2670,Z2670⟩⟩,⟨⟨Z356,Z4032,(R (R (R Z7395 u16 16) u58 58) u80 80),Z356⟩,⟨Z1209,(R Z4946 u106 106),Z1209,Z1209⟩,⟨Z2048,(R (R (R Z5563 u87 87) u102 102) u124 124),Z2048,Z2048⟩,⟨(R Z2861 u64 64),(R Z6861 u58 58),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z594,(R Z4346 u106 106),Z7507,Z594⟩,⟨Z1404,Z5203,Z1404,Z1404⟩,⟨(R u107 Z2230 107),(R Z5747 u124 124),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z6999 u28 28) u58 58),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3595,(R (R (R Z7178 u16 16) u28 28) u80 80),Z35⟩,⟨Z996,(R (R Z4640 u102 102) u124 124),Z7673,Z996⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z5357 u106 106),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u113 Z2517 113),(R (R Z6278 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3810,(R (R (R Z7341 u16 16) u58 58) u80 80),(R u65 Z225 65)⟩,⟨Z1121,(R (R Z4820 u87 87) u106 106),(R Z7807 u64 64),Z1121⟩,⟨Z1875,Z5477,Z1875,Z1875⟩,⟨(R u113 Z2714 113),(R (R Z6774 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z383,Z4108,Z7420,Z383⟩,⟨Z1242,(R Z4969 u87 87),Z1242,Z1242⟩,⟨Z2064,(R Z5660 u124 124),Z2064,Z2064⟩,⟨Z2880,(R Z6891 u28 28),Z2880,Z2880⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4394 u87 87),Z7541,(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z5226 u87 87),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u43 Z2247 43),(R Z5775 u106 106),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3319,(R (R Z7036 u58 58) u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3652,(R (R Z7292 u58 58) u64 64),(R u65 Z70 65)⟩,⟨Z1026,(R Z4712 u124 124),(R Z7693 u28 28),Z1026⟩,⟨Z1660,(R Z5387 u124 124),Z1660,Z1660⟩,⟨(R u113 Z2554 113),(R Z6486 u58 58),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3859,(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),(R Z272 u14 14)⟩,⟨Z1139,Z4864,(R (R Z7842 u58 58) u64 64),Z1139⟩,⟨(R u45 Z1898 45),(R Z5521 u87 87),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R (R Z2781 u102 102) u126 126),Z6801,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z437 65),Z4254,(R Z7448 u28 28),(R u65 Z437 65)⟩,⟨Z1292,Z5008,Z1292,Z1292⟩,⟨Z2092,(R Z5687 u106 106),Z2092,Z2092⟩,⟨(R u113 Z2934 113),(R (R Z6928 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z722 78),Z4488,Z7584,(R u78 Z722 78)⟩,⟨Z1507,Z5263,Z1507,Z1507⟩,⟨(R u109 Z2315 109),(R Z5811 u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3392,Z7069,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z139,Z3691,(R (R Z7308 u16 16) u80 80),Z139⟩,⟨Z1045,Z4774,(R Z7759 u28 28),Z1045⟩,⟨Z1742,(R Z5424 u87 87),Z1742,Z1742⟩,⟨(R u113 Z2616 113),(R Z6650 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z323,Z3882,(R (R Z7378 u16 16) u80 80),Z323⟩,⟨Z1158,Z4922,Z1158,Z1158⟩,⟨Z1969,(R (R Z5543 u87 87) u102 102),Z1969,Z1969⟩,⟨(R (R Z2835 u87 87) u127 127),(R Z6827 u58 58),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R u107 Z545 107),Z4296,Z7474,(R u107 Z545 107)⟩,⟨(R (R (R u26 Z1333 26) u28 28) u58 58),(R Z5032 u102 102),(R (R (R u26 Z1333 26) u28 28) u58 58),(R (R (R u26 Z1333 26) u28 28) u58 58)⟩,⟨(R Z2178 u58 58),Z5718,(R Z2178 u58 58),(R Z2178 u58 58)⟩,⟨(R u63 (R u43 Z3018 43) 63),Z6962,(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4534,Z7618,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u62 Z1534 62),(R (R Z5286 u102 102) u106 106),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z5863 u124 124),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3488,Z7102,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3564,(R Z7156 u58 58),(R u65 Z22 65)⟩,⟨Z971,(R Z4598 u106 106),Z7655,Z971⟩,⟨(R u63 Z1585 63),Z5323,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u49 Z2505 49),(R (R Z6242 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z187,Z3761,(R (R Z7329 u16 16) u80 80),Z187⟩,⟨Z1105,Z4804,Z7788,Z1105⟩,⟨Z1841,(R Z5461 u124 124),Z1841,Z1841⟩,⟨Z2677,(R Z6746 u58 58),Z2677,Z2677⟩⟩,⟨⟨Z363,Z4062,Z7399,Z363⟩,⟨Z1217,Z4954,Z1217,Z1217⟩,⟨Z2052,(R (R Z5569 u87 87) u124 124),Z2052,Z2052⟩,⟨Z2868,(R Z6867 u58 58),Z2868,Z2868⟩⟩,⟨⟨Z611,Z4354,(R Z7521 u64 64),Z611⟩,⟨Z1410,Z5210,Z1410,Z1410⟩,⟨(R u107 Z2235 107),Z5756,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z7005,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,(R (R Z7184 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z1005,(R Z4664 u124 124),Z7678,Z1005⟩,⟨Z1625,(R Z5365 u102 102),Z1625,Z1625⟩,⟨Z2522,Z6296,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z232 65),Z3817,(R (R Z7345 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1125,Z4844,(R Z7815 u58 58),Z1125⟩,⟨Z1880,(R Z5483 u102 102),Z1880,Z1880⟩,⟨(R u113 Z2725 113),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z391,(R Z4112 u124 124),Z7425,Z391⟩,⟨Z1246,(R (R Z4976 u87 87) u124 124),Z1246,Z1246⟩,⟨Z2068,Z5668,Z2068,Z2068⟩,⟨Z2884,Z6897,Z2884,Z2884⟩⟩,⟨⟨(R u109 Z663 109),(R Z4402 u87 87),Z7552,(R u109 Z663 109)⟩,⟨Z1471,(R Z5230 u87 87),Z1471,Z1471⟩,⟨(R u43 Z2251 43),(R Z5789 u102 102),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3337,(R (R Z7055 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3671,(R (R Z7296 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z1030,Z4740,(R Z7704 u64 64),Z1030⟩,⟨Z1669,(R Z5393 u102 102),Z1669,Z1669⟩,⟨(R u113 Z2558 113),(R Z6542 u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3863,(R (R Z7365 u16 16) u80 80),(R u78 Z281 78)⟩,⟨Z1144,(R Z4873 u124 124),(R Z7846 u58 58),Z1144⟩,⟨(R Z1939 u102 102),(R (R Z5526 u87 87) u106 106),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R (R Z2785 u102 102) u126 126),Z6809,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z463,Z4266,Z7455,Z463⟩,⟨(R Z1301 u90 90),Z5014,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R Z2096 u102 102),(R Z5694 u106 106),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z6933,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4496,Z7598,(R (R Z747 u16 16) u47 47)⟩,⟨Z1515,(R Z5269 u102 102),Z1515,Z1515⟩,⟨(R u109 Z2320 109),(R (R Z5824 u102 102) u106 106),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3399,Z7074,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z159,Z3710,(R (R Z7313 u16 16) u80 80),Z159⟩,⟨Z1077,Z4779,(R (R Z7764 u28 28) u58 58),Z1077⟩,⟨(R (R Z1778 u102 102) u106 106),(R (R Z5428 u87 87) u124 124),(R (R Z1778 u102 102) u106 106),(R (R Z1778 u102 102) u106 106)⟩,⟨Z2645,(R Z6698 u64 64),Z2645,Z2645⟩⟩,⟨⟨Z333,Z3886,(R (R Z7383 u16 16) u80 80),Z333⟩,⟨Z1162,Z4927,Z1162,Z1162⟩,⟨(R Z2018 u47 47),(R Z5547 u87 87),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z6845 u28 28),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u107 Z554 107),Z4322,Z7480,(R u107 Z554 107)⟩,⟨(R Z1382 u28 28),(R Z5043 u106 106),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2214 43),(R Z5722 u124 124),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6968,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4543 u124 124),Z7623,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u78 Z1553 78),(R Z5292 u106 106),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5984,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3496,Z7109,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,Z7163,(R u65 Z26 65)⟩,⟨(R Z985 u87 87),(R Z4610 u124 124),(R Z7659 u64 64),(R Z985 u87 87)⟩,⟨Z1589,(R Z5330 u87 87),Z1589,Z1589⟩,⟨(R u113 Z2509 113),(R (R Z6252 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z191,Z3765,(R (R (R Z7333 u16 16) u28 28) u80 80),Z191⟩,⟨Z1109,Z4808,(R Z7792 u58 58),Z1109⟩,⟨Z1853,(R Z5467 u106 106),Z1853,Z1853⟩,⟨Z2681,(R (R Z6766 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z372,Z4080,Z7406,Z372⟩,⟨Z1222,(R Z4958 u102 102),Z1222,Z1222⟩,⟨Z2056,(R Z5577 u87 87),Z2056,Z2056⟩,⟨Z2872,(R Z6873 u64 64),Z2872,Z2872⟩⟩,⟨⟨Z615,(R Z4374 u87 87),(R (R Z7529 u28 28) u58 58),Z615⟩,⟨Z1445,(R Z5214 u102 102),Z1445,Z1445⟩,⟨(R u107 Z2239 107),(R Z5763 u102 102),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3310,Z7022,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,(R Z7200 u58 58),(R u65 Z62 65)⟩,⟨Z1017,(R Z4676 u106 106),Z7682,Z1017⟩,⟨(R (R Z1649 u16 16) u64 64),Z5373,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2528 49),Z6332,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z244,Z3827,(R (R (R Z7353 u16 16) u28 28) u80 80),Z244⟩,⟨Z1129,(R Z4853 u106 106),(R Z7822 u64 64),Z1129⟩,⟨Z1884,Z5489,Z1884,Z1884⟩,⟨(R u62 Z2748 62),Z6784,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R Z400 u80 80),Z4220,(R Z7432 u58 58),(R Z400 u80 80)⟩,⟨(R Z1250 u87 87),Z4998,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2074,(R Z5674 u106 106),Z2074,Z2074⟩,⟨Z2888,(R (R Z6919 u16 16) u80 80),Z2888,Z2888⟩⟩,⟨⟨(R u78 Z714 78),(R (R Z4412 u87 87) u124 124),(R Z7568 u28 28),(R u78 Z714 78)⟩,⟨Z1493,(R Z5252 u106 106),Z1493,Z1493⟩,⟨(R u107 Z2277 107),(R (R Z5793 u102 102) u124 124),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3357,(R (R Z7060 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3677,(R (R Z7300 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1034,(R Z4745 u106 106),(R Z7733 u28 28),Z1034⟩,⟨(R Z1676 u80 80),(R (R Z5405 u106 106) u124 124),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u49 Z2588 49),(R (R Z6562 u28 28) u58 58),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u78 Z290 78),Z3873,(R (R (R Z7369 u16 16) u64 64) u80 80),(R u78 Z290 78)⟩,⟨Z1149,(R Z4883 u106 106),(R (R Z7851 u58 58) u64 64),Z1149⟩,⟨Z1956,(R Z5532 u87 87),Z1956,Z1956⟩,⟨(R u63 Z2796 63),Z6814,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u78 Z486 78),Z4275,(R Z7459 u58 58),(R u78 Z486 78)⟩,⟨Z1306,(R Z5021 u102 102),Z1306,Z1306⟩,⟨(R Z2101 u102 102),(R Z5702 u124 124),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨(R (R (R (R Z2998 u90 90) u106 106) u124 124) u126 126),Z6940,(R (R (R (R Z2998 u90 90) u106 106) u124 124) u126 126),(R (R (R (R Z2998 u90 90) u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z764,Z4514,Z7602,Z764⟩,⟨Z1519,Z5273,Z1519,Z1519⟩,⟨(R u109 Z2324 109),(R (R Z5832 u102 102) u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3437,Z7079,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z165,Z3716,(R (R Z7317 u16 16) u80 80),Z165⟩,⟨Z1093,(R Z4785 u87 87),(R Z7775 u64 64),Z1093⟩,⟨(R (R Z1782 u102 102) u106 106),(R Z5446 u102 102),(R (R Z1782 u102 102) u106 106),(R (R Z1782 u102 102) u106 106)⟩,⟨Z2650,Z6719,Z2650,Z2650⟩⟩,⟨⟨(R Z347 u87 87),(R Z3996 u87 87),(R (R (R Z7387 u16 16) u64 64) u80 80),(R Z347 u87 87)⟩,⟨Z1167,(R Z4931 u106 106),Z1167,Z1167⟩,⟨Z2026,(R (R Z5553 u87 87) u106 106),Z2026,Z2026⟩,⟨Z2844,Z6851,Z2844,Z2844⟩⟩,⟨⟨Z565,Z4330,(R (R Z7488 u58 58) u64 64),Z565⟩,⟨Z1387,(R Z5051 u124 124),Z1387,Z1387⟩,⟨(R u43 Z2222 43),(R (R Z5729 u102 102) u124 124),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z3077 u28 28) u64 64),Z6973,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z906,(R Z4558 u102 102),(R Z7629 u64 64),Z906⟩,⟨Z1573,(R (R Z5300 u106 106) u124 124),Z1573,Z1573⟩,⟨Z2435,Z6012,Z2435,Z2435⟩,⟨Z3505,(R Z7134 u28 28),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3579,(R (R Z7173 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z990,(R (R Z4628 u102 102) u106 106),Z7667,Z990⟩,⟨Z1599,(R Z5335 u87 87),Z1599,Z1599⟩,⟨(R u113 Z2513 113),(R (R Z6260 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3793,(R (R Z7337 u16 16) u80 80),(R u1 Z200 1)⟩,⟨Z1113,(R Z4815 u87 87),Z7797,Z1113⟩,⟨Z1862,(R Z5473 u102 102),Z1862,Z1862⟩,⟨(R u49 Z2694 49),(R (R Z6770 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z378 u16 16),Z4096,Z7414,(R Z378 u16 16)⟩,⟨Z1238,Z4962,Z1238,Z1238⟩,⟨Z2060,(R Z5655 u102 102),Z2060,Z2060⟩,⟨Z2876,(R (R Z6883 u58 58) u64 64),Z2876,Z2876⟩⟩,⟨⟨(R u45 Z634 45),(R Z4384 u87 87),Z7533,(R u45 Z634 45)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5218,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u43 Z2243 43),Z5769,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z3314 u126 126) u127 127),Z7028,(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,(R (R Z7255 u28 28) u58 58),(R u65 Z66 65)⟩,⟨Z1021,(R (R Z4684 u106 106) u124 124),(R Z7686 u64 64),Z1021⟩,⟨Z1653,Z5377,Z1653,Z1653⟩,⟨(R u113 Z2550 113),Z6356,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3831,(R (R (R Z7357 u16 16) u28 28) u80 80),(R Z268 u14 14)⟩,⟨Z1134,(R Z4860 u102 102),(R (R Z7832 u58 58) u64 64),Z1134⟩,⟨Z1888,(R Z5495 u106 106),Z1888,Z1888⟩,⟨(R u62 Z2754 62),Z6790,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z404 u80 80),Z4234,(R Z7442 u58 58),(R Z404 u80 80)⟩,⟨Z1254,(R Z5004 u102 102),Z1254,Z1254⟩,⟨Z2082,(R (R Z5681 u102 102) u106 106),Z2082,Z2082⟩,⟨Z2892,(R (R Z6924 u16 16) u80 80),Z2892,Z2892⟩⟩,⟨⟨(R (R u78 Z718 78) u80 80),Z4478,Z7573,(R (R u78 Z718 78) u80 80)⟩,⟨Z1500,Z5258,Z1500,Z1500⟩,⟨(R u45 Z2310 45),(R Z5802 u106 106),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3378,(R (R Z7065 u16 16) u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3684,(R (R Z7304 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1038,Z4769,(R (R Z7740 u28 28) u64 64),Z1038⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5420 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2604 113),(R Z6600 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z309,Z3878,(R (R Z7373 u16 16) u80 80),Z309⟩,⟨Z1153,(R (R Z4891 u106 106) u124 124),Z1153,Z1153⟩,⟨Z1965,(R Z5537 u87 87),Z1965,Z1965⟩,⟨Z2810,Z6822,Z2810,Z2810⟩⟩,⟨⟨(R u43 Z519 43),(R Z4284 u102 102),(R Z7466 u58 58),(R u43 Z519 43)⟩,⟨(R u26 Z1324 26),(R Z5026 u124 124),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5711 u106 106),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u43 Z3009 43),(R Z6945 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4524 u102 102),(R Z7610 u58 58),(R Z774 u80 80)⟩,⟨(R u62 (R u26 Z1526 26) 62),(R Z5279 u106 106),(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u109 Z2328 109),(R Z5847 u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3463,Z7095,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z175,Z3722,(R (R Z7321 u16 16) u80 80),Z175⟩,⟨Z1097,(R Z4791 u102 102),(R Z7780 u58 58),Z1097⟩,⟨(R u107 Z1815 107),(R Z5451 u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2661,(R (R Z6732 u16 16) u80 80),Z2661,Z2661⟩⟩,⟨⟨(R Z351 u87 87),Z4016,(R (R (R Z7391 u16 16) u64 64) u80 80),(R Z351 u87 87)⟩,⟨Z1204,Z4937,Z1204,Z1204⟩,⟨Z2043,(R (R Z5559 u87 87) u102 102),Z2043,Z2043⟩,⟨Z2852,(R Z6855 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4338 u102 102),Z7496,(R (R Z588 u16 16) u28 28)⟩,⟨Z1393,Z5197,Z1393,Z1393⟩,⟨(R u107 Z2226 107),(R Z5739 u106 106),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z3153 u126 126) u127 127),(R Z6981 u64 64),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨(R Z931 u90 90),(R Z4568 u106 106),(R Z7644 u28 28),(R Z931 u90 90)⟩,⟨Z1577,Z5315,Z1577,Z1577⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z6098 u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3521,Z7139,Z3521,Z3521⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34425 ok34425)
