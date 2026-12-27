import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s29071 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490125) (lf 57349) (lf 57349)) (node (lf 352291) (lf 105561572507676) (lf 352291) (lf 352291)) (node (lf 35738356211759) (lf 103363220307976) (lf 35738356211759) (lf 35738356211759)) (lf 7047258181)) (node (node (lf 84122371432581) (lf 878294296514854936) (lf 84122371432581) (lf 84122371432581)) (node (lf 1400875) (lf 927833890671411240) (lf 1400875) (lf 1400875)) (node (lf 12101532535098123517960) (lf 1071944681774759950) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 1941613)) (node (node (lf 113811198828687) (lf 107214598553654) (lf 113811198828687) (lf 113811198828687)) (node (lf 1071952929991475342) (lf 1116992771602710582) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 113263389507728) (lf 103364830920760) (lf 113263389507728) (lf 113263389507728)) (lf 2039929)) (node (node (lf 12282224791) (lf 927820694518611984) (lf 12282224791) (lf 12282224791)) (node (lf 100617327796375) (lf 122607493185586) (lf 100617327796375) (lf 100617327796375)) (node (lf 1007709) (lf 129754318340146) (lf 1007709) (lf 1007709)) (lf 3473693))) (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (node (lf 125906229469349) (lf 756691605259616286) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819292319) (lf 7010402336126691033100) (lf 12819292319) (lf 12819292319)) (lf 16443547813)) (node (node (lf 5033517067) (lf 116559171977244) (lf 5033517067) (lf 5033517067)) (node (lf 59926403964965) (lf 918828888426643500) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772278987) (lf 6567779561946705330196) (lf 15772278987) (lf 15772278987)) (lf 13503584176538181550126)) (node (node (lf 9731956877) (lf 113260637192270) (lf 9731956877) (lf 9731956877)) (node (lf 8929043885775664726162) (lf 954873078608461896) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134705007206549) (lf 103365099356196) (lf 134705007206549) (lf 134705007206549)) (lf 1007677)) (node (node (lf 119307817394325) (lf 756688308737998872) (lf 119307817394325) (lf 119307817394325)) (node (lf 66524279136297) (lf 14966669354) (lf 66524279136297) (lf 66524279136297)) (node (lf 2056403) (lf 129755123646526) (lf 2056403) (lf 2056403)) (lf 3211559))) (node (node (node (lf 13221568645) (lf 3178861) (lf 13221568645) (lf 13221568645)) (node (lf 100616656707719) (lf 918821193858514974) (lf 100616656707719) (lf 100616656707719)) (node (lf 565315) (lf 738667308461096972) (lf 565315) (lf 565315)) (lf 13282196222757368004680)) (node (node (lf 80999653353768227677749252) (lf 107213658783784) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304812884133) (lf 927837189206294574) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906480325) (lf 134150351650836) (lf 15906480325) (lf 15906480325)) (lf 16846332147)) (node (node (lf 29139004497941) (lf 918813493921284112) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325255864357) (lf 116556689047636) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827033) (lf 9002857874867945439268) (lf 1827033) (lf 1827033)) (lf 991297)) (node (node (lf 1269907) (lf 864774699795087384) (lf 1269907) (lf 1269907)) (node (lf 12685041835) (lf 1004406082942500914) (lf 12685041835) (lf 12685041835)) (node (lf 14832795852) (lf 8781505966376422457404) (lf 14832795852) (lf 14832795852)) (lf 3522869))) (node (node (node (lf 10134610055) (lf 3441021) (lf 10134610055) (lf 10134610055)) (node (lf 57728185999399) (lf 810740300359565352) (lf 57728185999399) (lf 57728185999399)) (node (lf 7822338331541218279556) (lf 127552744914956) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 136904835670185)) (node (node (lf 43433863553039) (lf 918841538044854318) (lf 43433863553039) (lf 43433863553039)) (node (lf 61026049777679) (lf 927840485727911988) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644899552838074382) (lf 11141382182) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 136905641205941)) (node (node (lf 7822230218758660702340) (lf 7600833256674315042832) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702859460757) (lf 122606285078542) (lf 134702859460757) (lf 134702859460757)) (node (lf 5973385289) (lf 8781496947082539794470) (lf 5973385289) (lf 5973385289)) (lf 3293455)) (node (node (lf 8191075032088930599054) (lf 864783491727163420) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1126004372394033306) (lf 87970057486344) (lf 1126004372394033306) (lf 1126004372394033306)) (lf 1990885) (lf 3473729)))) (node (node (node (node (lf 1138821) (lf 3440975) (lf 1138821) (lf 1138821)) (node (lf 1400995) (lf 1117004865827602460) (lf 1400995) (lf 1400995)) (node (lf 34638307647519) (lf 130851011411976) (lf 34638307647519) (lf 34638307647519)) (lf 7315693605)) (node (node (lf 110511187435657) (lf 918841536568459288) (lf 110511187435657) (lf 110511187435657)) (node (lf 10994736874783047434250) (lf 1116985075021316136) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15638012101) (lf 103363622961166) (lf 15638012101) (lf 15638012101)) (lf 15906726093)) (node (node (lf 7600842271574581174410) (lf 105564055797824) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 63225610002451) (lf 918839883542921280) (lf 63225610002451) (lf 63225610002451)) (node (lf 1728707) (lf 134151156957240) (lf 1728707) (lf 1728707)) (lf 8121032761)) (node (node (lf 31337759301653) (lf 79173293703184) (lf 31337759301653) (lf 31337759301653)) (node (lf 1107989974220161190) (lf 14161313828) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 679963) (lf 13153894456) (lf 679963) (lf 679963)) (lf 3408159))) (node (node (node (lf 1409359877) (lf 3408225) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113757855906) (lf 774706003769131038) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1581121) (lf 6567707499954620760076) (lf 1581121) (lf 1581121)) (lf 7047274535)) (node (node (lf 13624254603) (lf 10939777052) (lf 13624254603) (lf 13624254603)) (node (lf 33538124849165) (lf 954857687458938924) (lf 33538124849165) (lf 33538124849165)) (node (lf 1679437) (lf 8707601874500905631764) (lf 1679437) (lf 1679437)) (lf 16040911023)) (node (node (lf 88520417976457) (lf 116561319559252) (lf 88520417976457) (lf 88520417976457)) (node (lf 31339638579221) (lf 1117002667207360584) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002018649834406036) (lf 129753378816036) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 761917)) (node (node (lf 7969714099905612644488) (lf 7379481339386699038744) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 31339638497305) (lf 14161510460) (lf 31339638497305) (lf 31339638497305)) (node (lf 9224371956932425629850) (lf 129757942218856) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3424553))) (node (node (node (lf 11074183301) (lf 3285391) (lf 11074183301) (lf 11074183301)) (node (lf 127005338427527) (lf 954849990877544478) (lf 127005338427527) (lf 127005338427527)) (node (lf 1663171) (lf 9002749775282748817420) (lf 1663171) (lf 1663171)) (lf 13282196222757367775272)) (node (node (lf 95117487743109) (lf 878301994438541356) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062952877763674276) (lf 95665968119854) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15906480269) (lf 9002812830075578630164) (lf 15906480269) (lf 15906480269)) (lf 16846315699)) (node (node (lf 83418980840614172431630340) (lf 6346391609265000529936) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64325524299797) (lf 950337595827666952) (lf 64325524299797) (lf 64325524299797)) (node (lf 1728711) (lf 103365233573926) (lf 1728711) (lf 1728711)) (lf 3187075)) (node (node (lf 10478164980977407000588) (lf 927825092565123096) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16845873323) (lf 1004410481660166204) (lf 16845873323) (lf 16845873323)) (lf 1040479) (lf 3522871))) (node (node (node (lf 13356032135) (lf 3383707) (lf 13356032135) (lf 13356032135)) (node (lf 57727112224777) (lf 7379562412976084877352) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630279) (lf 801717703244398604) (lf 1630279) (lf 1630279)) (lf 7315742763)) (node (node (lf 87420906365067) (lf 878301994975412276) (lf 87420906365067) (lf 87420906365067)) (node (lf 105015105904807) (lf 1116991671688233012) (lf 105015105904807) (lf 105015105904807)) (node (lf 16040714439) (lf 11409817642) (lf 16040714439) (lf 16040714439)) (lf 1117027414004498612)) (node (node (lf 2080579607) (lf 783705506442493968) (lf 2080579607) (lf 2080579607)) (node (lf 1098981675319574676) (lf 1004406080526581774) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8120967257) (lf 103365502009386) (lf 8120967257) (lf 8120967257)) (lf 3457297)) (node (node (lf 8191210140077751713934) (lf 94566456066076) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575901) (lf 90169080578056) (lf 4362575901) (lf 4362575901)) (lf 1990887) (lf 3195205)))) (node (node (node (node (lf 1138823) (lf 3391829) (lf 1138823) (lf 1138823)) (node (lf 88253503491431971867082756) (lf 116554675683356) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11732696719620923899950) (lf 1044909887320424456) (lf 11732696719620923899950) (lf 11732696719620923899950)) (lf 15906709733)) (node (node (lf 7379454313395251101828) (lf 107212987154460) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15772000427) (lf 810742497369554988) (lf 15772000427) (lf 15772000427)) (node (lf 15638143177) (lf 10738630676) (lf 15638143177) (lf 15638143177)) (lf 15906676909)) (node (node (lf 9346855575561) (lf 107215269642304) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282405043) (lf 9150512907644345892928) (lf 12282405043) (lf 12282405043)) (node (lf 64327135043605) (lf 1071961175657136190) (lf 64327135043605) (lf 64327135043605)) (lf 136905708437736)) (node (node (lf 10330573028832560988180) (lf 83569326391320) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9076653868811560468630) (lf 1004406082002976804) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827037) (lf 16375513144) (lf 1827037) (lf 1827037)) (lf 3522847))) (node (node (node (lf 2483134469) (lf 3539297) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 810734800788160542) (lf 1368103) (lf 1368103)) (node (lf 4362575929) (lf 8781316788803793485836) (lf 4362575929) (lf 4362575929)) (lf 15638257863)) (node (node (lf 7453250302387237781643) (lf 918841536971112478) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11068532865973856059404) (lf 810743596881182766) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12249052438445024641036) (lf 97866467393556) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 1958125)) (node (node (lf 720655664502898824) (lf 10939777120) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 64325524299827) (lf 112158642536524) (lf 64325524299827) (lf 64325524299827)) (node (lf 974937) (lf 6936777502612443775012) (lf 974937) (lf 974937)) (lf 115457101795695841518534718)) (node (node (lf 972865490711117960) (lf 7527082313574408159256) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 94300641436780481776877608) (lf 14966882372) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 6510321693) (lf 134156391448686) (lf 6510321693) (lf 6510321693)) (lf 3309867))) (node (node (node (lf 1105927) (lf 3277173) (lf 1105927) (lf 1105927)) (node (lf 8486285992611741450374) (lf 774711501327269928) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681115941660810297348) (lf 6936723446222775697420) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15638257833)) (node (node (lf 918813498284261508) (lf 94564442988588) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1433647) (lf 819754096684089396) (lf 1433647) (lf 1433647)) (node (lf 130306960629901) (lf 9002857866071852417044) (lf 130306960629901) (lf 130306960629901)) (lf 8121131093)) (node (node (lf 117110136283283) (lf 711647912404434960) (lf 117110136283283) (lf 117110136283283)) (node (lf 93091568025198314593222676) (lf 1004392886252634124) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 2023647) (lf 134151559610406) (lf 2023647) (lf 2023647)) (lf 3326211)) (node (node (lf 10478164998020038557708) (lf 1116976278525444120) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12819194011) (lf 1099008066416705644) (lf 12819194011) (lf 12819194011)) (lf 1585320401457348696) (lf 3178813))) (node (node (node (lf 40134926016521) (lf 3506559) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104447402149) (lf 864783495888109608) (lf 128104447402149) (lf 128104447402149)) (node (lf 15503843527) (lf 846753699786588172) (lf 15503843527) (lf 15503843527)) (lf 15906726091)) (node (node (lf 96217938927759) (lf 98966986031156) (lf 96217938927759) (lf 96217938927759)) (node (lf 131404458746027) (lf 864791190456238134) (lf 131404458746027) (lf 131404458746027)) (node (lf 8781650092016033906830) (lf 12617777212) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2023543)) (node (node (lf 3691175943) (lf 819734303461523472) (lf 3691175943) (lf 3691175943)) (node (lf 34638441930803) (lf 122606285127700) (lf 34638441930803) (lf 34638441930803)) (node (lf 14564368585) (lf 129753781469226) (lf 14564368585) (lf 14564368585)) (lf 3375385)) (node (node (lf 106113677861009) (lf 819754091852234780) (lf 106113677861009) (lf 106113677861009)) (node (lf 4094009373) (lf 91268592222216) (lf 4094009373) (lf 4094009373)) (lf 1925315) (lf 3342661)))) (node (node (node (node (lf 1204363) (lf 3539285) (lf 1204363) (lf 1204363)) (node (lf 99517413531813) (lf 136347898544156) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115691372719) (lf 8707709954294892953608) (lf 106115691372719) (lf 106115691372719)) (lf 16443613413)) (node (node (lf 1138699) (lf 98966985670684) (lf 1138699) (lf 1138699)) (node (lf 8633859947400709554314) (lf 864785692898099244) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5302231115) (lf 1044923084413141012) (lf 5302231115) (lf 5302231115)) (lf 69826438324271)) (node (node (lf 149534722342920) (lf 109962102554696) (lf 149534722342920) (lf 149534722342920)) (node (lf 16308936883) (lf 1116998268757999680) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726246480931749908) (lf 9002758795676143108132) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 136905574121688)) (node (node (lf 88520954929301) (lf 6420223625954293252120) (lf 88520954929301) (lf 88520954929301)) (node (lf 66524279136309) (lf 14161330214) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827019) (lf 129754989428796) (lf 1827019) (lf 1827019)) (lf 3260709))) (node (node (node (lf 4630814725) (lf 3211625) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120682653817520134) (lf 7379562407478526738462) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953567420) (lf 1062937482385784844) (lf 12953567420) (lf 12953567420)) (lf 16577781927)) (node (node (lf 24740957921293) (lf 107212987940894) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915460059277) (lf 819750798149206062) (lf 103915460059277) (lf 103915460059277)) (node (lf 13758980237) (lf 107762072190996) (lf 13758980237) (lf 13758980237)) (lf 1990771)) (node (node (lf 10403094675) (lf 684626314640162832) (lf 10403094675) (lf 10403094675)) (node (lf 33538930286629) (lf 1117005965339394126) (lf 33538930286629) (lf 33538930286629)) (node (lf 581655) (lf 1044925280483213348) (lf 581655) (lf 581655)) (lf 8523817057)) (node (node (lf 1946378251) (lf 819738701508034584) (lf 1946378251) (lf 1946378251)) (node (lf 12819341491) (lf 15973736558) (lf 12819341491) (lf 12819341491)) (node (lf 761933) (lf 1044938474622779448) (lf 761933) (lf 761933)) (lf 3162419))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (node (lf 31338833174565) (lf 7379481348182792060968) (lf 31338833174565) (lf 31338833174565)) (node (lf 117111478853765) (lf 9395699724) (lf 117111478853765) (lf 117111478853765)) (lf 136904835899561)) (node (node (lf 918828891648401540) (lf 878300895061114926) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 34637770743823) (lf 900818889976905780) (lf 34637770743823) (lf 34637770743823)) (node (lf 12322920488879339946054) (lf 90170691354660) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 136905641320661)) (node (node (lf 117110136283269) (lf 756683910691487760) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702322573477) (lf 116007872430092) (lf 134702322573477) (lf 134702322573477)) (node (lf 2023575) (lf 1062940778772758566) (lf 2023575) (lf 2023575)) (lf 3211529)) (node (node (lf 10551960982613777399822) (lf 86867861291036) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1126004373065187498) (lf 6936615357632695353352) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 942183) (lf 3350935))) (node (node (node (lf 79791760605869320014209030) (lf 107212048171024) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 127554691580068) (lf 918826689403387944) (lf 127554691580068) (lf 127554691580068)) (node (lf 1646665) (lf 9003056020057410568204) (lf 1646665) (lf 1646665)) (lf 16040943787)) (node (node (lf 113810124955787) (lf 918841538581725238) (lf 113810124955787) (lf 113810124955787)) (node (lf 131403384938639) (lf 954863183003811894) (lf 131403384938639) (lf 131403384938639)) (node (lf 1695889) (lf 15839002732) (lf 1695889) (lf 1695889)) (lf 16712130791)) (node (node (lf 12282175639) (lf 864770301748576272) (lf 12282175639) (lf 12282175639)) (node (lf 93696104730989123407855638) (lf 1099000914557960212) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564270233) (lf 11945836594) (lf 14564270233) (lf 14564270233)) (lf 3522841)) (node (node (lf 864779649745617040) (lf 100062001020956) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12685058221) (lf 6936741458422261956616) (lf 12685058221) (lf 12685058221)) (lf 1597603) (lf 3293515))))) (node (node (node (node (node (lf 90119) (lf 3539277) (lf 90119) (lf 90119)) (node (lf 417827) (lf 109957605818396) (lf 417827) (lf 417827)) (node (lf 35738356211743) (lf 104462731952136) (lf 35738356211743) (lf 35738356211743)) (lf 7047258149)) (node (node (lf 92919001325701) (lf 878296495538143256) (lf 92919001325701) (lf 92919001325701)) (node (lf 10994466657705893576714) (lf 954855486422417448) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 110514274869385) (lf 91268994875406) (lf 110514274869385) (lf 110514274869385)) (lf 7315693645)) (node (node (lf 6420178585566483398790) (lf 900827140743299136) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1071961176664260750) (lf 7822320312737077985344) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728595) (lf 104464342564920) (lf 1728595) (lf 1728595)) (lf 8121131113)) (node (node (lf 12282159239) (lf 954842292282884112) (lf 12282159239) (lf 12282159239)) (node (lf 105015642742935) (lf 14161281080) (lf 105015642742935) (lf 105015642742935)) (node (lf 761883) (lf 134152364916786) (lf 761883) (lf 761883)) (lf 3490077))) (node (node (node (lf 7158066364012550996100) (lf 3539291) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 756691607272882206) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819226783) (lf 720657313635139596) (lf 12819226783) (lf 12819226783)) (lf 15369543845)) (node (node (lf 9597722763) (lf 116561319460892) (lf 9597722763) (lf 9597722763)) (node (lf 33538124898317) (lf 918828890439909420) (lf 33538124898317) (lf 33538124898317)) (node (lf 13893197963) (lf 738671706507608084) (lf 13893197963) (lf 13893197963)) (lf 16040943823)) (node (node (lf 88520417992841) (lf 113262784675918) (lf 88520417992841) (lf 88520417992841)) (node (lf 1482805) (lf 954873080621727816) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 104464611000356) (lf 134704470204565) (lf 134704470204565)) (lf 958573)) (node (node (lf 119307280490633) (lf 7822194189957278826520) (lf 119307280490633) (lf 119307280490633)) (node (lf 66524279136281) (lf 1062972119015325738) (lf 66524279136281) (lf 66524279136281)) (node (lf 2056395) (lf 134153170223166) (lf 2056395) (lf 2056395)) (lf 3227943))) (node (node (node (lf 10000375941) (lf 3195245) (lf 10000375941) (lf 10000375941)) (node (lf 127005875314855) (lf 927828391100006430) (lf 127005875314855) (lf 127005875314855)) (node (lf 614467) (lf 6936714439023520940044) (lf 614467) (lf 614467)) (lf 13282196222757368004648)) (node (node (lf 81000834017446539126980612) (lf 92369916510248) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 954858784957300782) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758931085) (lf 801722101290909716) (lf 13758931085) (lf 13758931085)) (lf 16443662515)) (node (node (lf 46731190542357) (lf 79171279880208) (lf 46731190542357) (lf 46731190542357)) (node (lf 64325255864341) (lf 1117009264277127252) (lf 64325255864341) (lf 64325255864341)) (node (lf 1777863) (lf 8707718976887310499876) (lf 1777863) (lf 1777863)) (lf 794689)) (node (node (lf 1269899) (lf 900803496814116888) (lf 1269899) (lf 1269899)) (node (lf 12685041819) (lf 1004407182454145074) (lf 12685041819) (lf 12685041819)) (node (lf 1826911) (lf 8707746011679214305340) (lf 1826911) (lf 1826911)) (lf 3359031))) (node (node (node (lf 11208351879) (lf 3473789) (lf 11208351879) (lf 11208351879)) (node (lf 57727112241161) (lf 7084369471799921393704) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412634141899923931268) (lf 129751768203276) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9150634525732254580904)) (node (node (lf 43433863667727) (lf 95668451147822) (lf 43433863667727) (lf 43433863667727)) (node (lf 61027123585039) (lf 927840487741177908) (lf 61027123585039) (lf 61027123585039)) (node (lf 13893198023) (lf 801732003874881574) (lf 13893198023) (lf 13893198023)) (lf 136905641074869)) (node (node (lf 954862087049461892) (lf 774698307187736592) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134702322458773) (lf 1004392886386851854) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120901717) (lf 9003074048749571244070) (lf 8120901717) (lf 8120901717)) (lf 3375377)) (node (node (lf 8191210140627843104918) (lf 92365419511836) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1548349) (lf 882793497022201864) (lf 1548349) (lf 1548349)) (lf 1876163) (lf 3506497)))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 1204357) (lf 1204357)) (node (lf 1466531) (lf 112158642372636) (lf 1466531) (lf 1466531)) (node (lf 69823216672815) (lf 134149546344456) (lf 69823216672815) (lf 69823216672815)) (lf 7852564549)) (node (node (lf 110512261243017) (lf 107212585041944) (lf 110512261243017) (lf 110512261243017)) (node (lf 11745468587) (lf 6715398563727063498796) (lf 11745468587) (lf 11745468587)) (node (lf 13490495625) (lf 129751902421006) (lf 13490495625) (lf 13490495625)) (lf 15906726061)) (node (node (lf 7600842271574581174406) (lf 105559559266368) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11289650596080848748562) (lf 9150503900445091135552) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 1990867) (lf 855787294031331388) (lf 1990867) (lf 1990867)) (lf 136905775554793)) (node (node (lf 31337759285257) (lf 1116971880881782800) (lf 31337759285257) (lf 31337759285257)) (node (lf 1107989974220161174) (lf 14966620196) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 614427) (lf 15570108472) (lf 614427) (lf 614427)) (lf 3440927))) (node (node (node (lf 2483101701) (lf 3440993) (lf 2483101701) (lf 2483101701)) (node (lf 8412490009117514285188) (lf 774706005782396958) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738356260921) (lf 666609714423037964) (lf 35738356260921) (lf 35738356260921)) (lf 7449927719)) (node (node (lf 11476787339) (lf 13087260700) (lf 11476787339) (lf 11476787339)) (node (lf 59927477723173) (lf 1116987273641721900) (lf 59927477723173) (lf 59927477723173)) (node (lf 42336231399437) (lf 9002749779680795328532) (lf 42336231399437) (lf 42336231399437)) (lf 16040714415)) (node (node (lf 9731940489) (lf 116561319805012) (lf 9731940489) (lf 9731940489)) (node (lf 64325255864371) (lf 954875277631717452) (lf 64325255864371) (lf 64325255864371)) (node (lf 9002984002601856041108) (lf 130852890460196) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 7852630077)) (node (node (lf 972865490711134356) (lf 783709904489005080) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 66524279119913) (lf 14966816828) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510321749) (lf 130857453863016) (lf 6510321749) (lf 6510321749)) (lf 3162411))) (node (node (node (lf 13221666949) (lf 3342703) (lf 13221666949) (lf 13221666949)) (node (lf 127005875298439) (lf 1116979577060327454) (lf 127005875298439) (lf 127005875298439)) (node (lf 1613893) (lf 91268860657676) (lf 1613893) (lf 1613893)) (lf 13282196222757233557544)) (node (node (lf 112711552868493) (lf 918841537910636588) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062944631225090188) (lf 1116988373556199470) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306960629957) (lf 846758097833099284) (lf 130306960629957) (lf 130306960629957)) (lf 9224480056519836713138)) (node (node (lf 83418980840616371454885892) (lf 6420178585559972954128) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 64324987297813) (lf 1004380791356112904) (lf 64324987297813) (lf 64324987297813)) (node (lf 2023635) (lf 104464745218086) (lf 2023635) (lf 2023635)) (lf 3252619)) (node (node (lf 10478164998020038606868) (lf 927825094578389016) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819259563) (lf 1062972120223285308) (lf 12819259563) (lf 12819259563)) (lf 778271) (lf 3227961))) (node (node (node (lf 1122313) (lf 3408255) (lf 1122313) (lf 1122313)) (node (lf 57728185999369) (lf 7600923341861002149928) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302198343) (lf 7010564465713276665868) (lf 5302198343) (lf 5302198343)) (lf 7449960491)) (node (node (lf 96216999387275) (lf 900827139937992756) (lf 96216999387275) (lf 96216999387275)) (node (lf 96218744414351) (lf 98964503003188) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040714383) (lf 1062942981286101034) (lf 16040714383) (lf 16040714383)) (lf 1117027414004367540)) (node (node (lf 1677910023) (lf 783705508455759888) (lf 1677910023) (lf 1677910023)) (node (lf 1098977826827436180) (lf 1044957718626762766) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510288921) (lf 104465013653546) (lf 6510288921) (lf 6510288921)) (lf 3490065)) (node (node (lf 88521357598865) (lf 864786790262095900) (lf 88521357598865) (lf 88521357598865)) (node (lf 33538661785629) (lf 738665109437841416) (lf 33538661785629) (lf 33538661785629)) (lf 1892547) (lf 3227973)))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044227608610) (lf 116556688949276) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953575607) (lf 1098953083654176776) (lf 12953575607) (lf 12953575607)) (lf 16443580645)) (node (node (lf 7379454317793297612932) (lf 107213658325020) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11745452171) (lf 810742499382820908) (lf 11745452171) (lf 11745452171)) (node (lf 15638012041) (lf 801728704534691860) (lf 15638012041) (lf 15638012041)) (lf 15906480301)) (node (node (lf 1224988445433233416) (lf 918844288233209928) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 100617462112403) (lf 927847084810944576) (lf 100617462112403) (lf 100617462112403)) (node (lf 102762974726248130400632900) (lf 91270471270436) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 136905708437720)) (node (node (lf 84628054252196339615170568) (lf 83571339657240) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35737953558581) (lf 1004407181514620964) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810635) (lf 104466221613116) (lf 1810635) (lf 1810635)) (lf 3178789))) (node (node (node (lf 4630618117) (lf 3162467) (lf 4630618117) (lf 4630618117)) (node (lf 30239724216359) (lf 810734802801426462) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441187619047702584) (lf 9002677717688710758412) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15638257831)) (node (node (lf 1155085) (lf 954870333990141982) (lf 1155085) (lf 1155085)) (node (lf 103915460059301) (lf 810743598894448686) (lf 103915460059301) (lf 103915460059301)) (node (lf 12249124504285601153036) (lf 9932570644) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 1958121)) (node (node (lf 3422724115) (lf 8456503363) (lf 3422724115) (lf 3422724115)) (node (lf 29140480991253) (lf 1117004866230616140) (lf 29140480991253) (lf 29140480991253)) (node (lf 729111) (lf 9002812838871671652388) (lf 729111) (lf 729111)) (lf 1040505)) (node (node (lf 1269787) (lf 810731502253277208) (lf 1269787) (lf 1269787)) (node (lf 94300641436780481776877592) (lf 15571083368) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 6241820749) (lf 846774590507515954) (lf 6241820749) (lf 6241820749)) (lf 3326251))) (node (node (node (lf 1006706695) (lf 3309941) (lf 1006706695) (lf 1006706695)) (node (lf 8486322021408760414342) (lf 774711503340535848) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681115943859833552900) (lf 8707610877302113878028) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 136904835915945)) (node (node (lf 7527046280383705464964) (lf 107213927219244) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34637770743847) (lf 864790090944610356) (lf 34637770743847) (lf 34637770743847)) (node (lf 8707854107422429315212) (lf 747687708834709540) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8121131061)) (node (node (lf 99516071190661) (lf 711647914417700880) (lf 99516071190661) (lf 99516071190661)) (node (lf 103915996995749) (lf 1004396184787566604) (lf 103915996995749) (lf 103915996995749)) (node (lf 1826967) (lf 801731996895559718) (lf 1826967) (lf 1826967)) (lf 3350935)) (node (node (lf 1302559) (lf 83571340214296) (lf 1302559) (lf 1302559)) (node (lf 16845889707) (lf 76974940848136) (lf 16845889707) (lf 16845889707)) (lf 843877) (lf 3277117))) (node (node (node (lf 40134926082057) (lf 3539327) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447402121) (lf 7527172394363048755240) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893165191) (lf 1044912086343680012) (lf 13893165191) (lf 13893165191)) (lf 15906726059)) (node (node (lf 113810124972175) (lf 107214464090164) (lf 113810124972175) (lf 113810124972175)) (node (lf 131403384971407) (lf 864791192469504054) (lf 131403384971407) (lf 131403384971407)) (node (lf 13893214409) (lf 12751994942) (lf 13893214409) (lf 13893214409)) (lf 8121147447)) (node (node (lf 10268893331) (lf 819734305474789392) (lf 10268893331) (lf 10268893331)) (node (lf 31339772796967) (lf 14161182740) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711885013) (lf 134151828045866) (lf 16711885013) (lf 16711885013)) (lf 3408153)) (node (node (lf 88521290481808) (lf 98962489376796) (lf 88521290481808) (lf 88521290481808)) (node (lf 11658630518499183001628) (lf 747672308692598792) (lf 11658630518499183001628) (lf 11658630518499183001628)) (lf 1925283) (lf 3408201)))) (node (node (node (node (lf 1335435) (lf 3359063) (lf 1335435) (lf 1335435)) (node (lf 95119098552453) (lf 6420223629252828135454) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115691372703) (lf 8781496930589865377800) (lf 106115691372703) (lf 106115691372703)) (lf 15906676933)) (node (node (lf 1006739467) (lf 107215269134364) (lf 1006739467) (lf 1006739467)) (node (lf 1417261) (lf 864785694911365164) (lf 1417261) (lf 1417261)) (node (lf 99740291179273090748661770) (lf 1062937482922655764) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 69826438094895)) (node (node (lf 149534722326536) (lf 109964250038344) (lf 149534722326536) (lf 149534722326536)) (node (lf 12282388627) (lf 105561572769856) (lf 12282388627) (lf 12282388627)) (node (lf 134704738771141) (lf 93469494558756) (lf 134704738771141) (lf 134704738771141)) (lf 1040507)) (node (node (lf 84122774184073) (lf 6715371531134182948888) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953558569) (lf 14966636582) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056415) (lf 130854501072956) (lf 2056415) (lf 2056415)) (lf 3309861))) (node (node (node (lf 9463472261) (lf 3260777) (lf 9463472261) (lf 9463472261)) (node (lf 100617059377319) (lf 864777996316704798) (lf 100617059377319) (lf 100617059377319)) (node (lf 106115624304800) (lf 1098966279404814348) (lf 106115624304800) (lf 106115624304800)) (lf 15503777959)) (node (node (lf 42333143965709) (lf 878300894658461736) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304812884139) (lf 864786792409727022) (lf 130304812884139) (lf 130304812884139)) (node (lf 130305886871749) (lf 127553281785876) (lf 130305886871749) (lf 130305886871749)) (lf 7852679219)) (node (node (lf 12013707411) (lf 684626316653428752) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286613) (lf 113258154164302) (lf 33538930286613) (lf 33538930286613)) (node (lf 974871) (lf 1062939679261130788) (lf 974871) (lf 974871)) (lf 8523817025)) (node (node (lf 10671579283) (lf 819738703521300504) (lf 10671579283) (lf 10671579283)) (node (lf 12819341483) (lf 16376291444) (lf 12819341483) (lf 12819341483)) (node (lf 6241755165) (lf 1098981670956531768) (lf 6241755165) (lf 6241755165)) (lf 3391797))) (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (node (lf 22542605918217) (lf 783718700582027304) (lf 22542605918217) (lf 22542605918217)) (node (lf 125908377247941) (lf 103363488743436) (lf 125908377247941) (lf 125908377247941)) (lf 16712016073)) (node (node (lf 1171471) (lf 878301994572759086) (lf 1171471) (lf 1171471)) (node (lf 61027123585067) (lf 7822338320538517733428) (lf 61027123585067) (lf 61027123585067)) (node (lf 12322848423038629232654) (lf 846766900637040676) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 136905641320629)) (node (node (lf 810731505810817156) (lf 6420241635954756255760) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702322573461) (lf 1062972117002059788) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002143725928598) (lf 1098969576328593446) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3260681)) (node (node (lf 10551960982613777367054) (lf 86869874556956) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1126004373065187482) (lf 720657313366704136) (lf 1126004373065187482) (lf 1126004373065187482)) (lf 106994141370981130044981282) (lf 3375425))) (node (node (node (lf 79791760605869320014209028) (lf 89619862372368) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1044928033423917192) (lf 9150503887250951602216) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729259970569) (lf 747685508603494414) (lf 57729259970569) (lf 57729259970569)) (lf 16846250155)) (node (node (lf 113811198697611) (lf 100066497658934) (lf 113811198697611) (lf 113811198697611)) (node (lf 131404458745999) (lf 954863185017077814) (lf 131404458745999) (lf 131404458745999)) (node (lf 1679561) (lf 15973220462) (lf 1679561) (lf 1679561)) (lf 16712130743)) (node (node (lf 10671546515) (lf 918813495263854608) (lf 10671546515) (lf 10671546515)) (node (lf 93696104730989123407757334) (lf 122606553661476) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711884953) (lf 103366038880306) (lf 16711884953) (lf 16711884953)) (lf 3375389)) (node (node (lf 105563922038928) (lf 100064014286876) (lf 105563922038928) (lf 105563922038928)) (node (lf 106115557138605) (lf 7231889363602151653384) (lf 106115557138605) (lf 106115557138605)) (lf 8929278100447367282850) (lf 3375437))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359055) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 109959619084316) (lf 1351843) (lf 1351843)) (node (lf 35738356146207) (lf 127552476479496) (lf 35738356146207) (lf 35738356146207)) (lf 7852630117)) (node (node (lf 110511187370117) (lf 878297595049787416) (lf 110511187370117) (lf 110511187370117)) (node (lf 90068884478223274941366282) (lf 1116985074618466344) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15638012103) (lf 93468018163726) (lf 15638012103) (lf 15638012103)) (lf 7315497005)) (node (node (lf 7600770206283894702214) (lf 918841539252813888) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1071961176664227982) (lf 900825485033406528) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 696403) (lf 107762877497400) (lf 696403) (lf 696403)) (lf 8121131065)) (node (node (lf 6715326495144419672198) (lf 954842294296150032) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802505322663) (lf 14966587448) (lf 135802505322663) (lf 135802505322663)) (node (lf 778267) (lf 12616958008) (lf 778267) (lf 778267)) (lf 3522845))) (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 6420241643651337650206) (lf 125906229502117) (lf 125906229502117)) (node (lf 105015642808479) (lf 6124985642184786214924) (lf 105015642808479) (lf 105015642808479)) (lf 1892455)) (node (node (lf 10403029131) (lf 10939531292) (lf 10403029131) (lf 10403029131)) (node (lf 59927477723179) (lf 927836089694666796) (lf 59927477723179) (lf 59927477723179)) (node (lf 15772246155) (lf 6936714443421567451156) (lf 15772246155) (lf 15772246155)) (lf 16040943791)) (node (node (lf 9731956873) (lf 113262784921678) (lf 9731956873) (lf 9731956873)) (node (lf 33538930286643) (lf 1117002666804510792) (lf 33538930286643) (lf 33538930286643)) (node (lf 9003002018649834406084) (lf 107763145932836) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 958525)) (node (node (lf 119307817394313) (lf 774702705234247704) (lf 119307817394313) (lf 119307817394313)) (node (lf 35737953542185) (lf 14966734898) (lf 35737953542185) (lf 35737953542185)) (node (lf 1663131) (lf 127556503011396) (lf 1663131) (lf 1663131)) (lf 3309863))) (node (node (node (lf 11074117765) (lf 3244397) (lf 11074117765) (lf 11074117765)) (node (lf 100617059360903) (lf 927828393113272350) (lf 100617059360903) (lf 100617059360903)) (node (lf 1614019) (lf 8707601870102859120652) (lf 1614019) (lf 1614019)) (lf 13282128667113555558440)) (node (node (lf 95117487743115) (lf 107213659029544) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304812884109) (lf 954858786970566702) (lf 130304812884109) (lf 130304812884109)) (node (lf 15906611405) (lf 6936777493816350752788) (lf 15906611405) (lf 15906611405)) (lf 16846348531)) (node (node (lf 46732801155093) (lf 1116971880478375952) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538661720085) (lf 136347898544224) (lf 33538661720085) (lf 33538661720085)) (node (lf 2023641) (lf 6936741474914936373286) (lf 2023641) (lf 2023641)) (lf 8120967233)) (node (node (lf 33537050976269) (lf 918817893310365720) (lf 33537050976269) (lf 33537050976269)) (node (lf 16845873331) (lf 1062972119552196658) (lf 16845873331) (lf 16845873331)) (lf 794719) (lf 3424567))) (node (node (node (lf 13355835527) (lf 3506557) (lf 13355835527) (lf 13355835527)) (node (lf 31338833158153) (lf 819747497601056808) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670170696942895236) (lf 130851279847436) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1925227)) (node (node (lf 81604190059559036492267526) (lf 107214061436974) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11142112669538808283150) (lf 954862083492184116) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16040714443) (lf 91270202982438) (lf 16040714443) (lf 16040714443)) (lf 134705544077493)) (node (node (lf 954862087250813060) (lf 774698309201002512) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 846776247694688404) (lf 14966439950) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 5973385241) (lf 97867943788586) (lf 5973385241) (lf 5973385241)) (lf 3408145)) (node (node (lf 8191210140627843104910) (lf 92367432777756) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738221977629) (lf 1062937482117349384) (lf 35738221977629) (lf 35738221977629)) (lf 1876131) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3539279) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 113256140750876) (lf 1351717) (lf 1351717)) (node (lf 69823216672799) (lf 846751500763332616) (lf 69823216672799) (lf 69823216672799)) (lf 7852564517)) (node (node (lf 6198790635083801870468) (lf 89620399243288) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129204361732267) (lf 783720899605282860) (lf 129204361732267) (lf 129204361732267)) (node (lf 119310502109321) (lf 738678309751390228) (lf 119310502109321) (lf 119310502109321)) (lf 130307900154029)) (node (node (lf 7600842271574514024582) (lf 107215269396544) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11289920813158069854242) (lf 918839885556187200) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 1728659) (lf 882808891795603516) (lf 1728659) (lf 1728659)) (lf 136905641238745)) (node (node (lf 10330428896601853558792) (lf 819738698689249304) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1107986125593821334) (lf 116009483042852) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1007643) (lf 15838576696) (lf 1007643) (lf 1007643)) (lf 3473695))) (node (node (node (lf 4630585349) (lf 3473761) (lf 4630585349) (lf 4630585349)) (node (lf 8412526037914533249156) (lf 783713203023888414) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362592317) (lf 7010429357724455305228) (lf 4362592317) (lf 4362592317)) (lf 16040927463)) (node (node (lf 13624270987) (lf 878297595452440606) (lf 13624270987) (lf 13624270987)) (node (lf 59926403915789) (lf 94566456492076) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 93468420816916) (lf 59928551661581) (lf 59928551661581)) (lf 1076488969238724782)) (node (node (lf 10805715085) (lf 136352529055840) (lf 10805715085) (lf 10805715085)) (node (lf 33538661834789) (lf 954875279644983372) (lf 33538661834789) (lf 33538661834789)) (node (lf 9003002017000365523092) (lf 134151425392676) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 14020074998952721350716)) (node (node (lf 972861642219094152) (lf 783709906502271000) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 66524279119897) (lf 14966833214) (lf 66524279119897) (lf 66524279119897)) (node (lf 6510321741) (lf 130857722298476) (lf 6510321741) (lf 6510321741)) (lf 3195179))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (node (lf 6715398561535624495238) (lf 86869875097630) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 46734412161093) (lf 6567788564747913576460) (lf 46734412161093) (lf 46734412161093)) (lf 16712016103)) (node (node (lf 112711552835717) (lf 94564442800163) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062952877763674252) (lf 7527091336166825705524) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 121509793800333) (lf 882786895388934164) (lf 121509793800333) (lf 121509793800333)) (lf 2007157)) (node (node (lf 99516071190675) (lf 6715326490739862650896) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593337364) (lf 14966390792) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728663) (lf 127554489745446) (lf 1728663) (lf 1728663)) (lf 3285391)) (node (node (lf 10478164998020038606860) (lf 954846690329395224) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819259547) (lf 1099000917242314812) (lf 12819259547) (lf 12819259547)) (lf 1827023) (lf 3277113))) (node (node (node (lf 22541666230281) (lf 3441023) (lf 22541666230281) (lf 22541666230281)) (node (lf 10920940888539839889416) (lf 864783493874843688) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 5302181895) (lf 8707664920497642422284) (lf 5302181895) (lf 5302181895)) (lf 16040960235)) (node (node (lf 87420906365063) (lf 918841538447507508) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403384971431) (lf 1116991672091082804) (lf 131403384971431) (lf 131403384971431)) (node (lf 113813078204559) (lf 11946688562) (lf 113813078204559) (lf 113813078204559)) (lf 1103514964915290292)) (node (node (lf 3691192343) (lf 810727104206766096) (lf 3691192343) (lf 3691192343)) (node (lf 1098981675319459988) (lf 1071979316391034894) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 5973286937) (lf 107763548586026) (lf 5973286937) (lf 5973286937)) (lf 3522833)) (node (node (lf 106113677910169) (lf 95663954444316) (lf 106113677910169) (lf 106113677910169)) (node (lf 4094074925) (lf 6936714436824497684488) (lf 4094074925) (lf 4094074925)) (lf 1892515) (lf 3260741)))) (node (node (node (node (lf 1335431) (lf 3473749) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 136347495694364) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575599) (lf 7231970428395444469768) (lf 12953575599) (lf 12953575599)) (lf 15638241477)) (node (node (lf 7379454317793767399558) (lf 107213926793244) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 15772016811) (lf 819749696624312364) (lf 15772016811) (lf 15772016811)) (node (lf 8560262138234951729288) (lf 87970862792724) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1067481769849749676)) (node (node (lf 1224988445433233416) (lf 954873085252239432) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 133602945179827) (lf 954868680561950784) (lf 133602945179827) (lf 133602945179827)) (node (lf 102762089264516544363790356) (lf 747687701855387684) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1121531563521933528)) (node (node (lf 10330573028832560988168) (lf 711652310450946072) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 31339772813353) (lf 1062972118612672548) (lf 31339772813353) (lf 31339772813353)) (node (lf 2056413) (lf 107764756545596) (lf 2056413) (lf 2056413)) (lf 3195173))) (node (node (node (lf 2483200005) (lf 3195235) (lf 2483200005) (lf 2483200005)) (node (lf 30239724199943) (lf 819742000042917918) (lf 30239724199943) (lf 30239724199943)) (node (lf 106115691421857) (lf 10738565132) (lf 106115691421857) (lf 106115691421857)) (lf 16040911047)) (node (node (lf 15944059559947) (lf 107212987695134) (lf 15944059559947) (lf 15944059559947)) (node (lf 95119232770189) (lf 7084369475098456277038) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124504285601103884) (lf 103364025614356) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 1941737)) (node (node (lf 3422773267) (lf 13087260768) (lf 3422773267) (lf 3422773267)) (node (lf 64324987412517) (lf 954876377143345230) (lf 64324987412517) (lf 64324987412517)) (node (lf 680007) (lf 846766893926121508) (lf 680007) (lf 680007)) (lf 1040481)) (node (node (lf 2080612379) (lf 810731504266543128) (lf 2080612379) (lf 2080612379)) (node (lf 94300641436780481776779288) (lf 15839420524) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 761941) (lf 1098976173398360114) (lf 761941) (lf 761941)) (lf 3506477))) (node (node (node (lf 2617319431) (lf 3252619) (lf 2617319431) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 6715398561528040243240) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111747322053) (lf 93467883945996) (lf 117111747322053) (lf 117111747322053)) (lf 16712016101)) (node (node (lf 918828891648401546) (lf 94568939765804) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 25841409253391) (lf 864790092957876276) (lf 25841409253391) (lf 25841409253391)) (node (lf 1695823) (lf 11007164452) (lf 1695823) (lf 1695823)) (lf 7852433461)) (node (node (lf 117108257235077) (lf 756683908678221840) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702859460787) (lf 14161117196) (lf 134702859460787) (lf 134702859460787)) (node (lf 2023623) (lf 855775192826708006) (lf 2023623) (lf 2023623)) (lf 3547567)) (node (node (lf 10551960965571011592206) (lf 1116976278928293912) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12013887643) (lf 6936606350433440595976) (lf 12013887643) (lf 12013887643)) (lf 876645) (lf 3244351))) (node (node (node (lf 79790579942186610048679940) (lf 878294295977984016) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104447385737) (lf 900812290893873192) (lf 128104447385737) (lf 128104447385737)) (node (lf 15503777927) (lf 1062926485121597452) (lf 15503777927) (lf 15503777927)) (lf 16846282987)) (node (node (lf 113811198713999) (lf 98966986276916) (lf 113811198713999) (lf 113811198713999)) (node (lf 105015105872015) (lf 900819989488533558) (lf 105015105872015) (lf 105015105872015)) (node (lf 1695949) (lf 13154648132) (lf 1695949) (lf 1695949)) (lf 8523800631)) (node (node (lf 10671562903) (lf 864770299735310352) (lf 10671562903) (lf 10671562903)) (node (lf 34638441930791) (lf 14966489108) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564368537) (lf 7010609518202224869418) (lf 14564368537) (lf 14564368537)) (lf 3424537)) (node (node (lf 105563922088088) (lf 98964502642716) (lf 105563922088088) (lf 105563922088088)) (node (lf 12953559221) (lf 8560036922513145774088) (lf 12953559221) (lf 12953559221)) (lf 1990851) (lf 3424585)))) (node (node (node (node (lf 1597579) (lf 3539287) (lf 1597579) (lf 1597579)) (node (lf 125905692598437) (lf 6715371534432717832222) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691307167) (lf 8707745983091911983112) (lf 106115691307167) (lf 106115691307167)) (lf 15906676901)) (node (node (lf 2885787659) (lf 109964249595932) (lf 2885787659) (lf 2885787659)) (node (lf 33538124898341) (lf 900814489917128748) (lf 33538124898341) (lf 33538124898341)) (node (lf 15772262603) (lf 1098966279941685268) (lf 15772262603) (lf 15772262603)) (lf 13503584176538450182190)) (node (node (lf 79724190736521) (lf 112163273048140) (lf 79724190736521) (lf 79724190736521)) (node (lf 16308953267) (lf 1116998269160849472) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771093) (lf 97867541135396) (lf 134704738771093) (lf 134704738771093)) (lf 2056435)) (node (node (lf 88520954929289) (lf 7084306412609045069848) (lf 88520954929289) (lf 88520954929289)) (node (lf 35737953558553) (lf 91265035599910) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826971) (lf 134153036005436) (lf 1826971) (lf 1826971)) (lf 3326245))) (node (node (node (lf 10000343173) (lf 3309929) (lf 10000343173) (lf 10000343173)) (node (lf 96218610196615) (lf 864777998329970718) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953567392) (lf 90169349013516) (lf 12953567392) (lf 12953567392)) (lf 9076870068535266164902)) (node (node (lf 42334217707533) (lf 900827139132686376) (lf 42334217707533) (lf 42334217707533)) (node (lf 130303739125901) (lf 864786794422992942) (lf 130303739125901) (lf 130303739125901)) (node (lf 112713566560397) (lf 129752305074196) (lf 112713566560397) (lf 112713566560397)) (lf 8255332403)) (node (node (lf 7748434236364146507923) (lf 774698303697944592) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325524332597) (lf 1117005965742243918) (lf 64325524332597) (lf 64325524332597)) (node (lf 103367511432038938879508502) (lf 1098968476816965668) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8523620417)) (node (node (lf 10671579275) (lf 7822284261949826400280) (lf 10671579275) (lf 10671579275)) (node (lf 12819341467) (lf 16376389748) (lf 12819341467) (lf 12819341467)) (node (lf 761885) (lf 1071961172301299768) (lf 761885) (lf 761885)) (lf 3424565))) (node (node (node (lf 11208302727) (lf 3391869) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241189) (lf 783718702595293224) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111747289221) (lf 104463000387596) (lf 117111747289221) (lf 117111747289221)) (lf 16712016041)) (node (node (lf 25840603766799) (lf 878307492130979886) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026049810447) (lf 918833286473154612) (lf 61026049810447) (lf 61026049810447)) (node (lf 12322920488879339945998) (lf 1062939682751217700) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 134706483601589)) (node (node (lf 954846693886673028) (lf 6715389541134645952528) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103915996881045) (lf 1098994316951322636) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 7010609516003201613862) (lf 1777753) (lf 1777753)) (lf 3293449)) (node (node (lf 88521357582479) (lf 783718697226534940) (lf 88521357582479) (lf 88521357582479)) (node (lf 1126004373065121946) (lf 81372987424776) (lf 1126004373065121946) (lf 1126004373065121946)) (lf 1892581) (lf 3408193))) (node (node (node (lf 84122371432583) (lf 107212048416784) (lf 84122371432583) (lf 84122371432583)) (node (lf 127554691580040) (lf 918826691416653864) (lf 127554691580040) (lf 127554691580040)) (node (lf 12101532535098123534404) (lf 10738581518) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 15772246187)) (node (node (lf 96217938911367) (lf 107214598307894) (lf 96217938911367) (lf 96217938911367)) (node (lf 855780147877691534) (lf 1116992771199860790) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1679505) (lf 16375873652) (lf 1679505) (lf 1679505)) (lf 16577880247)) (node (node (lf 12282159251) (lf 9150503874056812068880) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730988573316399126) (lf 1728672) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 761939) (lf 107764085456946) (lf 761939) (lf 761939)) (lf 3391773)) (node (node (lf 303139) (lf 954868679756480540) (lf 303139) (lf 303139)) (node (lf 105565801316524) (lf 97865662087176) (lf 105565801316524) (lf 105565801316524)) (lf 7315726437) (lf 3391821))))) (node (node (node (node (node (lf 1106053) (lf 3408207) (lf 1106053) (lf 1106053)) (node (lf 1368227) (lf 112156629106716) (lf 1368227) (lf 1368227)) (node (lf 69823350956063) (lf 129751499767816) (lf 69823350956063) (lf 69823350956063)) (lf 7315693637)) (node (node (lf 92919001391241) (lf 900827138058944536) (lf 92919001391241) (lf 92919001391241)) (node (lf 10994736873683535806474) (lf 92367433236520) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 128106595147913) (lf 9529917454) (lf 128106595147913) (lf 128106595147913)) (lf 13429720636300764741676)) (node (node (lf 7600842263877932630150) (lf 105559559241763) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466419) (lf 900825487046672448) (lf 1466419) (lf 1466419)) (node (lf 1745107) (lf 129753110380600) (lf 1745107) (lf 1745107)) (lf 66528306077753)) (node (node (lf 1253401) (lf 1116971880478933008) (lf 1253401) (lf 1253401)) (node (lf 855784546461073558) (lf 1004396186398179364) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 680011) (lf 12751192120) (lf 680011) (lf 680011)) (lf 3359007))) (node (node (node (lf 872488965) (lf 3375457) (lf 872488965) (lf 872488965)) (node (lf 6641602578041397330052) (lf 6715389548831227346974) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 864796144030826654) (lf 81373255860236) (lf 864796144030826654) (lf 864796144030826654)) (lf 7449944167)) (node (node (lf 11476770955) (lf 13087014940) (lf 11476770955) (lf 11476770955)) (node (lf 59926403964941) (lf 954857685445673004) (lf 59926403964941) (lf 59926403964941)) (node (lf 8634004080183119200394) (lf 7231862348601457147924) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16040911055)) (node (node (lf 10805715087) (lf 116559172075604) (lf 10805715087) (lf 10805715087)) (node (lf 31339638579237) (lf 109959619280968) (lf 31339638579237) (lf 31339638579237)) (node (lf 8117540287063797563540) (lf 127554355527716) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 892989)) (node (node (lf 720660063086346376) (lf 774702707247513624) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35737953542169) (lf 1826872) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056347) (lf 129755526299716) (lf 2056347) (lf 2056347)) (lf 3326247))) (node (node (node (lf 13221601413) (lf 3342701) (lf 13221601413) (lf 13221601413)) (node (lf 127005875364007) (lf 954849988864278558) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630403) (lf 8781388846397831544844) (lf 1630403) (lf 1630403)) (lf 108807751456828358694338600)) (node (node (lf 112711552835723) (lf 878300894926897196) (lf 112711552835723) (lf 112711552835723)) (node (lf 846771849111306380) (lf 1116988373153349678) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14832738445) (lf 7231925398996240449556) (lf 14832738445) (lf 14832738445)) (lf 16577880243)) (node (node (lf 46732801187861) (lf 79173293146128) (lf 46732801187861) (lf 46732801187861)) (node (lf 64325524299813) (lf 122608163643452) (lf 64325524299813) (lf 64325524299813)) (node (lf 1777815) (lf 11140530214) (lf 1777815) (lf 1777815)) (lf 3162371)) (node (node (lf 10478020865789331144716) (lf 918817895323631640) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12684976283) (lf 122608297689144) (lf 12684976283) (lf 12684976283)) (lf 778319) (lf 3506487))) (node (node (node (lf 11208417415) (lf 3539325) (lf 11208417415) (lf 11208417415)) (node (lf 57728185999397) (lf 819747499614322728) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412670172895966150788) (lf 134149814779916) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7449976939)) (node (node (lf 81605370723237347941498886) (lf 107214061682734) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11142328850567594819598) (lf 954862085505450036) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13893197967) (lf 846768000148668454) (lf 13893197967) (lf 13893197967)) (lf 1117027414004498644)) (node (node (lf 1237015) (lf 6715398548333900709904) (lf 1237015) (lf 1237015)) (node (lf 1098981675319574692) (lf 122605076414478) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510288969) (lf 11408965674) (lf 6510288969) (lf 6510288969)) (lf 3440913)) (node (node (lf 8191210140627843072142) (lf 94564442800156) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362575917) (lf 1098966279136378888) (lf 4362575917) (lf 4362575917)) (lf 1925351) (lf 3178821)))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 113258154016796) (lf 29140078370853) (lf 29140078370853)) (node (lf 69823216607263) (lf 855758700152291336) (lf 69823216607263) (lf 69823216607263)) (lf 6778560549)) (node (node (lf 7379382255801213173892) (lf 107212585287704) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11611234443) (lf 783720901618548780) (lf 11611234443) (lf 11611234443)) (node (lf 128106595131529) (lf 765699907515662356) (lf 128106595131529) (lf 128106595131529)) (lf 15906676941)) (node (node (lf 1187857) (lf 105564056043584) (lf 1187857) (lf 1187857)) (node (lf 92487031301390908245950482) (lf 927847082797678656) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1744981) (lf 1044938478381236284) (lf 1744981) (lf 1744981)) (lf 1121531563521933528)) (node (node (lf 10330573011789929414664) (lf 864774695634042904) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1107989974220062870) (lf 122606552809508) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 104576584825608356753915930) (lf 15972810808) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3490079))) (node (node (node (lf 1409392645) (lf 3514795) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 783713205037154334) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592313) (lf 8707529812508821061644) (lf 4362592313) (lf 4362592313)) (lf 16577798375)) (node (node (lf 13624500363) (lf 900827138461597726) (lf 13624500363) (lf 13624500363)) (node (lf 59927477723149) (lf 1116987274044571692) (lf 59927477723149) (lf 59927477723149)) (node (lf 12249124504285601153092) (lf 8707628896098669903892) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 16040960233)) (node (node (lf 10805715081) (lf 8456503331) (lf 10805715081) (lf 10805715081)) (node (lf 33538661834773) (lf 1117004865827766348) (lf 33538661834773) (lf 33538661834773)) (node (lf 729159) (lf 801730897383931940) (lf 729159) (lf 729159)) (lf 8523735103)) (node (node (lf 972865490711134344) (lf 7379508360984463310872) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 35737953443865) (lf 14161576004) (lf 35737953443865) (lf 35737953443865)) (node (lf 794717) (lf 134156257230956) (lf 794717) (lf 794717)) (lf 3244331))) (node (node (node (lf 7231862348606289805445) (lf 3195253) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8486322024707362447522) (lf 1116979577463177246) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 97926681079912863791333380) (lf 747674507715854348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638257865)) (node (node (lf 774698310208405636) (lf 94568939520044) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062952877763625100) (lf 819754094670823476) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886822541) (lf 1098959680723943444) (lf 130305886822541) (lf 130305886822541)) (lf 7852679253)) (node (node (lf 117108257235091) (lf 7526983229984559317008) (lf 117108257235091) (lf 117108257235091)) (node (lf 93091568025196665124454420) (lf 1004380791624548364) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1827015) (lf 129753513033766) (lf 1827015) (lf 1827015)) (lf 3293443)) (node (node (lf 85837127663780156267462668) (lf 954846692342661144) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16845889715) (lf 1071979319612260414) (lf 16845889715) (lf 16845889715)) (lf 1826975) (lf 3326265))) (node (node (node (lf 40133852274697) (lf 3473791) (lf 40133852274697) (lf 40133852274697)) (node (lf 92919941079177) (lf 9150449844055423057960) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503794375) (lf 9002812825677532119052) (lf 15503794375) (lf 15503794375)) (lf 16846266603)) (node (node (lf 96216999387271) (lf 954870335466537012) (lf 96216999387271) (lf 96216999387271)) (node (lf 105015105904783) (lf 7379562420672666271798) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405532684431) (lf 1310776) (lf 131405532684431) (lf 131405532684431)) (lf 1117027413064843444)) (node (node (lf 3691241495) (lf 810727106220032016) (lf 3691241495) (lf 3691241495)) (node (lf 1499191) (lf 116009215361044) (lf 1499191) (lf 1499191)) (node (lf 8120901657) (lf 127554758180906) (lf 8120901657) (lf 8120901657)) (lf 3277077)) (node (node (lf 106113677910161) (lf 95665967710236) (lf 106113677910161) (lf 106113677910161)) (node (lf 4094074909) (lf 8560027915313891016712) (lf 4094074909) (lf 4094074909)) (lf 1990891) (lf 3293509)))) (node (node (node (node (lf 1597575) (lf 3490133) (lf 1597575) (lf 1597575)) (node (lf 88255274414891845003001860) (lf 8456503324) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575583) (lf 8560136001704948105224) (lf 12953575583) (lf 12953575583)) (lf 15638241445)) (node (node (lf 7379454317793767399556) (lf 107214061027356) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15771984011) (lf 819749698637578284) (lf 15771984011) (lf 15771984011)) (node (lf 1663051) (lf 882793497827508244) (lf 1663051) (lf 1663051)) (lf 1957999)) (node (node (lf 149534722342924) (lf 109964249792584) (lf 149534722342924) (lf 149534722342924)) (node (lf 12148170899) (lf 954868682575216704) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632852) (lf 8560036937906308562980) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 136905708339416)) (node (node (lf 10330573028832560971784) (lf 711652312464211992) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 31339772813337) (lf 11140751398) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810587) (lf 127555966140476) (lf 1810587) (lf 1810587)) (lf 3227941))) (node (node (node (lf 4630683653) (lf 3178857) (lf 4630683653) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 819742002056183838) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115624304800) (lf 846764700271607820) (lf 106115624304800) (lf 106115624304800)) (lf 16040911015)) (node (node (lf 15944059559941) (lf 89620801896478) (lf 15944059559941) (lf 15944059559941)) (node (lf 130303739125925) (lf 819750796135940142) (lf 130303739125925) (lf 130303739125925)) (node (lf 15906480331) (lf 104463537258516) (lf 15906480331) (lf 15906480331)) (lf 15973843176)) (node (node (lf 10134659219) (lf 136352529105016) (lf 10134659219) (lf 10134659219)) (node (lf 64324987412501) (lf 954876379156611150) (lf 64324987412501) (lf 64324987412501)) (node (lf 974919) (lf 855774093315080228) (lf 974919) (lf 974919)) (lf 1040449)) (node (node (lf 1946378259) (lf 7084369463003828371480) (lf 1946378259) (lf 1946378259)) (node (lf 94300641436780481642561560) (lf 15839518828) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 6241820701) (lf 9002857882564526833714) (lf 6241820701) (lf 6241820701)) (lf 3457327))) (node (node (node (lf 2617368583) (lf 3449251) (lf 2617368583) (lf 2617368583)) (node (lf 1384489) (lf 7084333443002902364200) (lf 1384489) (lf 1384489)) (node (lf 125908377215173) (lf 97865930522636) (lf 125908377215173) (lf 125908377215173)) (lf 15638241449)) (node (node (lf 918828891447050372) (lf 107213927465004) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 61026049810471) (lf 900818887963639860) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028197556295) (lf 801730904363253796) (lf 61028197556295) (lf 61028197556295)) (lf 112434528969722038816768052)) (node (node (lf 117110136316053) (lf 9150341744470226436112) (lf 117110136316053) (lf 117110136316053)) (node (lf 99517816152213) (lf 14966423564) (lf 99517816152213) (lf 99517816152213)) (node (lf 1630359) (lf 1044926379994841126) (lf 1630359) (lf 1630359)) (lf 3178761)) (node (node (lf 10551960982613777399830) (lf 900806791724777500) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 855787295240175770) (lf 78074452492296) (lf 855787295240175770) (lf 855787295240175770)) (lf 876647) (lf 3326271))) (node (node (node (lf 79791760605864921497911300) (lf 918841536031588368) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 92919873962120) (lf 900812292907139112) (lf 92919873962120) (lf 92919873962120)) (node (lf 8486430125394151096454) (lf 1098955282677432332) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040943819)) (node (node (lf 96217938911371) (lf 107214464335924) (lf 96217938911371) (lf 96217938911371)) (node (lf 131404458746023) (lf 927841587252805686) (lf 131404458746023) (lf 131404458746023)) (node (lf 1695945) (lf 15570567272) (lf 1695945) (lf 1695945)) (lf 16712130803)) (node (node (lf 10268893319) (lf 9150449830861283524624) (lf 10268893319) (lf 10268893319)) (node (lf 34638307680295) (lf 1062972117538930708) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711885001) (lf 8781496949281563050026) (lf 16711885001) (lf 16711885001)) (lf 3490073)) (node (node (lf 105563922088080) (lf 864791188308672540) (lf 105563922088080) (lf 105563922088080)) (node (lf 12953559213) (lf 93467615510536) (lf 12953559213) (lf 12953559213)) (lf 1990819) (lf 3457353)))) (node (node (node (node (lf 1335443) (lf 3359067) (lf 1335443) (lf 1335443)) (node (lf 99517145063557) (lf 7527028273677414498334) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819292335) (lf 78074720927756) (lf 12819292335) (lf 12819292335)) (lf 16443547845)) (node (node (lf 2885804043) (lf 112163272884252) (lf 2885804043) (lf 2885804043)) (node (lf 24741897609229) (lf 900814491930394668) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980235) (lf 90169885884436) (lf 13758980235) (lf 13758980235)) (lf 13503584176538449985582)) (node (node (lf 88520417992845) (lf 112163273293900) (lf 88520417992845) (lf 88520417992845)) (node (lf 16308920467) (lf 9150512912042392404040) (lf 16308920467) (lf 16308920467)) (node (lf 121510330671253) (lf 11006312484) (lf 121510330671253) (lf 121510330671253)) (lf 2056427)) (node (node (lf 88520954912905) (lf 756688306724732952) (lf 88520954912905) (lf 88520954912905)) (node (lf 31339772715033) (lf 14161362986) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728715) (lf 107764890763326) (lf 1728715) (lf 1728715)) (lf 3162407))) (node (node (node (lf 11074084997) (lf 3342697) (lf 11074084997) (lf 11074084997)) (node (lf 127005338443943) (lf 900806795349000222) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953551008) (lf 6567779557548658819084) (lf 12953551008) (lf 12953551008)) (lf 1908841)) (node (node (lf 42334217805837) (lf 92369916264488) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915460010125) (lf 927837187193028654) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871693) (lf 130851816718356) (lf 130305886871693) (lf 130305886871693)) (lf 16577896691)) (node (node (lf 1220629) (lf 783705503086903312) (lf 1220629) (lf 1220629)) (node (lf 31339638464533) (lf 1117009263874277460) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777875) (lf 8560136017098110894116) (lf 1777875) (lf 1777875)) (lf 991329)) (node (node (lf 1302683) (lf 864774697781821464) (lf 1302683) (lf 1302683)) (node (lf 16845889725) (lf 122607492333618) (lf 16845889725) (lf 16845889725)) (node (lf 14832804045) (lf 1099008059235991608) (lf 14832804045) (lf 14832804045)) (lf 3506485))) (node (node (node (lf 13355786375) (lf 3416479) (lf 13355786375) (lf 13355786375)) (node (lf 31338833174537) (lf 810740298346299432) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412670172896167502018) (lf 107761535320076) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15638012073)) (node (node (lf 43432789811215) (lf 900827139535339566) (lf 43432789811215) (lf 43432789811215)) (node (lf 61027123585063) (lf 918833288486420532) (lf 61027123585063) (lf 61027123585063)) (node (lf 12322920488879339913230) (lf 1098968479770247204) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 136905641205973)) (node (node (lf 954862087250813074) (lf 7379472327789397770256) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134702859460773) (lf 1099000914021089292) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510288981) (lf 8560136018197622521894) (lf 6510288981) (lf 6510288981)) (lf 3293453)) (node (node (lf 105014166282383) (lf 819747494782369820) (lf 105014166282383) (lf 105014166282383)) (node (lf 1126003272882405530) (lf 10738532360) (lf 1126003272882405530) (lf 1126003272882405530)) (lf 1925349) (lf 3440961))) (node (node (node (lf 92919001325703) (lf 107212584484888) (lf 92919001325703) (lf 92919001325703)) (node (lf 127554691563656) (lf 927833888658145320) (lf 127554691563656) (lf 127554691563656)) (node (lf 12101532535098123534344) (lf 855771899660582926) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 9224444023324234301610)) (node (node (lf 113810124955783) (lf 100066497904694) (lf 113810124955783) (lf 113810124955783)) (node (lf 1071961176664260774) (lf 100064014630966) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1646737) (lf 97867272749106) (lf 1646737) (lf 1646737)) (lf 16577781943)) (node (node (lf 10671546503) (lf 918813497277120528) (lf 10671546503) (lf 10671546503)) (node (lf 105015642841255) (lf 1826976) (lf 105015642841255) (lf 105015642841255)) (node (lf 761931) (lf 127555295051826) (lf 761931) (lf 761931)) (lf 3440925)) (node (node (lf 319523) (lf 105559559241756) (lf 319523) (lf 319523)) (node (lf 1564735) (lf 9127264264) (lf 1564735) (lf 1564735)) (lf 7852597349) (lf 3457357))))))
set_option maxRecDepth 524288 in
private def p29071 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a862e5816903ad39de1028ea08feb215c3fa478f8f1e39dc21947858fca1e1276bc39b1dad3c363bf877503193c2e37d87168a2b141428a4f0981760732783c5b71e0b050c7344f0380e2046a780c77d0fb93bfe65d8c61038a365a3dbc84d0f6e0b9a77ec8050ec53bee2bd87129df31c5c318855a9ccb051c7324ef7828e072a77ac78b0f8a0dea3a7c005104a1d3a779c6110bf53bc60b481909ddf04fc0e54dcb8b9610346e54eed8b9610246e54eeb8176312a774c77d0ec9205e41788168edb1f943b64ee78eea1d9a402c869100939c601d80ce832f0824738418d832e14cc0c64ee588163b32771c7c30fb516062c6858103953b863ba87de9dbf16c42e284991db61d8c3b48869109a201441684db0a5e174276ec5330a620dea292c5070a493b6e05d81168f3f141c3cf4ed988d611fa76bc40108653b562a385590e253b4e37c864d0e1d3b4607881fa9d5b15947564ecf82ea173c0f581e1035e06ac0748ece9baf35341358dd69d9f053475c4ecd84660dea437c86f1d9721343db4ec98286072a763c5bd02823a9474581909d8b173c0c081bf03d10e262ab855507150e1e1c3855907113b0e0bc857503553b062ca859707b53afe28286d10a2d21762e7885c9d7b13ac0844ebb8112379275cc08100fa008a75bc505089a144a75ac03b01a51f0e43487c29d6711ac40dc869103614f2758c86f101721344054eaf80de0652756c14303213aae3688e689d53142c2d44ea78df61c4a752c14107de072a751c06f031d3a8630b82289d3b173c74e4e9f8ace174274ec4171ba11e463f287909d371e2c1bc87c590ae1f1274cc82b0eeb215c3ba4e978daa39a273ec6f90dee17ea3c3ce7d0f0d3a56021815b0032035a705c5071c153a4e16e8d9a8a53141c2df85289d23141c294452588aa1492747c5070a493a360e58e8b8efa1dca744c1b502d2396c0eb409790e2064204ac095000e025a743c6db0dc217ea742c1431ccb14147324e8386220f5a740c31107b539fe2bd81aa9cfb21a44134e7b8b9e106c0c081e29cf315ec73041bd837a03a40f04e698aca141473447c98fca1f2273bc82f0fc539d637d8e738aee196c38b4e718ce60a62737c6fb030239b6188838a9cd7105c21d4a53852a17ea42ec42103023742408c85f10b91fce408885f0fe5204e42b881294a3294439a8a529cd3145c0c88e679022217c3b94e658a2e398e40988570efe072a730c1790355397e28386df0cea17ea3bec85f0ef939760da8dcd1cb7072c72cc78710d21dea72bc1751ba1395625285a89ca71b8c728c5730e25393e2b585d0842b00e410a479f8b7e1154293475780ee1e7c42c87569c9b18ec31c855a9c9717fc38186428e33081c31d87189c9317cc2f3805d04a1391e02180d69c8b0a342fd4777905e1dda721c0a7019d1eb631987ac9c83186434a40d98e12190a06ac0d50012036271cc57b0359381631b86791c0a09523d6c06304a9175633582dd013e0a122e9c05705aa07f42ea82370ba6175c1098e391c7d17560fe879f0f42216442d87930f5a084c2ea8e3e80c3040c030855a8fa721243e94e3f813e0b541424e3d8aee198438a4e3b888212b42294e398f561e4a71bc00702051fbe41287ee9c6b386c3c94e33897e13442d44e31827638be021815a9c5b18bc2fd4e2b88821444228460d83fa18341a382129c53012c29181629c4f1a2c2fd471980d2094a33bc04b0ced1c4638885450e3138960e181c10045388e3d7874b1bf11d1e3a380049c430bac03182990bce095270fc8551089119e22284cf08cd1ee6220860b0a22114a265c20500920d7411744bb899612ec2d4477990b21ee23aac7550ef1214622284668fcf01a42ad474d8fda2124428474982661aec10187e70fda1d243a687b90ede214418786d70746052270ec205008a0afc113484780c609423a9c753108d386e42c879e9c3302742568dfb050d37fe102804d0c4608b23d1c4a91bfd1d2e3a587a289df111c03284ef0c6a11da70bc66f1c2b19c42d4424b8bf6008c12585fb00461bfc0c1838e9c27081431086c3045e002c1904e118d861ba23e8c7a110b61eb2141c1c5013a0a8c1f982830f561f42707c445009a188c2314e0d888a013431184649c1715cc29547ab90b21eaa704cdf91c0f1e7c3a488370c85381600882989c07151c1c7475f904a1d7a700c8550fd537fe42086869bfb0814026862304551e5e42288550f2d37ee34387ab10b22102585c4ad161537e6100805705aa08da085c8690f0d042608480110215302602a8629046d300e5fb8c0305b630226fbcbf717e20b4c6014bd798062f5c16c8bf69beb18dc33686ac8fef21343fb4df397622ebc2ad467b8cf60a626f8c3df1bdf1c7c38e85fa9bdb37540f48deb837a008a33bc4450a46187c23346758cee19d42d44de9894216a433a84f09bcf15e40d64de58af206ba6f1c8290c97217c40846498c96174c3244de1837a02c26efc81310ae1dfa6eec77d10be20a26edc4a309e1376614583029baf2fc45ff8261180921c63c388690ee1169e2bd81ae87b31e3c4178870836319f42d441a78362151c0d343d787b2169c1eb4dd582f606ec0f44dd385f209526e6c5cb036a37326e8c1bf03c5373e2aa8545011612526e6c4031b9705bc0eb4dc9814a02a42d44dc782760c826e2c1fd0429) (ReplayFast.packedGroup 6 0x3eec5158a97028616dc80086cd0e4a1c447cd865d0efe29443ba839f1d5940060da81430b6e145c426880f07c6042c795cf2b08713d86776884f0f121c947b04fff8f06210a7fec31d06221bb27fdc009011d1fc605d80b5089e00163f880048ff3011406744ab89561fe27fcc0ab004520d605588349fef104c21c4ff595260e5c54b4ff3820213c27f8c41b07ea06fc7628311070e0f5c1ed82eb015619ea7f7c67905da0a627f6c3971cd13fae1fa8fd49fd3106421c4fe7872e06427f2c0a705313f8e3e187709f733ee44144fe193ce1cd44f44fdf955e2ab47eec73315552abe39f8735155d3f6e07181d49fb31cd44d34fd780e204627e5c40f1f953f5620a84389fa716ac2e84fd18216209c2e24fcf8cb21c427e6c4091f9703740ed4fc98a8e15142098e6c9f8f01141174fc5847609e27e1c23d04ed3f0611d827c9ed7037c7b584dc9f7f198438b4fbd81be07527ddc16d02d225740f78a2693473eec4d1856b154d3eee2b2855f13493ee63258f5c9f6f01b46f44fb58fe21e727d9c61b08c53ec60da8dca9f5f06d40eb4f2988ee156a25ac5131e5212d27d6c77b021620147b6cf6d03a93eae08581d89f5317a43744fa78c3e117a7d2c49f09a53e8e36086e89f43028c0674f9f82f206ba7cec1bd10b13e6e0da81ca9f3301fc0bb8e389f2f1bdc3654f95808e11827c9c57b1f1e3e462ac81aa9ccb11ac7324f8f8af63e3632e87169f1707a47c4c0f701fa008a187c063061d3e1e3c385d09f0b021c0d34f83810e06ba7c0c31d0d953dfe2a1855703593df632c85fa9ef7188c4284f798116379a7bbc559035d3dd6405882c9ee705d40d74f6f9ede145a7b8c5151edf192c41485d09edb14e426d4f6b8b1607527b4c05d04f13d9e74c8e5e9ecb011c2314f638146034a7b0c64b0a2d3d7e32e87109d3f3a7c28b4f5d8b6a051436a85169eb7010404746ef8dde1f3a7acc4b31eaf1ffc3c04f5580b2023a7a9c6e30e253d46405878c907f20fc7434f4f9c7612527a6c043019d3d2e733818c9d13109474443158dfa0c543654f49837e07a27a3c03d011d3d1600c815a8fe717a4373448189021fcc2894f438e8e1e4a7a0c46b09b53cfe321881d10713cf624e85a882fb060c0be4f3b82d206d40ea4f399d621362794c7ff102911f62d9844d08fa1452792c17b00453c7e0df81e08427084c78ec79d0ddf207c32146eb8dde17843754ee58b16136a752c61508c53a7e733818e9d1308ec1c74e85809a188c1174e658932136272fc5b11e6538fe18883869c77155438b4e218dc61c4270cc6fb04a9381611d83869bdb12dc2d44de9873e3c926e9c03d0082149a604c05f0ab5116e22d8e8e90d30124295417d82fa008a257c4af09b220143fd485f8db2397a42dc5c71e5121662ba8f1c90af181c70c48558b6e3992427c5cb1d1121362db8e848e930cac3a4428384020a0a425c5cf1bd9212637a8ee4908716f4752483f8b9a37a21a4c3491e3d17162e28e9e842b183c10a483584123882419c1ff1c7d20be3038e3a904b082470247e584c630220ecc5cb03b10c3e1038dd28407080c187430d84060c32185c203061508de0ff8236850b0804142428784020a1a144c2010511113e220844e88a3110422844538882114a109c1fd0425136e2e384da8a2f141428b45138a0a144a28cc5050a3107562e581d483b7172c0ed47318b921cc2270c5c709c1137e2e384de89b3171c26c44dd8b8e137210bc1fd042d08460fe82108f831f943e0476b905e1daa3c1c82f0f051f2e42a87ca903b216c40e482390b6213a3f4c85b0fd11e5642d87949043216c42147ff909a1ffa3b4c84d0ed11ea642b87a88f7b215c3de475190be1d423fec85f0ff91eee42f87ba8ff321a43fc47d98fb2212a40fc7d9107d1fc63ec87f08937209424d4761904a1d823aec8250eb91f3642487cc8edf21243b745db90b2176a3a3c8590e8d176e41985da903b20d42ed458f9046163a3fcc81f0b1d1d46410858e8a7b207429e449b8ff2126a002c75100093cde314823983fe08e279ac16f03af172c0eb4f338ad617462e285d08a4b15c42df85249e6315ec7854e578b9e395a3dcc0370f711eb610387ac8bab08042ea4847840e211a709c3591c2519ee104867a9bb717346ed422f840a08ba116c2050459117e222845e88cb111423246cb8a161b2a09ec50d027908a61028228845708141154227840a089a129c20704a50956103825484a3081c128424f840e093a126c207049914b6283852c8a4f141c293452b8a0e14aa253c449094d1186222846088c711142314477888e11da14cc209053113c62e684f08643082c1904dc78416371a797c1790b4d079e2e781e683c3173c0f04dd18b9e37420f1c5cf03c507962e781e49d8b10847624dd58b9e3752796c63f0e2107a62e781e89e570ffc750446f88de156a794c1d50b16136a793c01302c13c960b68e4f8ad617140ca8e991c9d3c8e01d808c9e4318bc3314f1f86860d2c69a4f1d835606bc0a78eb8837b173c0de4487890e156a78dc42103020e2a70fc39f02da39a25ddc51117751fae3438e1f0fd53c4e36a8f129e332194400c82f10013c5e40b886495371b343884a9995362a6278ac17903592a6e39a8a9a88fb1fcc23e40e981d203b40114f138b7a0fbc7324f119d1a0632787c2950d29)) (q (ReplayFast.packedGroup 6 0x434a86dc2d105c60b7c5b290a9173500d61fc80348473015411c50d989260242858c5cd0b9e028c85850d78b9a173c02c810ca1ab1ad424a50b1823a42c2868c6270c892d3e02b82e121a5174e2e790bf084d00d686b90d1169e0a6c19185cd0b9e2d5c5d58bad21aa0b245d080350f26386c3d585d30d622ee42ea8b6501460434031805117360b5c86945d3a1b22ee417b82fb1736174c5b250d985a219ac2ea828516ca000c17a90d31735435e2ce859b07fe0f7486acb57057a18365db8727175508468658278806b07f42a785510aa6150410a82110c1a37cc01a8bbd099e19dc5ba50d38c5608da868cb4f1715432e2e686790c6e1ab285ec5cd0cf218b43564b4fa1960ad45bf82190b9a173c85e8a7f14420a2c5a78a5aa17b432c15a8b7f04320a2c85e85cd0b9e1cd45408a5d169f038c5a781270211433e0da85b10391432e8658b56a19b06b40fa50cb85860afc863d0c7219316742cd83dea18f2edc5d583590e562ef2862c8271fa542fe2ce859b217d430e38b87130c9a3a1a7e9c55f1fa54306352867ea17f0c441ef50bd8b9e42ee5118735144142e639a8a7ea16f256439a8954a16b1914859c81f0f4d42c602c8104a15f173c09681f2a15b18dc42350ab80620842854c5cd0b9e02ac031810c979f103c34d8bcea147428c5d350a78af61c5a852c33b067e3502851cbb304ce2e2a6d8cbad17420b6c5dc4da39b4635cc16d8db0a14309a45ff509f8aee15ec049509d81560bac14c509b8056371284cc7970d0d425e0188dc488c7383c231804104fd42562458e0ea1270bcc14c4cc3a126330c1a28d2ea1270cbc1968ca2a03710740f7901aa1230404762508f8d860c8282ac03b023a4152846c33f06523472247c48f0c2a010423244b58ac212d20d4c575010205540d4508b98b634841568d988cb3196438a4d578082185424784629a730ad402280d69a2f0adc82f4bf58466102c6aa4bef97ea34e468b825f17dd2fd66ab825904ca2fd26abcc1104b6355a844c00d0036033a834d06904d209745f85069a0d22fa271bce3701a13f9633c8fe4a10f365c63082a91a4d421601e8092a107002400c815ca103001c009815ca0ff0974690507d833e023283dcd231b420aac6c950798c3a08aa7b7c55f1edd41de3b688308eab157c3aa50758176046a839c621045141c66e48f4ca0df1dcc3be81c6a0db37740e6506b90321f041a8506984c6344a833cd651b020a8468e50658032058a831cdc91bd6033a664d063199234cc1a18ca099930d0419f8cc8a0c736d4661834b1a5d418662b829f1a39417e30e8228a0bb010c0b1430f8b7602fc0e741d18c6e0c3a0e3c1c70b06074226ec4dd0aff15fc2e8505b81fe416607c8022a0af011c82ac0a301a1414e05380d0800b0014228505189d61ada827c0490a594136024804d0a4d161e1f881cc89b3161c26c504b8d86412630c86e880973a3c0258e90a08f16fc2965045837e07ca821c6e90c3e149a025c04b02b5410614582c8a07f1ccc575503d800e034281dce4d04a93ce605d81148f3f15c43cf41e5881607926f5c043008e149a0f2c69b08d6126479c873081d340a407480efa052079c0f2817f1bd503ae07580ef00453f9e0228fe6a073028c08350378e6a2bb281acf671d5940ce40f879c9cd707bc73550318d5613c2817c417037e0f6a816c1bf03c940ae2a38557092940a60dd817b03c5409e39a89d49cd31ccc50b47f1828239a205bc0b70fe14096322807720471d7441e50218076034280fc49909b940460a29010a03b0a2c1eb4e698b6e39a2792c17f1e49406e07881e4a033050c2b281b5012d405e20e80f103cd405620e81e69d67171c7594f058b6e05b47825013836a3a82755c1451d5512d62d9844d096940462da8e68812f05bc04b8f34902f145c40b834c8da7319c14f8d728da31b4c3688ae4a01f403c8088d6905523152808c29d053e316a807cd21187a0a8c68d500d853a0a846cc500b9b3a319c1518d729e4f001c79350098092401e310822ea00b05a404b8ea0a00701bc72747c98f9214f2248c5b30a2d121624884850ab518be318862f0ab53fc62d585169fcf18747f34fed8f9220627f3c2c3045d3f8607981e09fbb05b40c84515889a14527ddcb3f1f731ccc5a04eab8b6a3aaa74bc2bd032d2abe20a828b07b9234614885fa902f205c3df416b82d62342545c3971d8d23464688aa6934f05047f348d18e6a2aa2466c40d081e2a2a3aac7871fa50596036818c82bf0594005815e8e9f01ac13f416b9fc22a644d3816b0e6a26920b5c16b155e3f720b5c71b13463a5c37d8e730e6a2a7446888cd028616dc2098f6115223c4c7ae86d507de06d40db81b91032204c51487c10eaa1e1443081ef030207443968963071602dc0378307031e06341a7816b075218243a7879b1b893d8620990009d2f050c2db8735152a3aac74b8a909d5705b436a8fec9d2f0fd47f58a8d1ec228a4555c4170871269e4d38fe115322aac74b8aaf15593a5e4d18aad0df639cc54f85b708263a5c0f98ff10b8a3ee45494e9783de28ac21c81b507ea3c4c5494aab9fc23a5c0a185b7155e2a54555816d07463aaa7b0c1430b6e06d42048f609d2f2a647f089a31f7607cc54b81430b6e05b420b8e9720030fd421c4ff58c66095274bcff51d2e2a4a7ddc10f03de) (ReplayFast.packedGroup 6 0x25844a4846b0ace10fc0cf893d06ca16c40da85d1104e20ac08587f51b9611fc4ae863f04f23f141bf88cd12b6038c0ec50c18aa23e3c7ef4f538aa215040b58f531fbd2ede3578bad176e428c74b8438a1472eac5c5829d17413a5e05384151d2d3a0635e8bc90d5e299c8518fe90c1937d6003801101a52ede5d58b8b05562eda357c5cf0d5e07dc5bf46af806a026c54c86af175a04b45bf4467808e186c2334abf8d521a942fd46af957e2dfc3578e811be91abe1ab90c90aa2166c1ab83630d962afc11082050b3a173c1ed86af0ce6430400e82930bf643a41218426a1830d5c2cd859d07b62dfc55f80350ce60a641748e810d6a09f255fc035157e08ac024803f1bea2dfa55fc61d0c421aba513c00700120432512c0df157d233601a85cf144e28945478b771199289e01a90c116ee289a860c035081e10245bb8a96944f173c5158a250816289a85fc5530a823e0a85ec0a71d2d42e617b827ca15719fc2fd47e583fe1f92854c05d011941e602290789747185c5adc04504552d4e5d18b5305422d6a5d1c29f055a2e8a5c3cb51170e0a9c5ca4bcf8c66093a5d6cb5717160aa45d5409b96fe026c5d69019085215442a985cf0a8207d47408bce950b1cf454250198e86438a5e7cbcf03592eb604d84290b9e40640fa8bad2152299c35e8bc9083e1832854c0350aa615041ae8db1035940662a885410e2e1f4a740c5cf03ee021c0fa4db18c2e36c26fac5530b9e15048664db184ea2f4601f822a8c1b09cc3064bad975a10bc5d34bcf86c21c4c3e94bcd8c6e094a5e5cfe904a52f265d38b8b04ca2d3250cca150e6a28625e0c2e908712c662cd85992181170e39a8b18813743bc5d5403587f2026c2ce859b05160f7c01a83590b852dae1cf901896cf244439a890c96c72e2c5a6826917652d2e3198252956b017402c8300806b166c1fc859d01360a2c1ef8319041642fc01a825721460b2435e86110c66094c00b8e268fa71d043a1873716891af65d38b8b04b22e6a306c63300ba094a04dc3f90135174e31b824e8423095c5b38b6304ce09945b587d31695026e04d8baa81b3018c126409b806a026c06c82111736174c5a6825f174d174e2e785cd01362d940848123087d084612b85cd0b9e2d9408488470c662ecc5d3826b169a048c5bf40d9956a174c5d685cd042210b45b680d90d7a2e8206cc0350c1a436c06c8bb88ba700d42e9828f2152435c3068b9b169a096c5c54ab581362d92557c97912eb1cd44ba43dd880e103455a409b81362abc2ce859b07b90b665d682d917412efe3a18b918e6e2b225bbc59d0b363a025b6cabb0e6a2af204dc09b0ba62abe3068aae96d300f40484b478c66439a533cb8b14ce2e9a04dc09b155f2e9c5c5803514cf0964132825721462e6c3e98b4c943b0174128430b80ba093204dcbab0c1a026c2148323143a0b0c1858ba117722d5c1b182dd05062dd250ed0c70c1b0adc30647d380ba1d7e31982508d5f1abc5e6872317951abe393872517a1170e1858baa81b3170c16490bd219603622e1c5cd0d5e37d406ccb8b176609745cd409b97561c9c3588bb6806b00d41fc8baa806b026c25580d9013615442a0803506c61c4c1f9c75f0e6a1ccc5424035806a07141f9872516f10fce01a81c501b20fe41ac859d0b361c9c5bb82b707bd03662e185cd0b9e0364084812716fd03661fc803501660b1c16786730136170c14d83230b9a03641f987d3177242f43568b8b0c4a42ac3ce881f1766180c39986428fa70a6c05982cf01b20fcc3e9873514b51f4e2e6869b21710fce2e685cf14462a040718a5c81b32d8c855879d103e1ad45b586b116da03645b3409b81360fe401a80b305360c8c10c83f3059d0366301862701b11e66029807687e72e2c85587990fa62eac46e842907e6173c0e28b7f16ea067c09781f291bb1ad413f479b8f36288c2048a668f37103c2058a1c8ebf2a1c39f8a8887b30f6439846bd85a636c46fa8b9a8b870fe404d859b0b3a2aba255c9e50e6a278a185c725177908463938bb6826b0fe421c409b81360fe401a80b321ca0b1c1e58135175a2eac2158ba6826b04d486f809b21ca0fe401a80b3059e0b1c255821107960c2a255c3f9006a02cc87282c7059e04d486f809b11ba2dfc339820b0b9e43b40fa808704ee09fc3088633063217ea185c30b1771084635782108617436c5d64135a1ca0fe401a80b305160b1a04dc09b21be026c87283f9006a02cc16782c70ce6082409a830b163612ac3998b18895717345878b1b121a0d9c743865304f208fc1218637157643ac5e7430b81361cd41fc90e50b5e0c2c186c73f16390c2e1b28367027e1b343718f6f162d04d604d85cf018728f439a8a3a8183280439a89fe81370fe42ce859b013643ac1ed409b818243941fc8035016615442a9838b071a026c17482c681830fe45e08431177d026e1fc85d306de2dfc872803505360c8c2e185510aa60d941b3838d027e42a4876810f21de2e445a38b69006242ac04d87930f361de43af830d0616030c06086bd026a12a42dd81cb0cee1dec2558bc8a1df10c45d350ed8b9e07da875c59d0b36173c213828b07bd43a62ce859b0aa2154c2e783db071a109a873c251002e17ea872c21921c3437c87090e38e6e2a1a870c74321bf29c439a8a6ca1530bac85450dd80aa))) (q (q (ReplayFast.packedGroup 6 0x3bf476d41398272056a29dc5070a161bb229acf871f350e8637983a11d99135e29a84d70ea113860ed81d90a7214ec2c5858d09c23ac43985185904e46128e6c47b089d333e15b91149997332c667834719453b3e76781bb1d7119f633e8298a1d307c487451cb8286213a451c1790df6228a8e4c73515e5471e1c98432a38b1d0c39a8b16a3871cd43a18b06a30b076c0ec853323093dae402810b1ed513763c684dd101614bc26f51a38e86468a22dc6df0ae6116a7f8c55f1fe1464e0e091928a27157c2894f818dfa3e0228ac5610a2901ee08e807aa0c7141c83145818b7a16020f2c6f503c92a2e0b68a8a890315842404e9f8aca3a7a42bc20110ad47061d490c68aff159c06f857ea37f0d648dec6c30dd938ee2a18e3aa18b3b9486247b781ba08cc3db878c8aff11ac2bf51bb8caa1c528dcc1451edd46de32d871090b7037c2b385c508d6209c2bf880510b546d631086eca3670b3489282c6a3631be438b51af8c2e46b6024822ea35708fc13e51a98c321bb28d3c65d04fd4696286850b0641468e39a8b1c94d70e7c4244a5794ae038c5354949929209fa8cfc06d233d46862b985289bd301cc6f4519f873e06528cec6550e213b96402810b01be076c0ec85391dc9466e10c8364a3332a8c10c8a7ca2a708640459152a32f1a142595195833e09f28c9c31b21d9440610591008b571dbc3f645138b56144a8c8c06b0359463e12382fe88bb1174293518d847e09e28c5c7e910713dae06f8f6b0a72137a8c4c06f023115fe3c6810b1016209c2bf84daa30f16b42e84ea98bf637bc75451858b0617427b6c49901be3db28c1c06f022913763c6810b1016209c26e5181881206d479a517f87c6126a7bbc5451eed45f60a18516a2f7372406b4e919d2214b42b88e0ea2f3186c428517794da1ce45385175827601240b15173855a33e28b8c7d90f4d45be0248226862f053418b501d862240728b6c223058d10ae2158cf09a1733cc685482d841608241eb47f78fee20b28b5c2ff22d30c0c8b3c06304a53b360b784091d99459630d86191d1d3bd60b784091dda08cc77a5163808605728b0cc59054e359a18ac6dd0629457e02c8022862f070418b515d8b7602fc0e6501d883e40728adc063020540761fc901c809f11646e98deb209a013a2b1c5b50ac545662fd8689093a0a5433f4fab9f561f6a274c4e90ab5455e1a687bd0efd3eb606f84991f5a07328aac28b0595454e32f827ea2a3186c22f514f82f23de287cc67d094d1f9611d90f8880f08ec13b4403880e100c57f47578fca01543ab4e9b880e1014564409782d2025c79a832f1d3545362f285f70dd1452e0398194a29301148894fa98bba3ea21a2cdbb068a34f2661ccc31a6a36cc1998ccaa28f178c2fa86e8a28b0954238863709e1450e31b827ca283393412947ad84ee1eb413f513f8bd6094289ecaff08122b2289dc059020544e6245848904fe44de0268f7a88c3118422f8e0f0082185413f4ee79dce046289ac049045944ce0249114a26308641b6512f8146040a896c24d049e019c726512b840a0824163512984320b1a893cd85065e35e275fc219059d3a962448ea48ac7158c75f51258c3a08b2891c5450a8e0e2a890c5df0bde1ba288ec0590119341e88e8d06a23f177c2f786e6a23b326c0c58be4a23715042d4511984760bf288bc6c32205445630e822ea2271884116511184b60d42887c28b05fd3da67b4827ea21b2afc182510b84460b3a701c5451c053da67b4808ea2131a1405e84b2a20f036c278510580ba0242881c6210dd144061028364a1ff03740ec50fd8a8a151c4ad50fb800e00240814f518932037c0ea8f5109b543e620f8e3ea1ef28ac55280df12c943d6694900d1ae143ce22385090ab543c606280c900450c5e18b90eca0d734b46d782a11ae512468358490a1df319c2888c26a1db05cc09e4f918a8a3e42451c20b040e0e32450cd951b3a144465a407b80b200ec04840799142228c011400180f2000403d50eb9d62407a874c1791f05439e07d8ddaa1cb108c81650e388463742852c181084a079a28ac5b30a29428610390e6968f081c5a350118daa4042784c5bb1e11269e0b689a688fb158423e43dd881e0f7283ec03d20f9405e13390a09edf16ac7b74fcd868642927cdc16f1f99126e2d88f9a8887110c24d4d39814e34e27aec1ef202d20be2b28f5c842b07f410a4033806620ba412c2ed10493dc62af85ab1ee1437e0ba90dea0130d8c80450df83da3a72257c499095d436e1b683650d861b9a75cc1eb02ea06bc0de8eb8a1af12647a04cf399e610ac67750cd87f610fa43bc0bf10ed432e6648ccf064e32aa834d06917dd40ae8158de4a193197413e50c780da393a860c0dd183d42fe1e885a8a1270c9c836cd67054236327bec5ab20da3f4a7a9c5730a4d3a062bd8509088e1bec0bc855a8eab1d540eb4bb7843209fa4b0c5771f7d257e6f783da8b031df440885810e59257634b863f0d6d256e11d841f071d25263298f7c909b1594426493d815619e484948cd8b9e233408786af087e07cc01a8e81176e430452848cd813600d45db88cd1ea610fc35748cd806a3a045db8a510d5e23344b181f1217d233601a8bb70d5e154c2a088cd035e07c439a8964919b00d47408bb714a21abc2e685cf00d6022c043895f12ca) (ReplayFast.packedGroup 6 0x2f7a322c2570c89251630390b48e9b0a6c66a8c3518fa00fc4a246458c0e1912320cce9054a33c22ecc0370c0e38043a687ef0bb220f43204e078e0e181c016826b24ee1a142274e01806e38aa101c133040528263f48a0895b716fc8274a09805a11ec22891cd0a1e12a40b180191c8d251608e8fa08e931d243dc84a9025649c2411c2a119d11fb600880ce8f5f0a6c3108fc724da30d23b7c6291c0d19960208fb28c1717bc37645ffa166191a144d1210d29052e0a580b9017a28220a5c97d017e2512017d27324e20a6c6748c3505460a7c6788cd50c3a132c648802f0d2a19b467d927919fa052c7078dfd009a3dec23c865f04ae44542878cf706460d4c2ff862719da33bc32286bb0e0e20e441186d682970a6c1518cf1053e335430e84cb192200bc34a927919fa19b467d86650bce33d42888289130602e405e87b90fda1dbc0a58adb068633ba0a5c32306a6052c0998cec851333f467a860b053e33541518cf1053618742658c910a2200bc04e852b0a8e15c42b98289222a0d4c6768cef0e921ee405e80bf0e0a2512144c60b0c3a132c6488511007e2f7c1448353043e33b467786630e9233dc23d8e2a851300fc5ef860b0c3a132c648905f07fa095c74e927b05121ebc3a58e0121ba38ac670847b04e233da93dc009000e0b4416e810318f949e62f7835f20e649bc89086ed04ae013401f87010cba143c67a8bdf19ee180423d845124ef462c32452758bde1a5228dc4cb06be49bc37691dd0a364132939c29b01a949c614d926d01aa30d2937c35f200d49b667c82a719d1169e04385a690973e24425526b9bfa14aa7dfc17912b52a165428a889e9f15dc7a74fb58aee1bec7df460f8c1e11447da8214a4d3338466a825b17bd499e7398ad6a4cb30245b45259a4b21452827c04d209d429607890a4a4c707ec0fb81751e9118c628385730ab60e3c38b86310cba211a792cf250ab5137e23584de9013201c404864b0f8a498676e8516a4bf1264884525d8e6a1d0c56a525b8e6a23d292cc80f100a3992074c0f101d237ac6e98130a2fb16dc8be4f0d82823c340e352578dc6468292ac4231e91494e00880d0a4a316dc0a181c8a10342047a3524f8d361cc2926c10b1f5d078e0df817503d6078a925c17503d63c7a924c57b1d9d491e04181aca02b05d40f69014a48b037420781d8a48701ac71c4fad836a02ec7d645878172161a920c0b9023543fe04381ac880b101487f47e381e243923b5c76b0fc548fe0b98e7e9e5706d479550578986415a6dbc6211b6d48f61058207070d473630091cc9067386c3d58df90bae20ca703ce07046d3ac624c8eb109b548ee4c58735130d48e639a8946a46f1bec2bd8f310e26184c8de46c9a34a371c36485a89bcb022c6f2414d82e6053473f52358e6a28aa919c6fb1ca148c6088818ea45f0294068522d815a041a915c5b9221130260bb8c08a44f489c66a5229854e346a913cce9053e30d2806c67509ca129a737c4211cdd3dd637d8e528afb05b44d3814107ca1dc43b9881b0efa16242be81ca999739942b385ad1ee90d26690900d1ad10d16665834906890d1e1a38d2e86630cc41964db39b660cac1a08d309b6734d419a8db2a44b104c6e34481889a120277bc5b71ded488e2bd8fbe805300a42ff847b0a2211448c58646a44300ac11c8e351b89385630c86ed0bf6148470a521f8c120ab484b4e3f8df60e2a4afc4131cda05e471f86fb06223f241fa8ea708761c5c37090450c66257a90ece791e5e00f40b1521b8df6104c0bc838b0af63a9c79886131ff948662ee86331d9b1bb438a4985872a3b324c1c9830e6a261290bc3f122b948563798ef49eeb3dd42e852139e7a17ea736c6fb1cd948460348250832305b41d181908f1f0e4c3c78f34a41f1a3c2fd4ed18c221c42685c0c7019a008a680c18119e7078c76881e88857342c679842b1a01483620a82989c47388c419520b85d618cc42350ab8a12142c2cf85a12155119630a84648e9b1444715874d0dad1c6638c825300ce156a904cf1f084d481e67d8c7d05c23382902c01100120242901ca4b0e662932900c9d30e6627428ffc73f204d1ece39f873313111e9e00880090119080e1b9820280071e9c3d9823700060a127eec39d1fb947f60b781da9d5f15b47574f6d8b5a3cca7a5c059207116ae0a28f4b105d0786402810b036a3db2076c17703d603b40f04149829216ac22951fb86b6371a8fcc6130e161ba28fbc4a109e147d60098019020d46ce00491b2a3e707c421e51b3815646ca8f8c735149d47be0f891eaa3db0814103827696c744b4127863316c547ae1fb843ea3d341dc08b51d584fe09e402e82548ef3475466a42039c361de411c85d90405479e01f91e58c2e08b28ebc2331a8d44d67c28087099609da845c50d0a0e058a6ddc41b087936de1b191349b6b20643c281c69a83422c8eb4d338a6614e423f404f8ae2013a196c32d1a6636dc19c8db4865b0cb46a083271b750cb6192832d1a79478e0788ec4a3c316d41f491caa08715d42df90430a51477e27b91de85cf08cc17351df8e6a2a7a8eec6ed1ea61ba28edc05d04de024a8eccca3066e34f2845d1d918c60aa484551d985560ab462d51d79a5230f4157908aa3ab33dc1338ceea3a7393479451d18dea0dea8e7cabf0d6d3bf60a0884e9d63)) (q (ReplayFast.packedGroup 6 0x2ec27a8aa28e9f1cd43a48a2b152e05bc46a88d70b5e112c54c834d1fbe15ec77d87111da6155437b86550cb617ec54f85670e9e3e440f885d113d2259441381b5128a216c0858a8f154a075455f84a1220d1d3e39a8fdf0e22196c54f85670e9228ac2d7844b153204fc3a789e90ba220a43be849b14a70f8c7ea474f8e6a3f7c388865b153e159c54b874914562a3c4a289e88e93112c54c90df069911567c78f5f0cba1be480491d4869b11542258fdf069a1cd47ec8a930b5e1d2437d8e75153e1d3c52880731ca62aa44f4856b02863dbc366872514a648d40b4849b134b3a2c0c7474f8df62a6432e8fc90e2d1d2654c8a9702da27a43a4839f14a23d7c32e86cd0dc605ac554843f02860d7c3a78e9e8e9327a454b816d0e9229447af86cd0dc63c1c5544749952e2a644d2816b1fd61d224d2c6e30e22196c6f48a9e8e932a5c547823304ae2e145f08b8319ca01cc8968577153d0d3622a8fd908962a647ef834d14a231f44d28c0f152e27a41d4856b0c0a28ac20b8ced0e922592607c3a9064615ac54c86fb13d205043028c0f1456173c20d81810c623b124d2c8d511ae3f641a68a51075215ac54c89a50df639d420c843d02d6141c2b98e510e2e1b6436f864d0bf62afc4f48605052a28ac17f85cf030242441228f28934b0ea42b58a9713d21814515874919fa269263ec73508a929ae0b68a6a981f05ac67a434d9ebe197439a86cd1fb215ac54c88d711aa27a41f78141181e06cc0da8a2b082e10f40b585730dbe1c5c2ac86fb0df23d2454b8def0eba0e5c1a68c138f761dca607cf1315162aa454b85731e15269620e843c88ab26942258a991fbe279c22a87111ebe196c5288a9d00e615b46078a9107521814514841719da02545ff4c0f934a3f7c55684550e22196c54e856d1ebe294403989e708962a646078a29036a304c3b8810b1b962a547e48ea6982705a40c7819502860e7c55392331529303e22a844b1532105c4d28fdf1ebe29442258a53152a0e7c388865b153a01cc54c8ced012a304c39283f51819294e54c86fb0836394463e445588962a647ef84550dc605ac4d1c3f5087d115636689e70b7a2ab44d288d3119e112c7ef8a9107de05044d185730db21b7c22a8a2902d206d442781cb07fe1034207877b152a2a3408586fb157e075438b80db0c9a20d6529830288ab279c22a8a908f7f106c21c44558b9e3f7c22586cd134615cc2838a99082e115437d8e7503023b142ad838f0c6201a484891d288ab112c54c8aad082e33b44b181bf0b9e3f7c36689a30dbe1b642b98507134a05041f788d3119e2a540b68397181e156437c870b1e9217ec6f78e0114a20d343df87830eee071c0c68eaf017601ac54e8aa108aa3d3a1a6c351069a08341838279106a0f82700c39702da01b40c687710ee61f0c3dd8a6b069a2a34183829507c1303e4d28a95072e05b44b18fdf1ce61c5c54e864d0cba3abc03780950e321dcc6078bf30f760ddc1a649a387de26944d1816b154e215475581b5152a21745144cfd83de259267ac15f19292f865f0830b19c933b60f7843c99d307c421f47978f2e085263ec16b087928262d68534928b16c40da8f871dd9214e01691cc909307c47c1483d8a4e1b8c0ad48238ae61c5a3f7c4fd0d291ee62b085168f5f075441385330ba11e9620487068f33352464482d51ad11d8617b85d28ebb15ac4d3474d82da467a3a4c5af02da431a383c5bd07de3bf236bc24f01b209342f5800701dd1aee4248a8c8c8f06d478944818b661202322c06d1e2119067d584328327399c0c946238b6e472a302c1b502d23b1a2ffc1b5200917660378ee71d5d112e3a18737155901de74c8fdc80a7014c23d8077204619221a9c3bd077e38ca072c2d500ae37e407281a38ec21e92000c823000233520a4c4c31d4904ce30a8f64804b18a41308e08800300940008cf480530114937835d0bb100063208ce9054e0a6c311804d099608bc9378353186a33bc67e8c9119da181435d804d0536188c11783231bfa095c2618ea51c1e3dec84a802f19ee11e42878bdf021e1c1c36b818b00021d744294025904633540128cf70052190467482a7186a0a6c30b84cb005a181c0228fc724de0c8c1a98cef192233f4676818b0a2204cc3428148805300940148bdf053636c467b402990463352012c641089633a415388230536009423c847b00523354024900906ba30d45ef812b01aa033c26380110032023c0b181a31d1d176606a80cf098e00640b1815b089f15d474740299922208c66a802508f619043038ce9054e1a0401487af19fa30d45ef8cef1c3a04ac383825704de49c467084a90c521ee43f7883d0c8500a6320835f19fa33bc32083530a2200dc012847b0c0e33a41538681186a2f7c3a48cec804b190467482a710460a6c0128cd5186a011470e926f06460d7467e8c9119de1c1c2ec40258c8233a44118029004a00b412b8607054e0a6c66a8bdf24de09bc3a68cfd19c233bc38386290bfe37e2014c64119d20a9c411829b005218a466a8c3519c20114137926f19de2f7c7038cfc8053095c320860719d20a9c411829b089e335461a874d008a2f7c9378cef19fa1c1c0148647192220e41ae8a08889f095c4a2860719d237e43228839107a1fa43ae844f0952095c4118cd519c200bc137810f0f32) (ReplayFast.packedGroup 6 0x35aa6adc67321392b0606f8ac09aa747a42e846a1a0ee462234fc69f0bae1a823a0c74123462d12686c56f075a18123a0c7410e7e2c6a67ec73f126925fe05f80b912fd33d663b870918f131f609680d4981f02f42dc8fd31efa20a42c587fd22112f963488e2697c301241ae822694b318848df49a9887210fc09181df05de44ea0c9c561032614524ccc9a9133201bc52c49a980da01c44d44b4997ca1c8c5f34aa38cba2eda550caa115462b22554cc4b18b2096461e4aa5872e050464a4aa38e662b1a550c7350e7e2b2a54fc73511cd2a7613b8ff504fd169e0ba85a6952f09646c54a958dfa0c741c54a9182ae14aa547c15724ad2a360ba81eb21c5294e3fd84b294a305d48714a2b9c6a426a514c1810df63a224f4c3a7028a3bc221dc3f50875261637d8f8c92cb15b4751434d8b7212640f080bb1f5a1fec1a64963a09a401a4a4c207040a09e2467c5b71d91217e0708c868fcf077c08447558fce474a35dc44d1a19112e1ce8f04869b1c9c259432f836a21320edc1b501761bd47d8816f081a1e243c5877d0f8a433c784832f06760de20ebc6f71df506c60d883e080d30d347ef844b1532075c03481db152a05e437d8413071d076e1a681d708962a6435d89e703da28a40da81f112c616f40ed8a5100d23f7c2bd8aad0c3e1c6c2e488d3119e1bd47d8840d0f121e2c3c687910f8a3b2c43987310eaa2a4442f82330d320374172869b07ea2e5c6a487510e4e1c940508d4f1aa20a1c74387b10d12110c06a8eea90bf075c2258a99155a076c35d834d13ce07b451486f5081a3ec43c587c50eaa2a447f58a8c8eab29441ca8985151a10546c346bb83b6294403481d708962a641a68fdf0af61aec3aa8efb1d4e1bdc7c88f77152a36c442f8a911b8e0e544a48d5b1a2a0cd46a9485f8896268c54c475588962a643aa83f5089610fc54c475583ae3f7c1a687551cf22a542258a991cfe1aec0d38db102e6076c52880691522423c1ca8cb310be25261198a8d11ab105421e485f9a2a0ccc6a947559fbe1aec38586cd03ae2ab432d8a9d0caa076c5288069069a15ec30f88d3119e112c54c813f201210fc21e86bd07c60d841ff8a910a76104c54a83950eaa258c42f81af17fe059c0b9817711aa235c55386d90a4205542fd80231bde0ef472a48d78b6a1ee246ac395101e20643e187c12222474242fc6550a761c2c32d857b033630242ad84f908ed1d5635e810f00e249945ff474f8d8647ea3a4c5950cfd1aee1a68fdf08962a648538f91027e1c4436681d71e622a5437b86f10aa2152c0ed8a510af62ab430f871b11a6233c21f843d06c20ffc54883950e921b7c30c8aa70d6e16d434b873110d621b432587c50a2e14cc20a86ba8e930d8437685211bde0ef442f8e150d6d076e0348fdf069a3d7c32e874904f240247c9406988962a647ef834d00d23e3c37d874903b63e4a3a4c1d7155a234c4678fdf0cba3d7c1a6857b0c3e112c54c8f8f0dee156442489630df62a5436686f10e36279c0f685bd145210347d887890f22204443987310d2e1adc34086190e5a17ec1f7868915222a8423486e301762a7425a8aa680d33f7c1a6857b0c3e112c54c87550e9e1d2432d80688e9305e40d78a1d0423106421e406983ae2a742258a99069a3f7c2bd874f0df605e43aa865514a2187c46988cf03e207b44b18a2900e201a43a4825080d32944003824500c60174034822b151a03741088b490ab51d3e3aa8fdf069a15ec0eb8aad0c3e112c54c8a95049e094c306817700c61d3a3aacfdf069a15ec0eb8aad0c3e112c54c90a71e62156454a824f04a6018c02e874fa02a06b451489e7027e16f40da8fb10f121df452981ca8e931acc35a86550af6187c0bc86fb1d4e1064122838b08721b0c1aa85fb0a7637bc1e08303163219fc27391d28aff037c2bf8ee52309187e37c864d0e2d14d620c8a1c88ab0d7c83941db887a105422a41d788962a641a68fdf0af61cd42d788d711aa1d2451581d71f1e3d7c32e85590df61be437b8a9703b61adc30c85fb0d1221244b28469153e159c2e28535151e2f844f444698ab2373c04586771bcd076e39a874914563f7c1a681d71f1e1bec54b816f0dee1be432e8f5f11aa235c2d781db0bbe187c31089491b9e47540438a9f0d56259442d8aa483b71a5c39a88d711aa075c7ef834d1f1e1be437b874914561bec54b816f0bf62afc3518a8f154a102407184dd03b5075e39a8749145616bc2258a99069a3f7c2bd8a5103ae3cc4753863f0d9a11a2298c1f108ff104c21e44699cea2a7c2b386fb02f215ec2e888271056042c3fa853103e227a44b281b500e234cc76c847f03aa2a9423480db01ba17342ad8a8f0b3e40c2298c5670df605e42bd8e791e5e04fc0358f6f1db211fc5548aa508d2141c2e6855a83af294439a8a970e9e27a4298813f0e6a1d2451581b50d9a05bc2d7844b15323f7c1a68f6f15521b8c2918a9307de126c3bd877d021620a40eb85d107fe159c21e8a9f033e196c7a745318e6a1d2451581b502de3f7c5518a8f08123bb43c587c5128a1d542988aa9130a1b8c5494aa38e6a1d24515816f0b5e112c54c8be1036a3f4c2e88aa90a5e159c54f879f23be2a8c27f8aa51ea225925f0ca2b036a05bc1a688271052042c3be81d703aa0ffc7ea843d07c607c40e6896521ee)))) (q (q (q (ReplayFast.packedGroup 6 0xb8460f48899a9e36b41708c8a910f347c3848d269107297c39a8a6091030ccc67f487793e61cd44fa487585664022439ccd319c60c9c6724849810e38e241ec57b03da3dca29ec163004605dc42c452d82f215d4424407799fa01da270c0b910ed137674783630a4d135e1ab83590a5910de222800f0042056c8a3852a83ab498c81640df910221d203cc1b503b101de03b893500ee1cdc4868079116a248c45380df1116075434d88e5082a4004479872f0e0d075603b80df111601e445a88a7036a1c6c39b890d125a248c1ec88fd082639d448b856d03aa038c4728feb11e6210c789877b1252201441e8e65123907560b481b503aa1e243be8843200223ca06fc0770e6e24344968445086e24a454888a70e3601e445a8923001e007400b84d70d36239420a8fd511aa0fdc0f888d3020a21e406780df01721cbc61044d78af6111400785f50bc6005c1ec88fd0df6104c7408ea71cea3e3c2c891dd118208b48f98b6917910f6620686f507b23ec221bc0770e6e24344968079116a248c287921b11fa1bd4206816f0a0a229c0da8e350e36171c7d887890f221d4443984990e62247426b84fb0a7a158448b407980ee38ac03b890d082e216c03b807910f2229c46980b9001e007406790df1116105c010900111e6056c0a08c2680f301dc49185f10bd601e448681bf21be105c0f78e7b2036222c49a88fd11ca1ab434d840b1b7a10dc1cb83f511e501e639b893500ef24b449185f10bd601e427084dd110616b439a888709fe246c2b388890d5a01dc449c85d1123049c76240778b5a13fc48d8567111217ac00b890104aa22440f585d1111e01dc45548918b5a13fc48d85671112239c2e88827100a435c06d920691132a348f1888f120222ac79980779eb201da443c911110b105c6764883923e06fc49185f10bd61cf4482901b0d5a238434d81bf03de105c80d885d1a22238420588f889bb3a94491892d00f2138444884dd1ef521fe1338be889bb13fc26e8887122513762b384dd230e209c414882b021620143be87f521ae036c071888910fe239c44b88851f6247cc20988da90ff10548f9830310fe3f5414581b507c6457444148898be2178c444841520020c0c14586950d6e18fc32e8dcf00e6224c45d81b5108522260b48897112a3ebc46c83ff200113762b3891f09ba22244704887923616b426e888711bd224627f89230d2e22444588ccb115d224627f88911226159c2f885eb123e1cf43568905111310548f990011c6a227c44488ed0ba2209c414810b0efa2252448c69709fe248c2f885eb0b5a332c44886ad110f10548f99001110e23ac79988271052042c3be889d112b05048bf8f2a91231a5c66584ff12061cdc48d47af8e86226a270c07912463b9c27087351172247c1a68e8889c324b403c84e11ef51cae2bb849489c3437c4918ee71122105c2d7856b1e6620a43be87fd0c9613843d7872b24be1cd448f472b912a1cac42d88ca8e5712643954895912a216e1fb84388e5702ec0a1917d09661cac0e347af8e6a24aa270c5af1e6620ac3ba88290ffa105c86f8573124a4004270925f113e23e43ae88ec89c3111400785f50042056c1908f531d820fdc44a88c70eba232226ec0e30d36103c26e84e080f301e427e8ee680f3248c49684fd003a005c03c88bd020a22b44778e3503ee1cd445587af0d2e17ac00b84fb123615fc42d83ff02ce05bc48086fb1c7e0e3c7c7825106060f0421c48ef917a3a92456c8ad11aa3dea456c923117a22b400b84fd003a04142f58b611d02095463d85f10d5a320454f869b05be22e42bf84fb123522b606f88ac917b437c7bd48b3827e464203cc07911231cd44474079925a13ec27e8017112215ac49185f5003a178c71a883d0ba220ac41887f50eda01e442e8e6f1d8a07ec37680db020e10a45148ef1022a3f5438883f70c7e05ac6e780b9113901e6491883d1d3215ac71a85d110561dd4414864b104e171c0078021003a005c0b688b300f22274282846b10361bd445548b38ad61d74459814311de1cd469e48b382da467c4b28915117a45f432e8a9a912313f44918e35107a13ec2b585d1104e042c007802102ba07cc00b808f112205a47de885b036a2272448c8af112222cc037814317b53e1e2ac8f8e9f070ffc7d74f7b8e861cd44884f59828234f447b4f5182d206d47ed4937882e4002496c93712591ebe2d881b501be13747b587ae9e530c841f049378e6a24da764c5b11d9133f63998cfc915b03844564ebb83d605d475d4f0b893216ec8ae80bf1eb1220677888808233038408c4f0584aa4322778c06f00da22f2703c2f9020d34f6222813f0286381c4954cc99a7a3324195833523b13bae39a88e49dcf1cd443e4ee59d12229a763c56712893afe32d80909d4b1cd445c4d6b9ad6348a751c5510e250d1e1968ea3068e36ca751c32d067a36ca74ecf871f5d3a6639a890099ff0cfc67f4e898e6a22aa733c57b1f1e15644244e358b5e16f44534e2b8e6e24d22d3c1eb0b4d20f6222800f004215cc2df883d1d1d389e0da8e159d1a3bc2704c5730df643ca703c5730dc614aa548c6e3152138062ba852687f70fec75f4a918aea2a4269eccc921960ca41998d3c9bcf09d48f34dbb83de36ea492c6fb0b9e0604879492392461cd44924dcf8ace3b626b5cc5d053e) (ReplayFast.packedGroup 6 0x2b9a04bc6f5081a025c77e4b2b965a1cd459551d185ea211a54bca971c1e13728bbc15520593a461e483c7015e16a254bd04d152e444c74844ed80ca15242d484ed245927f602291e4937b26f44fe898e94c71c441a2499d8e6e285a4cdc99d074e0e4c4cd499d94c60e5c4ce4d9193821cd44df4d79a38a2c52542ccb31b220cde19b8d788e771cec5424a6f8cba0d123a2d17714dd1cee3a2873b150d47362cb83dea3970c9c1958d2ca07340e48334f8583e23e12830d0611ac946fe83591bf20cd40e68368329207146fe195906ca367001c00880d6a04b01543149024a34704a421f519f984e2f4c0c58c5880a700b402951979b2a317c1518d6ca32309c43199166a313458417f5185825a10fa87ac06906930d2487a8d29054a346a87ac349055643d254fca9f00d145fe6c28c59055e36328bec6b7104a09e28bcc2f1087145ce87c80689f0705a4489880f0872042c7c145c38b66170a8b0c6ab00ee2afa8afcac3081e2d020e4d013036a1e243be92510392050457247878f0e01e2893d12722be32ca893d12722bf457c19d83291af5457e65a83251961451e5d58b5705462e8288dcfe72236445289cc0190016035a81cccad2072327a66fc34319bd44d69138068a23700fc09851118026001c0b151098002029c87c40ef9f1203ba836d06d1a3d441e1138be1205900060008cf8a1f333548b98c34a1ef0e7c5fa5007807e36c48038710a1e732c4660832b196543be0a38141139d438e61382a71979433e88a8a9a9fb7258c7474bc58df63b541c74ba79fb60a8615082ad24510a8661e82a118a92e965e28b51174e0c9c5d24bc5974e2e2c19382ad17894236045866104fd328e0a08ca2866742348678cb3066635e2867c33f064e32c2846cd1f211a327a865c0190016033a863d15d1bba461a85fce73012941960049064a16b029c72350b3833e42b601e815aa0730a0481c509d82f238fa84dc34b196541e630b84ca99470ea465150778c423f1a82bc2711ced413e01f82269ee311347b85039a0da0cfc818ccad054232f23f9c5dd0fe52976145806894ab05a42b588da94371cd452e479b8f36286c52a502d83e202040d3431986321b2a811cd8b04ca349a472c8e51f61405639a89e49f4b16fc7d2500583e2021c89a82770c2e09f27efcfdf1c713fd60d68fdf834e05d40fb4fdb9a5235c414f8c629fb31d541c64fcd853219f40e185a89f173e2c7e68d83064e34b27e6c341065634727e4cc570656319a7c5cd911a3e0cd46bc4dc5830210947c54ceb8a9619d473e443b882e10ea66ecddf0a290bce179805909d60494083c0ab020d1d5e30182691b89098e13182d7004e1d5a61cc001187233ac14f8cdc9f6f15cc2ad42c18c3a0b042654fad875218127d5cfa1000e40e2299c77b0a664932322c141075219127c6c57b0c3d3b9e6db8ee69f03157c7894f4584860e3a4dec147028226f2775c0091e8927f60a289fc9d4f3bac7534f598a8e3bac76a4615a2ca1adc30a86131d1d1a863508ef29e57002c0484ef38b621712778c29b0d0d3bae30987169dcf37fc31091dc9d6f01248f242e19a920b846cd4ea5858e3a7680780689c6b0b241a480689c5b30041318d969c5715ec7534e07883e39b26ebc755071d370e2118f8a9b7b077c09381f68a9b152c2a6838a943729742068a1a9b6719341a24dad857601a2697c2b700d11426104850b0a1234ba69ec3c1071534be3398ef29a230fd41a242b3856601a267fc3f91531338e31b82f704a9334e1398a1c99a309bc50e4ccb844a01a2655c22300d13206160806898f70fc40344c33843201a2020c04122f11d0609582ca868b1d041a24149808e0522614c2cb00d13086021908a97b7141c286803d06b6058a5b4c03b0a121434051915e96c314fc88d4b1d85de1f9a54fca9f163a31541528c5a963b0abc1538d68953f318c6b882a31b312a6e8b08d8c952f383c6db8e8e94c3186429d48b1802e007408147418e021ccc3a0484586620ee466445c38ac23ada1a2c3450b862c72276c5cd0a9213b42d443458e6e1d02198c345108a3f34652834119a10cb61988db306590d1e009801902050cc61988346908b0d147e68339067a32aa3a5c74b10891f4610a88b11b850a1633582d721ba1f44142492b87a642fa37ec6fd1c5924968778c5e9247316468f829f1acd239e77588e688a311ec228491d8146048427580631c0d246e05191b2832315bc0c849178b72497a307c5ad1f6d00e601c860e90af0a9c42b49158242415a489c56522f9240e01f91da92031afc8fc48f9858641e2057c0af21f119f6057867c88b716fc22d48ef89f201da04bc397012d092e91e824a816f110405b48ed8b72465a230d13908c1215e334885691d70d74024815a91cb396478445358c6609cc29a860c91c31be431990a691bf17742f486f90ca6208c37648db8b623a7246cc1b50b0d234e123838e919700ec7d048c9936a050c4fa48c78e3a3e02460cd41059e01a245ec03b014e04ac06748bb88aa49aa17cc2f9215922c63048dc488bb16fc22e48af915e375c6a388af915e2ffc1318d8a915f098412f8c04915b22bc4568d1f04c2349a457cd131a8e099c6a648ad84ba2a5a44fc3771a5d22763398e408c17177c305489b985630cc1958c28912f182484d48958a9a16a2445cc4b18ca)) (q (ReplayFast.packedGroup 6 0x2b240708919155a0fe464449198172045c3b18765100a1df42c381c70b1604fc7a08f79164d1d9e18b81750b9e074c49380fd01ee03343a1825c8bdb0c5c0df81750af6197457c89491b85097606d80770af6212c4988aff16762ab401180b915f2054c5438e39073601ac042803f00f62d640898b27188245043b38561189e1fd412e8ed887cb112c27e8a8d01e6078c1ff88e30b4e17b439b891923ce0e4c1f281470b6e1d0c36a8a87159208cc7dc8ed692331d0c57545ed80ee07ac0ba857b1d9e39fc2f68ebb027e3dc439a891891c71cdc3a18b308bdb01dc2d3857b1d9e17b42f9893111f6238c45f89210d5a1a6c87a507595fe2a1c1198ac898631cbc618501180e241d266eccdd038d232676a8d008897112c8088737119216dc1f491e30aca48443a186fb15d61b541d38817060e3c6a808c44b0e6e478c0b6839d0e864044575444b9cde48448f4873723c6050c2b2844b0d9a3d7c524c3e90e862b245248a86a4231cdc8f351e98e6e10a46808ed50d9a39bc8f1844b23cf1d0c57f51e38e86274a8efc39d073626828e9c4b901a9466e14882cc81e703cc9254fe1a25a351a7ddc1750b9e15ec0f58eb91f7606ec7f049e995d627a452651839fba0e32425c989126224d475c8a4c862710941c5838f06260914425515f82ee01f40d74fbf8df63efa87ac39b1b1d381e0bc8e069fbb156c72692109fb3040449348c9828e23227ddc1750af61bec9148e79243a3aec286813b1fb13ee63ed87dd0f86192c93049e9836a15941f289e89cc7398c28a4f01848609e2770c3110df615ec0bc838d1c7243fc4708a1c9d271bec0bc91e89a0306fc2118cf2966f10cc3b58eda9647177432b91d488fb11ac23e4afb98ba319416f8c4a95f3054c92349e993d23a2c77b4ae7853200241154ac599123a4c6b442e185c23222561c03b240a0342553c0e105cd2a9625c84c70b512a0e16490f494a72e9c6144a499fba3b8476b4855836a3bdc2998854948f0e6c2194a13827e490a504cef71e02471a32cce87118e19642fd492981c2137a493c17524a910ee39b8b40869b108468041db87f2466a0b2c4a10cfd025e0b281db124e025c86f8a4883b7249c0da809708762cac2dd892915f6291c4c18a8315ce076c504834d14262cdc3be88290b8a294a541cb2b1fd61cd4504cafb158a0d345048b370ace294e27b8b22948f24a457d81b503e210fc21e83e307ee0ffc0348f351cb24572494d21b23cd249e04b90df08762cac52381b5154a260c4938ae507de294c57c88e51681249e86f8a47036a249c4948a5315f23ee459f857b1682187c7f588e515860fc43938725154e2c84541824f1dd308cc6a88b359a9e1a2c7434b218cba08648ea4aa5812e10ec59581f114a62be446a8b4115861c6c27f8b2103ca2cd2529d21b1f75284620a91f2939f05dc0d749cd82a640b23aec1f121991a861fb8fd483c3001c92941c9817616ec24c81e114a5025e04b81658d42284204bc097139e273208dc3a902c9025e21d8b2b0236025c20b8885130602ec7b6882b10621dd43b681c915f61d748008ae68393479c7628e7501b6460c5914097823615ac21d8b2b0b7607245248afb036a25948e9809715cd259680083ff14a907268f1811b88762cac0e4841716821ccc59f8885130602ec08d8af902da4004572814107de0e5c0e3877f0eea25940c68b2100d601b432d8a8304fe44dc7a7411b9cea2c847fb806f0235072621d8b2b0b76291c0da8ee9130607cc05d8fb9167e2d040e48af923be239457283f115490726494892712be072446a915e9dd3291c7748af923be2b948008b41082a1c6c56183d90d362cd28efc707081a2d02774ca47036a10ec595841320022b9421c83ef07ee01a43428f0b16690f6e2d185a507b52cd627c8b34954b4334034443b895210ec5528a1121be291c0da8fb9167e2d0490d8af9081a1c6c2de8f3507b21e243be8a1315861a6c27a8b34954b12a421d8ee9142227348ef8a4710ba2be449b815f154a2b928efcb4113462b94383915f081a084457c4ee99dd212a421d84fb16413ba6254843b139a28447748a47082e07bc4c1806f0872046e1f183f507ee2b9403481410172046a774c1d323bd046e0e38ee9023548b620c8e3ea453173c4518e8124913f7e0458fdea41f07cc21f4b238e6a2c8a524c73514912bee39a8afa95cf1cd4573443b88761a82903cfd124890336080807708460fe4066882d1f11442e344920e819b0fe434980cd221547a691b838a887710ec8e24b4389e201da21dcb2b0876479c90d90df0b621cd457d8a4902de2d0c86f8a49036a105450991f30ef6260c0858fbd09ea2cda5a1cac52302042c41385c509f62c8a509c4151faa47cc1f183f71306073405c8068887710ec350c735142510ee8e289cf087647a439a8b4310ba07bc4c18ec50df6036c73986a1164547ee34986b6a3f317747fe8710a3d310ec4e791e3882640048f151e78e6a2d0a8f1c73514922b9c0da88431ecf1df44148e5e939f1cd44e7443b9656471439a8f67126e10ec8efc4fd03e547666f78e87063217ea7b3c9cf15f6284c5738f670eb92cb673e8e72887747148ec843b0e6a057c59651db8172071a8ecd1d923892d0e39f8b42a3b31cd44d191d3939e2bec5248a1315ce15ac0da8a8a965b273c57d8a13154a) (ReplayFast.packedGroup 6 0x1f843f287430e6e0fa40da8aeb13a62a1c0a083a70b7a3c4403985848fcb15cc4c247078fc21d0c201873715d61c1c4e947e18e861f723efc6831eea1f7a076c6e301d91f7e3a180050d060fa43ee86e31ebe1cdc40b47dd8e6e29323edc15508b903b676a80ec8d07026c34142cb844a0b2a3b5ce871ebd1a0e214857d8e6e21a2236c2ed0d59116e8fa8dd48867083c61e40058e6e001212ecfd900ee15cc37d817508420e2c18d838f0a0e173c2ad8ec5037e3f646e285d90eaa02147bf417f8d362a9a076c6e301d9045e6ab8714800b0fa400240ed951e055c5488e391aae1c42002c09b01da045c3a1800480cb3934200400582fe15cc28381bf0b9e10a449a893115fe1bec0c0885d08423b142ad81fb00ca3c6c1c7831b063a39342008b31000a3f7491986df1bde13b42908fdf035a09743aa44018a0e116c2df8def2425045e04d80ed0e86045a1cec0e11dbd045e2be817f131202ec1ce843301b6001456484010fc21da408b440188023b5c8e38a8715d600de3718f5e800b036c0ba8989017624cc49785bb02fe15cc7ec8b3b09321f6c76d8eb10eca11b43be87fd1e12071c25984b1037206dc3418037000910ce1ce81751312074c21481d5124e0ffc5648433164e13dc4c48ac90b760dbc59d892101c23b6c57587690fc2471a219c931126a15cc2198b3b0fba2a1c808876b1dad1f762b98f8f1ebe187c2aa86f70dbe17ec35191f6886703843ed439d931202ec21481fb13a60e740b6843301b61f745648401166d1f7668081010ab239cc2548500886726242b9842903aa3c7c1ff855908661f743ef877d0eea071c7578141164e2bac32d86e30e1d1f6e24c80bb1e82201c406877d0eda071c45981148afb1d0c2be45d9829e05547c4457d82fe15cc28381bf0b9e24d44988b3108b616fc22c857d02ea3e3c2ad85d900ca173c0df8507126a24c422d85bf08b215cc0ba855b09ea39cc30f84768bb326245438a8f15d613d459d842903aa249c1ff8ac9238e03843f084fb0ed23f5c593457d9662262421481fb13a60e740b6857d01b6274c59884fb0bb22c9a2bec4f51676439442f8ac888b31be473e8def1e79090e22c852a82ff10a443440ed8e6e13f404d842910d21d0c0df85730a0e173c49a893107d2224c0bf81750b4e07ac54681e301da41d4896885482ff1f6c57591e302820e9c59883e9126224d4214921102fe2b242008243150e41d45248ed71dc63b72121caeb0ae6090c366857d0b0b13fc593457d8cba05042b689a70ee21dcc40285810d021adc34b84f91cca2cea121c65d15d646dc3878b270de215b454585850afa11ac121417f8ae603c42118d010ab205fc3f28ed50e2e3d6436c8b4b22191f962b9865d0e1e1b6436f8abf1bb20c0c78786b68fb715cc73792110dc61f948f1874302da3d7c8ef8e6f08522a1c1f488c9159241d42008ed70fb61f7c3e187751dba0dec0ca86f100e61c3c32d8b2690d347145a0485991463a0442c4855837a06a467380230772212e0a790ec8fcb05d40f581571cfd1d9e742886888af115c29542fd840e082417e46598b6e398a2a6c69300d10ebe03b80ea816f0c447418387224615341488e4d2141026e3e98737075e02dc04d4519877634f204dc09b0fca146432c874307d22bac36a8aeb1d36215232cc1790df606d47df841f07160c1c3a183e915d62a1c0a386d51dee0e948ab42418d6a230204dc7e502f21bec188838d01363a0470385190af610a41208fdd0b6e10a43a1865903ee2df232cc3e902f239b41ff8e07036a2b2432c80790f121df47778ee08cb3038c121c4f9167509060bc86fb06220e3418b88a30af6197457c824104861d9c38a8e25004619641b086e1052e37c241fce7d21851f9628c83e90fca1d0c40bc40315fe2a1c6e6810b0fb6291a3f2d21107d216dc2148e5d027e3e1c3b3c57b21fe07dc73f45ed8df21bdc5f245198e86293222fcfa7233a117a1d7c0b70a321cdc3a185b7150e29344e983af036a0fa40a185651c2914663a180b70e6e14644f491e28a3317b45268e9b0a3117b63f28a4d0806146652691e113a511a605d8cdc8897197427d846887cb45842248ff300ed0e6e05f897a816f112c28780b71cde1084749425d8106416205bc3e50896097439b874307d22bac4c4892f15fe02dc5648927084603f41cd8aeb15fe0e4c2bd8d8707d22bac57f8a870daa143c30f82530a321584593865b1ce61c4437b86ed0c4222b228cc393028e16dc40b83771a8d02de36a8393028e16dc20091c714121f747dc81b70efa192c2c08235038e146446b8607016d0e6e32e850f124e3e3c7af86f70dda188430c827903a21ada12ec44b0e6e143c3b3825d0e863f642e083170af6074c598884b15fe0fa41cd8a8715923b5c3f08769202213dc593439b926224d418b81750af62be482d857b126a197449881bf1f1e187c7af8e3b0a9620fa12ec74300ee0c5c0ba85cf03a616dc57f83e91232249c2f680fd01ee2a1c12e839b07f2361248cc17503a62464490476789ea16dc3b38b590e86246606d831702ea15ec2e781d310962bfc5648b3b07d2100448c80d9150e0e6c1198d5503be339248cc57b0cba246455683f904322c8413c8ba91c992d663b3817503a616dc3a18921862e15ec4258aff15922cec1f480e112422a1c1cd8c869243))) (q (q (ReplayFast.packedGroup 6 0x313e31b8cd0981342e421c4ac38e6a2cca316c62d0c2e198a50cc2790c6e4752236c6790c6e11b2471cc4f04fd0ec612b832306b20edc1d88d7b03160dcc600826f1a911eae2568d948ea700fc85445d582fa0e322a1c4ad09123652217cd991b3610bc35b89590a8613d427e8f0f1832175454f8c5b0cb619745d48bab087e10e458e8c890222300401f8de7012a02440d2819f18121c2c79e45d58952193432d865d0cce2e8c261843905360ad46ca8d851ad2181c34388410f56175464491d11a921b9e31586e68a8710bc6cc86b7091236542a18c5b095a3b822a1c42f12b21adc32e865b008a306421f8439025a140456180d10146376c2a185550e26105c6db8f7f03e51d164718a188dcf12a43338ba309860a6c15a8d951ad2181c16b868710821d4c3d580030baa097c644807b18010a160968099808a34e406a80d11ad20a6c04c828488a700b422081ff10d235ec1b982390f421fa440e84530d72143c373473b8e761d1211bc62b046d3cf61e583689e1f48e44a1404d808a013426947d181561f42784c05b011a067421f4eefa3862c12771c2911cf93b86503873514153b7e4c8873513253066060899d8e86267250ccb0d0e6a2c224acca190e7e39a24abc2e908262f3a4aac95712b21ce44aa4c1597aa30642568c14953f0b3454f47b38f6648ea76ec10103f13b6e38b85430c793b6604880950af6302275dc1df03f129de72e8d5700de1cd453b4e5d933e1cd44d049d1a04e2742279c2710d6d10be2178d211cba13cc6a48eb184b2361272eceb11d762302279ceb100ba3974460803b17522eac21782571c6a029c104808d012215e42798077004605cc7269141143a0bac1748cf11baa3fa40fb4e5d9d62230475d88c11cba3ac276bcd9704ce3612758cd21085e30041328d84885f10bc6008eb10536230445e8e349d7704a46784eb1918210bc600803b1b32366c3338d211c6a029c09580d10f2f182425484c30d0e1e5c6ca4e5d80763aea6afc6270c56357a217c42f095223042618d211b32366c6ca86091d62365c23d8e5c9d6338d4460842f0972131c5d58ba9095234846cc8d9b0cce225c495907b0e5e279432e84390689225e3049099112d1f46175915a885f1adc460842f0fa23aba71bc2091bdd1f4602a81491c6a0a6c6908d9b00561f443c98e1b169e434c64482df1b2638dc678442f885e3abe63e8cf0885f3ac46a48e351d5e0ba421c8d851b36364c397842f14e13abe31982511d5e001c75dd0531c6938de1778121014e077c71b4eb180d609dc32e86511c6a0a2c753cea71d5f04b46784ea79c6a029c1a28439082640f412a4e9b8c42458272dc05d04e6396a731c6370cf213ac3564e5d90a6462c86847eb8fd6214a244c4891c1d396e01d812b21b1186e30d8f649c2b2bc455d823314d9084e30182129c13192c2e14dcd96122c542268b048807100c58d840d15e1355e0368d569b8b00ec88e4d5780de29d26aaca0b089a281269ec947017a282a681c5fd0edd33968188c9e87b7127490683da989f00ec7b44b7d8a42385a5acd04f044e01240d34767a0e61d9c11347a994ce3f72136c7a904d92d0e2f0927492c715d47428963089d2d061938c56966f04ec82e4b2b9cb63cea560c0dd15812afe1de83c3071529a6037806d14d12ab6290809a954f0ea41cb8a6480cb141c0324469828611a2545c3f71fed292607090d691a71bfc4694a478dfe3d120bdc17b037633ca504c21d164527a6043827c935315d4896493398020444644469d837e370a11bc23722e21a72497c8b301461fe413b439b81720e6a494c0d50b7e418a11ac5291c1d05c611a817106f516ee2db85bb165524860a186589233453c3aa47df87f22f9410c828f0591096e12d92208b3f167c3ef48d98df63a9a228c60108a122ee5f088ba84070ca410143e5888e0f92465c2b921691d5e015875686331c7418c48b3823a232a44ec5591eb10aee15d889c90d30d6488b47db8aea1f6a318c6fb0c61217e2f4921890ab02ac4d447df8b264032101c25f0405146e310851a80530afc01446d7840e1b5a072c09f01c90a2630c82888fa716f446c479f8f3e0d84292478f9bde2afc8ac43158e3a0c52383ce4d231103a607882fd01d11a0e0a791928c830a4433f45858d3624a221dc1751f391016351829102c9001600287d287d33abc59243e58bc617d41f243a7805e01a2165c691059503ae22384491685026e6f781b10bf50016002809b01d61e3c3a183a7085207dc21d87dd035206d41f485bd0b0a39e409f81cb0ef6042c20286410e6e2bac54383a519dd19067df8b908b0b15cc4c285bd036a0fa439b8aeb13a6191454343a78e863dd421d41a98e6e262208bc57b0dc6055c5478a91034e3e4408b40eb800a1a0c3ef85850f1e1cdc1d380eb0e860fa40bc86fb036a15cc2838aeb1d362b243f28a87074a190406d80e3167617347ee838f071a0f2c1dc879881d70e9c7df87430df6205c0bc8835114615cc5758a87074a03ac20f87071a0503ae0bc83ff07161c1c18d81a901d621523c7c7370fbe16143a183e9036a100c57f878f15d521561c7838b048e0c743f0470782f2107c1c7838b048e1c1a41ac0770b9a3822383c17906360c7438387e0902f15cc36f91ba8fc3458441a4707824603ac0aa81ac8b0b00143f043a78e0e) (ReplayFast.packedGroup 6 0x1b9e13c802a8c1329bc01542df84ee00aa04cce390ab2429a02fc47b24ee214a015c02b0132123c04c86090d6e0b7c015805f21721b9c39c803f14361d5c33c90ff012a024485380171f3a1c423abca9f189e1e6239cc6b7118238d405390210cf213ec27a80950d5a1be485346e78dce02543d384fb0aee408484c88c08c131acc30446e7887215ec84c82f11c69182616f802b00be4384247865b19b6025421f81ed1faa286c89d82e081cb00fc88940259b3235246cb8d85191235a42fe802480ab2eac5d48d7880570394015805f05be1c04373810f09fe13f402a8d491802365c2eb86291c1e1822373c09900be00ac07282df216e015450d87011b3235246008d970c5217f43218839104218243738f3d18b604446788c8904b610e2373cd991b2e17f46a48629153e35a43cc842f0cd241447d584a91de118264608e351a423f9414d875680ab017c01582df0e020b446cc8d491802365c02a8d028baf36646008d971b2a17f423d802d20490b7e02f83f284b741443f34237a0a20bec3f340e58d6e00ae0158d488133017c870402b8d66017c12c802b013213f427c90e119d239742de82591b3230046cd8055046e00146c2843f01ca062c0f78c5b109e150c50f40998056096c02f8098850b034410bc4f500ed0266870865b1802366c6cc8055046e364c12c8d85087e026454f8c5b216e044405d80b919120bbc0ef8b1d143643ec27a91e50b7a29e450f919914e606d4903402b80be230471a80a71802348401584fd05be0324757402b9b3201546cd82371b2634843048e3511823614015821684b71b9c600825b0d66366402f8259000a13f427c80e50bae316a072cd9b0c56043c5d189fd050a048469c90cd191235a41808a5701c91b9e600825b00be1acc6c280551b32366c11b8d930e7610fc04c8a9f18b61b9c27a8b1d191204444aa46e79b32175e2a18a7914f61ce453e4099813213ec37342df9b3218246cd84fd0242035c644829b14562d3a11bc6670e5e0b7c11b425b80be38d44608c011b0a1cec21c843f1b323484304802b025a085e30480a701a2033c254829b112e175c12d820386e636e2015c02b008632d419f82170f26080c6dcc3cb1af5121e385870d090e3b626bbc29b019d017e6a48d7704c2017a247c12f087d09860978cf080bf35246ba8db900be2ea45d58d77007e10fc6c282611b2e379c32d80951db203b40cf870b012e123c4504db99aea017c6dc8a9f1aee42e48768ba9175600fc30b8db10cb6024476c80171dc536e602f8d751aee42e48768ba9175600fc5d186170cb60ad403d80911db21e6400b8e7d16da1a94180405f9aea35dc8768ba9175600fc30b8493012a0244790805f1af3430c6784d779802097c6c24d759a923ac46904c7198a231c412f8bd49ac315cc2bb8e0c9a7f05d40f44d358cb62c9a698c5b70abe071c6ef85169437286c52d4ce7a14e42fa5c8cb911575336e2499204998b1c5c2bb8094994b01543b740619e4a0182083c063020d2c9e5938eee986f152c38b40258e12009260dcc1b0c521d5c5ea4c17986e339a606cbed1a620ca46524bed864e0cfc662426784ce34fc5f6826b1a69099e606826504ce305a606cdb904d23032126c24f049a1774003822a8afb15f46bc4c37986e306c66d4d5d83423f726a2c6270ead306e31486030c8640cc84b4bf99cea38ec278850097b3187c12a4b27a3861cdc59347578c0609a478e8756977f2fe460d82dd17b12db65df8b6c99a3141c7db42db99a20b6c6b082d31aed33466ba8dc105ae3572627c07b09ee3d2a16dc2df05b635122e9c4f10e561402272cfdf089a15f2217c0451a7203540688d690536028c3348e231911096660c842f04b2139425590531b2e361421c826105ee3522272c4e512b210bc12c8c191b3219746cb85fd19a11396217825920f6306212cc42f04b2139425590531b2e174c6c247ab93f61cd44fc45d384c209ac6a48c4f1801139612c8c1912b2366485c842f087e3d7c21c862109ca316c54f867921ea174c70787ab1dc1174e27e84f50ba5139612c895918323d7c3108439087e2ea45d590b9085e011409685d30d4e1a8c27a84e5003a03422e9cf0f20c61f9c64480e1141a1cd450744e59cfa1ab42fd84f509ca1b0485485c1245e16a212ccc1912b210bc69091170956361421c82590826174c6a451178cba416682c8438a21b07d46784cd19b2e1c0412b90d922f210e417d8cd0a1ff3fcc27b86aca1eb258427b80771cf933466448d490f32015c3b74a1999a23ed450c49339266316a876cd9721cb09846c250d984de3022869c99300de2812868c41703e5430e0d2819d0ab542e610282091c6942d609690cca1531b6472850a188da432284cc2050d5601dc35286a908720bc454f8f590e221c4c32a8e7ca0f745e471a50759e6207ca831c9ef20b71cd44f650599c6a0bc42098a18a0a71acc217504f84fa10e421f81df22753a6e1028e9a844f2e8c113822b0dc21c4281ec8df0e2140c64b5873512d1409e5788ad31d562c5249dc93b12731cd449c500d9fee174a7f9c5770c3d3f7e777844d1af13ee65878b138e6a2c4a7cec6211cf93d9655781a98e8606a27acc2051d0e452235dcd790d763bba792c5cf1e493d167bd8b67926a1cdc5b34f3d856a3f92668c8e31e622862585c7091615)) (q (ReplayFast.packedGroup 6 0xa6c116843f0df61efc0f9857b05be2ea43d4422d9542366c644841305c6364a0ffc0251c6a2f040dd41e7980232246c28d951b2e1c2402941bb83760a3401281ff04b20014116823709f213fc27e846d1c6a2a7c1378e0f123a04b41a287451b2a3f7c2b989850e2e15647bb920903ce443211bc22d03760a340ff8259000a009411b8e63068a2abc177826f09de24ca177ca19118108de11681bb051a07fc01282071c6a2a7c1a28f451ebe33c431081fb03ee02d42bd90a70b9e078461b8e7d098e06fc33a422d837607fc12c8005004a0bb471a8a9f045a13fc27e812d1c1e0d143a28f5f1d361b6435d422d804a06ec0ff82ed1c6a1aac03b86a5051a081c1a28f5f19e218840fd8e7d214d06ee01281ff05f218dc12c800503762a7c176846d143a13e411b41bb804a07fc31b81bb05da11b412884f509f207820ddc02503fe18dc71a8045037613e427f84fd1c1e0bbc12786ad0bbe08b41a28b270e8a3dd417dc4e51b290bce6ca847b1b2d0bbe0ff86a5004a06ec477828d05de38d20ddce35004a07fc31b8259000a0bcc50e825103c206ec60042f383fe1aac03b86a5004a0a34177c637068a3d64388428d8d6607fa11cc70d068907fe12c8005004a1adc31981ff118209c430b823909fe13f4331848921c20bbc146875f179e001c8f28f750e8a3f7c6ca428d804a230413886330c2e198c593828d0e890bbe13886330c2e198c3068de7025e240c73c83631c550a360128a9f118209640028c1500e636442bd828b04eb185c138822b000e012478a8b4a8473009454f88c104e2482c12c8005040608de4998aae840709c4249803f220907fe35b8a6f0d6e09d4101812d09fe009472d863304b2001433190e103fe2f3c7978237164d07fe01286b704ea18cc10184ff0cc604b472d81ff214a3cbc88641ff83fe009435b820309fa34e45a590412365080e35b8a6f0d6e09d40128259000a080c0dd823903c21d7a13ac655068908e60ff802504b2001435b8203241603ac0538e5b0c66081c0dd80d503c203441468b4b00861bf42fd850b19e207ec0fb81790b9e121471c8662837713ec87081bb155d080e72d8c0083ff009435b8e5b0c66096400282071c6a09c4022861723ca42ac35781ff09fe04b433190e1164e080c11bcd9100e63002101cf2f0af63ddc38c41ff8d6e38d401282711cb618cc12c800503fe1d7c42381e1155e13ec5b690e1164e01c45df41ff8d6e009471a8271008a479410381ff2322018c05180d109ea0d147a281050df605f418941ff8d6e009471a82711cb60964002830318022abc67881f7084a2d2c0f084fb21c206ee0388b268293427c38b4111890e38aa05acf3111c20952019c0070fd900ae17986b6804b35240dd80b5087e04bc01590c9016a06ec247802b04fa06ec01288c1005610fc05a8257024e13f435984890c2e07fc6cc8c011b0a316c6448d951b36150c30384410c562d3c33387a108a61fa440e8d9d0d9e00ca05ac1bb005610e401288c1153e02d413a8855029102d601590c9016a009454f802b0d6e044405a8025037600ac21c8149953e095c6cc8d851b2e322431487090bfa015c32188371c36080c79b411185e609f205ac1bb004a10e421f8a9f02222c7427a8025153e044405581bb005610fc21c81df05de040c028834701b60ffc12c865f1182383c13a81ff04ae36646008c5b1b2a150c01384410c0e1acc6cd862b0cce052405a80b900d21a1c1fd88411c361d1c2ed82390d720c241b783211af505264be897b129e15a42d887870ba104460158025118209d4063cc0118b6322408887b2804b00ac0a480c704ea06ec21f812908721adc11b802b0292031c13a81bb087e04a42778024818f00ac06382b58cba09e20a4c02b2192031e0dd814923460524015842f04f2031c15a88bc818f06ec0158149085e1adc13c8439095a175c063802505f6413a2ebc8b3004910be01d802b04ae09d471a80a72042033c14d86b305bf36646908d9b0cce1e5a0a4c02b04fa10bc27e82df029213be05382b50ff1052621784a909de30040a4829b0056095c3598d991b2a35a46cd86070cd20b5c86e874b0d0d13be015892f09dd10be01582570c1209ec217810f09fe383c2eb4609837610fc09686088dcf159c46d460985be34e402280d1014613be3cc86b309730c0455044ad9a72415401241bb8056095c0dd88c1095a13fc1a2865d09fa383c130810f0bad12b60dd88c1153e42e401582570c121adc33c84b909de3d7c31084ad09ea01dc373473982863dba256c8c104ae13bc7af86210d6e2a7c33c90b9212a09640028d9918b6365425689050dcf39f467886c59f1e07ea277c6b7153e0bcc12c800509de13d46cc8d851b2e32242fe870900ae25dc3b780e1162113be4608259000a42546cc8d851b2e316c5858d948973182439c41bb837618240958738837742e401582570c121adc37380450eae0a6c15a821d0f26009482880a300b241547a590b116d201dc011810509f6131c25c82fb22c205ec0dd84ef205216a436290c28f27011460087930146245406884a90f4736646b48d971b2a17f433487ea8f2736646448d691b2e10bc2fe88330cd21e8a217cd99085e18a46cb47578c121b9c02286b7217200ac0678fa1003a029c3cc873916da1a9435483450ed6401a39cc27d0055) (ReplayFast.packedGroup 6 0xec02d85ed18f9130634880d48763139459341e78762009413084c901aa000c0f38425004a081c1308cf101d617b4362446192663d921d8c9330762079e001838504c2081c0128c0906261c4471d827f03ce13241618fe70d2a1b8c33884670ba5079e13f871104ae24cc26181e7098211843718e84898724cc13f831304ae1a2c349821b21ea3ecc0f343b184c23d9217dcbc11d490986012826105f623e41c2812b04ce0ec487044b98bce1a5217dc3b104c2009417d838509fa130c75286730971130e012861d045600fc0ff90e085f70ec421280eb04c2000c10380250d260d1487087450bda39cc593838503fe1c5c332857305f50ec67ea8261004a10e421f83ff0d6a07bc0f884f9025e07fc72e90bb14360fcc25583b101c6295453f44938ce60adc30e8ae6891f00144ce426184c204ac247426184c201a400180250926123c137900f0ce613f425cc69506260d12247c48f0049124e21f812f091f095c08784fd091d09861308492895b1a4c1a287450bda208c7ef4493804a1a4c12b810f091f1ad427f827f1c1e079a244c9b50e6a26ca228c02d08a1114e00480190dc6057212dc25b1149023e15e808e885f41142d44003800610963588024876307bc25585bd21763cec0da87890efa072c0a081431106388404b438391861cd445f42ef8f660bbc55043638ae61b64387425b800a2422001c025000619cc12d861d056e1fbc1c28003004a096c15b861d0ce608241c1869509ea01dc1b18025000619cc12d82b70c3a1a54264848900d10d8e73e827d007e0d8c11743838006009412d82b70c3a19cc5738fd5070a096c0018025056e1874115803f084a43821b1cedb0ed5096e1c2827904b50b8e0088ffa84b700941b1869300d20e14264908709ea01dc27d84fd04b61a3c001867304120fcc85b87011cfa429c04a89330156065c16884ab0172310c30182e286c70e1413c838504b6000c01283f30e020d8c14d82bd07620e0c0978c171a1d0e0e1c2825b004a000c15e829b07e61c041c143b1804a0d8c00182bd05360e1412d83f30e0243841c1820910aa339c07585ec8707096c6a48d211836365a1b1c38504b60fcc01280030ce60e0a171cc51194a2f5216dc4e7015d0a363088673041219743268e7d23b2345a131ca7d0e6a29e2048c73f1661023e0538eb480b7429c4b0808e80070e141718025051a00fc13180030c3a0814048843f1ebe10e471d812f05b61a4c345821921ea14042e6805b21a23e3c79885ed0042423c6a48d851af6449c1b988e880b74654047801700b63c9c2f68cd085b70a3417180250006098c1c280911ebe10a4380900720121b8c16d84c100810b6e12b8d491b2e36146ca8cb50c52180437783b0812300fc30e8205045610fc0978ce70bda005c03b84f701210a36131800321920e14212834706c5052601f814884c70b8c16d8003004a098c146812500b23d1401f820507f6106c21785ed1ce63e3c7aa442f807e01641fd871100d240246de8f931eaa13ec017441b807e1874102822b213e17b438b43fb8cba3afa16dc385084a09f4870428d85fe0b6c5b642638f320c045b6400385c6000c08783fb070a048409284ff09fa383c62d8d491ad2366c6008d9705e6098a001c2e3004a106c2178257070a114c6a48d691b360a346cb8d850cd6357c384848900d2000c349881f212a190c3008d948913316c242c7b301722562229c38504fa10be20d834507f60e141f9842500b2256421f907d1a92439477f44259c5a352220dc02505c60b0c0228fa107f71e6425c42e385c609e41c2c6b500490b8e6ba82e306c50e0e189869486c70a3450d42e385c60d1e20a82fe8627186476842e39aea4382146cd491ad20b5c6cd425b9a9241fc6cb4203823e080a11bc6330c722384116c96111c5080e03181df225d07fe6cb8d8504d630020ddced71a41009601281ff040606ec54f84f908d906ee10191850375080e01281ff05c62a7c1018237045a00940dd81ff08720b8c54f82f9043a0a3412d846309ee11b212dc025037607fc11b822d08720b8c137828d21b210fc12d893304ae079a184c417030e07ca17cc41310490b8e0dd8ff705c50bbe6448d971b0a037438491f114950b8e11b84ef051a06ec012822d03fe4364137863704aa00cc0f0829b0952130c3d18c00845b00940ff8637045a093c7fb81ba85bf0bdc21c428d846e00940ff81bb04e20a34176900c851b2a7c11b802504e22e8c4fe803503fe06ec21f84390ec214d417b841b070a0e0c1bf81f3051a38e46db8efa851b18b42bc8ba9230508de01281ff0376230471a86b320b20bb431b825103c2080e27a846c83ff06ec01286b703fe09c411b8203051a2a7c012827112ae10e2146cba3216a27f211bc2710c66474421c4203804a1adc0ff8203037608dc27789330c2e09c4319843f08720ba43af8bcf00ce1efc0f9828d0cc638ac6db8e38851b196c3d9423783fe1adc0128271153e2e8c4fe80350c2e081c31990ab037610fc21c822d0ebe2f3c03381e10f7e0e141bf918309f607cc2bd8662845b3f540dd41ff837623048c281bb004a07fc35b8633118238d421c828d05d2095c11b822c851b0ba401982598826095211bc8c105360b7a116c6b70cba23043198ea683ff1adc0128e35241623040dd81ff0ebe2f3c033803303c2))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfea25cd0a70e220d847c844b39b9e1fdc79944af8fba28ea1d8c3b1095d0d567158f310df60d841aa8e39071a238466944b1827e2c5492b8b08895f0fe44f344ad8dc23f3a245ccbd1b4e14446d744638a0e15cc7ee40e98b2e151c0744461886a000222bcead1d163b22217c58b245510ae28285b50ea1109634285b90e59106e27e8b08848715c412144198ae2115a1d8c00519fd0ade22685b3056d0e1605f81c71eae23b2187c1b512410bee72c87d285ef06d459541cf902a20643ff87850962162c0e742f3873e452a177c40d0c450bae78c84b2832b0e7c0398a6b1fc6065216fc6851e150b0e6ef830e857b1cb478b882e856f11ac25742678df609860bc838c846f11ac11b425982da0e5c3f842378b8e05b437a89a70ee2201426c881a840706d40b4811083ff109c1f041bb96aa0a7c5c44193a19e248a0c7c80b0b0905262b28143134a071a08ec5650286063a088c565119e050c4d24107947200144eb40ef80e6064a075cbdf19ee09a466a40d99382023c51e40d382164602063d02901dd023e0b481b50b6e050c7468eac80ab1e7c5834041828641bc7564025863e0f82001c003011e018c02080d3004a03643af8055018e04946278ea5068a041c79884f70129031e423863900c61d7c0a4834480ab211c21f812301d618e431d80550ea500960698003011e010417580c7004a3a941a2811d1b8a081c5b4803b216206ec0bc81111e6106ee08e8dc511c2459a012c003011e010406980c7004a18745e8868b007e44940318207068a3d1484f883e81a7034c02090e1004a1ad40ff40d38872000c0478041087e018c0dd875f024e03643f381ff09ee42dc1f98f3114ee300205ac5ad1bd10106001808f01a6010405a826f01d60d1205ac0b50082034c04783451fee1eb205ac041068a02d4001808f04e20104069843f08721f9c27b84f51c1e30046cb8d8505e61c2459281e78e6a2ca205ac04103ce0d12020c0d30006023c031865d040609bc05a82670aee010408e88e280830094001808f0406018c06982670ae615dc13780eb1d4a356c3498041046d08f61d887448407080c32e80d30006023c031802504fe08f41338d61084a09641304267930a2f6212cc65d04b2000c047806301a602d41018ebb19e109867a78b6d164e0bcc6014259811e049c678423d856e356a101c65d01a6000c0478063087e02d421c81df03e6079e0478127087d03ae21c8855087e080c75240d3811e000c103802505d60bd411f80eb03ce09cc1378ea5087200ec0518345045a1bdc2648f4517ca034a0f3c1bb068a469c0dd80eb19e2000c0478025040e09c47a2871103ce40240fd8f8f0ab238e20f3c68b0bda1a4c2618f8f1dba14020ddc003018e023a075c003011e0bac0dd80eb018e0d120ddc11d04de3a92075c003011e0bd406380f500ee03c410380250cba09fc38884fd09fe049c707842b1b2a12b48048f932219031e17a8438811f000c063808f01d6287431b805d0ebe098401281e715420fcc56284930375079e50e863900ba1d7c05a8cc481d703ac1a280c7000610e40758273011e098420b82ee81d7109407580c70006023c130802503ce08f45628b6c847b00940018261011e031c21280eb03ce017413980b50626081c33984c31cfa3d6c1718717032e15cc34982378afa2c9c3a2844d1b29079e137827300ba10e40f38ea5046e386411641e780ba09cc05a826f040e19cc1e584c31e8e0d9481e8258818f0094130808f084a079c55080c70f6507f62ee84b883cf1094001802504c2023c0f381fd126642f435a8ac5047a286a0fec0eb040e42dc8188ac50ce6124c5d582670c6618443af8bcf168e142437e80671fba1c3446341e7811e00940f390bd084a2b14550808f004a079c212826100061974264827f05860af46fa85e70ce22fe412a41e784c224cc3d9842501d624cc04782610006081c01290310cba2b142308673062610e413f8e7d056e1c5c33e86950a7e1504262892a818f24cc85e8ac4811f079c1a281fd04c2000c01280c700ba0bec01d8f23220a3c2416f85790992023c181841917560bda17dc003018e07f4130802505f6017430e8753007e2f448828f09224a15e401a8fe905ef2ea48a040c783fa079c1c28025018e23e413383f2818f079c13080c683fb079c0fe8344857b1874161869483fb000c11f838504c2081c01282bd04de10e417b82e91d4a132406a8ea5099203ac12b869117ca1ae40fe848b08c50af60f3838504c200943d9827f1266132416180d483fb366c6cb8d211b0a36546b4862703fa180c38484410cd63cfa0f3c38504c2000c0f382bd00ba10bc791841a885f0174798857b0c3e094a20dc02500060af402e81e704c20e1421780eb08363a943398207012a130e1898b2c885f01741768bcd1e623c8c3a98ea4857b079c1c28025057a10bc47c826721c10af61308025085e132426182bd01a9130e2128415060510be0f3838504c224cc0ff90b6847b24cc47c826683cf0e141308003040e00940f3826f0d6203ac11e84c9045a17b406a422d9f1e08b211ec0250006081c130838503ce1ac4075823f09861c44189826f047a3a9433985fb1cfa142c36086d91f1e39cc38b8b270afa3d6c2a08d95089a1d1425b84c5085e33c2261c26f047a081c21f843905ee0ba40758ea50992) (ReplayFast.packedGroup 6 0x18ae3bf88130daa3fc2217c85b00d10ac6315860d127647fc27384890e6a0fbc4d6888d111e000c1fb8069017218b42b982b10b2a10bc4e380d5073a272c30f86391bde1b7c025442f837e173c30442b1a3fe139c244860d12761cd41f7800307ee01a405c862d0ae626b4447888d0c56105c0df85cf125214f4304861f138e0e7434289cb0c720c841f0828105621ed43c18801085e099231cc4170026375412a84eb15f518b61f7809721de1b54698462ba3fe139c24484170b9e060476286310c37025c307c1470daa3dba304c5730a7a187c20045c78c1215ac39a85c68c1b001427388851b2215ac44985b10e6a171c304c77510563cca303c3eb000517e61cf85db8d9a175e7af88828ba71cfc81b45c7800a2b544d38af28b731bd4205924e8b6744b4127850706b916661f789b489cf24dc2cc85b3068a00140fd8d91155e139c3a28f6d017620a432585b9122647143718f5f187643840f08f2300da2f9a2dcc0410a4b1c9400144e7800a364455781fb0d2616e48e286e31ebe149453484e68b73050c02080030e4a3dba2d9c5b3126e0d122d9c5b3126e00142dc91c50dc63dd47af90e109fa1d1427f8b27016a47222dcc14309fa1d147b884ff164d16de39a890e8b6724dc2d6c0051b21167e09181fa8b33010424f4587808239aa2b4c2330816352a0b5c005012e05ac0a1841d81720fc40e340e983de10747ae80e92035127e63d800287b7127c1ed4227808a089a2b2c65320790976451825c84eb36c413a433986722fb2202c71f0809153e02091308a870104894428980820a2229fc5990b3d0d8e37b83628a7b1bdc854453580823a0a284c04116ed0da6020836886db01041b6436780820d9a1b2c04106c90ff602083fc8a0b133c30d43e58bf20f92276c04114c113960208c2089b3010488044b180823872257c04111990fe602086ae816f0fe405b44598a7a056a17ec2fd0fc1106e2a58458880705e442c43f591463eea1d8c041220d06c638f81b086d7154467543618682426a1afc6f91df10d7637c885e86ab010486d417f881605fa187c54f09d90bee46f8fa884cb16f42c34153820201dc7c4405980821efa02ac3f10005010602a80590082001450b4059808201541fa8b1a808334441aa805507ea0ec41878041095e1cdc60c81b500b22abc042c2fb1b9501661fa873700aa01042578c19036a0ec41aa830f1b961e243be92170835010602083f500aa0ec418b825b16ce15ec0df81751d9e1cdc60c8aaf0b7a02e402c89271fb2370c06d8b0f02a606b4035808502260d7c593405987ea015402083b105360d5402c8c190e6e15ec12d8b671d9e2abc05c835d06d60d840cf8f5f0e2238545368bcf1a8e344c1328bf086d70c3c5c8840b0af6187c1ae80ed04b62d9c7678175037e173c18b81ad08060ee41dd83bf03be0dac74384b10a961c2c26c8af900fe008c25285a91bc2131c2e044d994da392445644b1a14e3e3c739860d14da48147388aa8880705d40f488b318b90d7e3b18765100a1df47a0858b0b0d0166020857b00aa0fd412d8b671d9e05d41aa8e5714a23dcc904805903550d561aa8040861f2bc400289f885df1e24408842480830fd40208c1884070e7c6c3404180aa0f8c00285bd07ea26fc1018af1061e2abc0208a3b036a100c47282ef0962213a020c00507ea0c3c5578055040626fc1f183b10172010436686e309ca15f2020c0b90b9e07ec00289bf15e205b41f18f5f21c20e7c0208b150a0e15cc4648e15225a3382187c00500aa0fd44df820315e216f41f1830f147606d42018ea105de213c3c48b15027e1df492b81cd161202fc1d8430f800a01541fa89bf04062bc40b685bd061e1b34371835f0afa050c70f8e9f09b229b2187c05507ea00144df8203121a24247af90e1061e340421180f10a8e1564769870f063219543f0430f800a2bc41cf8f5f0b9e05b45c88e1514d61f1c3bb8ead162a141c2b98fe08407001402a83f5137e0f8c7ba8e750afa2c141878aaf00de080c7378a3a89cf02545a4430f800a39d458289bf07c639bc51d830f083513960a18db51225136603591a681b31bc472940558e860fd41a2873507f20fd45008a9900aa136406c85af09ca25e43e98ddd098513960768b17140206d41f184fd161a02fc7be435582f2381c1aa44d987ea12e206cc74307ea0d1439a83f51382280402a84b907c6036436686e3065e2c5a06cc3f50e6a0f8c02a84b9140227041fc8a9909b22bcc2b581b50b5e3d7c538839f01b2389c58b813f2342431c58644d99eea2c5c19786230d9a0ffc76a8e6c8973276c0028a3c861b05e473640558e8601541fa83f90e6a0f8c500830d12f20d140ba85af0972130e0768b170abe174225cca99017220a4418877d0eda071c509924115310c361fa8911121e492418640558e860fd41a2873507ea270425c81fb10ba2bcc0b68a0107f22a644bc85af07c6130c58b86e31ebe29c41cf860f2006015458644c392f202e46078149161a01bc27d8b0689731d0c1fa834507ea1cd4488890f138212e458b85730dc63b4c2618d01084603c42ac881706321f82261c3f50e6a39bc57986e31ebe29c41cf85731da62af412791d689731cd41fa89c11cde2bcc0b68a010e721b347af8a71073e40d21aec35f06ba1c4476a8db11c71016625c805902a6)) (q (ReplayFast.packedGroup 6 0x13dc59440b788260c440ed80b68447055c2ba86e3080605447bc85591c7905461b6815106d105f6020849f12ca3d8402081110a0e00d47f5873523fe000c3928727111a26b444789bb0ae61b8c7af8e53225a26842f682331ac505661ab82350a5505461ab926a816f0c441c380b7002e44fa05bc53505220a3c1888315016e0d941b3815902a21b9412540b78a6a0a3c2848041105a088c112817d016d0ec62b58fac86bb13fc3738ad8861b335c1948cd8859f0b3c16682251c8907660098f2a8223025c0ec81470222157c2d886d507de145c001881907ee1e1407f8068843b104c74941d9819a076426181b50222025c39a821d082a3f5442d83e3152602e47be421d843a076418680cd0986025c2af8ab3128a2b42186d21b0ba507667f58041061a1cd424f81350826025c088813507fe43140da855f0b6207640b788da83b32ae457b80dd09ee07647e88af4861b087402080cd00061cd424f839d0e4a1c9c45b88b9145e15ec186861f146e2c841278ee91445087608880970abe0d7410e84891cbe20ac3ba88290efa209c08581b5028605a479d923124a10d7606684c3043b044402080cd021e483a088c21d036a044420c835d012d087608880cd0941044630d8735019a106426181b5012e16c42e98111091207c410e8ce90af628448f9844b07c60fdc30f83bb0f1210bc3be83b1039a02cc89a41118ba60334261811115a210ec0b485d3036a115c2fc832e822305a40da84131cea2b6421c83e302220cbc03985da89871cd4519444b91aa2b447768ab28833112c3d9844b0082025c674804123fe000c06684190739112e04b844b019a12840208fd50e6a25ac43d887d12be25cc2af894489431cd44a9444b80823f54800841308961cd40018ce9012e157c3928f83137625144d6444b8082025c6748003019a16c439a8997146e050c0b6849f0e4a387c74f8a2300d62a8a186c413061910ee1f184198e4a3e0a1cec73f23e10dee7e98de30b850d767c085c6869f36dc07281a685170d04646421d8af607c48af90e902f2228c90e86fb1cf200640058021027648b42ea835d04a1071613c88ad0e7505ae5f28405043904562259222819b183400285b7019903fe0a38638819b18341a2860d02d605d42e780050af603347bd925d0e6a0fbc00183fd038a25e407f8927022a1764283828b164e196c1a7836317ca473c36f84188517001430680cd02d603fc7ec8b131ef61cd40e28979022a249c06d81bf0b9e3bcc413880521ae0dea07fc7350c1a00140e28979051615f41ce80ff16250e763068b6d0e6a00140e2897908762c9c27d839d0e891266911844b1ebd10ee39a860d000a07144bc828b0afa2db40df8f7b0b9e3bcc413880514920dee304874485171834066860f24b907163068005019a497439a8f7b02d616c40f585a7037a492c0f180f3151a10ec27e90e115e6036c1ff8b1316da47143a283950466051c36a84991fe2202440784db0f8614e429b837a822b0014306816b1fb22c4c49380fd01b6108c92e857b238a3a4c0a38fd31ede209c41486cd100a1df47af8ed30c72094c034910f0d2e137c80f8b2709f61d1207fc0ff0c1a03347bd81bf09ea1d1405d850702d605d42e78ef310621db480890e10cba3d7c2b28e3b0a7a1b7c6f785fb0d4612848fb85a901b61484921811481ff13dc59340f98af605d42e78ec50df6108434180ff01f20e3c011846302aa491a066c60d02d605d42d8800500823dec31d8003238a1cd42618317093e1c94414864b1fe204fc71c81c5124e1a7414580cd20aa45b20e2c041000618340b5863b238a001439a87250b62197c26188290c963fc40e288310eda127c2af8b6d0c5a2c4c27b860d000a39bc0b5857b160e199430f8b208ccb0014538901109ea2c3208cc0710231197e002816b0c1a2abc2bd88ef1d9d18ee076834488fb49644ae847c8c5b03846a9417f82fe21bc2dc462b82ae1362201c1570dc62a445478e0f06d90fd6105820506cd06f60ba81eb037a173c2018e8107e9183686f816a8b8f1cd44b744e78e7e11be39a8b0088b3001c0098458869f1be4237416b82d6139c1a7860d0b62171a306c00502d636421a7c60d02d60ac60fd885c80c7018c423875f23f105ae15885b102d605041f7800307ee01a4315834f0c1a0ac439a816b07de000c1fb8069028206fc2b585cf0f6621ec43e8973134e3aac3b980970efa071c304897e869f1834158873502d60fbc00183f700d205042d8834f0f6618ae31c852f8efa20a4799434f9d8a060420b82b10b9e38fc183834f0a0e15cc3158630869f0fbc0a085b1012e18b441786d51f022064409858d0f82218439682ad069d05ae39a8417037e0ac430684e70b9e16c42e9896f11ee23d421e843907c60fdc03480b91cbe20a43be87fd039a05ac2c5860911da2b7a217cf5f0cba4754310822f200e001c782421d843a17ea1c2c6691bf60a1a158d1ff085e15cc15883e50c1a24ec2738489082e06fc2e7873507de223400183f700d218244e38385139604047a4889d0a7a187c17e43858ae6245c24c87fb10061ff43ff8385100a1e144148863027e099477991870b1a270c29784250cb6136c366836301b63b4c20c82fc8c57105c2e781810df639d48488dd6885f183449d84e70912105c04b81470c5610bc31cc3eb23b5) (ReplayFast.packedGroup 6 0x3f5432e91d51ebe18844a4843f08e622ac21580970a7a2f942fd812d233508963508a8b08e6115c01a822513662ac452f8acf15d61c6c53587c510da16e4256c4f915c108962398457044a267c4f18a5b14ca1e9403c8a20844b0fdc2398457092e08944c888a7114a27e425680030a6a3aac39380970ae614f430f8be5049e356226cc9db140a05a40398e4e88af1a8422b80cd08e6092c261845707ee089222bc035110a2a2c2398456895b0ea41ca898c892f1a8454584730522256401a88852406145c55092010f4a1282239d1ef00690a464ac83f7052103b636686d501d911c6102914d199111be2df844e88871b64463435d86ba22b21d7c0f5075d10ae4fd89931d5627d220cc9d315fe2dac543433b8ca646aa19cccc306720cec1928ca087430374512437d9b0a1c246cb416b93ea0334575413582d604d21aac941019a25ea188c5751bfe4134889844e8593238412742c7928e04444c441c98a7a2b920d2c6d115d21b5459f41158bd2194c37c8ecc81a7194c8d8405980fe273a01bcfbf145207ca01aca8b01a600d41fb80370432197403c843f1fd62edc8ea81f3034a187a01bc03701a60fdc02c803508de000c38d83ef159e23c4479865d00f210fc51881f307b23e3c34b85ed0d6d00de0698059006a044401b8059019a034c1fb8035087e1a847af81f3022a1cd400183ef0bb62b645598ec715a105ae2ea894b0816136a09ac97312a610244b540d380f22a2c0b58041241e00d40b582190082016409a83ff082a0c44069898715fa2d145258ac70dea454c504871b1f6205bc06e8b2507b2000c3c4878b0e4a192c3e281c902ae0d9418383cb06fa0b1c33382d7225e32120e4c0970abe0d52069c03500b205ac09a8311082a086402085371412034c0ab854f06ca1b741e582c9058e1a04349873303c2262449a81c9153a44bc5f286a7204211c46ed40d38c5a034a188c323016d07265268b3103922cea069c09706221ccc2b18ac90b4e034c4074135826a05aa0c7c5bd028e1b543dc416b80b20fdc26c83f705220162050c1b50a65016601a816b008208644ac865d026a3d7c21f84ad176e09e437186db00ba025c0508ce300b241d2050c43f1ebe1b3432e82790a6e1adc349868b21ea063c4538be511c202820c7cfd31052192c28987351aa905ae03c803512b2159432e89491ebe0fdc42d8a8b0d4210fc1ff91d503e63e3c08a86f7074227e44ec88a71286285c4f68a0302d63e6c506818f0f190e8639a89471156276c502816b0afe283a18ac36d02760d9a01aca8b006903b67288096806b01e48f58035095607cc1fb86a100060fcc85b8a1b0e420fbc392888301da025c0888a2114ca2a1c0b78fcb07b21e2434d864b14fe13dc53a85c309ea29e2173c1ed0c1a267a143cf830e4a188a01ad1eb006a02860f9807987ee2aaa01aca8b0069018638888af01ca22b201ac3f70a6e000c35091eb03da199439383ef0e4a00d42bd861f049e01e40308a2d146a22d45188233166a197a030c66507ee000c29b80350d4215ec30f824f00f21c941f787210e4e10e41ff91eb03da028403080ed012e0a1c55b88fd01ba197c36d8e8717ca10143f38c8a850f06d42e5857b0c3e3cd43c4842b092e0a1c4738ac90cbe0f6437086db1d0e1a5c6f78be50c810a1e06e82331a9e320c6a8868b11623a1a030c419159e23cc558860f0466037434d8b9b1a9e320c5cc8ae10bda43ec26f891b08e60182050c57b0c3e21e44c4903112e225b432f83d91d0e1a6c3458405130101e62bd861f07de1c9c35081110e6a03b429e8ab315a223dc1198be51a9d00d633283f700060fbc390843907fe1a848f581ed05361ecc55080b7062a00d4250920301ba01e43c68ecb0ed21e2c3e287910f1206d42e585bd04660e8417382e5168a1a6434d80a10856163c04b850313522e5a050cb39014213dc1438b250f6201c479c8442816f0e7405b85d28ccb0fdc21c8413087247ac8688fd50cc9199e75282c90d260782332c9590af6187c29b8003049e1c9c3d585350cca0c4c6a746659dca351c6a783950d1620fc43b45358a6a08cc82d465f9df619162f68dae887710ec001462d827e0d5230dd13d1499183e20587b71f6117e62bd834f0e221c4c6f38f768bb70fbc51945d5881a136a2d3ca4d0222276a2ccc73515a1157e09f88d68a673c4c2998ef68a73050c64845378036003410282092256034434982c88a6b27bc11989fa8a2f40fc57445098b7a0fbc32244df9236040a26dc967081e253226cc315000512861888afc88df10640014315862a106222bd01508ae118e39a89da88af3b7c39a89fb13de115c78784fd141602d427f8a0488af15ac7cd88710e990c563998314889706d457f8ac9242a2d1221dc3ef136510661f78aea880739a450a435d86162d8a18ac3ef15d10c463998afe852308942e9424b87ee05f4066885b087e0ffc0f98735000616641f7816906b908d6190832c844b0fbc001419d8df6118c1c7417d8082127c05bc17d0222055c26c85750082141c01a8feb0eba02dc112854f0432076c36e813507960b1c164869303c22a74810801d0fbe194413c903b033a4332112c11102fa055c7f580b701da1d7401a813507fe1cfc2838575225a06d406685b108de1cd479a8acb13162a2408580dd0466209c64185c50212))) (q (q (ReplayFast.packedGroup 6 0x2d0462c40cf9b020c9c6c6407d8da634b2006c0cf00fa00342db40cf8e8601f6006825a803f0ce4606401b841208148958e9c801b003492d88f0801b037c10b807d006a081400f800d0036081c10582790326033c802815b0cba11c20c9c205040e09e401a80690bee082400685e5041641840c9832706e60cac32e86e91a31037e10b803500d209dc06f838284ef085c03e803500d20e0c2f98209040a081c2f2820f072a1af48368923171a0d4c34a4217842e104c91e821791f61cd447f40df840a081c105820f072a34dc44f8d1480fb01f4046c03500d20fb4001407d806a127c44c401d801e08247fc4015802a01f400e81a680ef07c401a8f85010e007400b8a9d04aa17748d6402195a600144f9401d801e004422c401784fa46bc13b400f99fa24b4477800f16ce3dec007c035001e00740678069004217c42f18017042e0f940f9802f241a400434a822f22e5005e01a800f003a033c03b84490be2111c14c801711620b6427840178be200d400e8299001e033c20b82850be200d400e82990042003c2f585e3200208bc00b865d085e3ed47b4401791ce008403b800f0bd6005c04682511bee13dc35a906901bd0b663588285806a01a400785e3153e2e9c020822e80433d1401a80691dca0fc40018f45006a01a40108285001e17c400e85e3008208bc46a821705321a5461c4021804207b45b380cd0f5d00860fb828500ee173474082d9042e008216cc035088a010454882d902223b9216cc49f114d00862f180350be21a54034800f0bea0084190822f05e610d45d38ee509c2317416c88b511fa103449a42d98be2007414c85e30d2a01dc22484471d321cd448f86850d560b64636837718a50bce6a08068850b003c00e828482630ebc09842d989e213e43e842d3890612342ad429184122342145c6ff050f0e3c1dc838c84eb0f2c851426d96a62e1a125c28b192908961518cad0a2235b210ccc1306a1079e2d880cd073a174c8ff83f30ad605041d48e2683b733541558cf88393104c166843c832b2d6466a40f59ec206542098dbb01ea21dc4ac86fb087a03b40f88edf039246e404b41c992b239d439a85af0ae626144f283a909b103d60ca8dbb0e7e1cd42d780f5149e2bb40da853113aa14bc42140f5806a127c0888dbb08261cd403485af0df639d421e857323e6261438b88bb0c7e03d44da8ad9110601cc25984f915c503d62b9861f0df6205c29e83f10e6a16bc07a8e5d144623140a082f70936036c3bd82fd0216286c7a884f9150103d62b9861f0df6205c29e923d041e03d4533819d030609441c383c1039226b41d88a2e8393348c68d82d31a2503d61f888ef09fa17ec17e8295023e03d449183a9132e271c4e581b505bd065639a8035032a010424f89591d1222a44af41958e6a16bc0ca81c910ee256476f89470df639d486980ed140a171441591b90fea025c2b989850e2e279431f8d33238107260ca80cd03e611fa0cac4130e6a00d403485af02f2065443b8959128e1bec73a8f311f1e0e3c502863f13ca08c42e28071041e09b441541958e6a437c39f803500d2044424f81951316293c3e987810efa1ffc4148ef303ce13ec599891709ee2cf20cac5750a0e104c0bc8a95247a061c01a806906de1bec41a8e751e623e3c30f88d9071e146413a81950f5206744238a1b05b22d920cac5fb006a10a416886a50f1e03544bf8d6b124610443ea87d70f961f641da83b3041e2d44623875509aa1a7a091c52d082643f47028fc5080e10dc18e86570ca2048c17e41599a82390c1a440d986b2056205bce851fb502d64349049174d01962e78573037e019203cc56d05e500d654581c9006a01e480083ff0b0e065405a80410d4202dc00187270e421c940ed80d9043223f447d8a35050e025c37186451ca508660e4804100061c943908727006a161c0ca80b502da08641cf8a1b14420f6434d84f914fd08660e480351e0e025c37185730a7a0fd47698dbf11de2f9206cc0b70392010401a900107fe161c67480b5149a2bfc5648419150e06d41cf809701b23bd20edc1c9008200d42c38ce9016a26e44d5899513a60f6434d84f9139101e60ca80b5039200d403c86a10432076c38d873314962b1c57e83d90d3613e459c41db949a2bfc5a2861b02de404c37983a30ade1e2c2ff844b0f8a04fc5438379060e076a10cc0b508e648020cac1c91ec2072401a8587016a27644ac86a1016a0724020803519d226441128a030ada27e40b789ed016e278c0ca8a16816f07240208035043210fa05ac1c9006a161c0e4900108261cd40e48041006a02dc67482910222092c37184fd1ebe089405a42918e6a16bc05b81c9008200d421f8ce91dbe0894502829104330864166c65d025e09fa148c9fb1bd212aa112c4ff006902d651b89971482288c05a8a3e816f072419180b712b1072603c8a8b08560a445188acf15d6103447989f311e208941fb84970aca115c16689b317ca0a1c0e444579cce00d221dca17149a34345a2442b88760a4411283f7092e19742b282cd1516252400183ef114e27e45f28eab085510ee239829113220a441fb843a885714f404b429187ee2aac2398225052219742b28949059a1cd42158111049614f445c8be4859b0fdc01a843f0cba04b435b812f09f24284166442b806a2a2c112856507ee) (ReplayFast.packedGroup 6 0x41c22f5c29b20f1179614d90768bc70a6c3fc45db85363f322ecc29b1165175614d90068ba70a6c86545d18e8201a2222c44500d1172e14d8be08b8b0a6c73b45c3853631f22dcc29b24dd146e14d851a88ab0a6c22a428985360a222d3c29b1c81163e14d8e848b0f0a6c839457f85363f1a2b7c29b241915ae88780688ac70a6c33e455fa03a01a22a7c29b222914d614d913285870b0c0344533853636c2298c29b174514be14d893c8a5b0a6c7f7451785363e82289c29b20bd140e14d900889e30a6c74a44cb8536132a273c29b1c8d138614d882489bf0a6c6fe44dd8536384a26dc29b0cf513666ec806889ab1a34034421b843601a2117c29b045d0b161628068857f0afc03442b9857201a2114c29b045108ae14d822a89671a2c03444ad85361a5214cc29b05311286348806887fb0a6c1fe40c5818a01a2064c0c900d10a3e14780688197032c03442cf859e01a224fc2970045126e7a684e520ca16fc6e4420786b20d5c103448b806a01b45ff8e7118b10a765cf8ba9053a2e2205bc4dd016d0e9e01a83a6855b315c1518d648317096c8cf82a31ace062c656427798c20a8c6b7425b97a60a8c5fb41db83b636a2112c2251141081e80582071141089624582af1249081e112892483b70a946b7414594622bac2068ace8247076c67840cf819e00d40348461006a01a40678207174d035604b8145028e3b7a067c3bb019e03540918207825a10f2091c3c10776010401a806904b6081c13b82ad0246317462b837118b109de6c08da11b1a0dc4020803500d22b344f880bf18c5096e68f8d1d0652096c6228d4306e209da12dc25b02471a1456640d5877603d409180d4886f220c72e81410955085e36c86df05f9079e4ac814101af47fc90040cf806a01a403b804101ae0f0409181e710ee3b7c25580cf093d079e1f18041006a01a403b80d70776048c06a843703de079c27f85bd022215cc30f812d042e130c24d877d1052397c2e88567135d085e1e083c70776010401a8069019e085c68f41e780ee079c4ac443780ee00d403480410822035a091c4370782010403b803500d225641a48123019e03d48ff8d1f072e139a21bc035086d048e1dd803501aa048c21bc65d039245f2091c04100ee0d24900803500d201dc020814101ae0f0406783c9078e0eec06a843d025a2e9421b8b891a3e327c0c982fb03620eb41cb821702be3f340918afc81af2e9c74a8ce481ab035c0208077006a01a453c89e3133e297c05f868501aa05046228e951951035e02083e300ee00d4034843d03de035c4e289b30d0a083c69440d7806a01a403b80d709422b7451881b505be12b2250c20f093f0ea468f40d7940e26444f986850752083c69d40658e66035a007c00f00c90a460078290859f003c16740f9801e03e224bc00f1a1503a600780e8891b003c30440c7801e031a146c00f0519120e0078e3688ff003c41f42fd801e0bf204dc00f013511ce007878e88e3003c2ec4459801e17b220dc00f08351006007840088af003c885444b801e39f21b5c00f06d51126007869c888f003c37e4445801e2f9221dc00f239d0fde0078ea88587003c8784263801e3ae20f8c00f1c4906ae0078e86834f003c6f74195801e37c20c7c00f0bf5008e007802281af1c0439f8a1700ee274c01a849f00822bac442843a81231ccc048407781ae021c8f681f1087e010403b40d789fa035c04b84ff032a437c67484ab00820f8c01a80690222220c1318a751442051c0c781b50585045e1dd83b92071035e08b80d70aea07c401a8b59139a055c0a886e50455035e0f8803500d2442487c83f701ad045e0f8803509fe15d40ca8445205a069c0d58ec31f6605cc295861917a2111c08b83f2888f00d45a18321061a220a222c0351686055c2988dc7001e15d40ab800d006a45bc0aa81f122be065471284450a423e2c44144458a0e00d48b2869516fe385a06bc03500d2442406b90f885d30ba41284437974e10ae1e08f8a832b14c40ca441989ce12821fbce47205906561fb819488230eec21e43f783e2095c4d185f90af6457c30f825307ee49a2203c03522690fde67491f30776095c0f889a30bf200d40959134832b07c412b843f008200d40348349041e06521f2c99b072a0e941d489b6869700d434a41dd801e156c79281dd1bc1092e0fb824b06960cfc66f434b9a120d2c66c430d87ca220418643e5992632541938c8c8497092c64e43d98c3246f21aec25706b90e4e1c989e1072a27da1c9c3a50726277a1d9c04109da2df48d44337866e43ca0d2c04103490ec6491807d1f160d0c1a08dc7193d0ebe8b5879a8747095c4569169049d0cd61d18c77066a31a21d1c327068231ba1c1c54b0aa238ca1bccbaf17762dca19bc343066d0bfe82b82fe86ef15047514353801e187c5f243498ba6145a19cc07d06c20d0c64f4307953635941538fc885ef0bdc6b2832919590bde87182a70652315a179c2f315350a1654d8d8106520a12179cd81065636ba16cc32918d90a168718cae84ef27c405f8acc84b70dc46914217801e003401a806917122e9468e83292396327c0af853d0dbe2ab203bc47f142201da06ac041006a01a41038ba720da424c06a833f20ce33941dc91f31d29081e1e080ce832714842e040df99ca41ac1a1906c819f0ccc46580cf055a)) (q (ReplayFast.packedGroup 6 0x60c4638a670472460a080c6b5009636b401a8d4d1ade1ac46d582d716d902b613d8100809f0104027800d031211642a68c81006a0084739823d08be30642be8147199a329c1938cc6809f0624020800d009e1b6405641cda3922bc20c4c035068905ee27c8b0e809f00d41a2817b0af6010400684591da6013a0bdc041001a116401a804f0a9a1a04769802107c615dc2b98c190e8a15f42478b27028e19646c8858d02a505be01089bf0b562c520b5d02304d2347a0b3c6bf2091054e01083e30daa16d415e41498b9a13a20a2c4c51bd9012e2a6804a824b1b0c8ee40c7894200348de86c31c2202b62b98068809702b40258041001a008401a8345091e306422c812503ea36440a08c90815b1ad4020800d006a02b41a28459214d02b601a87451832123c0258145058a07d406380ad1869051601a86b50d623204020800d068a1c0422c812503ea33dc5ef8cd51a8a33ea092c3450d6a429a080d06921c103de0d383e0818f13fc35880350d6a36b46408ab5024a04bc18080c7010e03c63bc90e0818f0104006803502be421411f84450a7a0d12056c0bb155d01e653790e0809f111438e86ca8097012c2118dad009e1ac4181404f81e20404280404b81ee15c428381bf0846173c6d68041001a012c493817508e201e42ca83e1015a0c7418f804e815b12843838444809f0034224908f0485012e25084b30ae2141c01a81bf0846173c6d682c500820034679834d02f6155c2ac80ad009616541f0908f009e090c0ee80c6809f15c40ad851f007a4352025c571037e108c2e7800d00960fdc7d4864f0d520c0c0a98dd3092a013a07bc035037e108c2e78041001a170425984a100f20d340bd815f015a0fdc2f491a901ed02b627b8423006a129c05684ff03a903de640804100420c84664407989ee128425981bf0846173c6d68041001a249c0ba857901ee129c1fb85e90d52462403c8e4d0b4246941f04131891e29b2089c65d13d103f60a78022810b021c098403786020eec1824021808205bc01b802080f301040068dad231e1112031ce65056e201c3918e08806f05bc0208085098600dc86f89b2806f01040b789f3006a021426180790366018c80d896d01720d242c6858b0b06173c00683e3006e2b3c07e8f5f0d9a044c572848d15ba1a1417584248227050c4898ddf083903f6020816f13e600d44b680b9030e297c1cf806d09161e9c5ff403780c600d402080850986061c1a488d502de27cc03c81b3203625b405c84170b9e0f8c37d8ec52122060473a803711a603f407b847719a2297c04a8d5709162b940af8bdd03120522031c0350082021426181870692105c0b789f30b9e044c0f7896d0172051437d8ec503023c6c318838f15ca057c03181430cba3d7c6138a5904590516020816f010a130c5588035069205ac20b8acf0d16102c1018a5e822701040b78ab1006a0214261834902d6105c03c81b31cf62b3c3458a5f0dae43da03cc041069205bc02089f3010a130c0b78041006a0f8c0b5871b028a1dfc3c087850eea204c3b4886700f22b7421286cd0bae0214261841702de0104676871112da196c8088ad680f30214261841702de010401a888512da02e40e68a5f00da044c06d8ec51e922b3c0b3855900f2499a0e6c085098606fc2e7816f008200347af848d0d9a244c572414582de010401a83e304ca1662042c16f008200d400683e303a607344f98aeb036a1c6c16f88830cba15947af86cd010a26cc4268ae50fca1b6436f81450d1611cc80982ef15b902160da816f008200d403b8f3112da021456742df808205bc4f981b515d600d400682df136601dc2bd896d0c3e09943bd878102161da47d89245159e2ac410e8e751c56236436c8ad708e6404456e42df808205bc4f98035030e05a416f8ae109121e243be87d309f225b2244c04102de27cc57581d31f5e103c0a28ab1042213e40f942df82d206d40b78041006a0f8c2e3810b1f7a25b416f84888b8f05bc0208035036a0f8c3bd87d30b3345744b6848989fa2b720e6c041069105be020925d008200d439a868d098607340da816f00ee12242cc8adf1ece485a2ccc4fd02dd0736020887682df010443b85990082171c34684c3036a16c40b7803500820f8c05c81cd0ef61df408588291f623ef47798ae309ee2b622ccc0f500821662346c041019a21da345c565085d12562b987150a461252261c041098628c2343c1eb1ee506c60d885da8d0735cc6d782a718cd19861fe86608cfb1874115854c8cc3015460c449b8ca2450a012c2b3004905460b48e9e81b315cc371815106d20db433080d885370a6c24d40b7853602da1a9c29b168501a61a9806885ff0a6c17f40178536005a33dc29b0ecd0a46148806882b30a6c0ac4671941201a229bc53700d1088e14d8222892f125c03441518536054201ac03500d107f614d81fc8cd30a6c7b1442f853610ba333c29b211100ce14d80328ccb0a6c5e8465f85362d6a126c29b04990be614d82f887b70a6c1ed46578536474a329c29b22dd191614d8962844f0a6c113464185363d32316c29b1251101620280688c4747ec03442cb859601a230dd15500d1183e59080688a87150c034445988b201a20cbc29b032d182614d8ae68bff0a6c8bd45fb853644e22fbc29b236517d614d917c8be30a6c88d45ed8536) (ReplayFast.packedGroup 6 0x140c09285b90012065c1f08435068902a622a808519de027428d86c109da0d4c35f865d0e2e15040a2409d88aa16541fe8435098a0a2415d85c107c21f9426e4087898a010414483fd06a607f486491a911aa1f9412a40858b2e021428d835309fa022c82283fd010e10f2045c51b0d7e115402086451f1e1baa043c43519dd02161e380410bca2a6a03cc503184e008403c86c318ae0ca462c407998c616e401f850308aa008402091b522061f94864865d18b21adc26e84e105ed01d614d927280cf2bc406689f680bb0e5c20c404f866a013a028cb9317860c9c5e34039808200942bd817900a61bec010828700a23e7c73c8039007a0e2c845841f005a3f72028c04b02f21bec28c8041004a15ec029803503ee00ec0288bc921c101460bc804b0a3200ec0d68c2909ca0a1c0288fdd0ab604ec20f838880a736dc07281ac80a305e4143851900960104006803b035a30a416184e5048a3f7201dc129185100e61e283b906361b0c37d8179157e0a1c28c8035004a15ec020800d1f3e39e41a7921d00ba00f42908bdb0dbe008c01c803b048e01e201dc05d0d8600940258041001a014c12840398b523934252818e804f423c3a7923e804b00e410d8621057e0acc01a80270cba00940258021008200ec4c2857302be123c4de8c8f1932326c61185fd013a215c1c28c970952214201dc039006a012c01280270cba1adc10d86cd0042306424780511b22050464885730c42010400688eb027214841b5803a80a30084020848f0afa36444de8f6f204d00ee286800b0032004c01a8041001a04ec0af8139026e1b6436f814922c20434904803b0c6a2dfc2ad403b834e0a441f04039804e19740128021008209fc01d90ad061a423c37d80388077197402586b704f20064005805109fe13ec27b80d108da30a201cc27f04f2017412b804b0082003401090ad061a423c1e083c5070230a416184970076238c0688cd500722dc419f8b8480730084033847905a6372401c850f0b81019e5c1833f16dd00e601c8c97067e3412028c65d004e002c7b4806704f209fc02587170d6e04ac2a3863700a1019e13c827f00961bec37c86b723aa0bb42e84027804a008401a802702e6379473f814f091e2c9c2be8c190ac2191c0614051809630a430d851923a900b65bd8b85064e2e02013c0250af6016432e8041001a009c03a8067043600b401181f100a1019e2bd805900960104006806680eb010400684f90b9a15ec02c804b057e125c15a827f20aa020c810922f015201448a284051cc2487478081930dbe0fda013c0250af60164020800d004e0afc1618497211a1402013c0250af6016432e804b00820034013802d00cf09fc6148083051e008a016c0250af6086c01686fb02f23e7c1378286805b0104847802c804f009432e804b0082186c10d8f93001a02142bd80590046009c71481631f4a1402028c28f0b9a1aac25180fb09b2439c05884f5077e155c2a48dc9032639fa016c0250af60164020800d004600d414781f10ce2109c1f082fb034d009e6f2808b02e638a481540258cba00d40fa8f31006a07d47c38041006a07d40fb80870cba09fc10d8e3921161d3c31082bf0566044c087857b030e095c380804b001a009471481630a1e1b6403386b708760744213903b00a200b45b68035084e012c5eb802700ea1d643ad87e90f9a031c2288d7d1b12367c1b8848f0769031e6d48da510ae35ba016cb6d17ae317c01680750eb21fa42288c6080cf166c2ce83e1084e0cec029cb19031d009602080870cba09fc10d8e3921161884089810f0af6095c38080130382053c37681150d821afc012825505ea13f427c867709fe11dc3aa8bb316ca2d340298df28097012c0338041018d01e60bc838f148e1ea4870406780ce00d45314067809601040068067088a1b0c363854d006a0624739853d1df6117c03c823d1b1201a601083a507523642033c0351b65013e61f832b1891012e3588069009e153464080211a3e3e2c33b8d2500ce0e940254067888232046d68d1b1a5619ac1008041001a00d403c8d27110e189c30090e11e7e0bec35c8444809700846408f8b00d2347c5c58b890202013c0258041006a095c1d486b500ce0d144708d908203320403481010d6a349a080c041001a00d4080816708b209840e281f5030210841c841c580d2320466a41678c7e320401a81c4820318fc6408035115a040413c873a820318fc01a8c8100d20084080857b04f20f9468f41018082003422c871680d301a408080351e5a0d12034c20300d2013c2a686770202180c162803503aa1e7440f83450966012c38086430c4a189c0b38bb90b9a1ab20b3c04102ce13b431f804b1902019c7c781dc80cf019c128420380d201040b3804f0a9a19dc08086030c7e0b141018215214e077210acc81020218fc13c803500d21cea101c60310721e540ea41dd8e02010400686430c4a111436c815e83ab085484b8c5e80d3010402784ed020218fc0258c81115a095c31f8a67202e019c0344183a0463012034c00d007a28742f48fa9213e01a2080c101030600846c583271afd059e006845902cd019e006806700ba09fc0ea8e4d1fba1afc22241d58026001c28e86eb0af605820c1c4a10966012c6408041001a00d4319844500f2142c3198041001a095c1278251088e)))) (q (q (q (ReplayFast.packedGroup 6 0x281c05e8942840f01041038ea4834b00d412a81a50cda12b20d2c11f18b2091c01a8255042a0104117803f001600bc128805f1ebe0d4c21a82c10042072408f81a50432096c19080f51f822d145638da3068630c4616425b866e226c1948c6e834b091c01a8255042a0104117800b005e094402f8f5f06a610d41608021039209c417f81a506420cdc6d18aa0834b00bc10a8251006a091c02f8f5f04aa12b4020858f058210d408f80f51c060e1c29583c3034a17045ae8b5f1c2d08567fb8035023e0724632802f048e094462c8257085210e400186b5042a3184313826104b600fc84a812f0a9e465c19186010c8620ec3e68309076d098601a8c59085201ac13082ad064a1c94805850303160edc3e7881f0c9211e423d8e0f232d098601a842909ba402c725833d107608043e6835703160eda128c11f0392091c01a8255045619940fe8513008209440038bcb068d0946003825118aa3194625803518b20984638825f04b5098601a82d713ba0fc462d4135927e25a407a80cd0269091e08f802f0392095401a89231d4a0104010843503fa0d4c2568d6b0cda091c0a586ed0ae6098435a87170df60e8c1d784ab05ce03345534265806a047c0e4802f1d4a10d46b581fd03de1ad4093871706061bec1d1879a84c33a9402086ed0ae600d401089230cba469c38b812f0aa2098461e833f184d09860cf90450765095630c861d048f072408f803512463a9403e8021068230f2027c04f066a3102122ca4b21822b1a0e4c6730696072433983130695072630c86110c3a177412184391faa104c0e48b23049d090e2158020839309e445683f2816308c418a813b065a0802017c02f082200bc3398035095a187408f80b0805f00bc21f4091806a02fc0488b2e805f00bc08f8406805f010401a854f039200bc2f884f9087a105451341c9806a01042a7800b0c3a0d4c256866f082e06fc42e8f28823f00d408f85c3087d047e0208fe700960084939807709e2047c1e082bb1991047e020804b24e601dc27885fb06a63f9c01082451f160c8408f81c9013a090c64f411f809649cc2fd83530042010403b84f11fce0914422843d023e3e2c19085f703fa091c1898bc505fa0942123c04b008249cc03b80211fce13c44ac809d01ae0fcc1218ca2848b012c1a99273008201dc2788fe70042052430c866f09fe14148ee8597048a0f8421a830c848b012c1dc85c30879090e0258021041e0d4c93985fb008201dc2788fe706c233040a491210cda00840208cbf06660ee41908cb7039203d43978a8682af055c700423f84d621fa11cc61920923e8c719835284630db41988200845b0f3c1e68e3281c30e8451680e11485089e5608a4501c228ba10dc5631255086610c8c790e0a31ca10cc70319e908561be8215054609dc3848d66842b31643848c60841719cc09c4197832e002466742038172307a100c201040649745694203806a008402a8876840300143a189f283eb107c88c41e78862000a0eecec50b3e21720eac461006907461ed8034838b089c01a41c187fa012a0c3c4b30809059e17c803482970a2402541498b4e012a09cc56f00690496315800c822b0fd4006411384161b0c0c7410d84ae1ea2080c551083503ee8a891371f2a2302074c1a71caa063a068c5952399031e5cf8ba9054a2ed205bca9f0a6a403a05acb8917520aac5da40b1986a33c41548cd481531f6c3754087819a2782042c1f107bd01e632891aa80bf140c02085b908aa163c01f808500ba021c8da805f0e02095c65e83530cba12a4054405f88aa01042c7808500ba021c52c91b5004201e419480b10e02095c6c08d7d06a61974254805f1afd02c60438a590b7200fc5fe408780ba01042c785031ea6165c0438573010a16e401f80090bca1154010865d04fa261426e80b7050902a665d8bdd00be32e202ec08500f201042f284550b72140c43486eb22420ff405482890fb6117402e8413224502a61fe800900420a1414c856f1c0a02c405483fd00ba1f6c8bb814a81630b646174085810a188434080790a06008402085e505ee137422a88690fca46f2042c5b9007e115404290c90b720024340852d09e61152042c5b900121a0422a80b70b720024020912105320f0422a80790776381437580850bca008428183fd0162017403b87db029630941948c4c81630084054c3990831021603c85b900120104010823101520f04042870107320ff4890856f070e1062054c68100f201042f280210a060bdc36180b50b7202a422a40858b72115401f823121920214118807907820eec1c3805d8042017406b4085846201e42dc83c107fa0eec1c38455007e09f402089010bca01dc04286eb0fb6052c20c837306ea31aa042cf8f08a901e602085e5010a140c65985b900122a6c03c8455016202de138852d0d6d02c604e80a9807e432204ec1e7004101e602080790af615d437540798082179404285b9007e140c22a81ad0ab20ff403b8f8f12b21ecc05c8078811714fc35b4085810a02a404580878b7200fc0038455013a021a054c5030082163c04285e508aa08343668cef013a146c35f80a90dd602dc2a3855d016200841f1834512b6031c07487b312b2183405c9201028230aa063c1f300ca256420c89d1134e050410c40b1810a33bc04e851b0d8201042c780a90c42) (ReplayFast.packedGroup 6 0x394010819b033e00f446a908b005a121c0784061801e010402380e500420ccc2bd861f001e28740208047033e00f4845807b0cb639cc030855109ee13ec0c98e91074e438203dc041007a422c0cf819b0af6187c0078a1d008e039400681d9240a058c36f8521034e01ec243806121c200d432081b1244d01ee0168020808f011c0108041006a003c38885c51f16011c77d86f71daa1c4403b8e2b0af601041908dc70026002c026c3fb0359011e023804d1f160082023c7110cb60f0471583c3009a0ff4025857b008230a403d80470266119425e8529099a0ddc364407b808238ac03d8e0b0a7a371a03dc3fd078201340258c2901d2032c1dc8f6500820ff41e0804d009630a459b865b0786003c01090e118322c9c2be8071028e2f7403d8d3f01bd03a602083fd078201340258c29166e196c01080e918310136007857b004201046ff8c19009a3d9427f84fd0e223adc29580e98afa08f40a38cb8809b003c020810f009a07dc2fc404d809a0ee400790e10af63b4c2478c191c5605d47a480cd00ce459c58d80e90ad22db2074c3b907fa15ac3598710809b15ec76983fd0566012c02685951f2e1c44020800d0c2e02860c786b304450136020800d0af6123c60c8ed307fa012c0078021062215f40a387110c2e479432d81a7164e3e5c0c78187009a1d1423e8fb8809b127402640838ac200840a383e30daa124203fc3a5072a073202cc00500420f8c0838b0315de0284583402580420f8c0a3844d039e1452007cf5f001e15ec01080411f1e19744c285590dee2124012803500be047c8d485f514a641b467285d306520c848334025801e3e3c2ac88490dee15442bd8985093219747c980d3008200340fb83fd00961adc0df80250896188433882790c362474493402580820034305818708021402007cf8f0dee010437d85510a96034c006800f033e020c03f81f11ebe1c2c0b283fd004a29448ea91b50c421484074805882cb010401a843d082a17548ea400f9ebe3e3c7bb86f70aaa15442a5855901a615ec020800d0e16465413f82c110ea46d428186210a461484012844b034e1cac0df8687001e19d40b2850083470ff4012416f82de01cc58240e791120b84157888a813f0abc5e940579ae2322c6a7809f05aa015c31480e7034637e2154cd9d1b5e0a946b942a7882e0f5a151c35722e90a7e5ba8bbd0a222ec214dc0350536081e1038096853716fc26b425f84be344a135ceeb08de419212ec05f004209bc1e0826a80b303f42ba805881ef07c407b419d9ace363c16e8c8681f33b1421086fb0af606fc0ba85cf0a0e334412e819d061e03e429089188533304480b8bea85230bcc1838a9b06561a0a147c041166e113c71842898af605d40294285931e03344df426d80422e941e0826c84ef021c70a80cd04ed03f60aa80fc849707ec64a422f808a185c11740df8496008203ac0210082037c03a8a52802b003400a82c284fb0e4c50089f717ea27aa137c26f150909ae02f802104d62a6a13dc07702bd09de4fb823313d509c6664802084df09bc1a183291b0509be660832b196109ae341834321c632b2132c0210daa025a130c07707f906ee0dd8b9e83630eec1e083c70361034e2bd80d284ab08141048a8284a3187c0c7401f803e0d941004247a032021a11ac0b1046a0802111c5930e9108462bd847e83a70d9c10041c9801208aa043c08714d904d609a8988803f007c66141a5980e1c9c600418b96aa2ea41548b88830319e43368a8282a70fbc1004135826a001439e8942826b25d4086c135021a1eca09ac0c7127104360868021006a0154787410d818e00d4191813502a600bc9398f0f031605040668355042a1a14617815f0ae631d41cb83a9021a261485b4153826a0c8c00680c7006a3c3c30383eb0282062c2e781bf0e3612344c1815f02a620bc7558819021a1e1437d8181038e14641538cac83171cd44a84135831600d478785bd07d63bf4207840d026a0844086418b818e074c0f941498cf21ada092c5c90dea05b43e48a6a821b1cd44b840c78e6a1ecc063853d006a088c09285750a0e250c4b686071f1a05240bc86fb1e6223644c282870a32171485b810d08e6052e017927314a5052606380350f66088c4b689430c0e437c4a8857512e2103408f90b70cf60e541078b8f1a6e0eec1df862d1245047e7c6853d006a088c0928f5f0cba10bc36f916108e600bc35b40c78f66031c39a8983006a0fc412a80410042437c10e895112e2028620680a0818f1cd44a140b78a0e2e7c0638467016d03b65aa8ba9055e2ed205fcb9f016f2d541518ba881232e845c5829f16ad00be0d28035005e0854048873512fd024601a81a5005e091c10a402f84a206940e4811f006a01dc13080bf005e3a9430e822f007e00d405b80030c0e062c4d8402f834a00d413080bf04a200bc12d809100ca2b0a017c035005e0d4c12880ed0292052c8d4866d059a15cc13240ed806a047c0e4892306a600840d28261017e094403e83b10e0a03d459786fb01d909864ac802f00ee09440e4811f006a0804046825b12460b3425583a91dbd096e289805f1ebd09460d281c9005e047c01a80411d4a094403b825b04c2000c76f86b5025e1c44281818a84c3256412dc04104ab015401a4251808200d410a8055048f1cd469e42158736)) (q (ReplayFast.packedGroup 6 0x7ca00bc03500ee04bc775852d002d00ee09684ee807300c412180350782008438885eb04dd00c61fe80158312003e01a800e802748440e6400f891e003c0098015008200340df85cf09190056005801503f6003c142802110ba019c1cb80c1002a2abc005800f050a004c01083e3019a2c2401880bb010e01b47864015801e00540668c18802b002c007828500260f8c4ff8031010e13fc58280730042050401d8b1b0ae616f400a8f11031a16243b8803911222bc201cc56d163605b437a8eb302f5005600582850ada021c2e7804109f221743f18b0f00ce385455d85b308d62e7409240138016003c2478c19019a01041f180210076004c0af89bd0496021c005828509fe05ba009c48f001e3064066804100160f8c010803b137a057c125800f18320334247801309fe2c12009c65d091e003c60c80cd162a0ff402586b709fa13e434b874500c62c3a007c013007a002c1f18015001d004e60c8005001600841f180310072011c00e8013155e13fc593856d0c09011e00585ac806300f4023848f0061011e1fe804b0cba1adc34b8573130a002c01081fb09fe13e460c848f164e033414280670ada2c6c11b8b0e806315cc4c2803d00ce0ff4025865d0d6e095c005828500420e5c34b83fd00960d8c020800d07c6306406681411636241c48586f50b7a1c6c02386cd0dbe10ec55d840b0e6221ac436877d0f7616043e281c703960d440b88031243e06e40db8f42808f06fc2e7869706c615cc020800d0e1e3b4c2ac84011ba23c7c58483ff01b613ac39890eb161d00f60d18f5e8077001400189bf02820ea41cb813115e23d7c7da89850d9a2c142b98b15065e28ec01d84fd056100ee0028b09038211a4557847d02f500e601c8015000500e60058002806f052454f4027827210e2012c319031d005603490e08027123c8708c19003a36440da8508801f123c60c801d0afa023c6c8400b802a010400592370af6003c023817900a63cc430986fb004a1b0c0068039050e0f141e083fd0c6601dc0c780c714a618b40198b190ebd002e023800f00820054847800b22260f04009807707fa012c84781730e9e15ec013803b0359004e0238041002a423c0b9800b00261d3c2bd804d008e003c0208015211e002c88983c10d86003401b8035214e174c37c80c714a500de0238041002a00940fb8026804b011c0208015006e437c1dc83fd009615ec007908f0e9e00941448ff503b2006427d84f72042186c22d4037804a05d42e78015008e15ec020800d0df63cc491b86130a0e18bc0d380f9050d009600a8047008206f40f58026803b123c061401580fe007403b8047001e010400a82c9004a00dc0408059007a0a242ca859703fd020603b83bb03c6028c870403d806e0094025800f00fe0054164801d00ee011c3668021008201641068dff05123b9c188842721c21b0424783e104fa06cc2d284d30b7600f40a3857c807b00841f181cb0efe1ef401e835080b3012c6144037804a003c03f8015059200740568077008e15ec020800d22920ae406480c501960b0c01b81f10a1a05cc425835f0c16170402c861306ba438202cc1f100ee03dc1fb842701e6129a012c2610039005600e807707fa007403f80ad00ee011c0078041001a012c52e805901ca00ec04080890c3600540f880b30196212c60c8b270e8a15f42de802480b3011c03f800f003a01646db809900ee297402584ff09fa15ec30f8041001e011c310820d21c2003460c803d164e1d14041857d0db2028454b405980fe00745468077009602b4020800d07c6186c05980c901960b0c60c81f10e8a05cc425813d09fe15f409f8cdd00b102b603b8047001e15ec020800722be444c1fe804b015a04b430d40ad801e15ec020800d0026098c03b90e10592109c051c48f16da00f40e68bf51b0e102425c407f803a01dc02381bd07fa00e201ec07f004100de35e90e0803b15ec30f801d001e010401b80ad043a093c02380350b0e00f441e802101460cca056c01d0082011c0078037006a161c2bd861f001a1b6436f818f034e031c0568507006a148401080df052e06c43208ba481bf294c833906d0bda0c9c5c540c788ae00ba00ec037007a15ec30f8047001e010406f8415003a094c8b38177035a085c888401d806e105406f8041008e003c01a8587007a20f42bd861f001a00740bb81ad01461b6436f9189052a063a00ec03701be0104023800f006a161c01e8021003a0cca056c041008e003c01b80350b0e018200ec4150082011c00780350b0e20f42bd861f001a028c36c86df029e055417e801d2311028e01a80210082419432080a30956083c68f825f17d1028e04b80350042044403d80ff01721dec219810b14422a1c7d88a64806f031c06f8047001e15ec01e8ff51b6e187c020800d07fa012c52e8c29008603a4129803720ba05cc0d781f7084603dc32a80ac806f012c023800f1b6e29746148041001a1b6436f80fd22c2028c01b40e9801a44440f086d90dbe11ca06fc41f2139031e2bd861f008e003c1fe80c7049e211c7628038818f011c007857b007a3fd46db826718320014063802103ee43844398b6d04660732063c0051eca0084123806704ee0e5468a8bf304d201c469a8bee80f7031c163403d8082011c00780e5007a01861998020807b01840208047001e) (ReplayFast.packedGroup 6 0x4302020c0010a0600ec75286730c3212b433084b70a42062c5d6892b087100fe1088452804f0004013403b8002010c2818619007e0104264803b095a428c33781930bfd0106000850b053a0824339818e807f13240fe403b8c3219cc26484ac804304b4010403180021492016c001087100a6000832d03a5003e00787108043000409140038002000a007c001001e19742988231022a193432a8377004215cc0d3862d00022a0c05384fd09cd0086000800f0cba14c411880b10042000432e800f0a622a0c3268655014e120c05a83770462010c014836707aa2a942734029800202c4118823503ae0582010ce2b22c5003e000800f0caa19741208a9f0456171402483cb06d1005e00086550cba2a7c46082f10cf21822007c0010872003c00ac0011181003e00086550cba08ac2e284df00920364112857c801b2a7c000c001001a012c02f80410a26153c29a8021006200bc7af8adb12b209940238096801b0054006800e802b0624006c00100be0084020800d002e0974137822f0d6e0104000857f0bc2177c2ee80450962005401485170ba649cc19084f503ea1ab2014c12d077210f200bc00d008200042c785eb0d6e005c014807709fa13c200bc00100be17ac38884cb0bc2172c02480410b1e005401082910276371c912815b009a03d421e895900ee437c1cd8135216608647e08ebd04890036000805f001a17ac531400d8002017c12e84b11ebe0d12005c16b0531000600580010311002e0078001800200ec00a83fd00ee052a000c03b00160054020802107c600b400690490dd61ba48368a530aea410c2df8613016604fc1fe807721be13ec27a86150d2e256401e87b30002071c0cf877b0f0209fc7b5876907e63c0c1d58b1e801b00ec00a802107fa01dc006906d237e41ac1e28341171601d2006c3fd0076002c016801500420104344868f12b2013c04883b1002e104c020800d005a0ff401d80c702f20a2c37f843d007e291c4698d5c809f0ff403b80210082133c2e984d1089e025c132905d008f051c660403f802a13240dd402d87fa1c742f7850b0bc200ec005801500ee00b42cb859d07860ef40e1843d008e005c01f8199152a1062023c00b004201042f68d770152332201fc92320c20dc46b5402d80761c742858015005a1b0c0238a53012201f425d803e808f002c4ac80770042011c2c8804f099e113c147809704ca051c5bc404f802a0084836906b0e460d045ca4047802a38cc03a402d8076002c38e850b002a008402083e1086a07549138f8b005a08e201dc03b008e01042788e2f09fa174a01dc3fd008e00ec264802e80770054010811719ca02741fe802101aa01041fe801520da0084194906707860f1421e8047001a15cc02781f3019e00ec166848d179210da027c5cf03de18b200bc0151246294c0108333002e0ce2023c3fd002a294c017868f0d1202440dd8021008e0ccc1e283c3002e12ec03e904704c9011e1fe801514a600bc347868912460a84010804107c6057c02380d712b20eb41cb841901ea104c5a285bd0e36013c366904b1f461cb41f0886503663ffa027c3fd002a294c0178021012206ec7c583c507860512026c15b08de058a01fc46f04c900ee094843c802f010482580472379005600a801707f900e66c8873723c5005e010804107c6005c33983c7005e00e40538fe71d2e12fc26884cf07820f241c18b61007e186427685a90b9e154c01d8deb0a4e35dc09f807700ca0144023851901ae00f44ac841909f616f41cb840d1c4e2ca42b38b448077005c01c83c7014e0f241e0803f00821bac01d804c807f00bc25f84d116c2133c0208fe71d1e09c401dc27b0c8100e601d8017079200bc020800d07820eec347804d009e017c1148ccf032e00e401f8e05012e099403c84570d9615142ac81ad0042256420c825901ad013e01d83c100c1013600b83c10082008412d8332808f010400680468077005c01786730082003401d868f0016057c023c53d0ae6094201dc017079200bc1e3803b0a0e011c2e78144808f005c01784fd002e00ec1dd843d008214d40f9819f008e2f2446e83f2808f005c1e3802f0792141c0a2403b8782005c02085350042057c3758077090a013a01cc017005e010402f8adb199d005e00b805f007200ec0058041001a00841e083bb078e09b4199815f0a0e14f429085730dbe187c04d4039877600ec01c803b001610f4857843d025a010401d800b078e10f402386130a760f245529272808f0f2409686b724e607cc2978657098e173c44a81e8807b0e74901403b804201041e083bb078e0f2400b86eb22423ea402e8507007610f41998ba5027e147429085db0b520a4c4ac8047015e033c04586ab09ee1ecc309890109c60b6c18286390cc6156c139823b0efe3f0c09b8199030a1dd401e4047802e017401d8041077610f4375850722420f241e08021066614845d285db12b20a4c09f800d09fa13ec3d980b90c721dfc3ba803d03e6067c07e84331f860fca01ec02103da033406b811b07e6381420c839702da06441f4403b814e005c02086eb07920f1c1dd843d025a141c6bb92730c8211742a08aa4802f090c0208031006a163c01c83c10776008421e803b04de17ac32986b70a5e005c01e90df232a14b417684e104d603d409a82150432091201ec8eb1baa))) (q (q (ReplayFast.packedGroup 6 0x11ca033c01b14b900de10286170c9a0092010c05d000200ec01b8c7e802f01040348021002e1a3c2604017802a01a403380170422112c01280450c9a1aa400c918d00223c8c07540678cce0202012c1ab08960092010c069008204ac03340178042005c04685e700d20104264812b02420c0425985f70052469c1294021808201a42f785f30bce00842594017808201b4046806900ea0c041818041002e12ca03ad0550bb21352036c04100cf1ad4025c27f0022002e005823f0305008e0a6857b22be008a01bc409009600da002c03d000a2832032c14302a1004e0d4806480030004009401d80020072032c001155d017e00081dc80bb0004061405b800218ea02cc0010b6d015e000823c80ab000460c405380023852028c0011b99013e000857c8073000401c404d80020fe2025c00107b9012600081f6808f00044844045800207ea021c00103f100f60008b0e80770004213403780022af201ac001163500ce0008af0805f00045b6402d80021d12015c37b003d00a60008344804f13fc00f402188ae49ca00fc001164d006e0008660802f012c1bf8016803311d4124863c802b0004100800307de3062008c00121c1003e25980368013116401b844a800f022c6c34001805a006c1e983d1003200540178413082a0024008805d040a001c01a80530042418c4ac89a3001e007c31085c112562d842a8847f0e2e19e432e824d024e0002010c03b0069007e371800e8037005401780110019006601684150012004404780350b4616942b1805e802b13f40034011800e04b402c40098022002401a802d082a0174257802f217a020c116804d06cd0026016841500ba12bc0038077006a01a404c80150796082c10d802f001200642df815d06c9005e00d80288023001c01a80210029001e0038035005a004403f83cb079a0f3c041804100d238cc0174011803e00a400d8015008601f2003c011006a00f430b822b000e00cc015802d001204e42f382e90cf2005c10580490a6214cc0018415082e040c00090310cb614048fb80551efe266200bc02b006a00f4008805d0c2e08ac00480070a6200cc800864d051a009c17484f5002e0a5420b8105000240c4831805b040500f6019802b0022017401e80472002011433e80090415011e008802b007a00bc022c035006e1c440138621039100f600881c5005500ce0158011038a017402c82050146027c0f9800d062600bc34482108057004401588f9011e00bc33e80350a26016426f80670926027c04381f321f6055c03d804712b100ae00880350066188432f800d002200d401986210456002403385871ec2197c434805909be182426d911f00ea07cc0ab806507fe00ac0364033806a00cc277808f00ce00b403683ff082e104c015403380620282013c0270019004602c8011006a00cc05285e2806700442778033005a105c2098011008a019c01a805100be13747af80030f662a8401e80dd0a2e013a028c205006a00b4019800300a2025c0d384170022019c0428056812f000c110862104020cf40504057806a000c12b865103b61adc31b86a7000600d4027805b0e4e40c4086805701c6254a042c0450fce13d4334405b81c21cd41134033802200bc268802d1d2e133c30e8fe7082e104c102803503e6178c0ab80a5012e00cc08080d30af61c4c1ac80608067178c05284d1099e3f9c0ab84bf0c3a1a24019859b00be13741ab829e8067178c052820500660fdc2d083cf0ca202743f98368802300b402d8035082e00440548085014e00ec23140a780ba0884102817d0d1208444ac408580ba02a4047821f0442081401a80a701560da418b80d31f32069c0d5849f010902ae01a850300060fc47af840281530164868802c805700ac3d9405b805e0046006802d040a017411080110f663d7c32e86db006e1adc0c78139042243d4171849a802300d4036802d082e104c047800d00ce0ffc008802b219219740b386b68057000c0068281154200f420c80dd23fa1e3476582e506e6315c1578d80802300d4016800300ba087c1108417001a019c1028533005600dc09c801100b62a8401e90c101ba0abc645405b8896016a04ec1a1232a0664726408f811e00b41e5800c811f01740178035005a0f2c1e683cf013a023c25d829a814f00ec4ac40a380ba0d641ab80350e22036405184df006a00b41e58206814701741ac8f5e8003000407340a180020aa201bc001006d027e00082a6813b000405f409b8002095200fc001003d0266000818a812300040d2408f8002451a046c0010301022e00081e68113000407d408780020342042c0010109020e000829c8103000429b407f800209d203ec00102b101e600082ce80eb0004817406d800245fa034c0011d49019e0008fd480cb000476040618002065202fc00107bd0176100800101190166000843e80ab027c6034053800203b2028cd67054a3632027cc8b054a3212026c01b06c9012e000837f003d01060008a82807f184c08940338002199c01984ef0bc601140428dc9054621a405b83788077000402a401b80021864281803b1d4a2eb40c58673095a1984020803f03a2006c495802c80370004020803f00363b0201fc35b07b1006e00085030076198475286730c32010400d8139082e10540559065210600fc03b89590f66011e550803d0172) (ReplayFast.packedGroup 5 0xe3401f8007000601541f88186801701ac00187250e5200a400280010df626147c785730072013c02a805f00ca0072003c009005e0054009800d007a000c39280350052001400086fb1ce6007c2c28807101a192c3b68007002226147c785730072013c4898054800f002401780150232004a002c003001e0c8c1b7800d001200a43808003000a00d404583e7000e004432e860f1866362c31282131a3d001e0068005006a000c1f3872706de0024017823304ae022c001842d000e33bc6c68d470076077c5e7830b0ec20674697800a800b005c027836f002a004c0068023001200bc014800300620154247872107e200840088053003205fc01c80051f1a0b240c3801a8043015400183f1002e013c00a8009005219743078c330096034c7f98039008a420429c401b8356354200cc9131fda29aa00bc04d001a008c00480290006141c2b986e31eea01542478f5f1da6014c896872707e21c946b184a10966009200ac015001a00240178029000613f427c84ff005a007c2478005006a005c390804f03ca3dd40194017801a00240178035007a1a6c031400f80320802006c00d003e0024017802900aa123c066801d002e004c00780dd1cea008427b8108802f009c006c00d0072005c02d801480330fbc02a4017802e00740668054802f003401c804f002e00447e988310eda209c0858029001200bc00c80552302000471586cd06f613f40164019801200bc00980dd1fad005e0148f5f1f1e1b342ac8f6f027e3e4c424800f80aa0334024400d8ace00240178029001a004402a848f019a397c02e8829128a192c00089851ebe15cc3668913009d00362478029001a0004039800f1e6620ac00b82011eea013c3ba8055019a04740b4805c802f1dd403983a9031a050402a400f8b620152006c5af1bd1002601480170e22006c00b8009001a00a400a86e10db64584311802d0032112c371804f0d9a39cc015400d8e860162004c023002e006c014801514ba00340168009003e003c00c8ff3004900662f784b30875003e66584a10081003652e80150c46153435286a90082332c0124009895211e40148017001a015c027802300061c9c392848f001100367108014801312a423c8029002a006c2af800114ba005c19182d10006143c25a80890166150c03482cb001e003400480111956009410886b1003200e4049807302da0e7c077828317f5008e02387371261005e03380290cb6193432a801b002a000c52e8017040a32ac01b81a70bde1a94259818700f219fc2d284a50a020184095812d06ae008c3938d070071019e014864d0caa006c00a854d0136019c02080370bde)) (q (ReplayFast.packedGroup 2 0x19340c38055004a054a007cf75088608040c783ed030d002e00584f5000d002e00a8005000200a479886fb0e2e15cc02787110072004c003800909ee007c0378003001a1c94393802d00a23e9c25a8c1d17c602f425080431ffa3c6a004c029000a000437d8015001239cc00580951e6205e47158f8d143a) (q (ReplayFast.packedGroup 1 0xc39280070012002c31f86550cb61974326801f002201c4007804f090200b400b83ed1816024410086db08ad005e014800b0006003401180070caa) (ReplayFast.packedGroup 0 0x123c0028001002a004c00680230052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29071 : (runProg 6 (evenMask 217) (s29071,get4 s29071 0) p29071).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [29] [40, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [18, 23] [40] 0 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [18, 27] [40] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  intro h16 h24 h62 h64 h78 h88 h92 h93 h104 h112 h120 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29071 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3677,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5156 u78 78) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1577,(R (R Z6820 u24 24) u88 88),Z1577,Z1577⟩,(R u49 Z2525 49)⟩,⟨⟨Z178,Z4060,Z178,Z178⟩,⟨Z1042,(R Z5402 u127 127),Z1042,Z1042⟩,⟨(R Z1863 u40 40),(R Z7065 u16 16),(R Z1863 u40 40),(R Z1863 u40 40)⟩,Z2734⟩,⟨⟨Z346,(R Z4512 u127 127),Z346,Z346⟩,⟨(R Z1197 u88 88),(R Z5706 u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R u104 Z2097 104) u112 112),(R (R Z7353 u16 16) u92 92),(R (R u104 Z2097 104) u112 112),(R (R u104 Z2097 104) u112 112)⟩,Z3052⟩,⟨⟨(R u107 Z557 107),(R Z4884 u112 112),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1400,(R Z6252 u16 16),Z1400,Z1400⟩,⟨(R u45 Z2300 45),(R (R Z7639 u24 24) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z924,(R Z5203 u112 112),Z924,Z924⟩,⟨(R u93 Z1610 93),Z6893,(R u93 Z1610 93),(R u93 Z1610 93)⟩,(R u113 Z2557 113)⟩,⟨⟨(R u1 Z213 1),(R Z4166 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1102,(R Z5483 u112 112),Z1102,Z1102⟩,⟨(R u109 Z1930 109),Z7191,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z2812 u56 56)⟩,⟨⟨(R u104 Z383 104),(R Z4654 u112 112),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1304,(R Z5802 u112 112),Z1304,Z1304⟩,⟨Z2200,(R (R Z7425 u24 24) u88 88),Z2200,Z2200⟩,(R u64 (R u62 Z3162 62) 64)⟩,⟨⟨Z604,(R Z4951 u127 127),Z604,Z604⟩,⟨Z1422,(R (R Z6404 u24 24) u88 88),Z1422,Z1422⟩,⟨(R u109 Z2323 109),(R (R Z7663 u24 24) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3810,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z970,(R Z5291 u127 127),Z970,Z970⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6936 u92 92),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R Z2649 u56 56)⟩,⟨⟨Z268,(R Z4296 u112 112),Z268,Z268⟩,⟨Z1139,(R Z5571 u127 127),Z1139,Z1139⟩,⟨(R u104 Z1981 104),(R (R Z7236 u24 24) u88 88),(R u104 Z1981 104),(R u104 Z1981 104)⟩,(R u113 Z2924 113)⟩,⟨⟨Z471,(R Z4760 u78 78),Z471,Z471⟩,⟨Z1322,(R (R Z5856 u112 112) u127 127),Z1322,Z1322⟩,⟨(R u107 Z2227 107),Z7459,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5020 u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1497 93),Z6500,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),Z7773,(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3876,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z998,(R Z5351 u127 127),Z998,Z998⟩,⟨Z1779,(R (R Z6977 u24 24) u88 88),Z1779,Z1779⟩,Z2674⟩,⟨⟨Z310,Z4392,Z310,Z310⟩,⟨Z1167,(R Z5633 u112 112),Z1167,Z1167⟩,⟨Z2022,(R (R (R Z7308 u16 16) u24 24) u88 88),Z2022,Z2022⟩,Z2987⟩,⟨⟨Z509,Z4806,Z509,Z509⟩,⟨Z1352,(R Z6108 u16 16),Z1352,Z1352⟩,⟨(R u43 Z2244 43),Z7536,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3388⟩,⟨⟨Z772,(R Z5078 u78 78),Z772,Z772⟩,⟨(R u93 Z1518 93),(R (R Z6769 u16 16) u92 92),(R u93 Z1518 93),(R u93 Z1518 93)⟩,(R u113 Z2508 113),Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3683,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5169 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1589,(R (R Z6826 u24 24) u88 88),Z1589,Z1589⟩,(R u49 Z2529 49)⟩,⟨⟨Z185,Z4092,Z185,Z185⟩,⟨(R Z1068 u29 29),(R Z5416 u127 127),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨(R u104 Z1875 104),(R (R Z7109 u24 24) u88 88),(R u104 Z1875 104),(R u104 Z1875 104)⟩,(R u120 Z2763 120)⟩,⟨⟨Z350,(R Z4570 u112 112),Z350,Z350⟩,⟨Z1270,(R Z5763 u112 112),Z1270,Z1270⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7360 u16 16) u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u64 Z3070 64)⟩,⟨⟨Z568,(R (R Z4897 u112 112) u127 127),Z568,Z568⟩,⟨(R Z1408 u92 92),(R (R Z6302 u24 24) u88 88),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2308 45),(R (R (R Z7645 u24 24) u88 88) u92 92),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z931,(R Z5217 u112 112),Z931,Z931⟩,⟨Z1625,Z6906,Z1625,Z1625⟩,(R u49 Z2579 49)⟩,⟨⟨(R u65 Z227 65),(R (R Z4186 u78 78) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1112,(R Z5498 u127 127),Z1112,Z1112⟩,⟨Z1943,Z7198,Z1943,Z1943⟩,(R u120 Z2820 120)⟩,⟨⟨Z390,(R Z4676 u112 112),Z390,Z390⟩,⟨Z1310,(R Z5815 u127 127),Z1310,Z1310⟩,⟨Z2204,(R (R Z7430 u24 24) u88 88),Z2204,Z2204⟩,(R u64 (R u62 Z3174 62) 64)⟩,⟨⟨Z613,Z4970,Z613,Z613⟩,⟨Z1427,(R (R Z6458 u24 24) u88 88),Z1427,Z1427⟩,⟨(R u109 Z2328 109),(R (R Z7678 u24 24) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z981,(R Z5302 u127 127),Z981,Z981⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6944,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R Z2653 u56 56)⟩,⟨⟨Z285,Z4324,Z285,Z285⟩,⟨(R Z1143 u88 88),(R (R Z5580 u112 112) u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u104 Z1985 104),Z7246,(R u104 Z1985 104),(R u104 Z1985 104)⟩,(R u113 Z2937 113)⟩,⟨⟨Z483,Z4769,Z483,Z483⟩,⟨Z1326,Z5958,Z1326,Z1326⟩,⟨(R u107 Z2232 107),(R (R Z7503 u24 24) u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3318⟩,⟨⟨(R Z693 u16 16),(R Z5037 u112 112),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1501 93),Z6576,(R u93 Z1501 93),(R u93 Z1501 93)⟩,(R u45 (R u43 Z2394 43) 45),Z3579⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1005,Z5373,Z1005,Z1005⟩,⟨Z1784,(R Z6982 u92 92),Z1784,Z1784⟩,(R u49 Z2688 49)⟩,⟨⟨Z328,Z4424,Z328,Z328⟩,⟨Z1185,(R Z5644 u112 112),Z1185,Z1185⟩,⟨(R u104 Z2028 104),(R (R (R Z7320 u16 16) u24 24) u88 88),(R u104 Z2028 104),(R u104 Z2028 104)⟩,(R Z2994 u126 126)⟩,⟨⟨(R u43 Z519 43),(R Z4821 u112 112),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1356 u92 92),Z6136,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2248 43),(R (R Z7569 u24 24) u88 88),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3395⟩,⟨⟨Z776,(R (R Z5101 u78 78) u127 127),Z776,Z776⟩,⟨(R u62 Z1535 62),(R (R Z6781 u24 24) u88 88),(R u62 Z1535 62),(R u62 Z1535 62)⟩,(R u113 Z2512 113),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3708,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z904,(R (R Z5178 u78 78) u112 112),Z904,Z904⟩,⟨(R Z1594 u29 29),(R Z6843 u92 92),(R Z1594 u29 29),(R Z1594 u29 29)⟩,(R u113 Z2549 113)⟩,⟨⟨Z190,(R Z4124 u78 78),Z190,Z190⟩,⟨(R u93 Z1077 93),(R Z5438 u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z1880 104),(R (R (R Z7176 u16 16) u24 24) u88 88),(R u104 Z1880 104),(R u104 Z1880 104)⟩,(R u120 Z2773 120)⟩,⟨⟨Z354,(R Z4588 u127 127),Z354,Z354⟩,⟨(R u93 Z1281 93),Z5771,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2175,(R Z7374 u16 16),Z2175,Z2175⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R Z588 u16 16),(R (R Z4916 u78 78) u112 112),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1412,Z6316,Z1412,Z1412⟩,⟨(R u109 Z2313 109),(R (R (R Z7650 u24 24) u88 88) u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3764,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z936,(R Z5242 u112 112),Z936,Z936⟩,⟨(R u64 Z1638 64),Z6914,(R u64 Z1638 64),(R u64 Z1638 64)⟩,(R u113 Z2604 113)⟩,⟨⟨Z244,Z4224,Z244,Z244⟩,⟨(R Z1119 u24 24),(R Z5516 u112 112),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1965 u40 40),(R (R Z7227 u24 24) u88 88),(R Z1965 u40 40),(R Z1965 u40 40)⟩,(R u120 (R u104 Z2869 104) 120)⟩,⟨⟨(R Z400 u88 88),(R (R Z4706 u112 112) u127 127),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1314,(R (R Z5831 u112 112) u127 127),Z1314,Z1314⟩,⟨(R u43 Z2213 43),Z7435,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3237⟩,⟨⟨(R Z617 u92 92),Z4983,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1435,(R (R Z6468 u24 24) u88 88),Z1435,Z1435⟩,⟨(R u45 Z2333 45),(R (R Z7685 u24 24) u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3524⟩⟩,⟨⟨⟨Z88,Z3847,Z88,Z88⟩,⟨Z985,(R Z5322 u112 112),Z985,Z985⟩,⟨Z1755,Z6950,Z1755,Z1755⟩,(R u120 Z2661 120)⟩,⟨⟨(R Z295 u78 78),(R Z4351 u112 112),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1148,(R Z5597 u127 127),Z1148,Z1148⟩,⟨Z1989,Z7263,Z1989,Z1989⟩,(R u62 Z2958 62)⟩,⟨⟨Z495,(R Z4779 u112 112),Z495,Z495⟩,⟨Z1333,Z6044,Z1333,Z1333⟩,⟨(R u107 Z2236 107),(R (R Z7510 u24 24) u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3327⟩,⟨⟨(R Z697 u16 16),(R Z5048 u112 112),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u93 Z1506 93),Z6696,(R u93 Z1506 93),(R u93 Z1506 93)⟩,(R (R Z2457 u16 16) u40 40),Z3598⟩⟩,⟨⟨⟨Z160,Z3885,Z160,Z160⟩,⟨Z1019,(R Z5381 u127 127),Z1019,Z1019⟩,⟨(R u107 Z1827 107),(R Z6992 u92 92),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2713 113)⟩,⟨⟨Z334,(R Z4450 u112 112),Z334,Z334⟩,⟨Z1189,(R Z5667 u112 112),Z1189,Z1189⟩,⟨Z2048,(R (R (R Z7334 u16 16) u24 24) u88 88),Z2048,Z2048⟩,Z2999⟩,⟨⟨(R u43 Z532 43),(R Z4844 u112 112),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1361,(R Z6172 u16 16),Z1361,Z1361⟩,⟨(R u107 Z2270 107),(R (R Z7574 u24 24) u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3432⟩,⟨⟨Z820,(R Z5115 u78 78),Z820,Z820⟩,⟨(R u62 Z1539 62),(R (R Z6794 u24 24) u88 88),(R u62 Z1539 62),(R u62 Z1539 62)⟩,(R u113 Z2516 113),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3715,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z920,(R (R Z5191 u78 78) u127 127),Z920,Z920⟩,⟨Z1603,Z6852,Z1603,Z1603⟩,(R u113 Z2553 113)⟩,⟨⟨Z194,(R Z4138 u78 78),Z194,Z194⟩,⟨Z1091,(R Z5468 u112 112),Z1091,Z1091⟩,⟨(R u45 Z1892 45),(R Z7183 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2802⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R Z4618 u127 127),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1287 93),(R Z5780 u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2180,Z7409,Z2180,Z2180⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨Z592,Z4938,Z592,Z592⟩,⟨Z1417,(R (R Z6354 u24 24) u88 88),Z1417,Z1417⟩,⟨(R u109 Z2319 109),(R (R Z7656 u24 24) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z960,Z5268,Z960,Z960⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R Z6928 u16 16),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,(R u113 Z2616 113)⟩,⟨⟨Z261,(R Z4252 u127 127),Z261,Z261⟩,⟨Z1129,(R Z5531 u127 127),Z1129,Z1129⟩,⟨(R u104 Z1973 104),(R (R Z7231 u24 24) u88 88),(R u104 Z1973 104),(R u104 Z1973 104)⟩,Z2893⟩,⟨⟨(R u65 Z437 65),(R Z4746 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1318,(R Z5844 u112 112),Z1318,Z1318⟩,⟨(R u43 Z2223 43),(R Z7448 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u64 Z3270 64)⟩,⟨⟨(R u45 Z627 45),(R Z4997 u112 112),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u93 Z1493 93),(R (R Z6484 u24 24) u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7736 u92 92),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z991,Z5331,Z991,Z991⟩,⟨Z1772,(R (R (R Z6972 u24 24) u88 88) u92 92),Z1772,Z1772⟩,Z2669⟩,⟨⟨(R Z299 u78 78),Z4372,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1162,(R Z5624 u127 127),Z1162,Z1162⟩,⟨(R Z2017 u40 40),(R (R Z7297 u16 16) u92 92),(R Z2017 u40 40),(R Z2017 u40 40)⟩,Z2975⟩,⟨⟨Z505,(R Z4798 u127 127),Z505,Z505⟩,⟨Z1342,(R Z6062 u92 92),Z1342,Z1342⟩,⟨(R u107 Z2240 107),(R Z7527 u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3352⟩,⟨⟨(R Z748 u16 16),(R (R Z5068 u78 78) u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1514 93),Z6739,(R u93 Z1514 93),(R u93 Z1514 93)⟩,(R u49 Z2496 49),Z3613⟩⟩,⟨⟨⟨Z166,(R Z4032 u112 112),Z166,Z166⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5392 u112 112),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1837,Z7029,Z1837,Z1837⟩,(R u113 Z2720 113)⟩,⟨⟨Z341,Z4484,Z341,Z341⟩,⟨Z1193,(R Z5693 u112 112),Z1193,Z1193⟩,⟨(R u120 (R u104 Z2085 104) 120),(R (R (R Z7339 u16 16) u24 24) u88 88),(R u120 (R u104 Z2085 104) 120),(R u120 (R u104 Z2085 104) 120)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u107 Z548 107),(R Z4867 u127 127),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1383,Z6228,Z1383,Z1383⟩,⟨(R u107 Z2277 107),(R (R (R Z7633 u24 24) u88 88) u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3439⟩,⟨⟨(R Z828 u112 112),(R (R Z5133 u78 78) u112 112),(R Z828 u112 112),(R Z828 u112 112)⟩,⟨(R u93 Z1550 93),Z6809,(R u93 Z1550 93),(R u93 Z1550 93)⟩,(R u113 Z2520 113),Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3679,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5160 u78 78) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1578,(R (R Z6821 u24 24) u88 88),Z1578,Z1578⟩,(R u49 Z2526 49)⟩,⟨⟨Z181,Z4064,Z181,Z181⟩,⟨(R Z1063 u29 29),(R Z5403 u112 112),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨Z1867,(R (R Z7083 u24 24) u88 88),Z1867,Z1867⟩,(R u62 Z2751 62)⟩,⟨⟨Z347,Z4556,Z347,Z347⟩,⟨(R Z1198 u88 88),Z5755,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2102,(R (R Z7354 u16 16) u92 92),Z2102,Z2102⟩,(R u64 Z3063 64)⟩,⟨⟨(R u107 Z558 107),(R Z4889 u112 112),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1403,(R (R Z6254 u16 16) u92 92),Z1403,Z1403⟩,⟨(R u45 Z2301 45),(R (R Z7641 u24 24) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3741,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z926,(R Z5207 u127 127),Z926,Z926⟩,⟨(R u93 Z1612 93),(R Z6901 u16 16),(R u93 Z1612 93),(R u93 Z1612 93)⟩,(R u113 Z2558 113)⟩,⟨⟨(R u65 Z221 65),(R Z4168 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1103,(R Z5487 u127 127),Z1103,Z1103⟩,⟨(R u109 Z1931 109),(R Z7192 u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u120 Z2816 120)⟩,⟨⟨Z384,(R Z4656 u112 112),Z384,Z384⟩,⟨Z1307,(R Z5806 u127 127),Z1307,Z1307⟩,⟨Z2201,(R (R Z7426 u24 24) u88 88),Z2201,Z2201⟩,(R u64 (R u62 Z3169 62) 64)⟩,⟨⟨Z606,Z4960,Z606,Z606⟩,⟨Z1423,Z6436,Z1423,Z1423⟩,⟨(R u109 Z2325 109),(R (R Z7665 u24 24) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3811,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z971,(R Z5293 u112 112),Z971,Z971⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6937,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R Z2650 u56 56)⟩,⟨⟨Z270,(R Z4310 u127 127),Z270,Z270⟩,⟨Z1140,(R Z5572 u112 112),Z1140,Z1140⟩,⟨(R u104 Z1982 104),(R Z7238 u92 92),(R u104 Z1982 104),(R u104 Z1982 104)⟩,(R u113 Z2928 113)⟩,⟨⟨Z472,(R (R Z4763 u78 78) u112 112),Z472,Z472⟩,⟨Z1323,(R Z5861 u127 127),Z1323,Z1323⟩,⟨(R u107 Z2228 107),Z7464,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5028 u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1498 93),Z6504,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2382,Z7778,Z2382,Z2382⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3877,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z999,Z5353,Z999,Z999⟩,⟨Z1780,(R (R Z6978 u24 24) u88 88),Z1780,Z1780⟩,Z2678⟩,⟨⟨Z320,(R Z4402 u112 112),Z320,Z320⟩,⟨Z1168,(R Z5637 u127 127),Z1168,Z1168⟩,⟨(R u104 Z2023 104),(R Z7309 u16 16),(R u104 Z2023 104),(R u104 Z2023 104)⟩,Z2988⟩,⟨⟨(R Z510 u78 78),(R Z4808 u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1353,Z6112,Z1353,Z1353⟩,⟨(R u43 Z2245 43),Z7562,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3392⟩,⟨⟨Z773,(R (R Z5083 u78 78) u112 112),Z773,Z773⟩,⟨Z1519,(R Z6772 u16 16),Z1519,Z1519⟩,(R u113 Z2509 113),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5171 u78 78) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1590,(R (R Z6827 u24 24) u88 88),Z1590,Z1590⟩,(R u49 Z2530 49)⟩,⟨⟨Z187,(R Z4104 u112 112),Z187,Z187⟩,⟨(R u93 Z1070 93),Z5419,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 Z1876 104),(R (R Z7114 u24 24) u88 88),(R u104 Z1876 104),(R u104 Z1876 104)⟩,(R u120 Z2764 120)⟩,⟨⟨Z351,(R Z4571 u112 112),Z351,Z351⟩,⟨(R Z1275 u29 29),Z5765,(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7362 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3080⟩,⟨⟨Z579,(R Z4902 u127 127),Z579,Z579⟩,⟨(R Z1409 u92 92),(R (R Z6304 u24 24) u88 88),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2310 45),(R (R (R Z7647 u24 24) u88 88) u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3760,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z932,(R Z5221 u127 127),Z932,Z932⟩,⟨Z1626,(R Z6907 u92 92),Z1626,Z1626⟩,(R u49 Z2588 49)⟩,⟨⟨(R u65 Z232 65),(R (R Z4188 u78 78) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1113,(R Z5500 u112 112),Z1113,Z1113⟩,⟨Z1950,Z7200,Z1950,Z1950⟩,(R u120 Z2823 120)⟩,⟨⟨(R u104 Z392 104),(R Z4692 u127 127),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1311,(R Z5823 u112 112),Z1311,Z1311⟩,⟨Z2205,(R (R Z7431 u24 24) u88 88),Z2205,Z2205⟩,(R u62 Z3176 62)⟩,⟨⟨(R Z614 u92 92),(R Z4974 u112 112),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1428,(R (R Z6460 u24 24) u88 88),Z1428,Z1428⟩,⟨(R u45 Z2330 45),(R (R Z7679 u24 24) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3825,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z982,(R Z5304 u112 112),Z982,Z982⟩,⟨Z1731,(R (R Z6947 u24 24) u88 88),Z1731,Z1731⟩,(R Z2654 u56 56)⟩,⟨⟨Z289,Z4340,Z289,Z289⟩,⟨(R Z1144 u88 88),(R Z5585 u127 127),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1986,(R Z7248 u92 92),Z1986,Z1986⟩,Z2942⟩,⟨⟨Z484,Z4770,Z484,Z484⟩,⟨Z1327,Z5960,Z1327,Z1327⟩,⟨(R u107 Z2233 107),(R (R Z7504 u24 24) u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3322⟩,⟨⟨(R Z694 u16 16),(R Z5041 u127 127),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1503 93),Z6588,(R u93 Z1503 93),(R u93 Z1503 93)⟩,(R u45 (R u43 Z2395 43) 45),Z3583⟩⟩,⟨⟨⟨Z141,Z3882,Z141,Z141⟩,⟨Z1009,Z5375,Z1009,Z1009⟩,⟨(R u43 Z1789 43),Z6984,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2694 49)⟩,⟨⟨Z329,Z4436,Z329,Z329⟩,⟨Z1186,(R (R Z5646 u112 112) u127 127),Z1186,Z1186⟩,⟨(R u104 Z2032 104),(R Z7328 u16 16),(R u104 Z2032 104),(R u104 Z2032 104)⟩,(R Z2995 u126 126)⟩,⟨⟨(R u43 Z521 43),(R Z4825 u127 127),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1357 u92 92),Z6152,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2249 43),(R (R Z7570 u24 24) u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3397⟩,⟨⟨Z808,(R Z5105 u78 78),Z808,Z808⟩,⟨Z1536,(R Z6783 u92 92),Z1536,Z1536⟩,(R u113 Z2513 113),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z905,(R (R Z5182 u78 78) u127 127),Z905,Z905⟩,⟨(R u93 Z1599 93),(R Z6846 u92 92),(R u93 Z1599 93),(R u93 Z1599 93)⟩,(R u113 Z2550 113)⟩,⟨⟨Z191,(R Z4128 u78 78),Z191,Z191⟩,⟨(R u93 Z1082 93),(R Z5442 u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 Z1882 104),(R Z7177 u16 16),(R u104 Z1882 104),(R u104 Z1882 104)⟩,(R u120 Z2776 120)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4592,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1283,(R Z5773 u127 127),Z1283,Z1283⟩,⟨Z2176,(R (R Z7399 u24 24) u88 88),Z2176,Z2176⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨Z589,(R (R Z4920 u78 78) u127 127),Z589,Z589⟩,⟨Z1414,Z6320,Z1414,Z1414⟩,⟨(R u109 Z2315 109),(R (R Z7652 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z941,(R Z5246 u127 127),Z941,Z941⟩,⟨(R (R Z1646 u16 16) u24 24),Z6915,(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,(R u113 Z2605 113)⟩,⟨⟨Z247,Z4232,Z247,Z247⟩,⟨Z1126,(R Z5520 u127 127),Z1126,Z1126⟩,⟨(R Z1967 u40 40),(R (R (R Z7228 u24 24) u88 88) u92 92),(R Z1967 u40 40),(R Z1967 u40 40)⟩,(R u120 (R u104 Z2872 104) 120)⟩,⟨⟨(R u1 Z414 1),(R (R Z4707 u112 112) u127 127),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1315,(R Z5836 u127 127),Z1315,Z1315⟩,⟨(R u43 Z2214 43),Z7442,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨Z618,(R Z4986 u112 112),Z618,Z618⟩,⟨Z1436,(R (R Z6476 u24 24) u88 88),Z1436,Z1436⟩,⟨(R u45 Z2334 45),(R Z7688 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3848,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z986,(R Z5326 u127 127),Z986,Z986⟩,⟨Z1756,Z6955,Z1756,Z1756⟩,Z2663⟩,⟨⟨Z296,(R Z4352 u112 112),Z296,Z296⟩,⟨Z1159,(R Z5612 u112 112),Z1159,Z1159⟩,⟨Z1994,(R Z7293 u16 16),Z1994,Z1994⟩,(R u62 Z2959 62)⟩,⟨⟨Z499,(R Z4783 u127 127),Z499,Z499⟩,⟨Z1338,Z6052,Z1338,Z1338⟩,⟨(R u107 Z2237 107),(R Z7512 u92 92),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3328⟩,⟨⟨Z724,(R (R Z5050 u112 112) u127 127),Z724,Z724⟩,⟨(R u93 Z1507 93),(R (R Z6719 u24 24) u88 88),(R u93 Z1507 93),(R u93 Z1507 93)⟩,(R u49 Z2490 49),Z3602⟩⟩,⟨⟨⟨Z161,Z3886,Z161,Z161⟩,⟨Z1025,Z5382,Z1025,Z1025⟩,⟨(R u107 Z1828 107),(R Z6996 u92 92),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2714 113)⟩,⟨⟨Z335,(R Z4452 u112 112),Z335,Z335⟩,⟨Z1190,(R Z5671 u127 127),Z1190,Z1190⟩,⟨(R u104 Z2076 104),(R (R (R Z7335 u16 16) u24 24) u88 88),(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u107 Z542 107),(R Z4848 u127 127),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1362,(R (R Z6186 u24 24) u88 88),Z1362,Z1362⟩,⟨(R u107 Z2271 107),(R (R Z7576 u24 24) u88 88),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3433⟩,⟨⟨(R (R Z825 u78 78) u112 112),(R (R Z5122 u78 78) u112 112),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨(R Z1540 u29 29),(R Z6796 u92 92),(R Z1540 u29 29),(R Z1540 u29 29)⟩,(R u113 Z2517 113),Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3716,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z921,Z5194,Z921,Z921⟩,⟨Z1604,Z6853,Z1604,Z1604⟩,(R u113 Z2554 113)⟩,⟨⟨(R u1 Z195 1),(R Z4152 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1095,(R Z5472 u127 127),Z1095,Z1095⟩,⟨Z1913,(R Z7184 u16 16),Z1913,Z1913⟩,Z2807⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R Z4620 u127 127),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1292 93),(R (R Z5782 u112 112) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2195,(R (R Z7411 u24 24) u88 88),Z2195,Z2195⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨Z593,Z4940,Z593,Z593⟩,⟨Z1418,(R (R Z6356 u24 24) u88 88),Z1418,Z1418⟩,⟨(R u109 Z2320 109),(R (R Z7657 u24 24) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3797,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z967,(R Z5272 u112 112),Z967,Z967⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z6930 u16 16),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,(R u113 Z2617 113)⟩,⟨⟨Z262,Z4264,Z262,Z262⟩,⟨Z1130,(R Z5546 u112 112),Z1130,Z1130⟩,⟨Z1975,(R (R Z7233 u24 24) u88 88),Z1975,Z1975⟩,(R u49 Z2902 49)⟩,⟨⟨(R u65 Z440 65),(R Z4750 u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1319,(R (R Z5846 u112 112) u127 127),Z1319,Z1319⟩,⟨(R u43 Z2224 43),(R Z7449 u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u64 Z3271 64)⟩,⟨⟨(R u109 Z657 109),(R Z5001 u127 127),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1494 93),(R (R Z6486 u24 24) u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2338 45),(R Z7739 u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z992,(R Z5335 u112 112),Z992,Z992⟩,⟨Z1774,(R (R Z6973 u24 24) u88 88),Z1774,Z1774⟩,(R u120 Z2671 120)⟩,⟨⟨Z300,Z4376,Z300,Z300⟩,⟨Z1163,Z5626,Z1163,Z1163⟩,⟨(R Z2018 u40 40),(R Z7298 u16 16),(R Z2018 u40 40),(R Z2018 u40 40)⟩,Z2976⟩,⟨⟨(R Z506 u78 78),Z4799,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1343,Z6088,Z1343,Z1343⟩,⟨(R u107 Z2241 107),(R Z7529 u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3355⟩,⟨⟨(R Z749 u16 16),(R (R Z5072 u78 78) u127 127),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u93 Z1515 93),(R Z6748 u16 16),(R u93 Z1515 93),(R u93 Z1515 93)⟩,(R u49 Z2505 49),Z3614⟩⟩,⟨⟨⟨Z167,(R Z4046 u127 127),Z167,Z167⟩,⟨(R Z1038 u88 88),Z5394,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1853,(R Z7054 u16 16),Z1853,Z1853⟩,(R u113 Z2725 113)⟩,⟨⟨Z342,(R Z4494 u112 112),Z342,Z342⟩,⟨Z1194,(R Z5697 u127 127),Z1194,Z1194⟩,⟨(R u120 (R u104 Z2087 104) 120),(R (R (R Z7340 u16 16) u24 24) u88 88),(R u120 (R u104 Z2087 104) 120),(R u120 (R u104 Z2087 104) 120)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u107 Z551 107),(R Z4878 u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1385,(R Z6236 u16 16),Z1385,Z1385⟩,⟨(R u107 Z2278 107),(R (R Z7634 u24 24) u88 88),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3451⟩,⟨⟨(R (R Z829 u78 78) u112 112),(R (R Z5137 u78 78) u127 127),(R (R Z829 u78 78) u112 112),(R (R Z829 u78 78) u112 112)⟩,⟨Z1556,Z6811,Z1556,Z1556⟩,(R u113 Z2521 113),Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3680,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5164 u78 78) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1580,(R (R Z6824 u24 24) u88 88),Z1580,Z1580⟩,(R u49 Z2527 49)⟩,⟨⟨Z182,Z4068,Z182,Z182⟩,⟨Z1065,(R Z5409 u112 112),Z1065,Z1065⟩,⟨(R u104 Z1869 104),(R (R Z7095 u24 24) u88 88),(R u104 Z1869 104),(R u104 Z1869 104)⟩,(R u62 Z2754 62)⟩,⟨⟨Z348,Z4560,Z348,Z348⟩,⟨(R Z1199 u88 88),(R Z5756 u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7355 u16 16) u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u64 Z3065 64)⟩,⟨⟨Z559,(R Z4893 u127 127),Z559,Z559⟩,⟨Z1404,(R (R Z6256 u16 16) u92 92),Z1404,Z1404⟩,⟨(R u45 Z2305 45),(R (R (R Z7643 u24 24) u88 88) u92 92),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3458⟩⟩,⟨⟨⟨Z35,Z3756,Z35,Z35⟩,⟨Z927,Z5208,Z927,Z927⟩,⟨Z1615,Z6903,Z1615,Z1615⟩,Z2575⟩,⟨⟨(R u65 Z225 65),(R (R Z4170 u78 78) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1104,(R Z5493 u127 127),Z1104,Z1104⟩,⟨(R u109 Z1936 109),Z7193,(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u120 Z2817 120)⟩,⟨⟨(R u104 Z386 104),(R Z4672 u127 127),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1308,(R Z5808 u112 112),Z1308,Z1308⟩,⟨Z2202,(R (R Z7427 u24 24) u88 88),Z2202,Z2202⟩,(R u64 (R u62 Z3171 62) 64)⟩,⟨⟨Z609,(R Z4961 u112 112),Z609,Z609⟩,⟨Z1424,(R (R Z6452 u24 24) u88 88),Z1424,Z1424⟩,⟨(R u109 Z2326 109),(R (R Z7668 u24 24) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3813,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z979,(R Z5297 u127 127),Z979,Z979⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6942,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R Z2651 u56 56)⟩,⟨⟨Z276,(R Z4312 u127 127),Z276,Z276⟩,⟨Z1141,(R Z5576 u127 127),Z1141,Z1141⟩,⟨(R u104 Z1983 104),Z7239,(R u104 Z1983 104),(R u104 Z1983 104)⟩,(R u113 Z2930 113)⟩,⟨⟨Z475,(R Z4765 u78 78),Z475,Z475⟩,⟨Z1324,(R (R Z5867 u112 112) u127 127),Z1324,Z1324⟩,⟨(R u107 Z2229 107),Z7492,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u64 Z3283 64)⟩,⟨⟨Z688,(R Z5031 u112 112),Z688,Z688⟩,⟨(R u93 Z1499 93),Z6520,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u45 (R u43 Z2383 43) 45),Z3575⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3878,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1003,(R Z5358 u112 112),Z1003,Z1003⟩,⟨Z1781,(R (R Z6979 u24 24) u88 88),Z1781,Z1781⟩,Z2681⟩,⟨⟨Z321,(R Z4404 u112 112),Z321,Z321⟩,⟨(R Z1169 u24 24),(R Z5638 u112 112),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u104 Z2025 104),(R (R Z7310 u16 16) u92 92),(R u104 Z2025 104),(R u104 Z2025 104)⟩,Z2992⟩,⟨⟨(R Z511 u78 78),(R Z4812 u127 127),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1354 u92 92),(R (R Z6124 u24 24) u88 88),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u43 Z2246 43),(R (R Z7567 u24 24) u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3393⟩,⟨⟨Z774,(R (R Z5087 u78 78) u127 127),Z774,Z774⟩,⟨Z1531,(R Z6775 u16 16),Z1531,Z1531⟩,(R u113 Z2510 113),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3688,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z883,(R (R Z5173 u78 78) u112 112),Z883,Z883⟩,⟨Z1591,(R Z6839 u92 92),Z1591,Z1591⟩,(R u49 Z2531 49)⟩,⟨⟨Z188,(R Z4118 u127 127),Z188,Z188⟩,⟨Z1072,(R Z5426 u112 112),Z1072,Z1072⟩,⟨Z1878,(R Z7173 u16 16),Z1878,Z1878⟩,Z2770⟩,⟨⟨Z352,(R Z4572 u112 112),Z352,Z352⟩,⟨(R Z1276 u29 29),(R Z5767 u127 127),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7363 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3092⟩,⟨⟨(R Z586 u16 16),(R Z4909 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1410 u92 92),(R Z6310 u92 92),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2311 45),(R (R (R Z7648 u24 24) u88 88) u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3761,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z933,(R Z5230 u112 112),Z933,Z933⟩,⟨(R u64 Z1629 64),Z6909,(R u64 Z1629 64),(R u64 Z1629 64)⟩,(R u113 Z2602 113)⟩,⟨⟨(R u65 Z233 65),Z4200,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1114,(R (R Z5502 u112 112) u127 127),Z1114,Z1114⟩,⟨Z1962,(R (R Z7215 u24 24) u88 88),Z1962,Z1962⟩,(R Z2839 u127 127)⟩,⟨⟨(R u104 Z394 104),(R Z4700 u112 112),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1312,(R Z5827 u127 127),Z1312,Z1312⟩,⟨Z2206,(R (R Z7432 u24 24) u88 88),Z2206,Z2206⟩,(R u62 Z3183 62)⟩,⟨⟨(R Z615 u92 92),(R Z4978 u127 127),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1429,(R (R Z6464 u24 24) u88 88),Z1429,Z1429⟩,⟨(R u45 Z2331 45),(R (R Z7682 u24 24) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z983,(R (R Z5306 u112 112) u127 127),Z983,Z983⟩,⟨Z1742,Z6948,Z1742,Z1742⟩,(R u120 Z2659 120)⟩,⟨⟨Z292,(R Z4349 u112 112),Z292,Z292⟩,⟨(R Z1145 u88 88),Z5590,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1987,(R Z7250 u92 92),Z1987,Z1987⟩,Z2946⟩,⟨⟨Z488,Z4772,Z488,Z488⟩,⟨Z1330,(R (R Z5984 u24 24) u88 88),Z1330,Z1330⟩,⟨(R u107 Z2234 107),(R (R Z7507 u24 24) u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3324⟩,⟨⟨(R Z695 u16 16),(R Z5042 u112 112),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1504 93),Z6596,(R u93 Z1504 93),(R u93 Z1504 93)⟩,(R u109 (R u107 Z2419 107) 109),Z3585⟩⟩,⟨⟨⟨Z158,Z3883,Z158,Z158⟩,⟨(R Z1012 u24 24),(R Z5377 u112 112),(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u43 Z1802 43),Z6988,(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u113 Z2708 113)⟩,⟨⟨Z331,Z4440,Z331,Z331⟩,⟨Z1187,(R Z5651 u127 127),Z1187,Z1187⟩,⟨Z2035,(R (R (R Z7332 u16 16) u24 24) u88 88),Z2035,Z2035⟩,(R Z2997 u126 126)⟩,⟨⟨(R u43 Z522 43),(R Z4833 u112 112),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1359 u92 92),Z6160,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2251 43),(R (R Z7571 u24 24) u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3399⟩,⟨⟨Z809,(R (R Z5110 u78 78) u112 112),Z809,Z809⟩,⟨(R u62 Z1537 62),Z6784,(R u62 Z1537 62),(R u62 Z1537 62)⟩,(R u113 Z2514 113),Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3712,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z906,(R (R Z5184 u78 78) u112 112),Z906,Z906⟩,⟨(R u93 Z1600 93),Z6849,(R u93 Z1600 93),(R u93 Z1600 93)⟩,(R u113 Z2551 113)⟩,⟨⟨Z192,(R Z4132 u78 78),Z192,Z192⟩,⟨(R u93 Z1083 93),(R Z5449 u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1887,(R (R Z7178 u16 16) u92 92),Z1887,Z1887⟩,(R Z2785 u126 126)⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4600,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1284,(R Z5774 u112 112),Z1284,Z1284⟩,⟨Z2177,(R Z7401 u92 92),Z2177,Z2177⟩,(R Z3102 u92 92)⟩,⟨⟨(R Z590 u16 16),(R Z4932 u112 112),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1415,Z6336,Z1415,Z1415⟩,⟨(R u109 Z2316 109),(R (R Z7653 u24 24) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3767,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z953,(R Z5253 u112 112),Z953,Z953⟩,⟨Z1654,(R (R (R Z6920 u16 16) u24 24) u88 88),Z1654,Z1654⟩,(R u113 Z2613 113)⟩,⟨⟨Z249,(R Z4236 u112 112),Z249,Z249⟩,⟨Z1127,Z5522,Z1127,Z1127⟩,⟨(R Z1969 u40 40),(R (R Z7229 u24 24) u88 88),(R Z1969 u40 40),(R Z1969 u40 40)⟩,(R u120 (R u104 Z2878 104) 120)⟩,⟨⟨(R u1 Z423 1),(R (R Z4708 u112 112) u127 127),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1316,(R Z5838 u112 112),Z1316,Z1316⟩,⟨(R u43 Z2216 43),(R Z7444 u92 92),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R u45 Z622 45),(R Z4990 u127 127),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1438,(R (R Z6478 u24 24) u88 88),Z1438,Z1438⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7695 u92 92),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z988,Z5328,Z988,Z988⟩,⟨Z1768,(R (R Z6959 u24 24) u88 88),Z1768,Z1768⟩,(R u120 Z2665 120)⟩,⟨⟨(R Z297 u78 78),(R Z4366 u127 127),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1160,(R Z5616 u127 127),Z1160,Z1160⟩,⟨Z1996,(R (R (R Z7295 u16 16) u24 24) u88 88),Z1996,Z1996⟩,(R u62 Z2965 62)⟩,⟨⟨Z500,(R Z4794 u112 112),Z500,Z500⟩,⟨Z1340,(R (R Z6054 u24 24) u88 88),Z1340,Z1340⟩,⟨(R u107 Z2238 107),(R Z7523 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3339⟩,⟨⟨(R Z746 u16 16),(R Z5055 u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1509 93),Z6722,(R u93 Z1509 93),(R u93 Z1509 93)⟩,(R u49 Z2491 49),Z3609⟩⟩,⟨⟨⟨Z162,Z3988,Z162,Z162⟩,⟨Z1031,(R Z5385 u112 112),Z1031,Z1031⟩,⟨(R u107 Z1830 107),(R Z6997 u92 92),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2718 113)⟩,⟨⟨Z336,(R Z4466 u127 127),Z336,Z336⟩,⟨Z1191,(R Z5679 u127 127),Z1191,Z1191⟩,⟨(R u120 (R u104 Z2078 104) 120),(R (R (R Z7336 u16 16) u24 24) u88 88),(R u120 (R u104 Z2078 104) 120),(R u120 (R u104 Z2078 104) 120)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u107 Z545 107),(R Z4863 u112 112),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1365,(R (R Z6188 u24 24) u88 88),Z1365,Z1365⟩,⟨(R u107 Z2272 107),Z7597,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3434⟩,⟨⟨(R (R Z826 u78 78) u112 112),(R (R Z5126 u78 78) u127 127),(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨(R u93 Z1546 93),Z6801,(R u93 Z1546 93),(R u93 Z1546 93)⟩,(R u113 Z2518 113),Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3724,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z922,Z5196,Z922,Z922⟩,⟨Z1606,Z6865,Z1606,Z1606⟩,(R u113 Z2555 113)⟩,⟨⟨(R u1 Z200 1),(R Z4156 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1100,(R Z5476 u112 112),Z1100,Z1100⟩,⟨(R u109 Z1924 109),(R Z7186 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R Z2809 u56 56)⟩,⟨⟨Z380,(R Z4632 u112 112),Z380,Z380⟩,⟨(R u93 Z1293 93),(R Z5787 u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2197,(R (R Z7423 u24 24) u88 88),Z2197,Z2197⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z596,Z4942,Z596,Z596⟩,⟨Z1419,(R Z6361 u92 92),Z1419,Z1419⟩,⟨(R u109 Z2321 109),(R (R Z7658 u24 24) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3799,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z968,(R Z5276 u127 127),Z968,Z968⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R Z6934 u24 24) u88 88),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,Z2626⟩,⟨⟨Z263,Z4280,Z263,Z263⟩,⟨Z1131,(R Z5550 u127 127),Z1131,Z1131⟩,⟨Z1976,(R (R Z7234 u24 24) u88 88),Z1976,Z1976⟩,(R u49 Z2911 49)⟩,⟨⟨Z455,(R Z4753 u78 78),Z455,Z455⟩,⟨Z1320,(R Z5851 u127 127),Z1320,Z1320⟩,⟨(R u43 Z2225 43),(R Z7451 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u64 Z3274 64)⟩,⟨⟨(R u109 Z659 109),Z5015,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1495 93),(R (R Z6488 u24 24) u88 88),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z7745 u92 92),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z993,(R Z5339 u127 127),Z993,Z993⟩,⟨Z1775,(R (R Z6974 u24 24) u88 88),Z1775,Z1775⟩,(R u120 Z2672 120)⟩,⟨⟨Z308,Z4384,Z308,Z308⟩,⟨Z1164,(R Z5627 u112 112),Z1164,Z1164⟩,⟨(R Z2020 u40 40),(R Z7303 u16 16),(R Z2020 u40 40),(R Z2020 u40 40)⟩,Z2982⟩,⟨⟨(R Z507 u78 78),Z4801,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1350,Z6094,Z1350,Z1350⟩,⟨Z2242,Z7531,Z2242,Z2242⟩,Z3357⟩,⟨⟨Z755,(R Z5074 u78 78),Z755,Z755⟩,⟨(R u93 Z1516 93),(R (R Z6752 u24 24) u88 88),(R u93 Z1516 93),(R u93 Z1516 93)⟩,(R u113 Z2506 113),Z3615⟩⟩,⟨⟨⟨Z172,(R Z4048 u127 127),Z172,Z172⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5396 u127 127),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R Z1858 u40 40),(R (R (R Z7056 u16 16) u24 24) u88 88),(R Z1858 u40 40),(R Z1858 u40 40)⟩,(R u113 Z2726 113)⟩,⟨⟨Z343,(R Z4496 u112 112),Z343,Z343⟩,⟨(R Z1195 u88 88),(R Z5699 u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u120 (R u104 Z2091 104) 120),(R (R (R Z7341 u16 16) u24 24) u88 88),(R u120 (R u104 Z2091 104) 120),(R u120 (R u104 Z2091 104) 120)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u107 Z554 107),Z4880,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1386,(R (R (R Z6246 u16 16) u24 24) u88 88),Z1386,Z1386⟩,⟨(R u45 Z2298 45),(R (R Z7636 u24 24) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3452⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5151 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1571 u78 78) u126 126),(R (R Z6818 u24 24) u88 88),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,(R u49 Z2523 49),Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3682,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5167 u78 78) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1582,(R (R Z6825 u24 24) u88 88),Z1582,Z1582⟩,(R u49 Z2528 49)⟩,⟨⟨Z184,Z4088,Z184,Z184⟩,⟨(R Z1067 u29 29),(R (R Z5411 u112 112) u127 127),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1873,(R (R (R Z7108 u24 24) u88 88) u92 92),Z1873,Z1873⟩,(R Z2757 u56 56)⟩,⟨⟨Z349,(R Z4569 u112 112),Z349,Z349⟩,⟨Z1254,(R Z5760 u127 127),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7358 u16 16) u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3067⟩,⟨⟨Z565,(R Z4895 u112 112),Z565,Z565⟩,⟨(R Z1407 u92 92),Z6300,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2306 45),(R (R (R Z7644 u24 24) u88 88) u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z930,Z5210,Z930,Z930⟩,⟨(R Z1623 u127 127),(R (R Z6905 u24 24) u88 88),(R Z1623 u127 127),(R Z1623 u127 127)⟩,(R u49 Z2576 49)⟩,⟨⟨(R u65 Z226 65),(R (R Z4172 u78 78) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1105,(R Z5494 u112 112),Z1105,Z1105⟩,⟨Z1939,Z7195,Z1939,Z1939⟩,(R u120 Z2819 120)⟩,⟨⟨(R u104 Z388 104),(R Z4674 u112 112),(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1309,(R (R Z5810 u112 112) u127 127),Z1309,Z1309⟩,⟨Z2203,(R (R Z7429 u24 24) u88 88),Z2203,Z2203⟩,(R u64 (R u62 Z3173 62) 64)⟩,⟨⟨(R Z612 u92 92),(R Z4965 u127 127),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1425,(R (R (R Z6456 u24 24) u88 88) u92 92),Z1425,Z1425⟩,⟨(R u109 Z2327 109),(R (R Z7669 u24 24) u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3817,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z980,(R Z5298 u112 112),Z980,Z980⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6943,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2652⟩,⟨⟨Z283,Z4320,Z283,Z283⟩,⟨(R Z1142 u88 88),(R Z5578 u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u104 Z1984 104),Z7241,(R u104 Z1984 104),(R u104 Z1984 104)⟩,(R u113 Z2934 113)⟩,⟨⟨Z478,(R (R Z4767 u78 78) u127 127),Z478,Z478⟩,⟨Z1325,Z5918,Z1325,Z1325⟩,⟨(R u107 Z2230 107),(R (R (R Z7502 u24 24) u88 88) u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3317⟩,⟨⟨(R Z692 u16 16),(R Z5035 u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1500 93),(R Z6540 u92 92),(R u93 Z1500 93),(R u93 Z1500 93)⟩,(R u45 (R u43 Z2393 43) 45),Z3578⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3879,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1004,(R Z5362 u127 127),Z1004,Z1004⟩,⟨Z1782,(R (R Z6980 u24 24) u88 88),Z1782,Z1782⟩,(R u49 Z2682 49)⟩,⟨⟨Z323,(R Z4420 u127 127),Z323,Z323⟩,⟨(R Z1173 u24 24),(R Z5642 u127 127),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u104 Z2026 104),(R Z7311 u16 16),(R u104 Z2026 104),(R u104 Z2026 104)⟩,(R Z2993 u126 126)⟩,⟨⟨Z512,Z4814,Z512,Z512⟩,⟨(R Z1355 u92 92),(R Z6132 u92 92),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2247 43),(R (R (R Z7568 u24 24) u88 88) u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3394⟩,⟨⟨Z775,(R (R Z5097 u78 78) u112 112),Z775,Z775⟩,⟨(R u62 Z1534 62),(R Z6777 u16 16),(R u62 Z1534 62),(R u62 Z1534 62)⟩,(R u113 Z2511 113),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z894,(R (R Z5177 u78 78) u127 127),Z894,Z894⟩,⟨Z1592,(R Z6840 u92 92),Z1592,Z1592⟩,(R u49 Z2532 49)⟩,⟨⟨Z189,(R Z4120 u127 127),Z189,Z189⟩,⟨(R u93 Z1076 93),(R Z5430 u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1879,(R Z7175 u16 16),Z1879,Z1879⟩,(R u120 Z2772 120)⟩,⟨⟨Z353,(R Z4586 u127 127),Z353,Z353⟩,⟨Z1278,(R Z5769 u112 112),Z1278,Z1278⟩,⟨Z2155,(R Z7365 u16 16),Z2155,Z2155⟩,(R Z3099 u128 128)⟩,⟨⟨(R Z587 u16 16),(R Z4911 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1411 u92 92),(R Z6312 u92 92),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2312 45),(R (R (R Z7649 u24 24) u88 88) u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z934,(R Z5234 u127 127),Z934,Z934⟩,⟨(R u64 Z1632 64),Z6913,(R u64 Z1632 64),(R u64 Z1632 64)⟩,(R u113 Z2603 113)⟩,⟨⟨(R u65 Z239 65),Z4220,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1115,(R Z5507 u127 127),Z1115,Z1115⟩,⟨(R Z1964 u40 40),Z7223,(R Z1964 u40 40),(R Z1964 u40 40)⟩,(R u120 Z2867 120)⟩,⟨⟨(R u104 Z397 104),(R (R Z4705 u112 112) u127 127),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1313,(R Z5829 u112 112),Z1313,Z1313⟩,⟨(R u43 Z2212 43),(R Z7434 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u64 Z3220 64)⟩,⟨⟨(R Z616 u92 92),Z4982,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1430,(R (R Z6466 u24 24) u88 88),Z1430,Z1430⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7683 u24 24) u88 88),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3521⟩⟩,⟨⟨⟨Z87,Z3843,Z87,Z87⟩,⟨Z984,(R Z5311 u127 127),Z984,Z984⟩,⟨Z1754,(R Z6949 u92 92),Z1754,Z1754⟩,(R u120 Z2660 120)⟩,⟨⟨(R Z294 u78 78),(R Z4350 u112 112),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1147 u88 88),(R Z5593 u112 112),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1988,(R Z7255 u92 92),Z1988,Z1988⟩,(R u62 Z2952 62)⟩,⟨⟨Z489,Z4776,Z489,Z489⟩,⟨Z1332,Z6032,Z1332,Z1332⟩,⟨(R u107 Z2235 107),(R (R Z7508 u24 24) u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3325⟩,⟨⟨Z696,(R Z5046 u127 127),Z696,Z696⟩,⟨(R u93 Z1505 93),Z6620,(R u93 Z1505 93),(R u93 Z1505 93)⟩,(R u109 (R u107 Z2421 107) 109),Z3587⟩⟩,⟨⟨⟨Z159,Z3884,Z159,Z159⟩,⟨Z1018,Z5379,Z1018,Z1018⟩,⟨(R u107 Z1818 107),Z6990,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2712 113)⟩,⟨⟨Z332,Z4448,Z332,Z332⟩,⟨Z1188,Z5663,Z1188,Z1188⟩,⟨Z2041,(R (R (R (R Z7333 u16 16) u24 24) u88 88) u92 92),Z2041,Z2041⟩,(R Z2998 u126 126)⟩,⟨⟨(R u43 Z531 43),(R Z4837 u127 127),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1360,(R Z6170 u16 16),Z1360,Z1360⟩,⟨(R u43 Z2252 43),(R (R Z7573 u24 24) u88 88),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3417⟩,⟨⟨Z811,(R (R Z5114 u78 78) u127 127),Z811,Z811⟩,⟨(R u62 Z1538 62),Z6788,(R u62 Z1538 62),(R u62 Z1538 62)⟩,(R u113 Z2515 113),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3713,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z907,(R (R (R Z5186 u78 78) u112 112) u127 127),Z907,Z907⟩,⟨(R u93 Z1601 93),Z6851,(R u93 Z1601 93),(R u93 Z1601 93)⟩,(R u113 Z2552 113)⟩,⟨⟨Z193,(R Z4136 u78 78),Z193,Z193⟩,⟨(R u93 Z1088 93),(R Z5453 u127 127),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1890,(R Z7181 u16 16),Z1890,Z1890⟩,Z2787⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R Z4604 u112 112),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1286 93),(R Z5778 u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2178,Z7406,Z2178,Z2178⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨(R Z591 u16 16),(R Z4936 u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1416,(R (R Z6353 u24 24) u88 88),Z1416,Z1416⟩,⟨(R u109 Z2317 109),(R (R Z7655 u24 24) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3793,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z959,(R Z5257 u127 127),Z959,Z959⟩,⟨(R (R Z1672 u88 88) u92 92),(R Z6923 u16 16),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,(R u113 Z2614 113)⟩,⟨⟨Z258,(R Z4250 u127 127),Z258,Z258⟩,⟨Z1128,(R Z5527 u112 112),Z1128,Z1128⟩,⟨(R u104 Z1972 104),(R (R Z7230 u24 24) u88 88),(R u104 Z1972 104),(R u104 Z1972 104)⟩,(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩,⟨⟨(R u65 Z434 65),(R Z4728 u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1317,(R Z5842 u127 127),Z1317,Z1317⟩,⟨(R u43 Z2222 43),(R Z7445 u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨(R u45 Z625 45),Z4992,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1439,(R (R Z6480 u24 24) u88 88),Z1439,Z1439⟩,⟨(R u45 Z2336 45),Z7703,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3861,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z989,Z5330,Z989,Z989⟩,⟨Z1771,(R (R Z6971 u24 24) u88 88),Z1771,Z1771⟩,(R u120 Z2667 120)⟩,⟨⟨(R Z298 u78 78),(R Z4368 u127 127),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1161,(R Z5620 u112 112),Z1161,Z1161⟩,⟨Z2008,(R Z7296 u16 16),Z2008,Z2008⟩,Z2970⟩,⟨⟨Z501,Z4796,Z501,Z501⟩,⟨Z1341,(R (R Z6056 u24 24) u88 88),Z1341,Z1341⟩,⟨(R u107 Z2239 107),(R Z7526 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3351⟩,⟨⟨(R Z747 u16 16),(R Z5064 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1513 93),(R (R Z6736 u24 24) u88 88),(R u93 Z1513 93),(R u93 Z1513 93)⟩,(R u49 Z2495 49),Z3612⟩⟩,⟨⟨⟨Z164,Z4020,Z164,Z164⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5389 u127 127),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1833,(R Z6999 u92 92),Z1833,Z1833⟩,(R u113 Z2719 113)⟩,⟨⟨Z340,(R Z4468 u127 127),Z340,Z340⟩,⟨Z1192,(R Z5692 u127 127),Z1192,Z1192⟩,⟨(R u120 (R u104 Z2081 104) 120),(R (R (R Z7338 u16 16) u24 24) u88 88),(R u120 (R u104 Z2081 104) 120),(R u120 (R u104 Z2081 104) 120)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u107 Z547 107),Z4865,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1371,Z6220,Z1371,Z1371⟩,⟨(R u107 Z2276 107),Z7602,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3437⟩,⟨⟨(R (R Z827 u78 78) u112 112),(R Z5128 u78 78),(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,⟨(R u93 Z1547 93),(R (R Z6806 u24 24) u88 88),(R u93 Z1547 93),(R u93 Z1547 93)⟩,(R u113 Z2519 113),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3733,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z923,Z5200,Z923,Z923⟩,⟨(R u93 Z1609 93),(R (R Z6889 u24 24) u88 88),(R u93 Z1609 93),(R u93 Z1609 93)⟩,(R u113 Z2556 113)⟩,⟨⟨(R u1 Z206 1),(R Z4160 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1101,(R Z5480 u127 127),Z1101,Z1101⟩,⟨(R u109 Z1925 109),(R (R Z7190 u24 24) u88 88),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R Z2811 u56 56)⟩,⟨⟨Z381,(R Z4648 u127 127),Z381,Z381⟩,⟨(R u93 Z1299 93),Z5799,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2199,(R (R (R Z7424 u24 24) u88 88) u92 92),Z2199,Z2199⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z602,(R Z4947 u112 112),Z602,Z602⟩,⟨Z1421,(R (R Z6402 u24 24) u88 88),Z1421,Z1421⟩,⟨(R u109 Z2322 109),(R (R Z7660 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3800,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z969,(R Z5284 u127 127),Z969,Z969⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),Z6935,(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,Z2628⟩,⟨⟨Z267,(R Z4294 u112 112),Z267,Z267⟩,⟨Z1138,(R Z5567 u112 112),Z1138,Z1138⟩,⟨Z1979,(R (R Z7235 u24 24) u88 88),Z1979,Z1979⟩,(R u113 Z2921 113)⟩,⟨⟨Z459,(R Z4754 u78 78),Z459,Z459⟩,⟨Z1321,(R Z5854 u112 112),Z1321,Z1321⟩,⟨(R u107 Z2226 107),Z7456,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5016 u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1496 93),(R Z6496 u92 92),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2360 109),(R Z7764 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z997,(R Z5347 u112 112),Z997,Z997⟩,⟨Z1778,(R (R Z6975 u24 24) u88 88),Z1778,Z1778⟩,(R u120 Z2673 120)⟩,⟨⟨Z309,Z4388,Z309,Z309⟩,⟨Z1166,(R Z5631 u127 127),Z1166,Z1166⟩,⟨(R Z2021 u40 40),(R Z7305 u16 16),(R Z2021 u40 40),(R Z2021 u40 40)⟩,Z2986⟩,⟨⟨(R Z508 u78 78),Z4804,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1351,Z6096,Z1351,Z1351⟩,⟨(R u43 Z2243 43),Z7534,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3378⟩,⟨⟨Z758,(R Z5076 u78 78),Z758,Z758⟩,⟨(R u93 Z1517 93),(R (R (R Z6767 u16 16) u24 24) u88 88),(R u93 Z1517 93),(R u93 Z1517 93)⟩,(R u113 Z2507 113),Z3616⟩⟩,⟨⟨⟨Z175,(R Z4052 u78 78),Z175,Z175⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5398 u112 112),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R Z1862 u40 40),(R Z7060 u16 16),(R Z1862 u40 40),(R Z1862 u40 40)⟩,Z2731⟩,⟨⟨Z344,(R Z4510 u127 127),Z344,Z344⟩,⟨(R Z1196 u88 88),(R (R Z5701 u112 112) u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u120 (R u104 Z2094 104) 120),(R (R Z7343 u16 16) u92 92),(R u120 (R u104 Z2094 104) 120),(R u120 (R u104 Z2094 104) 120)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u107 Z556 107),(R Z4882 u127 127),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1397,(R (R (R Z6248 u16 16) u24 24) u88 88),Z1397,Z1397⟩,⟨(R u45 Z2299 45),(R (R Z7638 u24 24) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3454⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5152 u78 78) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1572,(R (R (R Z6819 u24 24) u88 88) u92 92),Z1572,Z1572⟩,(R u49 Z2524 49),Z3675⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29071 ok29071)
