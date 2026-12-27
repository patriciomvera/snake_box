import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s37364 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277107) (lf 8781505959779352690736) (lf 57349)) (node (lf 57727112224777) (lf 9150404802561591132190) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262138234951729288) (lf 1004403881100640264) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274535) (lf 6789194529629104635916) (lf 7047274535) (lf 7047274535))) (node (node (lf 109961364447366) (lf 3211625) (lf 8707800059272789360708) (lf 109961364447366)) (node (lf 133603213631667) (lf 927851479636181032) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436465229) (lf 1004410480049553444) (lf 5436465229) (lf 5436465229)) (node (lf 13503584176538450182222) (lf 936826793187835918) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1253525) (lf 1144021519950659638) (lf 1253525) (lf 1253525)) (node (lf 16711622809) (lf 9372062982216054931510) (lf 16711622809) (lf 16711622809)) (node (lf 2023641) (lf 5239505895649074839560) (lf 2023641) (lf 2023641)) (node (lf 16443547861) (lf 1062946279820984368) (lf 16443547861) (lf 16443547861))) (node (node (lf 10403094669) (lf 8264961083723387158552) (lf 10403094669) (lf 10403094669)) (node (lf 869299194036617376) (lf 9150666030031676768320) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15101305037) (lf 7010591485112017682440) (lf 15101305037) (lf 15101305037)) (node (lf 9408965512754617893054) (lf 882795691481989156) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2483101701) (lf 3440961) (lf 1062947375842558002) (lf 2483101701)) (node (lf 7315267597) (lf 9371810767442782191646) (lf 7315267597) (lf 7315267597)) (node (lf 59928820162573) (lf 122604942229516) (lf 59928820162573) (lf 59928820162573)) (node (lf 66528037642281) (lf 8781478918390379118604) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13758472325) (lf 3195253) (lf 13758472325) (lf 13758472325)) (node (lf 134152365310100) (lf 1008922871206674472) (lf 134152365310100) (lf 134152365310100)) (node (lf 7584096337) (lf 1004403883784994864) (lf 7584096337) (lf 7584096337)) (node (lf 62129856946257) (lf 8560036929110215540756) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671562903) (lf 13087801408) (lf 10671562903) (lf 10671562903)) (node (lf 35738356244535) (lf 9371846811632964010042) (lf 35738356244535) (lf 35738356244535)) (node (lf 5973385241) (lf 639585917903945736) (lf 5973385241) (lf 5973385241)) (node (lf 16577781943) (lf 107762877497404) (lf 16577781943) (lf 16577781943))) (node (node (lf 88521357582479) (lf 9150449835259330035736) (lf 88521357582479) (lf 88521357582479)) (node (lf 125908377215173) (lf 116561655005256) (lf 125908377215173) (lf 125908377215173)) (node (lf 1585320401457348696) (lf 7674728314962298044424) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 136355549806784) (lf 9003074047650059616292) (lf 136355549806784) (lf 136355549806784)))) (node (node (node (lf 1105927) (lf 3457353) (lf 9002947957855609290808) (lf 1105927)) (node (lf 1368207) (lf 136350046027806) (lf 1368207) (lf 1368207)) (node (lf 130306155323533) (lf 1004407180038225934) (lf 130306155323533) (lf 130306155323533)) (node (lf 1080992019110461640) (lf 8707908114877520871436) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3288457225) (lf 3408255) (lf 3288457225) (lf 3288457225)) (node (lf 101717107859607) (lf 7600896327959819272246) (lf 101717107859607) (lf 101717107859607)) (node (lf 1080987069898653896) (lf 116010825252920) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16175194321) (lf 1044916484390223892) (lf 16175194321) (lf 16175194321))) (node (node (lf 10330573028832560971784) (lf 1144046259834699888) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 140200686117047) (lf 9372026955618059157562) (lf 140200686117047) (lf 140200686117047)) (node (lf 16711884953) (lf 1062937482117349384) (lf 16711884953) (lf 16711884953)) (node (lf 16712114393) (lf 1062963872007028816) (lf 16712114393) (lf 16712114393))) (node (node (lf 303139) (lf 9371864807339775852568) (lf 303139) (lf 303139)) (node (lf 13490512007) (lf 131955086458956) (lf 13490512007) (lf 13490512007)) (node (lf 1990885) (lf 6789068428839538032652) (lf 1990885) (lf 1990885)) (node (lf 3178773) (lf 1098969576328626214) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1677795335) (lf 3473751) (lf 1071971067906097212) (lf 1677795335)) (node (lf 4362477609) (lf 954865381221548072) (lf 4362477609) (lf 4362477609)) (node (lf 100949364644900102929432590) (lf 122608298491966) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722712141) (lf 6125057700878335901710) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 12013723795) (lf 13087522846) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136297) (lf 7822320307239519846454) (lf 66524279136297) (lf 66524279136297)) (node (lf 8117540287063797563540) (lf 129749620613180) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577896691) (lf 792724804620124198) (lf 16577896691) (lf 16577896691))) (node (node (lf 7969822190145161560200) (lf 819738698689347608) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 35738356260913) (lf 112163071557696) (lf 35738356260913) (lf 35738356260913)) (node (lf 1810587) (lf 747672308961034248) (lf 1810587) (lf 1810587)) (node (lf 16846250171) (lf 6789194542823244169252) (lf 16846250171) (lf 16846250171))) (node (node (lf 126456052375686) (lf 837756396002148382) (lf 126456052375686) (lf 126456052375686)) (node (lf 99135754527527676485877768) (lf 9150593983432754987092) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852564549) (lf 6125057699778824273932) (lf 7852564549) (lf 7852564549)) (node (lf 3522847) (lf 7231952435987167510576) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 8707746005082144538672) (lf 1138821)) (node (lf 57728185999369) (lf 7379535385880762466334) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302231115) (lf 950373879711924232) (lf 5302231115) (lf 5302231115)) (node (lf 16040927463) (lf 7674638245168773726220) (lf 16040927463) (lf 16040927463))) (node (node (lf 1155211) (lf 3195245) (lf 8781713142954398154832) (lf 1155211)) (node (lf 12416606357) (lf 13422362664) (lf 12416606357) (lf 12416606357)) (node (lf 62128917192783) (lf 1062965521542905892) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194343) (lf 8707718964792682594318) (lf 16175194343) (lf 16175194343))) (node (node (lf 14295441557) (lf 954870335869190202) (lf 14295441557) (lf 14295441557)) (node (lf 34638710399027) (lf 7600923351756606799930) (lf 34638710399027) (lf 34638710399027)) (node (lf 1728663) (lf 6493884492663606050824) (lf 1728663) (lf 1728663)) (node (lf 8523817079) (lf 855781796473192498) (lf 8523817079) (lf 8523817079))) (node (node (lf 14832279693) (lf 7084387477402337886232) (lf 14832279693) (lf 14832279693)) (node (lf 1630403) (lf 139650862661696) (lf 1630403) (lf 1630403)) (node (lf 1810637) (lf 8707691939896383438856) (lf 1810637) (lf 1810637)) (node (lf 17114734817) (lf 1071946878650122276) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 936849882932019256) (lf 4630683653)) (node (lf 7315365901) (lf 9371846796239801221150) (lf 7315365901) (lf 7315365901)) (node (lf 100344827885064449117683724) (lf 1044951121422778380) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 108807751488355205487820840) (lf 936825693676208140) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 5301723147) (lf 3375481) (lf 5301723147) (lf 5301723147)) (node (lf 31339772796967) (lf 1144030862041055272) (lf 31339772796967) (lf 31339772796967)) (node (lf 132505178595533) (lf 950367285326413872) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856716849) (lf 7010555462912068419604) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12282159251) (lf 1080973874818842696) (lf 12282159251) (lf 12282159251)) (node (lf 69823350956087) (lf 9371864826031473524794) (lf 69823350956087) (lf 69823350956087)) (node (lf 8120901705) (lf 6493920521460625080328) (lf 8120901705) (lf 8120901705)) (node (lf 66528440295481) (lf 130852622024764) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 8191210140627843104910) (lf 7822320290746845429784) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125907840311429) (lf 131954818023496) (lf 125907840311429) (lf 125907840311429)) (node (lf 15101272273) (lf 9002947931467330224136) (lf 15101272273) (lf 15101272273)) (node (lf 3252619) (lf 7674638259462424887334) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4765048839) (lf 3539277) (lf 882809985133166652) (lf 4765048839)) (node (lf 1958031) (lf 900819985864507432) (lf 1958031) (lf 1958031)) (node (lf 130306960629901) (lf 950356288330924052) (lf 130306960629901) (lf 130306960629901)) (node (lf 1925227) (lf 6789068429939049660430) (lf 1925227) (lf 1925227))) (node (node (lf 5435924489) (lf 3539327) (lf 5435924489) (lf 5435924489)) (node (lf 135802505322663) (lf 9150422830154240180278) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728707) (lf 1044957721445335096) (lf 1728707) (lf 1728707)) (node (lf 132507057856689) (lf 8707800032884510294036) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 88520954912905) (lf 17047249022) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015911309471) (lf 7527172407557188288576) (lf 105015911309471) (lf 105015911309471)) (node (lf 1007709) (lf 6567779555349635563528) (lf 1007709) (lf 1007709)) (node (lf 16712016057) (lf 1071984265401319528) (lf 16712016057) (lf 16712016057))) (node (node (lf 10773348921001831055364) (lf 8855392002071987912728) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8486430125394151096454) (lf 8265096221399022469198) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892547) (lf 738678309214519308) (lf 1892547) (lf 1892547)) (node (lf 3277079) (lf 8560172046994641551398) (lf 3277079) (lf 3277079)))) (node (node (node (lf 40133852209157) (lf 3375457) (lf 1099005860212703292) (lf 40133852209157)) (node (lf 16107700401) (lf 12482723880) (lf 16107700401) (lf 16107700401)) (node (lf 114912858300559) (lf 129756533358700) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057873101) (lf 8707601871202370748430) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 46730922074131) (lf 1597480) (lf 46730922074131) (lf 46730922074131)) (node (lf 66524816023577) (lf 112162400469046) (lf 66524816023577) (lf 66524816023577)) (node (lf 729159) (lf 950373883335802942) (lf 729159) (lf 729159)) (node (lf 16846315699) (lf 855775199403425830) (lf 16846315699) (lf 16846315699))) (node (node (lf 3959676955) (lf 918817891967893528) (lf 3959676955) (lf 3959676955)) (node (lf 1441187619047702584) (lf 8855365002464456196160) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1728715) (lf 8781397851398063046664) (lf 1728715) (lf 1728715)) (node (lf 14093884496544902529118) (lf 7674638258362913259556) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 57727112241189) (lf 927828389891735582) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614601) (lf 136353669906516) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443580645) (lf 7010501415318493364236) (lf 16443580645) (lf 16443580645)) (node (lf 3309861) (lf 9002839867066505691184) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3277113) (lf 9002947953457562779696) (lf 1204359)) (node (lf 1925307) (lf 102265185058846) (lf 1925307) (lf 1925307)) (node (lf 13758980235) (lf 1004392886252634124) (lf 13758980235) (lf 13758980235)) (node (lf 16577847527) (lf 9002803818478277361676) (lf 16577847527) (lf 16577847527))) (node (node (lf 1269899) (lf 3342703) (lf 1269899) (lf 1269899)) (node (lf 16443138197) (lf 1117004865827602472) (lf 16443138197) (lf 16443138197)) (node (lf 62127843418185) (lf 1004399485067329574) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718443) (lf 792721505279934484) (lf 17114718443) (lf 17114718443))) (node (node (lf 1237015) (lf 12482797626) (lf 1237015) (lf 1237015)) (node (lf 12819325083) (lf 9150449853951027707962) (lf 12819325083) (lf 12819325083)) (node (lf 2023623) (lf 7231754255613330292744) (lf 2023623) (lf 2023623)) (node (lf 16712130803) (lf 101165807665208) (lf 16712130803) (lf 16712130803))) (node (node (lf 120957017735308) (lf 8855274908481676066840) (lf 120957017735308) (lf 120957017735308)) (node (lf 55531042086981) (lf 112163608428616) (lf 55531042086981) (lf 55531042086981)) (node (lf 778271) (lf 936823494652952584) (lf 778271) (lf 778271)) (node (lf 16712081601) (lf 8707718976887310499876) (lf 16712081601) (lf 16712081601)))) (node (node (node (lf 11074084997) (lf 3260741) (lf 7231979461982978293816) (lf 11074084997)) (node (lf 1450127) (lf 112160789856286) (lf 1450127) (lf 1450127)) (node (lf 114912724082829) (lf 116009215311886) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789404873) (lf 1098955282677465100) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13892706443) (lf 3473785) (lf 13892706443) (lf 13892706443)) (node (lf 93696104703966975552176150) (lf 16107044904) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709085556937) (lf 1044957720908464176) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129454063665) (lf 7010591491709087449108) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6715326495144419672198) (lf 1008918479804039244) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823216705567) (lf 9371873833230728282170) (lf 69823216705567) (lf 69823216705567)) (node (lf 14564368585) (lf 738678308946083848) (lf 14564368585) (lf 14564368585)) (node (lf 13872496543863466033208) (lf 1044939577892864062) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12953329823) (lf 109961363914776) (lf 12953329823) (lf 12953329823)) (node (lf 8412670170696942895236) (lf 139651399532616) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 843877) (lf 6051171644292049518604) (lf 843877) (lf 843877)) (node (lf 3318163) (lf 7674674288259443916838) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355786375) (lf 3457359) (lf 1098982770468175932) (lf 13355786375)) (node (lf 1071961176731336846) (lf 1008906378532012072) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8707854109071898132620) (lf 122606553661476) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726091) (lf 828750301896310798) (lf 15906726091) (lf 15906726091))) (node (node (lf 1225023080049508360) (lf 10201096216) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 9076626847213796245654) (lf 7600923349557583544374) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 64327135043605) (lf 116011630624828) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175145169) (lf 90170691387428) (lf 16175145169) (lf 16175145169))) (node (node (lf 119307817394313) (lf 7379409281792660979736) (lf 119307817394313) (lf 119307817394313)) (node (lf 140200551866527) (lf 8855337980866691924032) (lf 140200551866527) (lf 140200551866527)) (node (lf 1007691) (lf 7231862342004387381256) (lf 1007691) (lf 1007691)) (node (lf 2056315) (lf 6494001601647080685604) (lf 2056315) (lf 2056315))) (node (node (lf 10847144912192706764834) (lf 123155503644696) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 57729796874309) (lf 123159127523406) (lf 57729796874309) (lf 57729796874309)) (node (lf 1089999768121016514) (lf 87970325954572) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3473689) (lf 9002947947960004640806) (lf 3473689) (lf 3473689)))) (node (node (node (lf 40134926082057) (lf 3490145) (lf 8560172060188781084734) (lf 40134926082057)) (node (lf 11289920813158002606098) (lf 927847081589604392) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8781650092566125297862) (lf 950356289404665892) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080994218402152652) (lf 7674638246268285353998) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10182981044251920580612) (lf 900827140072210486) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12953526455) (lf 116560447045686) (lf 12953526455) (lf 12953526455)) (node (lf 778263) (lf 1062965523287736382) (lf 778263) (lf 778263)) (node (lf 66528306045013) (lf 1071947981517602854) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1532059) (lf 1116976278524985368) (lf 1532059) (lf 1532059)) (node (lf 106115691389089) (lf 8265096213702441074752) (lf 106115691389089) (lf 106115691389089)) (node (lf 1663131) (lf 7231916385199915925512) (lf 1663131) (lf 1663131)) (node (lf 115457101795695841518534718) (lf 9002803831672416895012) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 31338833174537) (lf 1116979577059868702) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595131529) (lf 139653010145376) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676933) (lf 8781388846397831544844) (lf 15906676933) (lf 15906676933)) (node (lf 3227943) (lf 1044931877553012784) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597587) (lf 3178813) (lf 8781713125362212110384) (lf 1597587)) (node (lf 3288637453) (lf 7600923336363444011038) (lf 3288637453) (lf 3288637453)) (node (lf 1679437) (lf 1004399483322499084) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266164902) (lf 7231952416195958210572) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5167489035) (lf 3482023) (lf 5167489035) (lf 5167489035)) (node (lf 16443023509) (lf 1080977167783411752) (lf 16443023509) (lf 16443023509)) (node (lf 7583965261) (lf 1004407181648838694) (lf 7583965261) (lf 7583965261)) (node (lf 17114718415) (lf 6493992585651732906004) (lf 17114718415) (lf 17114718415))) (node (node (lf 2080563207) (lf 1008913531800387648) (lf 2080563207) (lf 2080563207)) (node (lf 1126004372998078618) (lf 8265042167208377647162) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1777753) (lf 720654014831771656) (lf 1777753) (lf 1777753)) (node (lf 17114783987) (lf 1062950677867495480) (lf 17114783987) (lf 17114783987))) (node (node (lf 10551960965571011592206) (lf 7379562404179991855128) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 97926681115943859833552900) (lf 113263120072776) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1826975) (lf 1098953083654209544) (lf 1826975) (lf 1826975)) (node (lf 139654621692096) (lf 8707800041680603316260) (lf 139654621692096) (lf 139654621692096)))) (node (node (node (lf 13221601413) (lf 3293511) (lf 8781532985775163473976) (lf 13221601413)) (node (lf 16040468647) (lf 116558836432926) (lf 16040468647) (lf 16040468647)) (node (lf 130306155323589) (lf 1004403881503293454) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835899593) (lf 9002866868873060663308) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 927828394254614662) (lf 3219847) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 101717107957911) (lf 17046683688) (lf 101717107957911) (lf 101717107957911)) (node (lf 1008921229322191048) (lf 1098994319367241776) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 132507192107241) (lf 9002839851673342902292) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10330428896601853558792) (lf 13826023502) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115691405471) (lf 9371900854828492554298) (lf 106115691405471) (lf 106115691405471)) (node (lf 16711950553) (lf 855771899257929736) (lf 16711950553) (lf 16711950553)) (node (lf 16712130793) (lf 936856485370658884) (lf 16712130793) (lf 16712130793))) (node (node (lf 12953329817) (lf 8265060162915189489688) (lf 12953329817) (lf 12953329817)) (node (lf 6912811079) (lf 9371873843126332932172) (lf 6912811079) (lf 6912811079)) (node (lf 942187) (lf 7674485122781442850828) (lf 942187) (lf 942187)) (node (lf 3375377) (lf 882796790993616934) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208417415) (lf 3391829) (lf 1071964470836232252) (lf 11208417415)) (node (lf 7583703081) (lf 1144014369366392872) (lf 7583703081) (lf 7583703081)) (node (lf 61028331806735) (lf 116010826072120) (lf 61028331806735) (lf 61028331806735)) (node (lf 1958123) (lf 1044923084010487822) (lf 1958123) (lf 1958123))) (node (node (lf 1204243) (lf 900827138461597726) (lf 1204243) (lf 1204243)) (node (lf 35737953558569) (lf 9150449851752004452406) (lf 35737953558569) (lf 35737953558569)) (node (lf 134705007206597) (lf 127557509644348) (lf 134705007206597) (lf 134705007206597)) (node (lf 8892402629997261095088) (lf 1044925284241702948) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7969714099905612644488) (lf 8264852997332330070040) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 17114325151) (lf 7600977398250670227520) (lf 17114325151) (lf 17114325151)) (node (lf 1827037) (lf 8781388844198808289288) (lf 1827037) (lf 1827037)) (node (lf 17114816755) (lf 7674593222366639472676) (lf 17114816755) (lf 17114816755))) (node (node (lf 12282290311) (lf 136349643374616) (lf 12282290311) (lf 12282290311)) (node (lf 99135754527527676485877828) (lf 9372026966613175435342) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047258181) (lf 1044923083876270092) (lf 7047258181) (lf 7047258181)) (node (lf 3408159) (lf 801737494722134064) (lf 3408159) (lf 3408159)))) (node (node (node (lf 83572078723204) (lf 3260771) (lf 8781695118660283990078) (lf 83572078723204)) (node (lf 16308953267) (lf 1116998268757737512) (lf 16308953267) (lf 16308953267)) (node (lf 8781650092016033906830) (lf 116009483075620) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 7231952417295469838350) (lf 1957999) (lf 1957999))) (node (node (lf 10268876947) (lf 1080963973643788342) (lf 10268876947) (lf 10268876947)) (node (lf 136902151184567) (lf 9150666024534118629430) (lf 136902151184567) (lf 136902151184567)) (node (lf 103367511432038938879508502) (lf 1062965524495695952) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16443662549) (lf 855780696961564720) (lf 16443662549) (lf 16443662549))) (node (node (lf 12550627475) (lf 7084369463003828371480) (lf 12550627475) (lf 12550627475)) (node (lf 106115288670369) (lf 9371900858127027437632) (lf 106115288670369) (lf 106115288670369)) (node (lf 6510321749) (lf 9002803816279254106120) (lf 6510321749) (lf 6510321749)) (node (lf 17114783983) (lf 7674674287159932289060) (lf 17114783983) (lf 17114783983))) (node (node (lf 26940786647049) (lf 7084369466302363254814) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107668906121) (lf 122606285029384) (lf 128107668906121) (lf 128107668906121)) (node (lf 15369543845) (lf 747674507984289804) (lf 15369543845) (lf 15369543845)) (node (lf 3457321) (lf 7231979457584931782704) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 155655) (lf 3309875) (lf 9002866888664269963312) (lf 155655)) (node (lf 31339370061833) (lf 100066161770526) (lf 31339370061833) (lf 31339370061833)) (node (lf 8560262142083443769480) (lf 116007604027400) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449927751) (lf 792710504258076684) (lf 7449927751) (lf 7449927751))) (node (node (lf 109961364447364) (lf 3228009) (lf 8707908152260916215888) (lf 109961364447364)) (node (lf 133602945163411) (lf 1008916274136809512) (lf 133602945163411) (lf 133602945163411)) (node (lf 53331750412361) (lf 950373881590972452) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192090831) (lf 1044913185855340558) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14295441557) (lf 864793387331960867) (lf 14295441557) (lf 14295441557)) (node (lf 136902151184537) (lf 139650191573046) (lf 136902151184537) (lf 136902151184537)) (node (lf 1777815) (lf 5460866824533992112136) (lf 1777815) (lf 1777815)) (node (lf 1117027414004498644) (lf 1071953479075741744) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10805747853) (lf 8855256894083166552088) (lf 10805747853) (lf 10805747853)) (node (lf 565315) (lf 131954281152576) (lf 565315) (lf 565315)) (node (lf 1843421) (lf 7231952413996934955016) (lf 1843421) (lf 1843421)) (node (lf 17114800369) (lf 936838887815741476) (lf 17114800369) (lf 17114800369)))) (node (node (node (lf 4630585349) (lf 3473729) (lf 8707800049377184710706) (lf 4630585349)) (node (lf 4093943821) (lf 7822320294045380313118) (lf 4093943821) (lf 4093943821)) (node (lf 59928551661581) (lf 1004407179904008204) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129453998121) (lf 9002839847275296391180) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 112159649513604) (lf 3277173) (lf 112159649513604) (lf 112159649513604)) (node (lf 134152767963284) (lf 1080980466318344232) (lf 134152767963284) (lf 134152767963284)) (node (lf 101553901350691461298487368) (lf 116010288382000) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 62129856946225) (lf 9002758786880050085908) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10268893319) (lf 1144021520621748288) (lf 10268893319) (lf 10268893319)) (node (lf 35738356244511) (lf 7600977394952135344186) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510288969) (lf 7674485120582419595272) (lf 6510288969) (lf 6510288969)) (node (lf 9372063017957968363702) (lf 114359947362364) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 105014166282383) (lf 105563317338136) (lf 105014166282383) (lf 105014166282383)) (node (lf 117111478853765) (lf 8855446071655795523656) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457348688) (lf 8560226073697495678984) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162371) (lf 6789194543922755797030) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617319431) (lf 3375437) (lf 8707908139066776682552) (lf 2617319431)) (node (lf 1958055) (lf 139648580960286) (lf 1958055) (lf 1958055)) (node (lf 130306960629957) (lf 1004417075643023374) (lf 130306960629957) (lf 130306960629957)) (node (lf 1117020816129425608) (lf 8781713105571002810380) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5435940873) (lf 3441023) (lf 5435940873) (lf 5435940873)) (node (lf 135802102669479) (lf 7822257256844736544822) (lf 135802102669479) (lf 135802102669479)) (node (lf 696403) (lf 122607895019576) (lf 696403) (lf 696403)) (node (lf 16175194289) (lf 1062930883168141332) (lf 16175194289) (lf 16175194289))) (node (node (lf 88520954929289) (lf 16644595832) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953575583) (lf 136351925076026) (lf 12953575583) (lf 12953575583)) (node (lf 9150593986187708924056) (lf 1071944681372106760) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16712114361) (lf 1071971071261786192) (lf 16712114361) (lf 16712114361))) (node (node (lf 319523) (lf 113259898847256) (lf 319523) (lf 319523)) (node (lf 15503843527) (lf 9372026965513663807564) (lf 15503843527) (lf 15503843527)) (node (lf 1876163) (lf 666609714691473420) (lf 1876163) (lf 1876163)) (node (lf 3195157) (lf 7231979452087373643814) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4899020807) (lf 3490135) (lf 1098992666072973372) (lf 4899020807)) (node (lf 7583703081) (lf 1008908577555300392) (lf 7583703081) (lf 7583703081)) (node (lf 100949364644899552838074382) (lf 116012436684880) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584194667) (lf 6493992582353198022670) (lf 7584194667) (lf 7584194667))) (node (node (lf 12013756563) (lf 1144021518340046878) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136281) (lf 9150485880549023481910) (lf 66524279136281) (lf 66524279136281)) (node (lf 9003002018649834406036) (lf 129757338239036) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16846332147) (lf 801732003874881574) (lf 16846332147) (lf 16846332147))) (node (node (lf 1269787) (lf 837753097467265048) (lf 1269787) (lf 1269787)) (node (lf 35738356228145) (lf 9371864829330008408128) (lf 35738356228145) (lf 35738356228145)) (node (lf 1827019) (lf 7674593206973476683784) (lf 1827019) (lf 1827019)) (node (lf 1144052310303654074) (lf 792723698397610020) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 26940786663461) (lf 864777994169024542) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527527676485861384) (lf 123159530176596) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852564517) (lf 6493992581253686394892) (lf 7852564517) (lf 7852564517)) (node (lf 3178789) (lf 7674674293757002055728) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204357) (lf 3506487) (lf 8560226095687728234544) (lf 1204357)) (node (lf 89464347826477860678582280) (lf 7600896314765679738910) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7181279307) (lf 1004417075240370184) (lf 7181279307) (lf 7181279307)) (node (lf 16577798375) (lf 8560081960708442816524) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624254603) (lf 3211631) (lf 9003074071839315427408) (lf 13624254603)) (node (lf 16443187379) (lf 1144024264971190312) (lf 16443187379) (lf 16443187379)) (node (lf 6510223439) (lf 1062972118612672548) (lf 6510223439) (lf 6510223439)) (node (lf 140203907735759) (lf 8707800029585975410702) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1220741) (lf 1008913531397734458) (lf 1220741) (lf 1220741)) (node (lf 94905178124558541550665754) (lf 7822284280641524072506) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827015) (lf 6567671468958578475016) (lf 1827015) (lf 1827015)) (node (lf 8121147495) (lf 936846589766008882) (lf 8121147495) (lf 8121147495))) (node (node (lf 87971266199692) (lf 7379535382582227583000) (lf 87971266199692) (lf 87971266199692)) (node (lf 1663171) (lf 7600977402648716738632) (lf 1663171) (lf 1663171)) (node (lf 794719) (lf 9002839845076273135624) (lf 794719) (lf 794719)) (node (lf 17114734785) (lf 1098968476816998436) (lf 17114734785) (lf 17114734785)))) (node (node (node (lf 4630814725) (lf 3178821) (lf 1044936275599523896) (lf 4630814725)) (node (lf 1351139265865875468) (lf 7600977379558972555294) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 100344827939109294114947084) (lf 1062965519932293132) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108807456308923179341512744) (lf 1044912086343712780) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 2080497671) (lf 3408249) (lf 2080497671) (lf 2080497671)) (node (lf 34638441930791) (lf 1117015860944044072) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709085573321) (lf 1004410480854859824) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722695761) (lf 7674638249566820237332) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671546503) (lf 13422362659) (lf 10671546503) (lf 10671546503)) (node (lf 69823350956063) (lf 7822347331036307374138) (lf 69823350956063) (lf 69823350956063)) (node (lf 5973286937) (lf 6789068426640514777096) (lf 5973286937) (lf 5973286937)) (node (lf 66528306077753) (lf 134151156957244) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 8191210140627843072142) (lf 8265042148516679974936) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412670172896167502018) (lf 9372026963314640552008) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101272225) (lf 8707908112678497615880) (lf 15101272225) (lf 15101272225)) (node (lf 3260675) (lf 8560081975002093977638) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9597689991) (lf 3359055) (lf 936853181466918972) (lf 9597689991)) (node (lf 16040583335) (lf 918834384642424872) (lf 16040583335) (lf 16040583335)) (node (lf 8707854109071898132676) (lf 1004399483859370004) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449976939) (lf 738678309348737038) (lf 7449976939) (lf 7449976939))) (node (node (lf 5436219405) (lf 878304192119652376) (lf 5436219405) (lf 5436219405)) (node (lf 7010591510958326464662) (lf 102266795671606) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990867) (lf 1062965522885083192) (lf 1990867) (lf 1990867)) (node (lf 16175177937) (lf 747687708834709540) (lf 16175177937) (lf 16175177937))) (node (node (lf 101715631349909) (lf 711652306692849688) (lf 101715631349909) (lf 101715631349909)) (node (lf 140200551866551) (lf 7600959383852160712768) (lf 140200551866551) (lf 140200551866551)) (node (lf 761883) (lf 6789140484234552836104) (lf 761883) (lf 761883)) (node (lf 16711884985) (lf 1099005863165591656) (lf 16711884985) (lf 16711884985))) (node (node (lf 15369281669) (lf 9150539907251877609496) (lf 15369281669) (lf 15369281669)) (node (lf 1646665) (lf 116562057658446) (lf 1646665) (lf 1646665)) (node (lf 1990891) (lf 747685508469276684) (lf 1990891) (lf 1990891)) (node (lf 3375385) (lf 8781532975879558823974) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2751668233) (lf 3408225) (lf 1071986461069115452) (lf 2751668233)) (node (lf 1466419) (lf 1144016568389681192) (lf 1466419) (lf 1466419)) (node (lf 131405666967751) (lf 129757338665068) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057823949) (lf 747675607495917582) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 46730922074117) (lf 139651063988264) (lf 46730922074117) (lf 46730922074117)) (node (lf 66524279021593) (lf 113261912113206) (lf 66524279021593) (lf 66524279021593)) (node (lf 974937) (lf 1004417078864248894) (lf 974937) (lf 974937)) (node (lf 9224480056519836713138) (lf 936839992696242214) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1302683) (lf 954846689523728408) (lf 1302683) (lf 1302683)) (node (lf 1441187619047702576) (lf 9150512907644345892928) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 2056403) (lf 6789194527430081380360) (lf 2056403) (lf 2056403)) (node (lf 14093884496544902398014) (lf 8560081973902582349860) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 31339370061863) (lf 954849988058611742) (lf 31339370061863) (lf 31339370061863)) (node (lf 128106595147913) (lf 139652204838996) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241477) (lf 7674584201973245181964) (lf 15638241477) (lf 15638241477)) (node (lf 3326245) (lf 855780690384879664) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597575) (lf 3359035) (lf 8707908134668730171440) (lf 1597575)) (node (lf 1925259) (lf 9371783745845017919518) (lf 1925259) (lf 1925259)) (node (lf 15772278987) (lf 950350790235832332) (lf 15772278987) (lf 15772278987)) (node (lf 16040911015) (lf 801717703512834060) (lf 16040911015) (lf 16040911015))) (node (node (lf 1663115) (lf 3375473) (lf 1663115) (lf 1663115)) (node (lf 12416491669) (lf 13690830888) (lf 12416491669) (lf 12416491669)) (node (lf 5436448841) (lf 1004403883113906214) (lf 5436448841) (lf 5436448841)) (node (lf 16040943823) (lf 87970862825492) (lf 16040943823) (lf 16040943823))) (node (node (lf 2080579607) (lf 13087752250) (lf 2080579607) (lf 2080579607)) (node (lf 16845889723) (lf 105565599039546) (lf 16845889723) (lf 16845889723)) (node (lf 1630359) (lf 7674476113383164837896) (lf 1630359) (lf 1630359)) (node (lf 17114800375) (lf 855785095008075832) (lf 17114800375) (lf 17114800375))) (node (node (lf 120956615032972) (lf 9150422813661565763608) (lf 120956615032972) (lf 120956615032972)) (node (lf 46734412128261) (lf 9371864833728054919240) (lf 46734412128261) (lf 46734412128261)) (node (lf 1843423) (lf 1044909887320457224) (lf 1843423) (lf 1843423)) (node (lf 16711950529) (lf 7674728330355460833316) (lf 16711950529) (lf 16711950529)))) (node (node (node (lf 13221568645) (lf 3293509) (lf 8707718987882426777656) (lf 13221568645)) (node (lf 1958065) (lf 8265069173412979130398) (lf 1958065) (lf 1958065)) (node (lf 130305886871749) (lf 122606285078542) (lf 130305886871749) (lf 130305886871749)) (node (lf 136904835915977) (lf 7231979437793722482700) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10671480967) (lf 3506553) (lf 10671480967) (lf 10671480967)) (node (lf 93696104730989123407757334) (lf 1144046255204073512) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132505178579145) (lf 1062965522348212272) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488510795824) (lf 7674674278363839266836) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1253401) (lf 13691805772) (lf 1253401) (lf 1253401)) (node (lf 69823216672799) (lf 8265096210403906191418) (lf 69823216672799) (lf 69823216672799)) (node (lf 16711885013) (lf 792721504474628104) (lf 16711885013) (lf 16711885013)) (node (lf 13872496543862660726840) (lf 1062953976402378814) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 15100813471) (lf 9371846792941266337816) (lf 15100813471) (lf 15100813471)) (node (lf 8412670172895966150788) (lf 8265069198701746569292) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 876645) (lf 6493893502061884063756) (lf 876645) (lf 876645)) (node (lf 3350935) (lf 8560118003799113007142) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134610055) (lf 3539279) (lf 936856480001851452) (lf 10134610055)) (node (lf 1450033) (lf 1080963973643681832) (lf 1450033) (lf 1450033)) (node (lf 8707854107422429315212) (lf 122606687879206) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941739) (lf 87970460172302) (lf 1941739) (lf 1941739))) (node (node (lf 1225023082331226124) (lf 13087473688) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 9076653869361651826838) (lf 7822284278442500816950) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726248130400632900) (lf 122608700391484) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175145137) (lf 855774099891798052) (lf 16175145137) (lf 16175145137))) (node (node (lf 119309428072601) (lf 7526983234382605828120) (lf 119309428072601) (lf 119309428072601)) (node (lf 12819292319) (lf 9150485886046581620800) (lf 12819292319) (lf 12819292319)) (node (lf 614427) (lf 7674584199774221926408) (lf 614427) (lf 614427)) (node (lf 8523833459) (lf 6789149506826970382372) (lf 8523833459) (lf 8523833459))) (node (node (lf 10847144904496058220550) (lf 9150666008041444212760) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535120437257) (lf 9371954909019137376334) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876069) (lf 855771899526365196) (lf 1876069) (lf 1876069)) (node (lf 3490073) (lf 8707908129171172032550) (lf 3490073) (lf 3490073)))) (node (node (node (lf 79791760605869319544422404) (lf 3514795) (lf 8707746012778725933118) (lf 79791760605869319544422404)) (node (lf 11289920815357025861650) (lf 954868679756480552) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8191291231262545068174) (lf 1004399484933111844) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 131957302051020) (lf 8560081961807954444302) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 1243039678052057092) (lf 918841538581725238) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12416639129) (lf 9150593966940080570422) (lf 12416639129) (lf 12416639129)) (node (lf 974919) (lf 1062972120357503038) (lf 974919) (lf 974919)) (node (lf 1675403390463279188) (lf 801737501433020464) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 10671579283) (lf 10200875032) (lf 10671579283) (lf 10671579283)) (node (lf 12953575609) (lf 8855392024062220468288) (lf 12953575609) (lf 12953575609)) (node (lf 2056347) (lf 7674638242969750470664) (lf 2056347) (lf 2056347)) (node (lf 17114816759) (lf 7674647265562168016932) (lf 17114816759) (lf 17114816759))) (node (node (lf 57728185999399) (lf 10603528222) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107668971721) (lf 136355548954736) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906676901) (lf 9002749775282748817420) (lf 15906676901) (lf 15906676901)) (node (lf 3260711) (lf 1062946276330930224) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 873778601320824964) (lf 3350935) (lf 9003074054247129382960) (lf 873778601320824964)) (node (lf 7315267621) (lf 7822284265248361283614) (lf 7315267621) (lf 7315267621)) (node (lf 59928551710733) (lf 950357387305697292) (lf 59928551710733) (lf 59928551710733)) (node (lf 1908841) (lf 7674674273965792755724) (lf 1908841) (lf 1908841))) (node (node (lf 5167489029) (lf 3506545) (lf 5167489029) (lf 5167489029)) (node (lf 101167016476820) (lf 1117005965339246632) (lf 101167016476820) (lf 101167016476820)) (node (lf 62128917192777) (lf 1044957720237375526) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372026984762366017742) (lf 7674584206371291693076) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3691241495) (lf 1080971125838446656) (lf 3691241495) (lf 3691241495)) (node (lf 4362575931) (lf 8855337977568157040698) (lf 4362575931) (lf 4362575931)) (node (lf 6510288981) (lf 6051171642093026263048) (lf 6510288981) (lf 6510288981)) (node (lf 16577880247) (lf 1071957877122252856) (lf 16577880247) (lf 16577880247))) (node (node (lf 10551960982613777399830) (lf 7527136356769936703512) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 117111747322053) (lf 9371873840927309676616) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843297) (lf 7231979435594699227144) (lf 1843297) (lf 1843297)) (node (lf 139654621561024) (lf 8707908128071660404772) (lf 139654621561024) (lf 139654621561024)))) (node (node (node (lf 11074183301) (lf 3375433) (lf 9002893914660080746552) (lf 11074183301)) (node (lf 12819243151) (lf 123155906297886) (lf 12819243151) (lf 12819243151)) (node (lf 114912724033677) (lf 116008006680590) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905372803273) (lf 8707745985290935238668) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1006739465) (lf 3416479) (lf 1006739465) (lf 1006739465)) (node (lf 135802102669491) (lf 7084387493895012302902) (lf 135802102669491) (lf 135802102669491)) (node (lf 1080978823360118984) (lf 1099000916437008432) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16175194349) (lf 855765297222090772) (lf 16175194349) (lf 16175194349))) (node (node (lf 10330573011789929414664) (lf 14228676692) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 140200686117051) (lf 123157785346106) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101272217) (lf 882793497022201864) (lf 15101272217) (lf 15101272217)) (node (lf 16712130745) (lf 1044942876427747396) (lf 16712130745) (lf 16712130745))) (node (node (lf 15100813465) (lf 8855355973274968883224) (lf 15100813465) (lf 15100813465)) (node (lf 98531217785703672605851654) (lf 116561923440716) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 106994141370981130044981282) (lf 8707502790911056789516) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440913) (lf 936839987327369254) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13356032135) (lf 3539285) (lf 1098986069003108412) (lf 13356032135)) (node (lf 532529) (lf 864793387331960872) (lf 532529) (lf 532529)) (node (lf 100949364644900102929465414) (lf 122607895838776) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056427) (lf 1062937482520002574) (lf 2056427) (lf 2056427))) (node (node (lf 3422724115) (lf 918841536971112478) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558553) (lf 105565330604086) (lf 35737953558553) (lf 35737953558553)) (node (lf 134705007206549) (lf 127558314950716) (lf 134705007206549) (lf 134705007206549)) (node (lf 7852679219) (lf 1062939682751217700) (lf 7852679219) (lf 7852679219))) (node (node (lf 7969822190145161576596) (lf 9150296712871999160344) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9371810785588751548574) (lf 8265060184905422045248) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1810643) (lf 9002749773083725561864) (lf 1810643) (lf 1810643)) (node (lf 17114816747) (lf 8560036937906308562980) (lf 17114816747) (lf 17114816747))) (node (node (lf 15503646887) (lf 9372062965723380514840) (lf 15503646887) (lf 15503646887)) (node (lf 99135164195684672269221896) (lf 136353267253326) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047258149) (lf 1062937482385784844) (lf 7047258149) (lf 7047258149)) (node (lf 3440927) (lf 8707664940288851722288) (lf 3440927) (lf 3440927)))) (node (node (node (lf 900803497552822404) (lf 3309923) (lf 9003056047545201262654) (lf 900803497552822404)) (node (lf 12550824083) (lf 12885426216) (lf 12550824083) (lf 12550824083)) (node (lf 1712209) (lf 122606552842276) (lf 1712209) (lf 1712209)) (node (lf 69826572574799) (lf 8707691943194918322190) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1220755) (lf 12214255651) (lf 1220755) (lf 1220755)) (node (lf 136901614297241) (lf 131953610063926) (lf 136901614297241) (lf 136901614297241)) (node (lf 1777875) (lf 1062977069569114216) (lf 1777875) (lf 1777875)) (node (lf 136905641205973) (lf 882802294725836848) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12550627467) (lf 7379517368183718068248) (lf 12550627467) (lf 12550627467)) (node (lf 12953526449) (lf 8855446067257749012544) (lf 12953526449) (lf 12953526449)) (node (lf 6510321741) (lf 801715504489578504) (lf 6510321741) (lf 6510321741)) (node (lf 17114783935) (lf 8560118002699601379364) (lf 17114783935) (lf 17114783935))) (node (node (lf 57727649128485) (lf 7600878300367170224158) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262142083443769540) (lf 1004392885984198664) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9003074085041038983332) (lf 7674593209172499939340) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375405) (lf 7674701315354766327856) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3326259) (lf 7674728336952530599984) (lf 77978150488493595035746308)) (node (lf 57728186064937) (lf 9371765731446508404766) (lf 57728186064937) (lf 57728186064937)) (node (lf 8560262142083443753096) (lf 122604673794056) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449927719) (lf 7010555458514021908492) (lf 7449927719) (lf 7449927719))) (node (node (lf 9597722763) (lf 3309929) (lf 8781695128555888640080) (lf 9597722763)) (node (lf 1089973376620322962) (lf 1080973869248479272) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 62127843434569) (lf 1004417077119418404) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194347) (lf 1062927584633257998) (lf 16175194347) (lf 16175194347))) (node (node (lf 10268876933) (lf 864793387533336634) (lf 10268876933) (lf 10268876933)) (node (lf 1116998273120780440) (lf 7379562422871689527354) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1728711) (lf 720652915320127496) (lf 1728711) (lf 1728711)) (node (lf 2023543) (lf 1098975076840013872) (lf 2023543) (lf 2023543))) (node (node (lf 14832378005) (lf 9150404799263056248856) (lf 14832378005) (lf 14832378005)) (node (lf 581699) (lf 136352327729216) (lf 581699) (lf 581699)) (node (lf 14832804045) (lf 7674674271766769500168) (lf 14832804045) (lf 14832804045)) (node (lf 17114800353) (lf 1044925280483246116) (lf 17114800353) (lf 17114800353)))) (node (node (node (lf 2483134469) (lf 3506497) (lf 855785088431390776) (lf 2483134469)) (node (lf 7315365925) (lf 8855337962174994251806) (lf 7315365925) (lf 7315365925)) (node (lf 100344827939109294114947140) (lf 950367282910494732) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66527500509225) (lf 855760899175579660) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1171471) (lf 3309941) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 1117009263874179112) (lf 1499191) (lf 1499191)) (node (lf 114912858317001) (lf 122607358148656) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856913489) (lf 6789194534027151147028) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12282175639) (lf 918844288233209928) (lf 12282175639) (lf 12282175639)) (node (lf 69823350956091) (lf 8855355991966666555450) (lf 69823350956091) (lf 69823350956091)) (node (lf 8120967257) (lf 8559928836122088685576) (lf 8120967257) (lf 8120967257)) (node (lf 2039929) (lf 127554087092284) (lf 2039929) (lf 2039929))) (node (node (lf 8191075032088930599054) (lf 9371810764144247308312) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 125908377247941) (lf 123158724870216) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401457315920) (lf 8707800026287440527368) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3187075) (lf 792724797909237798) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764803079) (lf 3391821) (lf 9003056044246666379320) (lf 4764803079)) (node (lf 1564815) (lf 837769590141796392) (lf 1564815) (lf 1564815)) (node (lf 121509793800333) (lf 1062965520066510862) (lf 121509793800333) (lf 121509793800333)) (node (lf 1117024664621465800) (lf 9003074034455920082956) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 5436219407) (lf 3473791) (lf 5436219407) (lf 5436219407)) (node (lf 105015642841255) (lf 8264979114614571089974) (lf 105015642841255) (lf 105015642841255)) (node (lf 942163) (lf 950363987328352312) (lf 942163) (lf 942163)) (node (lf 16175177961) (lf 8560145015501272629268) (lf 16175177961) (lf 16175177961))) (node (node (lf 101715631349911) (lf 17046683683) (lf 101715631349911) (lf 101715631349911)) (node (lf 17114341567) (lf 9372062984415078187066) (lf 17114341567) (lf 17114341567)) (node (lf 761939) (lf 6125057697579801018376) (lf 761939) (lf 761939)) (node (lf 136905641238745) (lf 1098992669026058320) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 417827) (lf 9371873814539030609944) (lf 417827) (lf 417827)) (node (lf 13893165191) (lf 136353133035596) (lf 13893165191) (lf 13893165191)) (node (lf 1925351) (lf 7010429357724455305228) (lf 1925351) (lf 1925351)) (node (lf 3277077) (lf 8707718977986822127654) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1677795333) (lf 3391835) (lf 1062977062656868412) (lf 1677795333)) (node (lf 7583834161) (lf 1080966172666970152) (lf 7583834161) (lf 7583834161)) (node (lf 114912858300615) (lf 122609506451536) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584194637) (lf 738668408241160206) (lf 7584194637) (lf 7584194637))) (node (node (lf 7748434236364146507923) (lf 109964249595944) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953443865) (lf 109963377180726) (lf 35737953443865) (lf 35737953443865)) (node (lf 9002984002601856041108) (lf 130856849883196) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443662515) (lf 828753601639153702) (lf 16443662515) (lf 16443662515))) (node (node (lf 2080595987) (lf 864774695634141208) (lf 2080595987) (lf 2080595987)) (node (lf 35738222010417) (lf 7822347334334842257472) (lf 35738222010417) (lf 35738222010417)) (node (lf 2056415) (lf 8560036922513145774088) (lf 2056415) (lf 2056415)) (node (lf 2089087) (lf 7010555471708161441828) (lf 2089087) (lf 2089087))) (node (node (lf 31338833174565) (lf 900806791724859422) (lf 31338833174565) (lf 31338833174565)) (node (lf 110514274869385) (lf 131955623329876) (lf 110514274869385) (lf 110514274869385)) (node (lf 6778560549) (lf 6789140486433576091660) (lf 6778560549) (lf 6778560549)) (node (lf 3195173) (lf 8560118009296671146032) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597573) (lf 3178809) (lf 8707800048277673082928) (lf 1597573)) (node (lf 89464347826477860678565896) (lf 8264979101420431556638) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 13893214411) (lf 1044957718224109576) (lf 13893214411) (lf 13893214411)) (node (lf 15638257863) (lf 8707655913298387664908) (lf 15638257863) (lf 15638257863))) (node (node (lf 1171595) (lf 3244399) (lf 9003083079038570184784) (lf 1171595)) (node (lf 12013838485) (lf 1008918473160097832) (lf 12013838485) (lf 12013838485)) (node (lf 7583965263) (lf 1071972720797663268) (lf 7583965263) (lf 7583965263)) (node (lf 17114734831) (lf 8781587005880947834894) (lf 17114734831) (lf 17114734831))) (node (node (lf 14295408773) (lf 1080971125435793466) (lf 14295408773) (lf 14295408773)) (node (lf 11585104751533025091610) (lf 8265006138411358617658) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 2023647) (lf 6789032397843495747592) (lf 2023647) (lf 2023647)) (node (lf 8121147447) (lf 1044932980823097394) (lf 8121147447) (lf 8121147447))) (node (node (lf 990879889287708812) (lf 7600896311467144855576) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1613893) (lf 8265060189303468556360) (lf 1613893) (lf 1613893)) (node (lf 778319) (lf 855758700152324104) (lf 778319) (lf 778319)) (node (lf 17114603713) (lf 7674701308757696561188) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 9463472261) (lf 3195205) (lf 1062950674377441336) (lf 9463472261)) (node (lf 1450151) (lf 8265060166213724373022) (lf 1450151) (lf 1450151)) (node (lf 100344827939109294114897932) (lf 1098994316951322636) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 108807751456828358694338600) (lf 1062926485121630220) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5301854223) (lf 3424633) (lf 5301854223) (lf 5301854223)) (node (lf 34638307680295) (lf 15033172008) (lf 34638307680295) (lf 34638307680295)) (node (lf 132505178595529) (lf 950373882396278832) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129722695729) (lf 8707655917696434176020) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12282224791) (lf 13422362691) (lf 12282224791) (lf 12282224791)) (node (lf 34638576148511) (lf 8855364999165921312826) (lf 34638576148511) (lf 34638576148511)) (node (lf 8120901657) (lf 666607515668217864) (lf 8120901657) (lf 8120901657)) (node (lf 66527500640313) (lf 882809991307231294) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8191210140077751713934) (lf 8855337958876459368472) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7822338331541218279556) (lf 136352864600136) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101206689) (lf 8781695088973470040072) (lf 15101206689) (lf 15101206689)) (node (lf 3285391) (lf 8707655927592038826022) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134560903) (lf 3408207) (lf 1044939574134423612) (lf 10134560903)) (node (lf 16040386703) (lf 927841584031383592) (lf 16040386703) (lf 16040386703)) (node (lf 8117504253868195217548) (lf 116008409333780) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960235) (lf 747685508603494414) (lf 16040960235) (lf 16040960235))) (node (node (lf 5436219401) (lf 918841536568459288) (lf 5436219401) (lf 5436219401)) (node (lf 9076653869361651925158) (lf 9371783759039157452854) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728659) (lf 116011227922492) (lf 1728659) (lf 1728659)) (node (lf 16175177905) (lf 792723705108496420) (lf 16175177905) (lf 16175177905))) (node (node (lf 101715094446217) (lf 6715326495137909162008) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819325087) (lf 7822320312737077985344) (lf 12819325087) (lf 12819325087)) (node (lf 680011) (lf 738665109706276872) (lf 680011) (lf 680011)) (node (lf 136904835801273) (lf 1071986464424575084) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15302172804) (lf 116558433779736) (lf 15302172804) (lf 15302172804)) (node (lf 57729796874311) (lf 8855446074954330406990) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925315) (lf 792721504743063564) (lf 1925315) (lf 1925315)) (node (lf 3408153) (lf 8560226090190170095654) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4899151881) (lf 3440993) (lf 1099008059235991612) (lf 4899151881)) (node (lf 11289668611578869858322) (lf 900825483422728232) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 131405666967695) (lf 130856850292846) (lf 131405666967695) (lf 131405666967695)) (node (lf 1080994218402152652) (lf 7231871352502177021966) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1243006692703223812) (lf 878304194132918326) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11511308769138242404392) (lf 9371873831031705026614) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 729111) (lf 1044951124778221630) (lf 729111) (lf 729111)) (node (lf 2007157) (lf 1044926383753330726) (lf 2007157) (lf 2007157))) (node (node (lf 1269907) (lf 1008889885857480728) (lf 1269907) (lf 1269907)) (node (lf 1441187619047669808) (lf 113262583201856) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1728667) (lf 792708305234821128) (lf 1728667) (lf 1728667)) (node (lf 14093884496544365527102) (lf 8707655926492527198244) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 26940786663433) (lf 1008893184392364062) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455598217) (lf 131956428636256) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241445) (lf 8560027917512914272268) (lf 15638241445) (lf 15638241445)) (node (lf 3162407) (lf 882802288551755824) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204363) (lf 3391803) (lf 8781695110963702595632) (lf 1204363)) (node (lf 15704998026) (lf 7379562407478526738462) (lf 15704998026) (lf 15704998026)) (node (lf 13893197963) (lf 792710505801580556) (lf 13893197963) (lf 13893197963)) (node (lf 16577781927) (lf 7674647252368028483596) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 3441009) (lf 1155085) (lf 1155085)) (node (lf 16443187365) (lf 1144026463994478632) (lf 16443187365) (lf 16443187365)) (node (lf 62128917192781) (lf 116009617293350) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718439) (lf 855771900063236116) (lf 17114718439) (lf 17114718439))) (node (node (lf 3691192343) (lf 900827140743299136) (lf 3691192343) (lf 3691192343)) (node (lf 12550824091) (lf 9371810782835944980538) (lf 12550824091) (lf 12550824091)) (node (lf 2023575) (lf 8707493781512778776584) (lf 2023575) (lf 2023575)) (node (lf 16712130791) (lf 882806692772347960) (lf 16712130791) (lf 16712130791))) (node (node (lf 120957017686156) (lf 102264782405656) (lf 120957017686156) (lf 120957017686156)) (node (lf 97926681079912863791333380) (lf 8855365006862502707272) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1827023) (lf 1062924286098374664) (lf 1827023) (lf 1827023)) (node (lf 16175079617) (lf 8707745998485074772004) (lf 16175079617) (lf 16175079617)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 7674728341350577111096) (lf 10000375941)) (node (lf 12819243175) (lf 113260301500446) (lf 12819243175) (lf 12819243175)) (node (lf 112713566560397) (lf 950349690858405902) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803301) (lf 7674701295563557027852) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13892706439) (lf 3539321) (lf 13892706439) (lf 13892706439)) (node (lf 105015777091763) (lf 16643981352) (lf 105015777091763) (lf 105015777091763)) (node (lf 132506252353741) (lf 1062972119417978928) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488242360368) (lf 8560117993903508357140) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 31337759301653) (lf 1144026468625399884) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115691405495) (lf 8855392020763685584954) (lf 106115691405495) (lf 106115691405495)) (node (lf 14564368537) (lf 828750301493657608) (lf 14564368537) (lf 14564368537)) (node (lf 13872496542763149099064) (lf 1071961175657136190) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 106113677910169) (lf 7600977376260437671960) (lf 106113677910169) (lf 106113677910169)) (node (lf 1630279) (lf 8855365009061525962828) (lf 1630279) (lf 1630279)) (node (lf 942181) (lf 6789041407241773760524) (lf 942181) (lf 942181)) (node (lf 3547567) (lf 8707691956389057855526) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208351879) (lf 3211601) (lf 1044942872669356092) (lf 11208351879)) (node (lf 4362477609) (lf 1116992771199516712) (lf 4362477609) (lf 4362477609)) (node (lf 8707854109071898083468) (lf 116010289201200) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16846282987) (lf 882793497424855054) (lf 16846282987) (lf 16846282987))) (node (node (lf 1225023082331226120) (lf 878301993499017246) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 9076653868811560468630) (lf 8265006136212335362102) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762089264516544363790356) (lf 116012436029500) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132506789224625) (lf 882795697656070180) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 119309428007049) (lf 7600770210677578252312) (lf 119309428007049) (lf 119309428007049)) (node (lf 17114325175) (lf 109964048269376) (lf 17114325175) (lf 17114325175)) (node (lf 1007643) (lf 8560027915313891016712) (lf 1007643) (lf 1007643)) (node (lf 8523833451) (lf 747687702123823140) (lf 8523833451) (lf 8523833451))) (node (node (lf 88859811120682653817520134) (lf 131951596797976) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259970569) (lf 9150666037728258162766) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315726437) (lf 882793497290637324) (lf 7315726437) (lf 7315726437)) (node (lf 3522841) (lf 8781695105466144456742) (lf 3522841) (lf 3522841)))) (node (node (node (lf 110511187370119) (lf 3539297) (lf 8707800055974254477374) (lf 110511187370119)) (node (lf 12550856883) (lf 1008911876090232872) (lf 12550856883) (lf 12550856883)) (node (lf 8781650092566125297806) (lf 950360687451242532) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 130307833233612) (lf 8707655914397899292686) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1243039678253408260) (lf 954870335600754742) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 16711622839) (lf 123157516910646) (lf 16711622839) (lf 16711622839)) (node (lf 581655) (lf 950373883738456132) (lf 581655) (lf 581655)) (node (lf 1675405039932047444) (lf 828759099197292592) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 10671579275) (lf 1143997876691861528) (lf 10671579275) (lf 10671579275)) (node (lf 12953575601) (lf 9150539929242110165056) (lf 12953575601) (lf 12953575601)) (node (lf 9224371956932425629850) (lf 8560081958509419560968) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114816751) (lf 828752495416639524) (lf 17114816751) (lf 17114816751))) (node (node (lf 57727112241161) (lf 1144001175226744862) (lf 57727112241161) (lf 57727112241161)) (node (lf 119311039013001) (lf 139654083887216) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443547845) (lf 6494001588452941152268) (lf 16443547845) (lf 16443547845)) (node (lf 3309863) (lf 1071953475719888944) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1089541) (lf 3375425) (lf 936846584397135922) (lf 1089541)) (node (lf 4094042125) (lf 9150449838557864919070) (lf 4094042125) (lf 4094042125)) (node (lf 59928820162629) (lf 950360685840629772) (lf 59928820162629) (lf 59928820162629)) (node (lf 66528037642343) (lf 8560117989505461846028) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 630797) (lf 3424627) (lf 630797) (lf 630797)) (node (lf 134152768077988) (lf 13825065000) (lf 134152768077988) (lf 134152768077988)) (node (lf 6510223433) (lf 1062965521677123622) (lf 6510223433) (lf 6510223433)) (node (lf 1974385) (lf 747678906030800916) (lf 1974385) (lf 1974385))) (node (node (lf 84022336846697872777953286) (lf 12885426211) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 173727132655674) (lf 9150485882748046737466) (lf 173727132655674) (lf 173727132655674)) (node (lf 5973385289) (lf 6124958618387998687240) (lf 5973385289) (lf 5973385289)) (node (lf 17114783975) (lf 1098979474886524984) (lf 17114783975) (lf 17114783975))) (node (node (lf 10551960982613777399822) (lf 7822284261949826400280) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125907840344261) (lf 8265096218100487585864) (lf 125907840344261) (lf 125907840344261)) (node (lf 12986944728738600517712) (lf 7674701293364533772296) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 139654084690112) (lf 8781695104366632828964) (lf 139654084690112) (lf 139654084690112)))) (node (node (node (lf 13221666949) (lf 3408201) (lf 8560226100085774745656) (lf 13221666949)) (node (lf 16040468623) (lf 9371954882630858309662) (lf 16040468623) (lf 16040468623)) (node (lf 130306960662733) (lf 122605076447246) (lf 130306960662733) (lf 130306960662733)) (node (lf 9150666052579048063176) (lf 8560226075896518934540) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 3288457229) (lf 3359103) (lf 3288457229) (lf 3288457229)) (node (lf 105015777091751) (lf 7379535399074901999670) (lf 105015777091751) (lf 105015777091751)) (node (lf 1080987069898670284) (lf 116010422599730) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16175194345) (lf 882786895388966932) (lf 16175194345) (lf 16175194345))) (node (node (lf 10330573028832560988180) (lf 15033983072) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953575607) (lf 9371954898024021098554) (lf 12953575607) (lf 12953575607)) (node (lf 16711885001) (lf 936836692550746120) (lf 16711885001) (lf 16711885001)) (node (lf 136905775456441) (lf 1062957274937262148) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15101075617) (lf 9150503878454858579992) (lf 15101075617) (lf 15101075617)) (node (lf 13893181639) (lf 8855446073854818779212) (lf 13893181639) (lf 13893181639)) (node (lf 1892581) (lf 720657313635139596) (lf 1892581) (lf 1892581)) (node (lf 3457297) (lf 1044926379994873894) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7305658333200028598407) (lf 3359063) (lf 1044949469739221052) (lf 7305658333200028598407)) (node (lf 7583834161) (lf 900822184887795752) (lf 7583834161) (lf 7583834161)) (node (lf 100948774286038799349235726) (lf 14161281084) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1925323) (lf 1071944681774759950) (lf 1925323) (lf 1925323))) (node (node (lf 10134659219) (lf 954870333990141982) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023607) (lf 9371810780636921724982) (lf 66524816023607) (lf 66524816023607)) (node (lf 134704470204565) (lf 129749620514876) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986896947) (lf 1071946882005975076) (lf 7986896947) (lf 7986896947))) (node (node (lf 7969822186296669536392) (lf 86871619387416) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1581121) (lf 8855355995265201438784) (lf 1581121) (lf 1581121)) (node (lf 1810635) (lf 6494001586253917896712) (lf 1810635) (lf 1810635)) (node (lf 17114816699) (lf 8707610890496253411364) (lf 17114816699) (lf 17114816699))) (node (node (lf 15503515783) (lf 139648178307096) (lf 15503515783) (lf 15503515783)) (node (lf 99135754491495030974873608) (lf 9372062995410194464846) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7315693637) (lf 1071944681640542220) (lf 7315693637) (lf 7315693637)) (node (lf 3473695) (lf 828759092486406192) (lf 3473695) (lf 3473695)))) (node (node (node (lf 109960357789828) (lf 3342691) (lf 8781713133058793504830) (lf 109960357789828)) (node (lf 16308986035) (lf 1144019866924613672) (lf 16308986035) (lf 16308986035)) (node (lf 44535523156041) (lf 950363985986175012) (lf 44535523156041) (lf 44535523156041)) (node (lf 13503584177088541573222) (lf 9002839848374808018958) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 14295408787) (lf 12214362166) (lf 14295408787) (lf 14295408787)) (node (lf 12953526425) (lf 9372026953419035902006) (lf 12953526425) (lf 12953526425)) (node (lf 1827033) (lf 1071986467847127148) (lf 1827033) (lf 1827033)) (node (lf 16712114405) (lf 936845490254381104) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805797013) (lf 7600878297068635340824) (lf 10805797013) (lf 10805797013)) (node (lf 12953526433) (lf 9150593972437638709312) (lf 12953526433) (lf 12953526433)) (node (lf 6241820749) (lf 7674647250169005228040) (lf 6241820749) (lf 6241820749)) (node (lf 17114718399) (lf 8707691955289546227748) (lf 17114718399) (lf 17114718399))) (node (node (lf 31338833158153) (lf 8264961087021922041886) (lf 31338833158153) (lf 31338833158153)) (node (lf 7969930299079227113608) (lf 1004393985495842824) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449944167) (lf 8707610877302113878028) (lf 7449944167) (lf 7449944167)) (node (lf 3162419) (lf 8560145030894435418160) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 1106053) (lf 3359031) (lf 8560172052492199690288) (lf 1106053)) (node (lf 57727649128457) (lf 7084387480700872769566) (lf 57727649128457) (lf 57727649128457)) (node (lf 1663051) (lf 1004407179635572744) (lf 1663051) (lf 1663051)) (node (lf 6912794663) (lf 7231916387398939181068) (lf 6912794663) (lf 6912794663))) (node (node (lf 10403029131) (lf 3342697) (lf 9003056057440805912656) (lf 10403029131)) (node (lf 12416606373) (lf 1117002666804314152) (lf 12416606373) (lf 12416606373)) (node (lf 5436465225) (lf 1044957720103157796) (lf 5436465225) (lf 5436465225)) (node (lf 132507192058063) (lf 1098956382189092878) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 117108257235077) (lf 900827140340645946) (lf 117108257235077) (lf 117108257235077)) (node (lf 1531963) (lf 7527136375461634375738) (lf 1531963) (lf 1531963)) (node (lf 2023635) (lf 6051162634893771505672) (lf 2023635) (lf 2023635)) (node (lf 8121147507) (lf 828760198708920370) (lf 8121147507) (lf 8121147507))) (node (node (lf 14832377997) (lf 100065759117336) (lf 14832377997) (lf 14832377997)) (node (lf 1614019) (lf 9372062987713613070400) (lf 1614019) (lf 1614019)) (node (lf 1810645) (lf 8560117987306438590472) (lf 1810645) (lf 1810645)) (node (lf 17114800321) (lf 1062939679261163556) (lf 17114800321) (lf 17114800321)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 882806686598266936) (lf 2483200005)) (node (lf 7315169293) (lf 109961766567966) (lf 7315169293) (lf 7315169293)) (node (lf 100344237589254090412032012) (lf 950373879980359692) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 108807751488355205487820872) (lf 882782497342455820) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 2080497675) (lf 3252619) (lf 2080497675) (lf 2080497675)) (node (lf 34638441930803) (lf 14227767336) (lf 34638441930803) (lf 34638441930803)) (node (lf 123709085573325) (lf 1004407182319927344) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856913457) (lf 792714902304587796) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671546515) (lf 954873085252239432) (lf 10671546515) (lf 10671546515)) (node (lf 35738356211743) (lf 112162668904506) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510288921) (lf 8707502788712033533960) (lf 6510288921) (lf 6510288921)) (node (lf 66528440393785) (lf 129753110380604) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 8191210140627843104918) (lf 7527172385566955733016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747289221) (lf 9150666034429723279432) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101305041) (lf 8781587002582412951560) (lf 15101305041) (lf 15101305041)) (node (lf 3195139) (lf 7231916401692590342182) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617368583) (lf 3490125) (lf 9003083065844430651448) (lf 2617368583)) (node (lf 1958079) (lf 864791188308672552) (lf 1958079) (lf 1958079)) (node (lf 130305886822541) (lf 1071979316391034894) (lf 130305886822541) (lf 130305886822541)) (node (lf 1117024664621449416) (lf 6124985643284297842702) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 3288440841) (lf 3506559) (lf 3288440841) (lf 3288440841)) (node (lf 105015642742935) (lf 8855274924974350483510) (lf 105015642742935) (lf 105015642742935)) (node (lf 1745107) (lf 1004407182856798264) (lf 1745107) (lf 1745107)) (node (lf 132507057856721) (lf 8707718968091217477652) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 101715094462601) (lf 17046683715) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819325111) (lf 139650460008506) (lf 12819325111) (lf 12819325111)) (node (lf 761931) (lf 6493992579054663139336) (lf 761931) (lf 761931)) (node (lf 16712016089) (lf 1062977066146562152) (lf 16712016089) (lf 16712016089))) (node (node (lf 1351717) (lf 8265096191712208519192) (lf 1351717) (lf 1351717)) (node (lf 15503777927) (lf 139651667968076) (lf 15503777927) (lf 15503777927)) (node (lf 1990887) (lf 8707529812508821061644) (lf 1990887) (lf 1990887)) (node (lf 3293461) (lf 7674728331454972461094) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4899020805) (lf 3318163) (lf 1071984262045827132) (lf 4899020805)) (node (lf 16174817457) (lf 1116994970222805032) (lf 16174817457) (lf 16174817457)) (node (lf 131405666967755) (lf 127558315409512) (lf 131405666967755) (lf 131405666967755)) (node (lf 13429734148749317144652) (lf 8560027918612425900046) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1220629) (lf 131954482479144) (lf 1220629) (lf 1220629)) (node (lf 66524816023593) (lf 7600977392753112088630) (lf 66524816023593) (lf 66524816023593)) (node (lf 9003002017000365523092) (lf 134154579509308) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880243) (lf 91270203015206) (lf 16577880243) (lf 16577880243))) (node (node (lf 2080595979) (lf 900803493189976088) (lf 2080595979) (lf 2080595979)) (node (lf 11806208975238779568176) (lf 8265069192104676802624) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1826971) (lf 8707610875103090622472) (lf 1826971) (lf 1826971)) (node (lf 69827243663423) (lf 7231916400593078714404) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 22542605918217) (lf 918821190502776862) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035271) (lf 9372026969911710318676) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906709733) (lf 738667308729532428) (lf 15906709733) (lf 15906709733)) (node (lf 3260709) (lf 8707691961886615994416) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138823) (lf 3211577) (lf 8781587024572645507120) (lf 1138823)) (node (lf 1532043) (lf 9150422816960100646942) (lf 1532043) (lf 1532043)) (node (lf 15772262603) (lf 950349690724188172) (lf 15772262603) (lf 15772262603)) (node (lf 15638257831) (lf 8781442889593360089100) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624270987) (lf 3285391) (lf 8781713156148537688168) (lf 13624270987)) (node (lf 16443138213) (lf 1080976068271767592) (lf 16443138213) (lf 16443138213)) (node (lf 53331750395977) (lf 1071979317867429924) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194319) (lf 738678309751390228) (lf 16175194319) (lf 16175194319))) (node (node (lf 1745045) (lf 12482723875) (lf 1745045) (lf 1745045)) (node (lf 12819325107) (lf 8855301948771138011194) (lf 12819325107) (lf 12819325107)) (node (lf 1826967) (lf 630578718649188360) (lf 1826967) (lf 1826967)) (node (lf 8523800631) (lf 1071954578587369522) (lf 8523800631) (lf 8523800631))) (node (node (lf 120957017735316) (lf 7822257240352062128152) (lf 120957017735316) (lf 120957017735316)) (node (lf 46734412161093) (lf 8855355999663247949896) (lf 46734412161093) (lf 46734412161093)) (node (lf 1040479) (lf 882780298319200264) (lf 1040479) (lf 1040479)) (node (lf 16712081633) (lf 8560145024297365651492) (lf 16712081633) (lf 16712081633)))) (node (node (node (lf 10000343173) (lf 3227973) (lf 1098979471933276216) (lf 10000343173)) (node (lf 1564849) (lf 9150503881753393463326) (lf 1564849) (lf 1564849)) (node (lf 130306155323595) (lf 87970460360718) (lf 130306155323595) (lf 130306155323595)) (node (lf 136905372803303) (lf 1071933684510588940) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10671480971) (lf 3449251) (lf 10671480971) (lf 10671480971)) (node (lf 93696104730989123407855638) (lf 1117024657037197352) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132506252353743) (lf 1004417077924724784) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129722499121) (lf 828743699323617300) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12282159239) (lf 13423370312) (lf 12282159239) (lf 12282159239)) (node (lf 69823216705591) (lf 113262180548666) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101272277) (lf 7674512142180183867400) (lf 15101272277) (lf 15101272277)) (node (lf 13872496543863466164312) (lf 936853186835775550) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805829785) (lf 9150485864056349065240) (lf 10805829785) (lf 10805829785)) (node (lf 8412634141899923931268) (lf 9372062992111659581512) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8302034753247350751392) (lf 720654015100207116) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3293443) (lf 828753594928267302) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208302727) (lf 3440975) (lf 1062953972912341052) (lf 11208302727)) (node (lf 16040583311) (lf 954863182198259752) (lf 16040583311) (lf 16040583311)) (node (lf 8707800064226900869260) (lf 116009483894820) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16846266603) (lf 792721504877281294) (lf 16846266603) (lf 16846266603))) (node (node (lf 1225005487863463944) (lf 10200834072) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 9076653869361651925142) (lf 7379562420672666271798) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1744981) (lf 122608297689148) (lf 1744981) (lf 1744981)) (node (lf 132507057660081) (lf 828752502127525924) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 101715631349897) (lf 7084261376612771282968) (lf 101715631349897) (lf 101715631349897)) (node (lf 17114325179) (lf 8265042170506912530496) (lf 17114325179) (lf 17114325179)) (node (lf 679963) (lf 7010501413119470108680) (lf 679963) (lf 679963)) (node (lf 9187586568371679461560) (lf 1099008062188847212) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10846928731713944436742) (lf 9150593950447406153752) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 57729259986953) (lf 9150593980134220103758) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990851) (lf 828750301762093068) (lf 1990851) (lf 1990851)) (node (lf 3424537) (lf 8707800042780114944038) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4899282953) (lf 3473761) (lf 1099009158747635772) (lf 4899282953)) (node (lf 11289920815357227327522) (lf 918839882200645672) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 131405532717199) (lf 1004393987374891044) (lf 131405532717199) (lf 131405532717199)) (node (lf 131957302051044) (lf 792711603769704462) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1243039678253408274) (lf 878307492667850806) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 11511308765289750265880) (lf 8855392018564662329398) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 679959) (lf 1044957721847988286) (lf 679959) (lf 679959)) (node (lf 66528306159701) (lf 1062940782262845478) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1269899) (lf 1080947480969150488) (lf 1269899) (lf 1269899)) (node (lf 1441187618913452080) (lf 9371873836529263165504) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 2056395) (lf 7010555456314998652936) (lf 2056395) (lf 2056395)) (node (lf 14093884494345342271550) (lf 8781442902787499622436) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 57727649128487) (lf 1080950779504033822) (lf 57727649128487) (lf 57727649128487)) (node (lf 119310502109321) (lf 136354475212896) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443613413) (lf 8707601870102859120652) (lf 16443613413) (lf 16443613413)) (node (lf 3211559) (lf 936845484885508144) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597579) (lf 3506491) (lf 9003056039848619868208) (lf 1597579)) (node (lf 4094042149) (lf 7527136360068471586846) (lf 4094042149) (lf 4094042149)) (node (lf 8634004080183119200394) (lf 950356287794053132) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15503777959) (lf 828739301277106188) (lf 15503777959) (lf 15503777959))) (node (node (lf 106507) (lf 3457393) (lf 106507) (lf 106507)) (node (lf 16443187349) (lf 1008919572671741992) (lf 16443187349) (lf 16443187349)) (node (lf 6510223437) (lf 950363986120392742) (lf 6510223437) (lf 6510223437)) (node (lf 16040911055) (lf 1062937482922655764) (lf 16040911055) (lf 16040911055))) (node (node (lf 2080563219) (lf 954870336271843392) (lf 2080563219) (lf 2080563219)) (node (lf 16845856947) (lf 7600959380553625829434) (lf 16845856947) (lf 16845856947)) (node (lf 9076798002143725928598) (lf 9002641686692668473352) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16712130743) (lf 1044936279357980728) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302559) (lf 9371783742546483036184) (lf 1302559) (lf 1302559)) (node (lf 97926681115941660810297348) (lf 9150512912042392404040) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2089183) (lf 1071931485487333384) (lf 2089183) (lf 2089183)) (node (lf 139654621692128) (lf 8560226089090658467876) (lf 139654621692128) (lf 139654621692128)))) (node (node (node (lf 11074117765) (lf 3211591) (lf 8560172056890246201400) (lf 11074117765)) (node (lf 11879637135) (lf 9371873817837565493278) (lf 11879637135) (lf 11879637135)) (node (lf 130305886871693) (lf 1004399483456716814) (lf 130305886871693) (lf 130305886871693)) (node (lf 132506789388489) (lf 8707718963693170966540) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13892837519) (lf 3187075) (lf 13892837519) (lf 13892837519)) (node (lf 101717107957927) (lf 1144050653250650152) (lf 101717107957927) (lf 101717107957927)) (node (lf 132506252353737) (lf 1071979318672736304) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312604388730732592) (lf 8781478922788425629716) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 31337759285257) (lf 13825065027) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953575611) (lf 116560715481146) (lf 12953575611) (lf 12953575611)) (node (lf 15101272265) (lf 87970057519112) (lf 15101272265) (lf 15101272265)) (node (lf 16712130805) (lf 1098982773421408318) (lf 16712130805) (lf 16712130805))) (node (node (lf 123708011454623) (lf 7822338305145354944536) (lf 123708011454623) (lf 123708011454623)) (node (lf 5302198343) (lf 113263388508236) (lf 5302198343) (lf 5302198343)) (node (lf 942183) (lf 639588116927201292) (lf 942183) (lf 942183)) (node (lf 3293449) (lf 855775192826740774) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355835527) (lf 3375445) (lf 1062957271447273532) (lf 13355835527)) (node (lf 401449) (lf 12214255656) (lf 401449) (lf 401449)) (node (lf 1695823) (lf 122607358967856) (lf 1695823) (lf 1695823)) (node (lf 16040943819) (lf 936836692953399310) (lf 16040943819) (lf 16040943819))) (node (node (lf 1225023082331209736) (lf 878307491057238046) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 1515577) (lf 8855301946572114755638) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400632852) (lf 122609505796156) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16174948529) (lf 936838893184614436) (lf 16174948529) (lf 16174948529))) (node (node (lf 6789122479188201341064) (lf 7822131139562495524888) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 140200551833759) (lf 9371846814931498893376) (lf 140200551833759) (lf 140200551833759)) (node (lf 104576584825608356753915930) (lf 8707601867903835865096) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523833403) (lf 7010510435711887654948) (lf 8523833403) (lf 8523833403))) (node (node (lf 10847144912192639614982) (lf 9372026936926361485336) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874249) (lf 131955220676686) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852597349) (lf 936836692819181580) (lf 7852597349) (lf 7852597349)) (node (lf 3359007) (lf 9003083055948826001446) (lf 3359007) (lf 3359007)))) (node (node (node (lf 110511187370117) (lf 3195235) (lf 8707908142365311565886) (lf 110511187370117)) (node (lf 12282388627) (lf 1080969471201902632) (lf 12282388627) (lf 12282388627)) (node (lf 8781650092566125265038) (lf 1004403882979688484) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 131957302001868) (lf 828740400788733966) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 10268876947) (lf 1080963973643681827) (lf 10268876947) (lf 10268876947)) (node (lf 106115288719513) (lf 9371954895824997842998) (lf 106115288719513) (lf 106115288719513)) (node (lf 974871) (lf 1062965523690389572) (lf 974871) (lf 974871)) (node (lf 16712114419) (lf 96767761154096) (lf 16712114419) (lf 16712114419))) (node (node (lf 12550660251) (lf 6863008534118911098904) (lf 12550660251) (lf 12550660251)) (node (lf 12953575585) (lf 116561118134336) (lf 12953575585) (lf 12953575585)) (node (lf 1810525) (lf 8707655911099364409352) (lf 1810525) (lf 1810525)) (node (lf 17114816703) (lf 7010591500505180471332) (lf 17114816703) (lf 17114816703))) (node (node (lf 31339370061861) (lf 6863008537417445982238) (lf 31339370061861) (lf 31339370061861)) (node (lf 128107132035209) (lf 139654620758136) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547813) (lf 6789149493632830849036) (lf 16443547813) (lf 16443547813)) (node (lf 3326247) (lf 1098975073886765104) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1409359877) (lf 3408193) (lf 1044932977064640562) (lf 1409359877)) (node (lf 7315365937) (lf 105563719991326) (lf 7315365937) (lf 7315365937)) (node (lf 44535388872717) (lf 116007872462860) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642313) (lf 8707691942095406694412) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13758472331) (lf 3178869) (lf 13758472331) (lf 13758472331)) (node (lf 134152768077972) (lf 1144027563506122792) (lf 134152768077972) (lf 134152768077972)) (node (lf 7583965257) (lf 950360688256548912) (lf 7583965257) (lf 7583965257)) (node (lf 62129856946281) (lf 7674593213570546450452) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10268893331) (lf 12885450816) (lf 10268893331) (lf 10268893331)) (node (lf 1564735) (lf 109963645616186) (lf 1564735) (lf 1564735)) (node (lf 8120901717) (lf 6493893499862860808200) (lf 8120901717) (lf 8120901717)) (node (lf 17114783927) (lf 104464342564924) (lf 17114783927) (lf 17114783927))) (node (node (lf 10551960982613777367054) (lf 8855301930079440338968) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 112713432342661) (lf 9150539933640156676168) (lf 112713432342661) (lf 112713432342661)) (node (lf 12986944728738600517712) (lf 8707718961494147710984) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1144050660901912768) (lf 8781713118765142343716) (lf 1144050660901912768) (lf 1144050660901912768)))) (node (node (node (lf 13221798021) (lf 3424585) (lf 8707800052675719594040) (lf 13221798021)) (node (lf 1564839) (lf 131951999451166) (lf 1564839) (lf 1564839)) (node (lf 121510062301325) (lf 950363984509779982) (lf 121510062301325) (lf 121510062301325)) (node (lf 1117024664621465828) (lf 8707800028486463782924) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5435940877) (lf 3383707) (lf 5435940877) (lf 5435940877)) (node (lf 135802505339063) (lf 7527109351664846848054) (lf 135802505339063) (lf 135802505339063)) (node (lf 1080987069898670280) (lf 1062965522482430002) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507192074417) (lf 936830091722719252) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10330573028832560988168) (lf 16107724912) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115691372703) (lf 131953878499386) (lf 106115691372703) (lf 106115691372703)) (node (lf 14564270233) (lf 1044923083607834632) (lf 14564270233) (lf 14564270233)) (node (lf 16712114409) (lf 1044949473497514064) (lf 16712114409) (lf 16712114409))) (node (node (lf 1008911880453079192) (lf 112160387203096) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 15503794375) (lf 123158993305676) (lf 15503794375) (lf 15503794375)) (node (lf 1925349) (lf 6493920523659648335884) (lf 1925349) (lf 1925349)) (node (lf 3522833) (lf 1062940778772791334) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1122313) (lf 3424599) (lf 1062963868517138492) (lf 1122313)) (node (lf 925745) (lf 927843783054671912) (lf 925745) (lf 925745)) (node (lf 100949364644900102929465358) (lf 14966587452) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941613) (lf 1098966279539032078) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 1080971123556745246) (lf 12013707411) (lf 12013707411)) (node (lf 31339772715033) (lf 7527172402059630149686) (lf 31339772715033) (lf 31339772715033)) (node (lf 9003002018649834406084) (lf 129756532932668) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 111830139851395719213236274) (lf 1098968479770247204) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 7969822190145161576584) (lf 9371657641756916432920) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35738356260921) (lf 9150503900445091135552) (lf 35738356260921) (lf 35738356260921)) (node (lf 2056413) (lf 6789149491433807593480) (lf 2056413) (lf 2056413)) (node (lf 16846315707) (lf 8781397866791225835556) (lf 16846315707) (lf 16846315707))) (node (node (lf 127005875298439) (lf 819741997224230942) (lf 127005875298439) (lf 127005875298439)) (node (lf 99135754527523827993837576) (lf 139651802185806) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7315693605) (lf 1098966279404814348) (lf 7315693605) (lf 7315693605)) (node (lf 3490079) (lf 7010591507102250238000) (lf 3490079) (lf 3490079)))) (node (node (node (lf 900803497552822404) (lf 3178857) (lf 9003074061943710777406) (lf 900803497552822404)) (node (lf 102816619585683) (lf 918844280247222312) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750412365) (lf 1004407181514620964) (lf 53331750412365) (lf 53331750412365)) (node (lf 13503521126143666995278) (lf 882783596854083598) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10268876933) (lf 13087719478) (lf 10268876933) (lf 10268876933)) (node (lf 16711688377) (lf 136351656640566) (lf 16711688377) (lf 16711688377)) (node (lf 1777863) (lf 1099008065611399276) (lf 1777863) (lf 1777863)) (node (lf 16712114389) (lf 1044931881311469616) (lf 16712114389) (lf 16712114389))) (node (node (lf 10805797005) (lf 7822239225953552613400) (lf 10805797005) (lf 10805797005)) (node (lf 12953460897) (lf 123158187999296) (lf 12953460897) (lf 12953460897)) (node (lf 15101305045) (lf 828737102253850632) (lf 15101305045) (lf 15101305045)) (node (lf 140204578889967) (lf 855774093315112996) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 57728185999397) (lf 8855256897381701435422) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560226109437932765320) (lf 1004399483054063624) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274567) (lf 6567833600744187363340) (lf 7047274567) (lf 7047274567)) (node (lf 3195187) (lf 8707718983484380266544) (lf 3195187) (lf 3195187)))))))
set_option maxRecDepth 524288 in
private def p37364 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43ec14d518590e2460e4398824a30321a48bfc8bf117945f638b812d04ea0bd4167517b8b1e1c3c194876aa2f321a484e51778202063a8bac743070145ce081818ea2e3163c38783330ed545be10885d0a2db0d2409690a8a2d7076c16a51698a4e16828b3c76b117a22fc40e8368a2cb03fc07b801aa2c70ef420151618b220c8c0b4819a907b22ec41e515f8986146c26b915da19a427242cc4d7027a216445d87cca2b7066c27b876aa2b304840ad5157824a056a8aac275059d454e05680d4a2a321cc3ef513b90e221cc4594da986d236963eb8d9d917e20726bec1250e3e0b3a6b1c1212151348e298858709c1302e2c2839b09c1185e174852d027d185630b86150a2d229e30b88a683831e946a981c122751b2645985b190e61f4a1d9c5e70c7d07562f4863e838345446ce8c091afa16c46048d7d03aa36a436d87a51aa645446ce81c1046208b41198d231ac6369c15680470c0a09bc88381d683ab1e946a981d50ba6177c2ed8da51b461b2488841d583aa0ecc6d245b1861236421d9c7a51816354a0eac3b30b6207546d141c9838207220ead1511b3a30246be87a51aa60704118822d1a46358c02382ad03d207548a681c88b631b242d88268a2a31e946a9822f227744ec6b9514f81120852689c2ab0c0a344a8a2c0910ae91fb6327914a8b630dfc69e41d18382203440888b7111e1fb43f381d1039e16c400081c8a27b1f1444787e69a2707040f281d098131e946a98c091b4a302e1128d909813451460581711811302e18b914498133024605913d2296453c689483390ce20ca8a7c7a51aa6088c6c8513d8ca644f43d28d53038208b411982311ac6369c6918605008e1b3433885d30be2179c6d08da3005607a40e481d3229b21f43f1514b886e11242ba5149877e100a8a3c4350ae945163d28d531b22088c1128d131b4a450e0449104a28311142ba513f8782006a697c38309a20e5a1d9c5ef0f4a354c00e802b004e00946d08d2f1a260e1c26e83b2a27b35cc3d28d532277085c6c851398a62145a453c05b03c1220e4538882a26f1934337417b82f605e400d47a38f46001289ac179063144ce0e182a904dd1e9e3d38004a26317cc337512f8d4e18a2896c4470ce944ae32d85749143228445c8880a2530e1c1d9c44707650e661c185e109a20e62221c443086615d23d2c7a51ae644a40e680371a2608746c851298f4a35cc2f98da5043e36423fec8b70ff9449e09f87b58f6a1f52892c56f08a1448e37980f3114b1ec4452405780ae145a890c3870765447e02d8516a23b182431f511987060e6437988a39062223c451487d916e1fb23f8c6090e7e18fa3d4c7a90fe11ece2dd87b310f9443633686518c9e19442ba41df8ba2006c0ef85d100361c8409782d28f4b08b43d28d909003036c13647a58f4a36a42fb91191a2608a48868da48f5b1eb4400511b82e20c6288cc7a51b5243f62fb90fb806e07323d2cd6321fa361487d87a4a22f0e1c01f85f9075d44562f9910ea227172c337510b870e00fc2fc83b0a1f70aac87d51058ca608523d2c7a51ac5227e29984e48f4b441469790fd1b0a43e46d085e109a2442c6d1872b0f4a1bd23e3c1c303a11ec63d887c68f4b07cc30081c3113e1e943f681d0a21b1b34888510b8bda073401b8d91221a442c689510d8bda073401b910d2223194c337510f8ca619c2886cd911a261b24885c2291b49441601d91051b4a44262f981cca20f1fbc3ffc8b90ffd44168828d13030634f2882c2291b21115628182d2889f11542ae844ea20743440c951018a6243fe2c384e2905f229c41750fda1f2368487f801d007634bc14382951afa36a46c881c501b61b6c26880f321fa1f0287fd0f91b4207341498287052a174c6978d7d1b52364406d84d1038a1b6c379889f21fb1e943fe8273061243ee1178d9ca1f300fc2fc81cca1ef197404982148cef00dc0c946738ce616fc33b50f38f722e5645f87d6971743cc5c58b8f09022e525c5c499091a2e2a87ac2e705ba0ba44b0497985c20bac4bc50f3893e124c2438bb4a1e3010c30081d2a1df05bc876c0930ae943ae37285e90e0543a638490e78e6643961b688ad115e2082323c8991081191632385bd0c89438e2c984c70a5e145a870c1ef03c6355286fc593094e103423950dd82d6069285fc595217d436e7b6841d1ed143666558ca90a2d435e86b86b10d5e410a86bcfe50d563f9a86ac6550d35195e3b0875f0ba1101685581ad02eb05d400d41d58c0207521ffc40509fe0ffa32ac6570caa15d2869c53f02b943460b6816f0035433e29f815ea19b21ac865c8bb10b143262048426a18f105423c50c58b2e145c3b9857489e313dc278876aa18716541de840d094a11ca860c593095642fe1de8476a17b0ef42c984ab08e542ee206844aa173165c38f875d04921e0285bcd5d1ad607cc6ba50b58fae22fc3e550b385f642c62a0815ea15f16440b48757033a42b63b587df10e6231a0b0c65d0ae9055e0b0850302ad215641688b910a942ae0938173035918f62f4863ca15305dc0d350a78706126c24a8394a14b14b41718730a14706bc84d50a1864e426284fc6a50d42419284ec58b0a3615e42d0509b82d6069a84cc11b0335425e2bd8497084d42562c584a10a4e1692849c57b0b16125c848c5270b39022e043808b0ae9) (ReplayFast.packedGroup 6 0x472408c88f10211f1644787c48f4722dc3d146df913a1b7a2ddc8790b75217e43d85ba907321dc2dd455790ca155a27cc86109f120de42f84f88f93218c27c43bb90720eea3d5c837077504763e4811c800b1eac002528d8e12484e3ab8169242516762c5859ca517046c0cdc5910335167e2c5859ea34714c42c291a2a51305ac0d78121034d1dbe2c7876ea14b1c3485250a18b2242828f9c1bb23e5462e17d918a9a47131c691439980520e6286ec59921b9431e2ca90c687570e1c1d543b1870e0ec2375c4cb0dd5039626680e48b5f164c2d744e7898e139a270c4c709c1139626384e4882f0e2c20b43ad870e0eb21d7c387075d11ce2ca847287930e241e444758b2a11d2238c59508e111de2ca847688f3165423c47818b2e1e026a9c7a51aa542ce09290b2835716640d5509b8b32426a0d2c5990349069e2cc81a6835316640d448478a6e211a905c349241546360d8918ca3531c648d450ab8b3242aa943c01b22ca047c0ac5285873e113291ec49324794a0e0198078a50314f431d874ea4ff05ac93ec12d06a606b62cc81ac89c714cc2c384c7021e138a93dc3bf0a2d49e61c783daa4ef06642a9845ca4eb102421244e38dfe138a939c1152123149c2c5813f236e4242938c527224e4272937c40d08a1449e8938874a4db00b403c526b8bd21c0c2e3863e87bf18941ef52698b2a0ef428b526783ea3d52932c05f071a0ff21f5c3eb0a2d49862688cb8a377186c1fd48478b26160425885ae908321cc423483d876e43241ed883d10891f4e18081252375137e092815c87bf131c038852d05d6498427b84f3027e1f443e9889910e6210445983df0e6a0e3437684dea4c72264279884107c148ce29682eb00e2189491945a18b161682930c4c70a5a0bac312925f0e6613d445888b3113221cc42087d307be04e41c680e709c1497e29682eb00e2189492ec13f0d921cca92dc581094e112a92cc2f323ed495e2c881130335495624d86b49b3b36741b6525381ce4692928c4ed0fad493e40e836a907f22bc41f524da36e04e2919d233027d47b62c7875723d9492e39988a9117b22fc2c788bd0ed5492689d8732a48f1d5c2c7832f0e1e1daa8add15b248b13b427590aca48714943ab833122b54906170923f8e1a1cca91ec62500de0e3c1f1523b828220ea91cc0d30406034226ac4c309a948de3118d74a46b01bc06b51eb8b2247aa3ebc59106da207441088bf115e1f5c456819b246713dc39948958d6e22b44578894a463098c8055219853a48ac14f51fb86561c241738591022614b490c91fa8f5f001443387aea43f0d2c90f51698b2245a2917c113027948b6035813ea13316441999098a45700ec0e651ad877a46b2914c51302b135a632387d09ab3127c805482981ae1efe41487be8f771f3c3dd484b9b5a35640f48d68828322fc4254139828213b409c47d58faa163422f882910a5489e3e78820a347131c8d14c0b898e302a912c6250a5201bc1db848707c1488e43a9221904e0dba44bc899112d487e13a8d7ca43b20741b650b79f56082485b521b80be100a90cc8bf103a22a43e5836d0e66081c09f5217895a42fa6d4c5911b5135f61798d7c9b4b0c8c08983691b4a458290ac699218148063ae9200a4270cc4856c58f215947e629691f8a423478c39851678b1e459a907c24305954836085801aa41716640968177035948262898511059d481e2068574a40b15c42295203812a0342900c171232547fe34687a0a3fb02840c951fb8fae22f40cd85550ed5461e8c3829f0bee0a6a8fcc13d0d921cc2166c275045a0b2e1658515059942b6856819aa3ef040c092853502b547d62af8561063145b62cc916ca3e714ec8f751f182e2063a8f7c12505e647028f6c709064a459a8f5c19b23d336941b651e784ea0bcc14f51e5a1a206328f1d0cb115544062639100902b22ec40a51e189860e3c26951df805a028a403c8bf100d45ce2c39172a3bb45fc454485d917e217427c51db8e321c742e851d9a30a0db287fc4c721fd475e2aa9170a3ab1bb439848279052209a8e9c8c510a3226442851d180da04fa8e7c5110801473617e8156a15316641a890a8a387164c0d991c2a38f195c8e351cb866a0e028c6c16b23191676291849b0b3947262658574a38f0d1c18c828122dd4716045801aa38704b41a9909aa38304040ad51bf80da04ea8ccc599233146f6291849d0b3d466619c90a890e3207441288bf10e61f5c4389199033545a68b4811310ea066c3f0c8290fc146ee13a8717068e0b3a404c8af101146e609e91b790da1f3e45787cea36b1c5438885d0a367160c8d24da99b52066a8d8c81d104a22fc43987d710e2066c2a585a09b3b367445e51af8b3246ba851c59902420d3485151af869a42a26b1c599069a358a8d6c68b08e1463e8c787d6a3571d6c3ac85d0a353132c3ac86eaa307179c320489f898e227a3efc7df23060daa8d3c5970eba0d443c051a5898e138a8d1c39b09bd46862f3866ea33f3c4c1b28ef8a33b131c26f519b90e621c2041d0b50279020604080070105466627685a0a32f1a4434a85d0a32b1bdc37e85d0a32709d418c51918a82056a8adc58f22b5463e45f8868a31b166419f812d034d456e2d08869117e1f5c45e915aa31715048ab51898376160c0c748598a42130c42c51878326)) (q (ReplayFast.packedGroup 6 0xf4890531180da4c429efc5490b414f7628f852d138d4f6e2be84d68c1b0fcc1f385168c1718343058516a7b34f5c5f085250a5a14a44d553d78a36148428e89aa97c3272c2938be0a7ab211421553d38e1e4ef69de859ea7a3045409e53cf95e228e41998beaa79b2fdc1998a40a7970e3c26a513ba276167a9e4c54b0a9242b28fcc11523f14f1e1c78f2ca78b36bc68c80c71c9d4f0e1de84ad08054f0625085a2a77f0c9c08d88ad06d10e8e0b89384821b0e8c0868d22a77b22f443453bb8f9e21b484e53b98a7a18ec1fd53b7811a006a9dac0b708f10cfe19f82f1241609d412082caa767194c89851dd8e2e0be48ee82750e9e0a7c14e803b0bda0732916c2eb24594ec684e93afa5be21a29d6c4a908e94eae027926ca7530e2c2ba53a78bee1c0a9d2c06f01a94e8e1c6844ca74321d43df80d4a73f15e42cf539d8d1611c29cdd18f21394e6628a81aca72f01b430f86c8a72b083c0ec801aa7074e0c00d5393a13a0cb40b48869172a4a2a8eec5030a020cd48aa5099a14a47744548555172a42629c8c80b101245449c7c8c323ad456e0b483310eae456a9c6c06b05d642429c5c24305a54e260049382a70f09d49c2c75d06314e06035938105d622cc2d8813ea707162404f9102a7030bac3108734a6ff02540c9531f815a4c7c22f537d81a2066404a816303254dee05680d0a6f302b40cc53778b1215d298ac16926291fb62078589089a112c0bf87ec92f301ac4bc4835906a1faa9bac5f1075d4dce1e48516a537046c94d52bd815a4af23e4c7c911654ca69948198a6e30f1405a90dea6df1044229536d8fc222d29b5d19b0b414da6091807ca6cf02b472b536590c61cc29b1c75d0f014d869898192a6bf1444201535d877a11c2921c863107e490a9adc38f1e294d6638886eaa6af140428a8158a6ab00e41d653538a2a056a9a8c0a100354d3e2b88450a69b17d41d8534b815a06729a4c3b722bd4abe2bc851b091e0e3c9575347876217c42285345835a4d0e05780b300354d063958f18a67f029499ec4a9081a4aca99dc58921a2063a457c3b7115d42ee25490baa6730d2c3c0480f8f86203a99bc4ff0a26057299ac40d08f14cce2fc9120a6633cfc77581e91dad4cbe14d90eb05454cb628a815ea6572144437532989ea1172993c47f22bd4c96196816925154a1e0919286a64719ec990c46108be13d498fc55303314c761de84bca637193433853198a2211e20d3c357034d1f5608980ad0faa04f298bc6790ed14c561989256a62700e41d7458f8b1e045438787c9118e1da2988c113015a04ec987c7cf259d4c3604280a2a617160c0c85309895a4b0a983c4b7260b160c29b85aea60705ac0968353034d4c061db80ad259e20fc1f052ff907e0f6a14bc297031d4bf627a813ea5f715bc22952f9806601ea1d0c5310df60e848ce529b82d24a6a97bc04b00f54bd608988af815a22ba979c45f25e321443ee52ef89ee1cc2976c033005a113a975c44b00720ec2974c40f0ba14b9e38d82790dd54b962a88768a3770e348dd52e38aaa1daa970c08b01454b7e5ca917f23af475c84c52dd88261a0c23852db8e121da296cc3170ae947768b891dd21491b2695f86c9247d4b5e0bb81aca5ab00bc03d52d38b8e1c0a968c40d0d3211d2952c12925494b0604f92c0a59f1f6c42788aea59b4afc36490a4a56b0ccc95a9170a59700b4051800f00f54b2632f86b2a58f1d5c962c7090ed5494e376925288df19542378416a47f0b8c91f52c3877a11ca960c41108994afe08a82e3027d4af61db845ca57717bc3a752b98bde19ba95bc40f0ae922de09788b6a56b231c8a8819ea5671a3c23a50cda19a134a958d1810b414abe26a90cb10d6167a956c10f0e0547962c191e4a557049c00d52a98a4e1692953c50321b943c68788400a54b09dc07252a38bea0eba8f1d1e309a54a862068470a53f14e494ec5830b5d4a6e3ab832d21594a66204845ca52f154c22e52958b3e433426b5293824e0392948c4e7222e0a8a947c7af10bd49de60487a50539490e921872ea4e7196410a523d827e1f3c91e524389e60f6291ec86d0b4946f60cc91b1972a46b643485a4a2bf102422d511984ea0b2a878c5110e9d438601e83ae885f10bc2ba50b98e2e1d3a857c3bd07f525e616f9272917f00bc01984e0917704bc45cc0510a2d22de094801a915f163493b48ad8b1646c2438c58b10e122762f09118880b1664202489982d2490a448c51d2479223e2bc915e91130d1c85c4887866242ba43dc4ad235921e62c591bc90ef0b9c4bc487383da4382400c1c51001219e0fa90f0833b16440ce41cf8386073a2d2c58b0b4909c60e2827084df07141374273838a09ca136c1c504d9074e0e181d283af070c0eb439587060e521cbc383072d11762c6845c89af130c26b44d38986134a2d1c58b0b451dae2c7876a833316440cc419f8b22067a3b6c58f0ed91da62c787688ee3163c3b844638b1a118a230c58d08c1116e2c6845a88bf163422f47c990e61f2241cc8b910711e9e45c87a6905b22e441647c391721f0a3f2c8b90fc9219645c88888f7b22643de47f991321fe236fc8af0dbd20de457883690c722bc45645579176155a422c8bb1089204e45f88129037206c44848619036221a41ac81b10690eee43383ba8f6f219c3db411d911e) (q (ReplayFast.packedGroup 6 0x333ca518255194a330c17981bf18bd330e1ae850d0a1e330c16782690da6336ca4981ff051e31eaa6dc35d13c2536c66754ed994e087ca7254db863629a289ed13d01d9518e18d9462a9135224a6d54d9a9b20722a75d1950e9d53a62f690faa9cf165c2cc8c6118a2316c1ad81e5058a314a911d223213953968a18cf2987b0d74a644c398b261e6a610cc39187a0d9461b4c198db609ca608d4e51832308410b8c10a9cb5394639821d18f5539610c82231949522e2c985992915538ea4f815ca9c305a492b54df8bda5372a6ac5930b3206faa50d4a129a9524e28685970b2613f4a4954dd80620732a48c50d0b2e143c2cc9490a7ff4ffc0e454db994e331c1b28ccea9430d74a5054d98f6e1fa2a6bcc7f06be31daa6ac5670ab20642a69c50d0b2e164c27e879b0f3a5346369874ea99f1b5413454b5a96a30340fc8c86a96b07eca5a46138c260782a54d4b92951532e62881e303f6314ca5c8c669943532c6508bff03e23242600cc01299e31cc0fe8bfea99f080c0fb8bfa9803328463b81f9180153361fb807ca997532c0f581ed1801532e649820317f953262c985970f35531e2e481dd003553166398bff040232c2a61c60f03c1530628584fd0c1e1b1c1fe8642a97f286c1c78a14a97b02b461954a38b2e1664a5194bd292e5256a4a8a20a97b528c2cb859913f22b7455dc331157552eea5d8ca118e6079464854bba97631bc0fb8c92a97707ac0f18c76a973183ca5bc04f03c14976089925ca96b081c5fd54738a1a143ca3954b3a96632445ff81e718e552cea5981e303da2feaa59cbfd03f231baa58c37f18c131b633d837f18d9464e2b38565232552bea5794b118de07ec64d54b183de078c64354af98e632c40f48c90a95b1b2c65754ab90fa520a94dc70f253552a63268250a94f4534a415489a91232941af8ca0a9471664a5194a586560ca419289f6a947165c2cc94a3159a0c8c50254a38b2e16641908327142552862b385590326527e2c98599293b04040df549b98be315c1b28c5aa93315e48ad49e18b2e16644f085970b3252644f1833114f952662cb859906460c944fa549786660cbc503547b808651eaa4ac32d1629524e3a7879aa9230d6c11a82d0a91f165c2c9879ca8d716542cc946aa91b164c2cc8c61180e331ca45c14f037d52261b083631985521e35394858bfa18aaa41c04728f55206027801aa8ff16542cb859928fe28dc19789faa8ff16542cb8331065a2bb2560c5950b2e2cc41998ac0a8fb0cbc19889de93c3296c4f086b9865629aa326c6090b2a165c32686b90d3551ee30281d2a8f3021405c5477808e51d630081d2a8e70bc416954718916128454c546f8526064aa36c5670ab2064aa35c08528b551a6434939ea8cf017c9bd539f8a364e7aa32d18f033d518e2ca859913c202b452f546183a6517e315945d90c21fdaa2dc04b01715166a2c8cc9194207ec63b5459a8b232c40ff8c72a8b307dc1028c8680ff14f42a0807ea8af0a7426e829aa8ab17cc33a54538372062aa28c0ad091646c40ce544f876e120c22e544d816e482a343c687078611c2a25c585081a12a433583a5089551261da867908f1511e1f885eb00660ec2878c53d21e151160dd9306a6f712049bd54438a461692a20c4e909ea167c8c7819aa48714a430f9242a87f380c7b182271fe544ce36d9132a07b40fc7f186ad207950f608184e0a87750ec7bd8f5b03e23552a1dd43b03ca07f46b2543b9b0e079c7d954158a4a50542d2542b912e21baa0ad41510dd35766ae81fb03de081c6a24d5da85608040f48d5ca85750ac6a354399ee2088c7085437a86e3e1471582191fe150dea1b8e0b042e37b2a1bc223043a3daa80ec2a301be0a1270ad01d1c2a08a48115435888212f2a19c14900f13d967b294331f22087c7bf5433842e086c8274f659eca3ffc1128feaa86300c488452958a364a52a17c7bf10e950b67c18e2904323fba89dd13b0e6550ae0fa8f50a493149431092490b4150a600691daa84f125c25089baa84b05dc11881a8881706c420554238a4a1682a10c57b0b3d507e2bd84950b3d069605281110349507602f939aa837149c24e806d0b4a46dc95f54198076139aa0bc58723394ebe08d870d0a4a0ccc9e49253a75e16828fcc1710325468e43187cf24a5302e29891a318161bb407391f8838b070c0e282b0a82b225c3595413a7aa21aa2a6c7dd10a21f6c2c8854c9ad314b430f806d027e35a41f1454d815a0edc41b854d08b95046296813ca81f05c40c852538a5a494c852540d8aa2116aa05c38d07c5494e929813ca3f31c348fc5409a15650240d684050ae20f1423954098a2604ac2399407882a006aa02c47708ea144c2b881aca80714c4605512b8a62100a42fc03500721382205c16b0321065610a90f7225505d69f881ab035204ac0ba418b831615840ca40458a9a1024205885d10be01141dd54018a4e16829ffc8610fd54ff60b593fb8b12063a9fcc56f08954fde2fa85d0a7eb05dc0d4539b8a06144c200528ba7364a2a949c50307f905ce0b99292a7e70ce40d453f1824e426a9f7c16b031d11b623684bca7db11fc9f5c40908bd4aae09592aaa4230e3c90884d28107046c041928aa6230edc98853e9842a09249f3c75b0f014f96386870916054f7629293dca7c7044c0419256a7c3) (ReplayFast.packedGroup 6 0x286a5ffc6770ca6304436286cb0f22286c5ff8c018be244b25ffcc870a16165c2c9859909fa0fec6408bfb87a22a2c4f28a8715064ebc5244bf98cea060c2f782a2961b19dc60885950b262bb4354943514352bb62cb859914a627bc1998ab295af0cdc8a14a7d8ab227841be8c9a876715644f083b3297652cc178837d28c51b1e2f4873f0c850ece2ac89e1182219dc1d9833d2326450a1d9c9e10cee30442ac86c7230e300430782ff03c20ecc510c007001e028a363c55913c200b402794b900f20bf4a2c4677a92219dc10b8225196919de639821f19150ece30785e70766111ca6045598ab2095c1628a7a8ab3278416286770b2a165c6528c73044a32d42ac823f048a091c6488c37196e18140238a2117fe52cc0108a7d14e2074c33d84590fde29dc50d87e50d8e07242ed8cb0944327841628559048a30dc2ca85991442278c0568a709443278433b8559047e52eca458c9a93ff27fc53e455993c20b1433b8ad517f22b5c2b28567063230446398ca5044a32d42cc8aed17f6527c2ac8b0d28d652a461b9459144227fe4f18333148d156662582c50a161434287855909fa0a2c18091a5197627fc26890d9180f00e42f8912897f7278433b8aed0ace15645fd8289031d2fee28784fd23812fe64f0867718222fec6528c73044a2fe465a4bfb93c219dc6088bfb18f6087c5fc8c8a97f7278433b8c11042e52445fcd143068e464a5bac493169d2c3628784fd29c6057a576c5930b3206fc64d4ad78b2e16641ad94a315ab31fc6678217194d286e6498c848d0b1a2434285d093f71164568467793c227ec14382930cee07342df85c30be6286ca458ac198ae317c10f8c6a9437143c2b380e514360224a364a1b8ace1594285850f0036085418c8cc3048a017233bc55913f60a4c2b3867693ff165c2c9859916f22dc450d8ad3275e2dd24fdc9ff13f607324ffc5f70bda524a4fdc037007651b24f0c22f13f627fc4f0823118822b0456a86cf19d6030ca464ac193c227ec6638ccf19e6303411294e5187231fa4fdc2c513fe27842cc8ac1046208b46208c9913f602b44f14ac1858a27fc4f08595158229c256ac9ff291d2b0611689fb193127fe4f094b093f707cc0f281f119de31fca6f8c0693c30b142cb89fb171208b44fd89e10b320b1450f49e193f60c7c162850d0b26143c2ac84fd066227fc8c982d305aa2c3416b89e105ea0bcc143828905162c444c491a50e12044c585857924e2492402f8bfb161d27fe19985950b262b4456a8233046227fc56b80ad09161b5c62149ff866616546238ad093f70c7c4ff8aed045a51cc4fd833117f22b024fdc31f045a51cc13385950b3208cc4fd4aed93fe08b418f947315da2fe42ca859728fe2cc2576c31f28e6165c2cc8c5093ff0c7c2cb8599232608b44ff8aed18a333245024aed95da2fe6118837f29792bb64ff831f045a464c2ca859719922bb24ffc31f045a08c4119919304ce16544ff833306f60dfca5e8a4d18b6314c0f881e503e62fe462894df18cd27fe2ca859913f727fc66489fa93ff16646648c6d13fd33261bd837f18b60aac6294c478cf602b46234c778b2a164ca1a4a218b2a165c2cc8a21015a2dba611c0ad161130366118c0d199d30f61468318981b08a4679456398be31ac1128c50858b30342b1949b058a0d7461e94d3052231da2b1c2c5181a0d742b19489061e33222b1cc0d06ba164c287859909fa06fca4f815d294200b460682c506ba09a461e827d0d9a1b0c36986d729a6158c285850d0ab20224116821101461864225838727ed326e62b8c5f042e3142433c1c310cd30361ae85930b3230340df8301299131be8a681c8987b159c2b28bfc9873159c2b2828717f930361628c390ace15942ac818f05122ff6117831897f71b4c5fe8c6f190e07d45fd4bfd987a2ff40f48c0c987b079c1008c9a987330f41808c39058a330c144835d0b2616640df8c76a95f013c03c5463a996315a8c3d4b52989330e2b38565047e0c62649ccaf042e335a61ccc3d18720c041ae85670b2616642ac8749295e0a4c0df818e98730bd41808c3898c322b41b64c398b2e164c2cc89f315722ab44b98a5709c6149c553857924a5308610a85cd00350b162cc859706ba31841ad82c505ea30e2162c35d18c252841628c931986461c8a182452926308414794632923338c652821b18f5461e649949b2942060c2b38559230d33262b38559293e461a661d4a129d2324c1ae85970b261e6ca4d94a10e7e32860c182a2992708bc6304c778ace15640c742c586ba318428684fd058a526ca488235192631dc147874f1879324e630835d058a526ca48831f294253a4a7342c58b32165c1ae8c6106b652846498ca1058a330ca74949f0535330ea2c8037039a17dca494ca18b32165c1ae8c6106b6143428782d129763284a6f828f2925324e1ae8c61292208d4134835d0da6534c1478c7798ee324c64381e51935324e0f981ff18dd31de6498cc903d231da630c35d0a1a143ca6d8cc329de522463094a329ab08b41694c61a91252841ae850f09fa331c63094d5293e09a40ae86d3005a524c67781ff29ae53de2fb81cca9df330ca5094ef29cb53dca7254f9806e4422a7bc22518fe53d6044821529e700dca78c5bf039953be1ae85970b26528c17a879a9987536c1ae85930b32)))) (q (q (ReplayFast.packedGroup 6 0xb4986550585ee54145c15507806e028aa82d50517d946660b59199213554168c68afb13aa15ec24b8979156146660d4808523310bde17b8b82a63b100498e83fea39b06e408091ccaa070b4ca80c04f00f920a643a8497105153fe08094fea19b123c1c790cd0b3d53fe29a945522e64b3486854fd8d3253ee3c0856f27cf11d423c83bd09814c6e98d93e70cd943b62cb875d21d952ce0368a84a3ef47dc8d2529185c648ba8fbc53125210bde5f68a3f29662754a7d81b905ee47dc5f28bed083247bc29f8ba90ff2123c1c784c11e7153ee2bd8afb0a4a16849d7886917ea2e549928b3f067606e408082fd26a60e041199362a9672fb4849886d0f9e5296089918f15614ad629a92b4a6fb0254928c25701ad458e08980e7026e4df2874ca7d0ed52b368db9400942748fc4ee4a0584ba0db241cc11324251fe69aa94b307591c2e193832315991c1ea528a051425198629b84ab22c5178e19588bd09da43a2106c16906464944a73420b94d21264089852d00d618849c0918f24ba1f2c3e884f30e161c1c5ca81410ff2225c97a820b041a1adc35a81c30bc6198434089111072222aa71c409015a0664978845c912b225439954d3a9a63bd2a5ed4bd1e21461e5ca917f29c545c6193811305d2461c85288a9116a2e544139170a9df044c174880b100e16c48a8881d0c2e45c60cf80c106d9020e08a813d01061f2c2aa917f22e1369618d8da4a9cf05a419191eaa9cb3c042d6900ca103422c76484d12101532ea658f18917b1c24195836d23d620742aa88bca7ab0db48f5881f0a96154c9ea54e38656536e962855524ad535e1928d9d2109535677b85ad1fdd534e2d68fe2a16b0c8c08994e1216a185aa65c5ad207d532606987b9298b2e548bf819d0aaa4b12a60c347223133ce2c1852f19e542f629682e90e65210633290bd2182101c33c842b10821aca92ec52d24b952f62d690288fbf05a4191831b0fbd52ee24c809d0cca10b435b88419082226aa5cd1e50112006aa5ac70d0e122b72a59c10b031552c61c484c90a2d1ace33286b2a3c7147c8f154ad98a214d495192b4a50f140c94354a9845e5352a50c27b2921527e27d850902b1525e70884d11b7d524e2df85c50c85524608f80e49ecf3fb47b382252011523e27d850902b54d4e2809352a91b048c02e548b8abe15cc0c654899fda3fdc2688ea6a8ff3aec82484d120a148a627f9228a8db0f0402e4a0586462812a31c40307fa17ac8905459809600b403e5455820231442c38535256a17d41d7885f031550f61a791ff26c550d60b682850b9e4342a19c5af096e1e62a09c4c30afa155aa03c6f10dde09cc3d685baa7ef1a3c9ae53e98e1219ec3b791d327d5478e8f18734a7730a8c14d86e505094e1e46a801aa697238400d52cd824601d40ac52bf82e245da95ac10321fd4a562c3817124b7043c0c752498d1e42fa91fd091130d48b629b84ab0b5d480610780a2a353160c8d451c189fe16ba8d4c52f021e46921b3c25b06360d9a8cfc57d2795466609580dd0035435e310861f12cd28161908325140940f686b903ca32702349f4518f8a5a48b28c3c52d25991b2629686c8a2d3046c95a51598652525a3f8c5e90fe145360179432a27315e494a512d8ca651525f0d3dd17c144a61a59386a1b314b491f46df8a5a4afa262c4c50dbd1eae1c287aa87770e141dd4ceb8b2e33aa576c5f515d9429e2c492c0a1230d2c90041a7825a069a43dc59710f506d609081b4961b14bc58650858eae0c949624fd584fa46a263fc67b281a1db240bc30b102e20548a888c118fd1f7e3ef819c8b3b11dc23a83c5280d126e2ce849b10de225c35b41b5836a4662237c4c72271023e2ba808f08dd3e760d791589ebf0a8c14d86e50e0536b61c3858719e7043c2704ceb89920e242a087130a2d33968cf835f06c23bd2669d02d1c2e108c8134cc98a2a1d3a663c9330cca24fa661c533282d32de0b8833b270932c6080918a98a3161c6284ca7870e0e2c92d4c438a5e15fc8ce484b9886212c0fa82011ebd32661c38c5099271d8c2ba4c918202062a647d08320161a8c8424c8b801a321e2e181cc990b15cc0c74c439b5a3f540f38f9c90e7357462188731eb607e46b24c81870e0e2429f840098ff05a4639c33118db1dac0cdc4f7033531ae035909086230c442ba4c678b2e13241c48bff8e3e2ffa62dc3312695314e2a3845e98a314d4a1e4c478af611fc2049413273d310e6ae8d751ed6079c7d54c41870e0e249dc4c398a6630de2c384e0981b14cc2704c018a8213241c4871717ff049428b4bfb85d250425fcc4ad215d2c362bf84e095db13741d84ad5a31e067253ec5490aaa45a2338c3b1089519366508380876727842ac8c110cee2b5c56a914323260ecc326867115da19cc6398677182216542c984190882111c50d8cab0bca00ac0e487e91066429c1ca8485152d19c64f08559076619dc608914315ae464c53e83810c9a194c28585970b26166427e86c50d961e44a568cb117f2111c1fd8bfb19551936608867715ae2b543298bff042e193436286cb0f22286c6008cdb0a16165c2c9859909fa0fec5fd8cd28c9b19dc3298c110b2a165c5768b0d19ca193434d867119b52ffe608867715ae2b5432985950b2e2ffc5768b0d191e193434d8c870ce316f435886710882) (q (ReplayFast.packedGroup 6 0x25ae037896a8fab4e043c687d4a3ef187c1c791cb84be52ea3ead1f727021f54a958583037a10644ee91cb245a270c24c80ad27d20cc44ca817129a747c40c880352401472e8fb93810faa2734a95869d037a106439289b10c3e0e3c3fc86451e751f568e581132a56160c0de878d06ea0deca698537245a16bc23d9533251a1f5417582e314d2295c0b891f104ea0b2c0c8803501f654c23eac113251a1c2429687d4aa672ae431082eb00d63c5c1fb8d34a9a71a7420c87250ff21914a6987092a665564544862105d63c5aa99caa705d655aa8e5c1130a5a54ac2c181bd0f1a472c16b957f0a6e48b42d7847b2ada1c2494687d5aa662a7453484090cf647c407387d4aadb2ae4131862100d655b477f557f85ae1a7420c8725010219143fc94d30e1255acaac8a8904c601ac699556b954e547c310925ca9a72facaac8bb0a3971e34a958583037a472c29b922d0b5e11ec1c0831f2afe0bac55c956b1539472e3c6952b037a10643fc838123962a2424c826305d6534aabfc31f037a55fc19b8113251a55ac5975333807e4ccaabfc31f02262f7c05694d31ca2067cabf824f0fb63c6c43186a721b1472e08991cb071e3c54171957f251a0cdc19e8acaaaff0cf458151cb8a5a2fac38493972ac2472c57855598c3e0e3c79d552baab2044ca9582530b0606f43ca8be5156201ac8c787d10c8e1ef44488ba90a6e48b42d78bd708f6454aa95d52b2ab31e544ea552baab2044c3c6952b0f2a2ac48c787cf05e24e3c57d55618226484c59b55598a5a160c0de957f0eca55848e591f10702039c18f87952ab22beaab0c7952ac155fe3c6952b8f2a2fd29c0d38113a1492e38487570662492a9c0d38106ba065c3d58aad0c4201ac364952aaafb16fc2e2863eaaf7199435b5579806a546aabbd39106660abaabac73111522e548bf92e324ad54ce310806b24b9549e1fb8644a7030d740cb87ab13a21a7420c86732a4e553a80ed01d053947de9c086ed235247daa8ac5bf0b821d8a8fbd1f706ba065c3d593810dda10644e8852d021e54548808af5272e2e929b0c039032547dea9991f6973b161c2739101173a4d82ab6c3f71a6547de20c93810dda161c08791f6a70355b49c055738b7a1c8aab8d06d2036085c7d0556f8a5e46cc9518b0caadb106408781bd0a5e164c2c384c70316063c42f857325c155ae05693e8aad30fb445f83aeaacf06042ba55658cca097c04e8e0caac7097ca72556197ea275441c8b3eaabf40b47f382171ef94e061ae81970f562744296811327022ab284cc9d117e2426457a41df84fe077aa99c2f113a22ceca998af4885310a42a3842caabb5574198832d15ed557659e833315894db6852936d2649553e332825f1e320dfc7f34a4faa9e0bac1718a4eaab7046c157555985c6020aaabc38106761e5aaaac69d0ce5554e1e08400aaa320cc3f481c8859b0cd416691caaa9f25ac170897eaa9b140428182ceaa971b8c3b15549815a1172aa3c04b00f155162df85cb0e05550e74b81371a815506952871f116e006c0ec82d2aa7f16fc7af553d805a546aa9dc11326f154e627e8574aa1b165c87b80890aea1d6c10a4b9d8bde17c427348998a3e14a45ce47ab8f56039c17b88992a1a54e43c593af13b9508623f9420aa73046c84982e3236e5042a86c9d105ee1eac44c80e70a5a0b8c3c5950d17e154a69928b3aaa1b0ccc04148998f560bdca94950d130e0bdc3d595292a1a2264178833501f6042c13a82cb272b234c9ca4899aa1a1e2c2bd8898aa1b1494073909310da1f3c91782eb2a1a295c29280e7212621b43e7922f05d60b5c19a80fb021609d4165953191d24e52a86c1130a4a039c849886d0f9e48bc175950d251a29a2a94c9d105ee1eaca9480fb02162bd41788275066a0b2c49e9394aa570bc457a47ab8f5628eca9587ab05ee27443c582e30a5a046c3868bf106664e449c782b310c61f3c86c9531027d54de8fa91f0aa6b17bc381538f8fb64e3aa99c32d05c614b408d870d264a1f6c43187cf1012436409f82b32a6307d4556552f878a11e2a95c7ab2a5628eaa96c5870ae954ae3d5952b13a120e6384883894c72c643128a62a3c718942be838f23c554ae3d582f715ea1064a8a95298f162cec089928d17e1549e1758aacaa4b02341285523816a006a9edc5c1050949462c384e68f57494417b952312ba04542bd8497271a27ca1c9c4c327b6134c42e80db0726012430380ed0f861eaaa91d5230a4a15ec3c5925313b9548e292857b2126494c43687cf02361e2ca85552197624c5458f551f80da2e82a8ec06d15c9545e1989516a49312b49245251a4a20bdaa86d09310da1f3c3c5950c88ab140422a551b8112028a952c16d254954261c78ae4a4a34944a8455178e124b1487487571329494617892512a2d546619892c6aa2f0cf41338380a4a3125c928551585e20cd4a8852518f1654544ae857b0a4a168443a87bf013a27cc0359250aa2b54542bd8419067a0bc4a888899932a22644ee5515822615ec29285a110da1f3c178841906ee54348ad95112a27463c534551182e209d48fa829b0326541e0449506aa1f463c54e550d8226542e8c78ab8a3ab0b5c8ea55098af614942d0886d0f9e261c50181132a0b463c52b53f7895a4fda17bc2f72a0a2e0c0808419035e048486e91cd28a6) (ReplayFast.packedGroup 6 0x82c42489d504ca10644d8861f041a0d844ca48c38b62212630b820b10920b9c4b94849841621243c489dc9093185c105832b118621244e180ad237d2126195868f109226c48f690c09093273419584af0afa124c1c7884923db02948dfd4c5237720748cfc25b06d92126347832b08ea101c04e825b084e0db44138848a2e30c6c8f648c38416185c2c184192352043c37688c3132a05c41b0810d2402064a461c709210a484c46184ed26c943968728730a1db43b484cc65d082d3a36193811b27a933a624090c89973195c2ba4b8b90c64bba569c0c107b52b3e12d836a8d9302b406946178416268a216c48108b90f7e249840925790d860b895a084171b243c4841904161264569420b885a1b241b087890796082c18390910c2e2bea1b0c6c9085a0ba41058171060e044c20c95a121220d84132957515e20f7c572436184161b24848842d0f121d740b885830b2610641a7836107461e04135870515f60ba4089832721310d863ae86590d32083c11984bb1716105c2ba8cad19d20d8466a485b8a5e46ca42ccce71972087c67f483d8a6e0ef425583fc8c2f185c8b846c9907a10b4174811323ee10b41058e8d159e216230bc2e9022614b42c8870d064e564caba94ef0fb60acc15790a1033e011c36d854f02ca02b406082730c2e1b2440187cb0c020eec42e485985d2044c29b8171060e160c20c8725013a096caba88590dda2c0c13a885b01ce03ec0858bfb0fa21f3c3de882106da0c7c5fa8319096e083c2b7913f27ee518ca338bde90b705c40c9827510b600dc150485982e2044c2c18bf517d62c0c25b857d10b209d41a383190ebe039c13a81710326216c0168039006e0ffc15086370e0544fe1c4913e9d1b10b4174811323ee2ec4249806d0c2e1f443de809d04b6035a216c42d0f122e0c24c841915a719cc33282692ac51f3606987bf109110b641e842c8f933a342d68e5c8b631c943cc442d885a0bac53d442d885a082c5698b77098614dc089852d0b2216c4a5a8b8917062b6c25b938f10c61f3c8cf88368b6314dc2c18b770afa10645c485b1096e2e0a2d8c7090986044c29685910b621bb43e480e728221f2c3e687b510ba432c45a83b509aa46ec39947c984ea05c40c99507054116c6261852d0b621cc41da87c8a33f0ed4399813f0c36486a569c42d04162b3e0b88583021e064c086885b8832546a216c20b02e21064ad0885b212210b48cf82e315a6210c567519f885a082c42d9091083205c4ad08b5502260f7c296939715a5216e216883d8e4a1a743cc442d885a0bac536820b02e2160c20c95a1085a0b5c17582e310b6039c0c98095026e29cc2be852d071e2b6c2498275107a0a6c5b681c725962e0c2578d5290b7044c2968b5514e615f49e5885b0f6a46fa216c20b083205c4ad081130a5a10b40738b5528221f34865919e885b10640b895a1022614b42c18193012a4d545aa8b8316ee0e3c249806d0afa04fc41e87cd0fa22db442287bd095e10b406b821f20a5568608795a0a33f467c5bb55a18b06064cab7c52f10be55ba932c2e9022647de12d88bc9ad317c42f383fa8b6314b439888ab1166432c2d884d324ca04fa1efc49907bd210e2be91f687bf0e3c6b4420b87be0ba442187652b0a1e2459f8265041555d617481132ae9536e1c78b36a1e709945d4484387be0ba4089852d2b0a2d1c384832b117a536c87988a90f96210c37687330c2e50448d4861b00be2cdc2be84d1018e01b406690c9163e198459755758e1a0c9ca71d59326db20841b651cb8e3e0d543c050f385d214b4384832b2ae91cbe34786d887bf044c5898169251a2e241ef8b770afa1e245c1872f16da102405681990fb22106422842b89320274332842a8e5f2c4c089928d17120f7c0b48b770e5e2d543c48b830afa2102871c0a50cf24302420c499013a097c42080a5033243cc069472f8afa0e3c3c48b830c3e472a1efc113251a2e240b489210a5a160c26391a919e614bc08786ed071a4db456d871f07be04343c4959b17062db424c8409015a538c0cc83b509e61f643ed87dd21c6211443188510f7a04bc397845f0c361a7c353842901aa025402f91e50b5a100a1efc52f16aa0f7c53d559f813a035a931c0a501a5497692e92630fa1567612f80d6ab371c7c2c1859324d20ef4255812f116e434420a85750eea11c2041c08313a1001600287c501d9566638682dd0e61565e310820cab2b1024a09559385d2218c3e7880921b242945fd8617055e0acc36d80db2b25563604e866509324f52ab5c3232ad556161748da48107560417481132b0a564457a870d2b1a0c1c041834f074609ac84cd4ef055d020e57a870d05d2044c2968bf12132536cabb9391010622a43e586db01b60acc86c86172b2709cc8838866ab230c9c57a558f821e55faac2d5812b1a0c1cac2958aab1b56041749586ab172cec8488bf0aab3157caac5589854617bc7af55879b4a2ceaac2d1fb1559560e2b88192ab031f545bf557f8e0243fa8ffd1ff0f011ebe3d787f4aadb0f1c30c54db972a45fca6d556b864e2b12642c55f190955662b98192aa6715a423c552b8c2a0782a7fc5c30b9218faa5dcf9b208607947e94c938b9e17341c58c92a70311e436084728fab1f5420c82fd02024e029f4c12505a54e060dc81572a7a514a916c10d29fd))) (q (ReplayFast.packedGroup 6 0x4fea97fc75d19894bbe2c084b50b5d455e1799156a597160c95f52bd82d2316a94cc3552a81490e21d818aa443039c90dc58323e1484e0458416a42311f49a451eda32e472a8f3d19726c5478e292832b0e12044c8c38a7d10d23a3485651c1873631428dfc5050ae946ee1a783a2a367160425391c1254146a625385ae92071274a21480ba5fe21b2157c70d02360aba1c9c39306d22bc445692b50226261a157c2af1016466c8a891a891670da44108903115922a6acc88a911662e548cd91a9a1423a362a585a09087210c3d04cc58d1a472a5c5c0ad0a521c34193811b0a9a067a45ad22111692cce27692ee963311ac28b4abb8d32472a45fc35d117d2aa634c84ba9543044c0cc49058e3e0d74392943c920713b45c548bf863e47fa427c70d064e564a3ebc31f06d91f5623f92988a3f1aec9b143d9864e22fa1c9c52505ba4efa041c6d307fd001604183d9000a06ec20c94550a76040c0dd841918a2160c2d791b30bea55a40ac812302ae0e1c08690d1052d00163ea800516ee046604183d90a76160c0dd85af0832040408c8c512366515408683ed02ae0a5c0b780a30315046604183d923e600143eb87d501060f640dd853b0b0616bc00291f3257e0e4c28f808307b247cc002826502311f5e16e8af08a3f2f940cb87890dae0d6c57883271df20984554929b14c10e4e04183d923e6001457882dd07b2020c0dd930701060f640dd8583257e00141c9411997422bc4294861f0e1a04621c9caa7166e1f5c5f2400581060f6429d8583037616bc09987d50e4a147c1c991f3257e213c3cc94b5095e2e244558aa1120a2c14584890300092a862c881690eae1dac460941308122db2455c33315750e4e45583d9010647cc0dd8583257e040429d839305ae056c08882dd0e12484c56543939156147c1ec808323e61f540cb81bb0b064afc1ad81010a7616bc392879902661b4436b86c10d962a8408d832b0e120e4c94d8e951e623cd479995771222243c2fe864b01b6501a550c32b1df2098452b48ab8a3e0f6404191f30376160c95f87d5032e0d6c29d85af0e4a1e6438586d71df222561308ab8909f020c1ec81bb0b06147c29d87d50e4a50ca3ebc2652b2d191e19591e68a3f0f6404187890a3e14ec2c181bb0b5e11ec3ea87d70c8e2e0c56d884f14f510b6204842c8faf020c1ec87d705ce47cc420c2dd14ad1f5e1ec87890afa191c3eb8841112a099410694e70c42046c52b4895a3da2bea420cacb167e0c9c08d826506da47ac420881e8faf020c1ec87358b0606ec95f464787b247cc04143d9ab02438c323958111560f6404188951d1a56045d286ed256a22643b2958b155a05a419182610c4a1f5a323c3d92b02020c32382dd237e2bd2323ce8d2b021cd43234a63869e490a39ac34f2375191e95e8af487b32254ac086470e1a0b7419383d917490e4e19382dd0e1a147c2be92110725191e57a864721c65602323d2bd0106049444a84190c8e4b2c90d8aa08c8f2254ac0808304c2439458c8a63092614a48f1806f0e6a191c5994895a35256041738cc5112946a66629581235222ae57a825b0236539c59d439382361c342c8851f0afa1cc445488ab172a201c8658393033d46a68d48cc51d1a56041a78a5123770c9c92188072375490e08d870d055e09ac1d151a9998a560413091a92ad60db440e8b952a522bd28d4ccc52b025644746834f0eba05c4ac0826106da2074403831904d646a49b187052ab62bd28d4c41924861a3434c823323514d86abf91da998b56048718cc4a35312f47fd4cc5955a560495e8e8d0106098429f812516760c8c8d480ad05e61c7c1aa8cc524d22f42872d0e509da539a965caad2b024af428f82611676439619190e4a57b3a3490f8082a487120424c923f8d1a1a645e6521b85e6040c42643d98a520f6290acc51295a161c0819360a3ef0d1ca8851ed8236096ca7350e5a9ce13dc87251e78e1222f427690e4a37f1bb4873c10123cd438e1738aac9d1b1c943ea879a91871c8493d48bf823602b40cf48b185ce225616e8a50909f199438682630c420b8444a439385660abc05683928837040420d8c50909b161c29a94ad109322fc0ae464791623144323940a90871e6c360846f8e3e0d2c9b1441b8b2e049438f82f308de0f9486943ab8be20eaa1efc10306c30494179815c81071f541b0808287b3096c8724119864e439a04dc41b0d6d0266294857d071e134c39583d8800b15f428f84c3090210242c883b7071e0f7c426884f108a432c41b84272796045c08c809b013200123e6c25f0d6d185e384917f298a438c3b743618416185c42489d504ca230c1b089cd0afa210c4e18409015a126404e87cd0855210e74682dd130e210c4d884ab0d32472c2b7935c9d1b099424c91bf132a1d7434c91cb130e02743328e8ca37f099410691a90c3e029490a89b086c3230c30b820b109227541328361138602b48df82dd247e1f7c4ca51bf938602b426389d504ca160c2c98419235226540b8875d21db43b42ba51a982d20c8c8f4819c86c314bc26388c3041621244ea84990c2e234c1b082dd130e48fc8d48cf3132a46fc086959aa37f0c8c1c686ed13aa09944d8924310420c6c1b543618a5e131c4618617041621244ea826511a60d84086959b130e0c9c08d958c9083154c42043618c2e) (q (ReplayFast.packedGroup 6 0x26b4a058199014a11e41da93baa81713d49ddd3bb12dd501e03783e0a7f71034252935ca7ab14942d2886d0f9e06e49ea899102264f8e8c78a64a7ab14942d289d502d221b43e78869172a044c8c78199015a2a629e3c06d01a94efe2ca868723914eee037862507c1298e2b78451096615cc2b78a6303254e76995845ea71f122c2bd859f10d22e540a093649973512c65c536b895210343438595077a4b748e4866b073a42ea8e4c5d10cae47229b2c409015a4ca29adc0a525654d262c49348a6ab162423d848b093a2f7c5d8840d26930e6ca01818308994d1e245849d15d64c1c57253398f9e543a996c40d09524e72993c5110a0e14042c4859702fe15d4207843523b618dc1fd5307881a21ea965c10f23f1135e2c484d309ae0e3407392a3ab06113292cc63107fd495617582e31495492e4df8bbb1526044c1759270a4830d740cb87ab178109fe13f80e4a44315bc8e54da39b463e5c0f38fcc861b0c3446051fb83b252320c6c571031947162848123238946961e18516a30f0bcc0808156a2d7140499650e3841e006a860c62124813a3608f80f902b120561a3916a861b20541864da98be244826bec0211717177c0e44b218e3e4ce2531c453007a2bb2509c81b0fed1ae619186b8934f187c92a490589c24a8c8d248fd876e510c4348141264d23ee0028a8c91a34dac412420d81f20832467c11b064e067a45fc7e503911c2e195870a91670c8c1958b20914300144d3489583da51ea429c35f06c63bda427cce51e3d1eb61db847d07b51d562cd80048ea701540f046178be217bc8ce45e390a61f840cc45bb8be219ba1e7c5c50cdd0e4e080945286d315c40c843678ba21be497341198d8a186208bcb1f29b62c9a022c11706d2046408b804506ce295c94d8a692596011408b8a57271e4a6c427897286cf046408b8045065609841b688bd0bc6207408d8625298a2b9430b80ad15d509b652b93af155908360bc94a0822f045c17382e912e647cc08c4117841a011419587090eca0d74392836d29ae22f432385e3103a20942768113022e175c8bf94c523364b143b785490eaa1d4c2d0826d23e61e6a136c5fd0cf2029415289d112e6265446788d10c42189413a85bb13aa26c43d684b7218209b478584591385083608c820d05ce0ba48f98972841b04648f98119008a083494684ed02260f3c9258973260e18944d8420d82320114106852d23f6461c53487cb244248ba106c25512e50466022876506ba1c943cd4045823205a41b3804516060b7444a8840808b0d9c1b4839306ce04640b48045041a210452b86210f122bea3ebd34708990d9e02291f328c60464022836723e656144ee436782320c8c1b38119008a0e4c10694e702261e243eb4393808a1e241e74119808a0e4c16e811921ea4b2c5654841864e046c8f547d793aa18844b943cf84ba09545584393808a04641e78b03168e4b2c1c989dc879f0f3c965853b0b362b2c2c180050b5e2c9c23d84b1094e2c7c5c58b2e879f0f3c3eb834f1e26486c14483a28faf166c18f8327130e1e2490d80050a5a2bec0738ae907460974917884705120a343e88ae51e223b3c24f88970c3e089435b43cf959626541c9c25b2ae90466022859b054a04644a48b4704ea160c8f9921b000a05c450980fb02162f1c0c88113108e027c5d888b7003607641a38ab905aa1c1492f4119a3e642441ae899504161e245938847167e2c7c30f89950e4a29a43228071010234fa022c04517e20e4c57a82dd064e046c08c8169063636a208ccb3b15ea0c9c16e8119177e4f2c4e894ef14c50e4e02290e3008a2fc44828b3b0646561c4e8836785e64f52022c7250fae4d94022836706d30b9c420436786360c8c0b4852506d222cc43886ed0af20e4a022c04506ba1c941b382d705ba2b2c08093be86cf1c9402283cf06ba0d9c2928acb023622b4a09836c879f0d741938acb06cf50f408093cb26ae54f40c54045a1ea011419183cf172a20741b346ef8de6228431543cf864605a485094e1130d011602290f506ba1c941e7834f060a3c4a1e7c52515962654386811b2b261f6c4368e8d24ad011687a852506ba1c942c8832711fa23ec47f8987159650f494a81130a0214443828af124e2130c2bc909d0422017c434886b10da476c42e884510c61f3c2e990bd0e6248bc30d85ff079e1bbc26880e715ca47c40c584030b12025423d8ae9008a109a3ebc35d0e4a1f5c45f879a86170d548ff8d7d0ea209ac18548bf820222fc173935b06460d7439291570a7e49641aa91ff154e2a24a45934926aa4f1c549535ba43e29a245fc2f30e4a501c179921f24b204048f7853f27aa2c7c59b871f117e522c9a48b2726aa4d6a3ebc525277609d448289dd05d24a545f5909d157221b443a87cf104e48bc07391f123ea09543eb53bba7762774ac28b46a7774feca05946301ce14949dd816906464f8ca1953bb932a2cdc9dd922ea817502ca31c2e705d225caa05d3fb28160c8c0b48da5286727342bc887106cd502e9fd871f0e4a2cdc84e8875104e502ca09c25514d1502e1b68c85117d4fee08793faa80f0c8c9ea53fb86ba1c942c3818f0ae647fa9eac3551e254f2e2c492bea77f4d4ca1e510784e6441c0e95397893a035a8ffc71f06aa47fa92dc58724b54d961ae879a909f044c42753498ae6) (ReplayFast.packedGroup 6 0x1c943d5c59b0f411b2618d8ace8c3b122c364426d8b36026c292872504da1c1427b870d27ca2b6c9a385a510d22e548b0943d159509b60cb859b013606fc08085250c3a09b49258acb227205a41918887033a2c0c5ca9347235909b656d8b1304da4c94a018b9516aa21a460a461d832e166c04d81bf0202162429291f90ab21eac30e924b82360b7419388ad233d187604a81710b1223fc12d861d15e2427443a87bf2272034c245849d15d64dac5725139814a02b499e8aea8c3b23fc04a81710b12500c65c861d15ca2bac3ae849d015a2c0c19594c88f5705c40cb859b013606fc2c485250e4a164456d892102364ebc5c4875d0c3a2ddc261909d10d221741da932d287a2db428383b70aea2d5421893268c3b1624263914718a109b656d8b7727262c4a04dc59b032e0d740dc809b0d3a1eac136861d137d305624e85a48c3b09b489c81b9182a18744ca9499139918763b28525021e500c30e89b1118e12748cd85a4982b06e489c826d182a0cd40dc82f1237a09d416592a502164e5260ad3af130d09b689c81b9013609b4089928d0b360d740cb869d0f562c9c2cd835d032e1a743d58c150b360d740cb87ab152601ac9254c15982a0cd4178810f2a2130569d78ae884db162489c809b182a05c498f932102264ebc292859b11fe32e4575848b04da1692990c113275e166c578909d04db21b43e7918f04d94c7e89c8c152596044c89c8c15066a0bc413a82cb237a083c0ec92a5021654c400d806b05d649c449d520d841e4832965c2f1021e4a928b1c40d275930560898709251a3054089810f28062c7c92f8a68982b044c384928d2ac2305484e5139a2c606e489c89dc9973131c2ca840d09521a1c65c52078b2a481a964c48b015a05045ca85550aa24ca2952c2750b1247e414d829f014253da920c40d27ed48f62ca840d09521a1c85d866b0cd247228b1c09b2272166c0dc835d032e1a743d58bc72272044c292916310da1f3ca855163a13a16949aa8beaa2731e2c04d50c1881a12949a44dff893a01b491e4c0b815a4c8a04dc09b0e4a2c962cd87968feb02c4a91461d93ba545c4ca45578b1215c40bf845289ab1624073818327461352054cdff01510eee41688808153122c98f409b813606e405489d50a4a12842d2886902822e540dc83bb130e14942d2886d10c606e48608972877706e43ae8b210cf21a644e181c5815a4c82054c1b90b3602a49208557038a42544368863214a044c8b141c586fa155c089859b037202a4920909510da1f3c8c7886f112e128429281c505c61cac574838584be55ea0e2c6ed245e039c15191152a9e2a4a054c09b0152044c2ab8afb28360b8c5d48c0b17ca49c40358ab0815305c4250909510da21d443187bf015242948488b2501ce44e40878af0815342443768113212a21b43e7918f02e21d7419d83a30b2e1c9c5538113212a21b43e7918f10ea1efc4318869100e12842c4826b0a4a164426192a528361c3417190d90dbe071442e922f056218740308065070a039c07481d303261fbc3fa80950f4e0eec12f80a901a54a96089909510da458e3e79504964b16240c9809504be034c06b80a5015a54748618aea9377161c96547278b1205c426392cb021e451c2734557a122026a277c8b705a50d161479062813706e4292859b0b221c9c8b18b2502d24a94a1385a510d221ac43a886f172a1efc44b932513760d144df89870af61a648e5871f0ea253ec052819909de155c4b982630c42026c06949bb86ba065c3d589baa54b2c940b491630e4e06e42cd811325924c94a708199063e490484a886d0f9e044c8c78a57014a4a92359c25f0d654b265ca8869212642545e052a58e3e53f28dec0fb25492c960dc8b251329305643687cf2a252c962cd81b90e4e30541ae81971649458e39381b906ba14942cd819722c605a496487ab176a26ec24580ad022646f2964c1690372149425085a510d221b45ca87cf2592270c9c789bea59305a4089918f033202b454e516386ba166c0cb9163164b1eac59251638a4a12842d2886b108a2cbc59390d7881215ec2154e73881a12949fd84510cf24b226ffc4f508c126b68b1813a8e4f26b40dc87271bfd305629284a10b4a21b43e78c149bff149425085a510da1f3c4ca8c158226544a393c3450a4a26b425085a510da1f3c4348b950b1216440b48e73022653840cc80a521ae103434c84790a220ed428287810ae60dfca86819301ce04ec06080bb1c063054184885d1bfe48bc39382911c21435e29284a10b4a21a45ca81691ce6044c0cc80ad267221b2739ce730d324fec20681690a4a12842d2886d107e21a45ca81b9277606640528479076a435a9ddc4a10a4a13d486bd0d71362501c4b95231821e139a739ce730372270c29284a10b4a21b441f922512e539ce29284a10b4a21a45ca93250372261c0b48525094216944348b95037239cc0cc80ad138539ce25081b90e4a166c73984bf06fe19144b390d7246139ce0dc89c3068a1c7c08884f50a4a12842d288690282165c0dc80ad08c219e48e5856b06fa0dfc169824112e6098c739860d1ce139ce13186211ce526b64d6848b093a2f5c34c93fb175126b60dc85250b4a21b43e789ad1322044c0dc93e3132126b629285a510d22e549ea886d0f9e20fc34c93fb02d210340dc94a50d32))))) (q (q (q (ReplayFast.packedGroup 6 0x29454f90c315151a4e02f806b153e23ac5458595081a14f49fd83bd094a1a5c34984030c72472247bc527013223dc0358a5691ef044c43a87bf10da1f3c2c4813b135a039c05580a723f24df42c4813f02760bb4073880d23f2025406b825f11f223dc57780eb01d21e8a529c589182a21a42459217157246fc0a08b950666302c52949ad822621d43df886d0f9e21a45ca89ad027d485e056848b10d22e540898c6b0a96066260ad2171829492e2fa844a98d7149c08988750f7e21b43e78869172a01ac4d68c6aa42f065c2cd81bf066a05c413a83190ebe0bc416591bd03b2083c3c892a52596042c00d85c30e06486260ac1970b3606fc04c8c14a3ef42742d28527139947563b0868315a546fe0a08b95015a067c0ce84f5252d3266089819e982b16240b8826719321e4460a8ad521a532663478c9915a5434e2d2852713b132662b784a925421a1c1c486570cd6112c2f586d8982b21a43c88aff22fe2e548eb8bf695ab122c5ed4ad38b2a103425491bf2541221e085819290f70c8c426c875104e1b22409c25b2531131601b930c883718dc60a4099813602642cd819729390c2e28182d4855f14046d6936084db09ac2624099832e166c04d81bf04da1c9415787a110f60c8c0b485250e4a166c443868d083615ec2d08869172a204c9929161022213d427b830b0a4a15ec2d08869172a0674052886d107e218c43590cb10e2125c9c78aeb242e2b944268af101320e3c569836c909b4ad48ea884c88370c8c0b48ad515d2106c5498bbb05ce09842bc887106d92b5608d82dd29ce0984549488790f60c8c0b48525110e15ec2d0915b10d221b45ca883f271e4c948b0819d17be2c0c08880a50d1e0bcc90b8bb1109a2fac4488ab8910f05a42928bc723ee1c24a8c915b110e514409282f3118e15e40528bb723362eec34785a5109a11ec85f487b8e4a166c3d08525193221a45ca932510da20fc0b48ad516c22b6c9c78cc508362db453d856f16ee21ec4488b54982b18c42e84ad58a4a3264434917f2a322e22157c59b01361c943d081970b36026c0df826d182a4c9c157812505e63314848855f0ade15cc20d8b37164e29a484e886d10ea20fc3df8891163e434c43d819300be2cbc04a937a88370bcc092841b10990abe9938525055e492c56542af8d1a1494392859b287a0d3c28085150a221c141d18ad504d60abc5788ae9092e096c04e909d10da21d443187bf01ae034c30e805f014a2bac0ae847705ae12b43998a570c4a2b92157c52505ba0c9c15753278e4a166c3cd529985ba0c9c1b651f795d24ebc5e34c15813647dc60a9091162530568fb809b04da065c2cd81bf182a2c4c292809b04da326443a87bf10da20fc0cb859b037e4a648fc855d16c22ddc04e932716aa21ec53d8b6d04ae1872993c89114f54a660b8834f0eba084418c87250b3650f438e87050a2a14042928c9910da218c9008007007200dc016942902ba0b5c145873303c2186c2fd86cd10e629ea8fbc09b1626026c13681970b3606fc94c82f323ed4a665c493af15b532662d0857b16c13056589853515ab161c8fc885f2a352b3e84e8b36917713249d4426d84da026c56743cd82260ba4a73426da64e0f34136809b0e4a166c0cb81bf11764274434881315aa05a4191830b86360c2a56ac09b04da4c9c0cb859b037e0bcc08090910b121c9448991ff0ae6064c04f80a1253122ee45d90910a4a326459b816928a22f2c206868b10f6458c5d080a515aa305264cc323166d22ee092871f05e604048de85970b12131c29a8c51193205741d388bb27054d1e12d80d2a67342742d284a117c94c9e392859b01361e6a912d3a70535454e24e84a11751441e86089c2a143122c5a54c2398a20e6c5aa4b57878e145a48ac49d09422d42454c4a1170520262458b648fb7114c227840d097d15162ab8192879b14941e68c1501361514392859b0d3a1e822a2c525013621a48bf87db2a320f345c4886d107e12745c18a7b0c4a01bc91283e10a8a2db23edd3270202162404d87db04da4c9c179809b013e02848de89211626006c377c1d9298115161da932c879b4c9c080809b079a42745aa940316ed0f36136932705e6049404d886910ea21bc8bf87bf112e20242a29519079a04042c48b550942097c8698e7300be454c5b643cd85e6049408091bd013e028437788a90a7e434c63383cc9153245494c4545901221bc44b88750f7e4c9c136809b0a8a0bcc09281010b1247e458284a121a6296c02f826301aa39cc611480990d245fc136932705e604048de809b1012546445446ef8dde2d5c03b90d2915304942c48b8316aa24845c484b30a7e434c03a8077198a006c868856b0ade43141f290a6901309b499381010b12026c2a287dba3f22c4a2a2c2f3024a04048de809f01422d5449085448ddf2d5c4918545a1a60f3603a801a82cb059416e852502360c9c4568a0482cb149445482dd064e0abc36d811b115a0db4386859102ca168484e85a50a96151485087db10c6202441b873305660f342eb85ff03de1bba0b2c2dd064e0db4386811b10d221b45ca880710c64c94850819f05661ccc0b2804704aa1804883532989421692993c09b0b36065c0df53238f8a20c2269c57909a54c8626684cb05094c7e20691bf08f109b604d826d159d4a362688af0959f) (ReplayFast.packedGroup 6 0x2e5460588af16352d162718ba0964b065c2cd81bf0f220d9a590c4e306cd2c061ff83fb00a245324ebc9030b4a149c4c549938a4e42542d2848b17a923e60b4917f172a1d5c6394367964a02a42c4809918a61034254836727ee275c2cd93d90b4221a45ca88f9093a2d144c98b2126b626b247ccbaf135e4c5458e4367813202a462990c111f2065c2cd81bf16020d9a5a2d35b02d206740cc833116892c062ca84c70b1215cc64984a905e246f40878193013e028400d83c525ba552c3b186e9053d0d9ea2584c7081a12a43438589240e05fc2268451070e19a41b348f991f22c045ca886912062eb2580d325130a4c545804c538152162404c8bdb0916434c4348b9518a6264c90b8a6698a702b40b48c5b03322d1608989da96432c74036899291f3264c564897f168922a619387aa9017046c47c47ab89164544a34468b815a122c99385a50a96151c274819d25e255222f1c4ed0bc50abe2a585a281531a2c15780a9101606e48ea40a9855e202c34581b90f5622a48488b210cf21c4c2a0858902e2165c3ae88bb2472097425080a92782169484e854b0a8e13b457685e3815a178c22f40a9894219e4389886910ea21bc0a08827112e1ad430d80a915d60c9c1b686950d220b5ca7540a9815a314c054523995f62f5c08d8327015a122c054819f0a8e4bca590c71323ed2bb692591c1179527262718be491530abc0dc880b0d161eac0b8858911522db434c875d240e131c5bb85790e262c8456d811b139122a645487130eba02b491c867901522bb42a3939ca4731c4c9b1831f15da454443449c98eba165c9b1831f240e141498f92a1014a11ec4e451d58f561c4c8aac69923ed2b4e08091f8939351942d140a9815a122c99385a3063e21a43c08b95028219e4054468b90160abc0dc80990f0616240b8875d0d162f6c5c2848b13920c9c6628afe8d171a2c569480b855e06e440591398b361e72576d09d15da47045bb50ada5be42b2576c8a928862d524e4d32722a2275c43491c128862eb2405c2af037205c42c4859b0f36150489c871705f627244a4880b23aa2f7a405c1250916202c5f5857922aa4c9a405cc51020647041c6815d1762017c29183b71016510a4e4c2af05f61c5c092854124724cfc9a492cb0b1205c42a080e7030603fc9528aed0c764dac3a789c917954a9691e8bcb111e1bb49524aed95da0ec431a874ea69352c42ca8938a67f0abc0dc9239267e42745bb848b065616942d184ed09d64f2299fc2af24720bec38b854110d24d2443a87bf10d6432c43482af024a06e44908b770a3615e4056848b22a20c7c1698a7b03b2095c06a805f00de05745aa91650966104426a5151891646fa89cc1710b12138c89c8b8917d62c0c2bc909d02360c9c4349327172a2f7c99f819ea273454489c8869213a24ec5e5936b12062e8289ccb9522fe4b7c56d913906564d560ce819f0aaa13c28a8c19726aa21a484e8af1279e45429aad2df15b64d26245832b237d492e4818b98a3ab165420684a923aa1a1c8e486350cd6492c3a753278916168c8df8868a5970bec2c490e723f209d437e80a1039a0a6a8aac31f22a94a963a792978da21b14227523985f61c5c092854118a2040c8e083a702ba0d1ca8151b9a37216928fbc34f26c5066e5ca917f0eda1dbc2aa819aa3cf0cac40e8825115a45fc8cd93df09e145a61108de6a2a302b42459169237e1524856c8690b4539ce8dc909498ff0df41bf8f6085030e2c1c3845283bf0a040ef4c1589422f5257ecdb9018e39c257ccbf712fe2bfa577c06d150d294e16c836c8ec31dbc2798c7e855f1d8415749c98dda223a3b0c1970b360d740df4727a18608f49fd4335881a54ba157c335032e166c0df8099055e1e1c4ec42af8a4e044c0cb859b037e42440b887870b1202643c582af267221b43e789c90326039c91787270ec20b7c55a49c98132065c2cd81bf0f0e275c04a89c893af15e45f449c9832e166c0df8527267221d43df886d0f9e044c84881710f0e026439387610a4e044c250825f0c3a1a4c4bc80d300da2a6c05290c3150d1d8643a87bf10da1f3c2938a5509421d82393caf9155e0cee0358aee855f05c43ae833b04220e8c13e85890b2e22ec08782af0e4e1c048f34983a3364544a00854b24ad25fe293811306661c3c9298a7d0a9642b247cc70f215923de31d83fe8ec301ac349c5890276039c47c8192866b30540cb859b037e1a4c19a817104ea0c643b0856f05e20b2c8de858903b2083c952818302161e5c00d91dd070e4ae4229406980d203ac09d4693982a0264349909d11ee25fc27191f7094227224bfd0d30942274a47bc527212a4ce42718bf28d2730544348b9522fe1a4c4bf84a111ee275a4bfc693032e166c0df8c15164a138c17f886f112e21d43df886d107e21a48bf8141172a27742c491d7130625fc605851b12fa10344b082630d2e25ec037862301aa1ad41f080a528911a5e13190c327f6129473980a5047a3f8c04a92388d27162460a8b2510da1f3c434917f172a05c4089852714a61a5c250849d11ee2bf4559869315df0b7c09f48f78942475c57d469794a6149c0898589182a2c9427188750f7e21b43e7886922fe2e5447b91d70d2e37fc03682df02762acc07391f911f30254ace4697822621b43e781710b121a4c09f89ad05be)) (q (ReplayFast.packedGroup 6 0x427426a41998156098c404871303321c1c09282fb0c3a150463382fb024a1c4c20685890d320d548e5887b05a61d643ad810103b605742e8807d005a00cc22986fd0bce1d3a383c869172a1c1c992819903722b6a43dc0b5066920264348707033206e447c8b888e0f251c0cc461da1864fec126824f05a5098e0cc81b910ea1efc43480ab0132166c131869927f629e45a9849d0f42458c052889884c702a404c8b1111f22e1a0ccc0ab016202642cd8197037e01a43c3878b13a61a649fd837f135e25c4040864504c601bc91b40ab8e0e066424580ab213a2bb2055c19901561c1c245849d0942187443d80a90332122c597461d837202a45848b4b16d2470440491790f06243a0ccc61d0332243419185a509da45845ca8945903a1b22486c61d10f606660cc870703722db2345d1ab23d918760548b2f0333066430e83230f4518763d18707015218749cf8903163e470459b461d81561a2c18f8199064e1c4c2cb87070a8202a42c4886910ea24443df86790f061e042b5856f0ae62b2c4898b3f024a0bec1698265218a185402d861d23560f2404a8639073a4aec22941998f461c1c0dc8199273e13564818c2316ed0666055868b063e25141968169015a1c4c383854103721624434886b172a050448890cb033219e43c1811109da13d43c08ceb08ba15ac2b785730a8e43142718b7709aa0efc56d82fb059e24348d5874f073a0a442f7815d07d2112a26ac31f065a06e42cd84bf09aa2b6c38985970a820bec169815d009e18541e44947837202a4589494581521c1c0dc8b12921b18e431991aa8d171c1c0dc80a90d161c2c486939f128a2f7c0b48757248a16924a2cb2b2382240c58b490d81521c1c0dc868b0e1621a443a8827121a1b24487c8f916dd2436054868b165d22be8bf8b9526a91c2e385833106462dba385cb0906562cc2345c707037202ac385939f115e1a2c198832309c62de2457c70b273e1c1c0dc80ab01521a2c2718b3906562c2a385c707037221a45ca91bf0e164af41918b888e1702a40558707037221a48df870b05f61c5c18f812505a60b3c43a87bf015a166c3ce81d9121a243c457491182822e540e2490d90d246fc056890c921f15042c484b30c7631043a7829102ba017c03b80d121a24dfa486c8750f7e243435c82612749243643a87bf1132296a457c8b316091c2e38588ab16291c1e05580690b36065c3c381be8bc7168c2d285470bc502ae04c8ad501322f6c3d180ab0e0e06e404c832317092266037825701a91fc619587a789161e8e8df88690d151c1e058809913b102c609980690b36065c0df8787026602c234bd1b129c11a4e0b894348d031c2c38344d38a36134a331c5251131153629f92cc89371af43f843e185c6468a1dcc4870a990d9e2dd844c8163149c0898069032e166c0df80ab02d202c41b390c121861e2c0528199172a21a499c4367815605a40898069032e166c0df80990f16264c4348b9503320c760568bda816302ac0b4811300d2065c2cd81bf01321e2c1b390d310d22e549928199015a0c740584367894212745d3431d8a4e434c43688750f9e1efc18e8aff0d32472c2b9869300da01ac543431d8f162fca058c59b097e2e5c60a8c52815702a4053c099168501a659280b100d2029c4ee8367164a02c403480a702d2044c27180ab212a21a45ca8199014a02b48618bde81572f9c84e8869172a066405280ad21862f62053d15b0eae0cc447c857910d21a2c05391071399029e4c19095118e1db433c93fb17ad01a60588b25063a277404c81970b3606fc1b38b2501620c7434b84e3115e05a408985270b4a21a45ca81990156029c056932510de225c43687cf107e0d74054890d027e04ec5d88947128a2fac034857901d21e8c3d3880d11160bb4131862307c21ad424d83b90cc61a02486c06d2a4122be18e8bf48d2f128424e8baa863b23e44348903136223e44348903212a2ea2058cb2506ce02a42c4831d0162265c5a0909509421a5c59c8579121a2cc486180a5115d243625080ad0af222be6358a6a8d2f02a42c490c11662485c53540b1832e166c0df80a90b1222bc058898f1322146c2bc909d0942494c434887510de25dc5ca81410f7e225c17c8c0b131a1a5c4b140b1915e065c2cd81bf015216244bf891108f61284487890d158e2cd420690c327f60be438b909d0cf221a40cd831f0162093416988b701424a12488c97f0a4e044c0cb859b037e02a42d28869172a45fc48890c327f6029433c81990aaa1da43828869172a044c86180a5033e0c7c0cc854b094a0ef49fd85270a7a16244d68c6b00be0ff41c3839f148a0be4058824d09dd244605485270b4a21a40a08b950b1224446058b2e92232cb490b8a64915f02a4860940301ce243c4578994921f12842458b2c915f149c08985a510d221b45ca81410f9e04ec0358a651816297a18ec0a9168e02a418e89949033262c3b3c06f12c50c7604c85890152065c2cd81bf164a2c6c4eb8b2110d24b7c5658113115e316c206852710de225c43687cf107e45fc1ae8b1f00da37fc09d89ad014a029c0558b3f121e244459b806901d20cf43d1880d10320bb418e82630c4602041f086b51b1a1d9c1da84f3262e11e2639c06b14b9316e58d859b097e2c5c629c06d17ab02040e04b1b8942127458d48af8282) (q (ReplayFast.packedGroup 6 0x28a979c60107aa008c2ee8a4510ce1994a2f52f18dae09a237ac0290de9221644286269a5f00a469752d9873200a426892d8828f01340a3807896df08ec5b751a983d2180402394609833180402391a881db036c60c4003800603b2880c039075e440489052e58c0246a24dbc137084613444db52e39e9e4d047a352dd8b9619d296cd32301e94b361e5807a98a713440148c52913b1344014889c94a70984529525d822614b4174861f093e01b492e8b30a5971c34ac952bd83b2178a95dd34308094a9687c84e4a19f0c8436443e1822a0f820cdc32b03352326a5683ac91833d0479f869f1e851f760dd90ce88bf1f8446487dd10a202b433d845e8fb323043ec875709e2458294ec4eb027d4a1e2988080a50b0ba4a6b526b807e506292bc06d090e0342926d2ab0a2d492e29287090aa2151c9de5245862a4b62921d227027148e613080d4a46f1504180815ca46b12049b2522d84ae48d2914c60b0c81489648a85a2a42f01b49cb51ed824246c411d9288a18306bc86048bd82260ba445e51e78f9e4db24a2c8f9128947961d38798a3ab4a1c0af51d38a7a100a8e8c58906d2114a44cc5d9113147168e28f5903ea368a8e2c1c70402368a8d8c1af21b946a60e9945d0c51468e04c8004a3330d6405b87810ade15cc23c851303593a3692685a0990f43dc32991450429320619383231591069e0b581a694ef06eca2a43a7874e1e343c48268874f1e243c683a710bf096c12b825f14ed0e9e1d381bb19211df66e680bb1a650e9e8d481bb020214ec0ac859710be1ddc1d38037190e46621d3c597037646a4080949f0b06217c3bb808b23e64afc29d81590efa048c9148e8d0f121e148678245031e0e9c2b884792346320425d80a1184132060dd853b02b2048c9cd8c81007252e28d1d26b0542400610a85cb0509105e2cb87750116105c2ba4aa99ffa400434f8ffe90bf06ec8d4853b020248a49ab8e8d23e6160c95f87890f0a433c0c785730f02468c42f8039006e02848d88401155146c6935860905424f6c31f51a3837646a40808583031e15cc0b7853b02b2048c8f987890f0a165c34991a323621bb41508c87250d46c68f981bb0a7604040ac81230b06063c349815702663bcc7488eff1e0a34cc06d8295003e03b476687c504021f9c5a04bff8b2e2ffa8d4d1b101ce160c0dd818f02de46c407381bb031646a403b88470145470609188b8a35346c407381bb031606ec29d802d28b201f40918051009e165c62a91a90a2d46c60dd81011d210f3e2de83cea3531dec3bc8250a34753fc8cc43a7820214ec0dd859718a236b48d1815923320e9c58d51a38b0614ecac78c51020206ec86792432ad146662c181bb0246119c8f2517d888219ca233c11f2389105e32a8467082d45a61a4917ca13f45a484f905d0d3e417a8b4d06120ce1aac835516780160a128a8c1fd03e23d5289dcfbb03ca3e0a341c68326b9054e2e8863f0cae1bdc13e9358828b054c0a28516836f06dc9f942f985f21c5c16751238b0246a252dc10b14b523461a181b10701205e3ab81690662205a1b5c8d106d501160dd8044a20f06cc8b650ed81524f2a869c3592511433e29d929ca183048485ac1010602464276fc099008921c640e91e710e245fc27592e29d1f04b44574de3869a0c62595c353165533961a1928898d7048c03a90ce827b0454171813c98cf1c24174916698b74e643c048538cd61742427c84f19ca214c78849a9866e085237ac5e10de925aea8f896b1351228e20e83d307291bd62688d2f11461bd2629c6db01b6448a611c5030582305645381e100b2145a605c2251e012f9ea5381c8972f2d3c2438b66970f003c004807c96f702fc6e64b79801e002403c46e78dc21b9c1504b6faa8e012c94480b896a300240e64b418bb6072259cc2db27a12cd62f58642966314ac8e84b2d8a7e44fc00d807507f92cae09680b7164b05ac0d64b2182b64da40ab4b1ba45a515258bc3532511229638795768de7036c26886db01e22294379489d8db6227258ac0db01d92bb65768b0ba63a1302584c3bf08012c1600b800d01452bb629e853909812b562098478958f1d743cb4a6b8a4a44ea532c497013a13dc48ad42f01a5226e44d891494bf4d4c1674a5b83064662522c5d910ce0e5441687ee93af053c03c490f898206f45a8490d921e24324e9c1770eba165c87649cdaa4a08524d6c249234d264e32d8214932316640b588ba931f26348c09084931b14942d24977828245fc22f49638a5a0ba439849479ec23dec0f78f52922b3b3476782051db124460b581a8921f243c4888217043238b2488c90f1c1a088ca1f490f844a089c10d8e02921b24344878de3045250fa487c21f22d124367b68def043a3e1a44dc89b03f607dc78b489b9dfe07fc77a47719dbe3a3c2688ed48bc718549b942b38e1e0aca27bc57b092e168a22dc893113605048cd85a30b4a151c274845a88c312749e3445f88c2117c27992e488c7179c32142af90d245fc842886d0e1204541949592833f122c4888869055e178a0cec19f033a13d427b85530aaa118c8e98770915f06cc84d489987aa0e5243dc915169e127c5bd48098cf63c0a383c32302d2149485a9257079a2e5406691ac8c3b489414f44d58cf63972131c169064606720ccc32b115d01a60cc80690372) (ReplayFast.packedGroup 6 0x218c4698587070e258c3769230855f057c49c8547124224ec2bc8709001a170c009834d2512234c24582e9055e29ac905807911d2073412082311ab9151e22d8948855f14942d088ff055e234a27cc2f32981116e9bb815f0e4a166c49c8387071224cc23f845b0a0614548d387a10cf21b0435e88fd07f624ba22dc351126605dc0d680a51242096c532419d84ea0bc430e415f833a057c470419d833a116c2a384f91245116e3b2819d08b6057c4a189390b9a005c2e480130a8e1e3c48d869b0cf602e4056848d0f91151e4a1879308b506760ce84f9129106764a1845b0a8e067449c44f988b61e144a1415f82be13e449e4761813a38fa27cc1b309f2250c3b0878512911d869c7853926ca24e46b1854711fe234c387c2db0ec1151e3c7893e89f3250c9c8845b82be24f20dac20503fe351a0afc15f128624e40da845b091623843c189490f22248419587a289ab21d43df80d088b7166c25e8013002e02e449c88e70b861734336848b198e3a2a0dac94302be116c49993a9036a234c2bd916911fe4c94474445b9242250c0af845b275224e42458949126615ec2d18875104e45a447f832914a623a222dd3a91272122c2cd838707121e1c389878326fe469c25e893f124224cc469867904ca149c908845b0d6a24bc30d853d07f50b1629e840082bf250c9d482c502be02a4181c33b11c1057e19d893911ce004c00b833b017224e49d48c331802057c9bb8303120230cc600848b0f46067c195867b11de1e4457d430382be004c00b833b017230cc6008939091617240f08e4d0f460ccc19382ab12460c0c728415f8026005c19d80b918660e1c72a8541001a13e467594b109aa31040af88d91cb20f5403e8d1889f3004c00b833b017230cc6008019001a4e1c9d4811126ee004c00b80b9185e24e42c688e30e1e135462088d9076e148c27c885d10a221a4a27854710f1135647189390b9a172446f869b09a90cee85193a8858b234c4a1838710120b1408793d4858b0b149d48939067645a449c83b7275216343e888e512051f4616293a911d61f42472d3770a4e1e4447f886d0f9e21a408a8b3111ca0b6c261891691cb045416d885d0e1e248a19dc5270916249c9cf886d0f9e45a4478811506762392404c94327520b1429e8c4126ca2024475c5271272122c2c49377132206c43a885a510d245fc4758afb128245ec48d48eb91fe1da44a44809858a31043e8d3a926ee4ea489c82ff067250941c042c58026005c05c89390916166c00682c500f61f4440484bf26ce2382404c48b101202b49cc8d18901323640368d3d0f221b5c46b825b1a651f46006801300f64ea49bb89390916166c05481bf11b201b43c888e3127217342e4869b097e237c33d8da6858b4ea416287d126ee4e723e8c5cd1882004c00b80b9127200342e188e1015a19bc72d8e53044a073472542c58b9a4ea49bb85c918821a6c29e858902e2004c00b85270b3624e4006801906ba06fc0c7935b01ce025440487d1167204ec0888113270e0b149b947d189161f443de80d111cf02b49ca480986ba14f41c3838900be01ac1fe8401299e23ac473825d10111da633d870f0ed131062598c40a7ab161460653778eba165c1c584c902e24dda91cc06b247124a6494861f0c4a239a494c9290c42239272fc0ad1cbd0dbe18d836ea7a314c4a0b53c985ba0c848cf53c7864a1b22945c321251524c60028930a423507c9959210a77b0b6c59853bb825a2c929d6c3072753173400b8214a4a3043c92853a58a6236b2621cb0d0532310a9d1c52f1b594e7603488e0a19b146c866539980da24ba9cbc1692a75057e2a0800d00261cf431d807d02bd4e560068019002e004c9a553918f2624829c7c5990992160c0b5878519254e0e2c48452a6ff0484675528b82d24a2a9bec3870716162422553798eba22ee2c9858302e222ea9b9c7172961319e18d8c66a6db05c41ad53698a6a13829b2c7170b3204b4a58459f922a167a980c11326014d8632891a0919310ec464535b8b120642682c0bd1a0948ee37095730e051eb61db838f08121eb491d845ca36f04541719411236e508a3d9c757258a4604a1141c3838618143d953599a9a07b47aa521d822a4872965d2cb10414876036852b05b6479e8f3813e8ec30994194876124394d5617181150e1a0ca4a6b94e2a5b70edc242867b281a4b6a9a4c0b726794b860f28fe49f3b15d421892e0852f161c08192b50a6a06bc0b582971f3945e61948a528337066c8bc524f935a4b5a159c11b27220aca8d8c32925be0b6c90e50ff91f2493a0cec48d03391d868bf81410cf612343b048378a6643fa0cec32b0339153e09091b088bf51148f2419d8cf6117c056819c811f023c9b142cd85e20b321dcc3b9106e153c9bc530f815a121c1db8113261e2cc2980c52b00da4c0288fc70d119e046c1dc45e3a23e178a9a0ceed03fe3b2a7d8d3411fc63ec40f18f78a6834d047b481eb1eb14d060f281f71f51226601188988263004c00c813129610d061a082d2a67f3ecc0fd8fa2a67345446b043ad807a0eb265cc58519714c9e256935ca64b125c4bc52bd85820b0c95e5323a36e2ce298fc5d907a21a941ca83bb0c4d4c5e2f59312a62b145c161952aa5e700e48a392e08de717743794b6f83ea4bca11ec02d010a516411e8b6f27f6)))) (q (q (ReplayFast.packedGroup 6 0x128448a90949f471a7c7984f0f8eb21b843c04e8b9562187c544469385364ee40c780110d2539d62508497151d25bea59896e9cc709d40ec82ca8dd709f43754e5f9cbe07f41018f6a9cbf3f940fc8f7a9cb316bc29c87989cab0ca49e94e4d824206bc0ac44d589aa4e7a640cc8114020c845074dff9e1e3cd41568ef0930b36a487a82e505b226126dcc12d06a64d121edc52b107e1f3c97e83da91c30d444704da99b52259487a89709b5336a452382e314f136a616d90f514a9369e361878097372e6c0568a289b4716149034da18a66145a6c3c5ed0c7d359629e83fc97c32f849ee851b0a42273a693cd271ac1358e2f585e92339357e292851b17d13576005807c9a4f349c7de4d3d8dae0ffa697c323064e2b2a1b3c3670ce5349e1008f5499f3129c20692eb24dd24e61a693448843108449c8cf89a331b643ce4cf78996131c3814cf58f321e5c1be884699d7053c0404a9f8ca619d24f4ca4d153e0ccc4f44ca7854a0c12649ccfb19fe1cac6654c538442337a620c1ef28ed204617688110fe50eae263850509f636a41d580330805108620f84208baf17f42eb82050e5644ba619c6050f8d30be2d6879a93af00c44eb4c238076064a5c6c5db03d218043154b5387960202465c3d511952cc62b6855b032529ae36584c093230a440c949478bde44da35ec4fb2a7116c636886c50da609142d886bd1c1a403405f8e74905f162422846bd8b621b4c36882450d7a39c470482271ed2537c05d87a48d7b16c436982450d7a36cc1138e6329be032468f46bd8b621b4c35e86c50d3a20bc05f8e0e905f20bc05f823f1be920be22c864b0c0a19fc446882f017e24342f694df21f207346848e07003a17722d8c6d30d8a1b441228991128e086c53585b1018a36c2535c6d129be29ac6dc80c10f4929aea6f80c5019a3402531c60529062916509867e93231b143688245043208844c88e69017e3e6250ad05f018a3a124c8c6d129be1b1406381c1018a349a4a3ce3f018a36ea4a0c6d7098124e62118cf492630b9c16e89de9253427451c4421884233da493c49d09422e3a492c4c72a59248e16b815c922f14748f04913833221a2483cb4f16a6026450a49018b121f5a47fc49909422e3247ec8630f9e48ca47ac4931b4123be70d88ef1c3d23c65aa838f16ed23be20e8e1891db16b426048eb8fb61302473c00f002e0214881426f8fde1ffc137431186260c42472d4971c0d23860bb938491b302945924871865621c2466c5151845232e0118a44918b14ac6ff413d8a5a04f22f0c5e118a50ce62958338914715ec99245dd8bba228a45dc57b21991a0e00b93888827104c34148ab8bc234ba049c09321312296653804490f3157c53146b389321aca1c2c4990709214608d88a4902b149c91748098e4220522bfc57f2add1f4619588aa8f930994420836d0a9620948cd93c08f47076c16947738b12161c89047698a7615043d045c98072301c223912b26e916c67b482211bd5163e2c785b11ed207bc7cb45b183d2078c805458f9f9a3ea40fd8f588a3314642c790b7040a080c6b2458f8a32357c7d182071f65146628c858f03da07bc6c3458f8a3235ac0fa8fe48a3307ac0f981f11ae90f2628c83c9128e07ac0f98f6a8a33146499f81f703fe3eaa28ccf531ea208147ad43c983c607a4970433f892e124c4d543038a1215d20dbc3cb0791057e8548515234d04c634c919881370d6434c80b723321dcc62d4045808a4ea40db819702be24e400b801302620c0c19f80b9127a16249bb809b23e2039c292872511a602b424583391cae24bc2598796867f4ea40db815f067e026c94a85cf02be1c942e18703036e0cfc04d81971272005c00980b91cbe06dc1818013032e005c05c815f067e026c29293a912720e1c1668933284221b43e7893b11a623fc056929109a2395219fc131036e24c40af43038606003400b80a307250c0e9d481b9279504c69d48735036e057c2cd8005036e065c0af8725275222ec3ae85cf0b9206f42c182cd0e46164c09885370a3247c40738939060623344928339890e4c42181c1970e4a22ec3ae85cf0b92170c0de8583059a1c8c2c98131070e0e2c2e687950cde16a4225404592420c0c49e81b702be01149d488bb0eba06dc0af894924ca234a181c921036e3b7c0af41b7a75a06dc48942af8992324a0dbc2af127a238488388e102ee0c0c0af872512720ce428181b3067e160c45d8dad0b5e1d443ae847b0f3206dc05288d311fe252449f893b0a5a19ec3b484c3118a163c42883b727d624bc4238932867f0cfc3ca8920867f238419c81b30a0605dc19f92ef0b062c140c8433f82be4de41ae85b0867323840d991af11c10abe47082af19ca057c9d6833f0672232c483918d283623b219cc1b10671151e8ce829909c1116e146828f09cd0ce619c93f522da0cfc009800d00f6166c0af8725127217242e1845b04ce08dc32188e9125212fc24581cd1b45116e006801300f61c942e485c303c2190c47481cd10e50cfe22d86ed070e4f4449c848b27520cfc469833902be14941c385a510da218c3e7854711ea436436f81b12136186ca0e4547867e15e447f897911d1116e9d288d31276057c8c6909d10da218c85288fe855f4eb4470891312420abc22d815f12722524384838718a2149424585a510da) (q (ReplayFast.packedGroup 6 0x343c06587a4a94f529c68780bd1a41529e06080c71b6d529603e80810a824702a50c64b2821527e02980b8a92f0334791548b80da2a22626cce719a213446265485a82e2592a1cc0c11a6d07660ec9438a8d351a46c98203205551a610382051afd519e10d9064a62b013c0169314a8cb51946a682071f0951960fd81f91b254d669ac81f903c635825c6ced104363c9a1ddc5e500560e541dd8b8ca8c7053c79352d387124b4a1d7c3cb075d518606680c11d01517e18890f4948b1814522947aa8ab061c0bf8574a8a7195c4c95451805a051aa27c6532341512e54c84a1152d51260158be680031804315887f110221f441681d300020e52a21c2c30a2d4c560a3807d07d20fd498a543f805a5332493c497124d50e68de801aa86b00e4a8d54338d3e521298bc14f029a062a8efc5f1262543862f5931721c2064a450c8a112a1181e1e584b88093181c02481d29f9b00b40c94b6389a225aa59ec6fd22412ca65bc91de958b00b4aa34a09958a2cf41908af6935705ac04d48a1914226ba4d2c99b12a201bc4a5499b80d63f3247dc8fb1555265e03789aa9313266c00289a09167289c1c78a388d731ae44598989064a27d4035899693131d9c50448b3a82e253a35cc9890d7222cc1958071132d2626a0b89a506622622583cb0716c60c8c594507386620cac5894b0786560cc458349b9800a2a1a4acc9b912b200144e74ddf8baa4b926eac4d120e536f66de8dd509a2377aa17ca11248e280aa14c5bf229d444e2e09112a84f196c3b15425a97e285aa11c9e305c227e2a10c40f21ee26a499f541f84323b429d4cf2727523b42a0ece171eea089c81652dd8b824b723d1c7210f45506e4ea8665137d50665c1866516c1202e199880aa82f01b40358a6ca49f3f7410c8f74a30b1424283924e8e671c3416e8732942703e413b817292ef35b405d8e6e912718140e98a130cf91bce01486f28faf00243eb467b8cf625da30fc2dd23091216242861f1125070e0e187f68faf10443eb52db8bca072245ac85308951cc645a8730912719ec35a8893028245fc96d52cb822a4b2a4bac06d00de25d23b3c06d0ecd232601c88c885670ccc15953c59fd63c7a9d6c6050cfd16768cc859c811f165c047520d8e2e48324c2c35d1309239e00488e686831c7c1a048cd8a1223328c9c24523254c061c493ac8dd71d7c3754cf78bde33da4a3c6bb128d177601185dc8d07003c3414413895a104a233c50f08cd082e099820aa353176c8d447d986621f62682c48726011df69e2877d01823412a09d13f0805265e4cb832312bd504622c8a62a81b4aac49c540b80da121c06b540784f605ca8e2d1c503814fce38f8130a34b165439091a4a75b170c2e793aca7db099487f537187120e2c96941618cae05842e851e1a6e205ec8f053eb80d634d23e4c2db064e1f229f2c8a710e54f8e57a929b16754f761938b029fab3f549edd19723ed36761948d9c885b0504216413f80d60b9409f493982ee24e295bc715236a195c95b532b88fe4cac9f653d98e2e0bd43a74617898e185c886532ba656168a9eac47300894f4e16d82e514a11eb6328866e8a3b147423e87aca7a31a9478153998d1e4e629dac245209d43fe19590fe93fb0ca419589fc958b0ca41928ac4a75b1a141c593b500894ea61138dd0a74b15b40d653a1892e122c5734bf98c7614f45fc539d82420d4c16782d304ee076495d52e9889e11441ce92e899f3160467c5399894e4a82795c66517890d2e2c084a724dd06ae38f875d0696369a0bac35903564fc4022817483570d6409880b70a2a06aa749ce931e42134479553919e464e4469b83d31e414e467908e9311563caa9c4d389234d4e3e1ac8250a7130d4428a92d6a70f10c421f8574a63f17f498f51978d3201148cb538583fa3d8a9bfca110642280a9bcc32924394dd62d686d8a6e71c6c16753678cca2f929b2c49303814d069f384bca67f15bc2b88318a64b40b410d8f749fd70ddc7f55319851a55328c2c52523094c462af856f08994bf60258334a5d7031c77a4feb86fe3faa912c25f2449214e3348852a5c317b42fb874ea5a711e40225291881a1a6498c91f692ef12244bb52678e261e027d9c0a51f6548ce1be8ef6a30b4ca48c28a04811f0d443ae81770a261444282808f25ad483609282fb2951398e1a382f5237a398c90695109b3b45ec16d8d9c9d173a2c55a52318cca2a4a2f1c5e324623e141148deca46308941138e2a8bc739047cd822320c90b260498310858f0b1c16485e2a45f178c30a8722a42300144f751e18b02481a8d7d2671a9946760f48fae9d1b149c7464df39be6467410b82191c614676a1c8ff69be73e2c7b8821d1be536fe6df8d09026e38028ccc389071611c40225135a26a4664700821f1c3d4666114821d1fcd44d67ee8e17044240b2506c27b22690cbeaae89fd141a0cbc51e49179c4a381410b8de88afb15f448b518d805617945f35139822649c2342c68f008a1a1289bc58d2b2944be0f0804f22d505d69a18174a25712441c78428a20f134470c460b8c16190a87ac9930ae943669048478a19b094c06680c115f942de7a38f3d07a23d02854c5bd25a53c261548f088d2b1a5438e91f69fcb3f949a08ee49fcb3f9478b81e51db13f960f481f31d9d3f3603689e49f6712849d09094922b) (ReplayFast.packedGroup 6 0x2bfa863c2a301be0a72202d0c70a260f1420250c7a18e11e42b894cc8e2b14f438a53e397e24f8c51d557ba8b2094241cc9d1107228eaabbc2e105be256a914c3eb245155ce0f98ee0a70310349c0556f8af615e45dd51278a4e01ac8939094aab728ec0028bbeaa4b290494d8bf69a7f043c0c54d399e461ac4792483990722fba4edcd391a7e34c41038ed892bf257c4ed43b9815a0ee24f6ca3b177e00145f748fb91f627b2a5cc9f501322ada566c06b01a10bde17b8a8e902b2b3440a4d3f9a7207ec0fc8d3e95f32be44ec5495821214d4a11c6ff254b0a8c952829ea4ab495454854018a4e044c8939400a54b0a34952539d9aba0572983c2211fdd4b4e1bf8e089abb00446ae52bb965e4c1c58f527b8b864b4a082c10502ae00c401782a2a44b0cdc17f911903b6090c8ee824104224dc48ca51fb89424892509c6350bf516462c88a1302420d4c9ce93432576144403a91faa14312748504b6989162da21f5c73907d5403e34f900e8e2b1c5493d5421895a0ffa6d1c4c71b4546161a89184a6e7088c6fa427984f24dca56fc49715bd4fd62458a9c88b743e422d523386f648ca0afd3f502bd14ae240852a926324c4a1146c986461b22a04c41128410e261c4940881f30bcc07c487785ca21daa19d4df2a4923362ea94328a1f143c4665473a8e615628efc44723bd4ade28392b68d2747c434952e985024ba29cec2f327394cae2bd932a983307bc60c5343816e01149a15485a20a2432a0bc38105fe1e5a9e2cf11278a0aac77345918a7e16429ddc625144d21c61958870a5634ac49235205a1ee509c2ba4a5f8d0a1b6207cc12501f209dc52f424f8476093c36c4c6d8ac24812438c81d10e22e548bf854b0a9231b2494c4e3233624a29a3cead2012134480d4fd58e264f6c37b8fd4a59f134477d51bf8dee4b9a88fc6bd0e9d2b9e1ab928895bf15ec04e859e89072b7c2418ae69a0b0d5c9dd41eb840a07ac7764999a90a505c4cc472996aa1ca44d1459185e60494082807702b914ae05691bf0f7202749a345298a5601b4249927887730edc294859102361c341dc92ce8fa314a4056911e8d031a043e84729970a2db450f858d876e121c2c6852d022602b49878d05259e1ca41dc5481a90252e2975d55b13b1267e4cf878f134148865c48b13143e4a6c56d49f98d32488423849c1815a27e24afc95f000a270243bc13310ee0b7c56c4d399a663bfc1008ecc9a6b3be46e980c71a710c363ab830c95bb34d49758dce8fa31f44a4a8adca0e741cc5c45159943e0ccc56d5073a0e6287a3e8c7d122b14fd612493f4aad702949485159a2b227e29f5c2e527d5137e17d84deaad312348df556386520cac5015561976e211c5cc4945865625123b0c4990cca1d82aaeca3f000a2f02aadc9bf000a2572aa7cd331df60f5477f5549a3862b2a680c0c5019634026d9c0c91b6526660378998931321dc6d4494f9312253a457c583036622bc28185aea54f160c0d992a70b5d3496aa484769a3b349468e81e91a35552623a84ff0aba16baaa0c06b00de26ba577caef12e1510e4ba8a8a9cdf54447374e818b7a3a02480c88712010b06160944288fb11f45ad4e818b8a19d223ec47d091e11fc5a54e6fa0ba36441ea90529b6f36dc7408e6eaa730204936853d27ab01441fd52a38b124a8a9b6c27d0631380e0b5936c87130e241c593d49b6f380c6db4e6f9cde02fc7f74e039c060314714446988d2024a740c0cb017a3a02a98cc791946086460f54e3a9c6062a6e1cdc31c4e134471854ada95a35b4a97ce0301923fba5a7c1b1031511f65a7847d16cd54b69fd80b8950b51c424e872715094d6604f9165267518f631e93591f4954a624b8a6ea9c7064c0b581bea8d351a47f88fdd041235b2a32d4651ec635b41008ff0a8c35184a718d6caa4b17b40e6800700760d84a6154a7a94e25daa71d4e31fdd50e6a1c8ef6aa47412c0648e24aa430f2c26048b9809a22e2a8fc0bf1ced1d3639e874d028e0faca52534f80de2d5231ed3590c7a3d8a892c55f22494bee2af92fa8eff15849a74655824206b2308c6550c221dfc34d5141886a4502a8cc45326810cd625f833509814ce68fa940ea5a7173c1c5919725a544ee89d902891ff127c47f5151a2a24ce47d75151aa32079c8a88f74aa3335340f28d7ea9ff06e48bb54fba9f653fc81581e51f09545e53f806d12d1544e05f8d0eaa23544482a83d71b1d54461e883d31b25543e2498497150553fea7f94faaa17542c7c28d4d04123dd2a85d50b03fa07fc6c9550ba05608046bf54ff83e607a47ba437985260de40c54d27a9fe349aa82ce851b6e089c7325503844e3892a7fd4ff03d207d46a654ff9f0a364c0f38fbc9b43131c6d054fb9f7a3d540ff8faea9ef417c7c182271c5150460f39410a9df05fc32a9212a9d74d9c5dd46298c0218a231ec1e71ad9139e691863d09cd25de4bb8e02a9c7030c73754ada99252b288ec5ed223953862719332a9b71c2c50c524d8b32493286ed2ab21b9535e7688e531e4a46a477354cda55606b2909c18724265152a64c0cd018e38a2a30d4611b2203146905439a872394aa62c1830afd52fe18b86e9050952be01894aea97322dc16854b5806e00fc229549f811a015e05c949f00ad246e12d891aa967141ca2a54b19f823ee42688e9ca95b))) (q (ReplayFast.packedGroup 6 0x32e600691c8991700349df4c21801a32e20efc00d03bd296e0068a5a916f003445b417b801a05ea600c00d26752fe60069194979b00348b24bbd801a471a5dac00d23b52c1600691aa951f00348814a7d801a434232bc00d0cad174600685d08037003400d49a7a4222a3a4c1d5111b21252674589438c42560a3b6d0130eda3f9a4a0c2291efa3d740f88d56927f089449f8d8903ca359a49fc1fd03ce3ed249ed2e1245524ee49d82251a2a07f470f493b9a0e37840f88de4926b07cc6f04933926607fc8ce49339eaa07cc7ba4331a0560cc47c2492f912253da490d0831f9e07cc81f491ba0ba08a471e4891912208941148dea923324647c294671fe1246648c8217044a404a48ccf9b043e3daa485cfe71216404a489d0131fe208a4705490b83e63eb2231ce8108c524267c58fa1043e3dc2482c5bd0b7e085400781e091fb08941148de491e708cc4864483892e120a474c7130f41238ea5b83c891bf15043a748dd8a0e14348a548db813e028446948d78d623b6246acca924c23122469c00d2556426a452c09126b522467cc82231c7d204e01d8035101737249d447cd9e4608a46eb4751804e03d2336cafb0cca2ba22e7c533187224141f28da08b9b173c2e6848109162ef22e7c48d093212845d945cd979a125c5da45c38a021444200843908050e2e0b99342870f1d0c3cd433b83660ccca0682af8b0606cc9f74281813a125c06b4045915a204a00cc55f27f1005e00693b68027407490c916703990036009800d274624f2009c00d1b5a14c44978903001a36b4298892f070e3144469801310da23f44744013855e250a006c013008a1d442e1800d0b9a005c00985cd0b8619bc45240178cda2c1419d4013855e0a043d087cd126624ec1578943127a173c2e18703008a0e1c006838b0032005c009930127ee1a3c9a5892f2332468c1c792af01ce1b2c4a08e931e7a087c77d47cdab260abc3d08281850224f23b6c72b20350a06140893b055e250c0229593126656549cf886d107e1db4256892f112223a23b6d58d00890a0614082af0f2d0a062e685c30f1619bc3b68095013a0a04499476d92761e2c49f85cd0b8619bc2bc82af1286011412f84a1273e21bc44b876d26fa129449789a70cf24dc405291fa8edb097c2e685c30cde173c1578703001a005c0518cc71c1a39143e6837b0e56387a3a8c4af2b19167e18d93ec8993025464842f185e20a12199c16b03664c2a157c2af127a1e3c26442af855e13243c18948855f1324022959109c624cc3a884c9055e4c0446e42af8b3e166c157800d002613243b6807b06660e1c405806d071e34ec98081be90171324497876d808a0e1c5fc47518b3e0ccc49085270656260c53e88c70eda19e48cc937108f6029448985a48b3f0abc469433b839a0cea140c58905011326199800d0b8607342e685c30cde0cec58285cd0b8619bc452800d0032005c009937718410cce405800d0b9a006400b80130b3e132405189a918421e1c17f8791244a2344663833311be559446d4333927e097cab28fff11e60ccc49a44c9801a006400b8013184213243c38387008a16242cf90bb0f260cdca0b44c98f2606c4264459f8b9a170c33a95930cdd13260068019002e004c9a580a912790abe1578387008a0e2c2e685c309921624140844d095219ba264c2af0b9a170c33a8c8b0677202c48642af86022c141578589008a1654600800d0202322c34942af808a2c142c485950992170c0bf82af23324df434787ac855f01142ca8c01070e314419d8b050a82566c0dc84c9071651543a8817f0b12025423d84a92b3a2354157927b014a4e54490891b0b3e1f7c485459f9236167c3ef89088b3f146c2bc859e91ab06e41c38c512376235c49e90ed11aa2374471851b0af2395246bc91900d2235a48dc25f1235567602285412b36165460085cf00320a149bbd3770f39566e0dd9122ab2f0a1414f45a3aade168aacac93d092e24caac9c0452b2312a4ac6c68f2331562e20786510895561e62881030b0e131c2cb81710eba4bcc0c95351a7163f52569c20d02021624341935115a54e2e37e92e10545483e092938a8a9b062c2a6920ea6474c8c84e540d806a05d293cc3470f46471a247c48f24f14fc69f8934312214b1e15194df27b1483e0509358866307947de430d86620c34963508f848211e2844c27505ea483a80ad56f22b5403e107940c9fa706cc0afc35102bd39a61298e690d5136ae1f283ef0a2d18a60f98628991f3f4c0f38daa8d5f1abc80590130d424052357c6af0d561a9480c46afa01e4032354cc8f0d521abc8474e698d4e1ac4844447da14211f25afca1701322d7a6ddc5250e6136c66dd8db1045239a26ddc225044636ea6e4cdc9044a088c6ed4dc99b9208a476d5325881e11428d6c525091219ec8d64b8d86f60df45c68c0ba64a085c60553259d9a087c76d491584be24526c3cdcd1ba2085c6e441078a6a041a5c6cb8d2465249e9928fdc8d232434044821513261a448e54547a1f2151a424c6450102276a405c23304624dc2083c10710910da62ae836883ab07546c382a28a93152440548ff924e23faac1c62317592f565fb8005178d2e8e099806b17a923fe47f8ba309262ef2277c1d909dd463e1758b33231d560604c8a02aaff4fec97b4af995f22902a92cb432a4a) (q (ReplayFast.packedGroup 6 0x15bc2b886c525e62432231c4af0fba1e3c3c4859b134a510c2318f650656001453c48bf8b66160c25787dd0d1e08c43c7834b016e090405a808d0b361b642c78653220a05c47d388bf0cc20704543c9a52a2e001457745b38b0612bc3ee868f04621e3c1a580b7048202d404687890b661b6432991050f2a05c47d388730cc222fc53fc9b904b6259c2498a9292cf2a2c4f28a87117a259a4dcca6d092629ba45fc40d0cd6322a2d9c34b04621a3c6d18a7f0b66085c10d86c5019a36522d9ca7f13721b1434782310696368c22b88bf0b6635dc522c2251ad922fe7fa8225203116ce0f380210d3a51ec52287ef0b6622fa53fc68f04620d2c6d189b9095e1f743c784570d3a29fc6a38f6f008618143ca86c51eda192c33f8a45111a07c43d48f61194e075a53fc68f04620d2c6d189b908ae1a7453f8d4d1f1207b4522864b0d8a3e1a6d1c4af0fba368c362890c9b4700b4abf953c94ff087c36280cd1aad26e61a58231048226e453f8da31eaa3d4410f86c51eb9368e6d18fa5044a1b147d64da3842e086c3628fbe94ff3eac7ad82171f7926e62c184af0d1e08c43c7834b016e090405a808d0b36186c36c910502e23e9c439866114fe3e4c6d183d1137227927d3c653095e1f747d392f90be24fec33a4fa782e2160c25787dd1a7654f40c9930b25aa16ac8574a7f8c3621cc3308f931b460e341e88d3b14fd3e4e6a280cd1ea1368e6d18fa71f4a477c9b94da3842e08647dc91df1bf1361e82982171f2530866108d87043a507a610cd871dee088c7664b3581f6042c00b468787862cd21a5c4af04621a3c046834b220a1e3c36c8cc7048209144e685c50826190a1a5c4af0d1e08c466380b5011a0844610834b0cea0844257868f0462331c1228da30aba47d4343827d0ba1368e3478231095e1b64a6f808d016a30841a58211198e09146d1856f267e0a3c9358a0d002d49ae01d803f24d6239441e8bbb295a02747b8849317413dc671f821f1c11368e25781711915331e2f98da286974a842c0834b081a14141e185f3089a437401f8f70984300dca83817b0b023084663910b1a75128e20e83d309454c0604280550035433668090cd0f49459e43387f710c218042ec83d511965594315430b8a020c2a680d0cd1a0118263049166a56f09d4179829a9baf1c5c46f460b8bd2182a677cf231bae088c76b4ced99da33bc28b52af883e4c7a6c2c3d507a236125e4cbbb092e12045e45017818a02fc6844db38186405a57ecafd019a36ca72fc49717752dd66e080bf1c912da672f8b6904023d8258cc0ff179a470471e443d8b2a2c62217c43d085d2da61038e5e96cf3bf46eb80bd1cad2d7624b8b7490f72d9c5ae887a96cf125c24c8bec96bb4abc5b393fb09422d725b3cb6716d14abe5f68b5b27f62d9a92fcbb523ed46ce250849d14492d9e250848d16cd462e7258d3101863b5a8aec231045e244288ac6510be219d2474c8e926c51a5e2938696a037039400d5017a19a2bf405d8e089cd308540bbc1771fcd1ade80d90110d56405a357c6b728561692354c6af1cd21ab435450dfa21207346d1c5ed0db1134e8ae84d291b705ac46d935a97b307c47d24709855e1c241994bc3a13a2eea4d3c53328451c261a68a5a8df72fb43848a3f055e1bec199470997da06f42c18793032e1c242d784ff0a6e269c5f9955d175216345eb91b30492437a4d3cbed0e121f744ea470997da368c002870913aa2f040de8101134e028464849a78b0606f40c78573031614ec17e846702b51c265f68da3000a1c245e084b117511c265f68da30b1a044c4d384a717b21c2492f8a98934f044c002819717861c2492f89a69b471e4c5f949179c4a381448b821f222a38da37dc34314b5173e2a082fb024a05748c587130b2e131c2c392b5020e173c8e086fb015629f48d28b051b45022e0c4808a99cb28fc8608a3f19ca47943d050e38142438a1b7c25b06dd4aae080938b04f21a2a93dd09115f549e607f80f726854986014931ea4ab3a2c3a750ff863643fa926c919088250da91ec2af0d013ede7db8d8d209241345b7904ea44b0ffc25987a0a4230a4c14a84e4a3f7087c7204a6791f627c4ab78ab722b6299a178c17102da0bc24b4d25512d1478613a829ca3b7097c55751d592da29441718aaaa39302644f74dcd9b9a087c6ed5199aa822bba6e3d02d0e564192472d19911ca087410f8e3b1c8a13446e348e5a68e08a447251b5853217dc8da51c7845241d28dad4dd02ad455e1658455051a455a8d5cb7901454676071831527714666a448dc304423b0c82b84d120d946560c49566a2df417c7c1821b1fdd0c360b4830c83fb04dc0fe94d900e5302e6058f271da2086c77b51678cb21742569c717116e0b4a006c00d15a51536006854ca2cb003493c500f801a403a277c00d09dd1fd600687f4880b0034202468b801a1a2a2c8c00d0b21440e0069480a1c700349ac41d9801a076286ec00d28a54346006924ca027003486e4fe7801a533245ac00d1169058600681609f1700348b74f71801a47827b5c00d256d214e00688529cc700347314e8b801a46d26dcc00d1b71395600693449273003449c4e3d801a47526e4c00d2555119e00684669b5b00348714153801a054a58dc00d16352cb60068b2c8837003420d4d3b801a48f2663c00d26d5) (ReplayFast.packedGroup 6 0x1e243ca878f08321a7433586cd0d8a50dc0ef8081021e042c3eb83b1120252143238305133e128c4cc82b304b63f820efc6cd0d8a1aec334866b25de160425a859327f62c0421981df16f245341f2804f28b652141288cb90622141c30c41df8d764fec36686c5096a164c20185c30a0a527c54340b9a5de12d42c082b9058e0e940be81b30f2a1e3c34e80b903be19ac33486bb0d9a1b149fd9531160210cc1cf9485011a36da1cfc59319720efc201914d009e0c445bc945b04a1077e2c08451089e2434208840f21ee0e7c1ce822f267e1a1c0ef899f283902e625a858105720b1c3ca878f0d3a020405c8451121a43dc118822d045e4cfc34388552982267a05cc4b501024bbc2c082b9058e06cc3c4879508321a7433586cd0d8a51946db808d04820914a42834b0172001c2a387292a462664a21832b1349151e4dd83b0874b1a0c0c981710efe1b34a4242c7a1f2113c22691090ae2221a15cd2ef03661e2425a87950b021e3c20c869d013e060c3188081057243e487d854729f253a422590bb0b7a17042fb8569074a205c30e8a5f04d6267c13a82c71b1e34b46c989831b3213443958b9e858f164c4b586b928fe0b1ca5881f10dc1205e87d85bf060a191c8a743a58ad2151c87c8593194e191c4cf83a48c8f09d432343a5994e020418287230c3a015c18783a51a56360c6c58d810d8f13449e743a5810225ac1d28e79018640d21d2c2b3208a134475a42b39b0a232c5138bb105662b9215cd2ef02fe060c050809f0f121e542c0878f0b260ae42638b0d074a216c97986c70516205c18290dd116e202240bc6e3284d1b1e97781830572216c0bf8581161a164c26392f30dc61e24a2b82bb862e509a15cd2ef03060aec15182bb057219ac2e085bd096a18c404092ef0306028404f81b30f121e542c0878f08321a742c9934d0d8e0a6c45a90bb04d615a440b899f0e46305402b860b10aa21446a582251b112146a2189a510a229244b0930f1499205e135808104ea329c0ec860b0e521b86a2189a5102e1d9c52e42bb857217042df85bd0c624bbc0c180a1013e12d43ca85810f1e0c1415d934d051622d410a8647868e4cfa15dc5bf187e0a8215cc63125de05fc0c180a1013e02540d98789096a1e542c0878f0b260ec47af883d060a31f467c844b003215a420792bd0c8e0a8497382bb057217445ab801a8c8f0c1416b86ed21521b1c381828b0dc222dc16a831f192e094c5de86468e53363c6c98d6113060eec6a646478e520db441187bd0c8e28d4513940b12b9191e3238bad13b24c3c5ed46478c8e43945a34ca78e520c6c5088b43132a2cbc2c68b1e992f091c36c4c7da5de05fc0c1809f0f1e164c3348c3f054233dc38186e3229530fe13a821494bf02048138d7f205e2d8c75746318f2a4bbc0bf8593096a060ca018a5f0c62160461f90f9073a1e3c4618f5e8c63297c2c992ef0306500c0bf809f0f2a1e3c31b863129d24374a2a90f7177a0c147af4a5f8b2612d49778183280631f42c08569089643e452f86d319172d9c6388c899912087c63c4b6796ce085c1128cb296cf337c10d8ca294bf027c05084cd0b2612d49778183280631f400d85050806551c0278569096a14142398581089643e41ce84cb0a0e0f2c97781b30f121e5434e8a5f046618641178f8b16ce41cc6458c351906323463c845906362cba645cc8b187730ec64a91a919b1322e18d822514222cbc0568c4494bf12d452f4c7d980e1b141fd8505187f0ffc1fd926d0a2222e24cfcda9130a26244cf4b7ba1ee5152461c0a1011220f4182913f116e0fec461839d21ba4bca5b3c5050a0e14246768c3f18fa46a464b499f90ee267a47acb6711ea36bc0658e4e91eb03145bd48f196aa2d844788a7b269e23d257ed0bf1aba1672522ca450f4a433457e4c2397f21baa57ed0171a3d2bbe0379364950f29140e090171a02347a41acd471ae234a46bc8d7503920f4441a88aa88c7118c8064a459b662bf222bd2d51f9a01ea1a5c4570d1e12bc1a592a70fba1e543c7916324921e242cd8081150e29fc0e048bf821603ec00d48559afe52f40618e76907b46f418244578696492425787dd0d1e02043ca878f08ea19742b8855d08ee0f0c1e285050a2613fc8b1859321ee115c3218bbd0cea54ac182860b2a0e308c0e64457895e1a3c1a5847521ee49243ee80810f2a1e3c20a856f08ee0f1422b86d30d9a08b4117933f0d0e283400d81cb0c1750ec499860b127e07d41048f528d0f09d4182460b927e50ec6a581f31a89115e257868f069611d487b92490fba349404085710aba11dc1e285050a2613fc8b18593198e115c439823f2a5616ce13a933e8947352c10b8d6a88af12bc3478cc70fba02043c784570b261a7487086c50c16358c48681830b66128c2eec5dd0d0e29146a346878436087c6a645dd9aee355c10b8d94894725ac25180cd268d128e2cd84a31ece086c10f8f808947128c42a85dc8b6702040e0916f12d6420410f8463844a3da21a5c68f095e023405a8245048208c41a5878f0fba160c2d988bf1b4620f43ca84631f62524c1828215166a09d40b8933f054217a464544638d1e08c41a58583117e368c41e85b3095e070405b8245011a160c257878f292608540b8846325421a1c69d4463895e1f742319516907b164c993883d0ad2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x250e814903f044a3de2198c22d04ce0dfc1bd8943129224cc1989527227525261bd837f04ce08b44a189491d9e089481f8fb52a4e07a4a5d494986f60dfc133822d128625247f295271dad252611281ff03ca52eca938fce8c4331ac48045a78c42169a4a1d151127e3b3c41ececb03e234c2357c8552a351886116826706fe0dec7f2880b0c8a546c0868035265d169e242826706ba169c17b8aae8b4f0dfc1bd8375090a202c118891111f6546c01c801d046608b412985a70a4a48c476d8eef1cb63d3479e86af0bb22f9a2d3ca9110161994a8d953d1e32215401a954312e11216119822d04ce0dd41bf837b06ba166c3c687930df6169c41e84850c423cac76d8eef29963ccc2d4c2ab03a3074417644858b52099c3c6859b0df61e4c1bf8253108e448c5448a9d156a121455c483d8b361bec9828645213e3d0411289491f2d169e133878d0b361bec3c98233045a0dfc1bd85a7107a4c14322483d925e427c8e289212a7a089442389431f2d169e3c9822d04ce0dfc1bd85a71fca549c322957d22a2211c41e86e102e2453a4c1d4bb066208947bd496787ee549c39c94a492c316342a08105286607346eb88df0b7a44ba4aac18b26b600bc53e495184ce19ca480c58921c624024a2c5f3245518863ca87250c4225141bd837f0ce622cca8d8583007200d458691f112a122ce459941c928b1e544a246218f2a18844a2c1bd0ce6302a49ecdef03ca37f2310c7950b361e3437d867306fe1c942c1893d128a503c0c8823302de250410a86652afa2a4c31085e292a354fc8a7493d8f1a1e541bf86730b361bec2c189450e4a503c0c8818b02de08542df85cb2afa4ab42f1872b0d3e24f24a2c58306fe0b5c39286e12a3602240b8818100720854586953e9283390c83582231f3d24f67d08e45044641b249dca5b055d240653e819091fb38bc6f882171c1d22ce47e8e1f04463df2457c83d22a1224632989a8910f36c4a824877802a002c051485b889247c242ac02d006a055a41ec93b127e250240bc47f24e92026194836d103a20948bf919b27be45ea3fcc25b242d1f5e19592df103a294a22bc04b08ad1dae16d91d88e5308c496b46e1831e55e40c845cf8206173a338c72b209919a6921836c8c8f0b6c08a91e68387070c0eb455582260cac1b691eb103a20842aa917f0f9e4a743b546319a5e4dfa2e1c29312790ee624383b8896b161c25a45b3a4663c422c6c2952369151e1a3908885771ba415d452b86025252275c6e50ba1139e0c394ee896b30e427344af8a1a3daa251c11306560b9412a836d23d62074410855522fe1f3c3b584eb027d0afe257834b0f1e128c22882bf0b3612d419580050a562f6a25ac0b90f1e166c3ee92eb0696024c5208a3505d2027412d8481096912be25180b90b5a12ba25ac21101721e3c2cd873525d605c42c18593096a4804a9e80390382266c297d25907fe18dc65c44b5832638247148e1b05261b3444844af82e2160ca6944a388a2128c15f878f017212bc5a1894501721e3c15f84a3148212be2cd92eb05d245c42cd80051421128e15f878f01721f74a2286c1095e1b5c22881bb14ee1fe429d876506ba47cc340835b020246242b6816f096a3cdc79684a31d2912d62c990a92476305402b8250894713445788bcb174222cc3e88be8857f1d941ae84a30fba06ec36586d708a204048f98735247a0d6c77c8f33043e3c7a0adc56d1c0604940ac815b005a01f415f91c08947114405c8a3101721e3c251859b24ca4baa251c0b90f1e2f12228c2af066600d407d9343055e0ccc01a81b30112404a216c4f5085910ce0b581b324b50ae64c48985057236a21cfc037006252b215cc8771341093e125844b0cd6450c5de82751011092e2d990f6846b25542438950817312d43ee80b8844f017400d41199eea1b4c366950b205640b449982272756385a05cc4b50f1e16043ca80b90a6e020408c852f2216429c15c84ff2732140416380a129f253a422580190ae208d43c488af09de092c1278c3d08a1093e65386811f6d092e25a81190b020b1c050822d0486437a11ac52f0a6e442c25a8581058e53e4a7480a1214e140c27f824f073e0174125823521bd0e7e45f85ab18010ae628184ff107a0c1414382c7014253e4a74801b03b20174127830a823302e429785370a0614043ca85810f1e12d415c8171041e04641828687068e4cfc16a89010142076208cc7950572083c05c84ff0a6e020428181190866266422888bf00ba08b411f839e8867140c27f843308a316ac90d4433841e05c408580fb117e0174116823f298e1774429875f26d904662c08795017213fc15c8171042214dc04085010b2609241208231086626642ee866b08a210dc08c8cb888a316042d5940e886702e41228231073f16ac42742b9817214dc2978581096a0ae4050839f229e43dc2df8670873f0ae404f9104857302e429b852f0b0212d43eb9105056743dc22841df83ea398205cc2b925de06cc3c484b50f2a16043c7869d058e0e94073817d0172077c9378451089e243420890f7007a094c3698231045a08bc2f1933f01be1a1c00d82b3010201341e5839d22ca267c47e8e7b1f6a46a47be42b3a826182c159896514da278c19c8a708567259c55a897313e6163454e41df81724bbc25a858105720b1c1d2817d0366) (ReplayFast.packedGroup 6 0x2adc47d89f112fe295241ac33d106928ae2638c870f16509a4e5c2fd225a0df461049c7813a26fa4abc9c712ae02644e5499f982e085c60748fd9be650dc395837d0d631ac49278223043a3d82358ce011c2e085c6f246a591fa1a9410e86b10d4e4182352c9510d4a3fd41118f6e92a33fbc1118f6891fb23f435386a525a520d614e830f20391dc67fe90030e563f7a17ec9512af2194c4cf94f925ba19d42f782fd06fa28aa17ed53d133e450c0b886530cea17bc5ce85f10bce174c3398e8115ae53e48fa86bb0d96288417e8251056e078217ec089030e47d4051824110e600741ff82fd0ee23024a8b896b1dfa361c1c78a888ee321cc1ff877103921f8c3f4887d10664e4410b8ee1106a51ec78147719a621dc44b54a2b831e0bc415049e7805a06e48d5499f933e01748968ad70c9926862458a2a933f17bc54f499b83ba18620dac209036925be33a85870ca11eb64b787ac931325bc0c0936092df11243394671814219c241ec9e712a60bac5174727810a027c9f34671813e006a2d4cc69189e089462e44ff9f2238dc111904e86ff23fc96185cc86f71aac352894086eb41443389024868340cc83b81f31f890746720872b1c89073e79982291ba501761ba837f04ce017423d883d046608c42d481d1039e43e4227801921f616242df844b229e15c461e91f083a311ec2e690bf11fd073e41e8267039e074457d822d06f60dd42d4837f101602240508ad3116e0d043cb41d186f60dfc2d48949045a099c02e883d039e074427f837504a64f141128ed305563b2a2d4c26700ba20f40e781d1045a0dfc1bd8653234226220e8cbed150a204a0e7c83d00ba11ec1bf81cf0d4207441198231017e030c24684a11bba350c5e8802d15f9073e41e805d045a099c1bf837b0b521234250849f039e2a0c3938a96839f0dec1bf8267045a017423d84ff039e513c4b741cf845a0dfc1bd81cf13131e347f2496f9fca43e4a1883fe8b53204c33984ff9e323bbc2d484ff03ca537c76d483d84ce0cc402e847b06fe20f411982311a4920f62468499093e5582409ce7517da126454647c7917249b22d3c3c5016a11ca02ec37f00ba169c3c6c5f30df5169e2d3805d045a099c1bf837b1fca1e342f885d3046608c43e3917d0ce620462c4880da6b6503c0b791048f8f3d0c72b8ed71dd6512479c478d80ba099c88846fb85da07322d3c05d04ce513a242cd931afe07cc6b042cd9e723bac4658f3e839f099c1e79182820b0404ac4405d86fe0b3402e81cf0df60dec2c68105039a17b4116837522ae099c11985a90f1a12141bf837b0b4d1e3679282291bb11bee02e837f06f60b342c68105039a1704116837522ae1e3437d91768f1b47342c4953c8df706040b8816d2b2d0b3602e81cf045a0dd41bf837b0599139645c80788707332c0f98c9c8663166c3c686fa859b43e41338331006e43ec87e94e90b7e174c2d482332a3602248a78589059a47c414688bf008213947728f131e2a3c5c78e8f071e3618041c182ad0db6192c0e144e5a1f212147928eed1e763d247868f4b09ca0e0c32586050db6070a242c1f31dce1214778869f15f50cc687c818b23a2204c14681cd059617b4310833128360b7c33646218b4e3c622d9c2150b7e172c00945a986623c622d3cf110452373a27fcf191dde07c46a043319dde07cc7a342ed807600dc0c541cf80ba0dfc0e7829921fa062a0e7c37b06fe01740e7822d04ce0dd41768813051a07342f6833089cb12141558f0886630b2c5588ab514ae4b8c1198dff0d3e3bb478b82a91e190bb687c829f05da3c647998f3d1dde3d3c74b82ab09a2295c553845509c90bb655890f924620bb45538e93045236f487d85bf0b120cc2176c58508b5073e392805d045a0dd41bf837b04a60d740e785b31dce4f14119823105da3ca472994ab1019073e39281cf1e323b94119823104523c6c7288dcf008e53a478b869f1bbd073e13381cf090a0aac799823304523cd46e994e91f462ac2242cee91dd63bbc15382291dc6372c87d9507051a16fc21f8331a3e2453a0e7c72506ba0bb4406887d039e3bbc1148dcb006e02245698a56839f073c3e380470c0a074611982311cb90176116837506fe0dec1ae8233046201743928949066207442428ed31dba392c76582ab1022520a242c35d044a3ccc2d48eee83a308b41ba837f06f6094c1ae8ee7278a0744768433186f60dfc4a4822d06620dec116837f1fca230440583f7010201741bf837b0d5e21542a0862102022c8202ec37f00ba202a198d151127e20f202ec5a7090a08c4119822d04ce0dfc050833100ba13fc03e8335118113fe1e588c10876549c27f8edb1cb63d3479e8eef1e8e1764a2444ff89fe3b747258ecb1db2520ca2e88cc89ff08947928ee71e52394c34f91a880bb08c41bf85a7090a08cc11682670ac6262427f805d118210ecaa9833491833b5c7a082251e4513fe11682310112169c0508227090a0dec1bf83310ac626242c4823304ce29f460084ff130a43d2113c5090a0a133411344ff8142022421a94090862037c0e083ff0036017471e88c112dd017627f850300b926260508589011208c4116826706fe1914abe914f23e226244c28435281210c406f801b227e4a4ca3649898a121334a36801a930b05c4563857492933b3c78c82251e21)) (q (ReplayFast.packedGroup 6 0x43eca6e81cd007643e427f8267045e1e0c3c786d709c608c41198009037e538ca028b250a06145408b91f5051e534208bc267152208b411786cd0b661bb408b86d31f6e28242c6896b111e04dc42c458d83821214388411786be0c6c3b381171b3514ce91b851511bd13fe31d8d3c82c31bec0b041cf839e3c7a0b0c6cd02c2202a181c4ff060608a41128de88607540c7bf4161821255e4084887727720a8c14d86e5252a1c0c90d86850d9a099c11686af04221744745862f0c320efc7f283c309722304388847c82131b34299830321f61624050810902fe060434941098d9a14cc0848303013e02842c490fb0dee27840b0878322ba060c6e4858d099a501c90247118e2229442458a4c8e230b6c4b9458d92724ee20b0c303013e02842c4854521f61bdc05c89e104ce06fc34985a901f608cc116801b0f0648140b084af0e21151618190fb0dee27842c481010142027c14d86930f0605fc2a290f7284e4c842ba45458d0a162413d8f8b001a12bca638710860727841fe83030b12040414d919d03250c0e118822f0172099c43c858929c60a44405817d037e0c6459290f706050ff687c86d7089d042629986cd04ce0ae41fe810921f20a642a2858c821302e4133879b02121a341178f0f0f021c0c36b8bb50b0a4c921fec2b913c243ec08483fd1ebe0a6c263858526d21c640b892f28e330a449908f5f277216149b4816d228d04262af86e30e06042429a940326d2515c18b828501c24e72299d2190a661ba418b80128a67486438c853321f60a8c8638233045a022401a85b30036084413e8e8b0ba21c46317956c8a671c6436b86cd089e1dfc87c82a3007a1b4c38883b10a6616143a784af05651c4629e928124aa1c4410880128a8b16242a247198172099c3cd822f04661e0438c871d1f16004a580d0fb15ef04041514ad98c322fe251ec329064e28dc2458a3c95a727f457b4ad193d22b442458a5095a30ca419389f4958f409481982251eed2a960448aa5129306fc4a44aa5964a02846e44a9188fa2a02546ca7500d2278a542c49701ae1ef443784f6926b24d46f64a81810226640e04a77a1422e5a52fd52914e92976119887294ab46bc10081e91ac1272e7ae8f9b03ea355a440c881105a027444c432d9396320450e832d15b1292683288cb20ad27967dd905316de41724e5cc81162127064e08ad090330b7c4ea47678ece20624cfcd6d17b23f724b8cfed1ada3fc44658fa4906b20d4a98821d044631c23b3c76718e521664d886f580de25ca302c9e5015a2a022adc93b066512ee025801a88f315b4210c8b914f90b462a082fb0e2e4e2c092923729ba4ada0ebc05d098e0e0c88585690ab60b440eb803708422e1c05192f1089510860eb8037045a0224118822683af15b42ad81930076131c1c1910b03ae0b4430285690ab6114c5dd8421099a12ec3fa856905a2156c26383832216114c0eb8bbb0842181425d8505046611e2302c4c70ad2156c2298bbb0dae10862108c251856107461342d1928a17cc4b841d783ae53e4598894503af075c146856d0ab6064c0eb828f0ad6141c11989cb061e1e044e58089045a141c27d885929d21d3c01b83830ada156c11882270102063c39a81b90f35075e1688cbf0ab6267c2b68cdf032608b464e885919960a6437a82a9046608c467e8c450c0a011c0eb87ef0ffe44cc117830919e10b4611685070a12216416885690ab6131c1c1910b133e114c5248a5514ba0aa452f822919a2108c5744a5f898e0e0c8858c252a122ba252ecc1d0452330252accbd0452306a524cc950452304a4cfc99f139528aea8e8986939700dc1168089229e08c42df94dd044d216642c8037039a0a1c2df914f133f15b42b58bfc90b315b42ad946e870743e41c146f5985a08a467f46d58ada156c0c843fd82020ae21c1c859051a0a64149850509f61bd42009431133e13ec42c829305320a3437a85070e9e0ff436a8383045233446738cc119b2108c395822d152207cc64a438390b20a4c14c828d133e1bd411683828deb17b490c438390b20a4c665828d197e327415485070a120b4414c84fb0e9e324c67d838314a91b5642c8299133e1bd4146829307fa141c2848c2d183630746128c2b045a0b4460982a90cda2ba4940841d15fe309c39586d51851267e37a8859128a267c60f8c2b043e305a4cfc99f18a6328a4cfc21d045232ca4b8d0fb1661216659886f5aa0e0ff62b6855b12e2064ca7483fd088200dc4b884b109660f2c2b6856b098e133428285070a12156c27d840111c602240c7801b00ea43ec2df85f7229e216449c81bf13520c6414382750e9e267c37a8c4d1946330466c8a4f040a2a924cfc50709f61d3c6598ccb192633ec10291da8deb131c10f88d5189232a464f8a4f0de925c62b4855b128a114ca7484fb07fa12cc14985690ab625142298183013e0a3414c88e3007612c426685050a0e10043a791030b66555ca1e879a91c7017413443fd8a0a13ec1fe94df07f502c64b88aab016227c217ec67304ce0bf241ac99f2a610bf64e5865305fa4b7433986750be6179c2f786b1182250dc6f982a30e5620d41c081bd037206c40c287910f16238c8828a2b16f206d453348e38ca619d42f986b10bde37cc2f394370e563a048f088e2945f4abc7c048e392fe238c0da497f92e2) (q (ReplayFast.packedGroup 6 0x8cc2c6840f110e24bc87b92b30f12165c369822d02320a8c15082850016038c8558575262e1dcc20186ae881f04642bf81cd0076002c00494dd0da643e41ff86cd01de113c3c48231045e04cc133825321ee08544c992b30b96369c14285010a2a057416b8295242247b4207844f1c2a107c35fc8f106362cec31886be883f107c75f457f82321f742bf46f39a4e045a35fc5a310ea209c1b688f0883f417c82986f320c5103e5e4867f02c3107c6e140ef845e1b0c08c86d70fba15fc077858d02c228842cb875b1b4e141c04490f72a7a2f34a2a935682c31b0c08c86d70fba15fc2c6914e81df046436b87dd0afe1b0c2c685890142046436b87dd0afe165c3b286d30d8643ec366813304ce1a748a785c50b961924207875b116a08bc118822d1b4e11d4283950d28aa06040b68a7d0a9a0a1402083b1099e1c440b086bf01de1f043fe871d044a41d4764871920451c7674d8f8d1ee61c6618482ad100103be38c8e9b1ee6036c0774719844a1d4476446bf9eb208947e741618d3a058482e90610d7e3eea388c67f1e4a3ca47738ed10d7f07a444946af84ce189c33fca770ccf0c6c597848b1675189e69395110c091636108925e8aff00742a2c2670f35088e769822520fa3f147448d9f282241d20efc43b286905f6a638cb88233099c00e82b9060a1b34084c6d3046208b408488b321f2537405dc0bb02323ebc8158cd31afe232c81340bb9c3e39ec05d8d88823308a46868df71c3a2dbc70c4109846208bc11986d304ce1b5c87d8089023204241ff817d0172546c01a857f1ebd05f64a4879b164a4e2428a89931b4d0426084943482332ca4084c0b91549007600e81df0f1e0424129801d0f06138c52b8aad154e1abc55c401d8dae00740e3810902320c0436686d311662c0411685452a7a182a08cc01d13c204240be811884032ca4223953882fb088c11281c70d9a1b4c0a38081045a14f40be81e91f6a32746fe873b0f8d05f604090430bc633ec39d953928a236aa0a3c225045a323c10081e91acd046600e81c702120464369858d0e761b4c00e89e10d3a02041168147079654e411e9451187636aa0a3cb790d9a1e3c00e81c704ce202c0a3822f046206fc085817d1fcd16361168d26803b1e3c00e44ff8786048200ec01d0212077c1e1c4e304a62a9c5568a570a361e0c4048ab883bf099c53d401d83be042c080810909fe007427189e104ce1b5c36686d303860204aa380790a7a492402883fb27c20f0c2c6822f15490f0e028804f0da61b5c36182670e7622e430c84cb191a320c61a8f8b08b22cbc18d8b6c83871b3436986270dae1b0c07d810b0d7e1c742fe86671a96355c3a182890c961754118822d0786356c6a4859d1a36351436d82ad08b2011c49b81c28ccf1b34369862703ea08b411c46278bc6060c76c42398da608c436b87190e39077e08484ff003a1c4411886d30472346c733822d03bd08e636b86cd0da61c7411c86bf0e4a1a7422c877f1aae3554114864b0baa17f4683867f111a222c44188650c4e199c1e583d108324c4c6a8477f81861c7611691c48d7f08b4425423984721afc52e4719818639821e1c22f045a0f0c7c7471189fe1c4418082a306020424366858d0a8a54f2388c10909fe1c6463a871d08f60a8c040853d16f2099c36687110e6e25241f2803321a11c7638c84ff02121b5c7bc471989fe1b5c0a3c0810c7614f44f086c30e861cec150871107ca00cc0a380790a2e013c26593210c323e2a388c0810c7614f4133953907f6062c28981bf0d2708bc1188b24803b27843928f7502c231e418086c30da61cec3a58f891f0a1a4c45c926d00f2379c00e8033145d1a4e7c2822d14a913fe271810921f243eca6e81cd0df600ec16384ff0d260c0414a86d711ee1c446878dc312d51c4687c86cf083f107c0648d8e883f032420f8d991a5a13445dd46cf8f4a414c75f8b6320c51a4e70b8d7f0dae032481444ff858e43e427186930f06099c12984ff0dae23c404e8bbf178e2eec57486af8a362022349c2c721f21a4c18084ff0d5d0b1e87c858903260b1c36785568d5f343412986d71c3601bc0618ba514ca2e42349d55921f2099c0df94e302d61624349831b0d5e13fc686806b10b11abe14382951bc626545658b3b00d6228c6818d111a2e2274685469396c22dfc56d88a31345163636688b287873d5c0fa8d4e82c31b5c7c1412184ce29d4245849d14be29c49208a6c822f37e471794a11c5904263c782d702c227841338109037e045c0b58783045e08c48558b250a12144c28a812b024243dc9dc8185240a15d437b86e92431048611682330422083c45f86d315b20a8a084c22f05ae05843668267021253740a4869305360c0c3c1919d046219541e18680821314ac16b81090d9a099c35790f921f607343c184ff007608cc118822d266e48dc090858d0dae1a0423b87110da63eda388c6810e22471c71a471188fa2f2418d8b3b14222b2c9d88b468d5f0b5c08486cd04ce1a4c1818233046208b43c188af0dae1b4c4978101266e48dc23b91d302422b4423e469385ae0584084887703064ee42c6c10123da08bc1e1c2d70f06150408486cd04ce084474586c30dae1b4c3a78bf90b1a5374116953d0c320c0c49783c3077e11f41af94fb15a1163616b9337045a186208bc10902c2) (ReplayFast.packedGroup 6 0x8b41178da70a0214540ae807d00820ea418e8a40875339ac38c8e828567061c2c4801d022e1b3436985fb02024ad48f6855f0aba022c09985d30b7e099c129869d045e08c41168da72566140428a82390746083c143827b0396006c020877f047a1d447118e191b8223bc96c423d926202648d188b116b508e610a867f170e248c35f4117874e022e0458451022d070e18282b90175049e018808100f212dc29b93d48117045c00e85bf04ce08f40e1808b0d861b5c36686d30f3608bc118822d0d2642aca0285030a26145409586fd0bf61d3c16b928323a6049c734900f011219fc4974127803a1b4c36686fd0bf61b5c01c83a90bc624bc09384ff139608e41148d06847307d411c412784ce0f0c4dc8a80811708f408b801d04ce1b34369879b0dfa17ec0458127069a1ca2093c117003a17042df82b3050a049c01e82a08567005410a412782d608bc72a408b84ce1e6c00e85c1022e08f436986fd0d9a17ec2bf873b0e961b5c0e185990a12144c093812b0c32545414282a1007a006c27291d32b1e022c1d685890565186600e85bd0b82045c11e86d304ce1e6c37e86cd0bf615fc28781270dae1b0c34e900f007200cc4978231110e02fc379457fa03a0a8c863803d1272140c664423d822e47b4118801d0bee099c08b879b21f215fc66185ed046608bc59285030a26145409585c30e9e275c36b939b08ee072c6e4820f0112429c11e86cf02c305845e4423d810219fc11e8a908aff007408b81cb045e4fc211ec31b0ece1e920e1d1ed022f099c08b879b0dae070a0e7d537229d070e133801d0b7e08bc0e185f3022e08f40df90f90afe073c0c58681051a4ce22bfd14f07fb0ff48f884238b12541a1fec171031230f400c86e0847b00740e185ed0bee17cc87c8117045e16f4133869d026615041fe80370602237c36b86c30a2a14441fd8423020242d411e8533030e5404a9e90bb08320aac75a904525b240da155c57f0c3241c41558fc88aff15fc843461988324b647628ea105570aac26c457fa0f60d7c53b423d8d3a099c00e85bd045e045c0e185f30bee17b41fe83010dae1b0c21190f911be14442a083fb0a2a00dc09987250ba6040485a8533030e08f4a80807d2a7a42ec02084190c321f1c38c884b07a215fc75192611fad15fe20c92d91c8e15fc302484b9fa24b6474f47c788321f1c82092d91d651f1e20c83d10f8e411c9308eb88f8f106496c84d916aa28f4758461988fa40d48188a77147a136223ec7191f963f0c736835f16da11647e34423a1f20c0446f85110a820fec28a803702661c9423e8423020214cc03e953d0082106424186af0f821f1c82b86191f711f1e01492d9263e41ba3e0cec30c323a72357d02f204e4b647574483a0d24154099810125b23b02211d02920ba412c2118fba88fb0c044b094b7030648da211c2ab03e629644ef832b148d0ff62a081330e4a00740e185ed0bee17cc87c8117045e174c2df82670d3a0ff40e583010a56237c36b86c30a220fec08086af0a661574a80807d08e20104025877f0e3a11f48318e2920be414c75f842325b111f623e8bc9296251fc155848315a51dfe3bf847d17921f041af87c7045241fc6ea8ec68f8f38cc71b8dc51c72107496c47c18ea22dd48838e228eff1f04114877f1c351f068418fcf12424b923bfc229123637ec38cc1f325c91c46aac911a8a8b52740c941c38386045c00e82670d9a1e6c37e85450cab06fc405454586022bda0e1c6cd022e00742df85bd04ce070c5fc879a8a5f45645c441c3803a14bc08b82670c1600e4a8d85450b120c040df81c28c171b4c2fd41c3803a16fc8a78171011208b4118852f05ae045c11782670dc247c495f933d117e0c1402086350bf610ec1ce88c10102070c27f8d2702422b4478f44ff803a18d40a384fe8387007431a87250ba61a747658ed903864b92297c117003a16fc133852f054600d48a7951b030616244f092bf0c16252450982b88c1705c414e82bb0b524bca297c01d022e1bf42a24117803a16fc2de82670b2602e436b87110caa045c3ee8a21165207842c1878f05721b344a194350696024ca8d914f006a05c4151852f0bd2182c53f41178caa1c4436b822f04ce1a741198231045a0d2c36688b3125e0c0c4438719017e37e46f381e5022d1c6605f835f0e3208944a0893d08b227a238ccde11be20aac4fd46558e221b5c05c801d21f217cc361871904620d2c32a871d0ea223bc70d8db51c4211645db4751845239ec05f903e8e3b40a4a8f8e168cab099c36b878f0ca91c6605c95068e231b5c133878f0fba0c12357ca8f23f2003c10a46558fba0ae230cc1f31bbd15fe26c82d9143e01a45bf44d9940602ac57a440f830e3e7200ec6d700390cb650f8b8501322dfa053c0a7142104665fb80991485038eac08afe803b03bc3668119046608bc118822d0da615fc3c4858d21ee103c959892f110e007410a8bb5001202446d386550abe449458286e10c3255640818149077e4484357401d823204042bf822f0eb6369c28885070a2a140411882330b1a43dc959840f0f121b4c11680ef0d9a046400e826701c61bb4aa28c5109b20acc86287050a221404181892f04a647b40b6832d27720b5c98b840308fa19fc6dd8d2711f5038e2bf822f0eb6369c28885070a02172c11886cd01de)))) (q (q (ReplayFast.packedGroup 6 0x21c05d80b92a0e049c116823121f2099c36b86d30752093ca898d20821302ec3c48087024e08b411790f904ce0a3c14682871d1e1e3c0418109057e02e436b86d3075249dc24283ff0475020e05d834b010e049c87c8267194e12dc0414109810e02ec05c95070b06064c0b782150b7e43e4621822f04ce04245bb8dc328fe0274583883c817708b4117808704ce02ec20f81bf06061054165828d06151056149830b8df650a40c5430384ea44648fa829323e10ace9cd830b239e0b5205dc267003a022c2df80bb037e0c0c159878305721882181c22f010e43e48a786d707f902ee043801d0bda16fc045822d046208cc87c826706061e0c9c482b9229e08545bc80ba87df17b40e6803b06c1049e87c94df024d0f164cc82bf0773510c4ba806b13650e768318ebf25b2414a18ec7f50b3904be0b58db88243028404f81d8818704041b04087863a030c044812f0242021a127d05f13ca07020a3c26716ba051c99e8a76825f04bc0618089045a08c41198087003a022c2df8597229e1b5c3ae91f70a0e1444a468477179a4d5c0069212825f1b3404380c3011208bc116953d0b1204bc09282f32952141c286824f025e021c117822d05e611548f741ab835627c2127c17f09f2092c87a41ab956e29e455587f1153504be04380c3025e314436991ed046208bc11682332a7a4cf418e826704a6007404585bf0bf6453c37686d70f060e8c8fb85010a221c1414583fb035653ec1278663073a278c4988730873b43b45418a7514a21f4454b424f93e243b455541ab8b1205c48bb81ab17b6093c5be90ed1439093e5f484d9148222a45f741ab8356088c523890713c60ee453842239512295c4f987d1153906ae0d582e709b22b1c4c18327277506ae48386252976260c11282e11382399a097c0c3046654f42c4812f003a022c2df8597229e1d748fb81710a0e4bca097c0c30112021c18e8121a41a099c3cd91ff0356264a077c1870ca2452c9094087818603bc01c8267063a1b34090808700be08bc118822d0112546c1138fe70b1206fc225856301164bcc45b8993062e1e6c38b82d481df021c090805f0da61b3436b831d0186099c34e812f045e08c411680892a364cf47f381bf01dd04be0618035025e08c418e8267037e030c361808724fa022c1ac8422825f021c0c7855d046208b436186d70d9a1b4c090805f0d3a11d4077930312220d6404540ef87fe23048c580ef0c4e394a077c415044a42da043c0c3010e15cc090805f0da61b3436b86c304ce1a740bf817102d606041178231045a453c2df864901de331409786b904463c7a097c3ff0072028c60088b728d9048636986cd0dae1b0c06182670d3a0e740978231024215c40bf817102d611d41e288c12756020411783cb29ae105476e8ed31c961164a6d412181861b341188267063a0e74097808b0da61b5c93e81bf118216a42b183c5024208b49368b2901023f940268589049e36ac1f787171185093e936804d165208bc36b824e873b099c061831d0d9a1b0c27f926d165200b40408011009a16241ce844b037e0d6472a444b8d9a16a42a2439d8f061b3436b82670ae215cc22591ff073a00722a2c22f0b2e1b4c36686c30186063ca86875d0632163497982910bf513fe1178231078a108e044817f037e316c9c48992825f022c097841f825a1a4a097c08b0da61b3418e80c304ce1a740df8231045a0f149368b29010204bc2c483cb29ae0f2c061802d0d9a08c436186d715fa08b41178563118216a404586d304ce1a7418d824b089636ac1ce87210e363e2c20a8edd1da6392c22c870b141510561128e5b1dde46a47a343c59a6234dc1128d40863b030c13380b9144211441e1926d0f121b5c369878f07520704118822d2a360d2c01c83ff14fe0c7468e82bf178e124c5cd43a98172166c1d4894f00d6278c537820b14f10ea605c859b057e2f1c4af806b13ea082c55b40c381861e2406183c30f1e0ea21e1c6d70fb90ea6061834b08a202e413383a9057e2f1c1d6848117ba28dc10589c487530ea41d6c6d70d9a24ba1d4c0c3069608c422880b90b36099c366894f110e0e942408a1904162daa1d2cb59015a285a18ec47b010226e418e8aef090e2d6218ecb4909022d2a11dca9509262a2a0a3cb5f16b5030e1168231063a08ec13386d70d9a1b4c4978655110e178c09083a5262e29540a389cb0452030c68343a58bc622cc49981f303fe3d741148934863b099c8f6816b0d9a08c493e808b06061e0c15c88b28607099c04582b38f060c1211dc6cd047508f623a855d0ae215141b4423b84ce08cc11782310dae24bc11d940508ea11dc32a855d0ae210541e28bcd032508ee11782310466099c23d823b0caa08f42c48101074908f6119822f046208ec4438303047a0acc4d08a2c85670cac19180ad064e2c8c5d98bb903564e8211ec80b04ce08cc11782310476195411e8267011648343cd423d8f06125c2408a3323462f3a11dc47b04ce47b40b58b2524fa145404591f70cce1e0c18282b90e3905860b08c910d9a0074211860a82c31b4c366808b02c2157c2c481870566045a0b0c55f0aba1a3423884750a2208ec6d34117803a17ec08092b501161e0c08b8161046208f20b0c133029e0a1c0b0841f1c2908f608091ed022e022c00e85d304ce1a7438e823d0396) (q (ReplayFast.packedGroup 6 0x26940548a82851309d4372826b0dfe500c61b87010a024f6c11a89e910a2122c8ea423580d6265c034823484cf017464581b5030e05fc33b823d062e4bcc2ba8211030606e40d881bd06ee02c4372953d0bba099c17885e909d61824307825108d2042419e8d23051201ac19f82ee867b43ac05842f1816206d40de805d1916061c0bf8677047a0c5c979953d04ce177410892130aea0ddc0dc81b106fa2464127828907fe50842348b0b0a0253f43cb426780ba1cfc3c8874115da099a144d19911f602644d241b580ba02c460586e500ba0bf42f7844908fa2b5c0c79175255902c621182fd0b12120c178805d0ca611f419e856b0aca15bc18b8993057613e434187870f160a249ad840b06ce4684358924d11fa2de40da80b0867b108c23e82fd0b120cf40c980df09090cf621182fd0b1201748a1827d09b2119c19e44d986fa3282242c3b3084611f432982fd0b12017441a8193088610bc643810b258209d413e848500ba108c23e82fd26b60df435885890816120c17888fd09fe02a428f8bed09b22aac4e782df15e5147e17e805d0f22214c55594c7079113fe21182fd0b12120c17884ff0f2213644f7881915f513fe058895b05be280227cd143062e452a26cc37d08461e441e7878705fa194c23e82bb2342136421b88dd223d136617e805d106a3044a1b920721aa10bc352433d87020c3c19e901c8907108c17e85890905121694b91a08907108ca7f847d8ae6159c2b68561062a321a178c4230f2a444c17e8581037a11f415182f1031d11f621182fd037a0174144838111222b5c452445988b255c223ad3cd15fd119e14491f1031e453c2e582f088c7426c488815f0a2a464a211cb8d0845117e3ae899288b32424112821b1fed108e02e890d08460c3c326445595f22fba225c92704064e12211c05d121a0224645867721ee453c4c985cb203a0cf4a2a838086072aa418186ad0d4641e2181c30320ed06ee2ec81ba8843149c8dc40fd81fa20da20fc4f7137d10562ae858926810f0e2938e7287532eec24b82f6873b0bec6eb430b9bfa38ec8b38d1486071a9c83e42f7a15a152c2a4418d8b12063422942ef92b226f404c895285db162447540f585124d5a011cfed00463a9ca44813701ea203c17742d986ca0d7c8018e051ff23ffc75489b71add0b5675d8d8d20a2413c82489b71c490b1e020823324ce1e82155c34d141a403a134cad11519099e98e88ff0211093e0da8b688447095c551415384a6088c33b890d047a217c0de81b104be2fb412b8153015227ba11ec08921ee264ca2a415384ae054c42f8aaf037a06c48e48bec82a7094c486953d0bba033408481532a3600e42d68aec82a7094c486953d0bba096c11e82230cee054c12d825710be2abc0de82f682a70224319863921ba515432e815321ed08f60c1817f0982243c8c4806d13a9075e0eb821b043e3e2211dc17f06322dea11ccdc91ca9088e5b38c8883af41ac10b8f9e838746eca8641bb87aa1804440862c82c317bc5da85972572321c1a7851e82b717bc8a1894724bd0566025804f24e609420abc8b705a9051e0208268824f193c3b14117822e04040dd853b0b06164c0c5818f291e4d4c0ab88550841045e093811708be06ec29d83a70b06164c080917702b63242093c127074e040439a91f32479049e0dd811723ca117c3ee86c1078614ec2c18593020245dc648856d024e056498a957a824f06ec2c191770ae632443ee86cb0786119c1768f64822f06ec2c1917719220c0485a857310aa119a084d16f08c6087c10b8f9881ff254470440bb813e4d6a045c58923f9020e871890101fe062a020c087003a17cc54f801d010e2514a7c82c70f19007604381d721f21a741178231045a020c099801d21f643f401b94e92a0e02242df85d313c2040420c8589267a47b410a817109f20834006808b00821d741d18f9d050e2cb405d8483073a1abc084905b1d0e3f041e881f30c09042639587190f824b647dc40bb8106021c00e90fb0b7e022410a820d006e43e40eb81712a0e16244f0822d09f2022c3ae8f9d165a08bc1d18287046643f43c1800d008204048f891ed04624cf405c84190ba653a409982670d3a02ec08b81470212136416c81271cf240e48188459064e28d2093d2d91d6e3ad4724845907a22e6208bc419022e0aac395847d0e32212a08bceb325b240d205dc087003a43ec2df8089042a08bc116808309f2022c1d1828703ae05c4a838589006e27843ae8f9d0eca003402094e921fa08cc34e81170176422a08bc083010e007487d85bf01120854106803721f2075c0b895070b12278411684f901161d747ce8b2d045e0e8c143823321fa1e0c08091f123da08c499e80b929d2051c26c810905b2411c8228e7d08b22e641e8903a8213088c55a40bba08242348438fd10c9607cc449401d810608c41178233010e43e41338253078647b40808c510316556416380bb003a022c2df85f70bda369c36b85010a2a144411e83fb022e05848fc823881771b5c0418087020208b427c8125045a08bc87c82f308aa52a40ae851129ba537c1fd85bf170e0852041c22d010e02ec05c95070212020c093858323f1049e14994c08213021c05d80b92a0e049c116823121f2099c00e808b0bda1e140e14083845a08bc08482cb05ea02ec3c48e8f0106) (ReplayFast.packedGroup 6 0x56c36284470172453c01a82990302060c69d817d0f360e1c39b8741017632e42858a1b29360fec53b40bb8b8e02ec0eec1dd05e109a62f490dd09d60c620cac7910f0648843c7878327c61e0c0ca8a43168e2c0c94584e317d506560ca942f1252231a0cac26909c60652134c51b0af2456c9298aca832b2bc494d8b368247048c45c815c810f0c0446f401d8082021c1b1801d032a021c134845904fa19dc645879b069e0b5415183a302e2022422f818f25e61a342c691cb0bf618dc368868719d6042409985dd06fa001ca6180cd02123d9c15a90db083a543c0f38fac86fb04cc084951b0832033415acf6725b2089213ec08701120654134801d0f36117c6458677047a43dc348919505424004008800b180221da134c01d04d209f405c819516c109f60ca801d0b36114405c8269022e253c50f820b170909a63c480b908a2166c15f8bd5148506560ca805d121906560c48ca102f906261be817c803b1e440c48041010e065400e86d90d1e1e3c3c1808924e61a24084827d03060a8415d8315048e3d940449273048619641248c8b0cee061c27392f3014217ec7348bbd037e053c439826884fb01046054195810e010416a82a2831311ec0c483ad1219062602086771916022413e874b054600d40c081891f3a065418b829c84fb0b5433b827d10ee0a8400e82a301120ad43c182bb1eca54f42ee8c8b27b20bfc1808c0b08964f0c4cc83b9065228aa13ec2a1191619dc25487830576112c605401d803a09f215ac2b5061e400213ed4e9191619dc13e8471847a302a13ed4e90c5e18d404490dd191619dc13e873d0dd6174432e83efa8aa302a1b1c18718150b66a45897285ab060c605427d8c5e18d413e94e905461ce436986771916022486e8181031246540ca865d18461742043c087121909f631a82d5039a09f401d829e85ab1b4c486427d8c6a18bc0e6803b004609f47c5402380460b4e02e81468047269c87c88e521ee008c31d8223a70601c65dd94eb013a55941118e0c804717b40e680090b6608542e286410f1e1e4438b82a524e643dc87c88e5226a269ca6f87250da24a5c3a385b1148a0fbc12082d30a2611c4011847f169a267453980710f49008e16c82d506c6267c0118d6c86170c2c720447f96e22d9423f8bba890b00b404284ba890734247038e0b22ce37d2234c50126bd119e75e8e9d1d822dbc76142259d5a3a9c1128e98889702240bf9455270e4262211c2152a9643dc8a2440b8bde4442189d3dd14850b3637585d0840354f42c48201031e05c40be82cd045e453c2df914329ba302a166c02d011254f42c4818f02e230040a38158840305f40a3820106262b0460594df02fa080418981812a7a102c14682cd01721624044945f038610c472c440baa7a05f416685890112091ca2f90f708620d3c68c4313aa7a10dc8a1831329f2326c8ca8c4f18aa085c62e4201811222fc025804f011254f40ac820104a10b361668c5487fb02247ce86c108be1e72100c1810b1205f404090c3040253e487c94dd07060ff42de8559051a12cc8dd90d484030204423858902fa302c64d843708821aec42f8c55131208044c243cf84b2242a1ddcff7044238c21c0d33f21ed0dce1128f60867f087468a4337843e08a46844331810a015a0e7cff320ca1a9c835417d80ba0cdc1c0817d0ade43dc88d8287016105f602e81cf18ae315419f8089081606240c08337070200d42ba89930cb6117c1498c0b1d9a0bf4223844108323bec77e88bf01f6169c1b983310d8a19ac77f817d07a20eec770433180ba0cc4a0b437398aa315c34e91a1079e43549e88efe866f102c02e81cf18aa315c19f80891352196c32e9194839f0cfc02e81cf06e6302ca83805d067e073c1b980890b1247c419b41cf867e022402e81cf220a0cde10a94f31815073e02e8337039e0e02166cc69043e31720e7c1cf239a03ec19f8181006a0624044805d05262e3423382ff19360bf422384370882194c65b844b059a33d4322884908462ac2166c4190d8a19ac0be80cd0599112e69b82171a61073e19f805d039e02c460582fd22862b5c1c0840b029a0e8c562808124da211c02794170d760942211cd39042e235c76b440b80ba0cfc0e78c0b06e7450c42d82fc839f0cfc02e840b06e643ec14382930b7e073a205c089070253cc4d4433f80ba0cf440882fc867b0cf47938f01043a376a19ec33d0452373219ecef70442374205dca7d017622fa178c6c50d7655b4429426783aa53e40584235989632ec2688caa83ab02c414682fd0b121a0c8fc91048163017405881b5121a194c23e82fd0bde4ae42758791215216144c841b5816206d40bf81d505fa17bc21b8653228619bc275831707661e4449290a883ab06d40c381b106fa0ddc0bf80890162017433b8c8b1eca08f418b82670142481c9c3827504f604246d681d528b6013c1288235036206f4144878b13d2122c5564289a89651c42468bec846b126c1e441d584ce028402e8677036a322c11e8377030e022418b80b1030609ec0bf93870212481c97982111eca06e40d881bd06fa1b941ae85dd05120bc40ea82350f0e43ac127891883ab01741be85dd089644fc6b283ff083607543078153127e31fc0f88f5085e3177408480a1030606e40d881bd019a3d9c1e982ef227e359499783fe85df))) (q (ReplayFast.packedGroup 6 0xc2a0ddc913090608a46bb94151f5a06ec80441e783c620bc1bf41e383c6079c9838e2883cf08a47b841e3802e403410e8e3e836b05f40c18189036a0a6a01fc17d00ba00fc1d98206807f06c402e81e717de0bfc87b826f0356083401f818303da0a7c197932103c653b411e403f84e207c40f3820d035609bc0d8805d17de0bfc27190f7046e0cbc109871709de00ec01f88e5044509c60f881e7041a06ac13781b100ba2fbc17f84e321ee453c10a823700120cbc38b90f9039a088c970931911c908de0d581e3046e08aa137c05d03e2079c5f782ff0dfa53d4147829903622fb45f781ab041a1cfc3a0826f06061aa419782cb05f2537487c824127362c2c20a87da84df06c4121927305961a0c1978917046e078a106c78717dd079e87b820d0e4a01740c488d104de079c4f6426f835605f487b872503e2453c32c865b008e1e5a0f8c17d0f161e440dc81b103e108de114821d1ffd08ae7128e05043e38da106c3b300ba05f4103c90d191608f20f8cb3b10722fc20f1c1e3002d07b601b808903b213bc16594730a0e0c420f3c58921f2114a0f1cfeb199e3334110823d1c49075671582211225073e70982211fb1071e57a89d105c62fba0d5c37702f905ce2089144826b11f427c411da7ea2ab2078cb050f3502fe29a928680f71c0c9568c36808f165ca598780804b2f34a484017802e41ac12482d31fe6097c12b801720d63a14062905f0d822ac200bc2d31fe6005c82f80250cf2032c06280cd04b60e7c7168e851b2a3c9c04284c50096537c05e86d910f61f740d9952d25ed005e00b8d9505a63fcc0608e85018e38b401280471f7e43e4a7480bf0989011e00b8d9505a63fcc0638e2d01823a140428025006e07342de81d90ea5005e1698ff3004a19e400b94df20ca073c03d8e8501e252bc7df8189008e40b2078c1b902f901ee1698679004a005ca6f81cf20ca00c403d80bd1c5a05f40dc94af25ee3efc1e583ed20ae0274000c5d9000102f60188085098a51649fd945b068606c446940478bfa01ec01281c719ba338462080470fde1fcc3fb87ff10c2206c2eb906d05323b0c14790210552036c40082710b6a16e436e8c19290e298c33e872d076e0c34078885d0ff602f411540f1826a047200bc2d30cf20094a6f81cf20ca00c47f9807b039a16fc2e985f720da3c9c00b8e8501e23efc6208c190fee371c4308ceb0796521a078c2d31fe6217c01294df0cf24dd401881cd0bee41b403d8cdf009e52bca8081dd13ae45340a883e9095a4b1c2c88bff1b8e06aa00bc04b002e551c1208245041a273205fc419149101ee1698ff300f602fc1378d94817f009403d8ff301e252bc7df81ef017d03c6012807b01e240b414a906d02660534761950721f2106496c905681e3009403d8ff3040a02fa03dc07b1d0a3fcc05e8e2c80f701ec6ca80f103aa3fca078c02500f6365407882371f7e07c4816802506f2051a078c1e3006e081c0f690651f7e0154a6191bd260102fea74906480f700941698ff304823efc0f794df20c900967c38025017e01ec0788d95009605cc118890c82e7337c671943f20ca07a40ff82d51f7d03c60fc81e7052101ee6718cdf004a02fc078890d011a3c9c03d8d95090a00b40c1953d02fe061c11e840f062e05cca48945b094a115a03dc2b51f7e0094078890d1fe602fc7c3802100f62252188d455062e08f215ac241004901ee3f787e500f610ec0f2c039261903c602e92f1017f0b4c01280bf1b2a03c44869463158903c60128f87205a03c40fb81e505233fcc11b8fbe81e3009405f8d95205a012c7c382911d86009c07882b50392179482b83f1006601f215ac02504823efc7c387e310fa0ad2078cf8705223b0c0138025017e3654025905f0cf2419484f85db0bfa2d043f387eb05461f14430862b07960f4482b80330bea0ec497c8017099e04cc06c80f0852302fc6ca829100490ad668993b48523012c59a40bf817e078e1698ff2817f033482f40259d0a0b4c7f980250182365203dd2db20ad009616980250cf20ad403d804f017e00b40448cdf19c6028c21f843104a2517c0bf8200817f3e1c1698ff300f6013c7df81e3056a0094742807511920a4203dc2b5017e009401682d30da241941b1831100f50d8e259953c862300b47f98f8703f6022400d80d902662f3476180271682009c89e42d5a62a40b215ac2d3142a3fca148d18d20ad02fe1698ff302a63c9a012ce85017e2434012805d299d00964868f8720ca00940f48290804b24341168f8720ca176c716802517ce3efa05fce851c5a02fc82f4291845a3efa13ec5e909d509be10381f920ca53a47c341d583da07520eec031296e16f40e641d584823efa0c0c3bb20d905863c1943c82b7180402382ad04de074a07fc0ff285902ee2f782990176304441a8653257219d40ad818102c20a44a0481d506221e4485486572235075605d815b02c207540be837723e905860c082990176194c2f78675106a30442c48160830302ec32992b90bde19d40ad84dd09b61b2c0ea94090899058632992b90bde321c2118b050f0642a20adc2990176194c2f786750b124ae441a8c1102b61e0c39b8423041e1bdc42981dd117d056e32985ef0cea162495c80b9255a1e6c371816081ff03fc10b821d1bd502ee32985ef081619d422084370892) (q (ReplayFast.packedGroup 6 0x564004838123ea114a034c06900b6016417f879100e2146412180b504820bf402c82ff03561e4c0ac824b21b206ea05ac06900b20bfc02d82fd0f2201c428c824321f20904453879303762bb423b407185fa01a402d805921f21e4c576881303c501a602d805905fe05f487c803129ba16f42f985f7226a06ac3c987870f220564004838123ea0a7c8ee8453029252dc0b8954716f202047f383a100d201c405a8bed15f627bc9d88ab2816b097c91895651fb63ffc1538a4a80d301a416f941b04ae242a034cafb0cda0f3a02dc05905fe05f401b90fb29ea546c0d587870f2216f42df81b90302016ca5b9547010202f4861869a80b7022401b94f521f617dc02c82ff02fa060c14f827b003606ac0c081b9036216f43c887932a3653e487c90f100b614643a98243066a1aa45f689d5015246cc5d1405b811200dca7a90fb0bee016417f817d03060a7c13d801b0f0e0aec0d58181030e05fc0dc81b10b7e16f43c887932a3601a4071805b036a02d425f819c836b094411392070d35016e3a9805b04864cd419a819d851249da071c06d05dd01660be81bd00b243e400480e302b24ecc02e81ab0f2e47d499f875d08a628340dd86990b1a4f9c0e587f481c7038c01b81b52a35038e004817d030e05c40d8818929d200dca7c805900ba1e5c2cb875d2a36038c0ce8bed015228fa0cec259207a327c7ce40e3806e0024a8d90fb0b8243e42fb925102fa060c0ce81b90362071c07180a92aed06d60be81b1036a002202cc189039e00240d581e703a2060402080588303446410781d880b306ac0e780090f16079c0e881cd0be605f40f681b9036201640c08059039e00240f381d102fa06c4a8d81b593e602a45564181a1f247e489a81f112d225fc8d189f280b306ac0e780090f16079c0e881cd0bda17cc2de817d037206c4183869d00b206d428c89e702b2095c0c041b5a96e0784a348a21226a095c0da40598356073c004878b03ce07440e685f302fa07b487c8171037206c469d820703e2095c02c41f182e2060c97d8c3c80b343e492884550b7a078402c85ed0be6170487c876d048607c41098cc7149e12cc46a82350a8648ba103c1cf001243e40be81e703da05c469d81ab0f1607440e685ed0be617042de9251037206c428c95470102094425992e90cf2060c103820d21f2095c10982e105d625f44a6819f1301084e7f08fe90d8e3a92106c17d039e06c40dc81e7035607440e685f30bda1e2c23a8207868211540f8c375043e1dc20f6c009030e06140ac871106e20a7a0f3c1cf001217dc147829921f606ac38841b5836a244a0e8c0370076056414f41cf837a05f205ec0bd04a1060689a891303a20604114822b1c221cac23a41818baa073c7d2818122661cac40288610c5107463b6845482b30a3c146800904ea01740d58267062a05643c589bb03262d3c2c4933311ca2eec04e93cf045506d6104801282b306d43cb81590ef20924004805d04ce0c540d5828d032616242ae94fd097a079a0acc1b50f2e002402e8267062e0c540d5828f050e0a343c085010422497c2fc92a502b106ee25e8206836b0a3c146800900ba099c3c8831521f2227c0acc8e503261624038410d843a088400b4091a2862294882407b921a322c33b8470807f27cc035895c8013002401f82fd128a1a0c882406986ba25b4034894a807f017400482fd220a1a0c05d818904ce0a72004c00929ea06d2004c1890011008e849809d1051004e19b8d7680130e4c0dd805d121a06ac87c815900261e443c38091001227342df81cd0076008c28c8ab08013243487c90f70cb2092493981e7001207342de85ed0d3611ac0f840138726017448681ab02fa056487c81b1037600fc03d878b0122004c33c911d0d32146454c819f13dd004e4e685bf0b8a172c32d8012812343dc121824103da079a03dc39300ba24340d5817d02b243e40d8823721ee00fc3cb807b0122114c10981d10a32090c48288a7211e1b640e684b90012043410a95450b650566018807916f205620e8d4b928fa29a2048c17d0362083203dc797121a43e403d85770b12161c0c28be10b4221a443a87bf01220b2c14788e51776255c04e849703c61b0412880a5159a52e44f588f914c102463cb8213121a43e489a8241295e0744aa285f716a2085203dc797121a43e487b84530426088c36c807b051a0b2caa69209295e423c20084b880f71e5c87b890d21f2114c1098193012208542df85cb04de090413892192a9a01ea138c90d0326024410a85bf29ba43dc87c8453226a0a3c22d81d191ca2eec4ab809d294e36fc12b821f03a2299a137c90d0326024410a85bf29ba43dc87c845305961464147845b14ce239404c89ea8447090c93982cb001e00241468a8e8427243487c85ed0da207340f1800900760854a498413021a2f24aa288e4841b15dc2c38be10b4221a48bf81192a4a038c9d7942e837701740dd800f000e2434a788214840f17340f141bb8d3a0e4c01f805d121a43dc87c81ab037653740e680090076085493989930b8a172c01186a900262bb42c494b480271e5c34587810026140403d41f1858a0bb45764023aafa1cfc01141bb921a43e487b869d0b7e17b40e5821500f202340f3847b03da090c0dd801712ee1ab40ea41ed882a54620ddc2510a3219e40dd821d043e) (ReplayFast.packedGroup 6 0x15620f3c06f00b9078600483c483b30ffc02e41cf80121e820e2d40300b902f6206809ba6ba017204bc0090172160472c40658d9639ba02ec065163e07840e281cf00ba1e245d280bd136205ac3c1809b175a2e64174848b012e4aa202ec05d144d02f602e8a2721a6071202ec05d175202f45d281e1038a1e0c76f8bac812f21d4413836e80cb025c03281cf80ba2ea204bc00900ba025c05e8bab0eba0e9c3c28fd302e2160c4ea8ba7144a073c5cc820b171e481c2839154839f078405e805d012e2eac1d389d51fa628943c28ba705d2096c05681cf23d232620e7c0bd00ba078404b8bab1fa62894193927a817b1e3c00480b9012e1e245c9811713662ebc105809708a228a2032c1e100ca2eb405e81e080bb01740e781c503b24a241a88b1e80bb078402e81ed1362079c0e28785174a017408a84e31742449c16c927083cf073c004869d03ce06cc3d041e7838a057c58f81d9838a073c0ec833b174904f6913813c83b3079c0f0805d064207620f8c76b2551079e0f081cf00ba0c8434e90f303ce4f0443a882721820db40f6c2db1361079e2bc8b44839f289c0cb81c503c209940e7805d02360c9c0f38ba5074e1e144d7929905ba228440e94e7172a55a44c588cf2ad62e620f3c1c503ce1c4c0f0805d064e1e9c5cc81ed22aa2c7a0f6d3931689079e0f0805d064e076630f8bac80bb017457241cf83c201740e78ba50f922b920e7c1e104ca071402e8785039e076458e8ae302d20b6c42041d983c2099402e83cd2aea2af20e7c1e100ba0c1c0e782e903b228149658ae483b3078402e832715c9073e0e287851759071604b8bb080bb025c02e8bb0834f0c8c34b405d80ba071451381ed034d07160e7869d00ba1e140998197212207ca02ec1cf03c22e9402e8a270226128484a8869172a05048b081c4839f26c41d381cf0012049402e871f0d3a289c0568b9915761e843b4856b0eb61d6417d91a50ba204049c541cf839e26c402e81e7144e07845d2869d0132454c0ec909d10d22e540a08263038b2c7c3ae81c483cf002461881250e3e165c5d2869d22a61e843b48e5705f642cc8c88bff097e13042328b191172255421e8726839f01745d284a1039e21d484e898d1362289c5d281d99742173c5d641cf83c201743f08a2704c6222458f405d8d3a2b9c0ff93f3097e017454441c5a3962aec33c81c5173102a68c092a8812f07c40f08097057e079c05e8bac812f02a45d281d903c207c494a8ba10a36079c5d690f3012e26c40e78206815300240f08117136208345d690f3117a02a4513420d801207840f88117136243cc0548a272362081e0908ae4815307640f8817101524c2a0f9c1e1175a2c7c4d88a2721e60f320f8cb1f03e22ea40ec81e104ba0c6c4718ef683e307cc02081f083e7078415f81e7175907c600481d90eca07840f890c119620c041ad884e83e3138c5d08b1f03c20afc5d2857927ae0764a4c8a2725624c0c57241d983c2096c0f881d9024207ca0ecc1e1040e2e940ec8527039e2b92103c1b3144e07640f091b115c907660f989b10012078408b80968243076417a94c10242398a0ffcba509162cac5cc41f383e62c7c0f081b3174a06bc0f88757064a26c429384e317424274434886d22fe1f3c278813f151107ce58f81e121fe289a0f8c00903c22eb40f381170366096c51381e1117a26c20f6c1b3144d07860048b5481530d3449d4097974a025c84e886922fe2e540f390a303c22eb43e98ae4812f079c04b829721822e7a04bc171174a025c90a91730152289a04bcba5012e079c3e98b9e83cf2e940f881e7174a05ac94481af063e07cc0f69177163e15dc3d941f380121c943b2869d0f3d079e5d281e703e33b7c51341e783e62e940b581f103fe262c132909526aa21a455e927d165602940f341ff83fe482c052944d235a2e620ffc52503fe25ec13282dd101107fe29282e915ca097440441f393621d5c1928c6683e32c7c0f6c0651751079e33d8b98817b2e940f387830fa62ec44d89169144e2a2417282550179079e0f387831761079e5d281e709c62b945d089b104b6146c0e741e78f062ec486084e3012e42744348b9522fe2b940f0d1d7144d025e5118ae105ee43b472f406580121c943cd817103c2019404d8b9880cb002439281e106a24a244d892ff15ca045438682e9174a24b449588e104d61494245898d08421a34a1e858d10d221b443a825b2712140440388630f9e1efcac780a5056242f436f813f01a62e84021947500ca025c07487ae83c3289c76f8ba483b309d417a83470dde1c4410788be83a30b6c12d8808839f0b6c40441c78236149c16d8c60837b04549de41bb9e0a4b3c74841b99fde35b41e98fec836b00b4018890c83633fc47ee946903e607fc7d281dd1ec506ae150874305350676004875d0f35063637486e30541062696e85ef12de54d20c0c3c7133505f60048a7113c60ce44b2415982d63f9a09bca7d2035038e3899350817b0cac438836c816b0c7c2ad40b1826e3bdc0c18ea680e300243cd406980d243e414c93b30b12064c2ab818c80d3102c486405d974626c202cc0951219002600480b102fa062402e805880b719ac956829c80b30a6c14e818301762432004c05d001217b40e6805905fe1e4c39f81d08013016402d80690f2243e49d981ab0f26))))) (q (q (q (ReplayFast.packedGroup 6 0x10c421f80370dae1b2c34e804d18063014044818304b60c440bf81c328be09441c5832a809b005c325806300da019c44a88930fde1d943e1818308ce013466d8cd906222c5480f404d809a377a065d50700fb019436586d7002e032c02e80c50dae1b2c00b81d507aa0364063807d1c4d036603e8fec8197005c0ea85d50d3a0f2c04286010c5621fc43e8867018b35b41108d0e810b35847d280c71bf101f687c890c80cb0104a30805700ca092436c405780ae5324a9740579ada36440658d0e809b1c94038400f8316003c01781012a8e062c08081ed00ae003c017804d06d2020447a83f707ea01f419e80550d9612f40e7935b0e2611e203ed0c32612073c0f987130e9e1bf414c837c801f003c02bc18b0526308202ac6cb03e5003e00782450ef9014e93381f2801f062c085877d011a2cd4469800f051a3082007c84f000e1b543be805300aa0044007804d26720b2c69a8add05520be43fa807d21621c4c02b853d065e1e0c25f833880fb324415c404da61605c40b7839f2909009e032802705a60bf4a748b671ec5009e01382d305fa3bda013c18300ca005c16982fd29d232947b18ea700f6177c0138089060e01f42de85e90bd612d422c8f67291253ac9b392d901420e64099882b106220cc3fe87c50fd203b407981c91fb20364035830f003635b40268051009e012c04083f907d6145c1288779040d01f6169806529d201ec03e80850e920a8a042c63f0d2a081a03ec73f093616341034065818a0194362807d0bce05fc169808519461eb2042c0650d8a0bf203ec5930b2e07ca032c2d329f201942c9859518f6329466d81fb05fa096c365829104ce122c66b4065818a05fc169807d010a0194a9e809f05fa328c8a580ef88be07ca05fc4412a790196042807d018a019405f844101ee12f4280853f0a7a04c40df40bf85a60802042c07d018a061c0c1817f05a60abc2d585ad010a0194a3084690cc20edc1984085822e49b404083c1076e0d1c6b48447221901f6042807d017254f2042c6cb05a60e9c042946080fb03140c194f9005a02fc67591df010201f4a80829b0546314437295352a7a1cdc17840bf830e05fc36580bf076e19440c194f90756053c0a1829b054617bc07784eb24d21c540a543b78a0a131c60383fa81df17bc0c3817f0ca203bc275856f077e1c548628070875702fc01686cb030605fc562926d16f206fc1e0804d1fce0fec6b48447075636ac0ed9100817f00b435d86cb02fe13ec05f8151180e2b145bc8081037e54e485f8fe700e21ddc07741db8e6e1dec03840f78d9631dc07b41318262076a100d461070202160428447023f00e405140f7830e05fc22086cb0b5a4c7430b8c0680cb01748ef80650702110447640c585a63bdc0628d37292e1b2c17e40c585a63bdc62f8c5d005a03dc362811f1ca603144b38f22823f1b14016811f2a8d03de07b83b700ba02041d28117088229aa07bc3b705a63bdc01682fd0d960224a9e82010a9a03dc59643b7888e54f2101c1830126484c0fcc311035606720a5cbb500e1051607e88a702961b9c0a241f783f207dc9c28d6c83ef080c0fb8d4c83f335fc7ba81f91fb90ece2ee891907aa3e021d6c3d51fd9047e08b85e7039e516429f946b2452047c24243a780ca07621d2cf231e420f4479243a19fde3fc41e88fec80cb1b14032439f842a16fc37d43938d461a7c7f843879b2e41641ea9066870735847dc83d51f790e061ff8e6f00b90dfe4d5918513a50df6887890c86f3042c016818a86ef0d440b5808b0d0626b47344375821e07121b8d1d925510d8e1de805c86ab0d5417d81250f46150438f92aa86bb14dc02e435b891219ec43492a8868f14dc1fd416180821cba004c00902c10d0e00483fc8683002429742c780120b1a19dc00913fd0ce60048a80822f002408b433580120e92197c00914ed0cb60048a5e86570024546430d80120e1a185c00906590ae600482b8860b002434343038012489217fc00911d10bf6004885e85f3002434042ef80125092176c00928310bae0048e5885c3002461742df80121da216ac00910850b1600491fe8417002410542b5801250f2154c00929450a9e004891e853b002448e4291801229d20dfc009037d0a260048ada84e30024537426f80122d6a135c00916c9099e0048a7084c700245b8425580122db2125c009170508de0048b7e846b00245bb422b80122e12111c00916c1084e0048a7a841b00244d1420780121e620f9c0090f39076e004879e831b00245c441478012281a093c009143d03f6004830481e300245c040dd80122dca05dc0091625016e0048b0e802b00542b0856d0ace15cc02d8171190d016e02090f9002a05c403d4015801207cc87c80150872051c486401583e643e400a80411822243441a8442802b01040f990f9040e44942f885650ad6157c05c8015290a437418b819d095e1a240c081ab007a02ec00d80dd0e2a03f41d84015a24a003c107808d002a1e0c093818d26b6453454340158012083c00a91250ad615942af865101721aec3cd80f10eb21ddc4e681db297e0024341935b00b6052c18242078d8a44920f9d0f903e6111c21d801d0bea010400e86e3017202244c990dd033a1a1431786d883e7002422381f303fe051c64541ff898e0e0c88541f3886a11142ba81ed8012) (ReplayFast.packedGroup 6 0x2c60b58089014202c2021c065121a02240da807b02e2010c04080b19b920d341558e5514b60c5c0724081837e302a021c07b02e2322c48681ed2a7a06d403290a3279600340808075029e4adca2c950100ba0a6c188830f008610347b282510212127424f8487065e27f491f8bd280cb302c0f6890d1916160c11e82110306045c04085dd00ca02c40608207069602e4164951b242600e418b875f19e60a6c38185e926ea090c07e82b303c1030605880650102000c0f6890d191608f40bf81170f1244a48dd815305160ae41b9955e816301940f6890d191608f40c1811701610196486817f191607b411e81830366160c3c284e30242019400e845905420c3c18b82fd1eca4bcc11286c71ecd019604085dd03da2434645823d0422045c5fc80650c66079c16c40658a72177448c85ad02124524032408183da2434645823d0422045c0da80810a72030437e8e8b09c90306a9e817f030607b415182a10e9a0c4402184352a71020648681ed191608f40c18117010202c615183050541020648681b5191654f405c81ed0112160c11e821102fe045c10385ad08be0d3c34a92f3141a09a400d8051068e020203ecf67043e01f2046c2b500e101f67b382171f2901ce00a931080cb0f5c02e40638b2e01f202bc8bf151d013680283d52015010e21f84310622063a013c5e518dd007e04480ee80070b4c0018057003e301c26391df088e00e4339802700861b142e440438d96000a013c5f10ee6142c1e08a7d22290086200805c803f007c1c080030bce00840018057009a010c6528ca3004e3bda026c00300ae300c60280271a6d010e066949719ae3354013c17f0f5900863628002803f000c365805722fa000e02b801f000600dc0f68027004253a4021804d00c6017403294392a0e061c11e817f096612c411f814a80cb010c02b8003004253a4026806300ba3fb400b8ff10baa35b400f84c5049a10642588ff500ca226418185fd10661c94442404da1f2000a021c057000653a400f81df0099009e0018057194607fca74804c8043015c001801f03be541c20c94e900ae01344b84003803e005c02b85dd03be000c12f8257043603040268c0b1cca09240eb864b04823d5402188930eca1b442d681f28007015c2ee86771916007c013824300e6183c010800303ee01bc120850f047e0174a1c860d047a1cf41618211028a1c8c07e841b022e0bfa010c027018a3a9c039860f00ae007c0ef8fed0bba005c1f9805d00da008400e8459291212d49b392d88043183c2f487450c85000e6458677004e031475380730bba3d8c0108057003e077c61b80b10fce1fa43e28833018e02347ec8b1500da01741f38002811b183c02b827d0cba0c4404640c79d4e3fb400b801d08b252249b38398818b015c0c1808d848250e2001c0171ec6177c0108fed0cee322c75380b10fce1fa43e28833072a000c20c8a210189000e00b8f630bbe0084493808d000607f2062c2c1298502c600b8b8b1ec501ce00b8057004e090c7fa801f03be3d8c2ef85dd0042018c48c946527fe2332013c057003e077c039805d00c61b4401340738bba3e94021863d002e3d8c2ef802100ae007c0ef8fed01120f2c05880a3006a3a9c06288ab072e11646be81fd0fc61fa4493887d0ffa1edc14580731fb203a403d830704e616dc0e940c5802e3d8c2ef80212aa102c602b801f011219dc64584b3086212c4058401f80ae518406280c70306005c07b85dd019a09247538f631fea090400f85df0c7a3e94637947a81ef015ca7490f90701031e69b80cd1ded031606283cb00ae518400b8fef1b22042412b824920c209047dd88950fee218446694e920b9031602b946100ba031c0628cd719aa36440848f23098a060c12484191d7e418412082451f7622543f7882d21f20064829823b07320d12062c017018e095c062805728c203342438c03180a177407b8d370492365c12082450c9635846c693ad111a1ea461982ad1af653a418884350701031e062946100ae3fbc0dc8d6d093a0794036801513aa045c5f640c584be127c7f740b181de0fba046c0b11fb902160f68c8680fb1d740b8842e80af031403e80570d960214a538653011a092410a82450261021623d85ad29aa031c6e8407da94e015c19e85ad010a07cc1228057067a16b4a538249011a117c933824100fa073a042d4a7048201f60428017018a015c368807d03ea0752062c0571ada343c0628219002e353436593b2809b013417e414b868604c617f81f281ef541c2ee404d84b60e0407b804d1b1e02e41a584b708a2288402e947928723484a62833505de0e3c056826a809b095c12d838101ee300c602804d0d96177401b951b0112090411f943902b205fc207845f065503de12b83810182013436580170436090473f8e831cca0f54a8380d989660172065c11713a9019e3ba81f280cb0e4c7fa86ad20cd013603e80650d961b5c0268c0b0b5a060c03384310cee01ec64581f928a9019e03286d7009a01f43658c0b0b5a005c33b89190bba01ec64581df0422080ca10805d07660f5410d8fec809b019402680b90b5a12dc02e911700cd013603e8065009a032c21d84b300ba019e69b8f2507aa3c82026c07d00ca1b5c065843b0966017402680639ada0eb47f8404d80ca1b0403e80cb087612cc02e83870706)) (q (ReplayFast.packedGroup 6 0x2654061859b014e02ec0658a108207040c12040a7849e079458b80a6849f079402f80bb0b360bcc8f78c9101620254481849d10ea1efc06b825300e2213c3bb82c483cb017c2cd80bb008a2b2476f824f13ee125c2a78297035e029456184c909a9030e2cd8995017601140618acb162e029c8c340c3932a0794061424f93ee03c455f40c38a82166c86080c301d907964ca859b019602ea0f0c03503ee092a078c58901e1075e0b581be83a714d41ef41478a82137a08dc68f006903b60a3804513ed032e27181010a822cec0228acb166e32c41b0909d00be21ac43a90cb0f7e032c12d81d701da0a0459340ed8dda15e428d80ab09ae12a41698068819704042a0836106021c5c9c591bd005a025402f825b03ae033c06b86f7015a11ec2508b2f006a1a1418e4045819601148608a11064e2cec08d804509c62cdc28d88ad14a629a2022c0cb1676011414b8b4302ca2842022c0ed02360c9c59d8b431abe0112076c0cb02022cec5088d5f035e153c9fe80a503aa2c9a065c9951676032c34e811505b623141278b4300922cdc2c3810f03ca30dc0fe81d280931c3408a82db118a149c2c584c3213a49c40f0886910da01ac403885d10c6566439986f10bfe18ac43f887d0ffa012407682b0849f2cec2718b3724e209360358a6883c3146c99141d39676045416d88c503ca0f8443684f7164d07360208034836f0404092923700ee1c5c17d8541271607b428b8123036e0e740f08bf9039a074a0dbc1f70c5e06da125c1ff06c6080a122c783006909062c3819284772cec0bac32704ca0b6c1b6881d172a3264052881f108a55a442085530a9648748d8817484532cbc5a3869906c611da0bac42b165e2d1c59380c725a1032e29382db022a00d425082650f920f0c84a880903e2039c4358875063e0c8442287bf168e28440b589ab165e435c593858901161a0c0c98fe7012a498a062c1df06c6017202dc06b05ca033c1b680a5063e2c9201ac03503e6016c1ac803517da03142458bd71356016a062c0cb00b6031468280a5006a2fb494489d5255221d43df824b04b6035402f817483ab096c56f40c581962cfc125805b25122bec12d803513aa092c5f6832105b604544628527018a0db424b8821104a1f3c8cd8b39213a1684073857717ca2f040f281fd09c106e616d811500d609848f3417580060c6c59f40cb806a016c0b585990eba032c4d586950422083c17f918504921de40e781ad1cd204ac45f808106ee072c273867311e5032e0af805a806b032c02d81b3055e0ccc01a81b902ea081a0dcc05b0f0a0abc07381b923862bec384824b17ca148459c87cb22fe2fd49238b3e837310cc02d40f182d606bc8bb405b80b6092a04dc36308e5016e0788bed147e08a459f823b00b606e457d405b81e228fc5f68229167e0c8c3d38bd703aa1a6455d805b0ade275434b847b093a026a11dc0f1039d08a607881cf03aa1d740788bed147e08a457d846f0cf2067c55d8bd68453075438980f117da28fc19387a722aa2f5a02dc05b01e328fc125822903aa1e1411d811713aa03c46d28b3e847728fc125822915f60c9c0ea8785022e2754078823b1782096c8f4822915f628fc125832703aa326405280ad25222f5a11dc1d50f0a2fcc2cd8005147d08a612581d50f0a2fcc08b89d503aa08a48488b3e84530ba46d28a3e838f08bc163414b82963c92098c1311e4505b619381c6804b05b4012422586260632110c3010a6505ce2c48172843715ec40b40f581ea45aa10cc3cb097d08561e583b080bb100c02e420387f60172100c4a500b907fe256805c83fb0e6c02e41f987ca01720fbc63b00b907d6319805c83cf18e402e407580ea017203bc07700b90796298805c83c30efc02e41df8a7a01720ebc2f5258d07565588a3f049607cc130811713aa01ac172855517e9074e329801c825304a413f41c98d3a073a071c5052a65016632f805881bb12c402e405b839e072467281f317da1504180810101ba038c02d40dd89c603749c9835515f507260e781d317da07cc0e483010a82040407141d386aa07ca0e4cafb19ca2cfc0dcd28b139103c657d89d505b60b8c07841b584be35620bcc20f02f2006a026c3ff00ba06d40dc804d1ae506e61e883d71ae106d61ff81b500b9037e017823f009e446c06f8dac836b402c6ba83d3200d004e009800282f307b4266817928be28320a9c2171da9052e76c82171dfd0516123911a82633b5c10b8efc821b14249d240ef8636000a066c0cd01de04347f640f7922604348fd8e2a8027004c19b833e81df03340868229201103367038e3b043e389a063c4ab00b903164ea837117d9030609f87bb247102360468236816314fc02e408d86362cea040cbf91d160b32032c5ad1815010e1ea83d312321b44084401d80860194645890d03da0204080807b02e24adc605818701620074060819d011a4bcc280851518a2057491d828b237503060328081020201ec60580b1003a08440d792b7008617743c1830117f20a6c317830f12323d941278ab914ae0ca419d40b183e6073c16f830101c5020603d890d00ca02040588211069a0304062834d08c6061c1bf40c5921a546c01c80430bba01940f9801d051601c43a08bf90e7e2464584824f05b10306486808900ca02040588a21117e0a6c15083a30619) (q (ReplayFast.packedGroup 6 0x2de2cc80b6834307fc01a4185829e0a7a0bdc351008905ce1ee84e907c502de2c981be807b00f405b810b807a042c289850902d606a40c2817b14b6156c28a8503034206ac36b8172835708cca0241a18b32243401d90d10712101487786c100cd05ee01e810b0a2602dc0b986bb0d9611da0b9c03d0ab626ac0f9403d821604ac59a82d314b6156c01e810b0a26140c0b9802f2512042c095807882e72a1c30384bd0d961b4448690f90041058e1078044807b042c28a85130a12140c0b5859902c606a40c181b305a605ec01e90d102e6196c00a81cf0b76170c486417b82d6058c0d482d30366060c2c4810b025a14242cc817b02e64dbc853865b0d9601540318775271e2414337417b821604ac45f41638216068446d410b81f6042c9a18b2480a7014c0e7416183ee07fc062415b833a0c620aac5cd097a07020a9c92f0bc623cc1bd4131a66e008203bc077026105360ec805d26664f920a5c05f03b105161a78044826301d400d41299faa0112088c5f9042903e63e9804481e70b4402240e18a06144c10140af89261274137404185d607ca000c0af017600d40208000815f02bc67740bb8d3a02bc3e693b31e8102be00082311cae000411682331e86318c6328eeb015e194c8a18041045e0c1c33991312342102c79781351e7e4cc47a28f0b0db6056a057cf41118253a479f869f0399000677e8097000202bc60581310ca6127407091110cea106405d40e1800204c460580af0bce17c40a583a507a2054a057c001012e036c0078c0b04be04c412d9143006a0cb41488171002a11242458d3b04cd000604b800f29f202bc00080171e823c641b280e101b60a44a7c84a1091653a401a816104cd0386a7c94e921f242da000c00f000253a487c821f074902ee12d827101720a42000c00f000202ea06dc58306ba16ba05dd4e9043e3c92000c097001e53e430d86ad017e43e4121821f1e423c8c773841d000102be143800f29f202bc05f8293190a0514a7a4097812e00a4057d4e9001d029e13a8044812f00a4605807f8ca61b148d0402984ae02ec77f80291dc207a476682871de602ec0148eff1dc207a476682951e0a0a4c87c8e910bc23bea014c0bb00fe0a1c08880f900fe02ec01488a703ba43e4aa7802103be02c407e4029860e3a4477980db054a200440190f9052a1ec477d81bb005203ca03fc0f91dee02ec4ed804f00fe0adc15e8ef3015e0c24022820f184200b40bd8129003501fe0278c5518ae52dc2e38097014e0a1400580e10c2a01fc0aa80fc814f315462b8315062e3084605914b1d01025ea5b85c50b7a013c309811124be029c6058e81012e06ac03841119de63bdc0228309047e3be207cc0bb0526276c027802f029a01e205dc11101763bfc77a820901f234ca05dc89b017653e40074111822207ac78b81ef1dc9044677f95731de903e644d8031009e01e4a6e85f30062013c0ee833d047e022407c801a817702ec10f8f19040a3d1a05fc6a9016902ee78882051e4902d636c8034815f3cc476981fb1df1029e1168c21017e302a02dc1f700690116053824d14d2011459d80af0f0a2d1c0228b3b0176098405382e500b60abc07380b50cd1016e05d8261014e0b942aa8a10808b02bc2718acf10ea1efc05380bb02c605d424b848b02d6149c13082e5008a209c3da813f02720444073805b012a064c2c48abf16562c8a0bac52704c20b94954837110da21d418f87cf0f7e04fc91c811111b1058e2cd80af09c6029c05d82e5026606fc0ba82f502c64fac5a981de82eb01140538ac3227227da0b1c1ed05ca04cc38b82f527d6316445c837900f102ce5a980b306c600bc016813b9662145a059cb5306c6551c03c84730ad222e2022c0bb016602bc3c78044816702cc50880af017601143c28035014e06cc1328b47253e1c3c9bc80c7165d02ce0598045017502ce01a80a702ea02ea057c0a7017604ec05980450b3602bc11d8034815f02ec05780b381662b2a09dc0b3159602ec0228451142102be0228789015d02ce0598b42821f1e2401a40b38176029c17480b3021e02bc5938a11000a082c8d1857b102a039c64282c481672d0c0598b3b017200d4057810f0176029c2968a11022649740658b2f091a02b40608a688167043c09d80af0eca02cc0528a11015a2cbc10082288277166c0538133037e02ec293806d120621b43e781630316039c09c813b05d2044c5074163920621d43df80950ff102ce2cd80a70266043c0df80b300da1274481887502c61efc90140b38b36029c099810f037e02ec05781e502c6025412d8915016600d20b1c869172a029c2c4819102c62a8450840b3815e079443a87bf01650796053852726524aa401a848b2575043e05d80af06ae34142ad80a51676043c0f2825b01661ef4437909d12060dd459b40b3814e02ec057846101662cbc245923914d1079605783570ab6073a087cb27014e02bc1ab855b1676149c68280a503aa02ea059c363265902be05d80af16762d1c15f803504ca029c5a188bd26aa552450840af8b360114053852715962d0c5a391e3142205ac93e80af016602940ea8b270b1246f445f8671032503b62c3810f0325032e1b180c713f1026e206809a814f265405381171675030e05c8034814f166c4ca80bb0186029c0f290c1019603b20f2c995162e) (ReplayFast.packedGroup 6 0x32bc0a4814f02a206ac95193e9059e048c21b86150ce20a0c107401b8032030c0048001037e006c012c25704b6084a00dc0190186002403481ab017e0054026814f241d0066034800904be015c01280bf0032127c084803701120924117824702ee3fec00d81bb044a018a00dc25f0032127c0048057004a04240448069017e08bc12480bb03063aac0da86231ce2090c7d494770fde20b40328589195e32b420c81c308be0a3c8a086b70732401200cc009004a006400d90f90211006e03480250036006435590f91231006e0048069004a02fc02b8089045e006401c80650492026c1238243086a111412f8cb5201a32cc7d68fff04d215d42468fdb04fa0ab40ab8aea80330094004825f00d201349768019017e015c044822f048e009c10a801a804f0024034804d00a20202012c05704be01a40048447009a009402880810012097c0348057088e0134012804f0096080424f81b51ed24014738858f1f5200ac0139476804b015c004825f00d2111c026802d0112080400d84cd0082127c9668a1b026a0092020c057088e020402b844700d2002407084cd02160194224850b026a08a4072818300810206034800903ae080c0ef81c880af002404080ff0942127c2468589019201a4100824f0ca617c40d48205214e4c44951840d01ee037c0178057079201440eb8a96819300242c4808101fe127c034824f0ca617c40d48205214e4a8c0709317005e0da407b80570022014410581d7037d015e2c48056810301a4004815280d303240e68069003a0054a7481fe80ff01fc04040c983c60324169828529d20072064c285093e002422781fd288e0b4c12f8009121a004c52280c9049238343508e0e83c70b4c00482850502078a142c5e7049d0a0600482d329d2042213fc1a30079075e1ae8202808b075c02241a98d3a06a207fc69d01fd05de0bb804480cf1a7403340538d3a014a13ec69d0c2109ee34e846c82c31a74a90403582c200d213ac69d0979010634e804081bf037c022415b82b601120aac69d02a901ce03980348497092c01a41b7836e00d2040c081008909ce1bb8044810b0c1c042408d860e0232138c709008909be1bf804484d73f4c0224269a48a0112090c1210089005600a803484a746140224195806a0c1c0ca4251860e53d203dc30700f5093e34e9110849b0aac02242418b1a011211fc307240908f6183823c82bf057c022423b8e22011211cc2bf006908ce95b804484630c1c318422f860e49ca116d407008908a68dd8044801b00340224227ab0e0112112c547008908868aa804484334e0401a4215941a0112108c69d05d9083e45a8034841724e40224209a7120112047c08f0089081e9a48034840b1a741b342018d3a4eca0ffd297006907ee18393b883ef30f402241f3806a34ec02241efa3e201120f5ccc5006907a616a804483cb439c02241dd8d3a4c6a0ecc3072a19073e15a804483834a54022419d874601120c2d0bb00690606848804482fb487c0224179a41601120b8d1f5008904468d3804482170c1c8a140f7860e43da06ec75d008903663c78034819b1b2c01a40b98d8200d204fc6bb00690246346803480ff18bc01a407d8c6a00d2034c6c5006901960b8804480c71a7410340558d3a07ca023c27b0089010e1a6804480770d24022401f80da1bd2004c2d30012162400f8043008e4d6c0c980550076005422980cd21ee05240df834d007900ee02a82d30012007c4868589008e064c01d804303e6086420689ab08a6040c088405585a6002400f890d0b12011c0c9804301b2073c0f981df0e26170a023c00905a6007c48690f918d9010e1698009003e24342c480dd008615c463694b50bf208542d68d3e808700242d6935a803f1624004801f0b5a203200fc6cb039e015400f87130d960024169806900fe021a00fc0550e26165c365858900120b4c9d9883500c652140488c8723261a0c0df8777021500261698441001253d403d4009803e002406e811716a500260218171086210fc02386bd0422027c00480d903e605c42cb8695069e0e8c15a8cb9050e4b82004c171008e027c032800922aa0862032c171008e0194265807102e2011c04f8431087e1af4021807d048e07cc61e911b0d0a0a1c9c5409f8a0e070203ec211086210fc023801f0086537c050817903022fe40438b5280cb07b49c340478eba011c06c81f2808f007c021875d057653745a985f7279604040c2404385a6110400e401f82e2110421d82d30006007c2ee8677191601f49c3875d008e019402181f2808f036406e81f2803f05c4050809f0862007c2cc8177069a00f411c93f107161334188401f803e060ca74843121f616f42df85f7017216b40df822105c206741a780468173028404f84310492090c11381d701721b0434d40b9894e11ac0df948d0019007ea74843f02e2063c07382d3087602e495f801f09520364aa7809704b605f200fc03504be05c416981ed18aa007c9c340b988760b4c05c80dd006a097caa740cd802603341ea86d101ed075e2cb875d28a907062869386835346842dd81d881ff4ecc07f4177869a05da0a9c44f21f2054a029c03d0352014a0ddc3412ac608920c8d16d008903b669f81d701d9040e2c38103037e0642029d55900a501662048ce900b210920d5c7170e3e01c20d4c35903e5)))) (q (q (ReplayFast.packedGroup 6 0x4a640be8ae880ef096c122810109ee027443a8a85104e017c364817d00ee2bfc1938a53156901de122800501324d5c0e7405780124a2c0f58ae88073010c02b8069001e040403b84f710d200542a084e3060201ec07c8af11606066c3f881990cf22bac052825b013a2a1402f9237266e00d428a8ad511764e2c01c86ed24a901ee27b886d107e21a40a08b95092e15ec0b4832322b6458491a944116062f7c5f584ed028e010402f848e80ef002403b84e300562c6a03bc00900d201cc02b8bbb2932005400480f915d101ce0048bc680af0024034807300ee015c5e340778012138c5e393af178901ce034800f064e13dc43a882714a6125c17b8ab880d301cc0348245001e01d427b8875140606ec4138a5313e501d60048a3080e701a4122800f020203cc0398009039a040407984e32ade096c18d836b1946148c02081b680e70c945214069801204040f6806900e6131c62892b50b0e14d437c958f00ea049417991bd03a6041c1d781f929ba01dc5ff823302de08fa03ac00f0462089c00a4073801201a418f8a410a4a003cab785a110ea209c039836f05ae0b9c03d8231001e0c6c12d8101024a09e403a861c80f704140e6807a80eb0024147933305a652244f5407380d20c7c0808073024a0bcc11981e504f24e9a039c00914821494007956f0b4221d43df886d10c601a418f8015033a28c450184970e66186c004800f04b628c404e80d700be040400281cd039e024412085010a2a14440ae828713e6007491685f1004101a60048069001e28c442684f680d300245208525001e01a4ab785a110d221d48bf882700e6290c96285510012003c292956f0b4221d441387bf10d621140808a311472125c12d809d06da035c21382dd00be0e3c50180b106c101ce0c08a0305ba467a034c065000a131c628917302060e340158095092e13dc4358845212e101c92580450231015e00493b1075101460028236801f00140078236808315040d08040801f003c0934015800a01c2007c00500a2003c0c6824506160052007c051001201940e68005031a09140e781450616056c007953d01e9014602681cd000a456c027849705ee0a24109809702420c2a027c00904450136004857b0445011e004841e8087073400281bf012e25ca002c0090b36010c0878047000a2f1c11c8222808f036402382390455011e08780d917ed010e228812708a208e40878a428083002409283630b2a016c00d80c50e2e0bec85c80331b422cf201cc07d00fd00c60048a92805f0014093402b80122f1404c8a3080530a4c143823a804f21ac422886902824cac3ea8679076a02d4101865f071a086a00dc1df03c100660048bbe8017002c018802f2ab207ac07e81fa802b0734007810b04a2302a006c0970425002616980190186006c004825b046e122c24e802b04a9002600d85890032030c00a80690012013402f800d004e08dc4e8803917a2121c0708029089a4a8c2b8836901ce06fc13f81ad1b6e0c7c046866902f24f4a014c019002a01a4004801b0186009c006803917a2121c0708237009a017c8538095014200a4052804b090a033c3de882301f604dc13b8047219e2bd2014c0a10032005403480090036030c013800d00722f4424380e1009a017c85380290ce203ec0618a7d046e27442c4818f038a04dc0df8be3035a148418f82770c8e2bd2014c01b0032030c013800d00722f44243823700120054034804d00a2080c08e84fb09fa14040ef80290fda01c40df818304e6341418d80fd036100e60048019002a01a40268589081a061422680a100564b3404f92fc8057002400c802a804f002400c801b093a009c015c11b0179009e00d849d091600340048019002a01a402689c3004e095400a800900be2a741728375179615e491192711d1a0c6c08a80e7045a2bac951848502f1009e00d848b001a006406181bf012e2a72006c00900320054034804d0036010401381510072092c006848b015628d2006c00900320054034804d0072006c0618041004e0544125802b046e28ec5e880ad0fbe003201cc019002a006c0048069009a009c0a492a302fe162406183a1093a121c04681f317a100ae0048069009a030c025805100ea1274243821917a1009e0048069009a020c77f8efb07a201d200dc019002a030c03480090036009c015804d007201060d7854f0096020a01cc01b0032030c013802b0072002400a8069009a017c7f7800101ae1ef4437804106360234954820c8083002401c8e090346028400c8015214e05da01cc009195a006400a8069009a162404a895100e6113c0188085049900ae12d823706b2010c1a980f1031a0a2410680a9248d006e01280190186002400081bf002a04cc00d90a700d210640268fef195a32bc8028ffb0292050c0a7815125463aac05092d92022076c09181370ce2003413b831b032a0c2a00dc019018600540348009063e006c01381bb000206fc122830b04b601347f7814f06be3f8a013c00900320054853858900d216640b59289007a022c013804d195a562caa38e68804f05ac01e801500124a8c04a808b2512429c061806904b6083411b820702b24aa412a80a510ea1efc92b814b01a1006e00d816b007a04b40458b25268609dc1c5401b8b120064061801500d2002400081bf024a006c012804d195a) (q (ReplayFast.packedGroup 6 0x11740ef8095076a04ea009c007001e000c376800b0026427443688630f9e0056115918f0425004e0058235000e00140018133098e03b4380800902d6166400182d3031243ec00e400f80160142001c00b000a08dc007800702662d4c0e68009000e01b4002800b015e149c02685a110ea1efc00a800308c2004c6b940038012001400580af000e01b400a8003042e08746a980d10027181c0528007026602dc00281bf0172033407180130bba022411e803702ed005600180011a66033410f8d408023002c0038127272e0952007c009001e001c00582230512228c109400f8012001c293800b009a168443481410446125c00a816b165649f40078255014a077c204845d045613d40084015801607340038133000a00360df800c801f00240058223002a068412a8409000e125c293804d0b4221a40a0816b24fa029422e84f50022003c11540118012002c1118497009a004400340158012002c1118497039a001c293804d0b4221a40a08133000a00040df816b165649f412a80a50812117401384f500b608ac008d38d0425003e02d93d88017002c0038133000a073412d800f037e070418d8ef6801f002400280070266002c07684e30b0e131c0b5807103b209ba005c009000e04cc0028015037e003c00885272ade16844348b950016073404b89f3156a044c8b08120802b00240078015000e0044293956f0b4221d4413800b00362f140398a9305ca09841b683250241006e008800f000e149c12d81d50046029402f80ef02f1003e0048015000e0044293956f0b4221b441f886922fe003c578802900122ba424b8b03000e04cc00281bf0376280c00087ab21d22bac27985290341005600480112ade002c0038245178a2ad424b82e500d605d4a008a408023002c0028bef048a001c0028be30a42003c57a8bf1001200145df8007155a01ac13084a3147605ac595927d17a2029424080d5018210b43dc400f800a0044007824517e2001c002800f17c6148419481b91559003e004800700220454293956f0b4221b43e7813f048a003c55c40118012002c003800502662f845f78be9001e2fdc04882db022a49c402f8bc504b603bc0ea816d00ca03740a280a518b62902007c1d1000d002e004800b0042001c015800f17762ba40778048801f0024003852d005655bc2d0886d10c621ac422886902822e54010800f05d204cc0028497002a06fc00d818b012a0044864802d15e2280c26892f509e6258a016c00705d2008400d886d10c621a45ca90a509a20f6451c4011892e00440038133000a06fc00081a1004228d40b28aea80230024003852d2ade1684436886300420ba40088b33118900560058014805700240058725000a27b400ac0ef00290086005872501de00140c08070801f0024073800705d204cc002800f2ab655bc7468815007d003e00780e7000e0ba429680050036008457a8b390f9e0054410836e8043002400382e9003655bc8db80288037002400380052ab655bc8db88151405002e004800700be0ba400580e702721f2c8bf801b0e4a00144f6803d002a0d648428bf080170084392805f000e04cc002802b002a00b45568261250a2fc46828ac5001500b600382e90a5a001457a81150642096c8f3402b8012001c174852d2ade168443a882700420dbc00a400b8016551a014c009000e295c574849702e90086004805f000e0ba43928133000a06fc0c5809513da55bca008a3104b62a1200dc009000e55bc7464015800e0ba43928133000a005400d807102f6073401080fd0d6100860048029225a44d200dc191014e05e401d827f0475005600a872500120014049807102be094c022401593561c9400a4011800e01b43e783db037a4a3409c400f86a600f2003c00700821d9400a4007805a0084015800700f22d4c019801b00ae017c02140078012138c010802b16a6077c020802d001e166400380110256012c592831f006a06842ce80b30cf21c143b788c7233613dc5e14035801200d4271802b008200b402b85a310ea209c106897322f2261a01ac00f0022001c0974021801e00842a7854124f23932010c009005a0834010849d120621d43df89bf12e60984037959e804300244df820d005a00d402b804710ea209c435884510d2050402d81df039a0104007816b0af6270c4b9805900420ed43ea80a522f249f44c3405980120e34a70805880af002424b848b1369010e1068009005a096c02388750f7e271c06b404180820834007804121a60632020c00f0082153c052802d008601cc14b8beb0a360752021d0d3001d0106004802d001e27741228091137e2764292804100860822020c009005a26fc007824513b214940b5804124fa010e05281d48083002401689bf09ee21d441389d92792261a01cc009025a161c0b5803d035a30340c988e7023d00b600289d1001e00ac0808051035e001401680ef02be01c2016c009035e062c016930d0a9d00ae860800f808600ac0028a3b001200e4080800f000a015c0b48bbf13da2fc4271929b11f21f643ab8be315ea20ec42b91370e2e051c5e8805f00820e3c249857d02e61bb430d808680af002400289ed00722fc400780f915ea1f5c55640398012001412289ec805700240218101001e01a401c824504b601dc5e2802b0a4a321458d956f1776168443a882700ae) (ReplayFast.packedGroup 5 0x1417b832900ea07c48608028801f0064005c00b00ea045c0088785000e0abc1358029001e039c09e93c8802301cc0058007007200443ab8d9d022e00a2008c27100e9002e08b80290016001c01c91b100e5002e003832700721e1408b8029001e4a64ac292ca800301a40004007800e004c0148117002a045c00c84e301f2430403a805906aa01ca003c0070026048400880190a4e00142d28875104e00e40d380ef278e01d402f800a8023001c00980110241000e033800280a7014c0014009801209ec001406f80120584001406d8012028a034c003001209d2031d0d700050186004814c80b7000c004815480b3002480a4057a24e000a02ac76100050146001800904210136895800280970024047404980124cca023c009082d0116359800280870e140014041800600240ee403f80125554001403b84b2000a01cc25d000500de3328002806b00245dd40338922000a016c495000500ae24c8002805300244df40278d6a000a010c0630005006e02a80028023000c0048785178e09948e190ff1461001e007800305d2001c1328005002206cc157816b0666039c01e8095063e281441088230f9e1ef45fd81a501a50046001800904ca004c51888bd079a06045e34007800e004c001800904ea003c5df8011165628c2008c70703d1001e0038011002b0724001401380122ba2008c009000e00445e38ae9001e00240028001036628c40018265079a0602008c007002200240028001178a000c13288bd036601d2008c009000e2ba40048005026600040df800f177e000c004898f02f202941ad8b2b176d003e0048bc4801700240018ae9178e2efc7d98d04800f00240038005146211445df81751525001e0048003000a00040998197037e1e145e38ae90b3e0482002c003001211ec24c849f094200140038bbf178e045c06d89bf036628c42518a92800f002400184990445001600180090932088c0018009094212645df80030012126412f849f08f6045c06d8785036628c44df8bc5000a5614aba8ae8800b000c004849f091a12640658bb68007001c0998005002606fc00780030dda002c00d84f7092e0054434886d10ea00045ca81410f7e0a741538127046a223c26980e91176039c07583910342062c12a8011012a1eac9bd953b033e4b2497a8c4703de0c7c03081670c96180c279817104da4a3a00dc0090016088a00ac0030dfe003c00384f710da1f3c43180030dda002c00a40138012001c007800b009a088c109849700d625e41448009025a004c38b800f0016088c24b80070a4e01342d0886902821664595835324fe095401e8039014a102411a851d09aa))) (q (ReplayFast.packedGroup 4 0x10c02480d7009a186c02f8130805300842718234802716f40fa925480131c4c0204001800200fc01080190f0a004c094801d02c6072c0364001807e000401084e300321e141318009002604a400e86fd00922392004c02100321e1401f80dd00ca004c0a281f70039000601f80010042002c00c4001800e00242cd802d00010026003800900aa00842cd801b0e2600a2004c00709ee21ac422802d012a00241c68051085100260c1818700423034004823500a2009416993468013001c0c38183004230342cd801b0e26019437687430e7e1d0400488bb0469002604a859b005e06fc0bd804b0222080c0238009021900be003813100be00945424021800e08ac0108755002900860938021006226ac0c64021800e0084027859b005e08aa010c04f055e00f41ac8020809f08dc003825509ee21ac4228062806b001c27b8869028200b4995915f014a0ed4086851680530884034401980520062018c0190eca00a608b801a803308341098007003200ec0358022803308dc01f8051000e00ac0128010800f001c027401381ba071a008c2d329c9003e0288037000d002e3898220800f002c00a800f000e004401482db022a015c0184011802214ac01a40118a8200440398713001e001c8608101060201d49c5928b0251004600780070072) (q (ReplayFast.packedGroup 3 0x8dc01080190f0a008c00689ab00b600740018001003e079a000c02100321e1400689ab00d20d6400080090cf2014c08580be8013001c0168029273e21bc44b80448007008400c8785004600344d5805b003a007c00e8019001a0d640108785135601a4011805b001219e4009861b0006465c8df84e30e26165c0ef805d00c2144c01a82668027001c0168029273e21bc44b80270076084a004c0210032002493380bf0eb62c143a387490e7e007c009400d803a006401087850019008e02f801d041a001c0128022803b001c0108301020215040168029273e21bc44b88750f7e21ac42284e3007e014400e8025013a) (ReplayFast.packedGroup 2 0x7e003c01280030002001c0084003800201bc00140018002002401f8025001e001403482d3201900261698005007e003c01294e4800f00cc0034001800e000400180c7007e00dc00b801b002a0c6c0054003807e0b4c0008007005600e401b900c80030b4c01080190f0a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37364 : (runProg 6 (evenMask 217) (s37364,get4 s37364 0) p37364).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [40] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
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
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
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
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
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
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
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
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h22 h62 h64 h78 h84 h85 h87 h90 h94 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u21 := (R u85 Z1042 85)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s37364 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3559,Z7664,(R u1 Z3 1)⟩,⟨Z1005,Z5255,Z1005,Z1005⟩,⟨Z1887,Z5992,Z1887,Z1887⟩,⟨(R u49 Z2579 49),Z6972,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3794,Z7819,(R (R Z192 u72 72) u84 84)⟩,⟨Z1293,(R Z5383 u84 84),Z1293,Z1293⟩,⟨(R u8 Z2053 8),Z6324,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R Z2813 u23 23),(R Z7139 u94 94),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4512,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1455 90),Z5706,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2229 107),Z6713,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u90 Z2992 90),(R Z7339 u16 16),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u78 Z702 78),Z4997,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1672 u94 94),Z5783,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u109 Z2357 109),Z6840,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3263,(R Z7454 u94 94),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,(R Z7701 u94 94),(R u1 Z38 1)⟩,⟨(R u22 Z1111 22),Z5276,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1959,(R Z6068 u94 94),Z1959,Z1959⟩,⟨Z2646,Z6998,Z2646,Z2646⟩⟩,⟨⟨(R u78 Z291 78),Z3843,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5403 u84 84),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u8 Z2069 8),Z6456,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2843,Z7210,Z2843,Z2843⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4584 u62 62) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1573,Z5724,Z1573,Z1573⟩,⟨(R u43 Z2246 43),(R Z6739 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3045 107),(R (R Z7363 u16 16) u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z755,Z5018,Z755,Z755⟩,⟨Z1771,(R (R Z5805 u62 62) u126 126),Z1771,Z1771⟩,⟨(R (R Z2458 u16 16) u64 64),Z6863,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u128 (R Z3316 u126 126) 128),Z7484,(R u128 (R Z3316 u126 126) 128),(R u128 (R Z3316 u126 126) 128)⟩⟩⟩,⟨⟨⟨Z88,Z3656,Z7757,Z88⟩,⟨(R u87 (R u85 Z1186 85) 87),(R (R Z5310 u62 62) u126 126),(R u87 (R u85 Z1186 85) 87),(R u87 (R u85 Z1186 85) 87)⟩,⟨Z1985,Z6140,Z1985,Z1985⟩,⟨(R Z2677 u84 84),Z7027,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u8 Z359 8),Z3882,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1394,Z5656,Z1394,Z1394⟩,⟨(R Z2101 u72 72),(R Z6534 u94 94),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R u128 Z2874 128),(R Z7260 u94 94),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R Z591 u16 16),Z4720,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1605,Z5749,Z1605,Z1605⟩,⟨(R u107 Z2278 107),(R Z6775 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u128 Z3090 128),(R Z7384 u16 16),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5035,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1819 107),(R (R Z5833 u62 62) u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2508 113),Z6907,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3412,(R Z7537 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3721,(R Z7784 u94 94),(R u8 Z146 8)⟩,⟨(R u8 Z1218 8),(R Z5367 u84 84),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2021,(R Z6264 u16 16),Z2021,Z2021⟩,⟨Z2737,Z7068,Z2737,Z2737⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4248 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1422,Z5674,Z1422,Z1422⟩,⟨Z2203,(R Z6587 u94 94),Z2203,Z2203⟩,⟨(R u113 Z2921 113),(R Z7308 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z617,(R Z4940 u84 84),Z617,Z617⟩,⟨Z1627,(R (R Z5766 u62 62) u126 126),Z1627,Z1627⟩,⟨(R u109 Z2317 109),(R Z6797 u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3151 109),Z7424,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R Z5197 u84 84),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1862,Z5854,Z1862,Z1862⟩,⟨(R u49 Z2530 49),Z6932,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3467,Z7645,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,Z7669,(R u65 Z20 65)⟩,⟨Z1009,Z5259,Z1009,Z1009⟩,⟨(R u45 Z1892 45),Z6006,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2602 113),Z6976,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u85 (R u65 Z226 65) 85),Z3811,Z7837,(R u85 (R u65 Z226 65) 85)⟩,⟨(R u90 Z1336 90),(R (R (R Z5388 u62 62) u84 84) u126 126),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2057,Z6334,Z2057,Z2057⟩,⟨(R u87 Z2820 87),Z7148,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u90 Z501 90),Z4532,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1467,Z5710,Z1467,Z1467⟩,⟨(R u107 Z2234 107),Z6719,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3005 43),(R Z7345 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u78 Z715 78),Z5002,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5788 u62 62) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6844,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u128 Z3298 128),(R Z7458 u94 94),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,(R Z7735 u94 94),(R u1 Z44 1)⟩,⟨(R u22 Z1115 22),Z5284,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1966,Z6082,Z1966,Z1966⟩,⟨Z2650,(R Z7003 u94 94),Z2650,Z2650⟩⟩,⟨⟨(R u8 Z304 8),Z3858,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1362,(R Z5407 u84 84),Z1362,Z1362⟩,⟨Z2078,Z6466,Z2078,Z2078⟩,⟨Z2850,Z7230,Z2850,Z2850⟩⟩,⟨⟨(R u107 Z554 107),Z4608,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1579,Z5731,Z1579,Z1579⟩,⟨(R u43 Z2250 43),Z6752,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3061,(R (R Z7367 u16 16) u94 94),Z3061,Z3061⟩⟩,⟨⟨Z774,Z5023,Z774,Z774⟩,⟨Z1776,(R (R Z5812 u62 62) u126 126),Z1776,Z1776⟩,⟨(R u128 Z2478 128),Z6872,(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨Z3322,Z7506,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3679,(R Z7769 u94 94),(R u1 Z104 1)⟩,⟨(R u87 (R u85 Z1190 85) 87),(R Z5354 u84 84),(R u87 (R u85 Z1190 85) 87),(R u87 (R u85 Z1190 85) 87)⟩,⟨Z1989,Z6186,Z1989,Z1989⟩,⟨Z2681,Z7043,Z2681,Z2681⟩⟩,⟨⟨(R u8 Z366 8),Z3886,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1404,Z5660,Z1404,Z1404⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6552,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2879,Z7279,Z2879,Z2879⟩⟩,⟨⟨Z602,(R (R Z4732 u62 62) u126 126),Z602,Z602⟩,⟨Z1610,Z5753,Z1610,Z1610⟩,⟨(R u45 Z2300 45),Z6782,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u128 Z3096 128),(R Z7389 u16 16),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R Z907 u26 26),Z5043,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1833,Z5838,Z1833,Z1833⟩,⟨(R u113 Z2513 113),(R Z6917 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3427,Z7547,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z156,Z3758,(R Z7789 u94 94),Z156⟩,⟨(R (R (R Z1253 u72 72) u84 84) u86 86),(R (R (R Z5371 u62 62) u84 84) u126 126),(R (R (R Z1253 u72 72) u84 84) u86 86),(R (R (R Z1253 u72 72) u84 84) u86 86)⟩,⟨Z2026,(R Z6278 u16 16),Z2026,Z2026⟩,⟨Z2763,Z7078,Z2763,Z2763⟩⟩,⟨⟨Z463,(R (R (R Z4308 u62 62) u84 84) u126 126),Z463,Z463⟩,⟨Z1432,(R (R Z5685 u62 62) u126 126),Z1432,Z1432⟩,⟨(R u43 Z2212 43),Z6606,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2937 113),(R Z7312 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4944 u84 84),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5770,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 Z2322 109),Z6803,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3232 u64 64),Z7428,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z993,(R Z5201 u84 84),Z993,Z993⟩,⟨Z1870,(R (R Z5860 u62 62) u126 126),Z1870,Z1870⟩,⟨(R u113 Z2550 113),Z6938,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3495,Z7650,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3585,Z7676,(R u65 Z25 65)⟩,⟨(R u87 (R u85 Z1083 85) 87),(R (R Z5266 u62 62) u126 126),(R u87 (R u85 Z1083 85) 87),(R u87 (R u85 Z1083 85) 87)⟩,⟨(R u109 Z1925 109),Z6044,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2612 113),Z6980,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u85 (R u65 Z237 65) 85),Z3825,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u90 Z1343 90),(R Z5394 u84 84),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2061,Z6356,Z2061,Z2061⟩,⟨(R u87 Z2828 87),(R Z7176 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z512,(R (R Z4547 u62 62) u126 126),Z512,Z512⟩,⟨(R u85 Z1506 85),Z5714,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u107 Z2238 107),Z6724,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3028 107),(R (R Z7353 u16 16) u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R u78 Z721 78) u94 94),Z5008,(R (R u78 Z721 78) u94 94),(R (R u78 Z721 78) u94 94)⟩,⟨Z1748,(R (R Z5794 u62 62) u126 126),Z1748,Z1748⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6850 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u128 Z3308 128),Z7464,(R u128 Z3308 128),(R u128 Z3308 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3637,Z7741,(R u65 Z64 65)⟩,⟨(R u87 (R u85 Z1177 85) 87),(R (R Z5290 u62 62) u126 126),(R u87 (R u85 Z1177 85) 87),(R u87 (R u85 Z1177 85) 87)⟩,⟨Z1973,(R Z6106 u16 16),Z1973,Z1973⟩,⟨Z2660,(R Z7007 u94 94),Z2660,Z2660⟩⟩,⟨⟨(R u87 Z342 87),Z3862,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1384,(R (R (R Z5413 u62 62) u84 84) u126 126),Z1384,Z1384⟩,⟨Z2086,Z6476,Z2086,Z2086⟩,⟨Z2859,Z7249,Z2859,Z2859⟩⟩,⟨⟨Z559,Z4632,Z559,Z559⟩,⟨Z1588,Z5737,Z1588,Z1588⟩,⟨(R u107 Z2270 107),(R Z6764 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3075 u64 64),(R Z7372 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z806 78),(R (R Z5027 u62 62) u126 126),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1781,(R (R Z5816 u62 62) u126 126),Z1781,Z1781⟩,⟨(R u49 Z2490 49),Z6886,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3326,Z7525,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,(R Z7774 u94 94),(R u65 Z118 65)⟩,⟨(R u87 Z1199 87),(R Z5358 u84 84),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1993,(R Z6236 u16 16),Z1993,Z1993⟩,⟨(R u113 Z2713 113),(R Z7058 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z4115 u62 62) u126 126),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1410,Z5665,Z1410,Z1410⟩,⟨Z2175,(R Z6574 u94 94),Z2175,Z2175⟩,⟨(R u128 Z2883 128),(R (R Z7298 u16 16) u94 94),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z609,Z4928,Z609,Z609⟩,⟨Z1614,Z5757,Z1614,Z1614⟩,⟨(R u45 Z2309 45),Z6786,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3105,Z7399,Z3105,Z3105⟩⟩,⟨⟨(R Z958 u23 23),(R (R Z5049 u62 62) u126 126),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1849,(R (R Z5845 u62 62) u126 126),Z1849,Z1849⟩,⟨(R u113 (R Z2521 u81 81) 113),(R (R Z6923 u16 16) u94 94),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3436,Z7555,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z161,Z3762,Z7798,Z161⟩,⟨(R Z1278 u26 26),(R Z5375 u84 84),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2043,Z6302,Z2043,Z2043⟩,⟨(R Z2783 u86 86),Z7112,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R Z483 u26 26),Z4480,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1440 90),(R (R Z5696 u62 62) u126 126),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2221 43),Z6614,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2960,(R Z7317 u16 16),Z2960,Z2960⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4949 u84 84),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1657,Z5774,Z1657,Z1657⟩,⟨(R u109 Z2326 109),Z6822,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3237,Z7432,Z3237,Z3237⟩⟩,⟨⟨Z997,(R Z5205 u84 84),Z997,Z997⟩,⟨Z1879,(R (R Z5868 u62 62) u126 126),Z1879,Z1879⟩,⟨(R u113 Z2554 113),Z6943,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3501,(R Z7655 u94 94),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3598,Z7682,(R u65 Z32 65)⟩,⟨(R u22 Z1107 22),Z5270,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1943,Z6056,Z1943,Z1943⟩,⟨Z2626,Z6994,Z2626,Z2626⟩⟩,⟨⟨(R u8 Z251 8),Z3830,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u90 Z1353 90),(R Z5399 u84 84),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u8 Z2065 8),Z6372,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R u87 Z2833 87),Z7190,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u43 Z530 43),Z4572,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1515 u94 94),Z5720,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨Z2242,(R Z6732 u16 16),Z2242,Z2242⟩,⟨(R u107 Z3037 107),(R Z7358 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z746 u16 16),Z5012,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1756,(R (R Z5800 u62 62) u126 126),Z1756,Z1756⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6854 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u128 (R Z3312 u126 126) 128),Z7475,(R u128 (R Z3312 u126 126) 128),(R u128 (R Z3312 u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,Z7751,(R u65 Z68 65)⟩,⟨(R u87 Z1181 87),(R (R Z5301 u62 62) u126 126),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1981,Z6132,Z1981,Z1981⟩,⟨Z2668,Z7014,Z2668,Z2668⟩⟩,⟨⟨(R Z348 u72 72),Z3868,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1389,(R (R (R Z5417 u62 62) u84 84) u126 126),Z1389,Z1389⟩,⟨(R Z2097 u72 72),Z6486,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2867,Z7255,Z2867,Z2867⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4668 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1601,Z5742,Z1601,Z1601⟩,⟨(R u107 Z2274 107),(R Z6771 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u128 Z3083 128),(R Z7377 u16 16),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u78 Z815 78),Z5031,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u43 Z1792 43),Z5822,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2499 49),Z6895,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3392,(R Z7532 u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3708,(R Z7779 u94 94),(R u65 Z128 65)⟩,⟨(R u22 Z1214 22),(R Z5362 u84 84),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2006,(R Z6254 u16 16),Z2006,Z2006⟩,⟨(R u113 (R u85 Z2720 85) 113),(R Z7063 u16 16),(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩⟩,⟨⟨Z406,Z4220,Z406,Z406⟩,⟨Z1418,Z5669,Z1418,Z1418⟩,⟨Z2198,(R Z6582 u94 94),Z2198,Z2198⟩,⟨Z2889,(R Z7302 u16 16),Z2889,Z2889⟩⟩,⟨⟨Z613,Z4932,Z613,Z613⟩,⟨(R u87 Z1618 87),Z5761,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2313 109),Z6790,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3143 109),Z7405,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u87 Z979 87),(R (R Z5054 u62 62) u126 126),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1858,Z5849,Z1858,Z1858⟩,⟨(R u49 Z2525 49),(R Z6927 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3462,(R Z7634 u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3771,Z7809,(R (R Z188 u72 72) u84 84)⟩,⟨(R u90 Z1284 90),(R Z5379 u84 84),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2048,(R Z6314 u94 94),Z2048,Z2048⟩,⟨Z2787,Z7130,Z2787,Z2787⟩⟩,⟨⟨(R u90 Z488 90),Z4499,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1446,Z5702,Z1446,Z1446⟩,⟨(R u43 Z2225 43),Z6658,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u90 Z2982 90),(R Z7335 u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u109 Z663 109),Z4992,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1668,Z5778,Z1668,Z1668⟩,⟨(R u45 Z2330 45),Z6827,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 Z3242 128),Z7447,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z1001,Z5248,Z1001,Z1001⟩,⟨Z1883,(R Z5968 u16 16),Z1883,Z1883⟩,⟨(R u113 Z2558 113),(R Z6950 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3512,Z7660,Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3560,Z7665,(R u1 Z9 1)⟩,⟨Z1006,(R (R Z5256 u62 62) u126 126),Z1006,Z1006⟩,⟨Z1888,(R Z5994 u94 94),Z1888,Z1888⟩,⟨(R u49 Z2587 49),(R Z6973 u94 94),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3795,Z7833,(R (R Z193 u72 72) u84 84)⟩,⟨Z1296,(R Z5385 u84 84),Z1296,Z1296⟩,⟨Z2054,Z6326,Z2054,Z2054⟩,⟨Z2816,(R Z7140 u94 94),Z2816,Z2816⟩⟩,⟨⟨(R u78 Z498 78),Z4513,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1458,(R (R Z5707 u62 62) u126 126),Z1458,Z1458⟩,⟨(R u107 Z2230 107),Z6714,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2993 u126 126),(R Z7340 u16 16),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u78 Z708 78),Z4998,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5784 u62 62) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6841,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u128 Z3295 128),(R Z7455 u94 94),(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3617,Z7719,(R u1 Z39 1)⟩,⟨(R u22 Z1112 22),Z5279,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1962,Z6072,Z1962,Z1962⟩,⟨Z2647,Z6999,Z2647,Z2647⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3847,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5404 u84 84),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2070,(R Z6458 u94 94),Z2070,Z2070⟩,⟨Z2844,Z7213,Z2844,Z2844⟩⟩,⟨⟨(R u107 Z547 107),Z4588,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1575,Z5725,Z1575,Z1575⟩,⟨(R u43 Z2247 43),Z6742,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3047,(R (R Z7364 u16 16) u94 94),Z3047,Z3047⟩⟩,⟨⟨Z758,(R (R Z5019 u62 62) u126 126),Z758,Z758⟩,⟨Z1772,Z5807,Z1772,Z1772⟩,⟨(R (R Z2459 u16 16) u64 64),Z6869,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3317,Z7502,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3671,Z7759,(R u1 Z91 1)⟩,⟨(R u87 (R u85 Z1187 85) 87),(R (R Z5312 u62 62) u126 126),(R u87 (R u85 Z1187 85) 87),(R u87 (R u85 Z1187 85) 87)⟩,⟨Z1986,Z6148,Z1986,Z1986⟩,⟨(R Z2678 u84 84),Z7031,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u8 Z360 8),Z3883,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1395,Z5657,Z1395,Z1395⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6536 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u128 Z2875 128),(R Z7261 u94 94),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z596,(R (R Z4724 u62 62) u126 126),Z596,Z596⟩,⟨(R u87 Z1606 87),(R (R Z5750 u62 62) u126 126),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨Z2294,(R Z6776 u16 16),Z2294,Z2294⟩,⟨(R u128 Z3091 128),(R Z7385 u16 16),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5040 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1827 107),Z5834,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2509 113),(R Z6908 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3413,Z7539,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3722,(R Z7785 u94 94),(R u8 Z148 8)⟩,⟨(R u8 Z1220 8),(R Z5368 u84 84),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2022,(R Z6270 u16 16),Z2022,Z2022⟩,⟨(R u22 Z2738 22),Z7070,(R u22 Z2738 22),(R u22 Z2738 22)⟩⟩,⟨⟨(R u65 Z449 65),Z4252,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1423,Z5677,Z1423,Z1423⟩,⟨Z2204,(R Z6588 u94 94),Z2204,Z2204⟩,⟨(R u113 Z2924 113),(R Z7309 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z618,(R Z4941 u84 84),Z618,Z618⟩,⟨Z1630,Z5767,Z1630,Z1630⟩,⟨(R u109 Z2319 109),Z6800,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3153 u126 126),(R Z7425 u94 94),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z990,(R Z5198 u84 84),Z990,Z990⟩,⟨Z1863,(R (R Z5855 u62 62) u126 126),Z1863,Z1863⟩,⟨(R u49 Z2531 49),Z6934,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3488,Z7646,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3578,Z7673,(R u65 Z21 65)⟩,⟨Z1014,Z5261,Z1014,Z1014⟩,⟨(R u45 Z1898 45),Z6008,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2603 113),Z6977,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3820,Z7838,(R u65 Z227 65)⟩,⟨(R u90 Z1337 90),(R Z5389 u84 84),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u8 Z2058 8),Z6336,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2821,Z7159,Z2821,Z2821⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4536,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1489,Z5711,Z1489,Z1489⟩,⟨(R u107 Z2235 107),Z6720,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u43 Z3007 43),(R Z7347 u16 16),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R (R u78 Z718 78) u94 94),Z5003,(R (R u78 Z718 78) u94 94),(R (R u78 Z718 78) u94 94)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5789,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6846,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u128 Z3299 128),(R Z7459 u94 94),(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,(R Z7736 u94 94),(R u1 Z45 1)⟩,⟨(R u22 (R Z1120 u21 21) 22),Z5285,(R u22 (R Z1120 u21 21) 22),(R u22 (R Z1120 u21 21) 22)⟩,⟨Z1967,Z6086,Z1967,Z1967⟩,⟨Z2651,(R Z7004 u94 94),Z2651,Z2651⟩⟩,⟨⟨(R u8 Z305 8),Z3859,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1365,(R Z5409 u84 84),Z1365,Z1365⟩,⟨Z2080,Z6468,Z2080,Z2080⟩,⟨Z2852,Z7232,Z2852,Z2852⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4613 u62 62) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1582,Z5732,Z1582,Z1582⟩,⟨(R u43 Z2251 43),Z6754,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3067,(R (R Z7368 u16 16) u94 94),Z3067,Z3067⟩⟩,⟨⟨Z775,Z5024,Z775,Z775⟩,⟨Z1778,Z5813,Z1778,Z1778⟩,⟨(R u128 Z2480 128),Z6874,(R u128 Z2480 128),(R u128 Z2480 128)⟩,⟨Z3323,Z7507,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3680,(R Z7770 u94 94),(R u65 Z115 65)⟩,⟨(R u87 Z1192 87),(R Z5355 u84 84),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1990,Z6188,Z1990,Z1990⟩,⟨(R u49 Z2682 49),(R Z7053 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z369 8),Z4080,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1407,(R (R Z5661 u62 62) u126 126),Z1407,Z1407⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6554,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u128 Z2880 128),(R Z7293 u16 16),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z603,(R Z4921 u84 84),Z603,Z603⟩,⟨Z1611,Z5754,Z1611,Z1611⟩,⟨(R u45 Z2301 45),Z6783,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u128 Z3097 128),(R Z7390 u16 16),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R u90 Z929 90),Z5044,(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1837,(R (R Z5841 u62 62) u126 126),Z1837,Z1837⟩,⟨(R u113 Z2515 113),(R Z6918 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3432,Z7549,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3759,(R Z7791 u94 94),(R u8 Z158 8)⟩,⟨Z1254,(R Z5372 u84 84),Z1254,Z1254⟩,⟨Z2028,(R Z6280 u16 16),Z2028,Z2028⟩,⟨Z2772,(R Z7086 u94 94),Z2772,Z2772⟩⟩,⟨⟨Z474,(R Z4312 u84 84),Z474,Z474⟩,⟨Z1433,(R (R Z5691 u62 62) u126 126),Z1433,Z1433⟩,⟨(R u43 Z2213 43),Z6608,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2942,(R Z7314 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4946 u84 84),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5771,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 Z2323 109),Z6819,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3234 u64 64),Z7429,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z994,(R Z5202 u84 84),Z994,Z994⟩,⟨Z1873,(R (R Z5862 u62 62) u126 126),Z1873,Z1873⟩,⟨(R u113 Z2551 113),Z6940,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3496,(R Z7652 u94 94),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3589,Z7678,(R u65 Z27 65)⟩,⟨(R u87 (R u85 Z1084 85) 87),Z5267,(R u87 (R u85 Z1084 85) 87),(R u87 (R u85 Z1084 85) 87)⟩,⟨(R u109 Z1930 109),Z6046,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2614 113),(R Z6983 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),Z3826,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u90 Z1347 90),(R (R (R Z5395 u62 62) u84 84) u126 126),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u8 Z2062 8),Z6364,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u87 Z2829 87),(R (R Z7179 u16 16) u94 94),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4548 u62 62) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u85 Z1507 85),(R (R Z5715 u62 62) u126 126),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u107 Z2239 107),Z6725,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3031 107),(R Z7354 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),Z5009,(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨Z1749,Z5795,Z1749,Z1749⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6851 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u128 Z3309 128),Z7468,(R u128 Z3309 128),(R u128 Z3309 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,Z7744,(R u65 Z65 65)⟩,⟨(R u87 (R u85 Z1178 85) 87),Z5293,(R u87 (R u85 Z1178 85) 87),(R u87 (R u85 Z1178 85) 87)⟩,⟨Z1975,(R Z6108 u16 16),Z1975,Z1975⟩,⟨Z2662,Z7009,Z2662,Z2662⟩⟩,⟨⟨(R u87 Z343 87),Z3863,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1385,(R Z5414 u84 84),Z1385,Z1385⟩,⟨Z2087,Z6478,Z2087,Z2087⟩,⟨(R Z2864 u64 64),Z7251,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z565,(R (R Z4644 u62 62) u126 126),Z565,Z565⟩,⟨Z1591,Z5738,Z1591,Z1591⟩,⟨(R u107 Z2271 107),(R Z6767 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3077 u64 64),(R Z7373 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u78 Z807 78),Z5028,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1782,Z5818,Z1782,Z1782⟩,⟨(R u49 Z2491 49),Z6889,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3328,Z7526,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3688,(R Z7776 u94 94),(R u65 Z125 65)⟩,⟨Z1201,(R Z5359 u84 84),Z1201,Z1201⟩,⟨Z1994,(R Z6240 u16 16),Z1994,Z1994⟩,⟨(R u113 (R u85 Z2714 85) 113),(R (R Z7059 u16 16) u94 94),(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R Z4116 u62 62) u126 126),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1411,Z5666,Z1411,Z1411⟩,⟨Z2176,(R Z6576 u94 94),Z2176,Z2176⟩,⟨(R u128 Z2884 128),(R Z7299 u16 16),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z610,Z4929,Z610,Z610⟩,⟨(R u87 Z1615 87),Z5758,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 Z2310 45),Z6787,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u45 Z3117 45),Z7401,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z959 u23 23),Z5051,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1850,Z5846,Z1850,Z1850⟩,⟨Z2522,(R Z6924 u16 16),Z2522,Z2522⟩,⟨Z3437,Z7557,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z165,Z3763,Z7799,Z165⟩,⟨(R Z1279 u26 26),(R Z5376 u84 84),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2044,Z6304,Z2044,Z2044⟩,⟨(R (R Z2784 u86 86) u126 126),Z7113,(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4484,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1442 90),Z5699,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2222 43),Z6616,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z2971 u26 26) u62 62),(R Z7332 u16 16),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R u109 Z657 109),(R (R (R Z4950 u62 62) u84 84) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u128 Z1658 128),Z5775,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u109 Z2327 109),Z6823,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u128 Z3238 128),Z7438,(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩,⟨⟨Z998,(R (R (R Z5206 u62 62) u84 84) u126 126),Z998,Z998⟩,⟨Z1880,(R (R Z5869 u62 62) u126 126),Z1880,Z1880⟩,⟨(R u113 Z2555 113),Z6944,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3503,(R Z7656 u94 94),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3613,Z7683,(R (R u65 Z34 65) u81 81)⟩,⟨(R u22 Z1108 22),Z5271,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1953,Z6058,Z1953,Z1953⟩,⟨Z2628,Z6995,Z2628,Z2628⟩⟩,⟨⟨(R u8 Z260 8),Z3831,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z5400 u84 84),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2066,Z6384,Z2066,Z2066⟩,⟨Z2834,Z7196,Z2834,Z2834⟩⟩,⟨⟨(R u43 Z531 43),Z4576,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u22 Z1521 22),Z5721,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u43 Z2243 43),Z6733,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3041 107),(R Z7359 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z747 u16 16),Z5013,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1768,Z5801,Z1768,Z1768⟩,⟨Z2435,Z6856,Z2435,Z2435⟩,⟨(R u128 (R Z3313 u126 126) 128),Z7479,(R u128 (R Z3313 u126 126) 128),(R u128 (R Z3313 u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3652,Z7752,(R u65 Z69 65)⟩,⟨(R u87 Z1182 87),(R (R Z5305 u62 62) u126 126),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1982,(R Z6134 u94 94),Z1982,Z1982⟩,⟨Z2671,Z7018,Z2671,Z2671⟩⟩,⟨⟨(R u8 Z354 8),Z3875,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1390,Z5653,Z1390,Z1390⟩,⟨(R Z2098 u72 72),Z6488,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u128 Z2868 128),(R Z7257 u94 94),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4688 u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1602,(R (R Z5745 u62 62) u126 126),Z1602,Z1602⟩,⟨(R u107 Z2275 107),(R Z6772 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u128 Z3085 128),(R Z7378 u16 16),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R u78 Z816 78),Z5032,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1807,(R (R Z5826 u62 62) u126 126),Z1807,Z1807⟩,⟨(R u49 Z2505 49),Z6897,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3394,(R Z7533 u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3715,(R Z7780 u94 94),(R u65 Z130 65)⟩,⟨(R u22 (R u8 Z1215 8) 22),(R Z5363 u84 84),(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨Z2017,(R Z6256 u16 16),Z2017,Z2017⟩,⟨(R u113 (R u85 Z2725 85) 113),(R Z7064 u16 16),(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4224,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1419,(R (R Z5670 u62 62) u126 126),Z1419,Z1419⟩,⟨Z2200,(R Z6584 u94 94),Z2200,Z2200⟩,⟨(R u49 Z2902 49),(R Z7303 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z614,Z4934,Z614,Z614⟩,⟨Z1621,Z5763,Z1621,Z1621⟩,⟨(R u109 Z2314 109),Z6791,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3145 109),Z7406,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u87 Z980 87),Z5055,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1859,(R (R Z5850 u62 62) u126 126),Z1859,Z1859⟩,⟨(R u49 Z2526 49),(R Z6928 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3463,Z7639,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3773,Z7810,(R Z189 u72 72)⟩,⟨(R u90 Z1286 90),(R (R (R Z5380 u62 62) u84 84) u126 126),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2049,(R Z6316 u94 94),Z2049,Z2049⟩,⟨Z2795,Z7133,Z2795,Z2795⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z4505 u62 62) u126 126),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1449,(R (R Z5703 u62 62) u126 126),Z1449,Z1449⟩,⟨(R u107 Z2226 107),Z6674,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2986,(R Z7336 u16 16),Z2986,Z2986⟩⟩,⟨⟨(R u109 Z664 109),Z4993,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u128 Z1669 128),Z5779,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u45 Z2331 45),(R Z6830 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 Z3244 128),Z7448,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z1002,Z5251,Z1002,Z1002⟩,⟨Z1884,Z5972,Z1884,Z1884⟩,⟨Z2574,Z6953,Z2574,Z2574⟩,⟨Z3527,Z7661,Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3561,Z7667,(R u1 Z18 1)⟩,⟨Z1007,Z5257,Z1007,Z1007⟩,⟨Z1889,(R Z5996 u94 94),Z1889,Z1889⟩,⟨(R u49 Z2588 49),Z6974,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3799,Z7834,(R u65 Z221 65)⟩,⟨(R Z1306 u81 81),(R Z5386 u84 84),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2055,Z6328,Z2055,Z2055⟩,⟨(R u87 Z2817 87),(R Z7141 u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u90 Z499 90),Z4515,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1464 u84 84),Z5708,(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u107 Z2232 107),(R Z6715 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2999,(R Z7341 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z710 78),Z4999,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5786 u62 62) u126 126),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 Z2360 109),Z6842,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u128 Z3296 128),(R Z7456 u94 94),(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3618,(R Z7733 u94 94),(R u1 Z41 1)⟩,⟨(R u22 Z1113 22),Z5281,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1964,Z6074,Z1964,Z1964⟩,⟨Z2648,(R Z7001 u94 94),Z2648,Z2648⟩⟩,⟨⟨Z300,Z3848,Z300,Z300⟩,⟨Z1360,(R Z5405 u84 84),Z1360,Z1360⟩,⟨Z2076,(R Z6460 u94 94),Z2076,Z2076⟩,⟨Z2846,Z7228,Z2846,Z2846⟩⟩,⟨⟨(R u107 Z548 107),Z4592,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1576,Z5728,Z1576,Z1576⟩,⟨(R u43 Z2248 43),Z6743,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3052,(R (R Z7365 u16 16) u94 94),Z3052,Z3052⟩⟩,⟨⟨Z772,Z5020,Z772,Z772⟩,⟨Z1774,(R (R Z5809 u62 62) u126 126),Z1774,Z1774⟩,⟨(R (R Z2460 u16 16) u64 64),Z6870,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3318,(R Z7503 u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3672,Z7761,(R u1 Z92 1)⟩,⟨(R u87 (R u85 Z1188 85) 87),(R Z5352 u84 84),(R u87 (R u85 Z1188 85) 87),(R u87 (R u85 Z1188 85) 87)⟩,⟨Z1987,Z6154,Z1987,Z1987⟩,⟨(R Z2679 u84 84),Z7032,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R u8 Z363 8),Z3884,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1397,Z5658,Z1397,Z1397⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6538,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u128 Z2877 128),Z7267,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z597,(R (R Z4729 u62 62) u126 126),Z597,Z597⟩,⟨(R u87 Z1607 87),Z5751,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2298 45),Z6779,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3092,(R Z7386 u16 16),Z3092,Z3092⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5041,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1828 107),(R (R Z5835 u62 62) u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2511 113),Z6909,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3417,Z7542,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3735,(R Z7787 u94 94),(R u8 Z152 8)⟩,⟨(R u8 Z1221 8),(R Z5369 u84 84),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2023,(R Z6272 u16 16),Z2023,Z2023⟩,⟨(R u22 Z2750 22),(R Z7073 u94 94),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z455,(R Z4280 u84 84),Z455,Z455⟩,⟨Z1430,(R (R Z5678 u62 62) u126 126),Z1430,Z1430⟩,⟨Z2205,(R Z6592 u94 94),Z2205,Z2205⟩,⟨(R u113 Z2928 113),(R Z7310 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4942 u84 84),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1636,Z5768,Z1636,Z1636⟩,⟨(R u109 Z2320 109),Z6801,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3211,Z7426,Z3211,Z3211⟩⟩,⟨⟨Z991,(R Z5199 u84 84),Z991,Z991⟩,⟨Z1867,(R (R Z5858 u62 62) u126 126),Z1867,Z1867⟩,⟨(R u49 Z2532 49),Z6936,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3489,Z7647,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3581,Z7674,(R u65 Z23 65)⟩,⟨Z1015,Z5263,Z1015,Z1015⟩,⟨(R u109 Z1918 109),Z6012,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2604 113),Z6978,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u85 (R u65 Z232 65) 85),Z3821,Z7840,(R u85 (R u65 Z232 65) 85)⟩,⟨(R u90 Z1341 90),(R Z5392 u84 84),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u8 Z2059 8),Z6338,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R u87 Z2822 87),Z7160,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u78 Z503 78),Z4540,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1490 u21 21),Z5712,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u107 Z2236 107),Z6721,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3009 43),(R Z7348 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u78 Z719 78),Z5005,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1731,Z5791,Z1731,Z1731⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6848 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u128 Z3300 128),Z7462,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,(R Z7737 u94 94),(R u65 Z62 65)⟩,⟨(R u87 (R u85 Z1175 85) 87),Z5287,(R u87 (R u85 Z1175 85) 87),(R u87 (R u85 Z1175 85) 87)⟩,⟨Z1969,Z6094,Z1969,Z1969⟩,⟨Z2652,(R Z7005 u94 94),Z2652,Z2652⟩⟩,⟨⟨(R u8 Z309 8),Z3860,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1371,(R (R (R Z5410 u62 62) u84 84) u126 126),Z1371,Z1371⟩,⟨Z2081,Z6470,Z2081,Z2081⟩,⟨Z2853,Z7234,Z2853,Z2853⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4615 u62 62) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1584,Z5734,Z1584,Z1584⟩,⟨(R u43 Z2252 43),(R Z6755 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3072,(R Z7370 u16 16),Z3072,Z3072⟩⟩,⟨⟨Z776,Z5025,Z776,Z776⟩,⟨Z1779,(R (R Z5814 u62 62) u126 126),Z1779,Z1779⟩,⟨(R u128 Z2481 128),Z6875,(R u128 Z2481 128),(R u128 Z2481 128)⟩,⟨Z3324,Z7508,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3682,(R Z7771 u94 94),(R u65 Z116 65)⟩,⟨(R u87 Z1193 87),(R Z5356 u84 84),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1991,(R Z6198 u94 94),Z1991,Z1991⟩,⟨(R u113 Z2708 113),(R Z7054 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z372 8),Z4092,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1408,Z5662,Z1408,Z1408⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6570 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u128 Z2881 128),(R Z7295 u16 16),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨Z605,Z4925,Z605,Z605⟩,⟨(R u87 Z1612 87),Z5755,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2306 45),(R Z6784 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3098,(R Z7392 u16 16),Z3098,Z3098⟩⟩,⟨⟨(R (R (R Z932 u81 81) u84 84) u86 86),(R (R Z5045 u62 62) u126 126),(R (R (R Z932 u81 81) u84 84) u86 86),(R (R (R Z932 u81 81) u84 84) u86 86)⟩,⟨Z1843,Z5843,Z1843,Z1843⟩,⟨(R u113 Z2516 113),(R Z6920 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3433,Z7552,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3760,(R Z7792 u94 94),(R u8 Z159 8)⟩,⟨(R Z1275 u26 26),(R Z5373 u84 84),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2032,(R Z6284 u16 16),Z2032,Z2032⟩,⟨(R Z2781 u126 126),Z7088,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4472,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1435 u26 26),Z5692,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2214 43),Z6610,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2946,(R Z7315 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4947 u84 84),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5772 u62 62) u126 126),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2324 109),(R Z6820 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3235 u64 64),Z7430,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z995,(R Z5203 u84 84),Z995,Z995⟩,⟨Z1876,(R (R Z5864 u62 62) u126 126),Z1876,Z1876⟩,⟨(R u113 Z2552 113),Z6941,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3498,(R Z7653 u94 94),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3591,Z7679,(R u65 Z28 65)⟩,⟨(R (R u85 (R Z1093 u81 81) 85) u86 86),Z5268,(R (R u85 (R Z1093 u81 81) 85) u86 86),(R (R u85 (R Z1093 u81 81) 85) u86 86)⟩,⟨(R u109 Z1931 109),Z6053,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2616 113),Z6986,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z247,Z3828,Z247,Z247⟩,⟨(R u90 Z1348 90),(R Z5396 u84 84),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2063,(R Z6366 u94 94),Z2063,Z2063⟩,⟨(R u87 Z2831 87),(R Z7180 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u43 Z522 43),Z4556,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u85 Z1509 85),Z5716,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u107 Z2240 107),Z6727,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3033 107),(R Z7355 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R u78 Z723 78) u94 94),(R (R Z5010 u62 62) u126 126),(R (R u78 Z723 78) u94 94),(R (R u78 Z723 78) u94 94)⟩,⟨Z1754,Z5798,Z1754,Z1754⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6852 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u128 Z3310 128),Z7470,(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,Z7748,(R u65 Z66 65)⟩,⟨(R u87 Z1179 87),(R (R Z5296 u62 62) u126 126),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1976,Z6110,Z1976,Z1976⟩,⟨Z2665,Z7010,Z2665,Z2665⟩⟩,⟨⟨(R u87 Z345 87),Z3864,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1387,(R (R (R Z5415 u62 62) u84 84) u126 126),Z1387,Z1387⟩,⟨Z2089,Z6480,Z2089,Z2089⟩,⟨(R Z2865 u64 64),Z7252,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z568,Z4648,Z568,Z568⟩,⟨Z1599,Z5739,Z1599,Z1599⟩,⟨(R u107 Z2272 107),(R Z6769 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3078 u64 64),(R Z7374 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z809,Z5029,Z809,Z809⟩,⟨Z1784,Z5819,Z1784,Z1784⟩,⟨(R u49 Z2492 49),Z6891,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3339,Z7527,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3690,(R Z7777 u94 94),(R u65 Z126 65)⟩,⟨(R u22 Z1212 22),(R Z5360 u84 84),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z1995,(R Z6246 u16 16),Z1995,Z1995⟩,⟨(R u113 Z2718 113),(R Z7061 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4208,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1412,Z5667,Z1412,Z1412⟩,⟨Z2177,(R Z6578 u94 94),Z2177,Z2177⟩,⟨Z2885,(R Z7300 u16 16),Z2885,Z2885⟩⟩,⟨⟨Z611,Z4930,Z611,Z611⟩,⟨(R u87 Z1616 87),(R (R Z5759 u62 62) u126 126),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 Z2311 45),Z6788,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u45 Z3119 45),(R Z7402 u94 94),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z960,(R (R Z5052 u62 62) u126 126),Z960,Z960⟩,⟨Z1853,Z5847,Z1853,Z1853⟩,⟨(R u49 Z2523 49),(R Z6925 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3439,Z7558,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z176,Z3764,Z7804,Z176⟩,⟨(R u90 Z1281 90),(R Z5377 u84 84),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2046,Z6310,Z2046,Z2046⟩,⟨(R (R Z2785 u86 86) u126 126),Z7114,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4492,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1443 90),(R (R Z5700 u62 62) u126 126),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2223 43),Z6630,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z2972 u26 26) u62 62),(R Z7333 u16 16),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4951 u84 84),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u128 Z1660 128),Z5776,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u109 Z2328 109),Z6824,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 Z3239 128),(R Z7444 u94 94),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨Z999,(R Z5207 u84 84),Z999,Z999⟩,⟨Z1881,(R (R Z5871 u62 62) u126 126),Z1881,Z1881⟩,⟨(R u113 Z2556 113),Z6947,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3505,(R Z7657 u94 94),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3614,(R Z7699 u94 94),Z35⟩,⟨(R u22 Z1109 22),Z5274,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1955,Z6062,Z1955,Z1955⟩,⟨Z2633,Z6996,Z2633,Z2633⟩⟩,⟨⟨(R u22 (R u8 Z263 8) 22),Z3837,(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨(R (R u90 Z1355 90) u94 94),(R (R (R Z5401 u62 62) u84 84) u126 126),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u8 Z2067 8),Z6386,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2840,(R Z7206 u94 94),Z2840,Z2840⟩⟩,⟨⟨Z533,(R (R Z4581 u62 62) u126 126),Z533,Z533⟩,⟨(R (R (R Z1542 u14 14) u26 26) u62 62),Z5722,(R (R (R Z1542 u14 14) u26 26) u62 62),(R (R (R Z1542 u14 14) u26 26) u62 62)⟩,⟨(R u43 Z2244 43),Z6734,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3042 107),(R Z7360 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z748 u16 16),Z5015,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1769,Z5802,Z1769,Z1769⟩,⟨(R Z2456 u64 64),Z6857,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u128 (R Z3314 u126 126) 128),Z7480,(R u128 (R Z3314 u126 126) 128),(R u128 (R Z3314 u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3653,Z7754,(R u65 Z70 65)⟩,⟨(R u87 Z1184 87),Z5306,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1983,(R Z6136 u94 94),Z1983,Z1983⟩,⟨Z2675,Z7022,Z2675,Z2675⟩⟩,⟨⟨(R u8 Z356 8),Z3880,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1391,Z5654,Z1391,Z1391⟩,⟨(R Z2099 u72 72),(R Z6498 u94 94),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u128 Z2871 128),(R Z7258 u94 94),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4704 u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u87 Z1603 87),Z5746,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u107 Z2276 107),(R Z6773 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3087,(R Z7379 u16 16),Z3087,Z3087⟩⟩,⟨⟨(R u78 Z819 78),Z5033,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u107 Z1815 107),Z5828,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2506 113),(R Z6901 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3395,(R Z7534 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z139,Z3716,(R Z7782 u94 94),Z139⟩,⟨(R u22 Z1216 22),(R Z5364 u84 84),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2018,(R (R Z6258 u16 16) u94 94),Z2018,Z2018⟩,⟨(R u113 (R u85 Z2726 85) 113),(R Z7065 u16 16),(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4232,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1420,Z5671,Z1420,Z1420⟩,⟨Z2201,(R Z6585 u94 94),Z2201,Z2201⟩,⟨(R u49 Z2908 49),(R Z7304 u16 16),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z615,(R (R Z4935 u62 62) u126 126),Z615,Z615⟩,⟨Z1625,Z5764,Z1625,Z1625⟩,⟨(R u109 Z2315 109),Z6794,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3147 109),Z7407,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u87 Z981 87),(R (R Z5056 u62 62) u126 126),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1860,Z5851,Z1860,Z1860⟩,⟨(R u49 Z2528 49),(R Z6929 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3464,(R Z7643 u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3774,Z7812,(R (R Z190 u72 72) u84 84)⟩,⟨(R u90 Z1287 90),(R Z5381 u84 84),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2050,Z6318,Z2050,Z2050⟩,⟨(R Z2809 u23 23),Z7135,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4507 u62 62) u126 126),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u90 Z1451 90),Z5704,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2227 107),Z6690,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u90 Z2987 90),(R Z7337 u16 16),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u78 Z698 78),Z4995,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u128 Z1670 128),Z5780,(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R u45 Z2334 45),Z6833,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 Z3246 128),Z7449,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z1003,Z5253,Z1003,Z1003⟩,⟨Z1885,Z5976,Z1885,Z1885⟩,⟨(R u49 Z2576 49),Z6955,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3553,Z7662,Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3572,Z7668,(R u65 Z19 65)⟩,⟨Z1008,Z5258,Z1008,Z1008⟩,⟨Z1890,Z6000,Z1890,Z1890⟩,⟨(R u49 Z2591 49),Z6975,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3800,Z7835,(R u65 Z225 65)⟩,⟨(R u90 Z1335 90),(R Z5387 u84 84),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u8 Z2056 8),Z6332,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2819,(R Z7143 u94 94),Z2819,Z2819⟩⟩,⟨⟨Z500,Z4520,Z500,Z500⟩,⟨Z1466,Z5709,Z1466,Z1466⟩,⟨(R u107 Z2233 107),Z6716,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3002 43),(R Z7343 u16 16),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u78 Z712 78),(R (R Z5000 u62 62) u126 126),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5787,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6843,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u128 Z3297 128),(R Z7457 u94 94),(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,(R Z7734 u94 94),(R u1 Z43 1)⟩,⟨(R u22 Z1114 22),(R (R Z5283 u62 62) u126 126),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1965,Z6078,Z1965,Z1965⟩,⟨Z2649,(R Z7002 u94 94),Z2649,Z2649⟩⟩,⟨⟨(R u8 Z302 8),Z3854,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1361,(R (R (R Z5406 u62 62) u84 84) u126 126),Z1361,Z1361⟩,⟨Z2077,Z6464,Z2077,Z2077⟩,⟨Z2847,(R Z7229 u94 94),Z2847,Z2847⟩⟩,⟨⟨(R u107 Z551 107),Z4600,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1578,(R (R Z5730 u62 62) u126 126),Z1578,Z1578⟩,⟨(R u43 Z2249 43),Z6744,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3056,(R (R Z7366 u16 16) u94 94),Z3056,Z3056⟩⟩,⟨⟨Z773,Z5021,Z773,Z773⟩,⟨Z1775,Z5811,Z1775,Z1775⟩,⟨(R u128 Z2475 128),Z6871,(R u128 Z2475 128),(R u128 Z2475 128)⟩,⟨Z3319,Z7505,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3677,Z7766,(R u1 Z100 1)⟩,⟨(R u87 (R u85 Z1189 85) 87),(R Z5353 u84 84),(R u87 (R u85 Z1189 85) 87),(R u87 (R u85 Z1189 85) 87)⟩,⟨Z1988,Z6160,Z1988,Z1988⟩,⟨(R Z2680 u84 84),Z7039,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R u8 Z365 8),Z3885,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1403,Z5659,Z1403,Z1403⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6540,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2878,Z7268,Z2878,Z2878⟩⟩,⟨⟨Z599,(R (R Z4731 u62 62) u126 126),Z599,Z599⟩,⟨(R u87 Z1609 87),(R (R Z5752 u62 62) u126 126),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2299 45),Z6781,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u128 Z3095 128),(R Z7388 u16 16),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨Z883,Z5042,Z883,Z883⟩,⟨(R u107 Z1830 107),(R (R Z5837 u62 62) u126 126),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2512 113),Z6913,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3418,Z7546,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3756,(R Z7788 u94 94),(R u8 Z154 8)⟩,⟨(R u87 Z1236 87),(R Z5370 u84 84),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2025,(R Z6276 u16 16),Z2025,Z2025⟩,⟨(R Z2755 u62 62),Z7077,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z459,(R Z4300 u84 84),Z459,Z459⟩,⟨Z1431,Z5680,Z1431,Z1431⟩,⟨Z2206,(R Z6594 u94 94),Z2206,Z2206⟩,⟨(R u113 Z2934 113),(R (R Z7311 u16 16) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4943 u84 84),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1647 u64 64),Z5769,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u109 Z2321 109),Z6802,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3226,Z7427,Z3226,Z3226⟩⟩,⟨⟨Z992,(R Z5200 u84 84),Z992,Z992⟩,⟨Z1869,Z5859,Z1869,Z1869⟩,⟨(R u113 Z2549 113),(R Z6937 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3493,Z7648,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3582,Z7675,(R u65 Z24 65)⟩,⟨(R u87 (R u85 Z1082 85) 87),Z5265,(R u87 (R u85 Z1082 85) 87),(R u87 (R u85 Z1082 85) 87)⟩,⟨(R u109 Z1924 109),Z6042,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2605 113),Z6979,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3823,Z7843,(R u65 Z233 65)⟩,⟨(R u90 Z1342 90),(R Z5393 u84 84),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2060,Z6340,Z2060,Z2060⟩,⟨(R u87 Z2823 87),(R Z7173 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R Z4545 u62 62) u126 126),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u85 Z1503 85),Z5713,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u107 Z2237 107),(R Z6722 u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u43 Z3018 43),(R Z7350 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z5006,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1742,Z5792,Z1742,Z1742⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6849 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u128 Z3307 128),Z7463,(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,(R Z7739 u94 94),(R u65 Z63 65)⟩,⟨(R u87 (R u85 Z1176 85) 87),Z5289,(R u87 (R u85 Z1176 85) 87),(R u87 (R u85 Z1176 85) 87)⟩,⟨Z1972,(R Z6105 u16 16),Z1972,Z1972⟩,⟨Z2659,(R Z7006 u94 94),Z2659,Z2659⟩⟩,⟨⟨(R u87 Z340 87),Z3861,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1383,(R Z5412 u84 84),Z1383,Z1383⟩,⟨Z2083,Z6472,Z2083,Z2083⟩,⟨Z2856,(R Z7248 u94 94),Z2856,Z2856⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4616 u62 62) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1585,(R (R Z5736 u62 62) u126 126),Z1585,Z1585⟩,⟨(R u107 Z2269 107),Z6758,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3073 u64 64),(R Z7371 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z804 78),Z5026,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1780,Z5815,Z1780,Z1780⟩,⟨Z2483,(R Z6885 u16 16),Z2483,Z2483⟩,⟨Z3325,(R Z7522 u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3683,(R Z7772 u94 94),(R u65 Z117 65)⟩,⟨(R u87 Z1194 87),(R Z5357 u84 84),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1992,(R Z6234 u16 16),Z1992,Z1992⟩,⟨(R u113 Z2712 113),(R Z7056 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R (R Z4113 u62 62) u126 126),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1409,Z5663,Z1409,Z1409⟩,⟨Z2155,(R Z6572 u94 94),Z2155,Z2155⟩,⟨Z2882,(R Z7297 u16 16),Z2882,Z2882⟩⟩,⟨⟨Z608,Z4927,Z608,Z608⟩,⟨(R u87 Z1613 87),Z5756,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2308 45),Z6785,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3102,(R Z7393 u16 16),Z3102,Z3102⟩⟩,⟨⟨(R Z957 u23 23),Z5048,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1847,Z5844,Z1847,Z1847⟩,⟨(R u113 Z2518 113),(R Z6922 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3434,Z7553,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3761,(R Z7794 u94 94),(R u8 Z160 8)⟩,⟨(R Z1276 u26 26),(R Z5374 u84 84),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2038,Z6296,Z2038,Z2038⟩,⟨(R (R Z2782 u86 86) u126 126),(R Z7109 u94 94),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),Z4476,(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨(R Z1437 u26 26),Z5694,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u43 Z2218 43),Z6612,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2949,(R Z7316 u16 16),Z2949,Z2949⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4948 u84 84),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5773,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u109 Z2325 109),Z6821,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3236 u64 64),Z7431,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z996,(R Z5204 u84 84),Z996,Z996⟩,⟨Z1878,(R (R Z5866 u62 62) u126 126),Z1878,Z1878⟩,⟨(R u113 Z2553 113),Z6942,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3500,(R Z7654 u94 94),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3595,Z7680,(R u65 Z30 65)⟩,⟨(R u22 Z1106 22),Z5269,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1939,Z6054,Z1939,Z1939⟩,⟨(R u113 Z2617 113),(R Z6992 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u22 (R u8 Z250 8) 22),Z3829,(R u22 (R u8 Z250 8) 22),(R u22 (R u8 Z250 8) 22)⟩,⟨(R u90 Z1349 90),(R Z5398 u84 84),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u8 Z2064 8),Z6370,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u87 Z2832 87),(R Z7184 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u43 Z525 43),Z4568,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u85 Z1510 85),Z5718,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u107 Z2241 107),Z6729,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3035 107),(R Z7357 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z724,Z5011,Z724,Z724⟩,⟨Z1755,Z5799,Z1755,Z1755⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6853 u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u128 (R Z3311 u126 126) 128),Z7474,(R u128 (R Z3311 u126 126) 128),(R u128 (R Z3311 u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3644,Z7749,(R u65 Z67 65)⟩,⟨(R u87 Z1180 87),Z5297,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1979,Z6124,Z1979,Z1979⟩,⟨Z2666,Z7012,Z2666,Z2666⟩⟩,⟨⟨(R u87 Z346 87),Z3866,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1388,(R Z5416 u84 84),Z1388,Z1388⟩,⟨Z2092,Z6484,Z2092,Z2092⟩,⟨(R Z2866 u64 64),Z7254,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z579,(R (R Z4667 u62 62) u126 126),Z579,Z579⟩,⟨(R u87 Z1600 87),(R (R Z5741 u62 62) u126 126),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u107 Z2273 107),(R (R Z6770 u16 16) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u128 Z3079 128),(R Z7375 u16 16),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨Z813,Z5030,Z813,Z813⟩,⟨(R u43 Z1789 43),(R (R Z5821 u62 62) u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2496 49),(R Z6892 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3357,(R Z7531 u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3707,(R Z7778 u94 94),(R u65 Z127 65)⟩,⟨(R u22 (R u8 Z1213 8) 22),(R (R (R Z5361 u62 62) u84 84) u126 126),(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨Z1996,(R Z6248 u16 16),Z1996,Z1996⟩,⟨(R u113 Z2719 113),(R Z7062 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4216,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1413,Z5668,Z1413,Z1413⟩,⟨Z2178,(R Z6580 u94 94),Z2178,Z2178⟩,⟨(R u128 Z2886 128),(R Z7301 u16 16),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨Z612,Z4931,Z612,Z612⟩,⟨Z1617,Z5760,Z1617,Z1617⟩,⟨(R u45 Z2312 45),Z6789,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 Z3121 45),Z7403,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z962 u23 23),Z5053,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1856,(R (R Z5848 u62 62) u126 126),Z1856,Z1856⟩,⟨(R u49 Z2524 49),(R Z6926 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3460,Z7564,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z182,Z3767,Z7808,Z182⟩,⟨(R u90 Z1283 90),(R Z5378 u84 84),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2047,Z6312,Z2047,Z2047⟩,⟨(R (R Z2786 u86 86) u126 126),(R Z7128 u94 94),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨(R u78 Z486 78),Z4497,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1445,Z5701,Z1445,Z1445⟩,⟨(R u43 Z2224 43),Z6638,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u90 Z2976 90),(R (R Z7334 u16 16) u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u109 Z660 109),Z4991,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u128 Z1661 128),(R (R Z5777 u62 62) u126 126),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨Z2329,Z6825,Z2329,Z2329⟩,⟨(R u128 Z3241 128),Z7445,(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨Z1000,Z5247,Z1000,Z1000⟩,⟨Z1882,(R (R Z5872 u62 62) u126 126),Z1882,Z1882⟩,⟨(R u113 Z2557 113),Z6949,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3506,(R Z7658 u94 94),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3615,(R Z7700 u94 94),(R u1 Z37 1)⟩,⟨(R u22 Z1110 22),(R (R Z5275 u62 62) u126 126),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1956,(R Z6066 u94 94),Z1956,Z1956⟩,⟨Z2645,Z6997,Z2645,Z2645⟩⟩,⟨⟨(R u78 Z282 78),Z3842,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5402 u84 84),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u8 Z2068 8),Z6454,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2841,Z7209,Z2841,Z2841⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4583 u62 62) u126 126),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1572,(R (R Z5723 u62 62) u126 126),Z1572,Z1572⟩,⟨(R u43 Z2245 43),Z6736,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3044 107),(R (R Z7362 u16 16) u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z749 u16 16),Z5017,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1770,Z5804,Z1770,Z1770⟩,⟨(R Z2457 u16 16),Z6859,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u128 Z3315 128),Z7483,(R u128 Z3315 128),(R u128 Z3315 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3654,Z7755,(R u65 Z71 65)⟩,⟨(R u87 (R u85 Z1185 85) 87),(R (R Z5308 u62 62) u126 126),(R u87 (R u85 Z1185 85) 87),(R u87 (R u85 Z1185 85) 87)⟩,⟨Z1984,Z6138,Z1984,Z1984⟩,⟨(R Z2676 u84 84),Z7023,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u8 Z357 8),Z3881,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1393,Z5655,Z1393,Z1393⟩,⟨(R Z2100 u72 72),Z6518,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2873,(R Z7259 u94 94),Z2873,Z2873⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4716 u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1604,(R (R Z5748 u62 62) u126 126),Z1604,Z1604⟩,⟨(R u107 Z2277 107),(R Z6774 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u128 Z3089 128),(R Z7383 u16 16),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z5034 u62 62) u126 126),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u107 Z1818 107),(R (R Z5830 u62 62) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2507 113),Z6905,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3399,(R Z7535 u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z141,Z3719,(R Z7783 u94 94),Z141⟩,⟨(R u22 (R u8 Z1217 8) 22),(R Z5366 u84 84),(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨Z2020,(R (R Z6260 u16 16) u94 94),Z2020,Z2020⟩,⟨Z2734,(R Z7066 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z440 65),Z4240,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1421,Z5672,Z1421,Z1421⟩,⟨Z2202,(R Z6586 u94 94),Z2202,Z2202⟩,⟨Z2916,(R Z7305 u16 16),Z2916,Z2916⟩⟩,⟨⟨Z616,Z4936,Z616,Z616⟩,⟨Z1626,Z5765,Z1626,Z1626⟩,⟨(R u109 Z2316 109),Z6796,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3150 109),Z7408,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z982,(R Z5196 u84 84),Z982,Z982⟩,⟨Z1861,(R (R Z5852 u62 62) u126 126),Z1861,Z1861⟩,⟨(R u49 Z2529 49),(R Z6930 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3465,Z7644,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3793,Z7813,(R Z191 u84 84)⟩,⟨Z1292,(R Z5382 u84 84),Z1292,Z1292⟩,⟨Z2051,Z6320,Z2051,Z2051⟩,⟨(R Z2810 u23 23),(R Z7138 u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4508 u62 62) u126 126),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u90 Z1452 90),(R (R Z5705 u62 62) u126 126),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2228 107),Z6694,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u90 Z2988 90),(R Z7338 u16 16),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u78 Z699 78),Z4996,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u128 Z1671 128),(R (R Z5781 u62 62) u126 126),(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u109 Z2356 109),(R Z6839 u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3248,(R Z7453 u94 94),Z3248,Z3248⟩⟩,⟨⟨Z1004,Z5254,Z1004,Z1004⟩,⟨Z1886,Z5984,Z1886,Z1886⟩,⟨(R u49 Z2578 49),Z6971,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3555,Z7663,Z3555,Z3555⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37364 ok37364)
