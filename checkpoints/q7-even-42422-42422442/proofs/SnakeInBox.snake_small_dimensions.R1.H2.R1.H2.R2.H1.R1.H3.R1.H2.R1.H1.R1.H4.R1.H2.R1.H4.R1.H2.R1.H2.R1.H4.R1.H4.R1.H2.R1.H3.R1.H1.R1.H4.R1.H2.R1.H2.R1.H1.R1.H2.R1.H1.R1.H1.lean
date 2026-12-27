import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s29705 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087260707) (lf 1153051258388316202) (lf 57349)) (node (lf 59926672416811) (lf 7084306412609045069848) (lf 59926672416811) (lf 59926672416811)) (node (lf 8781650092566125297862) (lf 8855337980866691924032) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080994218402152652) (lf 140750642249740) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 92919001325701) (lf 918841537642201128) (lf 8707908139066776682552) (lf 92919001325701)) (node (lf 93696104730989123407855654) (lf 6862963501421172195358) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 679959) (lf 14966882372) (lf 679959) (lf 679959)) (node (lf 8523800691) (lf 936849882931986452) (lf 8523800691) (lf 8523800691))) (node (node (lf 10671546503) (lf 107215269642304) (lf 10671546503) (lf 10671546503)) (node (lf 35738356244511) (lf 6863008542915004121128) (lf 35738356244511) (lf 35738356244511)) (node (lf 761941) (lf 90169080578056) (lf 761941) (lf 761941)) (node (lf 3227913) (lf 127555295051826) (lf 3227913) (lf 3227913))) (node (node (lf 1026913085091496068) (lf 92368641441832) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13893165191) (lf 8855446056262632734764) (lf 13893165191) (lf 13893165191)) (node (lf 16443547813) (lf 114354578161676) (lf 16443547813) (lf 16443547813)) (node (lf 3359055) (lf 7674674287159932289060) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1597579) (lf 116557896908835) (lf 114361826410544) (lf 1597579)) (node (lf 11476983951) (lf 774702707247513624) (lf 11476983951) (lf 11476983951)) (node (lf 114912858317001) (lf 1080969472141819968) (lf 114912858317001) (lf 114912858317001)) (node (lf 16040911055) (lf 11140382740) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476885643) (lf 1080971124496269356) (lf 8781713133058793504830) (lf 11476885643)) (node (lf 9076653869361651925142) (lf 8855256897381701435422) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826967) (lf 950357389318963242) (lf 1826967) (lf 1826967)) (node (lf 17248985305) (lf 1071986461069115412) (lf 17248985305) (lf 17248985305))) (node (node (lf 972878684850667656) (lf 112163273293900) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 105015911309471) (lf 900812292907139112) (lf 105015911309471) (lf 105015911309471)) (node (lf 12986944728738600517712) (lf 7674584199774221926408) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490079) (lf 2097340) (lf 3490079) (lf 3490079))) (node (node (lf 22542605918217) (lf 1008906381753581622) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906181) (lf 864791192469504054) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076870068535266164902) (lf 765702099425329164) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375457) (lf 9002947946860493013028) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221798021) (lf 918841536568459288) (lf 846777896961245234) (lf 13221798021)) (node (lf 62126769446953) (lf 7379562404179991855128) (lf 62126769446953) (lf 62126769446953)) (node (lf 132506252353737) (lf 8855446078252865290324) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312604388730732592) (lf 828752495148040212) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 113810124972175) (lf 100066497904694) (lf 1153052362329145452) (lf 113810124972175)) (node (lf 12953526455) (lf 864777998329970718) (lf 12953526455) (lf 12953526455)) (node (lf 15101272265) (lf 1004407182856798264) (lf 15101272265) (lf 15101272265)) (node (lf 1007675) (lf 17181212708) (lf 1007675) (lf 1007675))) (node (node (lf 14765490330) (lf 131952335110256) (lf 14765490330) (lf 14765490330)) (node (lf 106115624304824) (lf 819749698637578284) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990885) (lf 140746615554056) (lf 1990885) (lf 1990885)) (node (lf 3326251) (lf 17181769832) (lf 3326251) (lf 3326251))) (node (node (lf 57727649128457) (lf 1080969473349779520) (lf 57727649128457) (lf 57727649128457)) (node (lf 15772278987) (lf 1008906380545622070) (lf 15772278987) (lf 15772278987)) (node (lf 16175145161) (lf 882798990016725004) (lf 16175145161) (lf 16175145161)) (node (lf 3342697) (lf 1153025969352065062) (lf 3342697) (lf 3342697)))) (node (node (node (lf 40133852209159) (lf 900827138461597726) (lf 8781587025672157134898) (lf 40133852209159)) (node (lf 3825623061) (lf 7822347312344609701912) (lf 3825623061) (lf 3825623061)) (node (lf 64327135043605) (lf 122607894986764) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913395) (lf 101158828245012) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013723795) (lf 1008913531397734458) (lf 12013723795) (lf 12013723795)) (node (lf 105016045559979) (lf 8265096195010743402526) (lf 105016045559979) (lf 105016045559979)) (node (lf 1810643) (lf 9126903816) (lf 1810643) (lf 1810643)) (node (lf 17248952545) (lf 17181261866) (lf 17248952545) (lf 17248952545))) (node (node (lf 319523) (lf 774706006990356510) (lf 319523) (lf 319523)) (node (lf 97926681115943859833552900) (lf 7822320301741961707564) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852597349) (lf 7674728314962298044424) (lf 7852597349) (lf 7852597349)) (node (lf 3473729) (lf 828752495148138532) (lf 3473729) (lf 3473729))) (node (node (lf 1044936279962452104) (lf 116557897252948) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 990906280989769924) (lf 8855355991966666555450) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16846250155) (lf 936846584397053964) (lf 16846250155) (lf 16846250155)) (node (lf 3416479) (lf 7231925411090868355114) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 107212988088350) (lf 936846584397054000) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 7822176175558769311768) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092016033906830) (lf 8265060184905422045248) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080994217999302828) (lf 1099005860212703244) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 110511187435657) (lf 92369916510248) (lf 9003074058645175894072) (lf 110511187435657)) (node (lf 101717107957911) (lf 7600833264370896437278) (lf 101717107957911) (lf 101717107957911)) (node (lf 974871) (lf 1004393987374891044) (lf 974871) (lf 974871)) (node (lf 13798732086116386390070) (lf 114361826410516) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1253401) (lf 954873085252239432) (lf 1253401) (lf 1253401)) (node (lf 69823350956063) (lf 8855256902879259574312) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843421) (lf 97865662087176) (lf 1843421) (lf 1843421)) (node (lf 3195149) (lf 12617973816) (lf 3195149) (lf 3195149))) (node (node (lf 10847144904496058220550) (lf 918828891647868972) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535120437257) (lf 7527109351664846848054) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944167) (lf 17180033036) (lf 7449944167) (lf 7449944167)) (node (lf 3539279) (lf 1153022670682914852) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1089541) (lf 131954482741360) (lf 1062953972912341040) (lf 1089541)) (node (lf 16040419471) (lf 7600878297068635340824) (lf 16040419471) (lf 16040419471)) (node (lf 123709085573321) (lf 954873080621727816) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856946257) (lf 12348489748) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1207006482449645572) (lf 878307492667850806) (lf 1153055657777070142) (lf 1207006482449645572)) (node (lf 1515577) (lf 7527109338470707314718) (lf 1515577) (lf 1515577)) (node (lf 9076798002143725928598) (lf 1044951123436044330) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17248887001) (lf 91270471270436) (lf 17248887001) (lf 17248887001))) (node (node (lf 2080595987) (lf 1008922871206674467) (lf 2080595987) (lf 2080595987)) (node (lf 1581121) (lf 954855488435683368) (lf 1581121) (lf 1581121)) (node (lf 1585320401457315920) (lf 6789149491433807593480) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227941) (lf 17181425726) (lf 3227941) (lf 3227941))) (node (node (lf 57727649128487) (lf 900822189719748666) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262142083443769540) (lf 900819989488533558) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129453998121) (lf 855774093314916364) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490145) (lf 1153051257985663012) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2617368583) (lf 1008913529116033048) (lf 9002839868166017318962) (lf 2617368583)) (node (lf 1466419) (lf 8265006119719660945432) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906966728) (lf 122604673466376) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 141303419363561) (lf 140748494503956) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10671480967) (lf 864793387533336634) (lf 10671480967) (lf 10671480967)) (node (lf 106115288604825) (lf 8265042151815214858270) (lf 106115288604825) (lf 106115288604825)) (node (lf 14564270233) (lf 1062972119954849848) (lf 14564270233) (lf 14564270233)) (node (lf 138004951548090) (lf 107763280150566) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 1302559) (lf 774702708455473176) (lf 1302559) (lf 1302559)) (node (lf 140750441906360) (lf 8264979109117012951084) (lf 140750441906360) (lf 140750441906360)) (node (lf 1990887) (lf 8707664918298619166728) (lf 1990887) (lf 1990887)) (node (lf 3326257) (lf 17181868148) (lf 3326257) (lf 3326257))) (node (node (lf 128104447402149) (lf 954873081829687368) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928820162629) (lf 7600923351756606799930) (lf 59928820162629) (lf 59928820162629)) (node (lf 8855486620552901755048) (lf 140748897206284) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3211631) (lf 1153035864956862502) (lf 3211631) (lf 3211631)))) (node (node (node (lf 40134926082057) (lf 954870333990141982) (lf 8781713126461723738162) (lf 40134926082057)) (node (lf 7852154901) (lf 8855392002071987912728) (lf 7852154901) (lf 7852154901)) (node (lf 134704738771141) (lf 116011227922452) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662515) (lf 129749620228116) (lf 16443662515) (lf 16443662515))) (node (node (lf 1677893637) (lf 102265521160250) (lf 1677893637) (lf 1677893637)) (node (lf 103916399583387) (lf 1008893186406088734) (lf 103916399583387) (lf 103916399583387)) (node (lf 2056415) (lf 801715503818178568) (lf 2056415) (lf 2056415)) (node (lf 3187075) (lf 13153894448) (lf 3187075) (lf 3187075))) (node (node (lf 1368227) (lf 900806796556959774) (lf 1368227) (lf 1368227)) (node (lf 117111478853765) (lf 7600977387255553949740) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 9002947931467330224136) (lf 7315693637) (lf 7315693637)) (node (lf 3178821) (lf 1044925280483147812) (lf 3178821) (lf 3178821))) (node (node (lf 10994736873683535806474) (lf 6198817661073102192664) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1062970472298815684) (lf 8855364999165921312826) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 7584194637) (lf 140749434142732) (lf 7584194637) (lf 7584194637)) (node (lf 3539325) (lf 8707691958588081111082) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1335429) (lf 94567664214060) (lf 1098976173398310960) (lf 1335429)) (node (lf 103915460059301) (lf 6862963498122637312024) (lf 103915460059301) (lf 103915460059301)) (node (lf 62127843434573) (lf 8265069192104676802624) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826572574799) (lf 140753863868428) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7379382255801213173892) (lf 864785697394393132) (lf 1062953978281427006) (lf 7379382255801213173892)) (node (lf 135802102669479) (lf 774706005782396958) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777863) (lf 1004417077119418404) (lf 1777863) (lf 1777863)) (node (lf 16577880247) (lf 1062953972912341012) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330573011789929414664) (lf 109964250038344) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823216672799) (lf 837761898123837480) (lf 69823216672799) (lf 69823216672799)) (node (lf 794719) (lf 127552476479496) (lf 794719) (lf 794719)) (node (lf 3293455) (lf 127555697705016) (lf 3293455) (lf 3293455))) (node (node (lf 127005875314855) (lf 1080958478233501740) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135164195684672269221896) (lf 8855274924974350483510) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577798375) (lf 393228) (lf 16577798375) (lf 16577798375)) (node (lf 3490133) (lf 7674701308757696561188) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630585349) (lf 878294296514854936) (lf 1098992666072973360) (lf 4630585349)) (node (lf 104465014505614) (lf 819738703521300504) (lf 104465014505614) (lf 104465014505614)) (node (lf 123709085573265) (lf 8265096220299510841420) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856716849) (lf 13959299092) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1171471) (lf 927848737836482614) (lf 9003056057440805912656) (lf 1171471)) (node (lf 35737953558553) (lf 8855274911780210950174) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973385241) (lf 140752455024682) (lf 5973385241) (lf 5973385241)) (node (lf 1153056760913527000) (lf 101166076067876) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 1269907) (lf 116559172321364) (lf 1269907) (lf 1269907)) (node (lf 175926223028280) (lf 6863008545114027376684) (lf 175926223028280) (lf 175926223028280)) (node (lf 1153045214564942040) (lf 6567806576947399835656) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211559) (lf 134153572876356) (lf 3211559) (lf 3211559))) (node (node (lf 31339370061861) (lf 1008908580776837178) (lf 31339370061861) (lf 31339370061861)) (node (lf 8560262142083443769480) (lf 8855355989767643299894) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13282128667113555558440) (lf 91262686642188) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3228003) (lf 828753594659766310) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13355786375) (lf 878294296917508126) (lf 8707718984583891894322) (lf 13355786375)) (node (lf 133603213631667) (lf 7822320290746845429784) (lf 133603213631667) (lf 133603213631667)) (node (lf 8855446076609906933904) (lf 122604673695752) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 141303419347153) (lf 801734195516096532) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 114908697059465) (lf 927843783054671907) (lf 114908697059465) (lf 114908697059465)) (node (lf 864792845495894168) (lf 7822338308443889827870) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 761883) (lf 1098994320306765886) (lf 761883) (lf 761883)) (node (lf 208915397443676) (lf 134151559610406) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 10551960982613777367054) (lf 900803498022076440) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1630403) (lf 7527136367765052981292) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 8560117987306438590472) (lf 1925315) (lf 1925315)) (node (lf 3359035) (lf 8560036937906308562980) (lf 3359035) (lf 3359035))) (node (node (lf 128105521160357) (lf 1008918476381487180) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928551661581) (lf 864793391492759610) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960491) (lf 104457765781516) (lf 7449960491) (lf 7449960491)) (node (lf 3482023) (lf 828755793683021866) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740205152083657170948) (lf 89620801896478) (lf 855787295641944120) (lf 9740205152083657170948)) (node (lf 7852040213) (lf 1080947481909264408) (lf 7852040213) (lf 7852040213)) (node (lf 1098997070630109380) (lf 17181696020) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2007157) (lf 828760191729549332) (lf 2007157) (lf 2007157))) (node (node (lf 3691192343) (lf 927848738507571264) (lf 3691192343) (lf 3691192343)) (node (lf 9224227824150619963546) (lf 7084324435803647606824) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2056395) (lf 1062924286097981448) (lf 2056395) (lf 2056395)) (node (lf 3252619) (lf 15972810800) (lf 3252619) (lf 3252619))) (node (node (lf 3020234789) (lf 1008893187614048286) (lf 3020234789) (lf 3020234789)) (node (lf 7822338331541218279556) (lf 918828890439909420) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906709733) (lf 1153051256106614792) (lf 15906709733) (lf 15906709733)) (node (lf 3342661) (lf 6789203550022498926628) (lf 3342661) (lf 3342661))) (node (node (lf 15772000427) (lf 7084261376612771282968) (lf 15772000427) (lf 15772000427)) (node (lf 100949364644900102929465414) (lf 954865384040333370) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110016382146554406048989228) (lf 140749836845068) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3441023) (lf 140750106214442) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1335431) (lf 105564056191040) (lf 1062950674377408560) (lf 1335431)) (node (lf 103365704237220) (lf 7600833261072361553944) (lf 103365704237220) (lf 103365704237220)) (node (lf 53331750395977) (lf 8855392024062220468288) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192090831) (lf 8560090969007209201678) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7379454317793767399556) (lf 918828887084204067) (lf 9002947961154144174142) (lf 7379454317793767399556)) (node (lf 100617327796375) (lf 7527091324072197799966) (lf 100617327796375) (lf 100617327796375)) (node (lf 2023635) (lf 950352991003951142) (lf 2023635) (lf 2023635)) (node (lf 17249001705) (lf 1098992666072973332) (lf 17249001705) (lf 17249001705))) (node (node (lf 101715094462601) (lf 1008918477656555596) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953575607) (lf 8265006128515753967656) (lf 12953575607) (lf 12953575607)) (node (lf 1843423) (lf 6125057697579801018376) (lf 1843423) (lf 1843423)) (node (lf 3522841) (lf 12752224318) (lf 3522841) (lf 3522841))) (node (node (lf 8486322021408760414342) (lf 900819990696493110) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 110514274869385) (lf 7600923349557583544374) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 15570108428) (lf 16040911047) (lf 16040911047)) (node (lf 3359067) (lf 9002866882067200196644) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483200005) (lf 878304192119652376) (lf 1099008059235991600) (lf 2483200005)) (node (lf 130854635749518) (lf 7822257240352062128152) (lf 130854635749518) (lf 130854635749518)) (node (lf 114912724066449) (lf 1008918475173527628) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129454063665) (lf 2097172) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 87420906365067) (lf 1008906378532118582) (lf 1153055658985029712) (lf 87420906365067)) (node (lf 3825541145) (lf 7600923336363444011038) (lf 3825541145) (lf 3825541145)) (node (lf 15101272277) (lf 17181696048) (lf 15101272277) (lf 15101272277)) (node (lf 1153056760108089528) (lf 114360215797796) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 10671579275) (lf 1080987063388209219) (lf 10671579275) (lf 10671579275)) (node (lf 106115691421881) (lf 7600878308063751618604) (lf 106115691421881) (lf 106115691421881)) (node (lf 876647) (lf 828737101985349640) (lf 876647) (lf 876647)) (node (lf 3162411) (lf 17181573200) (lf 3162411) (lf 3162411))) (node (node (lf 57728185999397) (lf 918839886764146752) (lf 57728185999397) (lf 57728185999397)) (node (lf 7181295691) (lf 8265096208204882935862) (lf 7181295691) (lf 7181295691)) (node (lf 15638257865) (lf 801734195516096524) (lf 15638257865) (lf 15638257865)) (node (lf 3178857) (lf 6789203551122010554406) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11208417415) (lf 878301993499017246) (lf 8560172053591711318066) (lf 11208417415)) (node (lf 1089971177395601554) (lf 7822338305145354944536) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1728707) (lf 1004417075240370184) (lf 1728707) (lf 1728707)) (node (lf 1085498367919587536) (lf 1062942977795899412) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 13959831694) (lf 954870335869190202) (lf 13959831694) (lf 13959831694)) (node (lf 11585104751532957909034) (lf 7822347315643144585246) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 614427) (lf 140752455336016) (lf 614427) (lf 614427)) (node (lf 14093884496544902398014) (lf 107763548586026) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 999903581552459918) (lf 1008889889079164952) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 55530505183301) (lf 8855301941074556616748) (lf 55530505183301) (lf 55530505183301)) (node (lf 1597603) (lf 8560145008904202862600) (lf 1597603) (lf 1597603)) (node (lf 3350935) (lf 7010528450110397169700) (lf 3350935) (lf 3350935))) (node (node (lf 1044936279962468516) (lf 1008919575893114958) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 130306155323589) (lf 900822188511789114) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726059) (lf 134148203610124) (lf 15906726059) (lf 15906726059)) (node (lf 3187075) (lf 1044928579018031146) (lf 3187075) (lf 3187075)))) (node (node (node (lf 110511187370119) (lf 878304193193394216) (lf 1153025970560024632) (lf 110511187370119)) (node (lf 34638441930791) (lf 7822176178857304195102) (lf 34638441930791) (lf 34638441930791)) (node (lf 974937) (lf 1540179) (lf 974937) (lf 974937)) (node (lf 16443662549) (lf 1062947375842476052) (lf 16443662549) (lf 16443662549))) (node (node (lf 10268893319) (lf 1008913531800387648) (lf 10268893319) (lf 10268893319)) (node (lf 12953559213) (lf 7822194198753371848744) (lf 12953559213) (lf 12953559213)) (node (lf 6510321749) (lf 765686706262409224) (lf 6510321749) (lf 6510321749)) (node (lf 3514795) (lf 12617924658) (lf 3514795) (lf 3514795))) (node (node (lf 125905424130181) (lf 864783497096069160) (lf 125905424130181) (lf 125905424130181)) (node (lf 5302198343) (lf 927836089694666796) (lf 5302198343) (lf 5302198343)) (node (lf 16443613413) (lf 3221389324) (lf 16443613413) (lf 16443613413)) (node (lf 3490121) (lf 9002812838871671652388) (lf 3490121) (lf 3490121))) (node (node (lf 8633913990596238000266) (lf 8855148807692109463576) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100949364644899552838074382) (lf 7527172407557188288576) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057823949) (lf 1062953972912341004) (lf 132507057823949) (lf 132507057823949)) (node (lf 107212987195422) (lf 8560226092389193351210) (lf 107212987195422) (lf 107212987195422)))))) (node (node (node (node (node (lf 90117) (lf 89620399390744) (lf 1153055656434892842) (lf 90117)) (node (lf 24741897609229) (lf 7379454317788934766616) (lf 24741897609229) (lf 24741897609229)) (node (lf 8191291231262545068174) (lf 900825487046672448) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1080994218402152620) (lf 1098992666072973324) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 110511187370117) (lf 1008898686447255592) (lf 8781695115361749106744) (lf 110511187370117)) (node (lf 93696104730989123407855638) (lf 7084324430306089467934) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778263) (lf 15839420524) (lf 778263) (lf 778263)) (node (lf 8523800679) (lf 1062950674377408532) (lf 8523800679) (lf 8523800679))) (node (node (lf 12282224791) (lf 918844288233209928) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956091) (lf 7084369471799921393704) (lf 69823350956091) (lf 69823350956091)) (node (lf 761933) (lf 91268592222216) (lf 761933) (lf 761933)) (node (lf 3293449) (lf 129754318340146) (lf 3293449) (lf 3293449))) (node (node (lf 1026915284114751620) (lf 819749699845537836) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8486430125394151096454) (lf 1008900882987483180) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369543845) (lf 127550328307724) (lf 15369543845) (lf 15369543845)) (node (lf 3408207) (lf 8560118002699601379364) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1335443) (lf 116557896908867) (lf 129754989428784) (lf 1335443)) (node (lf 16040419495) (lf 6863008534118911098904) (lf 16040419495) (lf 16040419495)) (node (lf 123709085573325) (lf 7822338331533634011208) (lf 123709085573325) (lf 123709085573325)) (node (lf 1080995317913796814) (lf 11408850964) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 13624500363) (lf 107213927465004) (lf 9003074061943710777406) (lf 13624500363)) (node (lf 9076626847213796245654) (lf 819742002056183838) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023623) (lf 950360687853895722) (lf 2023623) (lf 2023623)) (node (lf 17248985273) (lf 1099008059235991572) (lf 17248985273) (lf 17248985273))) (node (node (lf 972878684850667656) (lf 954876383787122766) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12819325087) (lf 7822338313941447966760) (lf 12819325087) (lf 12819325087)) (node (lf 12986944728738600517712) (lf 8560027915313891016712) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522847) (lf 129755123646526) (lf 3522847) (lf 3522847))) (node (node (lf 57727112241189) (lf 1080963975791640630) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502109321) (lf 7600959378354602573878) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 801730896981164044) (lf 1908841) (lf 1908841)) (node (lf 3408225) (lf 1153035864822644772) (lf 3408225) (lf 3408225)))) (node (node (node (lf 107763146489989) (lf 927848735823216664) (lf 7010591508201761865778) (lf 107763146489989)) (node (lf 1369129474381414440) (lf 7527136356769936703512) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 123709085524113) (lf 1008922873220038740) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192107241) (lf 936838887815544852) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13892722831) (lf 107214598553654) (lf 1153055660864077932) (lf 13892722831)) (node (lf 101717107875993) (lf 7527172388865490616350) (lf 101717107875993) (lf 101717107875993)) (node (lf 1843417) (lf 1004410481391730744) (lf 1843417) (lf 1843417)) (node (lf 8523833403) (lf 93469628776486) (lf 8523833403) (lf 8523833403))) (node (node (lf 14765490330) (lf 131954482593904) (lf 14765490330) (lf 14765490330)) (node (lf 1153027620231151800) (lf 7084387488397454164012) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876163) (lf 7231925392399170682888) (lf 1876163) (lf 1876163)) (node (lf 3178801) (lf 130857722298476) (lf 3178801) (lf 3178801))) (node (node (lf 57728185999369) (lf 105562780975168) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893197963) (lf 1080963974583681078) (lf 13893197963) (lf 13893197963)) (node (lf 16175145129) (lf 1044928579017981964) (lf 16175145129) (lf 16175145129)) (node (lf 3178861) (lf 1153029267886997542) (lf 3178861) (lf 3178861)))) (node (node (node (lf 40134925950983) (lf 918841536971112478) (lf 1153035865762168882) (lf 40134925950983)) (node (lf 7852204083) (lf 8855364980474223640600) (lf 7852204083) (lf 7852204083)) (node (lf 102762974726248130400632900) (lf 17181696012) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852679219) (lf 107756703318036) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013756563) (lf 1080966172666970147) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648939) (lf 8855392005370522796062) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810635) (lf 747672307484426248) (lf 1810635) (lf 1810635)) (node (lf 17248952513) (lf 11945787440) (lf 17248952513) (lf 17248952513))) (node (node (lf 352291) (lf 819742003264143390) (lf 352291) (lf 352291)) (node (lf 117111747322053) (lf 8265042159511796252716) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258181) (lf 8560226073697495678984) (lf 7047258181) (lf 7047258181)) (node (lf 3506497) (lf 103365099257892) (lf 3506497) (lf 3506497))) (node (node (lf 1400875) (lf 1080987065535823968) (lf 1400875) (lf 1400875)) (node (lf 1062963875027697860) (lf 918836587021303866) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15772246187) (lf 1044932977064558604) (lf 15772246187) (lf 15772246187)) (node (lf 3441021) (lf 8560090984400371990570) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1106053) (lf 107213659177000) (lf 1044932977064558640) (lf 1106053)) (node (lf 59926672416805) (lf 8264898033328603856920) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712209) (lf 8855355995265201438784) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 140753058463756) (lf 1957999) (lf 1957999))) (node (node (lf 110512261177481) (lf 107213659029544) (lf 1153051259327840312) (lf 110512261177481)) (node (lf 105015777091751) (lf 7822194193255813709854) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038938879508502) (lf 950352990869733412) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2023667) (lf 134153036005396) (lf 2023667) (lf 2023667))) (node (node (lf 13745439023113) (lf 1008916280780783688) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638576148511) (lf 819747499614322728) (lf 34638576148511) (lf 34638576148511)) (node (lf 14832804045) (lf 101164197019656) (lf 14832804045) (lf 14832804045)) (node (lf 3244301) (lf 104465953177656) (lf 3244301) (lf 3244301))) (node (node (lf 88859811120682653817520134) (lf 927836090902626348) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259970569) (lf 7600896327959819272246) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 11006148620) (lf 7047274535) (lf 7047274535)) (node (lf 3391829) (lf 1062952877159186468) (lf 3391829) (lf 3391829)))) (node (node (node (lf 872488965) (lf 13087408254) (lf 140750239547440) (lf 872488965)) (node (lf 12819161231) (lf 7822239225953552613400) (lf 12819161231) (lf 12819161231)) (node (lf 132505178595529) (lf 1080973870188331080) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856946225) (lf 1540116) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1207006484530044938) (lf 900827140072210486) (lf 1153035866970128452) (lf 1207006484530044938)) (node (lf 4362543159) (lf 7600896314765679738910) (lf 4362543159) (lf 4362543159)) (node (lf 1777753) (lf 1062965521945559082) (lf 1777753) (lf 1777753)) (node (lf 17248886969) (lf 93469494558756) (lf 17248886969) (lf 17248886969))) (node (node (lf 2080595979) (lf 1008922871206674499) (lf 2080595979) (lf 2080595979)) (node (lf 35738356228145) (lf 8855446054063609479208) (lf 35738356228145) (lf 35738356228145)) (node (lf 141302345441489) (lf 7674593206973476683784) (lf 141302345441489) (lf 141302345441489)) (node (lf 3309861) (lf 114362363281476) (lf 3309861) (lf 3309861))) (node (node (lf 31338833174537) (lf 918836588229263418) (lf 31338833174537) (lf 31338833174537)) (node (lf 7969930299079227113608) (lf 7600977392753112088630) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282160193960349040712) (lf 1098968476816801804) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3514795) (lf 1153055656032239652) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9597689991) (lf 1080971123154092056) (lf 1153022671622438962) (lf 9597689991)) (node (lf 3959873587) (lf 8855301930079440338968) (lf 3959873587) (lf 3959873587)) (node (lf 8265082710607389065360) (lf 950349690455752712) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 141303419363537) (lf 828753594659684372) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 13892706439) (lf 878307492936286266) (lf 13892706439) (lf 13892706439)) (node (lf 12953526441) (lf 8855337962174994251806) (lf 12953526441) (lf 12953526441)) (node (lf 1777817) (lf 1071979319209607224) (lf 1777817) (lf 1777817)) (node (lf 1711434936395595868) (lf 114360350015526) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10551960965571011592206) (lf 819738704729260056) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1597507) (lf 8855274919476792344620) (lf 1597507) (lf 1597507)) (node (lf 1892547) (lf 8781451894593591590920) (lf 1892547) (lf 1892547)) (node (lf 3506485) (lf 747687701318516772) (lf 3506485) (lf 3506485))) (node (node (lf 101716168335497) (lf 1008916277358231624) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535388872717) (lf 7822284280641524072506) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925227) (lf 97859890708492) (lf 1925227) (lf 1925227)) (node (lf 3285391) (lf 1153049059096592422) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740205152082650513412) (lf 1008895937332641822) (lf 9003074055346641010738) (lf 9740205152082650513412)) (node (lf 3825508373) (lf 954846692342661144) (lf 3825508373) (lf 3825508373)) (node (lf 9003002018649834406084) (lf 122608700391444) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880243) (lf 130849266073620) (lf 16577880243) (lf 16577880243))) (node (node (lf 5704458261) (lf 107214866989114) (lf 5704458261) (lf 5704458261)) (node (lf 138001394393259) (lf 1080950780444147742) (lf 138001394393259) (lf 138001394393259)) (node (lf 1826971) (lf 855758700151930888) (lf 1826971) (lf 1826971)) (node (lf 3195139) (lf 13959299120) (lf 3195139) (lf 3195139))) (node (node (lf 1400995) (lf 918821195066474526) (lf 1400995) (lf 1400995)) (node (lf 125908377247941) (lf 7822338316140471222316) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693605) (lf 1153035862943596552) (lf 7315693605) (lf 7315693605)) (node (lf 3195205) (lf 1062939679261065252) (lf 3195205) (lf 3195205))) (node (node (lf 90068884532266470469812234) (lf 6346391613663047041048) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 61028331806735) (lf 927843786276061242) (lf 61028331806735) (lf 61028331806735)) (node (lf 7584194605) (lf 936849882931986444) (lf 7584194605) (lf 7584194605)) (node (lf 3359103) (lf 9002839863767970807850) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1597573) (lf 107213927612460) (lf 140749434142768) (lf 1597573)) (node (lf 130303739125925) (lf 7084324427007554584600) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412361) (lf 8855365002464456196160) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438324303) (lf 1062927584632930318) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7379454313395251101828) (lf 864785690951942188) (lf 1071961177536184382) (lf 7379454313395251101828)) (node (lf 105015642841255) (lf 6863008537417445982238) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023641) (lf 1044951123033391140) (lf 2023641) (lf 2023641)) (node (lf 16577781943) (lf 140750239547412) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330573028832560988180) (lf 927853686511222860) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115691405495) (lf 7527136365566029725736) (lf 106115691405495) (lf 106115691405495)) (node (lf 778319) (lf 129751499767816) (lf 778319) (lf 778319)) (node (lf 3375385) (lf 129754720993336) (lf 3375385) (lf 3375385))) (node (node (lf 12282290311) (lf 94567664697388) (lf 12282290311) (lf 12282290311)) (node (lf 99135754527527676485877768) (lf 837769594705231926) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257863) (lf 12348489740) (lf 15638257863) (lf 15638257863)) (node (lf 3359063) (lf 8560145024297365651492) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1409392645) (lf 878296495538143256) (lf 140751447654448) (lf 1409392645)) (node (lf 130854635782310) (lf 7084387477402337886232) (lf 130854635782310) (lf 130854635782310)) (node (lf 132505178595473) (lf 8855392030659290234956) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129722695761) (lf 15570108436) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 43432789794827) (lf 954870335600754742) (lf 1153049061915164752) (lf 43432789794827)) (node (lf 31339772715033) (lf 837756400565698590) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510288969) (lf 122607894986800) (lf 6510288969) (lf 6510288969)) (node (lf 1153056760913526968) (lf 12617809956) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1269899) (lf 116561319805012) (lf 1269899) (lf 1269899)) (node (lf 175926223028272) (lf 7084369473998944649260) (lf 175926223028272) (lf 175926223028272)) (node (lf 1153045214564909264) (lf 7674611221371986198536) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3227943) (lf 17181474884) (lf 3227943) (lf 3227943))) (node (node (lf 26940786647049) (lf 1080966174814896186) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443753096) (lf 918834387998048310) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13282160193960348811304) (lf 1044926379994693644) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3260771) (lf 1044926379994775590) (lf 3260771) (lf 3260771)))) (node (node (node (lf 10134610055) (lf 774708756708950046) (lf 9002866889763781591090) (lf 10134610055)) (node (lf 133602945163411) (lf 8855337958876459368472) (lf 133602945163411) (lf 133602945163411)) (node (lf 8855446076609772716176) (lf 1004400582565707784) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 141303419314385) (lf 828755793682972692) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 9731948680) (lf 927843783054745658) (lf 9731948680) (lf 9731948680)) (node (lf 1531963) (lf 8265060166213724373022) (lf 1531963) (lf 1531963)) (node (lf 680011) (lf 140751649882174) (lf 680011) (lf 680011)) (node (lf 1711434936395595868) (lf 17181229094) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 86441664369572064459407374) (lf 918817896531591192) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1663171) (lf 7600923344060025405484) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 1153022668803866632) (lf 1925283) (lf 1925283)) (node (lf 3391803) (lf 6567806592340562624548) (lf 3391803) (lf 3391803))) (node (node (lf 128104447385737) (lf 1080976070419546188) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827939109294114947140) (lf 7600959380553625829434) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 107756703318028) (lf 16040960235) (lf 16040960235)) (node (lf 3252619) (lf 103365501911082) (lf 3252619) (lf 3252619)))) (node (node (node (lf 84122371432583) (lf 107212987940894) (lf 1098981675520393272) (lf 84122371432583)) (node (lf 1387172460663029780) (lf 6346436652957855711262) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 1098999269653364932) (lf 14161330214) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 958579) (lf 882803388063301652) (lf 958579) (lf 958579))) (node (node (lf 3691241495) (lf 954868685058244672) (lf 3691241495) (lf 3691241495)) (node (lf 9224227823600260169882) (lf 7379472340983537303592) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1663131) (lf 140746615259144) (lf 1663131) (lf 1663131)) (node (lf 3293443) (lf 16375513136) (lf 3293443) (lf 3293443))) (node (node (lf 88255274378863047984037892) (lf 1080950781652107294) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412634141899923931268) (lf 7822347323339725979692) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 163852) (lf 16443580645) (lf 16443580645)) (node (lf 3375433) (lf 846774597486788644) (lf 3375433) (lf 3375433))) (node (node (lf 129205167038635) (lf 7526983234382605828120) (lf 129205167038635) (lf 129205167038635)) (node (lf 100948774286038799349235726) (lf 8855446063959214129210) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057873101) (lf 129754989428748) (lf 132507057873101) (lf 132507057873101)) (node (lf 3473791) (lf 8781505956480817807402) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1597575) (lf 107215269789760) (lf 1071957873766367280) (lf 1597575)) (node (lf 129753983303844) (lf 7822194189957278826520) (lf 129753983303844) (lf 129753983303844)) (node (lf 62127843418185) (lf 954868682575216704) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194347) (lf 8707664921597154050062) (lf 16175194347) (lf 16175194347))) (node (node (lf 1006739467) (lf 918828892922937388) (lf 8707908142365311565886) (lf 1006739467)) (node (lf 105015642742935) (lf 7600878300367170224158) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728663) (lf 122606686961702) (lf 1728663) (lf 1728663)) (node (lf 17249001657) (lf 140751447654420) (lf 17249001657) (lf 17249001657))) (node (node (lf 101165338640520) (lf 1008918479804039244) (lf 101165338640520) (lf 101165338640520)) (node (lf 106115691372703) (lf 8855301938875533361192) (lf 106115691372703) (lf 106115691372703)) (node (lf 1827023) (lf 738665108900970504) (lf 1827023) (lf 1827023)) (node (lf 3359007) (lf 15839232108) (lf 3359007) (lf 3359007))) (node (node (lf 1384489) (lf 918834389206007862) (lf 1384489) (lf 1384489)) (node (lf 114912455614601) (lf 7822284278442500816950) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911015) (lf 15838576652) (lf 16040911015) (lf 16040911015)) (node (lf 3391835) (lf 1153025969217847332) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630683653) (lf 864780748853870616) (lf 140753326932016) (lf 4630683653)) (node (lf 35737416605737) (lf 8264979098121896673304) (lf 35737416605737) (lf 35737416605737)) (node (lf 132506252353741) (lf 1080976069211586636) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488510992464) (lf 765702099425329172) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9731956875) (lf 1008913531129298998) (lf 8781713156148537688168) (lf 9731956875)) (node (lf 35737953443865) (lf 7822284265248361283614) (lf 35737953443865) (lf 35737953443865)) (node (lf 14564368585) (lf 855781791305809970) (lf 14564368585) (lf 14564368585)) (node (lf 1153055660596461752) (lf 127554355527716) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 12550660251) (lf 1080987068958376032) (lf 12550660251) (lf 12550660251)) (node (lf 141300197744829) (lf 7822239236948668891180) (lf 141300197744829) (lf 141300197744829)) (node (lf 106994141370981130044981282) (lf 936823494652854280) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195179) (lf 129757942218856) (lf 3195179) (lf 3195179))) (node (node (lf 57727112224777) (lf 927847086018904128) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893214411) (lf 8855392018564662329398) (lf 13893214411) (lf 13893214411)) (node (lf 15638257833) (lf 828755793682972684) (lf 15638257833) (lf 15638257833)) (node (lf 3211625) (lf 8707664934791293583398) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13356032135) (lf 878304192522305566) (lf 8707746006181656166450) (lf 13356032135)) (node (lf 1089973376418857106) (lf 8265060162915189489688) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1990867) (lf 1044951121154342920) (lf 1990867) (lf 1990867)) (node (lf 1153054011731837136) (lf 1098971775351734292) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 114358941237384) (lf 1008908577555300387) (lf 114358941237384) (lf 114358941237384)) (node (lf 11585104751532957909018) (lf 8265069173412979130398) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1007643) (lf 140753462091886) (lf 1007643) (lf 1007643)) (node (lf 14093884496544365527102) (lf 127554758180906) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 999903581552427150) (lf 1080947483117223960) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 55531042054213) (lf 864785694911365164) (lf 55531042054213) (lf 55531042054213)) (node (lf 8929278100447367282850) (lf 8707718961494147710984) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375425) (lf 9002776810074652622884) (lf 3375425) (lf 3375425))) (node (node (lf 1044928033423917192) (lf 113259362369614) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130306960662733) (lf 7600977394952135344186) (lf 130306960662733) (lf 130306960662733)) (node (lf 16846282987) (lf 17180262412) (lf 16846282987) (lf 16846282987)) (node (lf 3219847) (lf 1098971775351783466) (lf 3219847) (lf 3219847)))) (node (node (node (lf 84122371432581) (lf 864783498371137576) (lf 1153029269094957112) (lf 84122371432581)) (node (lf 65425170178103) (lf 8264898036627138740254) (lf 65425170178103) (lf 65425170178103)) (node (lf 729111) (lf 14161526846) (lf 729111) (lf 729111)) (node (lf 16443547861) (lf 1098976173398310932) (lf 16443547861) (lf 16443547861))) (node (node (lf 12282175639) (lf 1080969474624847936) (lf 12282175639) (lf 12282175639)) (node (lf 105565801365676) (lf 8264916056523206393896) (lf 105565801365676) (lf 105565801365676)) (node (lf 6510321741) (lf 74770012078088) (lf 6510321741) (lf 6510321741)) (node (lf 3547567) (lf 104465550524466) (lf 3547567) (lf 3547567))) (node (node (lf 774711505958748292) (lf 954855489643642920) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13893181639) (lf 8265096202707324796972) (lf 13893181639) (lf 13893181639)) (node (lf 15906676933) (lf 97859890479116) (lf 15906676933) (lf 15906676933)) (node (lf 3375437) (lf 1153019372147982372) (lf 3375437) (lf 3375437))) (node (node (lf 1417261) (lf 711652312464211992) (lf 1417261) (lf 1417261)) (node (lf 131405666967751) (lf 7600959383852160712768) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057823917) (lf 1071961172301299724) (lf 132507057823917) (lf 132507057823917)) (node (lf 107213658325027) (lf 1153035865225297962) (lf 107213658325027) (lf 107213658325027)))))) (node (node (node (node (node (lf 90119) (lf 107212585435160) (lf 828760191729549360) (lf 90119)) (node (lf 59926403964965) (lf 7527028270378879615000) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092566125297806) (lf 7600977398250670227520) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1080994218401956012) (lf 140751447654412) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 110512261111941) (lf 1008913530189774888) (lf 1153049060304551992) (lf 110512261111941)) (node (lf 105015777091763) (lf 7379472335485979164702) (lf 105015777091763) (lf 105015777091763)) (node (lf 974919) (lf 16376291444) (lf 974919) (lf 974919)) (node (lf 8523800631) (lf 1098979471933243412) (lf 8523800631) (lf 8523800631))) (node (node (lf 12282159239) (lf 927851485340483656) (lf 12282159239) (lf 12282159239)) (node (lf 35738356211743) (lf 7822239234749645635624) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101305045) (lf 93467615510536) (lf 15101305045) (lf 15101305045)) (node (lf 3326217) (lf 134152364916786) (lf 3326217) (lf 3326217))) (node (node (lf 10846928731713944436742) (lf 864785696119324716) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1646665) (lf 1080958477025542188) (lf 1646665) (lf 1646665)) (node (lf 9003074085041038983332) (lf 129749619998732) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3457359) (lf 8707691955289546227748) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1597587) (lf 123156242235488) (lf 17181409328) (lf 1597587)) (node (lf 12819193999) (lf 7084369463003828371480) (lf 12819193999) (lf 12819193999)) (node (lf 132505178595533) (lf 7822347338732888768584) (lf 132505178595533) (lf 132505178595533)) (node (lf 1974385) (lf 393236) (lf 1974385) (lf 1974385))) (node (node (lf 909820593553129611) (lf 878304194132918326) (lf 1153051259730493502) (lf 909820593553129611)) (node (lf 9076653869361651826838) (lf 7084387480700872769566) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1630359) (lf 1004403883382341674) (lf 1630359) (lf 1630359)) (node (lf 16443580601) (lf 140753326931988) (lf 16443580601) (lf 16443580601))) (node (node (lf 118759605084296) (lf 1008919579315667022) (lf 118759605084296) (lf 118759605084296)) (node (lf 12819292319) (lf 7822347321140702724136) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457348696) (lf 1153011673687425032) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3178789) (lf 130854635290686) (lf 3178789) (lf 3178789))) (node (node (lf 31339370061863) (lf 100065222836278) (lf 31339370061863) (lf 31339370061863)) (node (lf 128106595131529) (lf 8265042165009354391606) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129454243913) (lf 828752495148040204) (lf 62129454243913) (lf 62129454243913)) (node (lf 3440993) (lf 1153049058962374692) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1006706695) (lf 954870333587488792) (lf 7674674294856513683506) (lf 1006706695)) (node (lf 11216124835161333661736) (lf 7600923333064909127704) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 132505178546321) (lf 1080980467258097748) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419363565) (lf 1062939679260966932) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10671480971) (lf 864793387331960867) (lf 10671480971) (lf 10671480971)) (node (lf 12416639145) (lf 7600959365160463040542) (lf 12416639145) (lf 12416639145)) (node (lf 15101272217) (lf 1004417078461595704) (lf 15101272217) (lf 15101272217)) (node (lf 16846315707) (lf 11140464678) (lf 16846315707) (lf 16846315707))) (node (node (lf 14765490330) (lf 711652313672171544) (lf 14765490330) (lf 14765490330)) (node (lf 140750441922748) (lf 7379535393577343860780) (lf 140750441922748) (lf 140750441922748)) (node (lf 1876131) (lf 7674647250169005228040) (lf 1876131) (lf 1876131)) (node (lf 3211569) (lf 134156257230956) (lf 3211569) (lf 3211569))) (node (node (lf 101716168335525) (lf 918844284810657864) (lf 101716168335525) (lf 101716168335525)) (node (lf 8634004080183119200394) (lf 7379562422871689527354) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789159081) (lf 1062942977795899404) (lf 132506789159081) (lf 132506789159081)) (node (lf 3309933) (lf 8560226090190170095654) (lf 3309933) (lf 3309933)))) (node (node (node (lf 40133852209157) (lf 927848736225869854) (lf 8707908135768241799218) (lf 40133852209157)) (node (lf 3422855189) (lf 927825094578389016) (lf 3422855189) (lf 3422855189)) (node (lf 102762089264516544363790356) (lf 1728532) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577896691) (lf 114354578391060) (lf 16577896691) (lf 16577896691))) (node (node (lf 945853788618670227) (lf 1080966172667043898) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 103916399648923) (lf 954849990877544478) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810587) (lf 765686706262343688) (lf 1810587) (lf 1810587)) (node (lf 17248821441) (lf 12348489776) (lf 17248821441) (lf 17248821441))) (node (node (lf 417827) (lf 837756401773658142) (lf 417827) (lf 417827)) (node (lf 125907840344261) (lf 8855337969871575646252) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258149) (lf 8707800026287440527368) (lf 7047258149) (lf 7047258149)) (node (lf 3522881) (lf 855774093315014692) (lf 3522881) (lf 3522881))) (node (node (lf 10994520700901422022666) (lf 123154967019616) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1062970472298815690) (lf 7822347331036307374138) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 9224444023324234301610) (lf 1062947375842476044) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3473789) (lf 8707664936990316838954) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1138821) (lf 94567664025635) (lf 1062947375842476080) (lf 1138821)) (node (lf 59926672416781) (lf 756688308737998872) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535523156041) (lf 918839885556187200) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856929871) (lf 1099008059235991564) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 110512261243017) (lf 878301994438541356) (lf 1153055657374416952) (lf 110512261243017)) (node (lf 105015777091735) (lf 8264916051025648255006) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777875) (lf 122606552743972) (lf 1777875) (lf 1777875)) (node (lf 2023655) (lf 17181409300) (lf 2023655) (lf 2023655))) (node (node (lf 31337759285257) (lf 1080973874818842696) (lf 31337759285257) (lf 31337759285257)) (node (lf 69823216705591) (lf 7084387486198430908456) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810645) (lf 107761266884616) (lf 1810645) (lf 1810645)) (node (lf 3293453) (lf 107764488110136) (lf 3293453) (lf 3293453))) (node (node (lf 12282306727) (lf 954857688666898476) (lf 12282306727) (lf 12282306727)) (node (lf 57729796874249) (lf 7822257256844736544822) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927719) (lf 11140382732) (lf 7449927719) (lf 7449927719)) (node (lf 3424597) (lf 1098981674178215972) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1409359877) (lf 734173610880778264) (lf 1062957271447273520) (lf 1409359877)) (node (lf 16040386703) (lf 8264961083723387158552) (lf 16040386703) (lf 16040386703)) (node (lf 114912858284177) (lf 7822347340931912024140) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129856913489) (lf 12751192084) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9887797121270128132100) (lf 918834390481076278) (lf 1153049061109858372) (lf 9887797121270128132100)) (node (lf 3825655833) (lf 7822257243650597011486) (lf 3825655833) (lf 3825655833)) (node (lf 6510288981) (lf 1098994318964588586) (lf 6510288981) (lf 6510288981)) (node (lf 17248755897) (lf 11006246948) (lf 17248755897) (lf 17248755897))) (node (node (lf 3959676955) (lf 1008922877850550356) (lf 3959676955) (lf 3959676955)) (node (lf 1441187619047669808) (lf 1008898683964227624) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 9445746397716005191888) (lf 8560036922513145774088) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3326245) (lf 127556503011396) (lf 3326245) (lf 3326245))) (node (node (lf 57728185999399) (lf 927843787484020794) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560226109437932765320) (lf 7822338321638029361206) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282160193960349040680) (lf 140748494503948) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3539297) (lf 765703199339659302) (lf 3539297) (lf 3539297)))) (node (node (node (lf 10134560903) (lf 89620399243288) (lf 1098981675117740082) (lf 10134560903)) (node (lf 7717969971) (lf 864774699795087384) (lf 7717969971) (lf 7717969971)) (node (lf 8855378520966094717072) (lf 1004392885984198664) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 141303419347177) (lf 936839987327189012) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13892837519) (lf 900827140340645946) (lf 13892837519) (lf 13892837519)) (node (lf 12953526425) (lf 900806795349000222) (lf 12953526425) (lf 12953526425)) (node (lf 761931) (lf 140752455139384) (lf 761931) (lf 761931)) (node (lf 208915397509228) (lf 127554489745446) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10551960982613777399830) (lf 837753103238774808) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 565315) (lf 837764097147093036) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 846777894142672904) (lf 1892515) (lf 1892515)) (node (lf 3359031) (lf 6789149506826970382372) (lf 3359031) (lf 3359031))) (node (node (lf 128104447402121) (lf 1080973871396290632) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928820162573) (lf 8265006138411358617658) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976939) (lf 101158828245004) (lf 7449976939) (lf 7449976939)) (node (lf 3375473) (lf 1153051258119880742) (lf 3375473) (lf 3375473)))) (node (node (node (lf 79791760605869319544422404) (lf 1008913529518686238) (lf 1153051258925187122) (lf 79791760605869319544422404)) (node (lf 7852204069) (lf 8855446045267516456984) (lf 7852204069) (lf 7852204069)) (node (lf 990910679573217476) (lf 122609505796116) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16846315699) (lf 134148203610132) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237015) (lf 900827140743299136) (lf 1237015) (lf 1237015)) (node (lf 105015911276715) (lf 6715389554328785485864) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728715) (lf 936823494652559368) (lf 1728715) (lf 1728715)) (node (lf 3219847) (lf 15570108464) (lf 3219847) (lf 3219847))) (node (node (lf 1466531) (lf 927828394321231902) (lf 1466531) (lf 1466531)) (node (lf 117111747289221) (lf 8265060173910305767468) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564549) (lf 8707908112678497615880) (lf 7852564549) (lf 7852564549)) (node (lf 3227973) (lf 1098968476816900132) (lf 3227973) (lf 3227973))) (node (node (lf 12550774955) (lf 6715326495137909162008) (lf 12550774955) (lf 12550774955)) (node (lf 61028197556239) (lf 8265096210403906191418) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129722466349) (lf 1062950674377408524) (lf 62129722466349) (lf 62129722466349)) (node (lf 3383707) (lf 1153022671085568042) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138823) (lf 107214598701110) (lf 936849882931986480) (lf 1138823)) (node (lf 130304812884139) (lf 7379472332187444281368) (lf 130304812884139) (lf 130304812884139)) (node (lf 62127843434569) (lf 927847084810944576) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826438291535) (lf 1153011674090078222) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7379454317793297612932) (lf 878307491996762156) (lf 140750240579646) (lf 7379454317793297612932)) (node (lf 105015642841239) (lf 7084369466302363254814) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777815) (lf 1044957720103157796) (lf 1777815) (lf 1777815)) (node (lf 17249001717) (lf 1062957271447273492) (lf 17249001717) (lf 17249001717))) (node (node (lf 10330573028832560988168) (lf 954875276826345507) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953575611) (lf 7600923341861002149928) (lf 12953575611) (lf 12953575611)) (node (lf 1040479) (lf 134149546344456) (lf 1040479) (lf 1040479)) (node (lf 3408153) (lf 134152767569976) (lf 3408153) (lf 3408153))) (node (node (lf 15503646887) (lf 837769595913191478) (lf 15503646887) (lf 15503646887)) (node (lf 99135754527527676485861384) (lf 7379562420672666271798) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257831) (lf 1540108) (lf 15638257831) (lf 15638257831)) (node (lf 3424599) (lf 8707718976887310499876) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483134469) (lf 819744752580083736) (lf 1062977062656868400) (lf 2483134469)) (node (lf 130853293572238) (lf 7527109335172172431384) (lf 130853293572238) (lf 130853293572238)) (node (lf 123709085556937) (lf 954875279644983372) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129722695729) (lf 15838576660) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 43432789794823) (lf 1008906378532012067) (lf 1153051260938453072) (lf 43432789794823)) (node (lf 4362543145) (lf 7379562407478526738462) (lf 4362543145) (lf 4362543145)) (node (lf 6510288921) (lf 116011227922480) (lf 6510288921) (lf 6510288921)) (node (lf 1153056760913395896) (lf 104464611000356) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 1532059) (lf 1080987063388209187) (lf 1532059) (lf 1532059)) (node (lf 1441187619047669808) (lf 7379517379178834346028) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 843877) (lf 8707628889501600137224) (lf 843877) (lf 843877)) (node (lf 3309863) (lf 127557308317776) (lf 3309863) (lf 3309863))) (node (node (lf 57727649128485) (lf 102264246091834) (lf 57727649128485) (lf 57727649128485)) (node (lf 1663051) (lf 7822347328837284118582) (lf 1663051) (lf 1663051)) (node (lf 13282160193960214593576) (lf 1062940778772611084) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3309923) (lf 1062940778772693030) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11208351879) (lf 878296495940796446) (lf 1153025970157371442) (lf 11208351879)) (node (lf 837769598262853778) (lf 900803496814116888) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 696403) (lf 1004403881100640264) (lf 696403) (lf 696403)) (node (lf 9445818464107210014928) (lf 882798990016725012) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 114358941237384) (lf 954865381221548067) (lf 114358941237384) (lf 114358941237384)) (node (lf 34638576115755) (lf 8855355976573503766558) (lf 34638576115755) (lf 34638576115755)) (node (lf 679963) (lf 140752455188542) (lf 679963) (lf 679963)) (node (lf 208914994790492) (lf 11408900138) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 999886538786652302) (lf 927825095786348568) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1613893) (lf 7822284272944942678060) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 936852085713534984) (lf 1990851) (lf 1990851)) (node (lf 3506491) (lf 6789167521225479897124) (lf 3506491) (lf 3506491))) (node (node (lf 128105521160329) (lf 112159850741836) (lf 128105521160329) (lf 128105521160329)) (node (lf 130306155323595) (lf 8265042167208377647162) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846266603) (lf 127550328537100) (lf 16846266603) (lf 16846266603)) (node (lf 3277175) (lf 855777391849898026) (lf 3277175) (lf 3277175)))) (node (node (node (lf 92918464454791) (lf 774711505823563816) (lf 7231979461982978293816) (lf 92918464454791)) (node (lf 1499191) (lf 6862945487022662680606) (lf 1499191) (lf 1499191)) (node (lf 729171) (lf 1728560) (lf 729171) (lf 729171)) (node (lf 958565) (lf 936846584397053972) (lf 958565) (lf 958565))) (node (node (lf 10268893331) (lf 954870336271843392) (lf 10268893331) (lf 10268893331)) (node (lf 12953559227) (lf 7527046293573482151976) (lf 12953559227) (lf 12953559227)) (node (lf 9224371956932425629850) (lf 7674485120582419595272) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3318163) (lf 2097200) (lf 3318163) (lf 3318163))) (node (node (lf 95119098552453) (lf 86871083302942) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670170696942895236) (lf 8265069181109560524844) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 90162369560588) (lf 15638241477) (lf 15638241477)) (node (lf 3408201) (lf 7674647265562168016932) (lf 3408201) (lf 3408201))) (node (node (lf 15772115115) (lf 7600770210677578252312) (lf 15772115115) (lf 15772115115)) (node (lf 100949364644900102929465358) (lf 1008908579568877626) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057873069) (lf 17181409292) (lf 132507057873069) (lf 132507057873069)) (node (lf 3506559) (lf 8707746001783609655338) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1204363) (lf 109964250185800) (lf 1098979471933243440) (lf 1204363)) (node (lf 129754989961386) (lf 8264916047727113371672) (lf 129754989961386) (lf 129754989961386)) (node (lf 62128917192781) (lf 8855446067257749012544) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194343) (lf 1153051256509267982) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885787659) (lf 918841537910636588) (lf 8781695118660283990078) (lf 2885787659)) (node (lf 7010591510958326464662) (lf 7822239229252087496734) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827015) (lf 1044957720237375526) (lf 1827015) (lf 1827015)) (node (lf 16577798329) (lf 1062977062656868372) (lf 16577798329) (lf 16577798329))) (node (node (lf 118757524684936) (lf 1080976073842098252) (lf 118757524684936) (lf 118757524684936)) (node (lf 12953575583) (lf 864783495888109608) (lf 12953575583) (lf 12953575583)) (node (lf 1826975) (lf 6789140484234552836104) (lf 1826975) (lf 1826975)) (node (lf 3408159) (lf 15973449838) (lf 3408159) (lf 3408159))) (node (node (lf 26940786663461) (lf 927841588460765238) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595147913) (lf 8265006136212335362102) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 16375513100) (lf 16577781927) (lf 16577781927)) (node (lf 3490139) (lf 1153029267752779812) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11074084997) (lf 878307490654584856) (lf 140753461166128) (lf 11074084997)) (node (lf 62125695672361) (lf 8855274908481676066840) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085556881) (lf 954876379156611150) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312605488510992432) (lf 90163174998036) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9731956871) (lf 1080963977066709046) (lf 1153051262549065832) (lf 9731956871)) (node (lf 106115288719529) (lf 8265006123018195828766) (lf 106115288719529) (lf 106115288719529)) (node (lf 1777877) (lf 950363986925699122) (lf 1777877) (lf 1777877)) (node (lf 2056315) (lf 129753378816036) (lf 2056315) (lf 2056315))) (node (node (lf 1540250) (lf 123156242088032) (lf 1540250) (lf 1540250)) (node (lf 141300197744825) (lf 8264961094718503436332) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892581) (lf 1044909887320358920) (lf 1892581) (lf 1892581)) (node (lf 3244331) (lf 130857453863016) (lf 3244331) (lf 3244331))) (node (node (lf 31339370061833) (lf 954868683783176256) (lf 31339370061833) (lf 31339370061833)) (node (lf 15772262603) (lf 954863185017077814) (lf 15772262603) (lf 15772262603)) (node (lf 16175145189) (lf 103365501861900) (lf 16175145189) (lf 16175145189)) (node (lf 3228009) (lf 8560118003799113007142) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1122313) (lf 864780749256523806) (lf 8560226096787239862322) (lf 1122313)) (node (lf 8929061901273685835922) (lf 8855355973274968883224) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728659) (lf 1728524) (lf 1728659) (lf 1728659)) (node (lf 1153054011731804368) (lf 140748897206292) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 13959831688) (lf 1008908582051905594) (lf 13959831688) (lf 13959831688)) (node (lf 11585104751532957843482) (lf 8855364983772758523934) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584825608356753915930) (lf 140753864745076) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14093884494345342271550) (lf 129753781469226) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 8191210140077751713934) (lf 83572548419608) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681079912863791333380) (lf 7527172396562072010796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 8781505937789120135176) (lf 1876069) (lf 1876069)) (node (lf 3408193) (lf 1153014974101405732) (lf 3408193) (lf 3408193))) (node (node (lf 8560118005452542083208) (lf 1008922874427998292) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130306960629957) (lf 7822338323837052616762) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943819) (lf 828760191729549324) (lf 16040943819) (lf 16040943819)) (node (lf 3375485) (lf 140748897255466) (lf 3375485) (lf 3375485)))) (node (node (node (lf 92918464454789) (lf 878307491728326696) (lf 9002947957855609290808) (lf 92918464454789)) (node (lf 34638307680295) (lf 756691607272882206) (lf 34638307680295) (lf 34638307680295)) (node (lf 680007) (lf 14966833214) (lf 680007) (lf 680007)) (node (lf 134706416615636) (lf 140749434142740) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10671546515) (lf 1080971125838446656) (lf 10671546515) (lf 10671546515)) (node (lf 1564735) (lf 8855211866882985787432) (lf 1564735) (lf 1564735)) (node (lf 794717) (lf 936823494652624904) (lf 794717) (lf 794717)) (node (lf 3178761) (lf 107764085456946) (lf 3178761) (lf 3178761))) (node (node (lf 1026915284316102818) (lf 1008898685172187176) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 15503794375) (lf 8855392013067104190508) (lf 15503794375) (lf 15503794375)) (node (lf 15906676901) (lf 101158828015628) (lf 15906676901) (lf 15906676901)) (node (lf 3391821) (lf 846777896021721124) (lf 3391821) (lf 3391821))) (node (node (lf 26941055131685) (lf 6346436649659320827928) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912858267791) (lf 7822320312737077985344) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057627309) (lf 140750239547404) (lf 132507057627309) (lf 132507057627309)) (node (lf 107214597963811) (lf 8707908131370195288106) (lf 107214597963811) (lf 107214597963811)))))) (node (node (node (node (node (lf 548871) (lf 89620802043934) (lf 882803388063301680) (lf 548871)) (node (lf 59926403964941) (lf 7600815246673852039192) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092566125265038) (lf 7822338327135587500096) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1067481769849749676) (lf 1062977062656868364) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 92919001391241) (lf 1080971124227833896) (lf 8781713129760258621496) (lf 92919001391241)) (node (lf 101717107957927) (lf 7527046288075924013086) (lf 101717107957927) (lf 101717107957927)) (node (lf 581655) (lf 2097363) (lf 581655) (lf 581655)) (node (lf 7986798647) (lf 140749836845076) (lf 7986798647) (lf 7986798647))) (node (node (lf 6715326495144419672198) (lf 927851487487967304) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823350956087) (lf 8264961092519480180776) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305037) (lf 9127198728) (lf 15101305037) (lf 15101305037)) (node (lf 3178765) (lf 17181327410) (lf 3178765) (lf 3178765))) (node (node (lf 10847144912192706764834) (lf 900814493138354220) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 57729796874309) (lf 7084387493895012302902) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892455) (lf 134148203380748) (lf 1892455) (lf 1892455)) (node (lf 3490127) (lf 9002839860469435924516) (lf 3490127) (lf 3490127)))) (node (node (node (lf 7158066364012550996100) (lf 123158389719136) (lf 936853181466918960) (lf 7158066364012550996100)) (node (lf 16040583339) (lf 7527091320773662916632) (lf 16040583339) (lf 16040583339)) (node (lf 114912858316945) (lf 927851482857455688) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129856946281) (lf 11945787412) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1206988890263601156) (lf 864791194952532022) (lf 1153052359242137662) (lf 1206988890263601156)) (node (lf 9076653868811560468630) (lf 7379535385880762466334) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023575) (lf 950367284923760682) (lf 2023575) (lf 2023575)) (node (lf 16443449529) (lf 140753863868436) (lf 16443449529) (lf 16443449529))) (node (node (lf 1269787) (lf 113262784921678) (lf 1269787) (lf 1269787)) (node (lf 864796144299327646) (lf 8265096200508301541416) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1585320401457348688) (lf 747672308155727880) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195173) (lf 134153170223166) (lf 3195173) (lf 3195173))) (node (node (lf 26940786663433) (lf 864793392700719162) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107132035209) (lf 8855337975369133785142) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129454227529) (lf 103365099159564) (lf 62129454227529) (lf 62129454227529)) (node (lf 3473761) (lf 9003074047650059616292) (lf 3473761) (lf 3473761)))) (node (node (node (lf 2617319431) (lf 1008895936929988632) (lf 8707691962986127622194) (lf 2617319431)) (node (lf 1369155862660481064) (lf 7822284261949826400280) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 132506252353681) (lf 1080987064327864416) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192107217) (lf 1098968476816801812) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 13892706443) (lf 864793393975787578) (lf 13892706443) (lf 13892706443)) (node (lf 12416639129) (lf 7822320294045380313118) (lf 12416639129) (lf 12416639129)) (node (lf 1777865) (lf 1044957721445335096) (lf 1777865) (lf 1777865)) (node (lf 16846250171) (lf 97867675353126) (lf 16846250171) (lf 16846250171))) (node (node (lf 1802428) (lf 756688309945958424) (lf 1802428) (lf 1802428)) (node (lf 140750441922744) (lf 7822257251347178405932) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925351) (lf 8560090965708674318344) (lf 1925351) (lf 1925351)) (node (lf 3244337) (lf 17181802604) (lf 3244337) (lf 3244337))) (node (node (lf 92919941079177) (lf 927851484065415240) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679437) (lf 7527136375461634375738) (lf 1679437) (lf 1679437)) (node (lf 15638012073) (lf 1098971775351734284) (lf 15638012073) (lf 15638012073)) (node (lf 3342701) (lf 9002947947960004640806) (lf 3342701) (lf 3342701)))) (node (node (node (lf 40134925950981) (lf 954852741804097566) (lf 8781695112063214223410) (lf 40134925950981)) (node (lf 7852154917) (lf 8265096191712208519192) (lf 7852154917) (lf 7852154917)) (node (lf 102762974726248130400632852) (lf 116009885581332) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846332147) (lf 127550328537108) (lf 16846332147) (lf 16846332147))) (node (node (lf 5704425491) (lf 1080971125435793466) (lf 5704425491) (lf 5704425491)) (node (lf 138001394393267) (lf 8855446048566051340318) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827019) (lf 74770012012552) (lf 1827019) (lf 1827019)) (node (lf 141303352131776) (lf 1540144) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1351843) (lf 864777999537930270) (lf 1351843) (lf 1351843)) (node (lf 112713432342661) (lf 900814491930394668) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852630117) (lf 8781587002582412951560) (lf 7852630117) (lf 7852630117)) (node (lf 3547567) (lf 936838887815643172) (lf 3547567) (lf 3547567))) (node (node (lf 10994736881380184383522) (lf 131951060041840) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1062970472097464516) (lf 8265069188806141919290) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1941613) (lf 1098976173398310924) (lf 1941613) (lf 1941613)) (node (lf 3506557) (lf 9002812842170206535722) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1204357) (lf 94568939913260) (lf 1071954575231434800) (lf 1204357)) (node (lf 59926403915789) (lf 6715389545532692463640) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412365) (lf 7822347334334842257472) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856897103) (lf 140753326931980) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 6198790635083801870468) (lf 864785690750451747) (lf 936853188714823742) (lf 6198790635083801870468)) (node (lf 101717107859607) (lf 8855211861385427648542) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827033) (lf 1004403882979688484) (lf 1827033) (lf 1827033)) (node (lf 2023607) (lf 936853181466918932) (lf 2023607) (lf 2023607))) (node (node (lf 10330428896601853558792) (lf 109962102554696) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 69823216705567) (lf 7600896320263237877800) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810637) (lf 114358336749576) (lf 1810637) (lf 1810637)) (node (lf 3326221) (lf 114361557975096) (lf 3326221) (lf 3326221))) (node (node (lf 15503532199) (lf 1008900884195442732) (lf 15503532199) (lf 15503532199)) (node (lf 99135754527527676485877828) (lf 8264979114614571089974) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040927463) (lf 11408850956) (lf 16040927463) (lf 16040927463)) (node (lf 3473749) (lf 140750106165284) (lf 3473749) (lf 3473749)))) (node (node (node (lf 2483101701) (lf 878288798956634136) (lf 140750642249776) (lf 2483101701)) (node (lf 16040583311) (lf 8855256894083166552088) (lf 16040583311) (lf 16040583311)) (node (lf 132506252353743) (lf 927853681880711244) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856913457) (lf 13153894420) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1207006484530044932) (lf 918841538581725238) (lf 1153051260133146692) (lf 1207006484530044932)) (node (lf 35737953558569) (lf 8264979101420431556638) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973385289) (lf 140751649718314) (lf 5973385289) (lf 5973385289)) (node (lf 15638143161) (lf 97867541135396) (lf 15638143161) (lf 15638143161))) (node (node (lf 1302683) (lf 1080980471888609364) (lf 1302683) (lf 1302683)) (node (lf 1441187619047669808) (lf 1080956278002286632) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1013431976714764496) (lf 765686706665242632) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162407) (lf 129755526299716) (lf 3162407) (lf 3162407))) (node (node (lf 57727112241161) (lf 954865385248292922) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262138234951729288) (lf 8265060179407863906358) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807456308923179341512744) (lf 765703198936973324) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3195235) (lf 8707628905994274553894) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11208302727) (lf 107212585287704) (lf 140750106279986) (lf 11208302727)) (node (lf 102816619585683) (lf 7527172385566955733016) (lf 102816619585683) (lf 102816619585683)) (node (lf 8855446076609906966672) (lf 950352988990685192) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507057856721) (lf 93461709930516) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7600770206283894702214) (lf 918841538850160698) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12416524441) (lf 7600977379558972555294) (lf 12416524441) (lf 12416524441)) (node (lf 1007709) (lf 116011228954686) (lf 1007709) (lf 1007709)) (node (lf 208915397509212) (lf 129753513033766) (lf 208915397509212) (lf 208915397509212))) (node (node (lf 10551960982613777399822) (lf 864774701003046936) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1614019) (lf 7379562415175108132908) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 7674674271766769500168) (lf 1990891) (lf 1990891)) (node (lf 3424567) (lf 7674593222366639472676) (lf 3424567) (lf 3424567))) (node (node (lf 101716168319113) (lf 109960827486280) (lf 101716168319113) (lf 101716168319113)) (node (lf 59929625468997) (lf 8855301948771138011194) (lf 59929625468997) (lf 59929625468997)) (node (lf 7315742763) (lf 12616859660) (lf 7315742763) (lf 7315742763)) (node (lf 3457393) (lf 801734195516145706) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9740205152083657170950) (lf 1080971123556745246) (lf 1153055656971763762) (lf 9740205152083657170950)) (node (lf 7852204053) (lf 1008889887871205400) (lf 7852204053) (lf 7852204053)) (node (lf 1098999269854716114) (lf 127558314950676) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9224480056519836713138) (lf 17180262420) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2080579607) (lf 918841539252813888) (lf 2080579607) (lf 2080579607)) (node (lf 9224227824150620029082) (lf 6862963506918730334248) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1728667) (lf 1044909887320064008) (lf 1728667) (lf 1728667)) (node (lf 3227907) (lf 15838576688) (lf 3227907) (lf 3227907))) (node (node (lf 1351717) (lf 954849992085504030) (lf 1351717) (lf 1351717)) (node (lf 125907840311429) (lf 8855355984270085161004) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852564517) (lf 8781713103371979554824) (lf 7852564517) (lf 7852564517)) (node (lf 3293509) (lf 140748494602276) (lf 3293509) (lf 3293509))) (node (node (lf 11611234443) (lf 6862900447727854010392) (lf 11611234443) (lf 11611234443)) (node (lf 61028197523471) (lf 8855392020763685584954) (lf 61028197523471) (lf 61028197523471)) (node (lf 7315497005) (lf 1098979471933243404) (lf 7315497005) (lf 7315497005)) (node (lf 3408255) (lf 1062952877561839658) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1204359) (lf 107214867136570) (lf 1044936275599491120) (lf 1204359)) (node (lf 130304812884133) (lf 7527046284777389129752) (lf 130304812884133) (lf 130304812884133)) (node (lf 62128917192783) (lf 8265096213702441074752) (lf 62128917192783) (lf 62128917192783)) (node (lf 13503584177088541573222) (lf 140747018207246) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 7379454317793767399558) (lf 900827139401121836) (lf 140753327587436) (lf 7379454317793767399558)) (node (lf 135802505322675) (lf 7379517371482252951582) (lf 135802505322675) (lf 135802505322675)) (node (lf 1728711) (lf 140752454975524) (lf 1728711) (lf 1728711)) (node (lf 16577896633) (lf 1044949469739221012) (lf 16577896633) (lf 16577896633))) (node (node (lf 10330573028832560971784) (lf 954875276826345539) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115691405471) (lf 7822284270745919422504) (lf 106115691405471) (lf 106115691405471)) (node (lf 778271) (lf 17180983304) (lf 778271) (lf 778271)) (node (lf 3424537) (lf 17181376568) (lf 3424537) (lf 3424537))) (node (node (lf 15503515783) (lf 864791193677463606) (lf 15503515783) (lf 15503515783)) (node (lf 128106595147973) (lf 7527136373262611120182) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 13153894412) (lf 16577847527) (lf 16577847527)) (node (lf 3490135) (lf 8781505953182282924068) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630618117) (lf 878301993096364056) (lf 140753058463792) (lf 4630618117)) (node (lf 130854635782286) (lf 7600896311467144855576) (lf 130854635782286) (lf 130854635782286)) (node (lf 132505178579145) (lf 8855446073854818779212) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129722499121) (lf 16375513108) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1215988393071165446) (lf 1008906383028650038) (lf 1153052360450097232) (lf 1215988393071165446)) (node (lf 4362543129) (lf 7527136360068471586846) (lf 4362543129) (lf 4362543129)) (node (lf 5973286937) (lf 127558314950704) (lf 5973286937) (lf 5973286937)) (node (lf 1108019664322756792) (lf 107763145932836) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 10671579283) (lf 1080987066810892384) (lf 10671579283) (lf 10671579283)) (node (lf 175926222979120) (lf 7527091331768779194412) (lf 175926222979120) (lf 175926222979120)) (node (lf 876645) (lf 801715503818473480) (lf 876645) (lf 876645)) (node (lf 3326247) (lf 134154378182736) (lf 3326247) (lf 3326247))) (node (node (lf 31338833158153) (lf 900825488254632000) (lf 31338833158153) (lf 31338833158153)) (node (lf 5302231115) (lf 8265069186607118663734) (lf 5302231115) (lf 5302231115)) (node (lf 16175145191) (lf 140748628738060) (lf 16175145191) (lf 16175145191)) (node (lf 3342691) (lf 140748628820006) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13355835527) (lf 819744752982736926) (lf 7674728338052042227762) (lf 13355835527)) (node (lf 1089973376620322978) (lf 7600977376260437671960) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1745107) (lf 950373879711924232) (lf 1745107) (lf 1745107)) (node (lf 1153054011731837160) (lf 1044928579017981972) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 114358941237384) (lf 954865381221621818) (lf 114358941237384) (lf 114358941237384)) (node (lf 11584834533905444192282) (lf 918821193858514974) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1007691) (lf 1099000918584492112) (lf 1007691) (lf 1007691)) (node (lf 14093884496544902529118) (lf 101166478721066) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 999903581552459926) (lf 954846693550620696) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 46734412161093) (lf 8265006130714777223212) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 7674701293364533772296) (lf 1990819) (lf 1990819)) (node (lf 3522875) (lf 846770199440212004) (lf 3522875) (lf 3522875))) (node (node (lf 828755251310133384) (lf 954876380364570702) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 130305886871749) (lf 8855337977568157040698) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726091) (lf 129749620228108) (lf 15906726091) (lf 15906726091)) (node (lf 3449251) (lf 882798990016774186) (lf 3449251) (lf 3449251)))) (node (node (node (lf 92919001325703) (lf 878296496611885096) (lf 8707718987882426777656) (lf 92919001325703)) (node (lf 34638441930803) (lf 7084306415907579953182) (lf 34638441930803) (lf 34638441930803)) (node (lf 729159) (lf 14966784056) (lf 729159) (lf 729159)) (node (lf 958549) (lf 1044932977064558612) (lf 958549) (lf 958549))) (node (node (lf 10671562903) (lf 1008911880586788928) (lf 10671562903) (lf 10671562903)) (node (lf 12685107373) (lf 7600833269868454576168) (lf 12685107373) (lf 12685107373)) (node (lf 1810525) (lf 9126969352) (lf 1810525) (lf 1810525)) (node (lf 3350935) (lf 101167015591986) (lf 3350935) (lf 3350935))) (node (node (lf 125905692598437) (lf 774711504548495400) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670172895966150788) (lf 8855364991469339918380) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241445) (lf 93461307097100) (lf 15638241445) (lf 15638241445)) (node (lf 3424585) (lf 8707664933691781955620) (lf 3424585) (lf 3424585))) (node (node (lf 15771984011) (lf 8264852997332330070040) (lf 15771984011) (lf 15771984011)) (node (lf 100949364644900102929432590) (lf 1080966173606936634) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307900154029) (lf 936853181466918924) (lf 130307900154029) (lf 130307900154029)) (node (lf 3539327) (lf 1153029268155433002) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1335435) (lf 112163273441356) (lf 140749836845104) (lf 1335435)) (node (lf 12819194023) (lf 8855211858086892765208) (lf 12819194023) (lf 12819194023)) (node (lf 62128917192777) (lf 1008911878103760960) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194319) (lf 11006148628) (lf 16175194319) (lf 16175194319))) (node (node (lf 2885804043) (lf 1008913530458210348) (lf 1153049060707205182) (lf 2885804043)) (node (lf 9076653869361651925158) (lf 8264961087021922041886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2023647) (lf 116009885630506) (lf 2023647) (lf 2023647)) (node (lf 17248985321) (lf 1071984262045827092) (lf 17248985321) (lf 17248985321))) (node (node (lf 118759605084310) (lf 112161125810252) (lf 118759605084310) (lf 118759605084310)) (node (lf 12819325111) (lf 7822320299542938452008) (lf 12819325111) (lf 12819325111)) (node (lf 1843297) (lf 7010501413119470108680) (lf 1843297) (lf 1843297)) (node (lf 3473695) (lf 16376103028) (lf 3473695) (lf 3473695))) (node (node (lf 31338833174565) (lf 954863186225037366) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912455598217) (lf 8855301946572114755638) (lf 114912455598217) (lf 114912455598217)) (node (lf 15503777959) (lf 2097164) (lf 15503777959) (lf 15503777959)) (node (lf 3318163) (lf 8560226089090658467876) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 900827138058944536) (lf 140753863868464) (lf 13221568645)) (node (lf 62126769446957) (lf 837753102030815256) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178579089) (lf 1008919574685155406) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312605488510795824) (lf 801730896981164052) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10671497359) (lf 1080971125167358006) (lf 1153052362060709992) (lf 10671497359)) (node (lf 106115288719513) (lf 8855301933377975222302) (lf 106115288719513) (lf 106115288719513)) (node (lf 14564368537) (lf 140752455090226) (lf 14564368537) (lf 14564368537)) (node (lf 1040507) (lf 134151425392676) (lf 1040507) (lf 1040507))) (node (node (lf 1802394) (lf 123158389571680) (lf 1802394) (lf 1802394)) (node (lf 141300197728441) (lf 8855256905078282829868) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925349) (lf 1062924286098276360) (lf 1925349) (lf 1925349)) (node (lf 3309867) (lf 134155988795496) (lf 3309867) (lf 3309867))) (node (node (lf 57728186064937) (lf 1008911879311720512) (lf 57728186064937) (lf 57728186064937)) (node (lf 13758980235) (lf 8855446061760190873654) (lf 13758980235) (lf 13758980235)) (node (lf 15638241449) (lf 855777391849848844) (lf 15638241449) (lf 15638241449)) (node (lf 3309929) (lf 1153022670817132582) (lf 3309929) (lf 3309929)))) (node (node (node (lf 22541666164743) (lf 878307491057238046) (lf 8707800049377184710706) (lf 22541666164743)) (node (lf 3825623077) (lf 918817895323631640) (lf 3825623077) (lf 3825623077)) (node (lf 1744981) (lf 116009885581324) (lf 1744981) (lf 1744981)) (node (lf 1153054011597586640) (lf 97859890708500) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 3422724115) (lf 1008908577555374138) (lf 3422724115) (lf 3422724115)) (node (lf 105016045559987) (lf 927828393113272350) (lf 105016045559987) (lf 105016045559987)) (node (lf 1827037) (lf 74768132964360) (lf 1827037) (lf 1827037)) (node (lf 115457101795695841518534718) (lf 134151828045866) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 303139) (lf 756691608480841758) (lf 303139) (lf 303139)) (node (lf 97926681115941660810297348) (lf 7600959372857044434988) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 1153025967338799112) (lf 7315726437) (lf 7315726437)) (node (lf 3440961) (lf 801730896981262372) (lf 3440961) (lf 3440961))) (node (node (lf 1044936279962468488) (lf 1080980468466057300) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8707854109071898132676) (lf 8265060181606887161914) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943787) (lf 882803388063301644) (lf 16040943787) (lf 16040943787)) (node (lf 3391869) (lf 6789203553321033809962) (lf 3391869) (lf 3391869)))) (node (node (node (lf 110510650499205) (lf 900827139132686376) (lf 1153035866164822072) (lf 110510650499205)) (node (lf 93694038668630720082395158) (lf 6715389548831227346974) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 974931) (lf 14161576004) (lf 974931) (lf 974931)) (node (lf 2023543) (lf 855785088431357972) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 105564056043584) (lf 12282159251) (lf 12282159251)) (node (lf 35738356244535) (lf 774711503340535848) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241820749) (lf 1062924286098046984) (lf 6241820749) (lf 6241820749)) (node (lf 3211529) (lf 114361155321906) (lf 3211529) (lf 3211529))) (node (node (lf 8412490009117514285188) (lf 1080956279210246184) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490512007) (lf 954857687458938924) (lf 13490512007) (lf 13490512007)) (node (lf 16443547845) (lf 107756703088652) (lf 16443547845) (lf 16443547845)) (node (lf 3457357) (lf 7010591500505180471332) (lf 3457357) (lf 3457357))) (node (node (lf 26941055131661) (lf 6862945483724127797272) (lf 26941055131661) (lf 26941055131661)) (node (lf 131405666967695) (lf 8265042170506912530496) (lf 131405666967695) (lf 131405666967695)) (node (lf 130307497500845) (lf 1062957271447273484) (lf 130307497500845) (lf 130307497500845)) (node (lf 107214866432035) (lf 9003074050948594499626) (lf 107214866432035) (lf 107214866432035)))))))
set_option maxRecDepth 524288 in
private def p29705 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7ae3528d6281bf001c3318d6102ce35942c3817b22be34cc06f8181005233b404e83d12255037e00380df1ad205ec8af8d330b0e35942b386631ac234ec2bb8d630c6a33b404e83d1221607aa331c1670082160c0c045cb8ace0d3401b83d10cee0d820bdcd651a76059c890817d02f635842bb8d6319da0f8c31a83d116de441444c822d0cb1161e6b285cd0b9e359c699915f2242358467683e304520f4488240df9aca059c2c0817d030200a40208ced1ac2037c2e585cf0b0d037e06f8d648b9735942b483d10be21f1437a870d015a02742c3d15f1a65001e2c38d45000e09368b78d4e81bf454c69d40078b0e35142e58007042634ec0e88d631aca18d42af81c51a56162c0cd91431a7607446b18d650c6a157c0e28d2b0b16066c13e8d5722b21ba439782250312012467a400781be07446b181c51a56162c2c38d45033634cc8b1914d049a1cec37687310312001c3318d650abe4432331d14f0b97037c0e88d63038a34ac2c585871a8a066c69d81670cc600340078029008205e46768d6119fa0d342b18d5522b634cc8a8914b2226093439e83c707a21bc46b287b10a76172c303515b9ac2158c2c591150bb207e430182e10c4a355c13e9143830e44768ad872ea22b35846768d6507c60f4488e466381be07446b181c51a56162c2c38d4502ce060c2ae857d0b0616046b28d611ad20d34331910d222a34ca399c6f10e6544560b381830b0635842be8d651a7633b41f183d1222a4412886d16b0b9e1d043dbc53b0dee1eda06fcd3b01be443469940df83f607446b181c51a56162c2c38d450336059c8b980df1ace45d40c1853f0aba15f42c1858103f235946b08d690b9a0d343318d550a760b843d78d570dda09f48a1517581be07ec0e885871a8a34ec0bc8ced19fa08341348d651ad2176430186a30cb9037e0fd81c51a56161c6a2819b02ce08a41138cf51aae012413e81850e5e1cc437486ed0f721bac8ba8183005201046768d6119fa026c1a680df001145d60e88d63038a34ac2c5819b1a7615742be8d650c6a16b28b9c1fb1a76059c006818322e333b42be820d1ac945be1308cfc8b0f161c67e516da23234ca8b5c5cf03cd45a630091678baa175c27a51538c6a454c6b1514da29a34ea8b2c1c90526358c6ab8635065609128b1d1511a65458639787d90e85161e2c38d3322ae457e1088d54a2af059c8ab853f0a823554171825b003a07e28abc16703060034007911904b6153c0fc45879a76161c886c1ff19d9161e2c3827522ae457c6b4826f1a9e07446b181c51a56066c69d91610afa160c8868d651ac20f4467651618b16059c0c1800f0052010412c8ced1ac2153c88983c707a2181c6b2515f82ce16043348183001e09628abc19b1a7607ec8ab8d4f038a07446958d630b16453c6b285cf0abe18d40f3915d8e72456e37491598f7216b28a7c2171aa9161e0cd8d3b0b0e455c8a78d4ea2af07ec0cd8d3b04de35546b4821719da359404e85cf03d61ce437487b90f8645540e48d630abe18d42f883c707a2358489f83850b65455615481df22a71a7c6b54587a2a2353c13785871ad145460cd8d3b229f07140e88d2b1ac6162c0c387310dda1cec8a6cced229702740ff81e48b0f066c69d81670b0219a40c1800f002600a4020825919da358404e81ff03ca1ce439d86e90dda1cc42c3818d1a55161e0c385870b1a44442ad8d6707a2174c6b251498e62451e3ed873aa28b059c0c151438e62061a8a0d1350e0d44fe1a780410b060dca89ec34f0082160c1ba513b897a11c289cc161030d44de0b3857702f944d63ec873887d3125415243e387d2138c1f15133877e0f92898c79f0e1944be25d912d8a1a11ba895c1eb22531ce43749110a24f1c2c3b6c7d30ed94496334825aa247059c0bd512182ce01042c1817ea23f1f4c394511d913609841328d4f1a42060c0be8d3b03a2071444c8d62a237178c05181f8a2330b8c6aa51178b0219a412d800f030544562d1889b030615f46b282290c6a19645b748999a56168c0d48af50b16226444d800f005205e46769105222634cc1148d670c5e2dbc32c85d90c0d444e04e91110dd21cbc39c818703ca09d412582d304aa3512888c7070159443e37887b10a7544362ae857d1aca173c31a81e7221717c4884c7390fb21f0a883c25504ae003c2a08182a20b035c4c446098a0a12e429746058c0a14fc304510382c601240c451018fda1c6a87fc16d026204d412d50fd808e162c0c450fba1d604fa87cc48f091a04cc05184f4a1ef146426084430a5d43d628c8457097212a2691c1a9033a348a879c519098643c63708530a1df146421183bb080543b609781548743146c871439787420e5c25446c78bb6188a1d9c6c70d8a156a1d6c3b309220eb22eec1670b06060a2edc5dd0bb613d2875c1310266009a874c7a30b6b1f843c545b38b6a14d42d950e78fc21e8a3c3c6110fea0fc437cc6f90f0d120e24484830db1439628d837b0776108420150e386f6101a870c37b0a3210a420150df8a3210d4283852ca1bb349c69c81ad1a79436e08a90d98e361fb438950d7858e132c09150d58db2434e39081258f561fd208dc125092a046a050c2e9014207e2868c13b02ad433e18290c8a19b144425684f90a49432e0978156a19303cc0a650c7896a1482862c15f02e5) (ReplayFast.packedGroup 6 0x2bec297853122d61fac3f687dd19da456e281915b15e945ae57883090a2e1f1c57b843112ed4596184851722c713f4676910b0fbe11e43f087a30a4945768838a730a2e34ac57c84bd0ce20bd48a68aef15f61b0409684fd15fe0c3c36787df0fba1f843f6871d0f461fbc3cc86db0db2182c244847908fe054c29084dd01620fac20583b5080a2bda8acc12d0d82145c079824b06160b6c3a987e10e3a0532883cd2b15f2143433c84bd0ce221d48ac80f701fa040c4fe825915da0ab48ae916315e20bd48a68aef15f6092c8838aff061a415419f9042a2c72bfc8afc685060e442a8aec50309fa2bd457d852f22b710f44bb51599a562be425e86712196441c57d914d22af0c8c17d510785fa144427e915715e20bd418d8aef15da2bfc3608685220d455e17e832905f60c8457f8aed0d0a442a695c5011a55355e28085190a12130c297853115fe355c17e830706122bb453981032195355e57f8ced0fce1eac3c887df0fc21fbc28a845522161f1c23c8af708c610a42118af306ae2bd2695cd570fc21f7c3388d2a9aaf355c3d190cd15f64556284915385f6454609a813ea29f3594367514b8fc21f7a88ac0eb21cd443628b8301025a05326abcd5705ea2bbc360850108aa19c488684ab099644526abc2f515de1b0428084550ce2147428c8a7315f6355c2569115a29627f2886c50105ea2bbc22a8671229a2bec256911514e6355c4fe80eb221944568a68afb229e44544fe514f895a1b042808455229703ac8a54273849609ca8a6c5090dca14c28a5c46722871e443d587e70d9d1dd63f08774a2571b3c894cd652199446612582daa22f132c88ac2cd1acd1e363eb878ca2271154256910d88ce43a4866510b8a2a1afc883cced0db244163ef87e10fdd439e23381130e2b1e2c3f08714a1c3145435f8ced0fbe1f8438e87ef1ad3053424486d89acf03dc08f4d65a1ce1f7a6abc2cd099619c417a8aef15fe1b0427e8517061e1b3c3ef87e10fde1b643428aed1aab03ec08f45db88ae19ec2ed855a9a9f115c286846f1a7719c43674d338f561c82695cced15fd34861988cfd8e3633d63f6875a99db1afc3674c5981ee4342304c5190c11315e25e86b4913312ec286846c8fb3142c1b1846c8f8f1b8457e8aff0c221afc36d472f8786438237ec06b0e5e1f6437e47c38b3e167425446bb82d2167c35d4007807235140038d2104ca33f23d8c21505f51dbe2bc8606807300e46a78739800e34841358cfc8e53153c3014725894e04822b7c053095107ae04f81e883cf1a3c26385c70d6d07960b6866904b1061e3cf876e82e705b42a0825882bf0dfc013405b869a11841af40399a76001c6908039033a34ac0cd828702da06d46b185950332016402d801718ae31643d88258807334ec0c3856f05a61ca469981eb000e34840fe815f03ce33f46b38039045a05cc67a8725013e1f6439c81e48e5344642b741e7800e34840af81fd0ba2079c39e87d30e521f0a2b7c187050e1f1a0c3cd3b000e34840af81870fb21c9444c87c303d7001c690856f03d635a244cc0071a42082467641eb800e34842b281ea8f8705cc01a8cec830f34ac69d87c30e721cbc0038d2102be09d40c381850a72163400280491ace33d46aa81e9113135560038d2103fa22661148d328f871ce469d816d000e348467e88990f86001c6908d5503fa45b26aac2d3000e34840af81e722d922660038d210e721cbc6958d3b02be14e40c480050f8e0b4c8b6815f03fa07923e3c0071a4233f40b687c384ae19a41388d68830f001c690815f04ea0a1c695819d030d1ef625d84a88f6319ac35784a88e77190c2e446bb80b60662359c6b309261aea38cc7d30f791c3632286028e131f6c38446fb8e7a1ccc88146eb8dd60022376c57d0c0515b62c4862f0b590d861a6856d08c20d821eec3dd07ae13d2374c1150df61c620c0c1670aee06022c3c57d06ef059c0c0424d869e0dda0c1c05b095105f62e7817b82c6060a0b2c58101bf059c0be4007800e059c06f818119da00a40bd81fb0cc635840b28d550422085c6998d650b0e02741e8912903d1037e676817b03f6001c2be80df1a6634ec2bb8d631aca18d42c3855d0cc635840b28183813a0f44386417b800e34ec0b3817d0afa3594376817a800f059400382d3049a060c6a7916f1a8a1ba416ac167222d060e1268165000e0b4c0b3873b0b02060c00791251a8a35543d88d3305aa355c19c82fa8f63059c0b2800705a616040c1800f224a351467e8ced0082003469d81f90bb2359410691148e7735a43d88d450e7635523d8c26919f91cee1268165000e0b4c37b824d02ca001c16982bd05f51bde0b39106849b066c0b28d3b03f6457c699824d1a9e07140e88d2b1ac6162c6aa821719da359404e85cf0abe18d48ae81e8849b09348a78d64849b0934374cd6904de33f2126d15f1a6607ec1268d4519da02742e7819b02ca001c1698d3b02ce19a412b81e90e721ba43a1916522a909368af8d3303f60594003824b1aaa085c6768d65013a173c37b824c8e1b17c43e186e90e7207a237bcd33033607140e88d2b1ac6162c0c3914903d11bd637b87c68de31f64397416582c634cc8af81651a8a058c8ab8d3281bf457c0bd40079a76059c00380df03f645c40be46ed841a33b206fc00702ce037c2be914f02f9)) (q (ReplayFast.packedGroup 6 0x4ec19181598a3a05628e9d1d3168544563c59114a3a71b0c8eb86d91666040c8e952038a1a04fa900c51d15052bf608a8afd0e2d47fe28d837b095147f635f86e70d9e17048fdc6710d6d0e5608f811b094e017435b85a307290e4e2d48392a3f31d4c38e51f786f20edc308839323aa0fc205cc51d01710e761ce84a8a3eb146428384350a5d47ce0788b32a3e31e443f3443b8a3210ea3bac7750ef947be2888524a3db1114044811d094a0ec28f5c51701de05328f4c41323a1479e8d28114a3cb33d419a51e38eb60cca3bbc7d70eed478638b87d70ebe0cc28efc47922b9477607b80890239476e30f90e2a3b31fb428a87eb0db1475e3618515061a1a1436c4aef95de11ec23c90d4a31b1a3c16386b88c7718ec1f885e7231947563c08772a1c7147406690e288cb115423251d38a3a0bf405f815aa3a30de41c951cf883a107c20b8b51169e43945a946f380121e7c3794c878a2e321a8e6c0ef0225036e22280daa193145c18890c88f231eac3c847818fda1e0208bc2411321043e08b847b021d316628c8c5888d7115c23551cb88ae1f621b2c36507c51f3e3e887cea39312548e3c4a70d69471634685b70d61470e25486b10b820e0a86ecfb303864372579c51715e5470618080ef19fb0cc467e910ca37f452c3ae51bd861e435628a90d4a2bb14548ae51bb8a3a040c09d815c94e70eec27a471b8a2213f435f8a72853f1c6c3f5814d09b61b6214ec29d094e0a7a86ad0d5029946e607d84bf023d45be28e916ea36f33f419a51b599ea0cca8d9c07b00e6009a8d8c6c1228545fe28e812f02aa034408e512f88ae44ba3a9c7e10ea5355622a835708c51d363f6874c9a43355408d47938fda1e4c2454aff89b645ca57ec7d70f4a14923b2c7670ec92bee3f987858fa21e12578c4a3075d2bb628b83111a4129ce36c917f0a491e1e05f8158824b2bf457d914d15e22bfc3c38a73061204923c3c78715da2bf457d91af8a3246aa3c3caff15fa2bec8a68af1060e04960928509098614643c342ef87660bba088c26f022146b6287814286270c4c17a8340827304bc09c45218966107c29042f1856e0cc2177c31f05de0bc41289170a357040c19290caa353146426185090a6145ae2198406a2b71afc8b9443b8a0e10ec2964f2b86ae3caa868c51d21a1348635f8d212191434618b90d08f531d6c3b187ed0f561c6c3d4915b0299321e8b580ef0f5a0534391c7670e452be67848f1f04da3aca57ac507087a14ba092c1251e92321c33b8af515f10a0e141874f8fae1d3a8d3c7a5234b1f5c38b51a38d1a1a2c2ad51a189864666284919aa3270cc4361812d0eb60c6e3f6831aa25b1b0c8c98d21a1a645ca57ecaff024a1afc27e91990f461f843ef86cf0cee2be457bc45715eb12f48964af39a4205324bbc7e10fbe1b423c3c7870a5d1f1e3ad87630fda1eac38d87a9029a1344292478792ee102c3708afd15fe145421890f7087a2bdc5798af50f8e0de41db8786a20f0c1c8834cf599ea1faa8cfc51d233d441e8839178a33f0c8c86851858a3a31661918c5890eb21d438d513b88ae44ea390c721230a0cca8cec4570a1611ba8cdc45708dd11ae1b1846aa3331444866852515f212ac8cbc45722594656287842707760f828c9c0f32219464627e85110eb61e843ee83330a4e18dc368518f8ae2180a8c6c3b507cd45de22b846aa2db1eac3d450d9a1b2044a8b1c0ef221902661bf84a8812f025c00580988e77163c2b8873aa2b711ec2925129826a051288ac0eb08cd04960928afea1c31b043674d698996047a6abc2ad05052bbe28a8d6890eb1fb43d0431b8a2a355a09cc51d0636040c0ab4125824a2bbc09c8af90a0219c436188750d9d35a629287a10fda355e38d87eb1ad1355603989fd80f643aa43ac67102722be443a8af1229a44a457d48778996355243ac50119da1f7c3f087a31aae433457d4139824a2bbc33884bd0a1a04e4578830309422bec28c916d0a5e049c0978a7322b64382250c51522c504e60928aef0a1a12f422b86c30a2a1284338887510ee453457d84fd0d9e1f7c3f087a322d627f40a082cd026604c408f846d023603e401f8026817304e405c8154824b4454578812514e645dc57c867122ca355c57d50e789621154873518ba19a462619891878f5246163d58762a307131c2e086b8a22b45dc57c8501229a2bec256812514e61154338918305520b344fe80ef2229453628c84c32299460e8bb8af90a0204d4250867123061b8c8668afd0f461afc3f087df0d9617a40a0850f15e9460e2508343862a0d0a8c0c6bf219a45cc8bfc7a122f71fb43f551798a2a1a1418386d8824b45dc57c85010ce245e428e8c5913fa43440818aed22f62bc4342813b02b21afc8bb8af90942033457b83450a2a1b943718afb15fa433430887a9024a1b5a8bec7a1219945ee15883071e521a8c785517986420c5c576915f15e145de286813522d945d61a286a3068145ce28a868506221b628b8c1f50ab545be190810321a1438618490e0a2db12840a04d2b89a21b3a250c6711a5614742508519093e29cc57d8aff09fa1afc8b286cf15e21f743f6875105ea2bbc096830f22b20b6c576824905820c64150516b896a14928aec6d9220f1fac3f6875b066134ae6958af922ba441c539850d097a19c457f8af122ca) (ReplayFast.packedGroup 6 0x2d443c38b588f3738c414f8a130f360434687808b00fa01d47958b551122225425e92098a1a43ac236919b093a48062bf83729e5738c422f879b053e284c4488895021a343c03a807d011643ac5a7849d1e5547ee1dd84008f3747dc3cd4f2b96a20dc479551f7898647d6284852ea3e71b0c18590d4a3db1594862479b8f362d5a8eec0fd01c945ae351919aa257284c25a84f901d6148c8d387ec8f37284c14f8f0f058a2ccc07884b509fa148c3d291a5022603ac5aa850d097a466c3518f388de71bcc3cd5113831a08e287ec18d0549348e0c681de96a71edc3a445dd80821772449c3b707e1223e25186b68fdb0a7c50982a9058a47ca3f0c0bf21bd1a261dd84028cc3063414e453b87aa13d21adc61107e109ee2e383ac80c3284c27c91cf0f4e1f3c3d291a50f4616d43d087812202115425a80ef0a2e224c447850f0872109c21f8b4f16a62d64030806506f21ebc3c980b30faa1194233811306aa0d6c1c586610c76183c308860d0a761a243cd827b0de604a48f547db8d1e1ada3ebc3d309ae1b423eac0eb14250ace159920e8fa700fc23647d1820a1f2e02884a886d70dac8bb47c78af215ec35884a307511f06282852c8f6b03fc01347b3882217a41e983f10f021dea31dc5130c750e5626583948f5f144c90a47ab89fa44aa288c5110f8d1ea628887a88f3f13248f6479d89f2444a0bec20702f9045e11d81168ecf146c8b541eb82c207aa294c1a71a450d760d790fc829f145c0a7418582c206120f4c5110a5106260b0818882c7058c0f4434d869a0d721afc34d06bd0fce28983f288cf1154233446388aa118a293c5110a4d1b6628a86d882a7145c0a9414b8a2e052a0a8c51702a11b6e28a86da8daf145436b46df8a2a1b7a1fcc51307f10fde28983f687e3144c1f843f58a260fd23abc7670ead13763d584dc8ddf1eac37747798f561de2004c7d300111c063e987008f331f6c3cc46eb8fb61baa3b5c7db0ed51c9e3ed87268eff1f443bf448b8fae122a3cac7e10f291df63f0877c8f2f1fb43cb47518fda1d423acc7590f811dc63ac87708e231e7c38847038f3e1c0a344c7cb0faa1a2229dc7b30a751e6e3da853a8f331ebc29d44dd8f3a13723cbc79909b91e563cd84dc89171e5424546ef8f2e122a004c6ef001146f6361812d2379476e2c5818b82c2062a290c5110a41474e079814d8a2e05328e7c4b50a47144429151bb803a096a144c66901c20a2412c446b8976142c23551ab825e463607b81568dbb145436e50cf8a2e433a57ac51915e94496265918ca23713248ee51158856476a43bc2c710ed226622b889886c300ec1b041e7858a079a876c51d21d935160b6912486eb0d3c1ba466f88b619ba050c16b0141039622e80e482ff059c0bf419982d20662298c5190a6114be28c852e8a5b1464296447388ae11ca236c45708d911c622b8470878b0d4c1e24371869e0dc21b9c34f06e5100e28d84028a671464299438386a20e0a0fcc16b03f1101628d84048803146c20044078a36101a204c51b081100e601c8d4484b705b412d425d82da097212cc16d04b109560b6825484af05b412b50d781f6435a0adc51d02b5055628e815482af14740ab50f1898247d286fc3212375432e0b5911a95fb130486f40d58112035405e849d09e643ac1b383e08fb3473c5ac429f853e142428c84c321e2284c0928b590fb226123efc03f07c11f66261850916b6145428c852f08162bd487b843116a22d3c5a984b700d216a48fb437f898e170435b429f86fe284c14f89848f17040c192815d8a3a057214fcb57024a0a7c5a78069057212d42888b5b09fa176c57e47178a3a46aa2edc4b501da1224077871b15060bf4292c51d21950a7e38b84450b82131c5ab84b50a222d6c27e86bf0a4a1e8c3f087df053e353c5aa429f96ae049415c8455096a144427e85250f461f843d087ed0d7e131c14f8a83025e176c599868f23f6445214fc455096a144429287a30fc21e2c3d087ed098e03bc14f920d1666017434783ad0d6e0d5433884628e2f131c5ab81250dce1c5c5aa82b908ae2d643ec8b510c0a17a48454717896a049486687a50fae1c5c15c80eb23a647ce8f981128fd703bc32a47878c0a17a4789429f8d0a0c4414f465581d6044a2edc7eb0a3a1a1436c82fd0f0d1276287813e86ff2d5c27e82a9142612d428881250a4a1e943eb871705a21a3c8e98b550a1a0dfc5a78069022a03bc541846f825e04fa1bfcb57142612d427e85110a4a1e943eb87170f461f843be9209242626142868457055212d423787d911321a8c5a8835506d20dfc02e8399022a03b4077920109510dfe33c84450b8214344488895085a0ec45a9849d06fe0df41db840f21d6176c1e985e70ca9484e5ab898516b2143422b84b509fa144429287a30fc21df423787d91132484c3518b510c0a0e7c20e85e92169484e286845709fa11bc3ec88990d4a2d441aa842d083a484a90ac14b09b20fca908c42d16a60ec41d7843906aa48445a8442d86f610b41d851cf882e473c0618b52a4272d4c908c5e9076e0f4a907c0f1218f12d42888115234e431a906c4b50dd24332905c3bb07c9482625e8b5514260aa48e982d08dd31ba43d651d3896a144486680eb0f421e943f687d70fd61c5c089848901de2a0c4c2916f23a62d6a903c0bf240b))) (q (q (ReplayFast.packedGroup 6 0x4bbc6d181fd1b954bbe10181ff1ebd4bb66dc8fcf04123d4a975c57d01bd4a264ad841d12a517162e29288a5d313ec29152e789f6107429152e58442076a971c16902ce076a970c04108d949be93791eea5bf135c1f851cb831e168225dc4bb23954b76683838b1dd1051e2868146a5b702f406952d98a1a11ba03ec07d00ea009a09ec13d09ca051a96bc43901b94b5625a91eea5a70bd41a252d18a82095a967c12f09394b3606080d8a5971d6439652c9882e4762963c495094a0eba8fcd1f905b54b1622280dca3bb04dc8ee52c381fa14920a0c12f02814b06104820f1cd14afe38187be889f0ffc22750e7876e0fd2447c0eb21cd0406080888e86b7106c1db837906b54af605f8158a5770c541a252b9863a4ade05f815aa56b17a436086d0a4eb03ac93a52b3826209528f9c68523e54ac609a92af85ea050226ec4dd0fcd439e28090e6a287450c23352ad9bb2080c7ed52aba172418c1338fa2a23f447c38552a989624a9e2808677236248523a5c5ef0da109ce3a58272a54b11141d652a3a5464a9c9528fd2a54f07f41048dbca54b080c6e752a39ec63d5c0ff8da6a54307f41048dc6a53f16048a25281a502044a94ec0d30162054a86cc0ef21b247aa94dc4cf23dd4a661f786de8b23164c2c884a8a52f188c11a529589f2119a949c42107c13be677c8f1ea5231a148ecd1d90a454a3e078811288cb0d5c23251f1a3e233b293ac50124e93be677c82671d654a3628485308e971e443a54283a3ae1a1418682830fe14a2e1229147a28e1d12944c37b08560ec2943c30501e62266288833086d30da444c52858dea17c2884c5f12212058a941c2c10d1e49a28ecd1d90f414a068d287a5219949fe26385c1075149d6078867724e949f621f80d6a4f7452c38e4a13895e284a93cd14b0d9d49de06684088ddb17643765275855a439a939c0eb24e30ab4089526f8f821e82936c35309e949ae17a8342a4d31b8c8c1526789f2148a932c2b91aa5498e33b90e0a4c3284492fc12d061e1b0c577525d831a076292dd127069948b6096922ca4b306cc80f52578af60dca92ac6a3023548861c184a8a41f03cc907406180c2142491050ef8d821e5a245c0f322b61a1424587f087030e0406590ee8eaf0b6c3ab87e8a4a745b48f7525181f2024a0eec18d03b9493e1bd8400a49b01dc925c0f90239018603092498a1a4882923c07701f2160a922c0890235490e1db87968cdf1a2c33752418926129c08e4b5789960b3c5ab923f894e047a91ec57f06e948d61bc889296af132c2e182cf0d711dd627c84ad08320d5c3ba4b5586ea15ec1f24b5182ba2d3e06280c9004d01860308b4f16ae2d5427c84ad11222d4420c83570a461e8c2da92348ecf187c3b3523b859e48e6043811aa46f021c06952358cee118a128c2510cdd45fe342810a930b16fc2ad458389960b3c09040d58b060932030c06101aa45fc0448984a4671e143d3523181ee048a908c40f112545fe8bf8445130945fe03084c9023a12942e083b096b30c2c09691d2912b1a2c12b48918a1e488206acb5516ae03544c247d981ee45fa06ac7d916b2018404484c909f212b444888950a461e8c3be80d5023a046c5a88605094a17a490886a50d5619dc86140d58872143c06a522f8f0a1fcc36e522d861e47aa915d1f10d951bbe28a80f10d0a1bbc3fa86d6a453142487952278c3e1002912c3f115f61b5a911c7d303c1488609f8147026a0bea90fc4410a121304297415782060c940ab521d820643b290dc7770721485628080eb2429486634786b8a42f00fc04852158cee119a909c0b102b9483e09691f28133012c048405380a60262906c0eb21cd482601f83e28e2b1c5408750fd864a43f28b5c4d70dad2bfe26d86d88f8344048bd8aff2191186625c87c08783156c1e0861908011be637c87e680c301844c2512b877e0f8287dc37907e51e662d687990f750dc601f83709e5715e435b4d0f8af2180a14fc3bd09e90186030840b1a1e0a7c299c4c30dc214ca687c29f00c2343c5a88b5908362d3c3dac50921ed041608287b49a1f0a7c5adc4c315e914b626186e10a592d0e8748462853f0a7c0308b57112222545a1807500fa022c5a7841916a22d4e28790fa9687018420580dc95072d4c1214a1386ae11941e9879b8efe1e3a3c3cafb0db51dd623285b50f46148a2edc38f0eea0f4a030c79b00c2111c5ac843d16a218142f48e3500c21e6c223843d053e284c448889515061e1c08685db00ea01f4599c50921f52a0e2618a1301d62d54284916b0a61223e07e802682171afc36c406196ae042c03047ed817e034a3eac0b101a5018614f8891112a018403a807d011643ac5a7813f093a14345a88b5506e20d5c717406180c22d54901813505f638aa030c7d519ee284c25a879b053e13e429187a30b6a119c232867106aa1fb45a7835716a21274097806115051fb626385c7111e0eba3eaca13096a0a7c89582c50fda2d54599871301e244045a1920282172d5c14f8891112a1f545aa84bd021601d403e808b2411042e0858261097a14348cd86791426043490190ff1a11176e5a88b590c0a17a4689410b942613f408590c70bb62d6a085ca13096a1f545aa84fd0a461e84880829f0216480c09a8b4305f62ccc1628f089687049c09a812f16862a0c185814c8f0f) (ReplayFast.packedGroup 6 0xc641a053b5a6761b628d3d1a725a94ece249849505b1050e09a82f7028546f607791bca7630c141808b92a6434c849c48ab2a75f0cbc8df86cca75b46fc19953ab8482251a9d4c241047e04929d3c30915e6136c8ae53a58bd21b3294bc16b166515362a6816b0aa64a5a9d1c1f90a7e45129d0c35108b212a29cfd355097e48048cb539da0f6422c1e88df0a5e74bcc9ce820b03fa3ffa9ced039040a3f6a9cdcdd908c235e27ebcfd7041a07fc7fa4fd7a05a081c7eb539981ea039291fc493247d0f0e09983c301494e5e6c28d75041635e29cac16d02d20a8a9c4c30127114e4e098816d04ba155487553918fde1d4c16d407188aa13fc3ca406f80de000403850ef825a43ba7b1d355232e3d8c900485981f6021c161812290af215c42c8026a71f03e403c811c898301ec0398b3288531304214852ea71b10c42978491092a100c279815488cb13fc232538b8a9a05a40b585530c4608ca9c4c2ff06062a8a8b0c1a922c1223e33b888ea56b140c95a47c78ae21f1a3d5c6770f554c661839318a60707fc9814e7b84be39ea9c3c6bf22f144ae287912aa42b12c490a50d181ee43424c2c4b913094b7e30892df0db52bbe35f830915dd4d7616d87550ea634cc3f7935ca70b148420f87a70f9e19023dec4570f794e0e209837907e11ece1db85030f654bf61db92fc9ef31b0c7bc52bd825e4af29c0c12f26014dfe0618448a6fb12d4258892ca38f0d3c9aa85550a96150c33e84cb248a48e48e3811f0b92129c35b43498dc60d229bcc2f526f14dee17c8348a6f30c541a051c789961b8c8e35377849638fa9bac0870b914dce2a8854326de180c9b8c34f06a6143c21f83e0a28719dc8a1446789f212b433b91b108cd227644e85e90bde228244ec91d0bd622729b7c50f26c14d562869354a6db452c676536b897214148bb536986a60d4421880c30805471e8e38d68a6cf10e41d55365887a0f829b1c6c909e94d861a7835307cd4d3e21c83e09a3338fc742825f1c8d14a668c934f0a523d440d98d2ca6bf0d3c1a884c9075d4d76096935b861e4d6636c935789120532483d357081e106448353579226104c4815355897e11b29a9c12f09e90eae1a78351011213241d553519b9a37b41008dbaa69f346469e8f6903423eca93fc34f06a249fa9a6c4bd269714342365349897a11b29a3c4cb08b20d4434780fb09514d161668d68a687389c1338e1ea68324844888357126548ae280922b08cd2616282846c85b3063418f82a485af0b6426d82d68dab16ec4c246cd8d9a133c36a533f8bd618fa99ec5090a612cc65a68aed16614cee26784db190d4ce6188830f1661186e30e861b0ab54cde0c682a286bb0dd41f0416182c20d7299ac16b03f2154401353339962080c63147018e021cf2998c12d23d54cbe2e186e6a65b15dc0e9803d02fd326e0e68c9aa6570c24994c3031551323e1e88b5c98ab08c42cd862298a30edc35f8f78989b31546268c8d036e3142626c1bd0362313262accb3191e06cc62a404b809e012c11a532795760d5c55a531f860226d265bc51d263e32dc98c9317a62e2b0265bd31f0a3a2a545d08c9d861e2e1a0bec56902f9326e2ca804f033132562e781629913326c64a8c89036a327264ac1a9033a325264dcc8d196e068c64d520f8d0a483a992c18f03b14c8e27e925ea63f147498f932186120c1c1818a92a63f147498f8b9306022a8a98fc51d05fe0c14559531da23e029a98dc30f163929f61818a7ca60b173c982531986220c34552531786162f420c5c047031517462e88162a62b18bc2c485ae85db0bb4193458d8b1a0622989c5f70ab5499e2569266a62345ec36d530f96322c542078b12a28f16bc7c9c7590e6d356602580ce998f451c12142818502331c65981b5191d14c626285309a3f132c35c4281850232dc0dc8c8c850306c40df8c948387070c0dc81b71ab1070e7c981c31a3d09fe140848904fd4c3626384cb01294c2e01b834d224e02a2984c03521894c1e1cf913ea60b091c8a3d14702c54586024858b048e45840c445f18a6a14e42f847058ee21c12981c09d02c54c0618e92bca5ff131457a52fd86f2104c1f95045819a437a73ace751d023e0413290449eeb09ac1308f5e9ceb4bf473a826b1ee94bf612f82611c854bee97d826b04c23dda97dcf8504ca411a97cc5d30c013c5e71c8ec104d63c5a8f6ce9b1f4609ac83f4e8983f639947448e97042e390c6c08035036a47b2917c4b30826148a8c4c4b303d13de620b861108ee1b5c23c84850a4648cc1f844778fe61fd43c2916d07e211dc291435b8c220d6c342922e9ec712fc03d811c9eaf46248f74f3d9b9e3d8c10790228b7f16fc35b4ef19e863bc431a8f3c9a4f084c9754d199a4e06d40d481c11a31349e7ab81bb0346349a7abcf791a3524364868f571b7a08146d34f57840e3d5a486cdf31f16080c7f7490b92164be4486841d12054be620f84191239242e49d890b082a24927abc20f1ead4bde0ff8ddca5eb404c80f82611cdd4bce7ad8fa704023db2978cdab1f4e08347b6504984ce3a9a7d4cf6f1b5a08347d44077810201dc0134f79835e3d2a7a9cf0b04be3ad2738ce711ea640340fe8f769ea708041028f5e9ce33f947e7820b1ea538fe7388e7b1ef209bc71f4e7b84da09ac73d4e71a09239c41388f70a5df)) (q (ReplayFast.packedGroup 6 0x946348825087af0f5c2eb4465895e11928e1d1c52385444601b911095df13f4577448b8a2a122a1f4c3e90d71517ea2f83e0aa0719741ec8656aa03121436f43bd877a1792a7fd0cd09f253f63d1914b24c54f2e27e93cb287d53ee334867ca9f313f46b2535b825a45ec88086c326b553de184861129c553d61828309177952be29390cd295d53cea6193b8a9ab1f04a6a54f18b7a1ada18dc309063553be0a7815109b6120aa76c23b056a0cdaa75c13505ee46b2a74c1ed05ee08722dcc5b906fb0df41d4528785564a1aa73c4bd095149e6579833109b649e43ae54e58b861ae2a71d10122f61b6c36e84db26ad538633494df8b0219f294dc3090eb61d8c288917b22da4a6c24154dd8d7e536e1559106a7670b149d953858b524e12a6cc3552275369e1068da6a9af19dca0f54d58f42149a43ac8750a4d4db69b687a2a9a7063c0ef54d185be0a92a67c5790cf9533635f86d08223044408a54cb8ce233b447f54c988ba116c12c54c7807a4a7a1b2c43906c953168b6943ea98719c48b24d238b86348aa48c4b505624a1a8fec6bf0db51c4e38991a522021e948fe4f9fa9223e7c6005491883e5242a60d16d1a6647f696a84d123d5435625a80ef06221a14937933b09a243528c1d183098e47f29d9c68f0b864ecc35b54bf897a4672159c06905650d0e37182c1068552f627e8526a97703bc0a854b9896a50faa59c08d296552de8c381e8a96b02cc30a86f2a96713249638120a96312541535443887e510aa57c41713ad0efe1df80a4a4db116493654ad89fa1b42a12c671284952a6a5489b6a95703ec1619336a953107c4e054a789fa33b2a52c2c305b1528e20b8bc8a943030c213949f87761012a4ec6c109fa50fc6b2cd650da1526e27c8462a9331b04a4bc5eb0da152561dd842507c9524e0ca823294e7146c53953cf818e4f3aa42c1950471486e3b587ba8ecf0eec210924e86f70dec3b340e5849e03927e2c413243648ba7cfc41f2909358e919922e8343358c7cf81a11f89524620b8bfaa91f13cc09f53c3883a4f0aa46c4930e49522e5e5830b17354b5e04592d6a91306340eb5487883e10745fc54858826304aa41cec1033a3b4a926c4bf249a11b41b68026a90301740ef547f847e0ccaa3ec20f1ddd51ee3b1916d231151e620f81e8a8ef1e848c4547588da48048cd521186f246243d08781242151ce30593d5863e4f52a38d2530ec5036e05880daa8df05b40b482a6a8db034c06e80b108160fca9d8c309276151ae33891a0a8d34ea411d8b2a8ecf030c3b35467850e08e2a32c379081a0e42a31c055033151862bd857922ed517e2bd86028d13109c3444be9888a0ec25ebc5470c052f4e5e9841f08262fa25e9cbd3082e2f5a1aec50f093a046ca2f84f300f615141ae5459826a5162a2fcd210939517604380dca8b71764050545985ea46b23efc50f09e61f7c875541b8bce4d44103820d1fa115be280941a890312040a9405780ae15ba643c4fd190d515e26484390761515621f80dc96ab2d541f05453887a1822a28c543004d50a61dd842707c94fd6a1487a292ff17a49fa4117822e4ea44bf544f8bde17a459f544d86da5132a0fc5eb0d991b2e1e9941f0d9551363e992e100851c86390814ca46b103491a524ba40612fc9aa813302620db401391b32495512e09a849ca893022496b53e5a7ca1f729d6c6c1275a1b3aa23c4230a5d486e90d87a4a88b156c2f983bd03ea1792a21c2fb288317f41f2543f89fa47baa1ec951082a255299fc23f267d50ee1fd84a88faf140c3eb5439a6aa4e7c01f811a993b0c4464e5113863e444a2e2c08d0b8950de3e98120a71f13241b4938f28634d541a79430a86b08ec197543385ee04f2a18d0eb24051d2e281874aa85f140c87045e3a0aa3a4c1328f9a878b178c1e2542d860a5032a15c5090285057e1a8815ea853452c3665427847e0cdaa12c5e70d99508e17d8f1aa8431e5438e541f86aa19c49b5541d88621822a0dc0eb228550660fe8f8ea82f1afc3608bd0a82b0edc03853c78a064f1aa09c309060a2f02a08c241160d1bf60b080470df9503e11d8336a81b140c2f7940b86622bcca04c75d09b625daa03d407179a0c245fa540786020c3c60f47578eae4382a02d2c70239500e3e18198a7ef14f49fb454d82d215329b1c5550aa20d4c9b152c581124b1206ac04101a9466625c919924022612a00c39f0fa60dca865d0cb09e94ffe2ec81f88433059c0b58218a7fb0be430253fb838a08ca2ebc57b0bae18029fcc2f90c0a3d129fbc5470c014fd62f78b84a7e729ac1ab8a54a7e33c4c71a810d1a254fbe97c8232a7db0634843c29d054a03fc12d5081a03242043179086a7d71b0435f8bf6a5f74bec7418e4504be39e214bc297052a12a29f4c6c10d7e2fd2247c48f09e94f9e2a0854f0c0143be28b90eea5d3103c97453e5a202054a9f1c57d22894f8606183a0a7bf030c06c53dd8bde1b329edc58106ed4ef6286912fa25e4ef29ecc2f525754f5e28684f4a7ab07b411b53d38a360dec3de53d183da08ca9e7c0cb004d4f3617c813ca797359487053c986fa16829e3c6c10e9517d62fa855a885710ac32c53c58ce22d0a9e1c40f18254f0645e88bf004d4efe0278092968710641ab8b430a454ef689f8472939b10644e653bb8ce24ee625f9196a76f) (ReplayFast.packedGroup 6 0x1f5aa8ac62b0d9953a60969044a98f04b4a23c6772089045e08b806112f208f44e053918bd24eba893d1270159494e2d48eeca32304bc42f885d21d5460e07c87caa0e3066408c87c2a08341047564bd78a7a2f5a820ced5040636427bec4a9073601441c14f73898a21626a6cd4d04c609b47b94d4d9efa099c82049e180e6022408c92208ad715ac107930893bf1e048bd8893090a1b5a4eec2c10d1e0a824e4c5ef0bd22df24dec4b50e3526be28394468507017c4de828305ea04f24cfc67d0d6d263602f914d1379255e18e834485070a0c4ab805f137a03ec9a2496f8d8604b4187935c92af0a0c4d7805f137a255c09c914d12de277409689e1061e321a411c6c3061a208a141c283131a25bc02f9117137926364cf89af061604b44d789e112f71b0c4114283933e255c07882ad135e092c14189e09047092c9c891d69043063492e94c703bd14b6a38833287eb11e4929405f8a5a255c1fa896f13c2017c4ee84fd06124a6c92f89af23220cc44cf80fb05b20ad44bd452d87ea25bc4f0805f13ba13f4184929b2a250fd64f0805f13ba13f42968957096a47bc3d6876507ea0aa441083f50552278402f89dd09fa14b44ab84b523de1e848bd9387133e1eb43b287a322961afc36883370bce0b144bd823b29d226321fac9e100be277427e852d12ae12d48f787a122f64e1c4cf8103064a1eb43b2868f054a06344bd82bb07ea20864d7830306610fd6296895713c2017c4ee84fd096a47bc3d0917b270e267c19281030d1e0a940c6897b05761eb43b287a322960fd44ef832923060cdc4e480970476353417b898c8a5b46ac38b83232a9d11f615b833687f31c7438f87950f0a11f41fc442f831a08d202fc9e100be545434786c12aaa25bc180812d26ba4d6c124875b0662544c15a8957295625ea074c42f0a59017e4f0955b135e278435f955512de0c2418f805f058a0b6407d8957056e544caae907920e21d7426886e105ee452c4ef94971319017e4d7831f12f6278435f955512de0c244108823056a0cc48ae875b0eba1d7c24484790d061a04a71914b234a2bcc268812b0252533467685cd0ace557c4ab8113022a03a402f86f2aabf0b1c785555d85b203b407d8af3056e255a14fc29f0ab55556aaa89af2aba45bc4cf555d93c21afcaaa89af220e31644ab5555a35e54520e6c1cd0125553e4d79515933e0bfc4f0917f0fee1d944cf82ab2a2952be27e84b528e2553a8c8d4dd13c11d5e3608756a08b1b04125875693af13148fa43f5aab60fd44d7830323210fd64ee84fd06525554184896f21be411405889d7295e184420b83f50f41556ea6e899eaaab1894373831f1e5146464ee84fd0d7e497c4b7955523214a6e3ad929b0f5245ec57fc47915fd556619091aaaaaf040c2925555a2f6555436d5545864a5512883c2b1220d33d667a91d6aaab1844192954513ad52de15b84b5296e0cc28dbc2ab236e474a2fcc5f90ab53f1625983791f89554e3e99474a33314143e991988df71bec0f54f1f9c563c7c1378f08939325ec03489c880b31254147805898fb09941348ebe98f731f463d84a89f1f3e3c76055518bfa0f8a02cc6bb033201642544015802a003404940058e6e1d040c4800502c5553e1589514a51f0ac4947554d85f205021adc31106b5552e18186daaa9304dc0aa55478a92096aaa2c103019a056a38ac0eb0e2a48529c6c4312719494608f9251023550069dc93550afe143425f811b280218227b1c4bf271e492c7b1504f864a46aa825d04f04d60994825504f9d0e097c73e4f8f9c7209947834e8d9f1e3a34132904eaa8718bc31a90c0aa830954070811c9ef30edc7bc553f882e1074567552789b61b4269dcd3b23413e2ea938f8a8e0b158c1c5806f0e0a0d32a28c16728a20dda7e0d02b1f8206a40d3819d213e357ca968f9aaa7b0c741a3553b8cd2095aa9cc12d01e60c2c0a954418a1e0eec2129440a0e70114826c02b00d53cf62b18161069a1dac3984da79e7a369a2f0c5e103f13e368268f8d04be41caa9bc51d025e49b216cc68f058a0b621fac78122f60fd2869c3090d7e1b6c86991eaa3730adc44742bf857e46e2a9ad1ab02820ce46b3553389961ad2a98d3490cf954be10882e32a3a096c00e93a2aa5b00f40c0552b836a4c22a94cf611f0606a47a64f8b9d5a3ac40df8eba9c8339041348f8682b304bc0ac4f3d9f163cf41048df29f17083c1058dce9b4f3e2c6d38f3caa4f549c0da81b11e21549e77681b91dc9549675f8e1f08c23adaa91c7c324414fce30d8656a11b4fcc52f4ea79d4e42341358faaaa43115c22d867c87eb0fdc1fa848522d54e36060938d09c613942018afb894a0552243c61f2941053e0a8814f090e122426c84db07f22bec36f551f801e002c12c854903315476007800d05c608440fc854f04b544461e89110aa3700ac2af83d12a330e2c1a655178eca545617f83308a67111c2995143a28611e4885551386120bc2a88c30929dd543e453950981f61a3ca84550d8ce24382a85c2ab065954261639394a9fb53f49335507a6b63052a77d17b220253baa82d505061e0c0460a550597920c245f5549b97a218445e75499a24a1ad42b994faa76313f4a4c436b8cf612f41b55393856e4702990c13527254a569d893208f8f131c3e351c5895a4a522ebc4ad2935)))) (q (q (q (ReplayFast.packedGroup 6 0x1eca9d1c21105c64e8aa7ec1cf27b54c0e2e79302a8cb13f4a7e527181e249c26ddcdcd1b4a07f46dd51d586f20d5c1db946523aa0fcaa8bd16d29794b46a1f84790215355e96883768fe300f404a458381ee160a3a7d1d70fe21d3c18686851aad5396066844ca78b0c141848b40875b0ec41d6836702bd48de3e887d3011d067e0cf901696cb1a3c1628b64a43f1a3c2e182c50d7144a628691289aaf03c41258d56872b13e42598419278a0e528bed24b28713d4e9ae917c96cf03048764b6589861b84a724b5f85ea262616093b68f9b26243e64b5d9ea63bea5a2d14d00c12a162818a15882217a435f94cd0c2226464ef87dc89bb137495a498781ee43b23e6c98713224cf43708b6516ce1afc4eb840b229a018426292ff0fb210c45ae8a8516be17a418486110db6277c3f987cd0f0a18fc87393a9016248da4c8c989132248a45b249919312261c4c4899116b62d724c8c989243e2a144c88a15229a0184903921d168a2cd495a82b12a2e1fa290fc991131217a4281914d00c22d9c8fb8431243e2d7a4c8c989130d262e0669204931326448a6850908521ed4878898913160184ac8871713060184a6e8992ab23140c2f489611326487ea7b87dd299946d68da86da9323487c3da8990a1fb040c34790fc8fd70adc3f55523a5c24a7a0c1c1832a453ee67a682651f71563e18c8346ab1b1a342db86b89a3b34e4694819d1a3945c68b88236a94b096c15041eb806207aa881c01b004a041c9d042738cee03ac90a82ad04e52d667de81b51f611c5615b8714934734cc5ac4291851e0a44a5247118962268a321c5710c86180a316c045071601ac95f85b2816f0b7c12b40498092440c05b87110e6916ae2b183870c5a16ac1a6558b897e45da8a3d23f1a3d3afe1378ebe8b57061c2d54f3d802e096a2b4c1af0b160e2c01885691e7a05842f69146ab1307ec89145ab8f7e16aa02dc03b00b5561e0fd85dcab0b179cab8558383f6560601e9122aaff013408c808eaafb118479941898b160622abdd0ff027d495e01f9256aaf3153c2bc82fb0cfa143409a91669f27128c35845b19f2616c2abbc6f102c13aae2c081fb097a451428692e080833cec1c58f2e806707ecab880331b1e55e40148041007a3aac0ff8e231db23414abb8edf08c24ef414155778afa05943028607033618942a7867d0b86117cabb8eda9d5700cc6c79579007a010401495710afa07ec6cb8ce11d5636740b286050c0e066c312854f0cfa170c22f95771b313aae0198d8f2af201046cb8d7308c20a0c33893bc9b1f3aac6c781fd1b153aae10481ff1d5555e60fd93e32ae100ceab88ed51b2207ec1018ead0afa389401986050c0e55e4779854f228a4bac007826904de3b8c77282c504b155e62a7862502ca4a7c33e819b008200f42e1845f1dd2341c77695778ac60e2c1af921ba43616caab9c54f0c0d11a694f867d2a6211a49705571aae655c2abacef304de3b92ab9d573041a081c76a55739dba07fc77755719b22366c1008d8e8b07021c2c154a58326548a2b7c4b10add51ee07d94a493470c0409689a2a6bb0c24a7144838fde1c7436184832219487605f921c8203040425451e386124d6c8f1516b825a1c8286cc4bf02412f0e1bc83b728d92efe36891050db52eee07b8a2e9763143425f9534973f51ec19a4b91a2d64e0a1d4c36307512cfe30586da961312240854aa18b221722517c0bf21d9268e15b80eb21b1050e4d1935d1722050c5cf8b09145e2eec5df942b167e55c455080ef1786130c1848af517620adca065571a6ba481c5c8556b8ce21b325ddcb09145e12d4a1f87a30b6a48545dd935d172255a609a9202961355a491d8b08aad34d745c8813502862e7cab48a2f24062eecab88bbf219a1eb43b282b52ad60cc2ab8d35d172255be09a956d8a1204faab4c9a326ba2e44ab49207154155a60a18b9f2ad203bc0a18b9f0576268c9ae8b912ada50ac2618b3f15ea50345d8556d9786050c5cf82bb177e13f494d8330aad7050c5cf82fd23562a84ab4c309178550069dc86a32801558e360956188aa1374931535d8d824d745509561177e1eac5dd84bd2ac6050c5cf82a9056e359c5175563aac22efc36087ab177612f427e935d1542558cab3d0e12acb19c48cb556382862e7c3f387e922da1d94a1f8331096a0bf48d58a2eaac34d74550955f8a1211ba9aec143173e1b041698149025a0c045e1832726b64d743ad833104c238b2aaed0e10fba1f9c880916d221a22f623d943e82872e9c550914d177e13f40a1955d1721050e45e8a2f229a2efc25a943f0f4616d490a8bbb0a1a0bd4a2c814317621814a278f1aaabb497c5e1554d8ece08bc8725519825a321a690c53d0b1e19f43584ba7a702268a45ec8bd134522fe287954c917b348445f82cd117a14345dd8677177612b45d884fb168649145d3511d81ea35a245fd14d177d22f609f88bd117e04c409991b3059a046a690c8bd117e143c1668d21027d3d3e925938f273d14e60b68169053907ae2b1951883431bc489a91030a7207aa0b7c16f1e9e06bc0d0416f82de06ec0d04189a23a0622aadc50b06c60f7aaaacc57265e1adaa4cc68f058e132ca4c439586ae12bc27f85230f4a1ddc1ca554f84be41aa822c45b04b51e3e18590448eff140c257835708c61e3c3c6877f0fc6) (ReplayFast.packedGroup 6 0x9741ef8e7b133d0f7e2a8854b122601c42b3884312f6263431182cd05a600942aa827504ba132c918824b133e006c01080cf0026150c8a28377039223c411a845104260f7c485882920424184315905e933f35347c6498d869e4d542aa85430cf925ee1a7935512260b342aa84cb0a8625ec253899e92f74d14489c567020e206a421c567020e210c40d48f1811a171c9af48438ace0b4c4218815059a155401280fb0d1e5292421c3191029159e03881070a0a471c2b347f98dc60d1a38fc26b1ded159e47c834f0ace23bc9b388ed08264d54a3288f48acf23e41a7935511ea103ca324071820e0b4c28285510a96150c28c8071268e453440d92ff0a6623bc47e86010bd221a4480862310be0c9c1878611214101c60838071229a0b4c434885e80e3041c2828567229a01c238ec6110f6501c6289812d076e20f4038871d245a2402038c5030d820d3c8a5807111ea54349b54567820e159c261914d15ea206a2b3d14d11dd0eae39187f70e3e1e14308830f2a020fda083c3ab11e21fe409681070a0a159c421883715da213a421c4c31086210457a88049087140c421884b142a213a421c805060204b442180ed0026006c370844116ca111c41f8831012a10348b58af3037a35aa2b3c3ab0a0a159c28c9347069e4cf49aa86e11166050c4618501142a205497f88ae8acf0eac47887f90a0a244c0968301069e4d544bd8567131925ee97f897b12413e1e8a08c9492271b040968513076e244c038871d219d3c96370894292270d3c99e86e126aa140c4998a15125d0eae47887f90756041c28285131092244c1db8503025a0d3c9aa95631259244e1d5891b122624ec9b8882692270eac083884911e21fe4096830105a6244c45d80f305562bca489c6250a0a15442aa80250a964d1c163868f127e188c308825b199652ac442c2b5110923c61d58107122623c2723c50f26c5244e48980f721da02fc41349278cee457a489c2d310d123c6169884910d3147422c8509025e4d8a422c2af04820cba3fcc505075621b4083882f07e621bc00d80210026009428c934710ae0bfc19482d30aa2152c4398623064e184479245678a02511a1f9c6e126790eae28283f30756159a3bac30312450eae36084fd07560c04096871b8f521dd4198847b287e1e843d187510e350eae36084cb069e004c012802100360eac43987a1060612848bd867123ae215c9a384df22ee1eac43443ab89fa48bc293886108160eac404477589fa1b04180812d15e6443438e87530e37452c16d826321c1159e1f98107105e04b4577884e88db1e84a5e43f3820e0b4c28285510aaa1b0427e86c908da213c181812f2a6e14342878845108212b420783b725d24a448ec87a1106e1214192878107e511b627e86c10a3a132c07b93a108da1e843d1917b2296244c8eb959d24c624ca236d0cd0a3a4d1c1a79355116653744994441888249fa083c5050ace1dd4181846d020e04b464388f0820f249c15d82a90d82441c083830306961fe44368851096a50fc38d84a10f421e9424486830d0219c48bd8777234a079c36d892310c2184c4378391031a170ca40492786061b048e0833122ba21b43b18479298911b628484c30ace0d3c954939308da21a2083c013004a008400d810710ae19fc8de443b89861b8421d4775a72621ca2b3c55505a6154436485052a6e13dc284850d0a1e159c49f8933124252bc461959b098e249c488934123161dd40868fc48acf14142aa82d30aa21b24a9b85090d82159c883871711751ede222927e8acf0c0c2aa82d30aa21b24a9b850d0a124df428784f70d820d2ca1f94af0e3612843d087a30f5a1a0c340917b22961d9436d89230da20cc419986130ace0aec72387fd115e1edc9e38749048d391e3d6876506620aec3d6876506620aa419290fd257a202a1f9c3f30206484a691c2c51a450e461bc84131faa04541c8856305761e62493c2fd257a20aa492c2c521f9248e36186110db5244e33f868f11860c0c36c41078212004c01280210036041c742891310ae52bc4364913860204b48e08c87056222ea478d39310d90f7e1a783530a1e0f7a458c24b05fe410a282c505124d219628c8509026a49b2421c68f1d0914167c388430d7e14142b789228a0b1afc492834f0a0a4dac33888650d9e1b3428185e726c2244a432c92509723e1c4218e4711e21f743f4917b0eca4e1c458868f23d2544c4325181897a1a3c9d04925924e391c4788f871086249425a943f0f4245ec9c388b10f5a1d943d185b5242a544c4918865097a566a7c3cf871162249c72394dd11e13e1e7c389250a324d1a7c3c927069e4d544918e8b8d7e1eaa68cce3f1a3209841328f869d0b146426193a09c8f46044588e4710ee210a73dc1d32a59391e2a185552b3219f44918677002603ac73d8e47279a451273dd18111620b04acc89230cee150c2aa867d01d63a140128e7b1d160bd412d5181a30245344925181924e566449192811086460488b8864a503248c25680eb01e20ab49405175862e45d2acec34f26a9566e34791e8ab330d3c9a651e98a3a040c9d051c7859a471a7eac4b323d136fe6df820904063f526dfcdd103fa36faacbc30117ed56562a185510c0117d62fd85f4ab27459c8c7405b8ac20e2c02d55918bd2140c1db841101d6284a3d9c37906ae)) (q (ReplayFast.packedGroup 6 0xc7c63d43458f6e155401288cf119a232c27d84b325d21e843d2917b0eee469447586150c2649bc452868f068a20e49a382c704b652ac43c87f9856a31da1a2c30909661ffc312834b01de4ed4340839100ba01a4691887885f31b8c3db82f927b2233217cc6e30a260de425987f9119e23ac97487a122021e0497e80b1238e20e407782f905fa0c648f588a509aa1a143c942f98aa2008411b82f906891e663db879910b220bc371887506f212cc908831512162104a1f80ef062a1e84880878110a21eba43ac6e30f6e240c27d8315121620fc8e787a10f02439c428c0b1068520be4288903122223b427d882f0a4d2146908892110a223ba42cc7b710b109763db890700e21414305879904ba2166431921110c109763db825d1206182c483892110a21fe44774851a31220be9ae87a084bb1edc483850504ba1fe637193d884bb566430587b70c4a1fe441787810f424ba493384b304b920be30587b70c4a48d412e8f5312211fe647688f5246a48cc9334799919e233425992350f0220ba18bc05f062d1b7e27d83b708ee277c36b87a108f2148a31dc3b910e5169e3cc85630abe0f4a18bc071103e205c2d388290c761b8c36f831725a51b7e40f8505081e13ec43a881f0b4e20a431d8505081e01c440b882b10121b8c27d87f90c16214440a86850622474c26d926b0dbe0b343fa880522da473a428c40f2506484440e47f980e2205c18a801b0042033c1a1c2390dc6152c00d82f524d60d0c16581988c7714142078071102e008400d881b0c76202406794bd0f421e8c8a587f909b61d2c409882b0f824d74a3988148ff32bbc415463b8a0a20ac40d840f09f6149c3d0917b0c7618fe74582828c7712f4acd93871029169e282881f10560ee627d8c5080bf0ee402f863b0a0a18fc40487f9102a169c41547f990362024347831f0ff24d1c163947b101620ac18482b519811fe640d84fd1012201496a87ad0eca544c415463f8772017c404863b0a0a15442a5882b0b4e2054160863f0c4620a430882f51e3918fe371926a8b4f13f41a7831122b61fd48b694c1245e201440e85a726aa22fc933828280bf18ec1dc834f0ff2201425a805f103650fc3d185b5242a0a0c25e850b0c7e45da02fc7f9100a12d4a1f87a10f4645ec2da805f102a4e1c415405f8a3a040c8c0921500bd1fe628e90d10f4f4d1c415881b29ba205232ac6e312ad18fe17a9174827704ec957410f856e043a31dc3b900e2205a2d3c43724fd0ee69b888f100e20ee43fc88cc8773141403888f111ce105c32a8851107223ac1dc878128ed0ee69b785e70a1e0de446c8417065212d43ff834f06964e0c26685230f421e943d3917b0eee1f3c42c863b0c7e4dcc34085a703f60ee246cc61111d5195647880710caa232a42cc6111721195642c88f100e2214441c84b526e21fe44668bd323121e948d2865501de1c5c42d465580e20d3c15b86551226236242cc8f100e2214441c84b5069e22949b887f9119a2f4c8c487a5234a4a3c48980eb11b1214647880710a0a21448e388ca90a34dc44739367119a104c1a7935511b2499c3d0917b0f020de442888a511d60c1c96f4851a6e2239c9b388cd08260d3c9aa88d924ce1e8427c84cb2b362144a7b88ea90a30d3c1a984cb26ce4d1c86b885910c2137c02e88510966104c91783e10f4a10fc3bb886f0b524742489c50b2691242e166834692130d3c1a9843d0a0e0f82478d4eb26e50be617c81f8917f105c41444dd8d82144c1db84dc913f14241a783530aa2150c9b2860090874414a66460f83fe367a306c43f2aa1159e09c8ba687bf12b45a1425d925e1edc48440718ace01c44154107882e07a43d1914b276101c6083856707be01c4282884f127e12d412e84fd0c1a0be49bd83410dc60bf44a184170a461e8c8a5860f256a2482307c2f9117e46b44398127190d18362a8854311464dcc30389210bde0b4c0098555004a150c12d914525f5097616980130aa2155401280210a860b04165825d11860ddc12593cd03f2228c9b986071ce1169668c8e3f04c6099c72041078ace041c48043b987721834307862f221e3f543a3806904850ee62098379270618ec1dc85a90b4a2a0a3fcc34f06a6143c9a7456787be01c408382d30d86159c47c883d103612d43fc885f0e2e22a4342830d10be23e428280130036464442188ef09f64b2447e87b7120e227a421c51d08b2391a417c7a125d11fe61ef81070ace20f4038882f11f1159e2828013004a008400d856710861fe448588f12702215c16093b7068e0be4371937309fa21bc7bc88629217205409c880891e3004c012802100360c7418c88568ff31d3c3fc489f89f64762421c56700e2209c9c0886c8acf1fe409680ef0ace47cc038882f1175159e160830f0ff201c416980130aa200842a1882f276e0c6417c81f9113e45142b3482f861e54623fcc3df0aa2152c40287f90c461b8c9c0882f241e20dc160958e8ff30f7c3fc8837241e4e0441747f987be14141608319108618443fc884a90870f7c90e882f061e01c4424831905821b0c36d90a70fde1b8c9db914b10960be49d888328acf36fc7b28f5903fe36a21efc913059a0b4c0128555108609d412e834f0026150c9aa83df05f2451433e937687bf244c16683491226210c4bd898d059a0b4c012855504ea) (ReplayFast.packedGroup 6 0x5644477425da35201620e1d14d00b105fe08a805900e24534465411580e20454475811500b214640bf93470a0a070c415825d1212248212ec84f0c4a130c1a785510a860f1c8fb844304ba4dac300928d0d4617a415b8f1284bb0f1c312834f2682227ca15889d1e5d070e28c9347069e004c00d8f25109e250c21d844116ca2484488888b012a1034034882b088e18649a08d60822b045402c817f0a324d1c03885050026006c0e1883911ce10ec2208b65119e233443c8095081a01a440b8447000d070e02c817f04ba0c2418f84c30386130c44f8af528562274791425d822a01640bf83090a324d1c009801b10522014370844116ca024440e880b00d20c7c6af411580b205fc28c93470a0a045440294f70eb6544a08ac05909861414038817f0a324d1c18491f50816184435f86db0fde1fcc8a587cf267e04548698839285620ca08ac0590a12146422c812709a204549b1417f80b2130c038850500260094010801b02fe229412e93c111860c2430886bf0db61fbc8a5881528562bd4446874b115d097629988148387111c8fa417f80b201c40bf88eb060a146422c93870fea34cc2849363024e474a0bfc30500b2130c28c805f29ba05fc881884f00b2130c1a7927512664dac34a928c82ff219435e834f267a4d5479289330a0219dc15586cf0fd21d94197823f2856228a08ac059098650ac8fa8af5088e227436840658a02249a02cc059127e016402f886d00e223842a8854b0a86019447c82f5022a05fc49d8623038651641a0891b0c020b042f488bb062242820e1c05900ca23e4038831511c105fe02c806511f201c4470831500b2019447c86e300e24b4c470411580b2019447c807111c20bd42828611127602d637192ba80cb016402f886d00e2238405a8309069e01949a6892c80cb1afc2b78065109102d6a6e88ba80cb1a3c18f934728f60b1c4428cc080bf016403280b500be130cacd80710a0a205c40a882b022a48a44144115a70e1fcc3e78611150a207c28494eb0a5e204c205933e816b017c05a914d103502d602c8065904e017e02f920710d1017e0388059240e238202cc31700ca0164903807111d50166282805f062e019405a84fb00e205fc02c81150c22239c3db88cd245e1e848bd921d270e229208ac40f09f60edc23b81150dba0c1c452959b098e484446640598a0a01c420788cb00b21afc36f40598a3a11642a5860b0c22239c18e86e3017e4ae4a9e8239094e0b2c02c417f862e481c0324115881e13ec23c84850a4648cc44940b580e2481c4674065862e017c038850500ca04540bf891d119e105c49081c311de02d43d087c116be22ba05ac1e9096a02d20e1c41729ee11b20bfc05f062e0194282811500e215442a5862302fe239c4a181c311fa09748e3884a84bb070c47e840f09f6144c25a80ef239e1e84880917b16be050c18890c90d0a054426a84db25321e4a0e1c40f09f60c24293929b0f4254443e080b10286070c425825d2226221a12ec2bb066a08ec9ea88a083870c7c3479347058e51ec66082b5110d05fe0bf85430aa2180428f86e70bd23d1a0bfc17f2b2a17a403888eb05ea3c6a0bfc3b90a090456431886f0c761412032c31700be01c42828013004a008400d87b704ba0194431885b10c212cc43992e90f421e8c3c0917b22964bf4058811510ae4f5442a86bf0e9504564398115270e217a08ac315068502d647791c710810196282807100be0c5c3db890704ba1e6428982f9068a05fc03288ed11de24044548379096603cc188868525d21e84880879309aa474a032c05f062e1edc48386250a0a144c1a580651242200448888c309f60de425980f3060a148c3d087a30f4a44043a68781229646943d791d3016a02cc26a84db02521e4c34381c3109e0acc158928f022a00b437587310f92163430b827f0b9a09a436941c3922212cc49084fb0a461e843c0834f26aa4d045e1805d1f89019602f83170f6e241c312850500ca070c48188ab09f653520e1c3090f6e241c8c487a122f61f0445788371612132c8c487a10f024404259850506f2144c1a784590a96053426a93550f2622cc33f8357072a32044f08bc280cb0c243098615069612d407790d52676530438981e9115e1ff445587f50f421e8c3d283b709f60de49da951106361df43bb8681016a04a41c8806900c905fe3db8625038612d4077817f05020fbc0f487a107da5442032c5a700ca0e3c1ac94b487df248448892e906f21e8488087810f5e0fb60589112850303bc14089211222222c27d80690576431a140c0ef096a0d2c30a861306124cec0f4851129821c4c3d087a30f4a1fd4a88831b0efa1ddc9da80b1016a02cc1f783ed09a204a43408281110221fc3fd85a7072201943798359071d0a0615d8115066a01a411d93d5112d05fe07784b50212004c2a1801b11da23bc1bc84fb25d21e843d291010f021ddc3d780b122264f5443e809502fe01a48e890c7037e06e468d41c38f6e004c2a181c311da23bc41e84b3268e03ec16392e905b21e9443e877706ee3134140805d0b4647420e1c7b70026150c00d87f9107e213c8c483090f4253bc18f80b122264f544188095106605fc11d8b9f2056409c32981c28ff31edc9a382c70ffe248448891890f421e0497e80b122261fe444547ff861203ec265868f06a2))) (q (q (ReplayFast.packedGroup 6 0x404412f8f6c8ffb09b41318f5e8ff7372c1318dd88ff340747b0826720091f26804901504c640c23e2c12d06021ea419847c182060c945a846ff867e3bd2054c0a90dfd1ede2b281bb21891ebe0d786fd80561bf23ccd5851b363b741018ebc8f270a342544771aa1222da3a6cf8904c23dea0c8c19105491c7e25e86ed0cf61ac2389cd650a451c1615e93ec8ddb15d42b991768bb7003c0494587a36604722c1c6630b0254c2298d45f0c0913b608180bf02b9123622e904487eb0fd42c3853325fe4cf4a0086ed247613b21fac8770b0e0fd45a69207152214cc97f8b7112fe12343388b41278a14c415593ae8a63161c2998b8524764ea21fac48d0b0e110c298867107ea4eb42ed82fd0606017c54845318f9a0e1497f84f70a02140c298889b16d61a8c8be43f58b0e14cc246867121c21f748bd870523ae4d6c1fa93a90286487454743f58b060fd2382c2d325fe18141948b71170a17a4a1145db86024eb22c3c9930bb6049416785868dbb14048af45db87e60ca40cd8117091a176c99e87cd0d3e21dc92981428bb70ca40cd8117055e0c1c8f2917e891b1c149dc85db091a264a2edc9d708164ee41f986dd024a1f3497f84310e262dc45c28b7916fe17a428185a906f20edc25783570bb51c4e1f993b90e0a1b74276c30722fe1fdc3b28125055e0cbc9d484ec8e134d5c0854705a3421bb61f989d710ee1f345a081431676260c97f8431166e1c7459c46dd859e48e42c3d247101e204c08d8081166513b60328b7c891b019414143f594fe3dcc4b043e58d860c0c198915d07ea1d8a1d7cb7d16e618445bf4371873e0dc21b0c361036a06cc62d436198960704649419d833a06a46494187806e02748938360828b1b7464581871cf61b746458187007a327c276845b08ae11742708ca9028a329c62f83af195a0f940e78c670b0e118465583e707a22c8c0d4826919323284143825887cb1b7464583af091a126435b43af88b6115ca6f414588ae1b74645913d030e0e7c06a814509da13841f282170bb9061e0a28c9f0dba322c62787091946061c08486ed19520ebc0e0821718be32ac3828ca7059e198a382c3d10a091bb636e8c8b028a1c243768ca2830f1b7464581450e12328c0c386ed8d4a07443768cad226e198c0148c5f03f6085c6538c6719560f441b087710e1e02ba0c3c6dd191605146278c9f1952070462f83af03f6085c655855f0c6a1c14653838b2a360f440c387c50f7e17c42d747058dba322c276845709c2035489e83e5086e10e4633895b01d60a0a1d7cca90dba322c6278497091a177465383af07161c4c30c8cad0e0a319a389cca718be327c27684e119560f9c1068c8e8e0b313c36e8c8b0e12328c2ee8ca70716327c0e0845708c2016c58f8769038a1c12384cc5f0e1232a462786dd191605141548c67021a123424d8121193e115c24b871301aa44f42ee83b1042e10dc21c8cab0c6a256a389cc9f189e1c246548c67021a06f4653850507a232ac137861919591c2662786dd19160aa4633810d091a126c0908c9f037a1c240e48c5f028a1b7464584ed09c244dc3318217194e0f9c65583d114091c2615481450e120984650470988b6117424c849b04b6534412c46ed83a206022e4c5810d6d15c62b8864f0b911b7636e827118cd1b7636e8cac828b13bc27081448dbb1b743768ca28e0b55dc64c46ed8d4632ba375c04500d51b7e2f885ac8dbb09ac633448f891a123a054c70901511b4e8118dcf040e3f4a362d41b26a207fc7f44687a8364062340c2010416368233fc26d2a9d190e258922a8c771ee43dd86f10e12476c00080ac8c3315e4a90461788ae4f5a30ac4af1aa9184ea8887a08b4f143c5aa43c98792380485583cd215d0f261e490b50796383a1e4c3c907a238122d1d39b1ba516366dd858d1ec207fc7aa458d8412080c7e8454b9b1e4102288c30925351416018870489ab084413f44b98972466223bc2092a550f7e27d83de8427084c376446daa3a4e8a22cc5d30c8502de14280b688874da402c4441807a53f21e2c21528b5028e05183c486d7142c1b543ef80b2470a1f6c50b24990ee6a1e895a872b13fc50943918a02498a1adc4b328f10d6625a91cc86970c2464e4345832a0a92128c6c504a10936287850d04990d0e17280e31a890cd6105820d1b1506960d381a51a390c6e13282691f550c5e285944c83733e141068da4835706ac0dc90dd037e06f469641b9835634a47d881c11f7906ae0d581b9034e06a46a841b9835634e40d79016835706940d681ab1a79067e0dc819f2a5206940d68f6883730c5c5ac81b103723eca18bcf4d1e9606fc7a8419f833a068c0cf43158bb21dba17cd0491c910ace2a7853f0cf90a06944895884ff037c891853f001a07e212ecd7d1b0e098c6bd41c39de2070c315862f1e75070e77786271dd905fe132871e822b07e4ac2407188b24d8a02fc0f7256d016602f8071022a216c02c84c30a0a48a443788730c22219435e817f23ea2bd4a15840b10c621544ef87dd0e9505fe08a805f1011045608a817f038624020bfc0590a1205fc08a80590a0a070c12e86e111fa206c2618519050209fc9a390f725fe22a4476835b11dd0a06205852e84ff184435f84c3069e09fc47a936b0ce22bd4a1588ef00c2277c3ee93dc84ff20f43da8af511da) (ReplayFast.packedGroup 6 0xb14aaa42bb8576503a509c45728c245a24f0c40300b127760b4816b046116e621c85b8937b19c49e5499fa2ce180a4c6c4af081a47524c1c513248525fe15a94348b8b13242e2497b8b82022495249778bea4fca150c2e105c60a824abc68d0d1617d24a1c2ab056a2c1a49fc8ab06a649dc02c493b8832273a499d17b23ae22da037c5b3257e01ba497c23b165924b615a8330824703e4039812282530ac409449278d1e51ea490c0cd293d247667a884492371a3c07d82c729320a8248bc5ff26250cb611d832c8a0f141c48ac423241524463a882d6810b02140ed45ab9d8a3bb40d78d0681eb005c07a92208b1316242d5490b855628b2484d14f287d0cb6157832c920f022406b4903860a46da2bac575072e2a82480cbd317e62f4c5ea8bd3082a2f9a344c0c10d11202e2cc859b09521ab415247e18562478494747d98ebe12248f34713a2b22ef2379c6b30d1619f2377d20705051a0e27e86c10e2519d618182f08ce70b1c34795328bf300fc1f345f3926624c401345cd81124dd22e4c5f30bf1134e89a9110885b15dc2e443f3881201621a4d5170fcd04ae166834882530c1c25a83310256441a022c045085a2b44094911714b104a661a83f317ba10b45688139175a0c343428129137a30c2216c3f317ba30d4094932318610fce0228283026a0fcc9808ad087e730d40948c3107e6296486a8b5f17590fce16693788257133ca384045808a301a094c045229a301a02fc0890859011661a804529ba2eb2022c04517ba0c0c405805f14b20a0c56891e30fc230c47b98b23048214cc6194045808a1f846184045a35e2b44184812b14b204a4077804509a20b6615b8af282571f846188c5915a20c241f94129863e04a452c80fb0fc230c462c8ad106124cf479386a305b21bbc785412982520a0c48087d88253134c14140458612245448b83f314b200b607783090d7e544c3398675056e1d6c3ae875f22ba2bcc880935d2296469423c8683025204aca5d94cd022247342e68045005a1bca1f9c31f1e320bdc1f98b6b0c0a30cc2f58f228fc313f43f08ad10612497c2888bdd0d1e0bc41988a5928f61bba3f0c05f17ba1f84141405f864a0c0c4058a5900be0a0a405c28305e230c4361921d15a24704241812d05761d4c86982dd1646182c0f18b65031a08d461980c30c2230b2269c9011016134c618490186060c245ee87e115a1134e28484c321e614bc61982830d7e10c4616861109a62b4418491b48fb31afc8838bad05e230c414184c30a6647d46198431047e30b45b58611243a50ac5688bdd025a434a178c4b5287e1eb43b282f08ddf0ad459144d38dde1fd48b684d318622404a1f8a590966446c61144d389a6296426287d913ad134e9c68c2d0f6a308c1bc86ef0fe61e1435f84b709a6102c8fb49018dde1fd48b694b88ddf1afc9c386db175a0bf4aab44d387e20fdc26980b10dde43b40818bac91fb4b84911428f851e060a47cc6bf22e625dc3f746cb8c221afc28185e9076e277c3bd87dd0d9523d618789228147028c27a48f1a5c24f6c89748ef898a203a386c5530a8a1c32476cfb91c9523ae18382ab1cfe3dfc132904291cf398480e8269200902560088019058a542404a48e180b2146c93648d9897e554a33fc8d9119a082c33f48d984be098c97848cf84e24042466cda31ebe08347bb42c9859248e2465cf4904e238e2461d2ef25d922fe70682691bc9221643c88848c5b00c431640a589c6139405241bd87161eba0dbc8ab046506c60d88f891ede06f469241b1836e354c0d88d40836f06dc92c48bb9fe25064812440186a20d4c200805891670d441a980590866489a458c4911f25185627f8614915f195c455c61f00b2186a454c5132829229645281a9034e33ba452cce3038236ca451cce71b6206bc6ea46d38da6228c45281ff1be522967f788a3841a08046de486990d238f2450d4831de9227e891803d01a5227618c824913b9226e8028f710416411a44bc171047a3d8219ac897066a3af41048d9a912f3ab4a3e8d90912700f4996929f0d6522360ff8e5f1cda098c730488b841a3f3a443c8871ca63fac1348fde910f221c72d82611fcd221e13782631ca1221672c88819c9e08346bb487f9fb6371c1068ffe90fb09bc6f8487990f207fc1038e6890f335e41008d848d8b2144a8e91448d0f1b143434875aa4645da439c68f23920a92437c1fd04123722101c2031edd21b66d581ff1eb521a642082011c891d36825874d1c91171e04685c703c12196361812d061e47e4916486390c62194730826520092196135825f1cbd218e7b08f751c79080e7ee82031bb5218681d820f1bb520fe41f8dd090bf36b47b781ff1eb906e60dc8f6090b708347c248599d4e2164136826f1c91216674382711f11214629f8541237607e2427d2f51fda07fc6f8484b839244da424c25704aa153c00e81f8840b081473448419cb2393c1058e3a907f37e41058da8907b3ea410582091c1d20e60f7821a906f15142ab867c90673c24759826b1c5520c603d811a905f20bc0db81bd1ed120be80b81b31f0511c6261852e86e70dcc238442d899210b240bc2572a7619aca994077859201dc08d4813860e4a42407c0f70239202e199875b0ec620068bd916d25a11ffe15588b08ffb18d40be40a18142432a3fcc7f90ffa)) (q (ReplayFast.packedGroup 6 0x507c3a5867112d6108c1dd83e123420d3c433829e896f1344a4b43f7aabe0fda24bcc8f0fdd0fde24b832909860fdc4eb90d714a6550494a8327096e4bfc3da84310df228dc907891c946f28dc95a8a850fce2ed45d18a4f8f222d9251bcbab008a1dd44ccd10507211be637c806517ca2a1402246f997122a145c544b787ee435c2618a5313ae102c24b84b70df1247648e80650ffe0b3c53c46f9850601944b144b78a121be421489af096e483c48ac2831332266c3eac6770bd21dfa37cc4b7241e26743ba87ef1ac20a0a25bc28300ca26521fbc49709861afc37c87b523ea2bd4218840b11a20c0c3ea88d70ade0adc1fb92b5150a1f743f387e9158a2b648bd87790eca12dc08586db065e1214317838f06aa4d2a1fbcacf07ee2b0a46bc9f5150a27ca3eac303272604b43ea92b50fba44048bd810b09124a723eaca57149e0fde308877506f21fcc3c287d507ed234646a88d115562a1455448d5946e2a1451a44838906452c95a895291a7478c4b793ab049225544a582c5031a1dd434782a30fea03b4699910c91a31afc184951305b21d6c3ae84d129ee452c36788d311a200b237cc6bf0a12235c37c830311aa25142b782b706621d748a592b512d60a0c48a94252341235e37c830311aa251415b83310eb645ec491896c91ab53749c9848323c6452c9d58391050635f44a546f9929a259435f856f06121be416c88d511ae2f5a647d14b18a1125e370849721ae050c52988ef11cb01944724a53a4aa4ee2472cbef241e2b8a24bc6e10986125c8fa8af508621fb43da86bf065230c447188e50ade4e4c5718acb15aa2b741bc83b728da1e0c8a5946b285d239635f851513f2294c52e8a63025a0de42818795876e1206a3680d30f061e2405887950e461202471ca3d1562238c4728c8f17c1125e3708d6529ba125a6b2c6e11aca35ac4b94d7d858a35ee0c691a10d3e077a6b5d39312b535961948c31147a2ac447188e51917322c26882d897af1344645453183f60bea24bd1af02850a7e1dd920b07c21ca45eb85310af60a7c2e9849723f5358e38b81429ac3452c1c846f986121afc16c951309a234ec3ae45878df2161a6afc503008935562848525092a14ba69dd14b1a7500be04e802e9aa710744dc4d4d809e132c83847cb8f9610642078bfa9a73038412a4d2d807a0dda4f0c4bd0cf21ac207ec0fd2a910d461a8835313c134a600782549a4f170c69340938b86170404947cb97fe103460847b787161eda357c04d0f951a7601e93da873b1a74357957f073a21a2692c0472099348628794289a3b132c1684d1b8b1615942d692cb2611346622b94e699eb27240224cef8b1616b2671c67918ad33062a485971a4132be2a48d20995b03bc8dc4cabaa0a2ae2080c51d020132a62aa9530815f0b1490c40ab820a0a8a001c0ab000602ba653c68f05a1328e60c9275149523c625e850d11e121a604980970996460a375c38b0dd51bee2e782070df502b604e8869015932862e780a9a50a001204dc02b013602a483947b7a43607aa017c02f263a1eda375c0310ac61bac95f9314839b013c0e64c9f8b1616bc3ac80049933026c64c43cb806e0f2c92d80ae993b00dc893834c939b07ec9f149c5938a10744e64c99870e0f2c2b1930a93a707ec30249c593a6107c4e2490b856e242a3f5c4b10fd5324e9068ae0991f140c645c02d19da46fca894c8788362742640cad715ca0d5c5664c7b825a137263bd2b524f6458a633c30312c9317e4b389c318b70c3c4d34c518a065332627cb59129d31362f48ab6989717a46034c35a6522b5a619c309263d30c66198c312b2e3082603cc07181a0c045f14c33957e2bac1818ab098630c241878bce980f0c241878bc6930b04b4a104869a28217420c4c6350abe0622420cc07170217a45b64609930a0f6430447298a821ca2102cedf1de607fc6ce41fd90d221040fe8204985b4c9c55b48a98d8622a43f788f48d231a441514c2384123aca603c5eb0bde30da5f4c45703f6152c19a82e917bb51844cf4bd58d7e15ba5e9c20d1b252eb66c4820d1cdd216e104885a974f560408d4b9f8a8255ca5c8d10522fd1a4e25f85dd2a46562a1a2c69306892df62f585ef14b92de62f585ef18152dae8ac8bf4867b3c2478c833d1e412d9633b861496b325e403489b696ab526c5e44b518776556a5a1c6e3243d1b2e20886ca9673188c1ff8230964719dc60c4afd8bd2290a0c8c69303212bbe08293d29507404c1328f6e930702245f44681841a1a0236cc3510db11ede01787b689db0c942764315842a0c5223bc56508ed0eae36183aa88d3066c7e0409f8b0211a2024c09f0091120e18784828d23146487889af03050f0634983c08c3722aca428a8287670ecc30d9444894728fc18089fa8783128c34883c082df17744c2400782de001a1b9c37313052bb68ee80b895a310fc8994a59a5c2086a49fcd630b0f0edc52c40b981ee02e42c346d98a86155449f43f386a20d4c1f945e586c60f8a1b9c47f0db10946a5f837283e71a3c55084bd04a21adc2db86490c9a0ecc2ad81f30bca138c8cd4aa1897a19eca784a83915645c216cc0ef05b1296620690fa8a1753740a143bd8a160ef448b952286fb115c91b436b89862bf421a836308d619e434f837d08ae0dac285829f87660a7a50ac68f097a) (ReplayFast.packedGroup 6 0x7ec370914d0a1211c40d286ab0d46130c1fb87d708622bd402b93f70bce085410b91a101a600bc14a94630a5100be1a58327059e076c5c4822d087a35746fd909d1f2e00bc7f94057a29a130c1fb849b05ee1f5c57a850908e210c40d286ab0d36015c1688a53052a0d2c19380d3016204fc08e812701da23b462681530e461fdc45485e9181922a68ad8b99172e2e1c4548b9a91db356c84d81c12051225e10d82210a51015e26184430a12146497180d3112e05d409f8b3309de015a44bd2e504351f5e4b389c3134e483c4cb4691948a18260348bfa81471e6464180a28b0f2e2c4e144a78f6a10c41c1449ba29a455221ec611180a2ae40eb8b988377341c77681bb1d590c3653b931b16190a5653b8b03161a483c58e41d78a0623e20d2c1a5061a45341fb915705ee130c91881aba35e1fb44e1894f134e1d3c4cb41a5a29a1b840d284c307ee0bdc186813503ae0bdc17081aa83af142423885190c0a2f7421e8bc3138506ae3438060834b45341fb81a517a20fdc8a6850908e2270c3da8431087a161a0d2d56d229a1b841fb830d064e142423882fb0d1e435ca0b849b042e129c9f393f7034a43fc742939505464cdc115819301a643ac5d5894f12f20da45ac89b70ae216a46a841a588160bf407682950536075c0d287b50862034c2b880b103562c3453b83ab162906960eb897910c6069447644a78c1210f45d5449ba29a0fdc098813309de1a3c86b84c30a32126c25484a70f6a10c40698183017a0a8caa38382894f13bc5d5894f23424fc41a185e90d2226e224dc40b05fa03b424d8431087a034c0588f130bd2313460283ab178d126e5d5881b1032253c08293f1062e17a44dc430da29a14241fb86e10a32225c0978d550a4a14ac24d84a7061a0bdc4cf82f70fae0182186c897025e46348a683f7061a4b645c4430d825e555c8c68f0b061a2cbc96c8bcb17af1d3c5cd430d94660c34512434b86964c5c5d04b8b8d7e2eaa4cfd5931e56267a44bcb8b229a14241fb86e10a3204d417b806109862f5c0b78be50bd62f744e1889720ed2f7622b8bdc97cb0bdc0b78457026a142428c9453283a028c2c6489792ce225c1888be392f252244cb4bd785ee01845eb8c1b29ae1f9c3c89215023629325ebc4c305ee01845e18af50c0a2de47894bc38d7e046c5d5c2830ade253a5c5cb8b229a0fdc5d58bd113862ed63da9453283a161e6018c0d01a6305495a80b10b0d2eae5d58f0a875704b41d5815297572e8ca29941d17532ea455b86cb15712ea660386cb2a092e8e62d8966971745341fb811b17121e0c7854b8998362cbc5264783952a1e0c597d4170add1e0e55d830f17950d2e1a587829547293454aca33061e27c2527cd8104ca3782403c26520b91f5e2f58f128f074c6454a47218bd608fca3f872109a250223bec04518ee2b945428ad88ef70c246334761a56a01121fbc50908de0fda389c677242a185452a44dd8efa452c3eb43f7900e0fdc1948783098a275c86b8a5308161c4c3da92ff08621d8417b9541252a0c9c26e8ad715be2b3464085e90ef5137626e84550a0219dc52793a50fce1e4430a8c2718f62f62527cbb329d22f8a26ecbf1008a2ef461e812d0a06092c65d84dc8ec34bfc5278a9115ae2b94566876129ad293e97f90d7149e0fd433b94d70fce1e4454382ab176618545d44a4f808a30a45de94f516fe30f4155823f065e1d6c3c08bc28e271e0c1948a5321ae131440383f7149e0bdcaa09295064e1c4c5598aa315ca1ffc12586770d46414a389c7130a022cba527d0d7050619dc5278a8707e92d9633b93ae95132a242818713165f19dc4d294e913691c4e3898bf095132f8c8ac8bb2949f0aac4d24783949e1ed440383f70a12130c2388af508621e0c52f8a5514ca0de41db956f147e1e2495a40a385d6028a3c1c50908e210c42618af50f6a201c1fb956f10ce1e0c5598acd15be4ad41bc83b70f132a243ee47838bd2140c9c980ef17b22fac1bc83b728da034c3c187890162452c391952702951dee1db83790a060f4c3bd8a898f0251b2543d427237e507a52bd2150505293e40383f712ba293c17b8a36949f0adc4c98975284e03bc3ae888f22960a0ca35941e946f25d49c989b4923b142423882f713260adc11f85eb284e3bbc3ae83d90b6a452c90a941f0ce244ec14148ef8ce25362433cad727262f8a406c99305ee181411f85eb1ddd201e1fb86e1100e20344778aea901b203461d92ff13cd203686b814301e60c141559159281a2fdc17b83f4900f20343f68806901b20341fb86e1102329c45758b8527260bdc5fb480d865207ec17d8807240e201c28488670dc220440a182ab07ee2032408c8070a122044433c43d08e1204640387b503f60fdc3708605187617bc5388c2b056e3c4c68982c500d22cba406ca7118762bac078942c900f0fdc37089e687ef55bc1fb4761949e1f9a31eca87150a2a221b5d16f0d7e53744a5856f053f4b64141411185ee04d435f8519101a2514404880712c215bc15b823f0bd60a7c4b68283066e2a14308875b0eba1d7c3b0896b22f6452c8d287cf06d61b5ca0f933f0c7a25a42448479071a0442406c309096e2524408880d191512de18486bf28fe1d6c3ae910122f6452c25b87088df317a4628429f85ee04d428485190ade0adc19b875d2296))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e428484710862120c35f802f0a321ed422184c3027e049c2df877d00ba23b446a877505ba078c34784ef0fa2034417d8095051e43ac01e821b27ee1e2425387928eeb1d4c3a887ef0fba1dd41c88a608f130854118477d8d7e1454471939314ba29a45318503076e55822dfc6e12abe55bc2b880790a1211c4218802f0f6a12e42df88d717aa1df446845bf8f1227e22b8cb5b00f112de2f585ef15a9120e1848303186230d45428aaa87f7127427987df0022169a1fbc9d701a2261a1e1c6c305b904460f783c280f30444aaf86e12ade00bc3728509098a01e42148877135e12e41c083fb023e013491f832705f604fc098825513ae0dc42058483010215c425b83f68ae314240b38e7b02ee2ccc65486b687ef095410d92970a8615541fb44b7a7ce0854a6786b70b7e326c9f74483a4a200f44758914889b4f9c9fb94cf0ae21ada1fdc02f0a32142408884c52abe1b9403c956f10ee0c9c09f84ef0d360b3c4eb811909520fec1fe8d4d04710fde33e85a487db083c7b24079aade04444eb802f0dc20fb4226839f26aa0e6c1d3807901060164372955f098a146443b9295064e0fdc91f86b7106e2cca1fbc1190d361a8c2548cd1091a31a41348cbc87db1b84aaf81112ade0df21c0c8e502850df6372836b85f6013e8788059098a1424372802f0a3221dc09f832709de04cc0988d592716013c9dc87d307da1a54434404f8a1204fc27990f100b200bc9c5836b07ce00fc1ba8b330a7a14fc027862304710dae10a85f7053b315411b41e781f60b0c08f41dd81ee1174254869b1acd0446370955f0222142401781e7129a0c0c4a291e326b625bc907875b04920cc4154895b2756120c469894b0cc20e04aa6842303b9079eaaf81110d7e00bc02e836b03cd07761dd81dc83cf1afc284802f00ba079c18483f683cf1afc88384c300ba14645498bd507ee1a3c55682fd06fa01443e9818d058a024414e90870cd2079a1b5c30307ed0446017805d05ee0dac37086bf096e1f6417b8111151d12de370802f00ba219447a84b712b523d618488ed8d7e0fda432c6e106d604444b947d986120fdc0888a1e87ef0adc1fb478997aa2b8a028c04d00a243d2348c6bd05e50fde8ef83f689031b8452543f786621f648ae41dda42e0f820d5c24912dd05be99a8798805f07743da914d07ee1b840b78c010a1200bc1548c21098611c457a84311816304c28183b706f206ac8d086710f1233b20d5cc1909022f5455f8691149505be47681dd0f6a0fdc8a686e10a1211c42058431005e0aa408d877f072a23d42f4850302de0bdca0b86d10fba21940d585030bd2505c36887dd22022ed43658ba9157203bc096929c82df142428c806105f618140b78135014523d647681dd0f6a0fdc8a6850908e2102c218802f0552046c3bf839511ea0ae46bd8b12872b264426685e901d60e52266cc1b0d7e13321cac39517aa300a4c8cc0d17aa011244bc89718350e562818465072a1e3426b87e30da122a64548c028eff29345218a450d961dfa476cb5b03b921965e88bc716aa277c5e444cd983601142668c0e8eff29345218a41148e1c74522452b8dc245344e041dd805e0aa44328691229a0fdc37081dd14960ab46b141dd8dc2453428488ed08e214ac432812f05ee146401782a90d2207741fb877f1372161c2f48a1327e123d61568b968eff28cc5268a43256a1f748bd87170efd21960ee914d005e0fdc37088ed05ee23d46058abf179e140c610848114a6292c9ad88650fba098c67648f591da0bdc0ee914d005e0fdc4b389c31372269c3eb8c5f282e4ad409690d70fba253c880875122f603bc15c815305ba1b6c4bc80b103c6182c21748f1978e483c5cb48eda29a00bc15483f70236253c2c3816f055a0ae45f148a991f22e5244bc0451736140c47c8aba899b18444c886f883bb453401783f70dc207744e082f7098626bc2848471081643c415484cd0d2246bc4219417112e28cc5208a45144a0de430886851046136491244cd85ee259c4d389c3136e317c4dd9417025a23d41bc86110fde1fcc3a9914b0f0a0b6c1f88263099a33b20eed14d07ee1b840ee89c0912f0ab44cb48438f0629320eed14d0dc20fdc01782fb026a018428484c3135e0aa428c811b129e161c2f589c31376115c0b78bdd055a0ae4308899712f23d0c36385bb03b91e0e1568ba08eff28cc8eb8a248d231314918402faabe00ba240cc19164614045ea8ced14961f7486b917b22b6050a017c3f7229a1b8401784c30a121a443da8af523ea3004605843118260de48a883b70a06308435f8abf0a2a2f3c618812d09011a461fb914d0dc200bc4e0460982de2fa224dcbd5183100beaaf802e8757087c110815886c331f478282711d5d0a5633b877e834b259c02bc9c3132e0a0c8ad8501108500be8a681a5005e0b14163849b05ee1424238840b0d561a8c34d84c307ee146402b87b50862034c05882950756085c8d0852917120a2c147878306c232d21d5c40b058e0b1421880d301620a542618af50f6a1aac284889711e22e243c183ab189a2bf4077813f024e054c21e862b0c4e18443048d3c887b1c8c3fb91fc8757102c21880b1052a1ed4476822f1dde0eac31786110d2235b21d5cd6f038242ea14aca77161a2c741868a01162a03bc1d54057a342161a017c49b05ee) (ReplayFast.packedGroup 6 0x132c3478ced066219c415a86730d6e4cbc0924313858e0c4c1d1cb7f26462d1a1ccc399074612a20d6c1ad19dd1c769998c9681eb03d4714460f8c1e3b8238ac4bf286d1bfe19f86ff1a2e07047a047139dca070468547058ca20372379c2071fb91bae2ee887486930d24a5344c186c61302374c34f232a0162372c9c51396321c4f145bb8b76534a370c615174910862108b5082234f4c07f83690dc24f3c08846e186d22bba36ccc4125522fca35ad25f13f1190e33b80eb0c851a36141839113611a2628b89852661186e12b953b0cd61ad2304c6f30d711796257867b12ed0e9e1d387dc886f10dc2f245db89f613e402245c7a5522ee22dfc74f188d16e66948d568377066c77a8ed31142069c34e8d16836706ec0d98d0103823aea1acd1a706b106ce0dd81b5036634422d3cf351d9606a47754587896a03bc37492d48a9b35142a681208ae33abc1308eb08ab312d40e1454d802e176a0aac69d023503d61368e1e817303d405c4137807a514207ac0f70a3a04dc8ee815504ae03042a4866b01e9151e3bd8ba28347068c68d40ad83fe02b2295c1fb28d114460178f1a89df0b3c2e344cd83821baa262c4c91305130626385b889731a2c4f044af8d16338a253c5590db10ef62a383bc8937277430d448b8d1a202a1aed24506b903d622e80f489070c6438244818c3255e2226c02f1e31111e45288a2886b4a8443643fb819a01645a743f7883226da1f6c41318090a56184829487a7491421f835c874f45ec59f439588664f7a1c9c20d07d90e0641e88611f51080e101886f10bd0dae117865886971f7440087e6852b1d6c288910122f613442679358851f462c5f741dd9cd240b42309038838713f448441a596ce129434440c783fe4002051c9f915624aa45714095825a446203cc50306ae12bc33b91f108c5015e71c957d1e910146338910a805f00bc8d4404fa52a0d2a017c519005e1b94284807900a2013c02b87b5012a275c043807b07ee102c2238431273e028c06381c30702133422a81a5181a305463d8bd0834b21dc0d241c3956e2b0455a8ab90e3a2aea063c395018d028e09a82f700c21814ac08b79014502563da8509090211c4218877e80af013c1479401051e275c205804f00f21b9402b86e1012a0e4c43b834b03ba06960d2838106d6070c2f48897052a22a21b5cab515761f5455f40958dc2015c14789d7098a013c03c85090dca00bc28c808308520e9c1cd809510ee1f5a0eecc1b17422b045e88381298d070e5e7920f0285069660688f1156d025602c8987235607741178b4f0a8a154c47d86010385015e147804f00f21b9417b80610dc22de48c288770349013e5ad86e10dca02540a4804f051e275c9018423026a0daa027c6e500ae0bec3708095051e275c2118149009d015e37280790dc2025414789d7086a108c1ca82f700c221dc2f58056872b30846008c19182612bc22a8379091621dc0a1428f8dca014403c894e812b1b9403c8051012a275c21186e1051e0becaaf804e851f1b9403c8051012a31644b340c788de2afa04ad55f13e1014602887b5005e025425c80510dca142437084710862102c04a87b500f20e541e9409596b6014604a828f021201e428486e5005e130c06384570fa60fec40c881b1372270c28185e911f21b2c4cb805113750fee03c852a812b01e428486e508de259a028c68f00a202448ff809502090f4e24d8c20870314046af428f8212142401784c3018e1f4c25d809100a21a548d040c7821201e43728586812b031c39740798a1200bc03c86e1012a130c221847115ea102c14783810f6a01ec9cf84c1123e243c3ea89308703110c4a084c0851f00bc03c86e1012a0a3c2618af50a1211c420584310f6a29c452f8a650bd20edcaa98a5f0a06423453583d30f361c4a147c0950f6a01e428486e5005e0a3caaf84c315ea554c02e838122a60bdc4338c770e2a2fc21c0c71515c90df624e83fb09e6002c2d3428f82121b8403c8509005e017428c84c32abe2bac4088715272607ec622860917ed02561c0955f051e025403c802f089a09044ba8c3313020234040837d273e21dc544444d8702557c147809500f20df44ba89b51866275409686c1256a1f743f487510eca0b6c197824904960ad44d289810d1e52aa1bec6e1051e557c04a84c5135e0df21c9d4e5130d0e06370807913cd0a3e04a813524060bdc370807913ce264c1418677150e0ad41558981124e269204ac0792abe025451b895c812b01e437082f713ce203403c86e113ce24744ae407980f21ed404a92ff005e01ec9cf89d70862102c04386e10886557c372805d2ade120c1478381150a1be43ee87e722f61de43c8810b08f212142268c2507262c92226c9d708621ed433b8615120a13021c0c7b525fe01ec9cf804500ca130443b88ac851f1ed497f939f10ee0e0204ad56f0ae21b84aaf80790a121b94017805d08e210c42418095051e113447688d1225a289c5428a28889b050c90788e2851f0a3c46b88d10e9e2a645428a9a851f050c4fc874f156102562b88079005e1ed425c85bf0dca1b8434786bf2abe55bc2b880790a1211c42188483005e034426182fb08861ed402e8519027e049c277813302621f443be88ed11aa1dd416e81e3012a1534875807d007a113410d40958dca557c370956f0ae2)) (q (ReplayFast.packedGroup 6 0x4a4a010c827105220741ad87a30b6a452c010936f0bce295c012c34f2ad644ea010c827105220741ad87a3229616d41a7881f00420a0c89d86712749008607584648037131c40e8829104e0d6c3d185b5097a295a009d3cd0026009401085430036030419e933505ea451419b433da79a01840098543228a1e62060d3cd0aa2150c30380c10c0505be2a1833d279a004c8a2834f26aa0b342aa867d02de47249a2416fa79a01840098551004a00842a1801b0dc6180c19b82f502dd0e8e017813c867b016428d87a6866f369c030430b89961c9468f421d8da6087403042fb864e1b9c0278f2882573d7c7b682691c79049633b83de81830164212861f0801018609e82fb00c20bd419b8125059a0cf4060812b0a1a4ee43498bb12a763c5c19d8b5d169a2d041858a9081830bec030813d05ea049406084ad0cee4f2c5a6433d90ee0cda17dc0c107ea04ac86687a30b6a19dc2eb8355229604f4366832905f604d41d18337067a127443b8b370c2a513c4bd8b34874703041d184ad02560fd61949248875f0c1493c43a381824a1c1558337024a50fc3d6876506620bf48d58a90868b0bfc12583310eb61d8c3a8916d074647ba19bc337024a288406084b5287e1e8c2da9215025612f406084b5287e1e8c2da92150256452c27e81252ace2d3219bc337068a030425a943f0f4616d4092921502564b645484345824a288219bc125066e14340958a21027a0bd46568060866f0cdc0928a21027a03bc17a8061237210c219bc1350ce20d1447083370ce204f417a80c109fa0184092851f14421b9c25a949125aa03bc0e18b410f4246e426d933b220204ac17e814b0cf619e4058849a868b049406086bd038612d451043378ce204f417a80c109fa018409a812511c2288425a949125aa03bc15b81c316821e843d691b90b0e136c99d868f22021d94095805d05fa052c19b871f097a19e437580b109362e141a293a8871f13f4aae4345858a522219ec125132504ee0789272824b0ebc095850d097a0494338919a824b0d1409283af02561434060838f067a0afc27e813a867b0e3c1fa8345024a130c15482cd141e0c4419e44c3875e04ac28684bd0dd620ca1fac345024a030417a933909410e3e06084b50d7e070a1a2c1250182018414a951306890d2e14a83090661049626789610182130c092834580c2133c1a589eb07ea0d1453f4125899e0d2c4298855075e04ac1c789eb27723d3c164807b028e20c409286a50dfd0e3e267834b075e04ac28692b11502030425a84bd137a466a1a5c0c109860d2c1d7812b018213f492f8a1110ee480c0938b3086970ebc095850d01824ac4030830909fa0d2c25e838f233514be25e86ea899f0ebc96c812a898712d427e943f0f46452c1c783af08632bdc09543f5875e04ac9aa80fb069e0fd44298f6312c10fd61d7812b0a1a45bc17d8140868b0ebc09593870fde452c1a292d913d50d1606084fd075e04ac1c793b885df0c7c1a282ee875f3a2c0604363895a13e48f787a5234a1faa09dd2b124c103060608b4502760d8c18480c10d7e00bc26192290a5e2d6c8fa87cd0c0a102c21883f5075e133c5b78b770a060edcab78b4b18f21a22267c7cd099e14445b444cf86121afc26743af943e28641d78a168a2317a4288452f8a5e03041fa89488a5f0d8c060813b06121afca89856f05b21d7409584d11a75133e30883790db6434c3f984d90f0a0fc21b1c0c1027614242678363098614bc4b08b5b086218f2267d55f0181121696183fb02b10d8e28490f3151d04ee060813b07ea288209dc0c10a1200bc09d8b4d13262d6c2998b71170a31dc0a08a90827755bc060cb83018228742428b3d02762a341b180610e9e2d2417a945916da140c47c80b510811216060813b151a12145c1413b8182287409d916f02722d2495482fb028e04aa09dc0c1143a2cf496c812b17061d3c0328b4902760182060c98f099e04bc967911b130e03dc9018b6d16c602c4060812b16ea263402e84cb0239133e2678877167a04f409a82f52406018409580651705133e2678a8c8c8726648eb4629825a1e3a267cb4910ee2cf49078b8282770bd409d850d0a1e1afc09586430caa21021b1c32902922e0c030836329ba2cf21b1c6bf151a28742b78363025512161b1812b17aa28721b1c4bd143a03bc1b1806106120adc579833109a21d748a59197071f19c46764363943a2d7c5a4830f0d7e0b04916896f26b646f439182490ee61f7423c84850fee1b6c57b867119da1b342818b6d122612f428686eb06aa1d343718b8106c618a4313838f16c50ebe36586110f6604aa1d6c4fd0f890e8e26884cf05b50c4e90483ac82bf0da40af87bc82570a0c189812b16f614241d18a8b21e611c43e68b7f06121afc5ad8431008a2dcc1d7878724690e8e095955f16f50c4e0958b4516f504ae189812b0dde2a2a189cb470626286c5bf83a30cea01821d1cb7f0626286c0958a8b02721d3c59d4313850604ac54589870162446c96780c116c201142ed893f16e504ae5bf8313167604ac9078b4682572dfc1898b3b21aa286c1d1806109fa0bd409a88f9025646b4022412b85ea04ac4e443a396fe0c4ca6e8b3a86270e8c1898b5f00c10c4e1898a1b096a50fc3d687652a262dfa189cb7f0a3e13f41898061052a0c241a58061058e) (ReplayFast.packedGroup 6 0x4f3403082d505ea0d4c1f9824b075a1bdc03b811527fa0d1c17e81f703c60b5c18e8755134612da0fbd3cd00c21a1c2538201040e1fea03bc2d5279a0184ac2801306760cfc17a811505aa0eb400c93cd00c209fc3628661277a13ac29f81f7228a003c03b835a89d704541d693bd279a0bd413f833f0d8a0cec33082d500c213ac1adc35b16f913ae1d693cd05ea07e400691450aee018416a827f067e1b1419d866107e604542ee802f059252cc37284530f9208346fb8deb04ee3782267cbd31dc9130e1348f1488c3130c43f810f08c22202261c201040e168a24dc49b094e098444044a7911636e224dc8790402081c1308dca822b0eb416a82f5279a4a7c2ee8581001a0452240cbad021a120208ad3cd00c211ec08a448199e608346a042d5a7fa3d1c17a93cd075a17749fe8061067e12042c0929f05aa003423d81f908871a1c2328261088511ee2a7934d0cf910f621e847b208e09a48444481867e4ff478993fd27f209bc71a447b887a09bc130906a88cb40346f281ff1fc910c62188ea4888721e472c443d9d4639e41318e8286b74f3403083f306b60ab412e820d1cc110d62bb91451d4a5474218c26120d910967ca883f0803082481443f5919a40341048de487e717ac0a1434f998a09ac6364219a5824e5a107c219041e40e4104821884a7137c275813e81c74f3442482c100c206e40718d45069d038e9e68851109201840718253240619f41a7d2f104de0d3c71e43ada7fa01c21c7d3cd0f3201821add3cd00c22df40758cf486a717bc2f58be0869f4f3403083379c8a08349cb42199c1a082c6ec41fd8ff219fc44d885b1bde099c6d2416da5ee40120b4c4810edd04ee7d6820d1b5d043e7eb8dc0818310d49568f6c803304ec00c81fd10ba043c060883b096a13f4a1f81690f4603ac8a588f3097a532c8cb4169896a50fc3d087a522f646940b49271114d05a60b4816d0d1e040c47f82a328de0aa417e8b09022507f600c813b018220ec08781fd01de223c47984bd232e13f496a87a3229619c4a5388fe83fb12d40b3816d05520ab42d288a70ce214e417e933b03850306060813b0032132ca87810f03fa086446341fd83fa13f43148d6710b907f633881fc843304d4060855702ce15140b685a5240619f20fec677277223ca060c13b021e0064a87816902ce0b3c43d81fd10ba228427e816702da1a8c19b88ff241e23e446385e705ee030403041fd82760064a87810f25b246ac47982fd0cee23fc011cb91294d007e1548c568033043c0118011003e006410c834f05fa0d4ca6e835b03fa215c8d5883483fb54240fe882c86b71afc27e816b02ce12d48f781c30f4619c48a594cd0bce030410dc21b00c10d4e27e8871025e46ac42684b523de1e8c2da9215126205bc0b5816d2796070c34888e8869f043c0b3816d06a611e41a784ad06b624c21a7c6bf09420d3c8ae435b84324b64438435389fa059c0b4816d23de1eb43b2833105520ad42d2874d0ce21a7c25081d911110cf625a82b71ead0866087816702da0cf41a9816702da08640b5816d05fa0c2449888e90f5604d4348435382da059c087833d02d60d4c17e8309060a23a4460813505e61af425e9509232e2134338855886a705b40b3810f0433086414a916506620d3e33882a90b4908661a782b7055608644264351a7720a0a11fc4fd0e4208fc23d852c869f13f40118011003e0064198918b0eba1d8c3d485f32296530426d86cf2776213219ec3ad05520e3c33885a486373b0478382671e910866a8488c083fb040c347946e82df19c457b410f827607f449e816f055205ac0b382190636018417b821b11ba179c19e8883021e17f448c8c510fba0b14499410f927a2374412810f058a22dc193874f1776211a19ec93d11ee0c0c2f3816702da0cf448c85fd0dce24dc1208f6f2026099c9d7433d98a21f748bd91d7116e1dc44238717272621aa18dc16b02ce152a17cc31b05f103060b5816702da030219bce8d0d463be20b7c16f03fb00bc10c416f827623dc0b3833700c205bc0fe82b502e208ec7b043378276059c0b6874d02d6059c0b481fd0dce067c326821a843305ac0b38219254601820fec16702d2220c19b86e6827704ec0fe833b279a05ac0b4833d0e1a08ca19ed3cd00c205ac0b38798821f05ac0b4810e866f170c0ec41fda79a01840b7c16b02ce080a09dd3cd00c2154c0b581670a8a243430186e3279a01840b581671175043e9c580c3046101663af91a50eb645ec88091eb15fe473202bc75b0ec644048b688bd02a10096009807313fa04fa00dc2f700c1004e00d80130dd20164012834f0aa215542a186010dce4d3433e8f471b3e3ccc02b80e987a20112060c1fd1ce209a49794071a79a0cd403040598886006a012c8b30037009400d805900e2209a012c01b004a004c415881b0182129c40440c1896a0c24a60933b0fea1b6c305840107e6102c058861303d101c628480e88037006c012c16f1009006e00d850900b2146c012812f131601c2012c013103620ac4048059003620a418480ef004a108c40f85510a861804288402586a21004058860b087a0542010c0eb021d006e00d8829104e12d401080c1103e04ec97382830f46452c2f48024827712d4009881b219a1e948d287eb02762024acd8814818301641a783530a1e))) (q (q (ReplayFast.packedGroup 6 0x50c8eb87ef229633b433b920f14d24b644fc4613947a073427e81390d690c6603b83191312050a18cc95b039a18045be8319270227e218cc4fd11f103e6152831914d203e48278ae281f303e428f8c190dce530c339431990ee147c18c8a4b0dce1a3c00f871713f1007e8b28295061219c400f833086332d7c3008319027227e42868a3d061e12f41608605276e02841c9460f979e2fbc1b18a3c8c1b0cc48c582951889181e26583ad0fb62252009c0fb058e004a0fdc1fb0d8910d60fd8434857b07ec5cf4061857a01820b4c1fb02d1044608880608c0b07ec37545a38b460182301c1fb174d18069e680608bff07ec39445fd83f61a4a2fdca5900c107ce0f980608ab7156c03045578aae01822fcc1fb113d17de0fd88508beb20e403045f383f6224a08bc1fb022d09fe0fd827e8a8b151403045e583f644da2f0c60d00c1027e0fd809e8bbf07ec3b7416583f605922eec1fb104116fe0fd85e08acf5104030452fa7a20182295c1fb253d13b60fd8d0e89633a2403043a383f64baa1cbc1fb22410dce2fb8060842f085c030417582ea01821a0c1fb2289085610a80608423084403041f183e201820f7c1ef00c1037e0fd80de863b17f403042f783f6181a0fcc1fb03f10b262ff806082ef05dc03042b18bf60182157c1fb0c050a961d1814683af45ec1b9402d805a33b20e6d14d028f07340a1814705824de40a381cd0286311c160856715ce075c53693cd00c22fcc1878319068201dc050850f0db214bc1c941d781f2051a0e6c9e3028e0b2453693cd039a2104a2c85bf17e507360e68ae703ae30dc623814728b22fcc164874f14d9075e0eb8c46839b4e040a341ab896203ac3f04147988e1b9c790814700c2307449b82f717e61b9c18181ab14da0abc66a8cd323562b9c896814301f6246c34782c7224a143429f9355054a436438a839703990abe4f181ab14da051c03082f7055e21dc19342af83562eec53641ab828e018417b8bf3183a4e4c57392d90db1051e0a381ab055e2b9a0d5c2b1188e307449a8939061206ac53682d90662134426d875d22960b0e01686ce8357307462383090562051c0d5852b058e0b0c18f86e720f10b0e8f18bf28357051c16180fb188e1a3c49381ab266d0ac66238147183a0aa415b82b514da2cac347904f01f651ec99b8ae7035706ac5f942af825e13b44f14147855e2b9c0a382b117e5051e18e82af15ce04bc0a181fb188e46b40a391d7186e31043f784ff22962104a66431d8a620abc57382b186464af44f142af82860abc60e8a6d056203cc6238685274d0abe4f181fb055e224461b42af82860c741578bf32ad23102157c143183a48ec59582af0a560f1c18281fb10822d9218ecc1d060a48ec595832d0eba452c9e340d581f2006426589c101aa14342a187d314a5035607c831d0746307427e8c190cee035443b849d028604d43148bce81ab03e460c8677063a0e8c60e84fd1382302c1ef8c010112435c0a18629179e132c91d9245023a50cc58d86a30d56018430292c716f205c406a8fa6889b140433b83090d7e450a212c31f089903e69a280f9059a046c09e801900ee0284287813f09e617e42534393907e0e4c212431d8bba46ac18e86e72abe17762ee8abf059225ca2eec32907461b9a2eac0f51a8a05fa200c4011bf117262ef838085df0bbc533864314750bbe9f4874f0ade2fb2009c01305dd044600981108b47004c2f2457180262bb205cc01301710f4e00983d286fb004c1be40ab802602aa080c01302010f0600983c083e7004c0f943b380260eca2adc01312ad155e00989168aab004c2e445538026468a2a8c0130f81151600985f480fb004c03e454380263d3a29fc0131ec514e60098b5286bb004c1ae45338026492a082c013020913ae00986d489d3004c8d944a7802643aa1c0c0130ab5009e009802685930b34009811b00e648fc41882c9279a018400c8ba716a604f403b86e32a6607dc18a8380841f083c978449f805e1b9a0f6c1ed00c10b56050802f0dce0b52029c0130a1a115ca3a805321d50f5e7cf8bff1822105460e42d58e9a19e487f934d07ae143400c849f05ee54ec6a2868f01fe1ae416a845914250b560098457122e163c2c884e905a9127e253806089331b9c3a64459999a325c1358c7081eb03d422c826b1d7d116678a82711d6105fe22c817f0ae111667138e2904be387a07ac0f51c6d0ef62bc94fa86b752a44df42059f4609b485c40a1a79a0ef4050918f0bb20cec030854b08b20d6a050c0a1279a0184102854a875b132c35b4205a79a1ca403b850f2af60284030809f02db0814443816d075902869e6872900ee176468785d9279a143c17a93ff0d9243e435b8499093e02821dec013279a1ca403b8061003213ac68794cf097a174c2ea85d9077a080a296ca730c4513ae27588588a23325c6318209197113ae10993cd00c212de3078ef4894f51845ee86030bb21c721f9c8c310c6163412f8261022905b6137826902d90eb6446825c86b7212c1194353867e0b4216ac3c70c2e46b464b8c6319b6085401a8cb1015a32e215ec0132b1a17d20fbd3cd0a96018208ace3b03fe35d203bc07703ee045415e958e822b0bd408a82d5279a0eb42ee93fd00c209fc9de846119e907de16a93cd00c256140fb93cd05ea0eb4165827e83ef) (ReplayFast.packedGroup 6 0x7c096830100ae145c01780db01ba515436092c5175e2e942198503176e0de43ca40db805e051c0a482a9003e0c0402b8877005e0b3c5838241065e1d748a586710032036c1c88baf0a662ee20a4c87700ae00bc150869f0292268491d815503622c1a0a4c2a10ae6132c00c81490546048c2e6807b0a9250c433e42a3805e21dc02b89a0854321dc02b802f1342046c01782a1028e21dc02b8089010e2e944a18b070b52090480b42a182360526194814910ee007c16983270602015c00c802f13420224043807b0a8605545d2923d12862c1c5dc90751efe0d5c0b885e1175d08fe326849e82a34e4c00f414b851608d202cd4d10545007e02c814b003e1a3c07d82c70542006c163868f0996435c2a5803d085a0d020a5c057003e054402c802f00362f04a0986bf00ae0774017814b29da2c1c91d89a083bb00bc338867727722ee20a8c05900ae04d400d801f02a20c244d2920324762ef458590cd230e53b20a8c05900ae04d400d801f047e050c0a889a524062ef40e6918b0bde0aa41e98bb282a3015c14a8e8b22ca53b433893b9050648ec582405980b2015c5c98877003d016602c801f02a253cc31f4151803e21dc194801f00b20d2c15a82a900ae052401782fb16023a2c96286e928722e320a5c75b0eba44048bd914b1a561c2202cc02f003e015c43b8b8e803f015c00f81dd00b2052c0a882b706962ef402c8151056e0d2c0a5801b09fa52e42c387ad00ba1d9415d94271652348c62241518296006c02c8057145629ac184829522ca08fc4bf867101f24ecc504414b80b2015c1b18e8b1462016400d90cd0f5a1d94a768e8b0f46452c1b194d701f228342e1814b27650166017815114ce0c14184805882a3006c16c802f075e19dc28083050612054467643af856e1fac8d2875f06620c2418242d980ae00bc5168cad17710b0e130826b20a253847ca4059805e0adc16c833109a2136c3ae8059229603ac495892905850c160178a6f195a310a0eec01f003612f4a2586d482a3442c3ee87e909124404a71876502a2182ca7680b12226282a016c057005e28b445c88b51216077416c833109a21d748a5802d17810776017941282970b142ee40f3a2ce15ec17b401f829603cc00f830503ba03e451a85e9083a52f43d1914b09ba23bc9d241dd83ba0ca40a483af18620ca462543afa9721e8c8a5816f0d990c1600f80f30652052c3078305056e0d8c1a58bf0860b28d451c85e90399007e0798305003e28e47458a3e803f0c1402b8a23065203cc347814b005e1b9c00f8a3e860b03cc194814b0292077461882b7096a07741a58363065252e43d6876508fa2fc43d1914b097652fc338951503861b3426b85e717b21e843c093832a0a34844da40f3829600bc51d814701de0adc8dc8bed060a0b6419884d109b61d74a05914b0bd203cc3674305865200bca03414b865200bc0a594070609052e1d983290a62052400c83af0612128c94a84b501de0d8ca5c8bf10f4212f4880934d232e19c42bf8679038622ac26d814b016208e411b819503e20e021d7c057065200bc0ee83af14450ece0a48329005e0bf4193830503ba0ebe51f834b22ca3a2c15a8671147228544ff4305805e2fd446d88df191628ea0eec4b501de0adc44c416986a22532079c671297e2f7a06dc2412721015ea6e8057003600bc5b5805700360aac079830519fa524451f805700360aac079830519fa462c5798bf109a20eba02bc1dd086e0ecc09a9203055605a41a580f3060a4a1c198918b096630a439080570112036c306443782d252441558169069603cc1829287231613f4390940d281612cc53580f914be179c21b8a5487670ca429843afa77219c41d741dd876605a40ee890309b6134407982ab075e1eac35a43b3876605a20eec16903ba0ece1559491069625720eec23b02d20aac18292870696462c25989810506273c28685fd09dd05a60b4802f29ba27920b4c1dd02d20ca429882ab01e6006401794dd14de223c621850d097a1814301892f0b86465c9a486790cf622ac375950307661a8c99246eb805e0c1407982ab29ba503461c4603805e537415580f302d229bc4478c43097a0c14a8589030eba134426d914b1a9d07760798305005e1c840a34169865214c41558305005e1bac0328677247624bc59681710c060b840b483a302ca07720b4cf6d0a6204d424e8c8d005e30e40b485ef1ed5180e0178b2d02e20ca429881350c061bbc7cc86a31f351bbe01783a302ca127485185ef1871180e3018f7e8dd70ca4298813524060c140178c4322b61fdc3b2832d24762c9a374c43f28b91b6636c832704711b6611a82e104711b562868605066a152ca3085d905ed1b4e180919283bb561c0ee46cb80320854a4985448d93140467646c588f607e235ec4b52aca070a35ad3bb0505125e24b91d68d27157c2c581af0b5d0abe2be82ae849f093c01346918b021a8c34f81df007a0d022a8c0170aa2095233fc87f2072081c6ec44619f9e11941038dca83bb11840ee46558aa63462321c0bf01b101066898f131b3607440e28f3b00821ebc767463d805e302460b8c1f00f22ffa30bcde91b1209a4708450b8cee303a07cc0f914e10736866867727e903e60e68a4b0a1603e474582a48c2719dc07c43198a1e05020e6c31928b2073427e8a3d0c26)) (q (ReplayFast.packedGroup 6 0x1804039807b003e190c0178ac9081a4f7c06d407b80e600842058215003200bc300807b0f962ffc06184070836035c11a859f028e15141e392570c7a19e489d407b80e60084205802f0c0201ec0a3841127c2304203dc0730816179c017860106f630442818c1f0d7e31443ee801b0c862f3455e812d061e075a039c02108161804321807300f6106420e840f081603bc00f8acb27c22b72077c419083a102c9e193e1180101ee0398419081e102c321801b0bce180403d80ef27be2f2436094ad2a0e1f72077cab906f62ad203dc643003e01ec25a949d0c860b641bd8aa680f7036406e80c3158a02244fa40738816190c00d85e700e60c7403d8aa90d8252b43f3916d297227cc96280d91586030c2098ace80f701cc18e801b0bce180400f8bc70d8213f4a5687e722da4b5452192c5072a0fb45fc40738816190c2f3807301b2006c30080c3020a01ec56a84bb2892028a03dc60101860414017801f023212ec0e68c1880e7102c321801b0c02105c06c80c3020a01cc00f8149179212eca248c0f25522912039c4170816190c00d860102a20b6425d944915b24aa44fa40218042187c300807b01de102c00d81a50776143c1f093df00e652a400f813f025e032e4b4841f12e501ce287801921ca0d9c0658072834b187c24f860b08164be40d28c0b0f8e521a0d2c40b0bce007c0d282fb15ad0696017849f08164b343e386e480f703bc30080210c3e102c01781a500f630e460492cd019a261c35f82812a8a441c5d741a58c02102c010802f0c3e006c24f86210c16179c00c8557053a307c5e69417034a2af4a03920f0db62e743f7914b0d9a0e443388c17097211ac50a873a834b06944df429d88b6143c1dd802f0c3e127c00f829d034a03340978987080629ccaa284910cce467415d82ef13410a7600f860b0bce00bc5578ae927d20c0c36d87ef22961b44366839109a219c45708823095e12e42358a9f058a1cea077c0210c3e102c01780ef028e106c1e386010c3e127c30592f9005e180415087c717fd03be010861f0c16102c2f38601083a006c9f594ad0fba45ec9ef829c8043182c20585e70c02008400d80ef05a60c0420789bb182a505c62886430fba32ac988430185a6102c5e38c0d0d8626e4a5686430fba2adc8bd8c070db50b4e205801f05a6103c17d89d50c862b5a17dc6bf295a1f748bd86db26560c0c32189aa85a70bec6178bdb09fa0b4a17dc01f081613ec0a782d905a71afc16942d99556190c4d6414f93b6190c56f40ef8036008430585e7005e18040a780ef18222f9c61f850327d20b4e1818bbe829f102c017807b0c862742077c02f0036182c2058601076e0a843e58c1f179a26fca0b85030c862af4096940701de02c40a7851307f103be0178abd01ae241c02e808b14920774344933101de0ae423a90da8543006c2f3801f05761afc15042bb805e2ba432189e48543007c0178c510fba45ec36d82fd060626c495e8aae80430c7401786010c16102c2f38021028e006c15d82a1045e036215dd3eb09fa1b443ee917b053b27044d9954b13cd00862e9831d0c4600bc30086e70592085410b829d045e008420580d8804308bc17e859b0b32163c2cb8549003200bc0aa82a3064a261c09783bf05a632bc33e84c70d660ee415482d10662076c3af805d234a0084141429d8ba60c74311802f0c021b9c10a85e7053a0a8415180c50576006c4808601054616642cb801905a632bc0d884ab29390b4e22b84bd062e040215dc5d3063a188c2cc858f0b2e180401786e70816131c1d48cae854700bc0aa801f00ea105c4b642a1863a08542e9829d0c4600bc30086e7017e04142cb84c1098e32ba0eec02f14f6007c58c41b1803600bc300807523560a0c4ac92a9136105564df841713750546a9f8150829300bc08c814902a301ec20880da82934f0c20b8c048233051c9e18c0a820b00bc1eb801f020a051c565841315b90416017810501b610545644105883e105c56240db805e2b6c00f8c1080f700bc569801f181101d60178971003e26fa02bc02f0dce3e3a016c26f110900962678f12803f009400f812d06021b0427e871a804b007c9c9802f004a25640178025003e00b453383910fba009400f802f26b629ba016c01f005e009402b8147005a1a3c096830100ea01ec28d80dd01a6109c05883fd14b6346495a80ed27c901ee017807b00ea12f402b801901ba480c9a584a706d20db4224407ba5b601d625e8457005e015c0a38025065200b4347807b00ea1f4450582410dce32e203dc50d097a1f4c00c8073894e04fa02bc025003e00bc02b80730e2229bc22686d304c225ba039c025003e00bc9c98a6680af054400f802f004a12f4286802d0d1e006453786d312de4d6c15482b50492098c3ee8a0b285e1b342e1933711fa296c2f3810515a22562016c02d004b015c0178877134200bc02b8877004a4ee45dc8073089a2f02039c05710ee00bc01293b91772007c03983910fd21d94180812d03ba14043ab814704c248eca08832e80e700949dc8073087e5154962837c80e7015c43b802f004a4ee45dc867700ae21dc017802527722ee45d784ff00e61e3496286e080e71f8c870801e804b21dc00f8057003200bc33881490546036c08c808900e601ec29f80250a722e945dc84f7175e46c430a40db90ee) (ReplayFast.packedGroup 6 0x85410b80190aae54c442c8085016e095c139823305ca0b9c2ce848f0d6100d600e83730592008410a8217003247b47d18cd91d3609c413290b920c653ec14486690caa155c05b85990b3e08ca00ec021042e006402982b1006a007432288ab0c8e19a4088401d807200d410a801d010b0a1c1428232803b00d40428601003a018616f8326803b085c01a801d0cd2014c03086510c02021400d81a480c300d400e8669010a008410b86010036052a00ec039006a014c15880850042085410b80190c02151405b8273036e08dc36581970b3e16740c794c905a20964a8f84cb003a03843e184df0a36033c2629475077a1ac43288c9118da09c466b4039806a014c15880190072036ca7d866900c212f42a288ab0ab619340aa953b0a1a06549e4955282ab014c01a80db00c2194400c82b10ab619a4455854529f6008410b82df0a5e1b2c2cf825901c234641a78c9081b7014c010821701b619440aa8e431f4209bc7c0415582aa3a641368e8082ab09ac138907c8297013c19390991d1e09c47c840db842e216201cc03500a6008410b80390c9e1934030820520fd0186158801929f619a425e8060807300d41248053056202140108217003207840a586510c8a00e42ad80db0c3253ec33486a10a8a0554a9d8d45269a065400793c92401055602980190a8a00d416f852f0d96547c35d819704b20ec4070947509be500a06dc2170c021adc06d84bd0362006c15d414b806a014c15880190ab61ae435984bd29f504065418e6e806b014c01a8651020104660a58236806b00840aa803520120994732403582aa008452781550042014c08c8625042a00d4150872b0e4e44c43a28247014e06d404e8ff8854311dc40384b082ab085c0108eb88233008410b864d1f461934010811880a7008410b815500a60a8416986ab0d4a4aaa169c05302aa008410b8601093e0b4c702903321663e8c2bc81b508ee159497c872d216e1d642b642d3893e4aaa151c52905750a8602981550042085c73a4053a7ce055410b82a300a61a943558155042e0c6a029c05302aa021410b8601093e0b4c00d82c505170c9c02785e2850313e41ac40ef854227c2029c0ef27ce055410a82170c02014c11b823505020a8c14582d085a74f9c151428181de08540298237010a180424f8601224a0a02029c155042e180402942bb83ba0aec00f8b1728ca2c3215dca7928ca29d2140c01b064d014e017828127ce127c151831b0d4e1a5c9f3801904a6127c18d94cf24060da402942a38e9a169435082d5299d0a8655292a915750a7653c8a75255227a2077d2f90af2055410b860101de127c17c40efa5f215e424f80ee85034dfc22942738b1e16541194155842e18049f390ff24060ef40aa41d7940e2c3c9548b248363070441741a5809e068e8548f9b04e23a4a0aac49f02a3232c760408582a202149f3801b0e2e095a042c151042e00bc30081550c9e194400d848d0e2e54ec12a82571a72007496180fd0cd628bc11580cd0896021426486b0810b0214168885882ab008479c864d0c4a054400d8021042e1c5ca9d8255258603f41158eb902aa09c47268d8103463a5a0a8c601042e0084080849f0ca205443518e7482ab380c85881a31f8d054601082171d723bfc1338f368203085c7c7408583b60064017844b010a131c1cd8100829f3e8c08cce9b04ca418a088cfa3217209c474d40efa0de3dec1388e7c81b73d9c818826d2029035e01789b112b226843a789e480f72e3c2e38a2c80e700bc5e68a49173a09cc60b402181ae036c03d801f00e60084205802f0c02274403a831d028e2484017801b1362102c4ec8415139612ec34681b10fba0bf48bd89230575036e06b807b003e01cc30080db01de0a8c4b5831d12e503be06b807b00e6179c967801b13561b04a5687dd0fce45ec8b694b912a6413c4ea93871335036e010840b01b60334202840709e62bea06dc0d700f6007c039802101b6032c3b3896a81b7035c03d801f00e60c744b540d780f6007c03980210816179c06b80db083a13ec07790e312e6006c4b286c1295a1f9c8b694b9128a17144af82b507ca25d2077c0db081e01ec00f80730816179c4b6801b05b21b04a5687e722da52e44aa904f029e125c4ce40db80f6007c039840b0bce00bc30080750a06006c4d886c10da21f743f4917b0eca0aec181938713422494496897c81af01cc03d802f01ae007c010840b042a180403a89cb081a006c4ec89b1019a0aec11b8987064a25643a789a081af007c2078419138e25a400d80cd1352273c4c3867512a101ee039802f0c02035c03d83f7137d01ee06b8601005e0084039807b0562179c4df8601005e01ec205840f09f626ec1d0924f01620ed4300911512ce006400d89a70d8252b43ee910121de54e422a899705060f0408840d78c0200bc010807300f60c744dc407b80fe01ec1ad407f937e10744e0407b80f601fc3b38d53181501fe0aa89c080f7051c604876702a901ce010802f0c0201cc03d807f18120c74a5083d70c0200bc00d84bb28922f3460b92a9149101fe039807b0042102c0178601003e006c3218ad3155e0c74a5086c1020a12eca248ae10ade27da03dc07b003e01cc010840b042a00bc00d8643155e035c06e80190c86007c017804b00fe022425389f72552480c57040d78816)))) (q (q (q (ReplayFast.packedGroup 6 0x561c0638eab29c2537c037809f0a9e0094154852b007a0434276844305620b84748866104ee050c0e481df04460782086c06f1d56537ca7080c7004a0aa40b2819b0a5600f4ac386250b86077c08683c7057a110c74a8e9d044218b4709410d82ca170c312806f018e066cac3810d1d2a1edc74e410d82ca170c312806f1d56537c33380550b0254840cd9587021a1edc6358d7f03fe026c72a410d80de3aaca6f866700aa1604a90829b18de026a04fc19b1cf239cc17282bd0c4a170c1e387b71ced01be75594df0a9e53840638025055205940cd852b007a561c130809f021a08ac03784ed08ca416c15882e10586198419581b7078e141483281c98d3e10d20dbc2a900ee046c4a78a2501a609e41108fba80df0594ac380c71d565384a6f802504c2027c086819b0c4a170c03782bd20ca06dc82d406f82ca14ac01e80250552170c0ef86252b0e031c75594e129be098404f822b0cce01540cd8581078e0be40ff82f305620ba41118221039201bc16c8651091e1822115c19b201a401c17282bd0c4a170c1e387b72015027e75594e10a5600f469b80550b025484063852b007a5384a6f8d4918a633a433381ff1a62026e1e282d909e9015601282a902ca066c295803d0052561c2c084e300aa027c13e82e5057a170c1e383d503be08ac130806f0e7234dc6a38d4319d216240ff8d4b044634c2037c261078e1894086806f20161edc803406f8c4a0f1c17c81ff05e60884037905920ba38641c4809a80df1edc037838d20ad0be66f187b71bbd0bce7f187b71fc108ae0b2852b007a0094154958704fa0b942e181df09c6027c15e83d5078e18940cd822b0cba088c13d829b05aa1edc72a81ff1afd0b5667c81ff19bd0a6e72b81ff1b0509ee7338cfb0f6e398a115d5870a5600f40b2827d09c6027c15e83d504f6009415482e50b86077c1dd86652692160402a84f309e2139ca90802f0ce21a8437181830a620be4179829b04560b5217cc531005e0b84110866105ab49f4141879d13ca26fc36e89a084fb138c2c0958700aa031c01282a90a5600f40b2844308621a4434f8223044207241308e951d3a39a467f8ea1099a384a0e4d0651a92416c8069069099a386a0b3c143055a03e2063c27d018e14ac006846d0bce0094154822302ca07240f082b1007a16040b386710b7606340fa83810cf2179c154802f05ea0b5437386590816046c177802f06160aac4218a4705f22922185c02f145628c451682f989f24db493342ef855a0adc3c18bd517350b562f382a90616195c24080f885630bbc298427d8bce009424d86690561031e2958165007a009415481df02361a7c2e184810bd603e2012c165033614ac01e80292b0e00940e882f90a620c8433480c705c20b543518339068e083470586350abe162c0c485ad008e1ee46758ce90de209f489c4347a06e3504035902e867300940b281c50d460b547db820d1b6d031e01286a3018d0c869a694de85ab14acac382d502ca00f4020406b82c21cd43818047071601aa182cd3f205a3ed40de9034854315a46db40c785aa031c15086f305aa561c1508fd702ca00940e881c5033614ac01e8d3f1f6a40d41c586fc818f0c0410680c6860337241008e0e85f7124ca5842f9804a0cfc16a8d9f1e8e083477a42ef8a560034ac3858105ea1b12012c2d500490b66ac3858105b10b9e4a5806512b90b56ac3858105b20b52172c9d30bfe244ca6742d98a1e11ec17b42d5827e561c0b284e509e60d0c16c83c5013e0af42ff83e10ca2191c16a82e527f60d1a172c339109d043e100813b021e370c2b48ce485b3059401282cb05ab04d429842d384c23b8a164c58f0b910a866bc81651bae0ac43348dcb04c237340e881c51baa0a846d842b1813e1434a6f42a3839e560a150c4412b0e339c2b48dd284e71a3c1d6425984520362127c2eb0b7d091e1e680030e161c3c38c86f50dbd08c677d8eb504ca38b210bc69d0241085688e81e4840b19ec45741e183c2081480c900d04c239a2102c205042a098473586271ccd085680b8627203508168078627201507860f0862b0c6a3a7c83382612105078684081e104c23a743178ea083c34194317906883974154749826120f106de1c5806e836b0b3c1d641b1820634e20cbc6b31a3a1ac203dc02f00f506565868467162d063e58f8b2117aa280a0aac10306420a9a0a5c3870ac60f2a06dc0db12bd04ae095814b1cbe099c736414b84ca233a088cf6f1cde09c481f40e186c24d0c71b40db803e25e2067c4cb1acd02de0178a471466519452440438a3650ea010ccbf192e099c66e401d803a0c74300849f004100e61ed853a806b447c0014021803a0dcc164831d042a085c01a83d907b600e47c7805510b200842a4845b0cda010c296805785ca4aca021c287050a2ce2010c01d006a0f6c1ec82c90c02085c10a8021063a00e47c7805508e6216400c8557016e166c021823080a712a422e83fa808718842c7859b0b2e00640178caf0996131c22880bf017602f406881db0086014c12782d080ab19a4a98405383b60a8a01cc01d063a085c3008057003a00d41ea83db07b2085410b86010072152422d866d0cd221640428053046608dc0d1805528c6072c02180cf264213d2067c601003632da029c0610a3a4d4a01cc01d006a0f541ed83d90592) (ReplayFast.packedGroup 6 0x8c4f2407580462602034c7590359014639b87590e621dac1c581eb0bda1a4a009c95d0026253c300802300a217ac07c80b50026253c30080510bde254c011806906322512034c013129e180402885eb01f217bc4a9843b12b24c8c4a6405180a201d44aa806912b213f43f3916d0fba45ec009894f0d7e50fc293847909661b5c4a8860b0ece01540fd928880eb01443f3916d00d2256427e922f12a207342938283081e12ec4a94069802645344a740518026253c35f94ad229a2562009c6bf0046004c4ac92290a12146407c806929ba252c0288945061201d4058894d026a0c7c84a8ccf0196255430886db21261fbc3fa86c7229634cc24594cd01da13440a640cb8612008c211908f01961f743f4935d0eca18c419940cb804601c48948282816301d4a6e894b00a225149ad896f0da61f7413186cc80eb53744a5801312b248a407c8051128a0c2403486bf0046179c28389550c221b6c3f787f30ea6452c3c28071050612ec4a883b906f20fc426c8425129a0b740f1821c80e319dc36440698026256491480f912a617a428c850900461be454287dd12aa45ec214938712a2252c03c80510506251425e830900d204d418f8a13212101a60098959245203e44a986f90fba45ec35f9387129601444a283090db6182c085847f09121a3c2848a8512aa10a44a887e90eca1f943e78751220211c420585e90a06253409682dd05b643bc0a981e304920ed40588409094a01a4320832f0b520aa499b894680d310bc9d54051802646bc4ac401380a201a435f802329b63a2c0388019050612848b293b90ef6258c33d8135002501a602884fd0d7e0ca428f802310062514184925f052a2534a6d8e8b09420cc4790894b050619c415486e703e628541288af880a31afc01181410f560a0a011c01900a201a4011807505ea04d4065894f003e1afc4a2868f0a3a437c08180e51d160a0c57b8671038612cc4a880c502bd01d603482f50046014403a894b1d161afc14180d7897a1af203ac02300ea032c4a7407580a2008c0348129060e006c17386bf270e0a0c25e87ef0fee14348a587650c0a52b4a8585e70d020b841c94023804601a400d82f500a201c4a5387e90eca01d4aac94ed124e036a03ac05100e2008c27e915f00ea01a48c28962804701d403482f500a2259caac91ab00e2265c17e802280eb01a417a8051003e01c4a5387dd10ee45ec8ad899680e319c433b835080d3014428a806901ae1b0c038830f025a208c27e9519129607dc3ee87e7220245ec8b6810b0db6122423c847f0c16054c0f4879701620fac20583b5080a2672038c06900ea038c4a5807112c5038e034807512c60a7c028807500d2035c27e81f70fce45b44b191ab05fa1f748bd810b08f207a420586c30db61fa43b28791130e03dc33b846306aa445c6b489970a620aa4066832f133a18c4974814300de266a03ac0d723ae1fbc8a5882309a243841c8807481af035c4a680e3020e2592071c069132a0c440714107a3560bf4071c0d700d22654028917f0fde452ca5386710cee05a206bc069132a014486a896500e32f5414f406980e201a44a680cb8d7e032a034c07100d2269c00f904f12c901c603486c300a201c482780cb129e0c0c3d580750941032e02884b517aa070c03ac16f050501c6034805109fa151c038925f12cd01c63618051003e19d44a287ab0d6a1282034c0510c021afc27e807505060afc28684bd0c0a01a44a692d529f2179c038406980a212f416082bf09fa04e406b84b524be032c3719283168625a404b895f00d24992065c60100ee25cc05085eb020e1a0c4b684210195035e02884fd0272497c4a240758d7e1eac028c02f0d7e014406b828317aa19dc36489590fba1d448bd8075136214c48eb89a1027203ec4b8830f025a227416d407581ae0a0c01782f5137e01d4032916f1341035e028802f0d7e006406b82f5137e01d48b789a1270e1fbc8a584bd0e96274418b83230909035e01780d712b2143402889b10a621d3c4d0813912e20c3c25e82c10c0a09ec4be8b4304b60a9405084af0cf217ac1c7833b03fa1004071427b857205c47bf833b1f11096e3478051090614c206bc02f0a1a12fc06b82f52a6a26c44b8920f057e268206bd2d900e901460178601003626fc4d8830304b6268406b868500ca208c14184d100a24ee212dc6010e2e01d20fcc1f907e508ae16684cb26aa046c91f8b57007e49a492841f7a1c20e4435a4189808e06220c3c5cf0c6a026a0a2c14518ba320c63f83d118ba31fc642818718c901560fb85d90c02015417a831505ee15f42fb80e080ab180402a81f70bb208ac30041f7827a180417a82bd03ee15f401283a30682003c165825b02d909e609885d484ef1b8c050425182ca3c7a115c57d05ed05ceac480df001e05ca0fdc5c1085506460c8925d02ee0e020c4c1a90311078625e825083bf0224a2b41d5854617ca0b5c16b059107260fd8210828314340a041b78f32086a086c4ed0039031e2ef801c8173446c6b380f70a4a15c4142813d05be02e204fc2011941026e0d48c9e802307541ce400d801a0044007831280df0c741f140559dce308c6ca40258b0214ac0b29587007a031ca9080551d56537c333806f013e009467f8c4901360b5204fc19b1cd20b9415e86250b860f1c13d402582ca)) (q (ReplayFast.packedGroup 6 0x262808677003202e4004808900be018c2da878d0f461f8c93390e12945018e2eb8355280900262808677003a018c3d1914b21c200245524063895a148493392e717f2348408240098a0219dc36786cd21c2135c2f48bc5119223145868bc7083e14842d48d210f421e8c3d28e0917921e042da877700063f5487d91c50e16019c03180b301ce0022003c05b0032041c14a84cb017201b40178c1715762f2c27e86c1000e2ff429087a10f461d448a586cf0ce2011c5cd948b0129001e02d8019020e0a545e586c1005e305c27e84cb01722aec298801d00da022402f90d7181e2e6ca4584170c5202543388751010e1f7458b80070ec1016e00c8107052a132c05c806d003604d402d84fd021e03542f5812b099648ec24e8b1713a605c411e938517fa022408e92c7072e3daa095d4d70fce45b4933849d290e017c0a4410f80b604d400d8019020e0a5426580b900da21dc087867700d6529c9ee849d1819043e27e80190172306c55d8b9b0d7e456c47c87ef0fea179c2f7914b22da0114367850f292a142c962922f17f901ae3f387910fba45ec33b85d710ee12743cf8c2d00d6456c60183df181901ae5ca83df172d016e00c8107052a132c05c802f157a305c60f80710fba45ec8ad800d90ee2e72003c08903be0d9421c86bb001a0ddc0034051896a0d12023c2c704e500ee13a9587054604ac01d805b00a2081c7eb813b1fb234bc0d7804680a336c42238dd51ba6339c023c04700a2476a02dc20d021d00eeac381fb00b622947038dff19e236d401d806a83f70c146eb41d7979e1d3c61041d19796306c5eb8a46822b045433f846104d208020e4cf3f04d23c020dccef7098638a20dac5691e61060617181c8810f021c0fd81b4805b00b47a2416d861a007c53e8a7481e3132c07b821680df096432d406d8d5605b400e806f0d3e169421e80f10422221c04e806d030200a47c380a680db01b4017932e806f00dc0538707226a4c0a0c1c50d0a8612fc3e9811a82db01bc0c18173004a03c40b681d1041a10f43268212830701b411f86ab037101b60378601067e01b40c1806d067e18040378025041506e603781838d3e07f2037c69f00de180419f82f500da060c0e481b1841e08640dc826f066e38f20c1c06f00da55c430041699492007c4fb411f805e2f349548c168187047c07d8d38815b143ca4783e680df08fc017806f05c6006c37385bd0b86037c0db406f836208fc13e80ad00c201bc86b8e7b036d01be13e802f0dce19240d880ad00c20a4c11a869f0d56170c2db85c10ca6189429886a9091a08fc1248af704360604331800b00de05a40618383052e0ac40eb82a1194a3184664817d198502b613e823f036e09f401786e70c9208cc34f86ab0b6e170c11b94630532170432985310d321aa424681b1047e092473d81810cc6435c57b802900de05a406181830562075c1508c61199632cc6648ca5079a02b2158c2bb198a0a8615c82b5146629344b789f083af07740eb8413031d09f60e4869f0d5603d210cc271043106c6097827d05c60a84017869f0d3206c4354851d091a16442548a2f0a621b9c2e083830ace2bdc0b442a18032002c2a8427d847e06dc34c86a90a3a00bc13e801b091a06c437385910952170c2e081810b72002caa2838282d3008c05889d5127605a213ec6ab047e06f2133c70b0eda172a12ec09d09a63252015c02b014d082e21e80f1041a074613e88e6837b0094343811504cd062e105886281e3074412e406d867e193405040318abe18d42c5804700620e2c34987b90f761efc378876b0e06062c1a6835f00da03c41e7920c821720f408583011c1e37d401295871c220af41588e01068215042bb952f1c1637a41318df1054607141508cf2821708340ff90972002009486181bd2a3a042a0dec20d212e561c8578025218607fc80083412b1215042bb952f217a41b4131908b054607146b881bd1f990af6ac482b1aa3a185a152c28505d90a6e00f94b713d10a562868533271e2364529425f87fa0e6c225420b84164bec0dc88cd041a09849cb420b8412082c6f6825f07e909f613e826f04c2404213ece6d04c6397a133c67f04de080643c8e4e83a307446f382611bdd074613782691bb90456ac3802500b6045443c8201117e37fc706803b04de1a1c1518cf1025636d40d3806b1c0e05ce0e885e482570a1c0e28172822b009402d95871b8a21fc6bb826904de36e434382a3022a17940b98287021d04560e881c5021d016e0ff820d00b50306060812b1186099c134811484f70b8c18d405b9ffe3964ac38ff504de09a47f48fe5054634d413d85e502e63ff413a828700b63ebc3b4858b035e1bc40c5427b806e066c0e881c51ffa01ac7d7424f878a093c11480390cb9034e1d5822101a6096e05a810683133bd47a38f411da6062468b4251803e29e210ec5d9003a0bdc18a82e30afa03820fdc69b291907de25a816f279507ceac6838083d7041c09e41e9805e2f045dc8bd514590736017849882d3008c058828328ca26d20afd2c705f62bc41534139963204e4338867715ee2c5a0a9c2e30a61053625e93b902831ac465386b282730d2458e410ba0da09a475241078046270a072c2c7054e4b1c6278d151a1209a467b40e3804625d2065c0190aa60b1c0cb40b58046007c4ba40b1805e) (ReplayFast.packedGroup 6 0x16e171854a8053001c1a986a3001a00bc373802900761e6432280848053003400386a3005e1ab48cb8023005207742988353063e1a6c15481350dce01b417180e10cc60e8cac1813f015a034c27b82a702be03b40c784b300ce47bc3d280db234a0e54089806b01d60942014c00d02e2001c1a986a300da00a4ac18ead1d7606a4754828701c100a6003802f0dce01b400685310d460d4c34d802903661c142fc80b50442111c2d5820d1e7607046894029863e00a433183a32b0602d406985ab05c608ec072402982e23ab411d8106801b001c036800d00b6198c014807106a61a6c03a81b3012e00fc047957f032632241cc8c73033a31d2038c66301e900a602d8663000e00bc011801d0dce006403686a30afe3e2c0ee801b02da00a433c88ab0cb2102c14d813880b7001c0178023001a1b9c03680710d461a5402d8f1100ea3e2c34e871280b7006c02d934d0051016e00d801d1f160ad415c805b0422020c0328a4708ce28ca038c01b000e003489d808880b70984150402982da0a7400f8a01162e01e4059400d8182001c01786e7072a006c00e802300da016c0068663042200a4038807d056a0ae4551807880fb02fc77240718046001c01781dd02da025403585db067a01c2014c00d0422198c129802f0dce016c0608007072a006c00e806d05521a8c1a9869b0d5a033405180bd00fa111432580d1028a0a4422382330b560a3425483830a7a0ddc01480cf1d86069c68240cf813a029c38391350ba232547a1407d817a006c00e80dd0cb200f43f8822d06ee0e142ae807c8147008c00381dd012a01ac1a5829c80fb169c03e8d911b3206a46c6407d8cc601f433180a302963b22051c1a90145033606c864b02310036060801b003a00bc3738023000e01b410d800d0cb2102c15d8f8b03661a8c1a980d101c20a14a3340c180362bdc9a692030d46198c13c403b8746001c03681bd110a045401d8352817f3c447898d931dae1ff478640b9948e53fc51940b381d6007c140811e8147007477784d50cc6364476a825d1dd101f61e58f2c80cb00bc0b4404781f2011c00f80a28047019424f800700da008c298807d06a61a8c34d80b3016a19141d18085810a030205ac799110a00ec08a40b3a1be0b8c110815480fb0194351869b093e008c2988323257a04bc00c806d233e481496c8485094a01f40598645016a0bac17182210cde16842aa821c816b14c41918233038a152a059c659093a08a4019407d894a1a8c34d806d0ca2192c03e8233038a06da03ec01905d60b8c0fa82210cde16841c081790b0a0dbc1b881da804701940038019003a008c90e80bf0fda03f416881cf043607bc03e402380ca001c011812f02ae0d4a04aca0d16524aa4588407194163a2c504402380360194154800700e2041c00980b1004626d402889a48113004c1418023255226d2038c2c500cb1c5c0038071016602245d0806524ea306a032c071011200bc60f8007012a02cc03281f717a10226003809500e202cc05a80b9096a0194a0b80888173001c04a8071005e02cc05a8b9d0e9e2f34032c50d097a006c3028457025e14749a6858d05d60b8c032818a816b2f540e89207020d02ce0178a49149a1afc0594071812a001c03880b501724b6453540b9805e29bc8c582fd257a004a05ac0b525b200bc5e09275188502d627e94b9067a1e8c17e85b5242a4b6495e828280e301c405a84fd067a0bf495e8022816b537496c81e880e300bc03894dd145901c635f80710fba45ec8bc80b480e3529c038867115ee53745154095805e001c38b8095056e0aac4858a31016b3a2c96c8a2a812b00bc42186bf012a2924059d2d90f56291a04ac6bf005e0bbc15680d7173902260b781c2810f505c36d407980f20ae408f8b1701d6065203cc0791499020e25e850d154217ec1bb407994661b0c298801d016e291c2058391074e1962035c02f261e04e2033ca09140a01e4506406587ba03ca031c01d0435017e07c8147028652dc65181f7179d014e07c8047979e4aa460c4009802612d4a1f90e914ad001e0048006801b192c12c4009805e1b9c004800d008e007c071801f005e21dc02d805315d22b340928ad680b7143c24e84f3026a510a029c501003e00bc0328071153e2a5c3f3807922da2a6491784871535011e00f800d00da1e7c071400d893e006426580b9230a011a004c02f0dce002414f800c808f261c07b91ab0a3a132c00c806d005e14c400e836b019a033c08e92cf0d36112c12f808300a5003605a80098996007c00c806d005e02e414a8ae115ca13f435f8009003621dc54e830722f2457c3fb86710eca021c1968a788013006426580b9003e2b9435f802f15c213f455692c5158e12cc00482c7153a208c4098127082610641ca849d159d002600f8019099602e45568877064e2a743ff953b0c0d001e00c806d0996041c05c829500b6001c0048c1b15762f2c907887717350026a0b8019099602e433b85010d9e00343f3916d099602e40359267026604c420584e901b9001e02d8019020e0a5426580b901aa001c33b80090d46048c41884a7001a011c9228bc507be12745e34047a8ca102c1ae9245290d00362808677005e2af45e686290019002606a80070a0219dc02d85310032132c08380b900da00bc023808700122af45e686291739))) (q (q (ReplayFast.packedGroup 6 0x1c2ec857d07460abc69388b100c1005e170801b000e075417182eb0cde002c0fa80170bca1acc02c82d101a60bea00bc00703aa006427586b3038a005a030c8ab0aa6472c1c0405f800e37a46d682651b110176003805b8c361d3202cc00b000e050202bc0070e9a53ec42c403f8c0200a601f802900364b641934029897a001c014403f897a001c01f80298d1e1ac438b8028807f001c00e8057214a427c01f8635205500fe00d800b005e00fc0a3816701f2050c0eb812900a22fda02bc01b009b4b64027404b81f2050c0eb830705fe2fda014c03f003612f4005801d000e00bc0268029033602bc02790a5213e40ac2af86351bfa091c02f4043aa76012a014c0070a1a12e42c1867b0052010a026c01b0a1a12f400384b9064e1a3c35c8285058a160c7c7403f800e12e400e8019040a2bda018d5432076189c31a903c804f0a1418d40159946050a008c00710b1003e0038457097a05342ba913a8017002c003800f293203ec16391250d1e004401384cb0032435c0c19355074a00fc2a693bf00b1003e0088027001654ec00d81e5001e4f6c02d400b8022009c02180150d4a0b1c9ed800b0b02037c00e869d0cc60aa41908549033219c40038f471e823ccc0dd8ef51a2e00c4769404b800e0a2a021c0071f1d00ee0038253027e480c2708cc100863df200ac011002a009c41893db000e3c5a00ac0150022009c02080f104b500560088027000e00ec11582b30c02059417a811b228e170400a81f8807700ec08d4041800e1d3201dc03b0c020044013869d039900ee01380070076045c97a403b80ee028428780191ad202b409f804d007e129a008c0110c02009c00382cd0d66179442c40379c1e18d47054017800e0622008c0070ce6009c008801b002e010415181732482065a00bc04b0022016c00d4011800e19cc01384cb0a62007401d805704ae205c2468d3904aa15042a4854f0d16005c00780cb2a8201742e680370a3a004202ec09304a606dc037843307dd015e01d804b800e0c6a020c4cb000e54cc3598e7b0e4900ee0038673004e16e4020804f064e00ea020c4cb130e477440780c9018a04da01dc007215241541348e92806f001c33983270349009e2658007059e009c35991c90242074c42c4027859e046c003802703aa0b3c26581e7042a1d32013c2cf0996359c00386010036009c73d9125064e00da013c01d248e006404084a700764e642fa80268077006c16784cb018500de167803b000e132c30d91ab006d00ee16784cb000e54cc35981d30e4900de0128601009e072c003c007067e09dc003833f0c020cd4011c02500ae0604ac28022806719e457b402d86062ba2006c4b52796070c35f8ab2800f00ec01b80070a62009409a805703020032011c02d0d0d0036ab88033007a2732003c037007600340cd806d003a08440208007004655d4025826f1e223c4c31a8d9300ea3b5a025cf3f1e8a18d402540239c66389471a8e2d1ae6388c71486350045012e7798f451dbe3c546ce8f2700470274195928b1929001e01b804100ae00ec108800d02ea00740cd806d00ba008c1378ee51b263c4478985610c6a001c1238f0e8047017401b804100ae00ec108800d02ea00740cd806d1c66389471a8d730ac218d41238e31000f00340118007005e1b9c0308d230c961a3c1bf818d009608d4068809080bb00dc020805700760844006817502ee0074011806d005e3bcc79f8f451dbe367431a86e700c21a3c1bf8af706ea05f479840578372015c71b82611e09015e131826f1c4d00a601494fa808300dc01d800d0046001c036802f0d421a5400d86e7008254ec193804f1c5a3c2c1308efa8083189412981772a4219c41088175003a066c00c802f1a46063402e86af094e480c09f94e109ee09340208661266e02ac02b82fd01da029405d836b0132102c1c285b30eb21d24122801f00ca0adc8638c9280cb007c03284a113f5010671282d31dc900de351803b00ce0844006817502ee00740e781c5055201b40208071070a01ac01b92dd0c6a01f403c8ec880fb18d403c8ed91b2e3434981914902c101e61c58ce102fa341201bceed1db63664796809d006d01c601d8067042200340e781c5033601b40388eed1db636647668d1126061c0469240718076019c108800d039e07142af80711a0e34140c38d0280e3157c01d8067042200340e2819b00e23b147618d8d0c6a01d604e930480e300340cd81610b1616c2020c17502ee366c79d8ecf1a2601043d7838500d707841ba4067807600340e781c500da14c4ac38025026a00cc0c081f500d6019c2be849d05ed01ae0358e331c4233dc2b48e2e80d7072403582691da206d468a406b9a123b1c2b48efc80cf3c0c71a82691e8900ceab8813f0a1e274c382803280af3b6c79d8d9902fa3cb201dc06700e201b4006806b003600ec02b80230d460b1403a804f1c5a09c4793407580460c9a02bc067003601ac033801d1d7a003403680711b1600ec03a82552a76095c02b8af7001e150409f824d0a1e54940748eb680eb0b14006403b8032076401d80f50baa087c15986692a7603fc0c8407180ce018a035c06b02fd019e033806b00b614c2033c0670a6101ae35180e0807705fc07a80298686480a006c00d0a6200a4033800d005214c401283a300760b8c105406782fe) (ReplayFast.packedGroup 6 0x540118001003e18d431c90b504861d0c0d08e1d01a207aa00fc1ff003a027400390bd0b9e331a000c1ff003a0274003801f06560aac01390bd26061cf439f87332262061400080a6804f18d42c590a5009208bc70e4015804207fc00e809d039e004c0cd8e7b000e00bc01390bd22c2162c70e803102c6174429b90c1002a0f1c01483c901a20ffc22583850b5e1ee43ac86f10e9200b2018c73d226a1ccc3a1802da2720aac1224015805a091400a8746805b0aac31d81ac805300743008e7b000e00bc1e3913f260e022c046865f216a03e415b807e804f00840ff81cf0026071c0cd8e7b000e005c981873d0e8244d439986f50e86091415591390a6a00642f8402183fe007404e81cf0026071c73d80071f963f3431a855f0b9e005c88480198b9e081c1e383cd227e4c1c1c290b31f92026c81940179cf6001c0e3817d205e42b47e1855f26061cf400ac7190359004e0048007203e3fb40ff801d0436422c73d90850c6a004c331817d20f5004e845855f0c6a173c0cd81c71f7e162c04d809f070a0f1c89f939c8023001c43e8d88801f073c696400d84de407a005c009000e042c81d86f31bb5002600b81ed001a0044007800b2356002407c8013005e051c27e833d002e18040254009801a003c0058009257a02c2004c00b0026003c00b8601004201348d592bd0011003600795570017004c0078011002e08443008007002a0064005800d00420444003824102da0b140c688728043005c108801d000e40ac6fe90a51f3609042f480350ad5003600f800715622bac61886750c2642a2005c0190026003c0088671003e002c00680f909fa007c00b801d000e27bc4fd90e10606442c3f3902b214a11e48b686370a450066009801f001e005c0178aaf0032002c4fb92a915c2007c017800b13ee0adc300800700522ba4352830320f10066009801f005e2abc0088147002a003c016801704221804003902b1f3642a4120826d03ba0b1483c4015802e18040078013002a08449c48043002e084400381a2802b007c54994dd1565004e00b86010022002c00c8053002a009c010800f003a001c0188033004608a41118039149a280405b846908162a5432180128073001c01c82a90d1e002c01d87170d6203bc33880b30ab22f2c3618c1a8077125417d815b049203bc0598bcb12de306a01cc68f07d100ce00b8211058a4972018c019002e0844003803110b215cc02b4031802e084400386a502a1006600780170c0200a4018850d097a1bb400b82110032001c0f882210aa62bdc01986a5210e016a018c50d097a1bb400b81f1006208e4019816a8063143425e86ed0032165401983808043005c300802f0016292408f8bcd0022051c007801d03c6001c60f92d9157a04b4a0383c3205642943a9862b0fde021a00ac0170c0200bc00a802100162922010c015002e1804010811e802b005c3008015165e0054010810904ea005c30081d080430ab413a800f002e18040038029009a41e43528af6802b005c3008015001628cc523802125b227c2010d20f1499005600584f908be004400b860101f228cc05b86770c52102c20b80ef03d64b34522400f802e1804007800b0042005403980b9002e1804007800b004200540e8800f0016005c3008021002a49d4013c07317362e1c51284ad254d005600b860100220bf4007800b0042005400f802700f60bc44f68a2314565194205841700264b34514402785fa003c00581e3005e009c018803917da1d3c621403983c60bf4007800b004e06ac018c02f1476299c1c8824b12221f72013c2ab05fa462c17e800f05e2005c30080110016008400a81e31472092c27e82d70eaa1d4c3a8801322da1d743ee8521108a4ad45288a0925ae011200ac02f028e050c07c8167002a014414740218016003c00880170422007430080070042009c02b8573044e0c940118046804f005c1088007050a3e3a010c007004e2162007c50d08de006400b81f10a1a180401484bd0dda154c008821f044e089422b8211000e1b6400784af0702164c0108459052d00860088017042218040e6400f802e084430080070d4a0a94162828d0042003a011c031217e42f431590368023005c008800704220542008c011002e007400380230cae197c1138229007200eca9d8159002e0844300804f046100ee35386970816088c11380170c02001c057803b054e040c15d80170422001c450403b800e1a9c05786970816088c1148017042218041a182890f160aec01d85288073005c01f80238d4a004600b81f1002216f403280170422015a008c0110046005c108801d0032001c32b865f0452088c30e840b033e07642d180170422180415d812f02ba1e2c24a805c8023005c10880108047005c1088011002e07c400e8007044e195c2de80190b6e0e0433480170422010200bc017004a008c003805500ce017c03085d9078a1ec4063861905d600e4080874d029e08243528017004a008c3d882eb0c320f142ec80c707ba001c7ce8039225604341278fa519323852030c061002d017e0338017004a017a033c02302a501560038017004a144200bc023002e14c2011c023078a127402a40658032001c25784bd03e5008e0308065004606c2032c2f5059609fc19a4061804a0cd200bc017000e09ea00bc2e305d619bc00d80170032)) (q (ReplayFast.packedGroup 4 0x1600880010c02001c002800f03fe0032008c00300021804008800b80160b2c1d14011802a001c0088e10802b000c00080250c01004e0ff903e801f001c0028e6f03fe0042002c009000e3fb41378e5c800300040048007000a007468b8ee11e8e367c04e8f87013a00aa002c5310036002400384b68003003c0008009000e37246f88013007a39ec6ed801f1c1600747078037000a36dc0e393db0d6500162af85cf037e162c03480048027000400780071be236b41358d88801f00040038013002a000c01e8e7b0546003c22085410c2e016400d8f3d2619000e00480070005005600480070c020b2cac182028027002400381cf0007080c0314001800200240038203000200240314001800e00f473d801f003a00041bb86630aba000c77a8f471e823ccc2e7863502f5000e01e80010cc64f6c00f801d0012001c800801320063fdc13380028003002400380011dc1004e0048007007a007c00e9001078e0f341e88ffb260e3fda000c1cf0026071c0cd803d003e007473d80070002005481b8fb72076162c2e780170abe0064054401f939a002a00ac625038e001c0008fb71cf640dc2c5809d033600bc00e903b0046157c37d86331c2e40cc06883ff089e11441e38385073e32748174001839e004c0cd8e7b000e07fc300801d0042) (ReplayFast.packedGroup 0 0x4f400180010c02002c0008601004a004400086010012001c00280132005))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29705 : (runProg 6 (evenMask 217) (s29705,get4 s29705 0) p29705).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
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
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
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
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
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
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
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
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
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
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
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
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h30 h62 h64 h70 h74 h78 h80 h87 h88 h90 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29705 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3970 u127 127),(R Z7629 u64 64),(R u1 Z3 1)⟩,⟨Z1099,Z4942,Z1099,Z1099⟩,⟨Z2043,Z5757,Z2043,Z2043⟩,⟨(R Z2781 u126 126),(R (R Z7021 u64 64) u70 70),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z181,Z4284,Z7759,Z181⟩,⟨Z1382,Z5211,Z1382,Z1382⟩,⟨(R u43 Z2218 43),(R (R Z6268 u16 16) u80 80),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u43 Z3011 43),(R Z7251 u74 74),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4588 u127 127),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1575,Z5352,Z1575,Z1575⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6764 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3353,(R (R Z7348 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R Z933 u90 90),(R (R Z4798 u8 8) u127 127),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u107 Z1828 107),Z5499,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2557 113),(R (R Z6911 u70 70) u74 74),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3680,Z7447,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4025 u8 8),(R (R Z7654 u30 30) u88 88),(R u65 Z30 65)⟩,⟨(R u87 Z1186 87),(R Z4965 u127 127),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2076,(R Z5785 u127 127),Z2076,Z2076⟩,⟨(R u87 Z2832 87),(R (R (R Z7174 u16 16) u74 74) u80 80),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u65 Z237 65),Z4356,Z7812,(R u65 Z237 65)⟩,⟨Z1409,Z5254,Z1409,Z1409⟩,⟨(R u107 Z2237 107),Z6406,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z3090 124),(R Z7287 u74 74),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R Z615 u74 74),(R Z4648 u127 127),(R Z615 u74 74),(R Z615 u74 74)⟩,⟨Z1610,(R Z5389 u127 127),Z1610,Z1610⟩,⟨(R Z2456 u64 64),Z6787,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3465,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u80 80),Z3465,Z3465⟩⟩,⟨⟨Z992,(R Z4844 u8 8),Z992,Z992⟩,⟨Z1877,(R Z5671 u127 127),Z1877,Z1877⟩,⟨Z2626,(R Z6933 u70 70),Z2626,Z2626⟩,⟨Z3758,Z7477,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4092,(R Z7688 u30 30),(R u65 Z71 65)⟩,⟨Z1219,Z5012,Z1219,Z1219⟩,⟨Z2092,Z5853,Z2092,Z2092⟩,⟨(R Z2866 u64 64),(R Z7192 u74 74),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z335,(R Z4510 u127 127),(R Z7850 u64 64),Z335⟩,⟨(R u124 Z1446 124),(R Z5276 u127 127),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u107 Z2273 107),Z6540,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R (R u78 (R Z720 u74 74) 78) u80 80),(R Z4718 u127 127),(R (R u78 (R Z720 u74 74) 78) u80 80),(R (R u78 (R Z720 u74 74) 78) u80 80)⟩,⟨(R (R Z1672 u80 80) u88 88),(R Z5453 u127 127),(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨(R u113 Z2508 113),(R (R Z6828 u64 64) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3525,(R (R (R Z7391 u16 16) u64 64) u80 80),Z3525,Z3525⟩⟩,⟨⟨Z1008,(R Z4864 u8 8),Z1008,Z1008⟩,⟨(R u109 Z1930 109),(R Z5701 u127 127),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u124 Z2671 124),(R Z6964 u70 70),(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3800,(R Z7545 u64 64),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z150,Z4220,Z7720,Z150⟩,⟨(R u26 Z1310 26),Z5036,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2175,(R Z6064 u70 70),Z2175,Z2175⟩,⟨(R u49 Z2895 49),(R (R Z7228 u74 74) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4536,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1494,Z5298,Z1494,Z1494⟩,⟨(R u109 Z2314 109),(R (R (R Z6715 u16 16) u70 70) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3307 124),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4769 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1756,Z5475,Z1756,Z1756⟩,⟨(R u49 Z2524 49),Z6863,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3617,(R Z7424 u88 88),Z3617,Z3617⟩⟩,⟨⟨(R Z1041 u88 88),(R (R Z4893 u8 8) u127 127),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1991 u70 70),Z5728,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u113 Z2725 113),(R Z6986 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3875,Z7581,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3984 u8 8),(R Z7637 u88 88),(R u1 Z18 1)⟩,⟨Z1107,Z4946,Z1107,Z1107⟩,⟨Z2048,Z5763,Z2048,Z2048⟩,⟨(R Z2786 u126 126),(R Z7029 u70 70),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z185,(R Z4310 u127 127),Z7764,Z185⟩,⟨Z1389,Z5215,Z1389,Z1389⟩,⟨(R u43 Z2224 43),Z6296,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3021 u60 60),(R (R Z7259 u30 30) u74 74),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z565,Z4600,Z565,Z565⟩,⟨Z1582,Z5359,Z1582,Z1582⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z6768 u16 16) u80 80),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3373,(R (R (R Z7353 u16 16) u30 30) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R Z959 u23 23),(R Z4805 u8 8),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1850,Z5655,Z1850,Z1850⟩,⟨(R u49 Z2576 49),(R (R (R Z6916 u64 64) u70 70) u74 74),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3688,(R Z7452 u64 64),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z35,(R Z4036 u8 8),(R Z7663 u88 88),Z35⟩,⟨(R u87 Z1190 87),Z4995,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2080,(R Z5806 u127 127),Z2080,Z2080⟩,⟨Z2843,(R (R (R Z7178 u16 16) u74 74) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z4476,(R Z7817 u64 64),(R (R Z269 u8 8) u14 14)⟩,⟨Z1413,Z5260,Z1413,Z1413⟩,⟨(R u107 Z2241 107),Z6430,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z3095 124),(R (R Z7293 u16 16) u80 80),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u45 Z631 45),Z4673,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1625,(R Z5407 u127 127),Z1625,Z1625⟩,⟨(R (R Z2460 u16 16) u64 64),Z6796,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3491,(R (R (R Z7376 u16 16) u64 64) u80 80),Z3491,Z3491⟩⟩,⟨⟨Z996,(R Z4850 u8 8),Z996,Z996⟩,⟨Z1884,(R Z5679 u127 127),Z1884,Z1884⟩,⟨Z2647,(R Z6938 u70 70),Z2647,Z2647⟩,⟨Z3762,(R Z7485 u64 64),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4104,Z7695,(R u1 Z100 1)⟩,⟨Z1254,Z5016,Z1254,Z1254⟩,⟨Z2096,(R Z5964 u74 74),Z2096,Z2096⟩,⟨Z2871,(R (R Z7201 u64 64) u74 74),Z2871,Z2871⟩⟩,⟨⟨(R u87 Z343 87),Z4515,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1456,Z5280,Z1456,Z1456⟩,⟨(R u107 Z2277 107),Z6556,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R Z3153 u126 126) u127 127),(R (R Z7313 u16 16) u80 80),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨Z724,(R Z4736 u8 8),Z724,Z724⟩,⟨(R (R Z1677 u80 80) u88 88),Z5459,(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,⟨(R u113 Z2512 113),Z6835,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3551,(R (R (R Z7397 u16 16) u64 64) u80 80),Z3551,Z3551⟩⟩,⟨⟨Z1019,(R Z4870 u8 8),Z1019,Z1019⟩,⟨Z1955,Z5710,Z1955,Z1955⟩,⟨Z2677,(R (R Z6970 u64 64) u70 70),Z2677,Z2677⟩,⟨Z3820,(R Z7556 u64 64),Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z161,Z4232,Z7727,Z161⟩,⟨(R u26 Z1317 26),Z5043,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2195,(R Z6202 u74 74),Z2195,Z2195⟩,⟨(R u113 Z2928 113),(R (R Z7234 u74 74) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4550 u127 127),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1500,(R Z5306 u127 127),Z1500,Z1500⟩,⟨(R u109 Z2320 109),(R Z6720 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3318,(R (R (R Z7336 u16 16) u80 80) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4775 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1772,Z5481,Z1772,Z1772⟩,⟨(R u49 Z2528 49),Z6872,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3632,(R Z7429 u88 88),Z3632,Z3632⟩⟩,⟨⟨(R Z1065 u23 23),Z4921,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R Z1995 u70 70),Z5734,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u62 Z2748 62),(R (R Z6991 u64 64) u70 70),(R u62 Z2748 62),(R u62 Z2748 62)⟩,⟨Z3879,Z7593,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3991 u8 8),(R Z7641 u88 88),(R u65 Z22 65)⟩,⟨Z1126,Z4955,Z1126,Z1126⟩,⟨Z2052,Z5769,Z2052,Z2052⟩,⟨Z2795,(R (R Z7036 u64 64) u70 70),Z2795,Z2795⟩⟩,⟨⟨Z189,Z4330,(R Z7772 u30 30),Z189⟩,⟨Z1395,(R Z5221 u127 127),Z1395,Z1395⟩,⟨(R u107 Z2228 107),Z6328,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3041 107),(R Z7268 u74 74),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4620 u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1591,(R Z5372 u127 127),Z1591,Z1591⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6774 u16 16) u80 80),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3388,(R (R Z7357 u16 16) u80 80),Z3388,Z3388⟩⟩,⟨⟨Z971,(R Z4809 u8 8),Z971,Z971⟩,⟨Z1859,Z5659,Z1859,Z1859⟩,⟨(R u113 Z2603 113),(R (R (R (R Z6920 u16 16) u70 70) u80 80) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3713,Z7462,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4060,(R Z7676 u88 88),(R u1 Z39 1)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5001 u127 127),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2084,Z5823,Z2084,Z2084⟩,⟨Z2850,(R (R (R Z7182 u16 16) u74 74) u80 80),Z2850,Z2850⟩⟩,⟨⟨Z300,Z4488,Z7835,Z300⟩,⟨Z1419,Z5264,Z1419,Z1419⟩,⟨(R u43 Z2246 43),(R Z6448 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z3099 124),(R (R Z7297 u16 16) u80 80),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4690 u127 127),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5443,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R Z2484 u80 80),Z6807,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3500,(R (R Z7381 u16 16) u80 80),Z3500,Z3500⟩⟩,⟨⟨Z1000,(R Z4854 u8 8),Z1000,Z1000⟩,⟨Z1888,Z5683,Z1888,Z1888⟩,⟨(R Z2652 u60 60),(R (R Z6947 u70 70) u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3769,(R Z7502 u88 88),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4192,Z7708,(R u65 Z118 65)⟩,⟨Z1293,Z5023,Z1293,Z1293⟩,⟨Z2100,(R Z5984 u88 88),Z2100,Z2100⟩,⟨Z2880,(R Z7216 u74 74),Z2880,Z2880⟩⟩,⟨⟨Z386,Z4525,Z386,Z386⟩,⟨(R Z1460 u90 90),Z5286,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u45 Z2301 45),Z6622,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u62 (R Z3182 u30 30) 62) u64 64),(R (R Z7318 u16 16) u80 80),(R (R u62 (R Z3182 u30 30) 62) u64 64),(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4742 u8 8),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5465,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2516 113),Z6843,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3589,Z7406,Z3589,Z3589⟩⟩,⟨⟨Z1030,(R Z4878 u8 8),Z1030,Z1030⟩,⟨Z1962,(R Z5716 u127 127),Z1962,Z1962⟩,⟨(R u49 Z2694 49),(R (R Z6974 u70 70) u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3830,(R Z7568 u88 88),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4250 u127 127),(R Z7733 u30 30),(R Z167 u8 8)⟩,⟨(R u26 Z1327 26),(R Z5053 u127 127),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R Z2205 u74 74),(R (R Z6232 u64 64) u74 74),(R Z2205 u74 74),(R Z2205 u74 74)⟩,⟨Z2946,(R Z7238 u74 74),Z2946,Z2946⟩⟩,⟨⟨(R u43 Z522 43),Z4564,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1516,Z5317,Z1516,Z1516⟩,⟨(R u109 Z2325 109),(R Z6727 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3322,(R (R (R Z7340 u16 16) u80 80) u88 88),Z3322,Z3322⟩⟩,⟨⟨(R u26 Z894 26),(R Z4779 u8 8),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1779,(R Z5487 u127 127),Z1779,Z1779⟩,⟨(R u113 Z2549 113),(R Z6880 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3641,Z7434,Z3641,Z3641⟩⟩,⟨⟨(R u87 Z1072 87),Z4927,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2017,(R Z5742 u127 127),Z2017,Z2017⟩,⟨Z2757,(R (R Z7000 u64 64) u70 70),Z2757,Z2757⟩,⟨Z3883,(R (R Z7604 u30 30) u64 64),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4010 u8 8),(R Z7648 u88 88),(R u65 Z26 65)⟩,⟨(R (R Z1142 u70 70) u88 88),Z4959,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z2060,Z5775,Z2060,Z2060⟩,⟨Z2816,Z7123,Z2816,Z2816⟩⟩,⟨⟨Z193,Z4337,Z7806,Z193⟩,⟨Z1400,Z5250,Z1400,Z1400⟩,⟨(R u107 Z2233 107),Z6350,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 Z3083 124),(R Z7281 u74 74),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z599,Z4630,Z599,Z599⟩,⟨(R u87 Z1603 87),Z5377,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6779,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3439,(R (R (R Z7362 u16 16) u30 30) u80 80),Z3439,Z3439⟩⟩,⟨⟨Z986,(R Z4840 u8 8),Z986,Z986⟩,⟨Z1867,Z5665,Z1867,Z1867⟩,⟨(R u113 Z2613 113),(R (R (R Z6927 u16 16) u70 70) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3733,Z7466,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4080,(R Z7683 u88 88),(R u1 Z43 1)⟩,⟨(R (R u87 Z1199 87) u88 88),Z5006,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2088,(R Z5831 u127 127),Z2088,Z2088⟩,⟨Z2859,(R (R (R (R Z7187 u16 16) u64 64) u74 74) u80 80),Z2859,Z2859⟩⟩,⟨⟨Z328,Z4495,(R Z7842 u64 64),Z328⟩,⟨(R u26 Z1427 26),Z5270,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2269 107),(R (R Z6492 u64 64) u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 Z3103 124),(R (R Z7301 u16 16) u80 80),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u109 Z659 109),Z4695,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1652,Z5447,Z1652,Z1652⟩,⟨(R u49 Z2495 49),(R Z6819 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3517,(R (R (R Z7387 u16 16) u64 64) u80 80),Z3517,Z3517⟩⟩,⟨⟨Z1004,(R Z4860 u8 8),Z1004,Z1004⟩,⟨(R u45 Z1904 45),Z5693,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u124 Z2662 124),(R Z6960 u70 70),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3793,Z7512,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4208,Z7713,(R u65 Z128 65)⟩,⟨(R Z1304 u90 90),Z5030,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6008,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2889 u88 88),(R Z7223 u74 74),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z4532,(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R Z1488 u30 30),Z5292,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u45 Z2310 45),(R Z6672 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3234 u64 64),(R (R Z7325 u16 16) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4746 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1743,Z5469,Z1743,Z1743⟩,⟨(R u113 Z2520 113),Z6858,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3613,Z7415,Z3613,Z3613⟩⟩,⟨⟨(R Z1037 u88 88),(R Z4884 u8 8),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1981,(R Z5724 u127 127),Z1981,Z1981⟩,⟨(R u113 Z2714 113),(R (R Z6980 u70 70) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3866,(R Z7573 u88 88),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z176,Z4272,(R Z7747 u64 64),Z176⟩,⟨Z1365,Z5202,Z1365,Z1365⟩,⟨(R u43 Z2213 43),(R (R (R Z6257 u16 16) u30 30) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 Z2975 124),(R Z7244 u74 74),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u107 Z547 107),Z4572,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u78 Z1559 78),Z5321,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2330 45),(R Z6751 u74 74),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3337,(R (R (R Z7344 u16 16) u30 30) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z925,(R Z4789 u8 8),Z925,Z925⟩,⟨(R u43 Z1789 43),(R Z5493 u127 127),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2553 113),(R (R (R Z6905 u70 70) u74 74) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3658,Z7442,Z3658,Z3658⟩⟩,⟨⟨Z1093,Z4933,Z1093,Z1093⟩,⟨Z2022,Z5753,Z2022,Z2022⟩,⟨Z2772,(R Z7012 u70 70),Z2772,Z2772⟩,⟨Z3906,Z7618,Z3906,Z3906⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3974 u8 8),(R Z7632 u64 64),(R u1 Z4 1)⟩,⟨Z1101,Z4943,Z1101,Z1101⟩,⟨Z2044,(R Z5760 u127 127),Z2044,Z2044⟩,⟨(R Z2782 u126 126),(R Z7025 u70 70),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z182,Z4294,Z7760,Z182⟩,⟨Z1383,Z5212,Z1383,Z1383⟩,⟨(R u43 Z2221 43),(R (R Z6278 u16 16) u80 80),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u43 Z3016 43),(R Z7253 u74 74),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u107 Z557 107),Z4592,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1576,Z5353,Z1576,Z1576⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6765 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3357,(R (R Z7349 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R Z934 u90 90),(R Z4801 u8 8),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1833,(R Z5502 u127 127),Z1833,Z1833⟩,⟨(R u113 Z2558 113),(R (R Z6912 u70 70) u74 74),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3682,Z7448,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4027 u8 8),(R (R Z7656 u30 30) u88 88),(R u65 Z31 65)⟩,⟨(R u87 Z1187 87),Z4991,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2077,Z5790,Z2077,Z2077⟩,⟨(R Z2834 u127 127),(R (R (R Z7175 u16 16) u74 74) u80 80),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4368 u127 127),Z7813,(R u65 Z239 65)⟩,⟨Z1410,(R Z5257 u127 127),Z1410,Z1410⟩,⟨(R u107 Z2238 107),Z6410,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 Z3091 124),(R Z7288 u74 74),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z616 u80 80),Z4652,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u87 Z1612 87),Z5391,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R Z2457 u16 16),Z6788,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3467,(R (R Z7373 u16 16) u80 80),Z3467,Z3467⟩⟩,⟨⟨Z993,(R Z4845 u8 8),Z993,Z993⟩,⟨Z1878,Z5673,Z1878,Z1878⟩,⟨Z2628,(R Z6935 u70 70),Z2628,Z2628⟩,⟨Z3759,(R Z7478 u64 64),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u74 74),Z4096,Z7689,(R (R Z87 u70 70) u74 74)⟩,⟨(R (R Z1222 u8 8) u23 23),Z5013,(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,⟨Z2093,(R Z5856 u127 127),Z2093,Z2093⟩,⟨Z2867,(R Z7196 u74 74),Z2867,Z2867⟩⟩,⟨⟨(R u87 Z336 87),(R Z4512 u127 127),(R Z7851 u64 64),(R u87 Z336 87)⟩,⟨Z1447,Z5277,Z1447,Z1447⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6544,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u45 Z3121 45),(R (R Z7307 u16 16) u80 80),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R Z4720 u127 127),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨(R Z1674 u80 80),Z5454,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2509 113),Z6832,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3545,(R (R Z7392 u16 16) u80 80),Z3545,Z3545⟩⟩,⟨⟨Z1009,(R (R Z4867 u8 8) u127 127),Z1009,Z1009⟩,⟨(R u109 Z1931 109),(R Z5704 u127 127),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u124 Z2672 124),(R Z6966 u70 70),(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z3810,(R Z7551 u64 64),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z151,Z4224,(R Z7722 u64 64),Z151⟩,⟨(R u26 Z1311 26),Z5038,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2176,(R (R Z6100 u64 64) u70 70),Z2176,Z2176⟩,⟨(R u49 Z2902 49),(R (R Z7231 u74 74) u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z449 65),Z4537,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1497,Z5299,Z1497,Z1497⟩,⟨(R u109 Z2315 109),(R Z6717 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3308 124),(R (R (R Z7332 u16 16) u80 80) u88 88),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4772 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1768,Z5476,Z1768,Z1768⟩,⟨(R u49 Z2525 49),Z6869,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3618,(R (R Z7425 u30 30) u88 88),Z3618,Z3618⟩⟩,⟨⟨Z1042,(R Z4894 u8 8),Z1042,Z1042⟩,⟨(R Z1992 u70 70),(R Z5731 u127 127),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u113 Z2726 113),(R Z6987 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3876,Z7583,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3988 u8 8),(R Z7638 u88 88),(R u65 Z19 65)⟩,⟨Z1108,Z4947,Z1108,Z1108⟩,⟨Z2049,Z5764,Z2049,Z2049⟩,⟨Z2787,(R (R Z7030 u64 64) u70 70),Z2787,Z2787⟩⟩,⟨⟨Z186,(R Z4312 u127 127),(R Z7765 u64 64),Z186⟩,⟨Z1391,Z5216,Z1391,Z1391⟩,⟨(R u43 Z2225 43),Z6298,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7263 u30 30) u74 74),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z567,Z4604,Z567,Z567⟩,⟨Z1584,(R Z5362 u127 127),Z1584,Z1584⟩,⟨(R u109 Z2360 109),(R (R Z6769 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3375,(R (R Z7354 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z960,(R Z4806 u8 8),Z960,Z960⟩,⟨Z1853,Z5656,Z1853,Z1853⟩,⟨(R u49 Z2579 49),(R (R (R Z6917 u16 16) u70 70) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3708,(R Z7457 u30 30),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4048 u8 8) u127 127),(R (R Z7666 u64 64) u88 88),(R u1 Z36 1)⟩,⟨(R u87 Z1191 87),Z4996,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2081,(R Z5813 u127 127),Z2081,Z2081⟩,⟨Z2844,(R (R (R (R Z7179 u16 16) u30 30) u74 74) u80 80),Z2844,Z2844⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z4480,(R Z7822 u64 64),(R (R Z271 u8 8) u14 14)⟩,⟨(R u26 Z1414 26),Z5261,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2242,Z6434,Z2242,Z2242⟩,⟨(R u124 Z3096 124),(R (R Z7294 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u45 Z633 45),Z4675,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1630,Z5408,Z1630,Z1630⟩,⟨Z2478,Z6800,Z2478,Z2478⟩,⟨Z3495,(R (R Z7377 u16 16) u80 80),Z3495,Z3495⟩⟩,⟨⟨Z997,(R Z4851 u8 8),Z997,Z997⟩,⟨Z1885,Z5680,Z1885,Z1885⟩,⟨(R Z2649 u60 60),(R Z6944 u70 70),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3763,(R Z7488 u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4108,(R Z7696 u64 64),(R u65 Z115 65)⟩,⟨(R u26 Z1255 26),Z5017,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2097,Z5970,Z2097,Z2097⟩,⟨Z2874,(R Z7205 u74 74),Z2874,Z2874⟩⟩,⟨⟨(R u87 Z345 87),Z4516,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u124 Z1457 124),Z5281,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6560,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R (R u62 Z3179 62) u64 64),(R (R Z7314 u16 16) u80 80),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4739 u8 8),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1678,Z5460,Z1678,Z1678⟩,⟨(R u113 Z2513 113),Z6836,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3569,(R Z7399 u88 88),Z3569,Z3569⟩⟩,⟨⟨Z1023,(R Z4871 u8 8),Z1023,Z1023⟩,⟨Z1956,Z5711,Z1956,Z1956⟩,⟨Z2681,(R (R Z6971 u70 70) u88 88),Z2681,Z2681⟩,⟨Z3823,(R Z7560 u64 64),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4234,Z7728,(R Z164 u8 8)⟩,⟨(R u26 Z1321 26),(R Z5046 u127 127),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2202,(R Z6208 u74 74),Z2202,Z2202⟩,⟨(R u113 Z2934 113),(R (R Z7235 u74 74) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4552 u127 127),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1501,(R Z5309 u127 127),Z1501,Z1501⟩,⟨(R u109 Z2321 109),(R Z6723 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3319,(R (R (R Z7337 u16 16) u80 80) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4776 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1774,Z5482,Z1774,Z1774⟩,⟨(R u49 Z2529 49),(R Z6873 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3633,(R Z7430 u88 88),Z3633,Z3633⟩⟩,⟨⟨Z1067,Z4922,Z1067,Z1067⟩,⟨Z2006,(R Z5737 u127 127),Z2006,Z2006⟩,⟨(R u62 Z2749 62),(R Z6995 u70 70),(R u62 Z2749 62),(R u62 Z2749 62)⟩,⟨Z3880,Z7595,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3992 u8 8),(R (R Z7642 u64 64) u88 88),(R u65 Z23 65)⟩,⟨Z1128,Z4956,Z1128,Z1128⟩,⟨Z2054,Z5770,Z2054,Z2054⟩,⟨Z2801,(R Z7049 u74 74),Z2801,Z2801⟩⟩,⟨⟨Z190,Z4331,(R Z7773 u30 30),Z190⟩,⟨Z1397,Z5247,Z1397,Z1397⟩,⟨(R u107 Z2229 107),Z6330,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3045 107),(R (R Z7271 u64 64) u74 74),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z588 u16 16),Z4624,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1599,Z5374,Z1599,Z1599⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6775 u16 16) u80 80),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3432,(R (R Z7358 u16 16) u80 80),Z3432,Z3432⟩⟩,⟨⟨(R u87 Z979 87),(R (R Z4812 u8 8) u127 127),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1862,(R Z5662 u127 127),Z1862,Z1862⟩,⟨(R u113 Z2604 113),(R (R (R Z6922 u16 16) u70 70) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3716,Z7463,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4064,(R (R Z7677 u64 64) u88 88),(R u1 Z40 1)⟩,⟨(R (R u87 Z1196 87) u88 88),Z5002,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2085,Z5824,Z2085,Z2085⟩,⟨Z2852,(R (R (R Z7183 u16 16) u74 74) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z315,Z4492,(R Z7836 u64 64),Z315⟩,⟨Z1421,(R Z5267 u127 127),Z1421,Z1421⟩,⟨(R u43 Z2247 43),(R Z6456 u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z3100 124),(R (R (R Z7298 u16 16) u30 30) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4692 u127 127),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5444,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R Z2486 u80 80),Z6812,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3501,(R (R (R Z7382 u16 16) u64 64) u80 80),Z3501,Z3501⟩⟩,⟨⟨Z1001,(R Z4855 u8 8),Z1001,Z1001⟩,⟨Z1889,(R Z5686 u127 127),Z1889,Z1889⟩,⟨(R Z2653 u60 60),(R Z6954 u70 70),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3771,(R Z7507 u88 88),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4194,Z7710,(R u65 Z125 65)⟩,⟨Z1296,Z5025,Z1296,Z1296⟩,⟨Z2101,Z5988,Z2101,Z2101⟩,⟨Z2883,(R Z7217 u74 74),Z2883,Z2883⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z4527,(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1466,Z5287,Z1466,Z1466⟩,⟨(R u45 Z2306 45),(R Z6626 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u62 (R Z3183 u30 30) 62),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u62 (R Z3183 u30 30) 62),(R u62 (R Z3183 u30 30) 62)⟩⟩,⟨⟨Z750,(R Z4743 u8 8),Z750,Z750⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5466,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2517 113),(R Z6847 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3591,Z7412,Z3591,Z3591⟩⟩,⟨⟨Z1031,(R Z4879 u8 8),Z1031,Z1031⟩,⟨Z1964,Z5718,Z1964,Z1964⟩,⟨(R u113 Z2708 113),(R (R Z6975 u70 70) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3854,(R (R Z7569 u30 30) u88 88),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z172,(R Z4252 u127 127),(R Z7739 u30 30),Z172⟩,⟨(R (R u26 Z1330 26) u30 30),Z5193,(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R Z2206 u74 74),(R (R Z6238 u16 16) u80 80),(R Z2206 u74 74),(R Z2206 u74 74)⟩,⟨(R u62 (R u26 Z2953 26) 62),(R Z7241 u74 74),(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨(R u43 Z531 43),Z4566,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1518,Z5318,Z1518,Z1518⟩,⟨(R u109 Z2326 109),(R (R Z6730 u64 64) u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3325,(R (R (R Z7341 u16 16) u80 80) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z906,(R Z4780 u8 8),Z906,Z906⟩,⟨Z1780,Z5488,Z1780,Z1780⟩,⟨(R u113 Z2550 113),(R (R (R (R Z6901 u16 16) u70 70) u74 74) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3652,(R Z7435 u30 30),Z3652,Z3652⟩⟩,⟨⟨Z1077,Z4929,Z1077,Z1077⟩,⟨Z2018,Z5743,Z2018,Z2018⟩,⟨Z2763,(R (R Z7005 u30 30) u70 70),Z2763,Z2763⟩,⟨Z3884,Z7609,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4012 u8 8),(R Z7649 u88 88),(R u65 Z27 65)⟩,⟨(R (R Z1144 u70 70) u88 88),Z4960,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2061,(R Z5778 u127 127),Z2061,Z2061⟩,⟨(R u87 Z2817 87),Z7124,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u1 Z195 1),Z4338,Z7808,(R u1 Z195 1)⟩,⟨Z1403,Z5251,Z1403,Z1403⟩,⟨(R u107 Z2234 107),(R Z6356 u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z3085 124),(R (R Z7282 u64 64) u74 74),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4632,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨Z1604,Z5378,Z1604,Z1604⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6781 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3460,(R (R (R Z7366 u16 16) u30 30) u80 80),Z3460,Z3460⟩⟩,⟨⟨Z989,(R Z4841 u8 8),Z989,Z989⟩,⟨Z1870,Z5666,Z1870,Z1870⟩,⟨(R u113 Z2614 113),(R (R (R Z6928 u16 16) u70 70) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3735,(R Z7467 u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4082,(R (R Z7684 u64 64) u88 88),(R u1 Z44 1)⟩,⟨Z1212,Z5007,Z1212,Z1212⟩,⟨Z2089,(R Z5834 u127 127),Z2089,Z2089⟩,⟨(R Z2861 u64 64),(R Z7189 u74 74),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u87 Z329 87),Z4496,Z7843,(R u87 Z329 87)⟩,⟨Z1430,Z5271,Z1430,Z1430⟩,⟨(R u107 Z2270 107),Z6501,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 Z3104 124),(R (R Z7302 u16 16) u80 80),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u109 Z660 109),Z4696,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1655,Z5448,Z1655,Z1655⟩,⟨(R u49 Z2505 49),(R Z6823 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3519,(R (R Z7388 u16 16) u80 80),Z3519,Z3519⟩⟩,⟨⟨Z1005,(R Z4861 u8 8),Z1005,Z1005⟩,⟨(R u109 Z1918 109),Z5694,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u124 Z2663 124),(R Z6961 u70 70),(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3794,Z7518,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4212,Z7714,(R u65 Z130 65)⟩,⟨(R Z1305 u90 90),Z5031,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6010,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2890 u88 88),(R Z7225 u74 74),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4533,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R Z1489 u30 30),Z5293,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2311 45),(R Z6708 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3235 u64 64),(R (R Z7327 u16 16) u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4747 u8 8),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1745,(R Z5472 u127 127),Z1745,Z1745⟩,⟨(R u113 Z2521 113),Z6859,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3614,Z7421,Z3614,Z3614⟩⟩,⟨⟨(R Z1038 u88 88),(R (R Z4888 u8 8) u127 127),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1983,Z5725,Z1983,Z1983⟩,⟨(R u113 Z2718 113),(R (R (R Z6981 u64 64) u70 70) u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3868,(R Z7576 u88 88),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z178,Z4274,(R Z7753 u64 64),Z178⟩,⟨Z1367,Z5203,Z1367,Z1367⟩,⟨(R u43 Z2214 43),(R (R Z6262 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z2986 124),(R Z7246 u74 74),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u107 Z548 107),Z4574,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1567 u90 90) u126 126),Z5322,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u45 Z2331 45),(R (R Z6752 u74 74) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3339,(R (R Z7345 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R Z930 u90 90),(R Z4793 u8 8),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u107 Z1815 107),Z5494,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2554 113),(R (R Z6906 u70 70) u74 74),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3671,(R Z7443 u64 64),Z3671,Z3671⟩⟩,⟨⟨Z1095,(R Z4936 u127 127),Z1095,Z1095⟩,⟨Z2028,Z5754,Z2028,Z2028⟩,⟨Z2773,(R Z7013 u70 70),Z2773,Z2773⟩,⟨Z3910,(R Z7622 u64 64),Z3910,Z3910⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3976 u8 8),(R Z7633 u88 88),(R u1 Z8 1)⟩,⟨Z1102,Z4944,Z1102,Z1102⟩,⟨Z2046,Z5761,Z2046,Z2046⟩,⟨(R Z2784 u126 126),(R (R Z7026 u64 64) u70 70),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z183,Z4296,(R Z7762 u64 64),Z183⟩,⟨Z1387,Z5213,Z1387,Z1387⟩,⟨(R u43 Z2222 43),(R (R Z6286 u16 16) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3018 43),(R Z7255 u74 74),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z558 107),Z4594,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1578,Z5357,Z1578,Z1578⟩,⟨(R u109 Z2356 109),(R (R Z6766 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3359,(R (R Z7351 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z957 u23 23),(R Z4803 u8 8),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1837,(R Z5505 u127 127),Z1837,Z1837⟩,⟨Z2574,(R (R Z6913 u70 70) u74 74),Z2574,Z2574⟩,⟨Z3684,Z7449,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4030 u8 8),(R (R (R Z7659 u30 30) u64 64) u88 88),(R u65 Z32 65)⟩,⟨(R u87 Z1188 87),Z4992,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2078,Z5796,Z2078,Z2078⟩,⟨Z2840,(R (R (R (R Z7176 u16 16) u74 74) u80 80) u88 88),Z2840,Z2840⟩⟩,⟨⟨(R Z244 u70 70),Z4472,(R Z7814 u64 64),(R Z244 u70 70)⟩,⟨Z1411,Z5258,Z1411,Z1411⟩,⟨(R u107 Z2239 107),Z6412,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z3093 124),(R (R Z7289 u64 64) u74 74),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R Z617 u74 74) u80 80),Z4656,(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,⟨(R u87 Z1615 87),Z5397,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6792 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3488,(R (R Z7374 u16 16) u80 80),Z3488,Z3488⟩⟩,⟨⟨Z994,(R (R Z4848 u8 8) u127 127),Z994,Z994⟩,⟨Z1879,Z5675,Z1879,Z1879⟩,⟨Z2634,(R Z6936 u70 70),Z2634,Z2634⟩,⟨Z3760,(R Z7482 u64 64),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4100,Z7691,(R u1 Z89 1)⟩,⟨(R Z1223 u23 23),Z5014,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2094,(R Z5859 u127 127),Z2094,Z2094⟩,⟨Z2868,(R Z7198 u74 74),Z2868,Z2868⟩⟩,⟨⟨(R u87 Z340 87),Z4513,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u124 Z1448 124),Z5278,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u107 Z2275 107),Z6548,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u109 Z3150 109),(R (R (R Z7308 u16 16) u80 80) u88 88),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u78 (R (R Z722 u70 70) u74 74) 78),(R Z4734 u8 8),(R u78 (R (R Z722 u70 70) u74 74) 78),(R u78 (R (R Z722 u70 70) u74 74) 78)⟩,⟨(R (R Z1675 u80 80) u88 88),Z5455,(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u113 Z2510 113),Z6833,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3546,(R (R Z7393 u16 16) u80 80),Z3546,Z3546⟩⟩,⟨⟨Z1017,(R Z4868 u8 8),Z1017,Z1017⟩,⟨Z1939,Z5708,Z1939,Z1939⟩,⟨Z2673,(R Z6967 u70 70),Z2673,Z2673⟩,⟨Z3816,Z7552,Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z156,Z4228,Z7723,Z156⟩,⟨(R u26 Z1315 26),(R Z5041 u127 127),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2177,(R (R (R Z6170 u16 16) u74 74) u80 80),Z2177,Z2177⟩,⟨(R u113 Z2921 113),(R (R Z7232 u74 74) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z455 u74 74),Z4539,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1498,(R Z5302 u127 127),Z1498,Z1498⟩,⟨(R u109 Z2317 109),(R Z6718 u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3309 124),(R (R (R Z7333 u16 16) u80 80) u88 88),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4773 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1769,Z5477,Z1769,Z1769⟩,⟨(R u49 Z2526 49),Z6870,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3619,(R Z7426 u88 88),Z3619,Z3619⟩⟩,⟨⟨(R Z1063 u23 23),(R (R Z4897 u8 8) u127 127),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R Z1993 u70 70),Z5732,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2731,(R Z6988 u70 70),Z2731,Z2731⟩,⟨Z3877,Z7584,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3989 u8 8),(R Z7639 u88 88),(R u65 Z20 65)⟩,⟨Z1111,(R Z4951 u127 127),Z1111,Z1111⟩,⟨Z2050,(R Z5767 u127 127),Z2050,Z2050⟩,⟨Z2790,(R Z7032 u70 70),Z2790,Z2790⟩⟩,⟨⟨Z187,Z4324,(R Z7768 u64 64),Z187⟩,⟨Z1392,Z5217,Z1392,Z1392⟩,⟨(R u107 Z2226 107),(R Z6304 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R (R Z7264 u30 30) u64 64) u74 74),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z579,Z4608,Z579,Z579⟩,⟨Z1585,Z5363,Z1585,Z1585⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z6772 u16 16) u80 80),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3378,(R (R Z7355 u16 16) u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u87 Z967 87),(R Z4807 u8 8),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1856,Z5657,Z1856,Z1856⟩,⟨(R u49 Z2588 49),(R (R (R Z6918 u16 16) u70 70) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3710,(R Z7459 u30 30),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4054,(R Z7669 u88 88),(R u1 Z37 1)⟩,⟨(R u87 Z1193 87),Z4997,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2082,Z5817,Z2082,Z2082⟩,⟨Z2846,(R (R (R Z7180 u16 16) u74 74) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R Z272 u14 14),Z4482,(R Z7826 u64 64),(R Z272 u14 14)⟩,⟨(R u26 Z1416 26),Z5262,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u43 Z2243 43),Z6442,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z3097 124),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u45 Z634 45),Z4676,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z5411 u127 127),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨Z2482,Z6801,Z2482,Z2482⟩,⟨Z3496,(R (R Z7378 u16 16) u80 80),Z3496,Z3496⟩⟩,⟨⟨Z998,(R Z4852 u8 8),Z998,Z998⟩,⟨Z1886,Z5681,Z1886,Z1886⟩,⟨(R Z2650 u60 60),(R (R Z6945 u64 64) u70 70),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3764,(R Z7489 u88 88),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4118 u127 127),(R Z7703 u30 30),(R u65 Z116 65)⟩,⟨(R u26 Z1258 26),(R Z5020 u127 127),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2098,Z5972,Z2098,Z2098⟩,⟨Z2877,(R Z7209 u74 74),Z2877,Z2877⟩⟩,⟨⟨(R u87 Z346 87),Z4520,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u124 Z1458 124),(R Z5284 u127 127),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2299 45),(R Z6568 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u62 (R Z3180 u30 30) 62) u64 64),(R (R Z7315 u16 16) u80 80),(R (R u62 (R Z3180 u30 30) 62) u64 64),(R (R u62 (R Z3180 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4740 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5463 u127 127),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2514 113),(R Z6839 u30 30),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3572,Z7401,Z3572,Z3572⟩⟩,⟨⟨Z1025,(R Z4872 u8 8),Z1025,Z1025⟩,⟨Z1959,Z5712,Z1959,Z1959⟩,⟨(R u49 Z2682 49),(R (R Z6972 u70 70) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3826,(R Z7563 u64 64),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z165,Z4236,(R Z7729 u64 64),Z165⟩,⟨(R u26 Z1322 26),Z5047,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R Z2203 u74 74),(R Z6212 u74 74),(R Z2203 u74 74),(R Z2203 u74 74)⟩,⟨(R u113 Z2937 113),(R (R Z7236 u74 74) u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z512,Z4556,Z512,Z512⟩,⟨Z1503,Z5315,Z1503,Z1503⟩,⟨(R u109 Z2322 109),(R Z6725 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3320,(R (R (R Z7338 u16 16) u80 80) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4777 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1775,Z5483,Z1775,Z1775⟩,⟨(R u49 Z2530 49),Z6874,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3635,(R Z7432 u88 88),Z3635,Z3635⟩⟩,⟨⟨(R u87 Z1070 87),Z4925,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2012,Z5738,Z2012,Z2012⟩,⟨Z2750,(R Z6997 u70 70),Z2750,Z2750⟩,⟨Z3881,(R Z7596 u64 64),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4004 u8 8),(R Z7646 u88 88),(R u65 Z24 65)⟩,⟨Z1130,Z4957,Z1130,Z1130⟩,⟨Z2055,(R Z5773 u127 127),Z2055,Z2055⟩,⟨Z2804,(R Z7081 u64 64),Z2804,Z2804⟩⟩,⟨⟨Z191,Z4332,(R (R Z7775 u30 30) u64 64),Z191⟩,⟨Z1398,Z5248,Z1398,Z1398⟩,⟨(R u107 Z2230 107),Z6332,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 Z3079 124),(R Z7274 u74 74),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z590 u16 16),Z4625,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u87 Z1600 87),Z5375,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6777 u16 16) u80 80),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3433,(R (R Z7360 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨(R u87 Z980 87),(R Z4838 u8 8),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1863,Z5663,Z1863,Z1863⟩,⟨(R u113 Z2605 113),(R (R (R (R Z6923 u16 16) u30 30) u70 70) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3719,Z7464,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4074,(R Z7678 u88 88),(R u1 Z41 1)⟩,⟨(R (R u87 Z1197 87) u88 88),Z5004,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2086,(R Z5827 u127 127),Z2086,Z2086⟩,⟨Z2853,(R (R (R Z7184 u16 16) u74 74) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z318,Z4493,(R Z7839 u64 64),Z318⟩,⟨(R u26 Z1424 26),Z5268,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2249 43),(R Z6462 u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 Z3101 124),(R (R Z7299 u16 16) u80 80),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4693,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5445,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2490 49),Z6814,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3505,(R (R Z7383 u16 16) u80 80),Z3505,Z3505⟩⟩,⟨⟨Z1002,(R (R Z4858 u8 8) u127 127),Z1002,Z1002⟩,⟨Z1890,Z5687,Z1890,Z1890⟩,⟨(R Z2654 u60 60),(R Z6955 u70 70),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3773,(R Z7508 u88 88),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4196,(R Z7711 u64 64),(R u65 Z126 65)⟩,⟨(R Z1301 u90 90),(R Z5028 u127 127),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5992,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2887,(R Z7220 u74 74),Z2887,Z2887⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z4529,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1477,Z5288,Z1477,Z1477⟩,⟨(R u45 Z2308 45),(R Z6628 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R u62 (R Z3184 u30 30) 62) u64 64),(R (R (R Z7320 u16 16) u80 80) u88 88),(R (R u62 (R Z3184 u30 30) 62) u64 64),(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4744 u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1731,Z5467,Z1731,Z1731⟩,⟨(R u113 Z2518 113),(R Z6850 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3595,Z7413,Z3595,Z3595⟩⟩,⟨⟨Z1035,(R (R Z4882 u8 8) u127 127),Z1035,Z1035⟩,⟨Z1972,Z5720,Z1972,Z1972⟩,⟨(R u113 Z2712 113),(R (R Z6977 u70 70) u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3855,(R Z7570 u88 88),Z3855,Z3855⟩⟩⟩,⟨⟨⟨Z173,Z4254,Z7741,Z173⟩,⟨Z1360,Z5197,Z1360,Z1360⟩,⟨(R u43 Z2210 43),(R (R (R Z6246 u16 16) u80 80) u88 88),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u62 (R u26 Z2964 26) 62),(R Z7242 u74 74),(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨(R u107 Z542 107),Z4568,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u78 Z1548 78),Z5319,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2328 109),Z6742,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3326,(R (R (R (R Z7342 u16 16) u64 64) u80 80) u88 88),Z3326,Z3326⟩⟩,⟨⟨Z921,(R (R Z4783 u8 8) u127 127),Z921,Z921⟩,⟨Z1781,Z5489,Z1781,Z1781⟩,⟨(R u113 Z2551 113),(R (R Z6902 u70 70) u74 74),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3653,Z7438,Z3653,Z3653⟩⟩,⟨⟨(R u87 Z1083 87),Z4930,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2020,(R Z5746 u127 127),Z2020,Z2020⟩,⟨Z2764,(R (R (R Z7008 u30 30) u64 64) u70 70),Z2764,Z2764⟩,⟨Z3885,Z7614,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4016 u8 8),(R Z7650 u88 88),(R u65 Z28 65)⟩,⟨(R (R Z1145 u70 70) u88 88),Z4961,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2063,Z5779,Z2063,Z2063⟩,⟨(R u87 Z2820 87),(R Z7169 u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u1 Z200 1),Z4340,Z7809,(R u1 Z200 1)⟩,⟨Z1407,Z5252,Z1407,Z1407⟩,⟨(R u107 Z2235 107),Z6384,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z3087 124),(R Z7283 u74 74),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R (R Z613 u74 74) u80 80),Z4636,(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,⟨(R u87 Z1606 87),(R Z5381 u127 127),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6783,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3462,(R (R (R Z7367 u16 16) u30 30) u80 80),Z3462,Z3462⟩⟩,⟨⟨Z990,(R Z4842 u8 8),Z990,Z990⟩,⟨Z1873,Z5667,Z1873,Z1873⟩,⟨(R u113 Z2616 113),(R (R (R Z6930 u16 16) u70 70) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3739,(R Z7473 u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4084,(R (R Z7686 u64 64) u88 88),(R u65 Z64 65)⟩,⟨Z1214,Z5008,Z1214,Z1214⟩,⟨Z2090,(R Z5842 u127 127),Z2090,Z2090⟩,⟨(R Z2862 u64 64),(R (R Z7190 u74 74) u88 88),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u87 Z332 87),Z4498,(R Z7845 u64 64),(R u87 Z332 87)⟩,⟨Z1444,Z5272,Z1444,Z1444⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6502,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3105,(R (R Z7303 u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨(R (R u78 (R (R Z718 u70 70) u74 74) 78) u80 80),(R Z4706 u127 127),(R (R u78 (R (R Z718 u70 70) u74 74) 78) u80 80),(R (R u78 (R (R Z718 u70 70) u74 74) 78) u80 80)⟩,⟨Z1658,Z5449,Z1658,Z1658⟩,⟨(R u113 Z2506 113),(R Z6824 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3521,(R (R Z7389 u16 16) u80 80),Z3521,Z3521⟩⟩,⟨⟨Z1006,(R Z4862 u8 8),Z1006,Z1006⟩,⟨(R u109 Z1924 109),(R Z5697 u127 127),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u124 Z2665 124),(R (R Z6962 u30 30) u70 70),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3795,Z7526,Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z141,Z4214,Z7718,Z141⟩,⟨Z1306,Z5032,Z1306,Z1306⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z6038 u16 16) u70 70) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2891 u88 88),(R (R Z7226 u64 64) u74 74),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z4534,(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R Z1490 u30 30),Z5294,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2312 45),(R Z6712 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3236 u64 64),(R (R Z7328 u16 16) u80 80),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z776,(R (R Z4750 u8 8) u127 127),Z776,Z776⟩,⟨Z1754,Z5473,Z1754,Z1754⟩,⟨Z2522,Z6860,Z2522,Z2522⟩,⟨Z3615,(R Z7422 u64 64),Z3615,Z3615⟩⟩,⟨⟨Z1039,(R Z4889 u8 8),Z1039,Z1039⟩,⟨Z1986,Z5726,Z1986,Z1986⟩,⟨(R u113 Z2719 113),(R Z6982 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3873,(R (R Z7577 u64 64) u88 88),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z179,Z4276,Z7757,Z179⟩,⟨Z1371,(R Z5207 u127 127),Z1371,Z1371⟩,⟨(R u43 Z2216 43),(R (R Z6264 u16 16) u80 80),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R Z7247 u64 64) u74 74),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u107 Z551 107),Z4576,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1572,Z5323,Z1572,Z1572⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6758 u74 74),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3351,(R (R Z7346 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R Z931 u90 90),(R Z4794 u8 8),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u107 Z1818 107),Z5495,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2555 113),(R (R Z6907 u70 70) u74 74),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3672,(R Z7444 u30 30),Z3672,Z3672⟩⟩,⟨⟨Z1096,Z4937,Z1096,Z1096⟩,⟨Z2029,Z5755,Z2029,Z2029⟩,⟨Z2776,(R (R Z7015 u64 64) u70 70),Z2776,Z2776⟩,⟨Z3926,Z7623,Z3926,Z3926⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3982 u8 8),(R Z7636 u88 88),(R u1 Z11 1)⟩,⟨Z1105,Z4945,Z1105,Z1105⟩,⟨Z2047,Z5762,Z2047,Z2047⟩,⟨(R Z2785 u126 126),(R Z7027 u70 70),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z184,Z4300,Z7763,Z184⟩,⟨Z1388,Z5214,Z1388,Z1388⟩,⟨(R u43 Z2223 43),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3019 43),(R (R Z7256 u64 64) u74 74),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z559,Z4596,Z559,Z559⟩,⟨Z1579,Z5358,Z1579,Z1579⟩,⟨(R u109 Z2357 109),(R (R (R Z6767 u16 16) u80 80) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3372,(R (R (R Z7352 u16 16) u64 64) u80 80),Z3372,Z3372⟩⟩,⟨⟨(R Z958 u23 23),(R Z4804 u8 8),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1849,Z5653,Z1849,Z1849⟩,⟨Z2575,(R (R Z6915 u70 70) u74 74),Z2575,Z2575⟩,⟨Z3686,Z7451,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4032 u8 8),(R Z7661 u88 88),(R u65 Z34 65)⟩,⟨(R u87 Z1189 87),Z4994,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2079,(R Z5801 u127 127),Z2079,Z2079⟩,⟨Z2841,(R (R (R Z7177 u16 16) u74 74) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4474,(R Z7816 u64 64),(R (R Z268 u8 8) u14 14)⟩,⟨Z1412,Z5259,Z1412,Z1412⟩,⟨(R u107 Z2240 107),Z6422,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z3094 124),(R (R Z7292 u64 64) u74 74),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z618,(R Z4672 u127 127),Z618,Z618⟩,⟨(R Z1621 u127 127),Z5403,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6794 u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3489,(R (R Z7375 u16 16) u80 80),Z3489,Z3489⟩⟩,⟨⟨Z995,(R Z4849 u8 8),Z995,Z995⟩,⟨Z1882,Z5676,Z1882,Z1882⟩,⟨Z2640,(R (R Z6937 u30 30) u70 70),Z2640,Z2640⟩,⟨Z3761,Z7484,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4102,Z7693,(R u1 Z91 1)⟩,⟨(R (R Z1224 u8 8) u23 23),Z5015,(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,⟨Z2095,(R Z5865 u127 127),Z2095,Z2095⟩,⟨Z2869,(R Z7200 u74 74),Z2869,Z2869⟩⟩,⟨⟨(R u87 Z342 87),Z4514,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u124 Z1449 124),Z5279,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6552,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u109 Z3151 109),(R (R Z7309 u16 16) u80 80),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R (R u78 (R (R Z723 u70 70) u74 74) 78) u80 80),(R Z4735 u8 8),(R (R u78 (R (R Z723 u70 70) u74 74) 78) u80 80),(R (R u78 (R (R Z723 u70 70) u74 74) 78) u80 80)⟩,⟨(R (R Z1676 u80 80) u88 88),Z5458,(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,⟨(R u113 Z2511 113),Z6834,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3547,(R (R (R Z7394 u16 16) u64 64) u80 80),Z3547,Z3547⟩⟩,⟨⟨Z1018,(R Z4869 u8 8),Z1018,Z1018⟩,⟨Z1943,Z5709,Z1943,Z1943⟩,⟨(R u124 Z2674 124),(R Z6969 u70 70),(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3817,Z7555,Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z157,Z4230,Z7724,Z157⟩,⟨(R u26 Z1316 26),Z5042,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2178,(R Z6182 u74 74),Z2178,Z2178⟩,⟨(R u113 Z2924 113),(R (R Z7233 u74 74) u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u26 Z469 26),Z4540,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1499,Z5303,Z1499,Z1499⟩,⟨(R u109 Z2319 109),(R (R Z6719 u70 70) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R (R (R Z7334 u16 16) u30 30) u80 80) u88 88),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4774 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1770,(R Z5480 u127 127),Z1770,Z1770⟩,⟨(R u49 Z2527 49),Z6871,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3620,(R Z7428 u88 88),Z3620,Z3620⟩⟩,⟨⟨(R Z1064 u23 23),(R (R Z4900 u8 8) u127 127),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R Z1994 u70 70),Z5733,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2734,(R Z6990 u70 70),Z2734,Z2734⟩,⟨Z3878,Z7586,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3990 u8 8),(R Z7640 u88 88),(R u65 Z21 65)⟩,⟨Z1114,Z4954,Z1114,Z1114⟩,⟨Z2051,Z5768,Z2051,Z2051⟩,⟨Z2793,(R (R Z7033 u64 64) u70 70),Z2793,Z2793⟩⟩,⟨⟨Z188,Z4329,(R Z7770 u30 30),Z188⟩,⟨Z1394,Z5218,Z1394,Z1394⟩,⟨(R u107 Z2227 107),Z6312,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7266 u74 74),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4618 u127 127),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1588,Z5366,Z1588,Z1588⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z6773 u16 16) u80 80),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3380,(R (R Z7356 u16 16) u80 80),Z3380,Z3380⟩⟩,⟨⟨(R u87 Z969 87),(R Z4808 u8 8),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1858,Z5658,Z1858,Z1858⟩,⟨(R u113 Z2602 113),(R (R (R Z6919 u16 16) u70 70) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3712,(R (R Z7460 u30 30) u64 64),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4056,(R (R Z7672 u64 64) u88 88),(R u1 Z38 1)⟩,⟨(R u87 Z1194 87),Z4998,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2083,(R Z5822 u127 127),Z2083,Z2083⟩,⟨Z2847,(R (R (R Z7181 u16 16) u74 74) u80 80),Z2847,Z2847⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z4484,(R Z7829 u64 64),(R (R Z273 u8 8) u14 14)⟩,⟨Z1418,Z5263,Z1418,Z1418⟩,⟨(R u43 Z2244 43),(R Z6446 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z3098 124),(R (R Z7296 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4680,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z5414 u127 127),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R Z2483 u80 80),(R Z6806 u88 88),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3498,(R (R Z7379 u16 16) u80 80),Z3498,Z3498⟩⟩,⟨⟨Z999,(R Z4853 u8 8),Z999,Z999⟩,⟨Z1887,Z5682,Z1887,Z1887⟩,⟨Z2651,(R Z6946 u70 70),Z2651,Z2651⟩,⟨Z3767,Z7497,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4120 u127 127),(R (R Z7704 u30 30) u64 64),(R u65 Z117 65)⟩,⟨Z1292,Z5021,Z1292,Z1292⟩,⟨Z2099,Z5978,Z2099,Z2099⟩,⟨Z2878,(R (R Z7215 u74 74) u88 88),Z2878,Z2878⟩⟩,⟨⟨Z348,Z4524,Z348,Z348⟩,⟨(R u124 Z1459 124),Z5285,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2300 45),(R Z6570 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R u62 (R Z3181 u30 30) 62) u64 64),(R (R Z7316 u16 16) u80 80),(R (R u62 (R Z3181 u30 30) 62) u64 64),(R (R u62 (R Z3181 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4741 u8 8),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5464,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2515 113),Z6842,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3575,Z7405,Z3575,Z3575⟩⟩,⟨⟨Z1029,(R (R Z4875 u8 8) u127 127),Z1029,Z1029⟩,⟨Z1960,Z5713,Z1960,Z1960⟩,⟨(R u49 Z2688 49),(R (R (R Z6973 u30 30) u70 70) u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3829,(R Z7567 u88 88),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4240,(R Z7732 u64 64),(R Z166 u8 8)⟩,⟨(R u26 Z1323 26),(R Z5050 u127 127),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R Z2204 u74 74),(R Z6216 u74 74),(R Z2204 u74 74),(R Z2204 u74 74)⟩,⟨Z2942,(R (R (R Z7237 u64 64) u74 74) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u43 Z519 43),Z4560,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1515,Z5316,Z1515,Z1515⟩,⟨(R u109 Z2324 109),(R Z6726 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3321,(R (R (R Z7339 u16 16) u80 80) u88 88),Z3321,Z3321⟩⟩,⟨⟨Z883,(R Z4778 u8 8),Z883,Z883⟩,⟨Z1776,Z5484,Z1776,Z1776⟩,⟨(R u49 Z2531 49),Z6878,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3639,(R (R Z7433 u64 64) u88 88),Z3639,Z3639⟩⟩,⟨⟨(R u87 Z1071 87),Z4926,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2015,Z5739,Z2015,Z2015⟩,⟨(R u62 Z2754 62),(R Z6999 u70 70),(R u62 Z2754 62),(R u62 Z2754 62)⟩,⟨Z3882,(R Z7601 u30 30),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4008 u8 8),(R Z7647 u88 88),(R u65 Z25 65)⟩,⟨Z1139,Z4958,Z1139,Z1139⟩,⟨Z2057,Z5774,Z2057,Z2057⟩,⟨(R Z2809 u23 23),(R (R Z7117 u64 64) u88 88),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z192,Z4336,(R (R Z7793 u30 30) u64 64),Z192⟩,⟨Z1399,Z5249,Z1399,Z1399⟩,⟨(R u107 Z2232 107),(R Z6348 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 Z3082 124),(R Z7278 u74 74),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z591 u16 16),Z4627,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1601,Z5376,Z1601,Z1601⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3434,(R (R (R Z7361 u16 16) u64 64) u80 80),Z3434,Z3434⟩⟩,⟨⟨(R u87 Z981 87),(R Z4839 u8 8),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1866,Z5664,Z1866,Z1866⟩,⟨(R u113 Z2612 113),(R (R (R Z6925 u16 16) u70 70) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3722,Z7465,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4076,(R (R Z7681 u64 64) u88 88),(R u1 Z42 1)⟩,⟨(R (R u87 Z1198 87) u88 88),Z5005,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2087,Z5828,Z2087,Z2087⟩,⟨Z2856,(R (R (R Z7186 u16 16) u74 74) u80 80),Z2856,Z2856⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z4494,(R Z7841 u64 64),(R (R Z321 u8 8) u23 23)⟩,⟨(R u26 Z1425 26),Z5269,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u43 Z2251 43),(R Z6476 u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 Z3102 124),(R (R Z7300 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u109 Z657 109),Z4694,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5446,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2491 49),(R Z6818 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3506,(R (R Z7386 u16 16) u80 80),Z3506,Z3506⟩⟩,⟨⟨Z1003,(R Z4859 u8 8),Z1003,Z1003⟩,⟨(R u45 Z1892 45),Z5688,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2659 124),(R (R Z6958 u64 64) u70 70),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3774,(R (R Z7511 u64 64) u88 88),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4206,Z7712,(R u65 Z127 65)⟩,⟨(R Z1302 u90 90),Z5029,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6006,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2888 u88 88),(R Z7222 u74 74),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4531,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R Z1487 u30 30),(R Z5291 u127 127),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u45 Z2309 45),Z6668,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3232 u64 64),(R (R Z7322 u16 16) u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4745 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1742,Z5468,Z1742,Z1742⟩,⟨(R u113 Z2519 113),Z6857,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3596,(R Z7414 u30 30),Z3596,Z3596⟩⟩,⟨⟨(R Z1036 u88 88),(R Z4883 u8 8),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1975,Z5721,Z1975,Z1975⟩,⟨(R u113 Z2713 113),(R (R Z6978 u70 70) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3861,(R Z7571 u88 88),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z175,Z4256,Z7744,Z175⟩,⟨Z1361,Z5198,Z1361,Z1361⟩,⟨(R u43 Z2212 43),(R (R Z6256 u16 16) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u62 (R u26 Z2965 26) 62),(R Z7243 u74 74),(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨(R u107 Z545 107),Z4570,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u78 Z1553 78),Z5320,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨Z2329,(R (R (R Z6748 u16 16) u74 74) u80 80),Z2329,Z2329⟩,⟨Z3328,(R (R Z7343 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z922,(R Z4784 u8 8),Z922,Z922⟩,⟨Z1782,Z5490,Z1782,Z1782⟩,⟨(R u113 Z2552 113),(R (R Z6904 u70 70) u74 74),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3654,Z7440,Z3654,Z3654⟩⟩,⟨⟨(R u87 Z1084 87),Z4932,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z2021,(R Z5749 u127 127),Z2021,Z2021⟩,⟨Z2770,(R Z7010 u70 70),Z2770,Z2770⟩,⟨Z3886,(R Z7617 u64 64),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4020 u8 8),(R (R Z7651 u64 64) u88 88),(R u65 Z29 65)⟩,⟨(R u87 Z1185 87),Z4962,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2066,(R Z5782 u127 127),Z2066,Z2066⟩,⟨(R u87 Z2823 87),(R (R (R Z7173 u16 16) u74 74) u80 80),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u1 Z206 1),Z4352,(R Z7811 u64 64),(R u1 Z206 1)⟩,⟨Z1408,Z5253,Z1408,Z1408⟩,⟨(R u107 Z2236 107),(R Z6402 u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z3089 124),(R Z7284 u74 74),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R (R Z614 u74 74) u80 80),(R Z4646 u127 127),(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,⟨(R u87 Z1609 87),Z5384,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨Z2435,Z6785,Z2435,Z2435⟩,⟨Z3464,(R (R (R Z7368 u16 16) u30 30) u80 80),Z3464,Z3464⟩⟩,⟨⟨Z991,(R Z4843 u8 8),Z991,Z991⟩,⟨Z1876,Z5668,Z1876,Z1876⟩,⟨(R u113 Z2617 113),(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3756,Z7474,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4088,(R (R Z7687 u64 64) u88 88),(R u65 Z65 65)⟩,⟨Z1216,(R Z5011 u127 127),Z1216,Z1216⟩,⟨Z2091,(R Z5846 u127 127),Z2091,Z2091⟩,⟨(R Z2864 u64 64),(R Z7191 u74 74),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u87 Z334 87),Z4500,(R Z7847 u64 64),(R u87 Z334 87)⟩,⟨Z1445,Z5273,Z1445,Z1445⟩,⟨(R u107 Z2272 107),(R Z6532 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R (R Z7305 u16 16) u80 80),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R (R u78 (R (R Z719 u70 70) u74 74) 78) u80 80),(R Z4708 u127 127),(R (R u78 (R (R Z719 u70 70) u74 74) 78) u80 80),(R (R u78 (R (R Z719 u70 70) u74 74) 78) u80 80)⟩,⟨Z1664,Z5450,Z1664,Z1664⟩,⟨(R u113 Z2507 113),(R Z6825 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3524,(R (R Z7390 u16 16) u80 80),Z3524,Z3524⟩⟩,⟨⟨Z1007,(R Z4863 u8 8),Z1007,Z1007⟩,⟨(R u109 Z1925 109),Z5698,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u124 Z2669 124),(R Z6963 u70 70),(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3799,(R Z7530 u64 64),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z149,Z4216,Z7719,Z149⟩,⟨(R u26 Z1309 26),(R Z5035 u127 127),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2155,(R Z6050 u70 70),Z2155,Z2155⟩,⟨(R Z2892 u88 88),(R (R Z7227 u74 74) u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u1 Z414 1),Z4535,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1493,(R Z5297 u127 127),Z1493,Z1493⟩,⟨(R u109 Z2313 109),(R (R Z6714 u70 70) u74 74),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3237,(R (R Z7330 u16 16) u80 80),Z3237,Z3237⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4768 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1755,Z5474,Z1755,Z1755⟩,⟨(R u49 Z2523 49),(R Z6862 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3616,(R Z7423 u88 88),Z3616,Z3616⟩⟩,⟨⟨(R Z1040 u88 88),(R Z4890 u8 8),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1990,Z5727,Z1990,Z1990⟩,⟨(R u113 Z2720 113),(R Z6985 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3874,Z7578,Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z180,Z4280,(R Z7758 u64 64),Z180⟩,⟨Z1381,Z5210,Z1381,Z1381⟩,⟨(R u43 Z2217 43),(R (R Z6266 u16 16) u80 80),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2999,(R Z7249 u74 74),Z2999,Z2999⟩⟩,⟨⟨(R u107 Z554 107),(R Z4586 u127 127),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1573,(R Z5326 u127 127),Z1573,Z1573⟩,⟨(R u45 Z2334 45),(R Z6760 u74 74),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3352,(R (R Z7347 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z932,(R Z4795 u8 8),Z932,Z932⟩,⟨(R u107 Z1819 107),(R Z5498 u127 127),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2556 113),(R (R Z6910 u70 70) u74 74),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3675,Z7445,Z3675,Z3675⟩⟩,⟨⟨Z1098,Z4941,Z1098,Z1098⟩,⟨Z2032,Z5756,Z2032,Z2032⟩,⟨Z2779,(R Z7018 u70 70),Z2779,Z2779⟩,⟨Z3930,Z7628,Z3930,Z3930⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29705 ok29705)
