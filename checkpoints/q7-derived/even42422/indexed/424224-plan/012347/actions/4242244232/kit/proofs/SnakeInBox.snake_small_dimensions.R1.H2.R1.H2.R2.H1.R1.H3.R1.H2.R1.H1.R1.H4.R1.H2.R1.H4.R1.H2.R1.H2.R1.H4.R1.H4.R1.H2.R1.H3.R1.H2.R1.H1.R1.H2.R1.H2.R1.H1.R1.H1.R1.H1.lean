import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s29425 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 201065) (lf 31180509240) (lf 3589)) (node (lf 26147) (lf 12388858357776) (lf 26147) (lf 26147)) (node (lf 20746823) (lf 25813876776) (lf 20746823) (lf 20746823)) (node (lf 61182633) (lf 15972885909516) (lf 61182633) (lf 61182633))) (node (node (lf 4758337232222555140) (lf 99868) (lf 15968195104806) (lf 4758337232222555140)) (node (lf 31182899336) (lf 8948670694709272) (lf 31182899336) (lf 31182899336)) (node (lf 32132402831) (lf 17065547166764) (lf 32132402831) (lf 32132402831)) (node (lf 32943483573) (lf 55408688) (lf 32943483573) (lf 32943483573))) (node (node (lf 27824824975) (lf 13424770706476) (lf 32798468152) (lf 27824824975)) (node (lf 7664323093) (lf 17065010286620) (lf 7664323093) (lf 7664323093)) (node (lf 31765077) (lf 8738255413472308) (lf 31765077) (lf 31765077)) (node (lf 62017) (lf 18274607112) (lf 62017) (lf 62017))) (node (node (lf 48049811) (lf 13770118172736) (lf 48049811) (lf 48049811)) (node (lf 8471209515) (lf 23126890526) (lf 8471209515) (lf 8471209515)) (node (lf 120549) (lf 17070110579770) (lf 120549) (lf 120549)) (node (lf 203057) (lf 12941579013134) (lf 203057) (lf 203057)))) (node (node (node (lf 75403) (lf 202101) (lf 12942121653284) (lf 75403)) (node (lf 30783396517) (lf 13763247902736) (lf 30783396517) (lf 30783396517)) (node (lf 31325523653) (lf 8949222598010920) (lf 31325523653) (lf 31325523653)) (node (lf 8812479994762410) (lf 29974151206) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 7048438653193348) (lf 33328787484) (lf 15965762908202) (lf 7048438653193348)) (node (lf 14641550885) (lf 7471476811786264) (lf 14641550885) (lf 14641550885)) (node (lf 11827525788405776) (lf 28501387316) (lf 11827525788405776) (lf 11827525788405776)) (node (lf 65400503) (lf 29980392504) (lf 65400503) (lf 65400503))) (node (node (lf 10884489741) (lf 99898) (lf 16799277049964) (lf 10884489741)) (node (lf 32930876053) (lf 66649116) (lf 32930876053) (lf 32930876053)) (node (lf 63069) (lf 8950598598168628) (lf 63069) (lf 63069)) (node (lf 201993) (lf 15961199517704) (lf 201993) (lf 201993))) (node (node (lf 21649238665) (lf 17070927179860) (lf 21649238665) (lf 21649238665)) (node (lf 17062723103) (lf 33327476766) (lf 17062723103) (lf 17062723103)) (node (lf 27576869) (lf 8950875086690368) (lf 27576869) (lf 27576869)) (node (lf 210235) (lf 5992633124538388) (lf 210235) (lf 210235)))) (node (node (node (lf 18106885) (lf 213375) (lf 25275953188) (lf 18106885)) (node (lf 8104935117636742) (lf 20426274840) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 53843595) (lf 7191378370007080) (lf 53843595) (lf 53843595)) (node (lf 62772943) (lf 28369307684) (lf 62772943) (lf 62772943))) (node (node (lf 44906123) (lf 13765814292510) (lf 31165804592) (lf 44906123)) (node (lf 12942525941900) (lf 7472301445513240) (lf 12942525941900) (lf 12942525941900)) (node (lf 32939281045) (lf 65073210) (lf 32939281045) (lf 32939281045)) (node (lf 33484826840) (lf 16799286225004) (lf 33484826840) (lf 33484826840))) (node (node (lf 39660179) (lf 13426114986036) (lf 39660179) (lf 39660179)) (node (lf 25683650215) (lf 27669328924) (lf 25683650215) (lf 25683650215)) (node (lf 128715) (lf 14180660311094) (lf 128715) (lf 128715)) (node (lf 214297) (lf 6696319497816076) (lf 214297) (lf 214297))) (node (node (lf 21247108234) (lf 17061789054992) (lf 21247108234) (lf 21247108234)) (node (lf 17071673) (lf 14589757518878) (lf 17071673) (lf 17071673)) (node (lf 60132005) (lf 8953899817431112) (lf 60132005) (lf 60132005)) (node (lf 214345) (lf 25271758868) (lf 214345) (lf 214345)))) (node (node (node (lf 39654023) (lf 42807320) (lf 12942122177574) (lf 39654023)) (node (lf 7661177353) (lf 11565288411160) (lf 7661177353) (lf 7661177353)) (node (lf 29715958413) (lf 45118508) (lf 29715958413) (lf 29715958413)) (node (lf 64874163) (lf 29975142442) (lf 64874163) (lf 64874163))) (node (node (lf 27560059533) (lf 13424501221416) (lf 23911755826) (lf 27560059533)) (node (lf 5516420955310679586) (lf 8953893374980120) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 111303) (lf 53526604) (lf 111303) (lf 111303)) (node (lf 6885977045520137278) (lf 21510529032) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 28628560517) (lf 24470405174) (lf 28628560517) (lf 28628560517)) (node (lf 16255315497) (lf 17482160576540) (lf 16255315497) (lf 16255315497)) (node (lf 49759) (lf 8740317266225206) (lf 49759) (lf 49759)) (node (lf 202021) (lf 16236615331852) (lf 202021) (lf 202021))) (node (node (lf 7821947101064334) (lf 8948394743058448) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 100933) (lf 17475986571294) (lf 100933) (lf 100933)) (node (lf 12674634408839208) (lf 15346490689544) (lf 12674634408839208) (lf 12674634408839208)) (node (lf 218455) (lf 25276006436) (lf 218455) (lf 218455))))) (node (node (node (node (lf 9735) (lf 199021) (lf 31993184366) (lf 9735)) (node (lf 91811) (lf 12526297312272) (lf 91811) (lf 91811)) (node (lf 54365831) (lf 44089384) (lf 54365831) (lf 54365831)) (node (lf 29153899) (lf 15346492262414) (lf 29153899) (lf 29153899))) (node (node (lf 20573393543) (lf 24470383644) (lf 8386959566732326) (lf 20573393543)) (node (lf 10492234943190562) (lf 25809682456) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 16385086164110) (lf 8739766168229932) (lf 16385086164110) (lf 16385086164110)) (node (lf 8742593090398388) (lf 29981968432) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 14177456430730) (lf 14044990838828) (lf 31972696120) (lf 14177456430730)) (node (lf 10844765592773668) (lf 23100676124) (lf 10844765592773668) (lf 10844765592773668)) (node (lf 25473561) (lf 14180391875636) (lf 25473561) (lf 25473561)) (node (lf 199555) (lf 25268613128) (lf 199555) (lf 199555))) (node (node (lf 6414433838244998) (lf 25812582464) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 5660817893911712794) (lf 7048715393062942) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 120551) (lf 17483234322490) (lf 120551) (lf 120551)) (node (lf 199987) (lf 13075775774734) (lf 199987) (lf 199987)))) (node (node (node (lf 99987) (lf 213369) (lf 12254091698212) (lf 99987)) (node (lf 8034428933981316) (lf 8739762410133520) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 31329718921) (lf 12529518537768) (lf 31329718921) (lf 31329718921)) (node (lf 62248653) (lf 58540088) (lf 62248653) (lf 62248653))) (node (node (lf 71179) (lf 13422887981086) (lf 15968196153386) (lf 71179)) (node (lf 14642600461) (lf 7471614250740760) (lf 14642600461) (lf 14642600461)) (node (lf 109267) (lf 47739958) (lf 109267) (lf 109267)) (node (lf 66973367) (lf 29982029892) (lf 66973367) (lf 66973367))) (node (node (lf 19499129481) (lf 52528712) (lf 19499129481) (lf 19499129481)) (node (lf 16791892478100) (lf 14180391872540) (lf 16791892478100) (lf 16791892478100)) (node (lf 6237280849675981850) (lf 7473267276291124) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 199949) (lf 11014211902476) (lf 199949) (lf 199949))) (node (node (lf 14864921996436) (lf 33337176160) (lf 14864921996436) (lf 14864921996436)) (node (lf 17062194719) (lf 7471477617092638) (lf 17062194719) (lf 17062194719)) (node (lf 30722629) (lf 14594324080704) (lf 30722629) (lf 30722629)) (node (lf 220475) (lf 12941312149524) (lf 220475) (lf 220475)))) (node (node (node (lf 51712645) (lf 13421542128656) (lf 16239836557348) (lf 51712645)) (node (lf 7661178405) (lf 21246262296) (lf 7661178405) (lf 7661178405)) (node (lf 105037) (lf 8950596987555880) (lf 105037) (lf 105037)) (node (lf 17486886587598) (lf 15972892200996) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 6047408653) (lf 14590448019486) (lf 26355992624) (lf 6047408653)) (node (lf 16243074877580) (lf 13764321644568) (lf 16243074877580) (lf 16243074877580)) (node (lf 8599858840176788) (lf 28504533056) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 128635) (lf 9639001331720) (lf 128635) (lf 128635))) (node (node (lf 76309) (lf 26219692084) (lf 76309) (lf 76309)) (node (lf 16930540709030) (lf 34124362780) (lf 16930540709030) (lf 16930540709030)) (node (lf 25475669) (lf 7050093003833398) (lf 25475669) (lf 25475669)) (node (lf 215325) (lf 11701114131468) (lf 215325) (lf 215325))) (node (node (lf 19528687039500) (lf 10877019896848) (lf 19528687039500) (lf 19528687039500)) (node (lf 25954187937) (lf 13215371132958) (lf 25954187937) (lf 25954187937)) (node (lf 31247911) (lf 17482160586828) (lf 31247911) (lf 31247911)) (node (lf 210255) (lf 25271771156) (lf 210255) (lf 210255)))) (node (node (node (lf 43851399) (lf 13424765463576) (lf 22301138982) (lf 43851399)) (node (lf 14107828777) (lf 11565298372632) (lf 14107828777) (lf 14107828777)) (node (lf 15145852569740) (lf 33331146796) (lf 15145852569740) (lf 15145852569740)) (node (lf 31779413) (lf 29979923498) (lf 31779413) (lf 31779413))) (node (node (lf 14041896524426) (lf 26216526888) (lf 16243076159538) (lf 14041896524426)) (node (lf 12531150963858) (lf 12390725860380) (lf 12531150963858) (lf 12531150963858)) (node (lf 126675) (lf 54050894) (lf 126675) (lf 126675)) (node (lf 17557085609182) (lf 12941309003784) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 14592728181394) (lf 17479217511478) (lf 14592728181394) (lf 14592728181394)) (node (lf 16257413685) (lf 34124382236) (lf 16257413685) (lf 16257413685)) (node (lf 114383) (lf 13769684058170) (lf 114383) (lf 114383)) (node (lf 197927) (lf 15968188289036) (lf 197927) (lf 197927))) (node (node (lf 7824008685366414) (lf 8948669620967440) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 5840189336398889988) (lf 11842313803816) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 65393383) (lf 29979906056) (lf 65393383) (lf 65393383)) (node (lf 218459) (lf 25276530726) (lf 218459) (lf 218459))))) (node (node (node (node (lf 71301) (lf 209261) (lf 11429459545124) (lf 71301)) (node (lf 5263725831013024772) (lf 19352548368) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 14114132549) (lf 12392069621800) (lf 14114132549) (lf 14114132549)) (node (lf 65919723) (lf 28369296398) (lf 65919723) (lf 65919723))) (node (node (lf 20573393541) (lf 25812566044) (lf 25277521962) (lf 20573393541)) (node (lf 16103487915146) (lf 28494047256) (lf 16103487915146) (lf 16103487915146)) (node (lf 10892384785) (lf 17065547186220) (lf 10892384785) (lf 10892384785)) (node (lf 33354359) (lf 32002333744) (lf 33354359) (lf 33354359))) (node (node (lf 2285640201) (lf 17065558470700) (lf 26355998788) (lf 2285640201)) (node (lf 25414690453) (lf 29724) (lf 25414690453) (lf 25414690453)) (node (lf 56994505) (lf 7050092735397940) (lf 56994505) (lf 56994505)) (node (lf 203659) (lf 16785836371976) (lf 203659) (lf 203659))) (node (node (lf 9855475836790792) (lf 17480969944128) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 49637548) (lf 11840981587998) (lf 49637548) (lf 49637548)) (node (lf 120515) (lf 7191381591232576) (lf 120515) (lf 120515)) (node (lf 214325) (lf 13075775778830) (lf 214325) (lf 214325)))) (node (node (node (lf 5509637) (lf 201607) (lf 22032703524) (lf 5509637)) (node (lf 10347921624810502) (lf 17474107523088) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 8177644761352328) (lf 22573773864) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 62245549) (lf 29982015556) (lf 62245549) (lf 62245549))) (node (node (lf 11279883) (lf 51199006) (lf 8316591358901290) (lf 11279883)) (node (lf 31855040165) (lf 13214557434904) (lf 31855040165) (lf 31855040165)) (node (lf 109141) (lf 47759414) (lf 109141) (lf 109141)) (node (lf 31779385) (lf 31733938284) (lf 31779385) (lf 31779385))) (node (node (lf 11014615144584) (lf 55674452) (lf 11014615144584) (lf 11014615144584)) (node (lf 7664854567) (lf 24442858524) (lf 7664854567) (lf 7664854567)) (node (lf 128733) (lf 8740316997789748) (lf 128733) (lf 128733)) (node (lf 206095) (lf 11703822603276) (lf 206095) (lf 206095))) (node (node (lf 79387) (lf 10464712994832) (lf 79387) (lf 79387)) (node (lf 34275683999) (lf 12528166399006) (lf 34275683999) (lf 34275683999)) (node (lf 64344805) (lf 8953898743689280) (lf 64344805) (lf 64344805)) (node (lf 198981) (lf 11702187873300) (lf 198981) (lf 198981)))) (node (node (node (lf 43330181) (lf 13424763366416) (lf 25275965476) (lf 43330181)) (node (lf 6587436553) (lf 7469964983286808) (lf 6587436553) (lf 6587436553)) (node (lf 14651005509) (lf 8951009304419368) (lf 14651005509) (lf 14651005509)) (node (lf 122092) (lf 29974093862) (lf 122092) (lf 122092))) (node (node (lf 4829408839209325572) (lf 17064349200414) (lf 31993158704) (lf 4829408839209325572)) (node (lf 10700453749739536) (lf 8739763483875352) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 61017) (lf 27432884296) (lf 61017) (lf 61017)) (node (lf 66975475) (lf 10188748761096) (lf 66975475) (lf 66975475))) (node (node (lf 11416121877) (lf 17480966798388) (lf 11416121877) (lf 11416121877)) (node (lf 8668436843023510) (lf 25795002396) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 24422989) (lf 7472855227863094) (lf 24422989) (lf 24422989)) (node (lf 210207) (lf 8315212942824460) (lf 210207) (lf 210207))) (node (node (lf 10069194215795726) (lf 22586347536) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 25953925280) (lf 8950595645378590) (lf 25953925280) (lf 25953925280)) (node (lf 61197991) (lf 17070915895380) (lf 61197991) (lf 61197991)) (node (lf 211285) (lf 16792824113172) (lf 211285) (lf 211285)))) (node (node (node (lf 6977933276680327) (lf 13426107645976) (lf 12254367999014) (lf 6977933276680327)) (node (lf 31317118629) (lf 6345027140737048) (lf 31317118629) (lf 31317118629)) (node (lf 16247378249868) (lf 7260373262034988) (lf 16247378249868) (lf 16247378249868)) (node (lf 30714421) (lf 28364546090) (lf 30714421) (lf 30714421))) (node (node (lf 10607664647) (lf 22591356968) (lf 8386961177345074) (lf 10607664647)) (node (lf 16654588003474) (lf 17063668104220) (lf 16654588003474) (lf 16654588003474)) (node (lf 114327) (lf 33341632596) (lf 114327) (lf 114327)) (node (lf 8989227831901374) (lf 12941577440264) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 8139287) (lf 26886311994) (lf 8139287) (lf 8139287)) (node (lf 8739115545) (lf 6344753068134430) (lf 8739115545) (lf 8739115545)) (node (lf 52837) (lf 17068231524410) (lf 52837) (lf 52837)) (node (lf 207143) (lf 8600948529221644) (lf 207143) (lf 207143))) (node (node (lf 25946305169) (lf 25807585296) (lf 25946305169) (lf 25946305169)) (node (lf 30791801541) (lf 7259822969346088) (lf 30791801541) (lf 30791801541)) (node (lf 33481412265) (lf 15344344246284) (lf 33481412265) (lf 33481412265)) (node (lf 213345) (lf 41971760) (lf 213345) (lf 213345))))) (node (node (node (node (lf 71303) (lf 209263) (lf 8174203796737060) (lf 71303)) (node (lf 23264053893) (lf 13213492084752) (lf 23264053893) (lf 23264053893)) (node (lf 5912387943877872708) (lf 7260372725164072) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 62772939) (lf 15347299144724) (lf 62772939) (lf 62772939))) (node (node (lf 27022140041) (lf 28496930844) (lf 12943196972074) (lf 27022140041)) (node (lf 6588487205) (lf 6415945641256984) (lf 6588487205) (lf 6588487205)) (node (lf 13040392777) (lf 47215668) (lf 13040392777) (lf 13040392777)) (node (lf 31247927) (lf 15349991373874) (lf 31247927) (lf 31247927))) (node (node (lf 10876100105) (lf 51210292) (lf 31187849296) (lf 10876100105)) (node (lf 32930883221) (lf 54041628) (lf 32930883221) (lf 32930883221)) (node (lf 56988313) (lf 8738942608244788) (lf 56988313) (lf 56988313)) (node (lf 209815) (lf 16243065149448) (lf 209815) (lf 209815))) (node (node (lf 9857679021583368) (lf 17069853438028) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 8740697631) (lf 41448478) (lf 8740697631) (lf 8740697631)) (node (lf 117349) (lf 8950600208781376) (lf 117349) (lf 117349)) (node (lf 219447) (lf 15968188813326) (lf 219447) (lf 219447)))) (node (node (node (lf 9705989) (lf 219517) (lf 12254093272100) (lf 9705989)) (node (lf 31052354215) (lf 12389920552984) (lf 31052354215) (lf 31052354215)) (node (lf 20748875) (lf 7472303592996904) (lf 20748875) (lf 20748875)) (node (lf 25168269071462) (lf 15347303339044) (lf 25168269071462) (lf 25168269071462))) (node (node (lf 53287563) (lf 21918938142) (lf 16241715602480) (lf 53287563)) (node (lf 25412586125) (lf 17062862812184) (lf 25412586125) (lf 25412586125)) (node (lf 6128983214411523092) (lf 52465722) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 33485089513) (lf 16247778498628) (lf 33485089513) (lf 33485089513))) (node (node (lf 21512920200) (lf 65111672) (lf 21512920200) (lf 21512920200)) (node (lf 7664848407) (lf 17066889341980) (lf 7664848407) (lf 7664848407)) (node (lf 114331) (lf 8953897133076532) (lf 114331) (lf 114331)) (node (lf 198933) (lf 5992632050796556) (lf 198933) (lf 198933))) (node (node (lf 15482395) (lf 12388846811152) (lf 15482395) (lf 15482395)) (node (lf 34141732510) (lf 8949358694788126) (lf 34141732510) (lf 34141732510)) (node (lf 62245573) (lf 14183080959048) (lf 62245573) (lf 62245573)) (node (lf 206149) (lf 16237689069588) (lf 206149) (lf 206149)))) (node (node (node (lf 3936775) (lf 17068640497680) (lf 16792828307492) (lf 3936775)) (node (lf 14103629321) (lf 6063277284020248) (lf 14103629321) (lf 14103629321)) (node (lf 5984586550283113484) (lf 17477328748584) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 30729779) (lf 25276497446) (lf 30729779) (lf 30729779))) (node (node (lf 27552717451) (lf 13423427475496) (lf 16798721298480) (lf 27552717451)) (node (lf 20899323727888) (lf 8740313239693336) (lf 20899323727888) (lf 20899323727888)) (node (lf 60951) (lf 33338486856) (lf 60951) (lf 60951)) (node (lf 60013) (lf 8384069322156040) (lf 60013) (lf 60013))) (node (node (lf 4974933053048890372) (lf 13770115551286) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 16255315509) (lf 26868748316) (lf 16255315509) (lf 16255315509)) (node (lf 24418845) (lf 8950873744513078) (lf 24418845) (lf 24418845)) (node (lf 218399) (lf 16236615327756) (lf 218399) (lf 218399))) (node (node (lf 5155429569463331854) (lf 7189176125509648) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 35395) (lf 8951007962242078) (lf 35395) (lf 35395)) (node (lf 60657319) (lf 28364553770) (lf 60657319) (lf 60657319)) (node (lf 221525) (lf 11704364717092) (lf 221525) (lf 221525)))) (node (node (node (lf 9808650761) (lf 17480959458328) (lf 15965226037286) (lf 9808650761)) (node (lf 31182900388) (lf 7259820821862424) (lf 31182900388) (lf 31182900388)) (node (lf 6020121941324106766) (lf 12530055408684) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 32947153589) (lf 16795916888106) (lf 32947153589) (lf 32947153589))) (node (node (lf 21378702987) (lf 45172268) (lf 49324088) (lf 21378702987)) (node (lf 15718443571) (lf 12392068042780) (lf 15718443571) (lf 15718443571)) (node (lf 8670640303869078) (lf 34156379256) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 33354337) (lf 11700585649160) (lf 33354337) (lf 33354337))) (node (node (lf 41759383) (lf 42778682) (lf 41759383) (lf 41759383)) (node (lf 5622748059043647512) (lf 7470652983365662) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 52803) (lf 17481623703610) (lf 52803) (lf 52803)) (node (lf 203051) (lf 25274948622) (lf 203051) (lf 203051))) (node (node (lf 25812086928) (lf 37797904) (lf 25812086928) (lf 25812086928)) (node (lf 8036082504795268) (lf 8948672842192936) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 33481411273) (lf 29967278092) (lf 33481411273) (lf 33481411273)) (node (lf 221537) (lf 23932727346) (lf 221537) (lf 221537)))))) (node (node (node (node (node (lf 5637) (lf 202089) (lf 25550733374) (lf 5637)) (node (lf 84643) (lf 8738113142679568) (lf 84643) (lf 84643)) (node (lf 54366919) (lf 26887622696) (lf 54366919) (lf 54366919)) (node (lf 33481396905) (lf 16247763818508) (lf 33481396905) (lf 33481396905))) (node (node (lf 4758337233296296964) (lf 24201947164) (lf 16243073013798) (lf 4758337233296296964)) (node (lf 87595) (lf 24199063576) (lf 87595) (lf 87595)) (node (lf 16385086166214) (lf 17477865600044) (lf 16385086166214) (lf 16385086166214)) (node (lf 17075377129684) (lf 58554416) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 10877042234502) (lf 23128208428) (lf 16243326221368) (lf 10877042234502)) (node (lf 15718443557) (lf 17477328719900) (lf 15718443557) (lf 15718443557)) (node (lf 23374361) (lf 8949361647578164) (lf 23374361) (lf 23374361)) (node (lf 49729) (lf 15961199501320) (lf 49729) (lf 49729))) (node (node (lf 41758343) (lf 14044996081728) (lf 41758343) (lf 41758343)) (node (lf 11056284949046298) (lf 6345027946043422) (lf 11056284949046298) (lf 11056284949046298)) (node (lf 124645) (lf 17482429013050) (lf 124645) (lf 124645)) (node (lf 204081) (lf 6696457205206030) (lf 204081) (lf 204081)))) (node (node (node (lf 83595) (lf 205173) (lf 6696735035905060) (lf 83595)) (node (lf 6345029317903492) (lf 8739487532224528) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 31325523593) (lf 12529508576296) (lf 31325523593) (lf 31325523593)) (node (lf 121453) (lf 28364587050) (lf 121453) (lf 121453))) (node (node (lf 7048439726935172) (lf 34134096924) (lf 16240641863722) (lf 7048439726935172)) (node (lf 14641550861) (lf 12389932099608) (lf 14641550861) (lf 14641550861)) (node (lf 11828556983210000) (lf 47235124) (lf 11828556983210000) (lf 11828556983210000)) (node (lf 66973427) (lf 31197024312) (lf 66973427) (lf 66973427))) (node (node (lf 10884489737) (lf 50415168) (lf 10884489737) (lf 10884489737)) (node (lf 12943601780884) (lf 24174422044) (lf 12943601780884) (lf 12943601780884)) (node (lf 47643) (lf 7473129837336628) (lf 47643) (lf 47643)) (node (lf 206089) (lf 16236078473224) (lf 206089) (lf 206089))) (node (node (lf 29167530633) (lf 17483244043348) (lf 29167530633) (lf 29167530633)) (node (lf 8471211551) (lf 34132786206) (lf 8471211551) (lf 8471211551)) (node (lf 30726757) (lf 14182007217216) (lf 30726757) (lf 30726757)) (node (lf 212283) (lf 11289871009812) (lf 212283) (lf 212283)))) (node (node (node (lf 37032581) (lf 219519) (lf 13078728568868) (lf 37032581)) (node (lf 15829951136902) (lf 17475181230104) (lf 15829951136902) (lf 15829951136902)) (node (lf 61710027) (lf 7261747114709032) (lf 61710027) (lf 61710027)) (node (lf 66969319) (lf 29979920420) (lf 66969319) (lf 66969319))) (node (node (lf 53302923) (lf 13770109259806) (lf 31703724080) (lf 53302923)) (node (lf 16243074880676) (lf 13214565826584) (lf 16243074880676) (lf 16243074880676)) (node (lf 8600134121530564) (lf 66649146) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 17144231350488) (lf 11013942417416) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 40708755) (lf 14044992935988) (lf 40708755) (lf 40708755)) (node (lf 25683644055) (lf 28476208156) (lf 25683644055) (lf 25683644055)) (node (lf 104091) (lf 24452822070) (lf 104091) (lf 104091)) (node (lf 220441) (lf 8314800625960972) (lf 220441) (lf 220441))) (node (node (lf 19520230533132) (lf 17474107488272) (lf 19520230533132) (lf 19520230533132)) (node (lf 17071665) (lf 21231596574) (lf 17071665) (lf 17071665)) (node (lf 29151847) (lf 14183617829964) (lf 29151847) (lf 29151847)) (node (lf 216393) (lf 16787446984724) (lf 216393) (lf 216393)))) (node (node (node (lf 43848327) (lf 51195928) (lf 22294847526) (lf 43848327)) (node (lf 14107824677) (lf 6766964731039768) (lf 14107824677) (lf 14107824677)) (node (lf 31863442061) (lf 25814925356) (lf 31863442061) (lf 31863442061)) (node (lf 65922739) (lf 14523744937002) (lf 65922739) (lf 65922739))) (node (node (lf 11839114384516) (lf 12529536101416) (lf 16791473516594) (lf 11839114384516)) (node (lf 5516420680164066322) (lf 11566088993820) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 126681) (lf 33339535436) (lf 126681) (lf 126681)) (node (lf 34291445487) (lf 5851894024521736) (lf 34291445487) (lf 34291445487))) (node (node (lf 28635902613) (lf 26220216374) (lf 28635902613) (lf 28635902613)) (node (lf 16255315481) (lf 27674057756) (lf 16255315481) (lf 16255315481)) (node (lf 48719) (lf 8951423500331062) (lf 48719) (lf 48719)) (node (lf 204069) (lf 16786373242892) (lf 204069) (lf 204069))) (node (node (lf 7824008820896918) (lf 23123220496) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 11428729413) (lf 8953894180286494) (lf 11428729413) (lf 11428729413)) (node (lf 12673603213496360) (lf 14522662278152) (lf 12673603213496360) (lf 12673603213496360)) (node (lf 221527) (lf 15964972306468) (lf 221527) (lf 221527))))) (node (node (node (node (lf 9739) (lf 200045) (lf 32798490740) (lf 9739)) (node (lf 84517) (lf 8738250581634064) (lf 84517) (lf 84517)) (node (lf 8106588688450694) (lf 33330098216) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 28628523) (lf 14522663851022) (lf 28628523) (lf 28628523))) (node (node (lf 22720877191) (lf 26220194844) (lf 15965226049574) (lf 22720877191)) (node (lf 10492233063875594) (lf 26883428376) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 8389164117101710) (lf 14179322862636) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 16868812368052) (lf 58499120) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 14177456430726) (lf 14594746656812) (lf 16248963387448) (lf 14177456430726)) (node (lf 10844765592773652) (lf 14591636559900) (lf 10844765592773652) (lf 10844765592773652)) (node (lf 31765065) (lf 24184386612) (lf 31765065) (lf 31765065)) (node (lf 199939) (lf 13074970472456) (lf 199939) (lf 199939))) (node (node (lf 78361) (lf 26222837824) (lf 78361) (lf 78361)) (node (lf 25953659565) (lf 7189452882466846) (lf 25953659565) (lf 25953659565)) (node (lf 124647) (lf 33317503034) (lf 124647) (lf 124647)) (node (lf 202035) (lf 12943189632014) (lf 202035) (lf 202035)))) (node (node (node (lf 6836920372497540) (lf 214393) (lf 22026412068) (lf 6836920372497540)) (node (lf 8034429470852228) (lf 8950868644239376) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 15971962424516) (lf 8949360036965416) (lf 15971962424516) (lf 15971962424516)) (node (lf 62248621) (lf 55408800) (lf 62248621) (lf 62248621))) (node (node (lf 3938827) (lf 11841668929566) (lf 16243074062378) (lf 3938827)) (node (lf 14641547789) (lf 12527371054104) (lf 14641547789) (lf 14641547789)) (node (lf 108227) (lf 26891292726) (lf 108227) (lf 108227)) (node (lf 64868023) (lf 58554448) (lf 64868023) (lf 64868023))) (node (node (lf 21647138445) (lf 54085198) (lf 21647138445) (lf 21647138445)) (node (lf 16792832788628) (lf 24184383516) (lf 16792832788628) (lf 16792832788628)) (node (lf 114397) (lf 8739904680926260) (lf 114397) (lf 114397)) (node (lf 203021) (lf 12938357251084) (lf 203021) (lf 203021))) (node (node (lf 14863981684872) (lf 34142485600) (lf 14863981684872) (lf 14863981684872)) (node (lf 25954184863) (lf 12390737405982) (lf 25954184863) (lf 25954184863)) (node (lf 30722597) (lf 8951424842508352) (lf 30722597) (lf 30722597)) (node (lf 209815) (lf 8314801699702804) (lf 209815) (lf 209815)))) (node (node (node (lf 39131781) (lf 51191824) (lf 16789594468388) (lf 39131781)) (node (lf 5513169417) (lf 6344065068055576) (lf 5513169417) (lf 5513169417)) (node (lf 10891859525) (lf 14041347037224) (lf 10891859525) (lf 10891859525)) (node (lf 62773993) (lf 16385209064484) (lf 62773993) (lf 62773993))) (node (node (lf 10342375949) (lf 14594742986782) (lf 49324080) (lf 10342375949)) (node (lf 6588486161) (lf 8739488605966360) (lf 6588486161) (lf 6588486161)) (node (lf 8600133718083732) (lf 50380864) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 65147) (lf 11014210853896) (lf 65147) (lf 65147))) (node (node (lf 11415071251) (lf 17066632212532) (lf 11415071251) (lf 11415071251)) (node (lf 16930540709014) (lf 13769684058140) (lf 16930540709014) (lf 16930540709014)) (node (lf 25475661) (lf 7190830493237302) (lf 25475661) (lf 25475661)) (node (lf 217373) (lf 11701116228620) (lf 217373) (lf 217373))) (node (node (lf 9998687764228108) (lf 10877029858320) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 25953925280) (lf 7472852006637598) (lf 25953925280) (lf 25953925280)) (node (lf 62771943) (lf 8953900354302028) (lf 62771943) (lf 62771943)) (node (lf 216399) (lf 15968190386196) (lf 216399) (lf 216399)))) (node (node (node (lf 52240007) (lf 21917365272) (lf 15965226033190) (lf 52240007)) (node (lf 14105727497) (lf 8737289582694424) (lf 14105727497) (lf 14105727497)) (node (lf 16245364197516) (lf 34136456236) (lf 16245364197516) (lf 16245364197516)) (node (lf 31779381) (lf 14525355555882) (lf 31779381) (lf 31779381))) (node (node (lf 14041895736452) (lf 13216730873896) (lf 16380515114034) (lf 14041895736452)) (node (lf 16654588274338) (lf 12528165338140) (lf 16654588274338) (lf 16654588274338)) (node (lf 108183) (lf 33340059726) (lf 108183) (lf 108183)) (node (lf 17557085600958) (lf 8174062599686152) (lf 17557085600958) (lf 17557085600958))) (node (node (lf 14592727393412) (lf 17480967322678) (lf 14592727393412) (lf 14592727393412)) (node (lf 7664325145) (lf 17488066179100) (lf 7664325145) (lf 7664325145)) (node (lf 130783) (lf 14044563013690) (lf 130783) (lf 130783)) (node (lf 200999) (lf 16243066198028) (lf 200999) (lf 200999))) (node (node (lf 21650813585) (lf 24196966416) (lf 21650813585) (lf 21650813585)) (node (lf 5840189336935760900) (lf 6767241756432424) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 61198025) (lf 28355633160) (lf 61198025) (lf 61198025)) (node (lf 221531) (lf 22858981418) (lf 221531) (lf 221531))))) (node (node (node (node (lf 75397) (lf 197999) (lf 12941584780324) (lf 75397)) (node (lf 5263726380768838660) (lf 17061789070352) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 10890807817) (lf 6767791512250408) (lf 10890807817) (lf 10890807817)) (node (lf 62248651) (lf 29967818766) (lf 62248651) (lf 62248651))) (node (node (lf 22720877189) (lf 26222821404) (lf 13079533871146) (lf 22720877189)) (node (lf 16103487915146) (lf 39895064) (lf 16103487915146) (lf 16103487915146)) (node (lf 13040393801) (lf 17477865619500) (lf 13040393801) (lf 13040393801)) (node (lf 31780407) (lf 32807643184) (lf 31780407) (lf 31780407))) (node (node (lf 6581132813) (lf 17068647837740) (lf 15969274613828) (lf 6581132813)) (node (lf 32932981427) (lf 50364444) (lf 32932981427) (lf 32932981427)) (node (lf 65385173) (lf 7190830224801844) (lf 65385173) (lf 65385173)) (node (lf 205711) (lf 13494286059528) (lf 205711) (lf 205711))) (node (node (lf 9857674860046344) (lf 14595415386184) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 25819441324) (lf 8737565265909790) (lf 25819441324) (lf 25819441324)) (node (lf 124611) (lf 7261750335934528) (lf 124611) (lf 124611)) (node (lf 219445) (lf 19079917582) (lf 219445) (lf 219445)))) (node (node (node (lf 9703941) (lf 212349) (lf 15964957597732) (lf 9703941)) (node (lf 10351222039006754) (lf 8953892301238288) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 15971962424456) (lf 17477328729128) (lf 15971962424456) (lf 15971962424456)) (node (lf 62233261) (lf 31733923948) (lf 62233261) (lf 62233261))) (node (node (lf 37558923) (lf 12391424747550) (lf 8601227433662506) (lf 37558923)) (node (lf 25412589197) (lf 14039194301464) (lf 25412589197) (lf 25412589197)) (node (lf 15725791765) (lf 33333768246) (lf 15725791765) (lf 15725791765)) (node (lf 16271069753) (lf 29980401726) (lf 16271069753) (lf 16271069753))) (node (node (lf 11014615144584) (lf 83552) (lf 11014615144584) (lf 11014615144584)) (node (lf 15986880051) (lf 14180660309020) (lf 15986880051) (lf 15986880051)) (node (lf 113307) (lf 8951423231895604) (lf 113307) (lf 113307)) (node (lf 211217) (lf 21511561228) (lf 211217) (lf 211217))) (node (node (lf 8141339) (lf 8736188997316624) (lf 8141339) (lf 8141339)) (node (lf 25819966622) (lf 7471615056047134) (lf 25819966622) (lf 25819966622)) (node (lf 61196997) (lf 14045642004552) (lf 61196997) (lf 61196997)) (node (lf 200005) (lf 12942117458964) (lf 200005) (lf 200005)))) (node (node (node (lf 51718789) (lf 21915268112) (lf 15968194580516) (lf 51718789)) (node (lf 14105727527) (lf 10878103600152) (lf 14105727527) (lf 14105727527)) (node (lf 10891856397) (lf 14591102855208) (lf 10891856397) (lf 10891856397)) (node (lf 122088) (lf 29974097958) (lf 122088) (lf 122088))) (node (node (lf 4830535838627795972) (lf 17476666063902) (lf 32798468144) (lf 4830535838627795972)) (node (lf 20899323729960) (lf 8950869717981208) (lf 20899323729960) (lf 20899323729960)) (node (lf 45591) (lf 27701320776) (lf 45591) (lf 45591)) (node (lf 66975467) (lf 10188750858248) (lf 66975467) (lf 66975467))) (node (node (lf 11422413333) (lf 13218609922102) (lf 11422413333) (lf 11422413333)) (node (lf 8739122741) (lf 17068231524380) (lf 8739122741) (lf 8739122741)) (node (lf 47701) (lf 8739492632498230) (lf 47701) (lf 47701)) (node (lf 213279) (lf 18805186572) (lf 213279) (lf 213279))) (node (node (lf 10069198377858070) (lf 6344751189086224) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 50691232) (lf 8739764289181726) (lf 50691232) (lf 50691232)) (node (lf 62770887) (lf 17483234328660) (lf 62770887) (lf 62770887)) (node (lf 212309) (lf 16375128563732) (lf 212309) (lf 212309)))) (node (node (node (lf 70153) (lf 21917384728) (lf 25276477478) (lf 70153)) (node (lf 31317118601) (lf 6415395885439000) (lf 31317118601) (lf 31317118601)) (node (lf 10892383759) (lf 7471479496140844) (lf 10892383759) (lf 10892383759)) (node (lf 6705586425683814452) (lf 15971283161130) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 10611335695) (lf 26216546344) (lf 8598067411450930) (lf 10611335695)) (node (lf 92725) (lf 17475986537500) (lf 92725) (lf 92725)) (node (lf 126663) (lf 34146942036) (lf 126663) (lf 126663)) (node (lf 65145) (lf 11425707740168) (lf 65145) (lf 65145))) (node (node (lf 14430743) (lf 27691621434) (lf 14430743) (lf 14430743)) (node (lf 16257413673) (lf 6415121812836382) (lf 16257413673) (lf 16257413673)) (node (lf 54885) (lf 14183076237370) (lf 54885) (lf 54885)) (node (lf 208167) (lf 12939163084814) (lf 208167) (lf 208167))) (node (node (lf 21650550928) (lf 26881331216) (lf 21650550928) (lf 21650550928)) (node (lf 28642216581) (lf 7470929203451944) (lf 28642216581) (lf 28642216581)) (node (lf 65393381) (lf 29972568076) (lf 65393381) (lf 65393381)) (node (lf 215393) (lf 49365040) (lf 215393) (lf 215393))))) (node (node (node (node (lf 75399) (lf 218023) (lf 11704335356964) (lf 75399)) (node (lf 30781297317) (lf 8738937776406544) (lf 30781297317) (lf 30781297317)) (node (lf 5911824443228325896) (lf 7471478959269928) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62772907) (lf 29969375252) (lf 62772907) (lf 62772907))) (node (node (lf 27022144137) (lf 28505319452) (lf 8315766725174314) (lf 27022144137)) (node (lf 6588487181) (lf 12389922138136) (lf 6588487181) (lf 6588487181)) (node (lf 10891858449) (lf 25817022516) (lf 10891858449) (lf 10891858449)) (node (lf 65400563) (lf 23915700274) (lf 65400563) (lf 65400563))) (node (node (lf 10884489743) (lf 47793718) (lf 31724722256) (lf 10884489743)) (node (lf 25414683285) (lf 55617564) (lf 25414683285) (lf 25414683285)) (node (lf 65385113) (lf 8950048842350644) (lf 65385113) (lf 65385113)) (node (lf 222127) (lf 16380504103944) (lf 222127) (lf 222127))) (node (node (lf 9857679021582344) (lf 17069861826636) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 17062723131) (lf 25811255326) (lf 17062723131) (lf 17062723131)) (node (lf 28627557) (lf 7262025213843520) (lf 28627557) (lf 28627557)) (node (lf 198969) (lf 21513658388) (lf 198969) (lf 198969)))) (node (node (node (lf 18094597) (lf 221565) (lf 12943195399204) (lf 18094597)) (node (lf 12529537205382) (lf 12527360030744) (lf 12529537205382) (lf 12529537205382)) (node (lf 28089931) (lf 13216713310248) (lf 28089931) (lf 28089931)) (node (lf 25168269071438) (lf 29973569572) (lf 25168269071438) (lf 25168269071438))) (node (node (lf 40705675) (lf 26213905438) (lf 49311792) (lf 40705675)) (node (lf 31859235493) (lf 17475181245464) (lf 31859235493) (lf 31859235493)) (node (lf 32941388501) (lf 54041658) (lf 32941388501) (lf 32941388501)) (node (lf 33484559065) (lf 31197024336) (lf 33484559065) (lf 33484559065))) (node (node (lf 21512919176) (lf 66668158) (lf 21512919176) (lf 21512919176)) (node (lf 15986880039) (lf 17479207775260) (lf 15986880039) (lf 15986880039)) (node (lf 108235) (lf 13218583966774) (lf 108235) (lf 108235)) (node (lf 205077) (lf 11288797267980) (lf 205077) (lf 205077))) (node (node (lf 15480339) (lf 12526286288912) (lf 15480339) (lf 15480339)) (node (lf 34141465758) (lf 13215362741278) (lf 34141465758) (lf 34141465758)) (node (lf 62245541) (lf 8951425916250184) (lf 62245541) (lf 62245541)) (node (lf 209221) (lf 12251945788436) (lf 209221) (lf 209221)))) (node (node (node (lf 10228231) (lf 11222520970264) (lf 8316590553594916) (lf 10228231)) (node (lf 7663276581) (lf 22588444696) (lf 7663276581) (lf 7663276581)) (node (lf 31863445189) (lf 8953895522463784) (lf 31863445189) (lf 31863445189)) (node (lf 64875251) (lf 29979921446) (lf 64875251) (lf 64875251))) (node (node (lf 27560057483) (lf 44123688) (lf 16799258171440) (lf 27560057483)) (node (lf 10700453749739536) (lf 8951419473799192) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 6165082517612825622) (lf 34143796296) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 26129806186588) (lf 21510512648) (lf 26129806186588) (lf 26129806186588))) (node (node (lf 24333593235) (lf 14043243649078) (lf 24333593235) (lf 24333593235)) (node (lf 8739122729) (lf 17069305270300) (lf 8739122729) (lf 8739122729)) (node (lf 47645) (lf 8739904949361718) (lf 47645) (lf 47645)) (node (lf 220447) (lf 25269661708) (lf 220447) (lf 220447))) (node (node (lf 25677872791) (lf 7259544870211600) (lf 25677872791) (lf 25677872791)) (node (lf 101059) (lf 8740314044999710) (lf 101059) (lf 101059)) (node (lf 8671741968485542) (lf 15343269451784) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 210263) (lf 22053675044) (lf 210263) (lf 210263)))) (node (node (node (lf 9808654857) (lf 21918923804) (lf 16789862903846) (lf 9808654857)) (node (lf 15965644998792) (lf 7470927055968280) (lf 15965644998792) (lf 15965644998792)) (node (lf 6020685853485732878) (lf 8949360573836332) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 33484557013) (lf 16797527500842) (lf 33484557013) (lf 33484557013))) (node (node (lf 27821153931) (lf 51206188) (lf 31187849272) (lf 27821153931)) (node (lf 7126927893) (lf 12529507520540) (lf 7126927893) (lf 7126927893)) (node (lf 111193) (lf 6767930561817652) (lf 111193) (lf 111193)) (node (lf 33354305) (lf 18268315656) (lf 33354305) (lf 33354305))) (node (node (lf 40185479) (lf 51167290) (lf 40185479) (lf 40185479)) (node (lf 5624718865320142888) (lf 11566103679006) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 58987) (lf 17069842143290) (lf 58987) (lf 58987)) (node (lf 207147) (lf 13490529536014) (lf 207147) (lf 207147))) (node (node (lf 18979) (lf 33323806736) (lf 18979) (lf 18979)) (node (lf 8036632260609156) (lf 24203257896) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 33481411241) (lf 29979908108) (lf 33481411241) (lf 33481411241)) (node (lf 197987) (lf 25279676466) (lf 197987) (lf 197987)))))) (node (node (node (node (node (lf 9733) (lf 204137) (lf 26356039748) (lf 9733)) (node (lf 85667) (lf 8949219376785424) (lf 85667) (lf 85667)) (node (lf 52792967) (lf 27692932136) (lf 52792967) (lf 52792967)) (node (lf 8741766846058664) (lf 16797519636492) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 4758337233298133510) (lf 24176781340) (lf 16380511968294) (lf 4758337233298133510)) (node (lf 14376785419) (lf 24467500056) (lf 14376785419) (lf 14376785419)) (node (lf 15283559959694) (lf 13767005999148) (lf 15283559959694) (lf 15283559959694)) (node (lf 17075377129652) (lf 29980392496) (lf 17075377129652) (lf 17075377129652))) (node (node (lf 7258857692533894) (lf 26217575468) (lf 16380765699128) (lf 7258857692533894)) (node (lf 15718443541) (lf 45111324) (lf 15718443541) (lf 15718443541)) (node (lf 25473609) (lf 13218315531316) (lf 25473609) (lf 25473609)) (node (lf 31769153) (lf 12943188059144) (lf 31769153) (lf 31769153))) (node (node (lf 48053911) (lf 14594341644352) (lf 48053911) (lf 48053911)) (node (lf 11056284949042202) (lf 6415396690745374) (lf 11056284949042202) (lf 11056284949042202)) (node (lf 117443) (lf 28479367226) (lf 117443) (lf 117443)) (node (lf 207153) (lf 12942115886094) (lf 207153) (lf 207153)))) (node (node (node (lf 99979) (lf 203659) (lf 8315216164049956) (lf 99979)) (node (lf 8034429471640226) (lf 8950593766330384) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 31329718981) (lf 6767928951204904) (lf 31329718981) (lf 31329718981)) (node (lf 28613165) (lf 29975199786) (lf 28613165) (lf 28613165))) (node (node (lf 7048439728771718) (lf 34142485532) (lf 13494294972458) (lf 7048439728771718)) (node (lf 6588484109) (lf 8738114216421400) (lf 6588484109) (lf 6588484109)) (node (lf 108115) (lf 33333243956) (lf 108115) (lf 108115)) (node (lf 64874167) (lf 31733897272) (lf 64874167) (lf 64874167))) (node (node (lf 9575649051678728) (lf 51216448) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 16792832795812) (lf 13218315528220) (lf 16792832795812) (lf 16792832795812)) (node (lf 42571) (lf 8739767241971764) (lf 42571) (lf 42571)) (node (lf 208137) (lf 16373517950984) (lf 208137) (lf 208137))) (node (node (lf 11015690987656) (lf 17483252431956) (lf 11015690987656) (lf 11015690987656)) (node (lf 17062196791) (lf 6415946446563358) (lf 17062196791) (lf 17062196791)) (node (lf 28625477) (lf 8739906291539008) (lf 28625477) (lf 28625477)) (node (lf 215355) (lf 6274108103346196) (lf 215355) (lf 215355)))) (node (node (node (lf 39129733) (lf 221567) (lf 22032707620) (lf 39129733)) (node (lf 86569) (lf 5921852599843864) (lf 86569) (lf 86569)) (node (lf 54367883) (lf 13766469128232) (lf 54367883) (lf 54367883)) (node (lf 62770895) (lf 15349987703844) (lf 62770895) (lf 62770895))) (node (node (lf 7118946179815563) (lf 14044987168798) (lf 32779563056) (lf 7118946179815563)) (node (lf 16241060825228) (lf 8738938850148376) (lf 16241060825228) (lf 16241060825228)) (node (lf 7755433910044820) (lf 26893914176) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 33484820696) (lf 9638992943112) (lf 33484820696) (lf 33484820696))) (node (node (lf 47000211) (lf 14592731031604) (lf 47000211) (lf 47000211)) (node (lf 33201942183) (lf 25195548) (lf 33201942183) (lf 33201942183)) (node (lf 128667) (lf 17066889344054) (lf 128667) (lf 128667)) (node (lf 211229) (lf 11426236222476) (lf 211229) (lf 211229))) (node (node (lf 9998687764228108) (lf 21244165136) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 17068593) (lf 17063668118558) (lf 17068593) (lf 17068593)) (node (lf 27577895) (lf 8739907902151756) (lf 27577895) (lf 27577895)) (node (lf 211277) (lf 13081972341780) (lf 211277) (lf 211277)))) (node (node (node (lf 52236935) (lf 12391423174680) (lf 25276473382) (lf 52236935)) (node (lf 14103628297) (lf 7189177199251480) (lf 14103628297) (lf 14103628297)) (node (lf 31867640461) (lf 28499290156) (lf 31867640461) (lf 31867640461)) (node (lf 8813030826419378) (lf 28364533802) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 14038137640068) (lf 13424769657896) (lf 13081980206130) (lf 14038137640068)) (node (lf 5516420955041973266) (lf 11840967949340) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 111255) (lf 34144844876) (lf 111255) (lf 111255)) (node (lf 34291441343) (lf 11288260397064) (lf 34291441343) (lf 34291441343))) (node (node (lf 12389946041476) (lf 17066900647990) (lf 12389946041476) (lf 12389946041476)) (node (lf 8739121705) (lf 17483234322460) (lf 8739121705) (lf 8739121705)) (node (lf 65119) (lf 17066889363510) (lf 65119) (lf 65119)) (node (lf 207141) (lf 13494287108108) (lf 207141) (lf 207141))) (node (node (lf 7824008820896910) (lf 6415394811697168) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 13578310213) (lf 6345029288220712) (lf 13578310213) (lf 13578310213)) (node (lf 12674634408824872) (lf 29966229512) (lf 12674634408824872) (lf 12674634408824872)) (node (lf 210267) (lf 22322110502) (lf 210267) (lf 210267))))) (node (node (node (node (lf 4650039322884967428) (lf 203117) (lf 5992772710976548) (lf 4650039322884967428)) (node (lf 5262036981152760836) (lf 8949356815739920) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 102985) (lf 34135407656) (lf 102985) (lf 102985)) (node (lf 29152811) (lf 29967802382) (lf 29152811) (lf 29152811))) (node (node (lf 27015844487) (lf 42759196) (lf 12254897004586) (lf 27015844487)) (node (lf 23130358922) (lf 27420301336) (lf 23130358922) (lf 23130358922)) (node (lf 10892384841) (lf 8739903607184428) (lf 10892384841) (lf 10892384841)) (node (lf 17075373451444) (lf 31197024304) (lf 17075373451444) (lf 17075373451444))) (node (node (lf 14177456166022) (lf 23128227884) (lf 16798721298488) (lf 14177456166022)) (node (lf 10844765592766484) (lf 47212572) (lf 10844765592766484) (lf 10844765592766484)) (node (lf 23368217) (lf 17066620908596) (lf 23368217) (lf 23368217)) (node (lf 201607) (lf 18274611208) (lf 201607) (lf 201607))) (node (node (lf 7656975881) (lf 17068242825280) (lf 7656975881) (lf 7656975881)) (node (lf 50428596) (lf 7259821627168798) (lf 50428596) (lf 50428596)) (node (lf 118467) (lf 34124382266) (lf 118467) (lf 118467)) (node (lf 211253) (lf 6697281838933006) (lf 211253) (lf 211253)))) (node (node (node (lf 68101) (lf 215971) (lf 25275949092) (lf 68101)) (node (lf 85543) (lf 8739899849088016) (lf 85543) (lf 85543)) (node (lf 14870436743304) (lf 13216704918568) (lf 14870436743304) (lf 14870436743304)) (node (lf 31871310509) (lf 58554528) (lf 31871310509) (lf 31871310509))) (node (node (lf 11278859) (lf 13423424854046) (lf 16380513016874) (lf 11278859)) (node (lf 25412589221) (lf 8738251655375896) (lf 25412589221) (lf 25412589221)) (node (lf 124627) (lf 27696602166) (lf 124627) (lf 124627)) (node (lf 127609) (lf 31197067368) (lf 127609) (lf 127609))) (node (node (lf 21647138441) (lf 54101582) (lf 21647138441) (lf 21647138441)) (node (lf 93751) (lf 17066620905500) (lf 93751) (lf 93751)) (node (lf 113363) (lf 8951010915032116) (lf 113363) (lf 113363)) (node (lf 206093) (lf 12939162560524) (lf 206093) (lf 206093))) (node (node (lf 14864921996424) (lf 10464695169040) (lf 14864921996424) (lf 14864921996424)) (node (lf 34276212407) (lf 8738115021727774) (lf 34276212407) (lf 34276212407)) (node (lf 26511909) (lf 17068231540800) (lf 26511909) (lf 26511909)) (node (lf 211265) (lf 8596276678510612) (lf 211265) (lf 211265)))) (node (node (node (lf 43326085) (lf 12391421077520) (lf 13081976536100) (lf 43326085)) (node (lf 14103629349) (lf 6414433812757528) (lf 14103629349) (lf 14103629349)) (node (lf 10891859469) (lf 8739765631359016) (lf 10891859469) (lf 10891859469)) (node (lf 62511336) (lf 16797525927972) (lf 62511336) (lf 62511336))) (node (node (lf 10346570253) (lf 21918957598) (lf 31187849264) (lf 10346570253)) (node (lf 8737020433) (lf 8950594840072216) (lf 8737020433) (lf 8737020433)) (node (lf 45651) (lf 33336389696) (lf 45651) (lf 45651)) (node (lf 63035) (lf 12938356202504) (lf 63035) (lf 63035))) (node (node (lf 11416119827) (lf 17068649934900) (lf 11416119827) (lf 11416119827)) (node (lf 16929599868054) (lf 14044563013660) (lf 16929599868054) (lf 16929599868054)) (node (lf 49757) (lf 7472305472045110) (lf 49757) (lf 49757)) (node (lf 218397) (lf 12942115361804) (lf 218397) (lf 218397))) (node (node (lf 19528687036428) (lf 8736601314180112) (lf 19528687036428) (lf 19528687036428)) (node (lf 50691260) (lf 13765126950942) (lf 50691260) (lf 50691260)) (node (lf 64869095) (lf 17070110589006) (lf 64869095) (lf 64869095)) (node (lf 221519) (lf 16243068295188) (lf 221519) (lf 221519)))) (node (node (node (lf 43855495) (lf 26212332568) (lf 12254361707558) (lf 43855495)) (node (lf 14107824649) (lf 8948395816800280) (lf 14107824649) (lf 14107824649)) (node (lf 16247378252940) (lf 7049267027929132) (lf 16247378252940) (lf 16247378252940)) (node (lf 16271059509) (lf 14526160865322) (lf 16271059509) (lf 16271059509))) (node (node (lf 14041896524420) (lf 13426111840296) (lf 16792831977522) (lf 14041896524420)) (node (lf 8527149196461202) (lf 14589757504540) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 114375) (lf 34145369166) (lf 114375) (lf 114375)) (node (lf 17557083503806) (lf 11425699351560) (lf 17557083503806) (lf 17557083503806))) (node (node (lf 14592728181380) (lf 25812566074) (lf 14592728181380) (lf 14592728181380)) (node (lf 16255314473) (lf 6063278089326622) (lf 16255314473) (lf 16255314473)) (node (lf 114335) (lf 14594320924730) (lf 114335) (lf 114335)) (node (lf 202023) (lf 16380505152524) (lf 202023) (lf 202023))) (node (node (lf 25946308249) (lf 24465402896) (lf 25946308249) (lf 25946308249)) (node (lf 28642218693) (lf 7048716735240232) (lf 28642218693) (lf 28642218693)) (node (lf 61197993) (lf 15972884860936) (lf 61197993) (lf 61197993)) (node (lf 207763) (lf 25277579306) (lf 207763) (lf 207763))))) (node (node (node (node (lf 83589) (lf 201071) (lf 6696460157996068) (lf 83589)) (node (lf 5263726381305709572) (lf 17474107503632) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 14112033289) (lf 7049266491058216) (lf 14112033289) (lf 14112033289)) (node (lf 62248619) (lf 15346493835284) (lf 62248619) (lf 62248619))) (node (node (lf 22722978441) (lf 26886311964) (lf 16240641859626) (lf 22722978441)) (node (lf 31451858058) (lf 33325903896) (lf 31451858058) (lf 31451858058)) (node (lf 10892382737) (lf 8953896059334700) (lf 10892382737) (lf 10892382737)) (node (lf 31254071) (lf 29979927602) (lf 31254071) (lf 31254071))) (node (node (lf 10876100109) (lf 17477875334188) (lf 16244152522820) (lf 10876100109)) (node (lf 24340417173) (lf 52465692) (lf 24340417173) (lf 24340417173)) (node (lf 56994457) (lf 7472305203609652) (lf 56994457) (lf 56994457)) (node (lf 206083) (lf 25268625416) (lf 206083) (lf 206083))) (node (node (lf 9857679021583380) (lf 14595423774792) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 97855) (lf 8948671500015646) (lf 97855) (lf 97855)) (node (lf 124579) (lf 7472856570040384) (lf 124579) (lf 124579)) (node (lf 220469) (lf 13494287632398) (lf 220469) (lf 220469)))) (node (node (node (lf 18092549) (lf 213919) (lf 16239836553252) (lf 18092549)) (node (lf 10351220159693830) (lf 10878086297624) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 15971962423432) (lf 7050091124785192) (lf 15971962423432) (lf 15971962423432)) (node (lf 16317982808236) (lf 15346766466084) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 40704651) (lf 12528863702046) (lf 23905461296) (lf 40704651)) (node (lf 31859235499) (lf 14588952212504) (lf 31859235499) (lf 31859235499)) (node (lf 6128983214411523140) (lf 34139077686) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 31773241) (lf 16247776925758) (lf 31773241) (lf 31773241))) (node (node (lf 19498866824) (lf 99936) (lf 19498866824) (lf 19498866824)) (node (lf 8470687271) (lf 14592978742300) (lf 8470687271) (lf 8470687271)) (node (lf 114379) (lf 17066620928052) (lf 114379) (lf 114379)) (node (lf 216337) (lf 21511565324) (lf 216337) (lf 216337))) (node (node (lf 7616011) (lf 8947295231422480) (lf 7616011) (lf 7616011)) (node (lf 34141732534) (lf 12528176360478) (lf 34141732534) (lf 34141732534)) (node (lf 61196965) (lf 8739769926326344) (lf 61196965) (lf 61196965)) (node (lf 202053) (lf 8315214016566292) (lf 202053) (lf 202053)))) (node (node (node (lf 51726981) (lf 13426105548816) (lf 16243072489508) (lf 51726981)) (node (lf 7661178377) (lf 8736602387921944) (lf 7661178377) (lf 7661178377)) (node (lf 14651005453) (lf 8951421621282856) (lf 14651005453) (lf 14651005453)) (node (lf 121064) (lf 25276491302) (lf 121064) (lf 121064))) (node (node (lf 4830535840238408708) (lf 17480961031198) (lf 16243326221360) (lf 4830535840238408708)) (node (lf 20897309151248) (lf 8739900922829848) (lf 20897309151248) (lf 20897309151248)) (node (lf 42567) (lf 28506630216) (lf 42567) (lf 42567)) (node (lf 34157225194) (lf 12939161511944) (lf 34157225194) (lf 34157225194))) (node (node (lf 11422415381) (lf 13426115510326) (lf 11422415381) (lf 11422415381)) (node (lf 7664855593) (lf 17480549957660) (lf 7664855593) (lf 7664855593)) (node (lf 24422941) (lf 8950598866604086) (lf 24422941) (lf 24422941)) (node (lf 215327) (lf 25269657612) (lf 215327) (lf 215327))) (node (node (lf 10069198377858062) (lf 6766963657297936) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 50690208) (lf 8950870523287582) (lf 50690208) (lf 50690208)) (node (lf 62770855) (lf 8953901428043860) (lf 62770855) (lf 62770855)) (node (lf 214357) (lf 8600949602963476) (lf 214357) (lf 214357)))) (node (node (node (lf 5509489161) (lf 26212352024) (lf 13078997004326) (lf 5509489161)) (node (lf 31317117577) (lf 11840166320152) (lf 31317117577) (lf 31317117577)) (node (lf 14919441935) (lf 12392616454188) (lf 14919441935) (lf 14919441935)) (node (lf 33484564181) (lf 16246161070122) (lf 33484564181) (lf 33484564181))) (node (node (lf 9501844199707654) (lf 17477338463272) (lf 25550683192) (lf 9501844199707654)) (node (lf 7664330277) (lf 11842310131740) (lf 7664330277) (lf 7664330277)) (node (lf 102039) (lf 65073248) (lf 102039) (lf 102039)) (node (lf 65121) (lf 8174200038640648) (lf 65121) (lf 65121))) (node (node (lf 14433815) (lf 28496930874) (lf 14433815) (lf 14433815)) (node (lf 16257413657) (lf 11566093717534) (lf 16257413657) (lf 16257413657)) (node (lf 54887) (lf 14595394670650) (lf 54887) (lf 54887)) (node (lf 197931) (lf 11703823127566) (lf 197931) (lf 197931))) (node (node (lf 25812090008) (lf 27418204176) (lf 25812090008) (lf 25812090008)) (node (lf 8036632798268098) (lf 11842323765288) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 61197001) (lf 15346491738124) (lf 61197001) (lf 61197001)) (node (lf 217441) (lf 31180509232) (lf 217441) (lf 217441))))) (node (node (node (node (lf 83591) (lf 199029) (lf 6274522567693348) (lf 83591)) (node (lf 24337795717) (lf 8950044010512400) (lf 24337795717) (lf 24337795717)) (node (lf 5912387943877872648) (lf 12392079583272) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 65918635) (lf 16247765915668) (lf 65918635) (lf 65918635))) (node (node (lf 5921439234722948) (lf 42778652) (lf 25277526058) (lf 5921439234722948)) (node (lf 14642600491) (lf 6767789364766744) (lf 14642600491) (lf 14642600491)) (node (lf 13040392721) (lf 26890768436) (lf 13040392721) (lf 13040392721)) (node (lf 66974455) (lf 55408696) (lf 66974455) (lf 66974455))) (node (node (lf 6581131785) (lf 51211318) (lf 31993158736) (lf 6581131785)) (node (lf 32932981413) (lf 49180) (lf 32932981413) (lf 32932981413)) (node (lf 17071611154584) (lf 7472854959427636) (lf 17071611154584) (lf 17071611154584)) (node (lf 198921) (lf 13074975194120) (lf 198921) (lf 198921))) (node (node (lf 21649239701) (lf 28496937044) (lf 21649239701) (lf 21649239701)) (node (lf 8740695583) (lf 28495620126) (lf 8740695583) (lf 8740695583)) (node (lf 30724709) (lf 14044568262720) (lf 30724709) (lf 30724709)) (node (lf 202041) (lf 21513662484) (lf 202041) (lf 202041)))) (node (node (node (lf 9710085) (lf 210303) (lf 8315765919867940) (lf 9710085)) (node (lf 15829951401634) (lf 20416313368) (lf 15829951401634) (lf 15829951401634)) (node (lf 54368971) (lf 8738940997632040) (lf 54368971) (lf 54368971)) (node (lf 25168269069390) (lf 15348377084964) (lf 25168269069390) (lf 25168269069390))) (node (node (lf 44899979) (lf 13216058474526) (lf 25517649968) (lf 44899979)) (node (lf 31855037069) (lf 7050088977301528) (lf 31855037069) (lf 31855037069)) (node (lf 32940337813) (lf 55617594) (lf 32940337813) (lf 32940337813)) (node (lf 17144231350488) (lf 32002333776) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 75283) (lf 66684542) (lf 75283) (lf 75283)) (node (lf 15986353703) (lf 25786610716) (lf 15986353703) (lf 15986353703)) (node (lf 128723) (lf 13768341877814) (lf 128723) (lf 128723)) (node (lf 211225) (lf 11288799365132) (lf 211225) (lf 211225))) (node (node (lf 41760403) (lf 19342571536) (lf 41760403) (lf 41760403)) (node (lf 98881) (lf 14039999607838) (lf 98881) (lf 98881)) (node (lf 64342725) (lf 17069305282632) (lf 64342725) (lf 64342725)) (node (lf 211273) (lf 12943191204884) (lf 211273) (lf 211273)))) (node (node (node (lf 10231303) (lf 11841667356696) (lf 8600951750447140) (lf 10231303)) (node (lf 6587435529) (lf 6344752262828056) (lf 6587435529) (lf 6587435529)) (node (lf 31863445133) (lf 24204306476) (lf 31863445133) (lf 31863445133)) (node (lf 65923827) (lf 15349988228134) (lf 65923827) (lf 65923827))) (node (node (lf 23257750149) (lf 12392097146920) (lf 25279623218) (lf 23257750149)) (node (lf 91699) (lf 17062862831640) (lf 91699) (lf 91699)) (node (lf 111315) (lf 27702369356) (lf 111315) (lf 111315)) (node (lf 130687) (lf 21510516744) (lf 130687) (lf 130687))) (node (node (lf 28628560531) (lf 14180682603574) (lf 28628560531) (lf 28628560531)) (node (lf 8739122713) (lf 17481623703580) (lf 8739122713) (lf 8739122713)) (node (lf 58043085) (lf 8951011183467574) (lf 58043085) (lf 58043085)) (node (lf 198949) (lf 13075507343372) (lf 198949) (lf 198949))) (node (node (lf 25677872783) (lf 11564224630800) (lf 25677872783) (lf 25677872783)) (node (lf 102083) (lf 8951420279105566) (lf 102083) (lf 102083)) (node (lf 119401) (lf 15343537888264) (lf 119401) (lf 119401)) (node (lf 214359) (lf 12254120535076) (lf 214359) (lf 214359)))) (node (node (node (lf 4757210232804084740) (lf 26213891100) (lf 13494293923878) (lf 4757210232804084740)) (node (lf 15965644998792) (lf 11840176281624) (lf 15965644998792) (lf 15965644998792)) (node (lf 6020685853485730830) (lf 14591636567084) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 33484556981) (lf 29977240624) (lf 33484556981) (lf 33484556981))) (node (node (lf 21378702983) (lf 12392634017836) (lf 31724722232) (lf 21378702983)) (node (lf 15717393957) (lf 13216704909340) (lf 15717393957) (lf 15717393957)) (node (lf 25473621) (lf 7190143030029364) (lf 25473621) (lf 25473621)) (node (lf 33342017) (lf 25268609032) (lf 33342017) (lf 33342017))) (node (node (lf 48050839) (lf 34134096954) (lf 48050839) (lf 48050839)) (node (lf 5624718383880622104) (lf 8737290388000798) (lf 5624718383880622104) (lf 5624718383880622104)) (node (lf 6381115388755739682) (lf 17482160576570) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 198961) (lf 16239308625934) (lf 198961) (lf 198961))) (node (node (lf 20003) (lf 34129116176) (lf 20003) (lf 20003)) (node (lf 8036632797480068) (lf 24471694376) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 65393353) (lf 15350786721804) (lf 65393353) (lf 65393353)) (node (lf 200035) (lf 49365048) (lf 200035) (lf 200035)))))) (node (node (node (node (node (lf 5639) (lf 209257) (lf 31187877992) (lf 5639)) (node (lf 87715) (lf 6767925729979408) (lf 87715) (lf 87715)) (node (lf 60661447) (lf 28498241576) (lf 60661447) (lf 60661447)) (node (lf 120427) (lf 29972569102) (lf 120427) (lf 120427))) (node (node (lf 4758337233298133508) (lf 26219669532) (lf 16792828831782) (lf 4758337233298133508)) (node (lf 10488934528992266) (lf 39875608) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 16385086166158) (lf 8950597524426796) (lf 16385086166158) (lf 16385086166158)) (node (lf 17075377121460) (lf 28371355696) (lf 17075377121460) (lf 17075377121460))) (node (node (lf 14175577117830) (lf 14041901471788) (lf 31165816888) (lf 14175577117830)) (node (lf 15717386773) (lf 12392604915740) (lf 15717386773) (lf 15717386773)) (node (lf 31769177) (lf 14042952397876) (lf 31769177) (lf 31769177)) (node (lf 197891) (lf 12250341467144) (lf 197891) (lf 197891))) (node (node (lf 48049799) (lf 14594751899712) (lf 48049799) (lf 48049799)) (node (lf 11056284544029722) (lf 11840971626526) (lf 11056284544029722) (lf 11056284544029722)) (node (lf 117411) (lf 17070915889210) (lf 117411) (lf 117411)) (node (lf 197939) (lf 25270181902) (lf 197939) (lf 197939)))) (node (node (node (lf 83603) (lf 211321) (lf 8596691142857764) (lf 83603)) (node (lf 8033879178167428) (lf 14038125811728) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 31325522569) (lf 7471616398224424) (lf 31325522569) (lf 31325522569)) (node (lf 12814616116631596) (lf 58540080) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 7048439728771716) (lf 11566791020574) (lf 25277538346) (lf 7048439728771716)) (node (lf 14642600485) (lf 8949220450527256) (lf 14642600485) (lf 14642600485)) (node (lf 43603) (lf 34138553396) (lf 43603) (lf 43603)) (node (lf 66973415) (lf 29980457022) (lf 66973415) (lf 66973415))) (node (node (lf 9575653213215752) (lf 52512328) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 16792832795796) (lf 13768073439260) (lf 16792832795796) (lf 16792832795796)) (node (lf 38427) (lf 8950873476077620) (lf 38427) (lf 38427)) (node (lf 198925) (lf 16785836384264) (lf 198925) (lf 198925))) (node (node (lf 7610840062175368) (lf 33328787552) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 17062196767) (lf 12390727444510) (lf 17062196767) (lf 17062196767)) (node (lf 28625445) (lf 8951012525644864) (lf 28625445) (lf 28625445)) (node (lf 219451) (lf 11289873106964) (lf 219451) (lf 219451)))) (node (node (node (lf 43324037) (lf 11222518873104) (lf 15964957601828) (lf 43324037)) (node (lf 6587436581) (lf 6062590089247768) (lf 6587436581) (lf 6587436581)) (node (lf 8247326714725514) (lf 8739490753450024) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 66969295) (lf 29973585956) (lf 66969295) (lf 66969295))) (node (node (lf 72205) (lf 14178131155998) (lf 25550683184) (lf 72205)) (node (lf 16243074880652) (lf 8950045084254232) (lf 16243074880652) (lf 16243074880652)) (node (lf 8600134121530516) (lf 27430787136) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 33484296408) (lf 12938087766024) (lf 33484296408) (lf 33484296408))) (node (node (lf 7400970914441363) (lf 24201969716) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 13081309170838) (lf 33317483548) (lf 13081309170838) (lf 13081309170838)) (node (lf 8811378329097370) (lf 17479207777334) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 212253) (lf 12941578488844) (lf 212253) (lf 212253))) (node (node (lf 19528687039508) (lf 6344063994313744) (lf 19528687039508) (lf 19528687039508)) (node (lf 21998972989488) (lf 17475986551838) (lf 21998972989488) (lf 21998972989488)) (node (lf 29150759) (lf 17069842153548) (lf 29150759) (lf 29150759)) (node (lf 212301) (lf 13494289205268) (lf 212301) (lf 212301)))) (node (node (node (lf 39657095) (lf 12528862129176) (lf 13078997000230) (lf 39657095)) (node (lf 7663276553) (lf 7470652178059288) (lf 7663276553) (lf 7663276553)) (node (lf 16247378252996) (lf 45137964) (lf 16247378252996) (lf 16247378252996)) (node (lf 125557) (lf 28369310762) (lf 125557) (lf 125557))) (node (node (lf 7189451020506244) (lf 22591337512) (lf 25279635506) (lf 7189451020506244)) (node (lf 32662973107) (lf 41434140) (lf 32662973107) (lf 32662973107)) (node (lf 108231) (lf 28508203086) (lf 108231) (lf 108231)) (node (lf 34290392767) (lf 11288262494216) (lf 34290392767) (lf 34290392767))) (node (node (lf 14588969297028) (lf 17068650459190) (lf 14588969297028) (lf 14588969297028)) (node (lf 8739121689) (lf 33317503004) (lf 8739121689) (lf 8739121689)) (node (lf 48671) (lf 17479207796790) (lf 48671) (lf 48671)) (node (lf 208165) (lf 25269673996) (lf 208165) (lf 208165))) (node (node (lf 7824008820894862) (lf 11839102539792) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 5840188786643076100) (lf 6415398032922664) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 12674634408300584) (lf 29966233608) (lf 12674634408300584) (lf 12674634408300584)) (node (lf 212315) (lf 22322114598) (lf 212315) (lf 212315))))) (node (node (node (node (lf 69253) (lf 207213) (lf 11429457447972) (lf 69253)) (node (lf 5263726381306497570) (lf 13213483693072) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 9816541705) (lf 6415947788740648) (lf 9816541705) (lf 9816541705)) (node (lf 62773995) (lf 29967806478) (lf 62773995) (lf 62773995))) (node (node (lf 27017941639) (lf 51147804) (lf 22831718442) (lf 27017941639)) (node (lf 31452124834) (lf 27688737816) (lf 31452124834) (lf 31452124834)) (node (lf 13040393805) (lf 14591639726124) (lf 13040393805) (lf 13040393805)) (node (lf 126583) (lf 31733897264) (lf 126583) (lf 126583))) (node (node (lf 74257) (lf 26217594924) (lf 16793103034430) (lf 74257)) (node (lf 25414690469) (lf 47737884) (lf 25414690469) (lf 25414690469)) (node (lf 31765017) (lf 17478939341876) (lf 31765017) (lf 31765017)) (node (lf 201987) (lf 15961199505416) (lf 201987) (lf 201987))) (node (node (lf 7656974857) (lf 17068653080640) (lf 7656974857) (lf 7656974857)) (node (lf 50428588) (lf 7470927861274654) (lf 50428588) (lf 50428588)) (node (lf 124651) (lf 17488066179130) (lf 124651) (lf 124651)) (node (lf 212277) (lf 25270185998) (lf 212277) (lf 212277)))) (node (node (node (lf 3412485) (lf 199555) (lf 13078728564772) (lf 3412485)) (node (lf 13838863879) (lf 17061789089808) (lf 13838863879) (lf 13838863879)) (node (lf 15969948371080) (lf 14591099696168) (lf 15969948371080) (lf 15969948371080)) (node (lf 62245581) (lf 29980442686) (lf 62245581) (lf 62245581))) (node (node (lf 19667467) (lf 42810398) (lf 16792829880362) (lf 19667467)) (node (lf 23264578189) (lf 8949357889481752) (lf 23264578189) (lf 23264578189)) (node (lf 108179) (lf 28501911606) (lf 108179) (lf 108179)) (node (lf 31779433) (lf 31730792556) (lf 31779433) (lf 31779433))) (node (node (lf 21647137417) (lf 55658068) (lf 21647137417) (lf 21647137417)) (node (lf 8470687283) (lf 17478939338780) (lf 8470687283) (lf 8470687283)) (node (lf 113355) (lf 14592713467956) (lf 113355) (lf 113355)) (node (lf 197903) (lf 11291505739788) (lf 197903) (lf 197903))) (node (node (lf 14864921995400) (lf 20438855696) (lf 14864921995400) (lf 14864921995400)) (node (lf 34276212383) (lf 8949221255833630) (lf 34276212383) (lf 34276212383)) (node (lf 62247653) (lf 17480549974080) (lf 62247653) (lf 62247653)) (node (lf 222127) (lf 12941580586004) (lf 222127) (lf 222127)))) (node (node (node (lf 51714693) (lf 12528860032016) (lf 13494293399588) (lf 51714693)) (node (lf 7663276583) (lf 10878093638680) (lf 7663276583) (lf 7663276583)) (node (lf 14649955853) (lf 8950871865464872) (lf 14649955853) (lf 14649955853)) (node (lf 62511336) (lf 14522670142502) (lf 62511336) (lf 62511336))) (node (node (lf 10346576397) (lf 26213924894) (lf 31724722224) (lf 10346576397)) (node (lf 8737018385) (lf 14039199553560) (lf 8737018385) (lf 8737018385)) (node (lf 45639) (lf 34141699136) (lf 45639) (lf 45639)) (node (lf 33355323) (lf 9776440286216) (lf 33355323) (lf 33355323))) (node (node (lf 7121154581) (lf 17478949076020) (lf 7121154581) (lf 7121154581)) (node (lf 16930540702870) (lf 14594320924700) (lf 16930540702870) (lf 16930540702870)) (node (lf 25475613) (lf 13218592358454) (lf 25475613) (lf 25475613)) (node (lf 220445) (lf 6696731814679564) (lf 220445) (lf 220445))) (node (node (lf 81439) (lf 8947707548285968) (lf 81439) (lf 81439)) (node (lf 25953925280) (lf 8739489411272734) (lf 25953925280) (lf 25953925280)) (node (lf 61198023) (lf 8953900622737486) (lf 61198023) (lf 61198023)) (node (lf 201041) (lf 16380507249684) (lf 201041) (lf 201041)))) (node (node (node (lf 52252295) (lf 13216056901656) (lf 12943195923494) (lf 52252295)) (node (lf 22726658697) (lf 23125317656) (lf 22726658697) (lf 22726658697)) (node (lf 8318657665534092) (lf 7190004517333036) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 30722645) (lf 15350794586154) (lf 30722645) (lf 30722645))) (node (node (lf 73231) (lf 14044989790248) (lf 13080612338738) (lf 73231)) (node (lf 16654319568018) (lf 21231582236) (lf 16654319568018) (lf 16654319568018)) (node (lf 126687) (lf 55623764) (lf 126687) (lf 126687)) (node (lf 17556546632894) (lf 11425701448712) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 77335) (lf 26222821434) (lf 77335) (lf 77335)) (node (lf 16255314457) (lf 22590017566) (lf 16255314457) (lf 16255314457)) (node (lf 12391577405141072) (lf 25795002426) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 204071) (lf 16792822016012) (lf 204071) (lf 204071))) (node (node (lf 25946308241) (lf 37778448) (lf 25946308241) (lf 25946308241)) (node (lf 30791799493) (lf 7189454224644136) (lf 30791799493) (lf 30791799493)) (node (lf 33481412297) (lf 16247762769928) (lf 33481412297) (lf 33481412297)) (node (lf 211297) (lf 16240655521834) (lf 211297) (lf 211297))))) (node (node (node (node (lf 99973) (lf 205711) (lf 11429465836580) (lf 99973)) (node (lf 24338846373) (lf 7050087903559696) (lf 24338846373) (lf 24338846373)) (node (lf 14114132489) (lf 7190003980462120) (lf 14114132489) (lf 14114132489)) (node (lf 65920747) (lf 14522665423892) (lf 65920747) (lf 65920747))) (node (node (lf 27017945737) (lf 27423184924) (lf 16790399770666) (lf 27017945737)) (node (lf 88621) (lf 34131213336) (lf 88621) (lf 88621)) (node (lf 13040393745) (lf 24474840116) (lf 13040393745) (lf 13040393745)) (node (lf 33353271) (lf 13080613125170) (lf 33353271) (lf 33353271))) (node (node (lf 6581132809) (lf 47269428) (lf 16381591477316) (lf 6581132809)) (node (lf 32930883237) (lf 53516316) (lf 32930883237) (lf 32930883237)) (node (lf 65385161) (lf 13218323922996) (lf 65385161) (lf 65385161)) (node (lf 207763) (lf 15968187240456) (lf 207763) (lf 207763))) (node (node (lf 5047131659050690568) (lf 17481641819208) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 8740697655) (lf 24200636446) (lf 8740697655) (lf 8740697655)) (node (lf 8530729332999330) (lf 13769690353728) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 213303) (lf 25270198286) (lf 213303) (lf 213303)))) (node (node (node (lf 5511685) (lf 215421) (lf 16789594464292) (lf 5511685)) (node (lf 5299825683971458054) (lf 39860248) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 104011) (lf 7190828614189096) (lf 104011) (lf 104011)) (node (lf 122479) (lf 14522669618212) (lf 122479) (lf 122479))) (node (node (lf 44898955) (lf 13424767036446) (lf 25279620144) (lf 44898955)) (node (lf 31855040141) (lf 20426290200) (lf 31855040141) (lf 31855040141)) (node (lf 6128138514200037396) (lf 50364474) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 6777679273082794040) (lf 29981974596) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 21512920204) (lf 65095288) (lf 21512920204) (lf 21512920204)) (node (lf 15988453943) (lf 24452819996) (lf 15988453943) (lf 15988453943)) (node (lf 128735) (lf 17478939361332) (lf 128735) (lf 128735)) (node (lf 220433) (lf 21511577612) (lf 220433) (lf 220433))) (node (node (lf 15481371) (lf 37763088) (lf 15481371) (lf 15481371)) (node (lf 17480567057566) (lf 8738252460682270) (lf 17480567057566) (lf 17480567057566)) (node (lf 64346853) (lf 7473269960645704) (lf 64346853) (lf 64346853)) (node (lf 204101) (lf 25271754772) (lf 204101) (lf 204101)))) (node (node (node (lf 69127) (lf 17064345530384) (lf 16380511444004) (lf 69127)) (node (lf 14107824679) (lf 8947708622027800) (lf 14107824679) (lf 14107824679)) (node (lf 14649952781) (lf 17065010315304) (lf 14649952781) (lf 14649952781)) (node (lf 124531) (lf 28369308710) (lf 124531) (lf 124531))) (node (node (lf 23257750155) (lf 11842341328936) (lf 31165816880) (lf 23257750155)) (node (lf 20899323729936) (lf 14588955371544) (lf 20899323729936) (lf 20899323729936)) (node (lf 36375) (lf 52478024) (lf 36375) (lf 36375)) (node (lf 63085) (lf 10188757149704) (lf 63085) (lf 63085))) (node (node (lf 4974933052512019460) (lf 13768365740086) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 7664855577) (lf 14183076237340) (lf 7664855577) (lf 7664855577)) (node (lf 47693) (lf 8739767510407222) (lf 47693) (lf 47693)) (node (lf 217375) (lf 13075507339276) (lf 217375) (lf 217375))) (node (node (lf 10069198377856014) (lf 7048438636105744) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 99907) (lf 8739901728136222) (lf 99907) (lf 99907)) (node (lf 64868007) (lf 17488066179168) (lf 64868007) (lf 64868007)) (node (lf 218453) (lf 11429486808100) (lf 218453) (lf 218453)))) (node (node (node (lf 9804456457) (lf 17476664491032) (lf 22301143078) (lf 9804456457)) (node (lf 22726396040) (lf 7048714587756568) (lf 22726396040) (lf 22726396040)) (node (lf 6020685853485732934) (lf 12530045447212) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 33484564149) (lf 16383600024618) (lf 33484564149) (lf 33484564149))) (node (node (lf 9505142734590982) (lf 17480963652648) (lf 26355992632) (lf 9505142734590982)) (node (lf 7664330261) (lf 44060700) (lf 7664330261) (lf 7664330261)) (node (lf 126615) (lf 66649184) (lf 126615) (lf 126615)) (node (lf 65089) (lf 12942114313224) (lf 65089) (lf 65089))) (node (node (lf 40185491) (lf 28505319482) (lf 40185491) (lf 40185491)) (node (lf 16255308313) (lf 7048440515153950) (lf 16255308313) (lf 16255308313)) (node (lf 58983) (lf 26868748346) (lf 58983) (lf 58983)) (node (lf 199979) (lf 21512085518) (lf 199979) (lf 199979))) (node (node (lf 25812090000) (lf 28491950096) (lf 25812090000) (lf 25812090000)) (node (lf 7473132551373956) (lf 8737566608087080) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 61196969) (lf 14522663326732) (lf 61196969) (lf 61196969)) (node (lf 220075) (lf 31717382192) (lf 220075) (lf 220075))))) (node (node (node (node (lf 99975) (lf 200053) (lf 11704337454116) (lf 99975)) (node (lf 24338844293) (lf 7191375148781584) (lf 24338844293) (lf 24338844293)) (node (lf 5912387943877871624) (lf 8738116363905064) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 61707947) (lf 29973626916) (lf 61707947) (lf 61707947))) (node (node (lf 7047339141565572) (lf 51167260) (lf 13079533875242) (lf 7047339141565572)) (node (lf 6051088909) (lf 7049264343574552) (lf 6051088909) (lf 6051088909)) (node (lf 13040390673) (lf 27696077876) (lf 13040390673) (lf 13040390673)) (node (lf 65400551) (lf 58554424) (lf 65400551) (lf 65400551))) (node (node (lf 10876099081) (lf 83514) (lf 16386423315560) (lf 10876099081)) (node (lf 32932981397) (lf 65073180) (lf 32932981397) (lf 32932981397)) (node (lf 47691) (lf 8739492364062772) (lf 47691) (lf 47691)) (node (lf 200969) (lf 13487292057608) (lf 200969) (lf 200969))) (node (node (lf 21649239689) (lf 28505325652) (lf 21649239689) (lf 21649239689)) (node (lf 17062723127) (lf 41467934) (lf 17062723127) (lf 17062723127)) (node (lf 27576901) (lf 8739768852584512) (lf 27576901) (lf 27576901)) (node (lf 205113) (lf 25274951700) (lf 205113) (lf 205113)))) (node (node (node (lf 18098693) (lf 211867) (lf 8597240898675748) (lf 18098693)) (node (lf 15828072088710) (lf 13214557419544) (lf 15828072088710) (lf 15828072088710)) (node (lf 61709003) (lf 8950047231737896) (lf 61709003) (lf 61709003)) (node (lf 66969323) (lf 29973573668) (lf 66969323) (lf 66969323))) (node (node (lf 53288587) (lf 13426109218846) (lf 21000240) (lf 53288587)) (node (lf 31859235469) (lf 7190826466705432) (lf 31859235469) (lf 31859235469)) (node (lf 32941386389) (lf 49210) (lf 32941386389) (lf 32941386389)) (node (lf 33484826856) (lf 16248993536104) (lf 33484826856) (lf 33484826856))) (node (node (lf 13380115) (lf 13218341486644) (lf 13380115) (lf 13380115)) (node (lf 5588619561984091158) (lf 26862449692) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 108187) (lf 14043220833334) (lf 108187) (lf 108187)) (node (lf 213273) (lf 12941310052364) (lf 213273) (lf 213273))) (node (node (lf 41760395) (lf 19352533008) (lf 41760395) (lf 41760395)) (node (lf 8740696625) (lf 14177439085598) (lf 8740696625) (lf 8740696625)) (node (lf 64342693) (lf 17481623715912) (lf 64342693) (lf 64342693)) (node (lf 213321) (lf 8597238751192084) (lf 213321) (lf 213321)))) (node (node (node (lf 37556871) (lf 13423423281176) (lf 8601226628356132) (lf 37556871)) (node (lf 14105727525) (lf 6415121007530008) (lf 14105727525) (lf 14105727525)) (node (lf 31867640517) (lf 24472742956) (lf 31867640517) (lf 31867640517)) (node (lf 64349875) (lf 28364529706) (lf 64349875) (lf 64349875))) (node (node (lf 27552717445) (lf 12392071981096) (lf 13080607617074) (lf 27552717445)) (node (lf 7933291059) (lf 17475181264920) (lf 7933291059) (lf 7933291059)) (node (lf 114393) (lf 28507678796) (lf 114393) (lf 114393)) (node (lf 33349183) (lf 13078211099656) (lf 33349183) (lf 33349183))) (node (node (lf 24333593221) (lf 14592999467062) (lf 24333593221) (lf 24333593221)) (node (lf 7664849433) (lf 27405621276) (lf 7664849433) (lf 7664849433)) (node (lf 58042572) (lf 14592981903414) (lf 58042572) (lf 58042572)) (node (lf 199973) (lf 15961736376332) (lf 199973) (lf 199973))) (node (node (lf 25677346447) (lf 8737288508952592) (lf 25677346447) (lf 25677346447)) (node (lf 104131) (lf 17063668138014) (lf 104131) (lf 104131)) (node (lf 16267907625) (lf 29972566024) (lf 16267907625) (lf 16267907625)) (node (lf 217431) (lf 22053679140) (lf 217431) (lf 217431)))) (node (node (node (lf 4758336132710927364) (lf 83484) (lf 25276489766) (lf 4758336132710927364)) (node (lf 31182900360) (lf 8737564460603416) (lf 31182900360) (lf 31182900360)) (node (lf 32132404879) (lf 23110644780) (lf 32132404879) (lf 32132404879)) (node (lf 33484548789) (lf 58486832) (lf 33484548789) (lf 33484548789))) (node (node (lf 27821153927) (lf 12530072972332) (lf 31993158712) (lf 27821153927)) (node (lf 15717393941) (lf 22573764636) (lf 15717393941) (lf 15717393941)) (node (lf 23374409) (lf 12531129150516) (lf 23374409) (lf 23374409)) (node (lf 62049) (lf 13074970468360) (lf 62049) (lf 62049))) (node (node (lf 41758355) (lf 34142485562) (lf 41758355) (lf 41758355)) (node (lf 5624718865319612440) (lf 8948396622106654) (lf 5624718865319612440) (lf 5624718865319612440)) (node (lf 118501) (lf 14596199980090) (lf 118501) (lf 118501)) (node (lf 201009) (lf 12941310576654) (lf 201009) (lf 201009))) (node (node (lf 22051) (lf 12388848396304) (lf 22051) (lf 22051)) (node (lf 101959) (lf 44069928) (lf 101959) (lf 101959)) (node (lf 65393321) (lf 29967294476) (lf 65393321) (lf 65393321)) (node (lf 199017) (lf 41984056) (lf 199017) (lf 199017)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13f8b3a3598ce68a9903e4189001411de020ab848a1389de62e3878a8a8903b8c585b13c3c40614b88be764809a1159e1a1879e0e18e9e4e3a19dae0878f0e22481d93c3c09a6f5827e32c84020ab81aa40e90463849e423c384e217186627795bd7258896678f98df1ed88c61fe50473598b3a32c82ae12281aa3898ce63db903e78f8e1a23190028c0503b3d88f6e78f88c60764f6f1ec8b5225987d53a1c406028863611548bf14b9e0214d8e8677c48b722f88b62a34e8730a840614742af78084060ab852e3a1844e0269d9214da30e77c4e870ab852e8ad9e3e1ec81aa7808b322dd8b7e7919e4e154853a7649df278a809a8ac816e18d861e76b9e0e78681d6259807e2248e261f54e774178f0d38dce363a14e732a088d90abc2ae78a4e5b1ed87f92e9c0de27c4b473db902e41142af2e99e4e78084066f58e5a18d9dae78682ae0268572113a2b62da9e3e79089661348d665f9a2da5fb42af3969e1a1879e0e18d9dae2e99e4e06a9d9201b8b468ad9e3e1ec8b522598e261f588920ab88ae7918b760accc2a31a42af7648b468ad9e3e2e99e4e2d48e5a18d9dae01b87b225981aa1879e0e7868e261f5827e32c9e021019df26378b76113801e39d8e1239c8efa40e82ae0ac8ce606586ee1ba85a139dc15a396863676b861e783827e2e99e4e32c840278681aa1018eea3c385161718c1a1989e4a7798baa11f4e2709f8cb21008f623db8e123898f0e39d90468ca85c5637de3e76490227914b47396863676b806e1879e0e09f8ba67938cb21009e1a06a855a15d843e1109df27918c160568b461458eea3bc8e123888e72404903a3c585c6637889222b9e3e1ed87fa258a32b33986c60ab58df3139e45396cba679381aa8c29e3e2d48e5a2dd9e468ac9d9223588ae637855a4089df18acc4060268572111502330583fe8ca4e5b2e99e4e8c29e3e2d487b2101844a114855a15c857601680a277c9d927919dae0ff815a30588ae25985161f58eea4178f612e9c4062df8ba678a863a1568449393c0d211f4e2f4188efd2e9cb7e1018ba6112863a78a4ba778a9df28cd9e4630583fe18e85728c29d9278f815a22b8b4a40841ab2e98e5a14b8e2e793a33606a4e2f1798ba6101a33a11480a276b809a764805a396852e8c29e3e1eca2b22d49e2a156857677c9e4638b815a22b85168b58e4d8cece5a8cc8e5a14b8ba62dda33e77c9e4638b8b32179a30a78fa2b28cac15a22b902331390123848eea1454e5b2e985e6780840611284462dd809a791a33a3964ba717984064089e1a2e99e0e8ab9e4e182a3298d1e33679150238ac852e8c49df278a8572764815a15d9e464089e198bfc4e232a502377c8c161458eea3848efa8bf4e3338c90218d0d05e3b462b30ff9df28c4840278385e6101a2b28caddae028828a8ca633f8c48e598cec552764633715d9e298ccdd9215c9e298c2c40602a8b821144e5b06a9e4e179840611180a28c29dad38bde4617984063038c1677ca312111802214841ab79185e61018b7e1128452016809a02a80a27649e3e76b81aa305a33106ade462d288ae1ec8c4e406901e3888e2e3da8e5a1f582aa06a815a8cce31277c4edb3888ed98cbc09a1154ba7179840617b85f276b9e4e0288b7e11540d71ee80d62408ba6205632b1158b06177451330585118c9ceea384a3233be85a5143c52e1439e018c7e2fa78e631b169a3173b4905e3be63131569e298acc406179a2b18c3c09a76480227808406154a2de791630b1829e198c1c4062df8cbe1158026176450f14385127648c1615e9e458c0e2e62068bc98bfc48a780878a169450f056853614362af101a2ad8bec77e16962f73b5a2f34188eed8bbc7028bade0e1879e298b9c7b602a8b821fc62e31ed80aa2e087f58b7cc2a14962db28989918b5d05e3ba62d33b590623c462cf8a88fff3b48e123ff8bc18b2c01217148e300c8521235c8e229788d5220c88223662c73f68e598b0ce568afd04a3da62bb32f85dd8adc40602a8b821134ec34128ec18acde1a17b860a7839e4e8abcb7e32f85de0098455393ce4e3d881aa0aa87d58aacc3614862a7138863a7909e4e2ce8b862f062a30ff80ba11a629f41f8ea1084c21200c82158a6c0b62e2846989dc17a30a8529806cbaa3078c913e1d0363e15d132b4a275212c3fa0fd83fe8064843212884227c5d0f7449d0e27c629789683d221ac37e015485f21a89c22174c3330c8c2e2a3629328c83558a3ca320d6628b3f88bcf41a8fa52f2cbce2b88bc98a1c38a3ea905a3a462832a7838a2b7a27f3a3906a3f844fb101840a13e627b0b1835589dc806244627333185dd89bddda77d84ae781626b30d8529899c33239ecea241f8e79898ca360d650873ac8fee421625f3558b2d0d7c36e1c1434b0d789ca0d2494720987ce2518f9f3d990623e7625b0bf837a0f4624b2b38366892625716f867d894c136218624f16f8615892c73a05cc2ea0e9416b05a81722a362470fd8421) (ReplayFast.packedGroup 6 0x5f3c94e8c04eb38cd97f25f48d9a34e8ad68c491ae46c97ca3ac8dd62988cba8d897ce8cc8d8a2d88d158d8c65a1d1a3613acc3722b3872a1d697ce05c85be3ac835e3fb8f4d5f5d7d65fa636733b8cfa8d6636317985d68d7c5be87257d738197d68c487a98d6cc7e8d5cc862cb635328d83518d3c6ae19f634b41f8fdd8aaca368aa437f0df81f20f06323281894e8c86347350a33f28b8bfa362507b41f90798cecbfa32a63138c497e633f87218cdcdea5fa63333508cea289875a3628dd63778b962a2a2a58cbc3723668ace0ba85be1d187063d1906a3a983a5419d06a4194fa72b387320dc83a53dfcfa641a8f7d8b6ca368b64fab4168fa98c4d7ea8c48dea5fc632b41a90818c8c9720caa31f3e9906a39f631357a97d20db8aaa2538cce1c88cee33ea2ea52c8a060a8a30325ca2ef3ea905a3a4838d8bacd3a46b91b228da2ca36262db0f682f20d462d32e58dd18b2cd3a2b58bd22cb8da631f8dd18aac2fa0d462a72548cf630c8b2d892ce065f55e4f3fb8eb1792e27e0e35e4741a8e8d790c2fa354869578fc3668929e3b0e39e1b3a8907e3a25e0f34e9e0333f9df32898d81779ca122b744230208421770caba1f6898976bc16e8aa4bb32ec8bae27c5d9f3548dd5085c40a2ec821540ac40e40a5d932d78c6964dc7861694eef3bb90623bf85ad4f1cb7a2608d19210cb662108c094a1cebe4188efe16a4527103816e1598525144c3f61c08542144504728b8d8140acc2a05b856e1494e2f1688e2e3af4e1f19a8b8e387445f2e8845d401c1822a34903189850d076c41224041d307480220764f7328d8355238cbaa30d88e21214eeb1048ee93c4cb7a3424ef33068ed1033c20603389f13bac28a18ca2b93b4c1621454e530ee8765388cd4228b8c063614e1f0fd849211947d71ec88ae1f54e1b8b58eb9384cfda3dc4d8f8d08eb922ec1d622e88ca2a3480b202805535fc7b225987d1240c03201084862c585e122fc15608981a11feca2227c443b02989820b542af3158b2d085c0de12041ab78a82ae4f1842e10c843610e84e27909e1a4119df20ff88be12281aa780857615c9e4676492863058b3605690221459e3e3ba8e123be901216985aa313877e08782262249e3a7709d9e8b987fa0ee80d228882162198902327450f35f89c6363450b4129005117c0d2121443b4119de677c83fe0ab848a78684fe2da843a1179e0e19884663b58e1a3bb8f1278a850a4119df20ff88be06a84063a19dae09f85c62bd8cb21459e4e056863a8cb9d91142d04677ca2a68c4445f0ab848a7869de61179e3a19a9e021df904677c83fe10e84663b48e1222fa321117c8be06a845e78a861e62e445f10e90467799df20ff88be0ab848a1179e4a306850a119846a8a8865a0039d9e1458eea3bb8e123868efa40aa2da1de9dc20ee876e36e8c71142d04677c9e4a30683fe22f8ed63868eee8b2445f4119df20ff845e1438e1e142a2d1387c2ae4119df20ff845e13f88be1458c163259e452bcd062394445f8ba9e1910ede1a4119de677c83fe2ba8af210e993619686621179e0e8b48ef23888e1e78a85728c09d9209e828a056801a01b9dad8b4d04677c83fe22fa2cb8a9851564dc43a4119df264da2a7056a33164dc2ae10e842e7798aea786904677c83fe22f848a78085163ba8eee3848e1a3be8ed611880ae02e9d9e8c7a2ee22f82ae12281aa780992e1e285a264d821e1d5820510ec2ae22f81aa8a9843a62e62a72bb82ae13f8b6a4119de677c83fe12281aa10184568a99e2a1878e867839dae8b2827e003a2d18a9de1a10182ae13f8b6a115a2a677962cb4119de677c83fe22f82ae12281aa2ba8aee1458eee3bc8e1a3889e1a3b58f16198a2ca11863134119df20ff88be1458c168d1630f3bc8eda8a863030ab842e10185d18bbde1a0ab93c605490467799df20ff88be12281aa8bb9e0e1989e2a15d9e4630585163bb8ef23868e223b58f1611984622bba2c98bbd3c68bb9e2a0ab842e05480424119de677c83fe22f848a10185767918c161458eee3868ed6119865a17462ef054904677c83fe22f8aea145a2eb3ba8e123be9e021e2a2db22f82ae12285a678062d3171a2d21184e0f38380194f1de1a4119df222f81aa62e98c28bb9e3a780878a6319e2a1e49dc1411e31222f9e02411816e05e9d9209a9d9e08993c58a9c6628ba50478c490456f5c22616852877649e461ed9e3e23588ae4a1503f0fe86621704e17385801922fde0222f8b76791853a77c8b0214b84061549d9205b852522fde2a14b9e023a19dae22f805a01b807e7649e3e40f9e4614e9bd540fc8c6076821e40f48bf14b9e0222f9e46154853a7649bd777c816e411c4061464f0f412901922fc52e3a19dae06a840622f9d92026845618e861e7939e0e7869bd63c3903e22488c678f8b523898f6d40fce8676b809a101845618e9e4e6f581d605b816677c9d9e18e9e4e1879e0e32c9e1a0ab848a06a8c6a3079e4a4119e42)) (q (ReplayFast.packedGroup 6 0x2b188f125cc94e25c496b25389690eccace0ec43a32b383a10ebcace0eb4dc32b28dc123ecac623e48ef2b188ed23dcac623d44270fd8425106c3f61064f533d78f513cacf5e3ca4fcf3fb8fcd3f0cfee3f04e9b3fb8e99390d04a3904f3b4128f393f4d0623f44e174188e153d9d0623d94ebf4188ebd3fed0624054e6b40d8e693eed05a3ee4ff741690553c8d05a3c84fbf41a8fbd3e3d06a3e34f1f41a8f1d3f2d07e3f24f4341f8f413d5cf5640c4fdb3d5900d3ddcf563dd4e633f68e61391cfda3914f3f40b8f3d2bed05e2be4e0f4178e0d3f5d05e4094e5f4178e5d2becff62be4fd33fe8af9294cfd62944fcf3f48a513f2cfca2944fbf3f38a5126dcfbe26d4fc73f189b53eecfba26d4fc33f089b5920cb8a11bc3fa11b647f0ba83a72b383a591eca122b7cac22b749872888aba26164770bc83c58b4cad68b4647328da4098bac4128ba4f6f01f8f6d117c40a1174ef30ff8ef1393c40a3935daf1039dad89dc40e89d62bb104a2b98abc62e8ab630718ba30589cc41289c626b103a269115c406115445310184511fac7b61fa47f71ed87f5332c95a332428f257828d112c406112444f101844d111c40611144831028481121c40a121451b103851911fc40a11f447b102847911dc40a11d49972548995262c95226249932548991223c7be22347ef1ed87ed1fcc7b61fc490b2b48909205c7ba205452b1038529147c40e14745231038521243cad224349072b48905244cad224449172b48915378cad63784dd32b58dd1376cad637645df10485dd178c41217845db10485d9174c41217445d710485d50f3cada0f343c32b683c10f1cada0f143cb2b683c9375cad63754ddf2b58ddd8ddcd468dd625b2b6a25991bc2ee0d3646b3698da2321a4675b6a46346b850d0f4cada0f4645f1caa41d916c3a229388f1779c2e62848ac20cc9046779645721e88d98b4cd4e8b46453182860e820644f34e8d82362a44b33a96d9911e38a3a964430d4835a0aea3990dfcada0df643f0c2869590ecd3a3624f6b3138f0f3c38f6990dcab68b26433338a3e941ccfae41c642f333850d90ac2fa0d5642734e8d823628cee5b650534148d6d07cc1f207e80558e9ca1e2ada3a58facab68fa64238928321907cace0b883a5906caaa0a8a2c98fdc9268fd57db10197d9905ca1a03da2653e0d05a3e04e9f3d78e9d904c3225f5a2c9903c63e0d44f174128f158cace923a083213d1e32a3d1640b3508d89901cd9e1d2a33579bc19679b5d9f2b6876276764032b68c8e0808dd227989118ffc1be015496f253896d8fec1960e463f720088395f3caaa5f363f328d8d818fbcd8a2e789f18fac2aa5f363e734e8d8138ac2aa0e3401b0068fda38a63e32d78b2d8f7c12e09c63db03a833105ccace1d481718f5c12e0d26373201a3718f4ca3204b827609c8166075809e025885a8b7c9ea0d34faf3fb8fad39bcf5e39b4f9341f8f910cdc40e8b743230cd89a60c863cf35ea3765b663cb2538a020aa8cda2aa8971261c9522615dc32549dc18f1c9ca27b8d818dbca068db63c384188aa7a363bf0bc8ada0f583c20d6835207ca3bd89be0d6136a26d8efc2b68e663bb0a8838d263c95226363b72ad829e5f8a3b35f583298e9c94e0a8a3a58ebc36e5f846930aa8aaa33697cd1a3c68e27b86915fac2e28c84e8f3a397e98eac94e8e9ccd225c63a32ad8a1e334a3018e7c12e8a350532f390518e6c12204480558e5c3728e4c67e1c1a38f3cba38b41a8f458e1c94e1f189698e0c8023edd07e3ed89b58dfcd463538b2d3e5d0363e5636f0a88329895cd261aca2555fbccd28c84e8f3a38dfe5fb633716f835d263c2c626357f305a80555f9cd4236057e30a7838d5f7c9ae0c957db2da84493a3ce8e8cd97f15f4ca0a24f8add57ac5ba1a54eb73d78eb552cdffa80586067f050473f98e834168e81410cd3e34d8b2d3acd04a4104e8f57a8eb234e8d825fa8ac228d94b241197de2708a2e5f697e228997e62a497d27798fe241a8e8e0dba36e0e357e32b589265f8887a8dccc8e241634b2b5875e0f18a8a375504741195e93a8e34a3a8504734e8eb28dc90465f6637b3698da22cb637334e8eb2360a36e2ac89f628997e625387c625b8bce8dc63772568da233263732ac8d3a3ac8fe236089f628b97ea5f68ac224c8add8dbcd3a3ac8d8228d8a2652c82a25f9636b2548aba2636363254898d261c7da261633306383918c4c95226162eb0a285d18b2c36e0e3624b0e397d77918e7d5f2c3660b89e3a0e9414f39e8329052c14a007814d5b6cbe68b24eb33ac97e946cc7621a551af33b8cfa2cb4eb3892a3365fc8d3a2b591ae377875e3ac96d946be3365fc97d25f58d3a2b58cce46b91b23ac96da1d783da57a97ea37594b22ad836e32e8a128c097e633da3593acd5ea5f483728c497ca5f98cfe3ac57cb8cd97f25f48ab60dc8cce5fa89fa5f382aa0a897ca52c8cee33ea2e98c4cab633389f628d8a2652c97e68c0c2a2) (ReplayFast.packedGroup 6 0x4f4de52765823a7bb483b20e98c9215cbfa8cf850e2798cfa219a59e21553cf1aba3b54f2c7221e652270a7a5a5346cc8e34652233a99e460e4521f31b8c99484e24a0c9520f0d9a3a13efce9a3d343233a8a5890b6c0ea0c842d30b680260b4483b58298c63ef883a37a94f9482ca2e2fe885520ed4f620e920a483a59120ecd960a88aca53d8aaa2539212350a33e37a921e486990a63f836e90da43240c8e8a3a498ea333a29e3f28f823a0850e360991e21b8bba2ff8bd22f989c227297223a383de1d580f64f3869620e85ce24a8b2e9299915484c2a22aa8dea63c98fe1d2a5ae40d93ce0f7972147fc2e6338a3213efd4f658298c647f94fa54094fe42f90ba2aa894e34e94ea0db8d9a90c94e2909a33e27094ee481875e5238fbe1d6a57e5394fbf2b08ea68a78fbe3f7886e2b7892696194f1481cd3a375a46a37751ff53d960a63191fe48182a248399228e9a5b23ec520f0a88dfe64a92224898ac22aa894e354875a3758dde2988d922a08da23239902646a35a0dba4363a28e923f28faa21c896e64487c231788cd481d4f635082a2481921e48699261d68dd664198fd481cd428cf82a22aa9206643a5aa3a49e463a08faa3f8896e2b7900e20993d20c983de0b89729481cd421d68dd63778a623648a822a28da63688c8648183e60c283d21a5869e3938bfe1e6850e1898721481cc862b082a22aa894e0f7879a1c892060dba4365f38e8a3a49e463338fca3ea8fe2143896e2b78c961f088962339716483921293551ff58291fe482c2a22aa920263c99220b986c65fb520337f98d147fd8c658294f60a88aaa47f921e48698f264998fe482836e5c8a4d65f351ff631960a53d93ca0f982a25f491fe48098f634e875e63b8dd6641c36e36897ce5b6a42d5f4c2a22aa82e648293d296a99063a49e460db8e823ea8fe25f3a36e0c9896e4038cce1af80e61f0990e5f48e8d482cd3a1d78dde3758c8631f8da21e682e60a88722481836e90d97ce3a48cce3a0850e8db8bfe96d5207482920691965c75b6850d970cba212153cb0a88aaa08783de4f2a5c25ca8d3a5c3a4363a49e463a08faa3f8832625b8ade8cf88265c465c30a88aaa97191fe48098f6935a5c1971c2a22aaa5c2333850e94d8bfe3a48e8e3a086be8db65c30d99031917e45e1e664d734e8cce14390362f48be693565bf008813d95ee57a3a265bb02681c596dc6be3a365b33a7a43663f65af0b982a22aa836e90d90323a48cce3a08faa8db832625b86be03980ee1f08e8e5f4990996ae43664164b392c88f98c8c6ae8c865a71ab83298f6c6ee8f665a38d68dd1967c092396659b1ef8a8d965cb7e3416593379992164acdfe37a992953fcdfe53f658f34ea33d962ca922b765873238905960e29e3f7900d95fe4de53a657b8a7a4dd95dcd428f9875a3628dd63778cfa95ccb968de656f3758dde8f98d8a3698da295acb962d88b2d959e37a37465630268455957cb6e3078b2d936c1e693688f5956cc0636264c71d6a37a375591f0dca4c54f2c2e60b893ca0f7970953de55a53d8a12647655b28189fa53e65573dd8ecd954cb721fc4f9b3748dd631b872a3e688f905cc36605c654f0d983a5952c81627c4f9b3e68eb60ea65472c58d09950c2f6050653f05981c594ec80624165370d9838d94ccc8e374652f27b835194aca8623665272de87f58a5c8028a5652328da51f2ff8d89946c7f62dc88d9945c0d212165133a88add943c12a0d2650b34e8dd1941c12a0d665032fd8b2d93fcc022178502029a4fb2e08e598a4c1368a464f727b835993ccf963fa64ef0bc8359939e4e625c64eb25ba4e72f3a4e33f88add937c7460dca47d936ca4e0e864d78de872a37564d303184f1933de460e25047411a281932c7620f164c71d3a41d930c09e1fc62a72ff850d5f7e2a625c483f0a9a2a692f48373e0883520ec83e20e89665f764bf2a982a6338897146cc30a35491b1355c4723558bb592ec0be04f64b73758dd21ca8c6e0eb88f692ccf963ab64af8c7832192acd4a1738cc926dc9b63e18839929cc8224164a301082c93dfc83e3df8969927e37e374649b1f088d523fcc3223f888d925c80624264930b986c60cc648f0b883660e8648b0bf8055921ccce916cc4636d4d1b21e8905343cd1a2c18d0d38bce2e891644329388f18c0cd5237562a78c783258a6c0aa2e084558a5c87223b62832a7a479779c9e636257e333f850d5f4ca2e30188622798d855f2c806215507f1af9de541ac0ca27c50631f8a311417ccea8a9505b2b1a459415ca2a91049471ec8945412ca3690950372b397c940ccaaa8c04e2717c8e2540bcada8a550272b0a281408cab65f850171519021403cac25f444232d684213b4c3fa3b447d72d287d5238c40e2384fef12ca2993d7ca2a89e43ab2b383a9118c3fa11845c710085c5170c40217045cb10085c911ac3fa11a44670fe8465145c3fe14547cf1ec87cd1f4c7b21f4441f0fd841d10ac3f610a48f3))) (q (q (ReplayFast.packedGroup 6 0x2839bea1599c856ffcad22b58c362ea8c9162dcad22b58c362e58c91628c91e723584709784ed283ca0e156855e6fd54ef05ea26929cc7526114a0f2838a726fd51df62d8dea62b4a7353b8a0e997842e110843e1018a7229a89e22b68a5626f871615d861e18e86360fa83ee701828e8d8812e044825a1fd818a6ff88da6fe805622891dd53be65e2788ada26f94ee1c586363fc54ef2839bf53fcc3560fa4a0f15c9d069979d522838ff210b8dea2b48ad662893c20708256627891e7094ff310b9811283dd52999857210ba32699d8372283874e0ea8ea67918dea3fc4e6f39b8d893fcd4ee57f4e6f3608bd246b4a0f0dc8ad22b589e226f98b2628892e89e98562838fde3fca29e39b83aa0e8824a1c082e20399d2a536862a0d54a0f2b598b296298aa99f8a0e28498b65368cfe97c627b2b598b22b498a224b89e226fa4de3aba29e39a8fde09280e696298aa9a08a1289e94d99a0cad662c8ad2628892e99fca9a2b7658b27ea58999dc42e2b5986610b8dea618632710ba67d754e666997842e754825e99da32599fcada5bd8ad699ecdea5bf66772b48ada5b781e660266735bf8dea5bd632715c857a2b593c24eea67237e93a9754e65e9999d521de816215c857a14ba67208b9bde305a32614566731de816214ba6323059d61755d3c237a93b9754cada0fb857215e842e1108ada07083ea27689e226f83560b18b9e2169d626f49d567548826228988199bc0be082666b24793b1999c5727346663058a63398c85a1997dbe615c9c59393cbaa393665b01c8419751cad22b6817a0348219746dd1a7519cfe12f9c7d995ca363626653180a0b1746e65274684c671d665312d84d2724664f12f84ca77d664b28b8a36051664705e8521990c0de034890998fcb8698f6637056a63598fcb42922a63b01ca24598dcc1a16aa63353d85158c5c0ba2e285aa8c5846998bcae22ba8c4d98ac102989cf76392467f1ab867d988cd9a1d18ab60d9a47e3a99e468e290660e4870a987c54636d661b32f85d9972c086094a5c9985cc8a2038905984caba21e8c5e983c7e2233660b2138b6602487f597cca360b1a36a97c8991981c28605d80553a8c99e26b8ade3a883a5980c30a1d583de0f365ff3498bbe35b434f28a81220b0834d97edeaa816855686765f7147852a05b859140fccb240f65f335082fa97bcd860d5a5eb0248b6621387f1979c906086826984dc55e02681d5776c6da1ac86de52f5dd7776a08e80c84aa7755ddb77684921309de9776de1e125a0f1772c02a01181c5771ddca12f84a61359dc5772ddca132849a7765dcb84d9dc9978e0a67b4854a86665df00780360b365db12684a681664e72dd844d938c9fa93943c70f683c50c8c9fa0c8642f2df84493caccda3ca632314fa055871e16a85e870284760bf89f839181bde469384f2b8f282aa3ec8f2a186604f813a0be14ea06d85ccc36147613712ca01d846d75a90b976d81ec2e6814ca128c8603b80ea05285c853281e605314e8542814603b84da11a153a03981fe07e1b186b2541607f54286de64b5f4b871a5da81f860a7d265db18186027df61c78719f76183a0711a4ca021a450533369051975cb76112651702582d563fcbaa945439b63f819250843870e18a460e665d323d8a3f28f8add973cdda3778d4e8de41f31d781f1972c16607265b705b81c93eecb0e00a8b2a0b28d0a8d84a4b3ab8f963aa8ace07988023ee8a4a23c65af2878329331e31296ba361330c5d63318cc237565b38d8a3120a2a5af02982c996acde669b625b2ec848540be25a0c183d240b8a8620489090c1c9ea0c1890a969c88a015659f244890e27a8a860f45dc32889dc1964ca2221941f391981f121acb5e13d41f307ca4660f383ca0c1886995fe37e3774117049811601557170269715935c16608364b337a9a71929cc8e21e8ca62418bda2fb89e695964933238ca5922cbc63f68ecd07fc81207f890991ac54e81164670de82fe0f155c337a95c190bc5be5e263b395587cd3f1cde65b44f331d182ea3f183723cc9e4e0ec638f3c989718e0e3ca0aa8f258c8c29e2a7a3b28eb591b3f1991a93762f30b982e25d262570c1a489892c2e60b895d57bbc9c6272a349765c75e375592b2718dd5649cac68e049b72b1880226d5053280905225c59230d9a41d642ca1e03ba4913f1c2ea6424f533d48fc53ebc2a63eb591b7938f31645e4b20ec590f37f9769642c7468954e573b08e553c9cf2689359073798dfe6c658f363c990a641a121642c5321529e99641c53e7aa58f381698f2810590314c854e85558f7150a19d63cc53679f58ef0a0831163ac0a2634cb7e11557eb2a497e9053c2e2053a41d2e7c0a63964b9b2e78b9a27c57ef2a489715f4c9fa28189fe56457172dd857a11555032b68ad61dd54ff0b9832953ec7c625b51ff6e88de66e94faf2a991fd3c6d07a3c64f273eb8f2519fc2e616f874a34ba4068e3867d53de2f23bf54f30db94ef2ad8391) (ReplayFast.packedGroup 6 0x191864a0a48cce33f91ae6d58be2938850224981326cc473f0029c59172d6aa37a96a1144c00a17285127538ada27687421cf87365d849db2b58ada2769a8e1cc9771276cad62b6872e1ce978d1dbc00a75345cb27789e26fa8695170cada0fb45132b58ada1db443f11f803e2cb400b2778ad62788ada1c5800a10f842e18786361599bea1a5851229c87321cd96fd144cad22b589e22b689be1dc821271783ea096835510fc5121c58ad62b69c721c5851271d9d2a01bcad62b6996e5cd874e667400b10785121709c12055871614b85e62b58ada71d843e2cc8002002806e70a9d2a18f86221689c9a71e8f023be8cb23c58e5e17185ca07a865a1d19d51170c71615ac42e159856a2b58dee62c456b38185672b5844361f8dea61d443f10f85121c5841e14b8ada7049c766f081562cc9d2a1688efe2bc9c3e0fa83ee04b812a723986a61d8932069443f144841e14b80e615a8156088856638f8e462bc8f0a069843e71d9d2a168443f224871610789e22b68a5626f843e110857618e86360d5a3620fa8e5a71988ae718456b14487162788ada26f9c1218d83560fa9c0d159c0e61448716107818e2b58ada02c822203e83160fa826270f842e4ea93ba37e93c1144c56a159852e107871614480e6179a65a3ae8e762788ada26f9cc22b985c23fc9c4d15ac566179852e107a65a3b28e463aea34201c84161c5851215a9d221e19ca22769d4670649db2b680b208880fa0c583ea713478702d98a115acad62b6856a1dc9d0915ac0e65b798b66ff84f5159c5e614b841e9968ebe3bf87162b48ada1e1856615a815228385a9159c5662b6821e0fb9bbd15ac41e063841615a8c461c58072179852e9968eca8b1858a1e18ebe3bf8ad62b689da05e877238688aa2cc9c0a7594b332b68b31386cada0698b3308782260fb9c0d276c5e69968eca8b180722b48ada27681a6283c21e08983ee99b9c0d276c89222a88ae75ba5ea0249d76276881a1fc8b0214a49db98fa26a75e4787107871601c85e614ba65a3b2a2c615a9bca276878622a9d151e1cada1e181a5276c1520559bb6706465f0638506162456b1449d1e107851215a815a179852e9968eca8b180721c589da27789e22b689be6f28a0e069889271383ea0fb812204b9d16229a55274345c3179863e1889cfe7499cfa1c0865e32c85c1283cada1e1c21e0fb9c4d15add1e15a9cc1159cebe3bf852e16a4513179852e107a65a3af8efe1c5851264d852e9968ebe3bf9c31144c7166fa441f14b85e62b58ada2838b321c585123c1857e15987862b9841e1dc9d692b9dbea742441f14b857e1078ebe3bf8ece38c8eba8b585662b98c1614581620548b4e16a8c4e0878892072801e02192866ee4ae72b68ae51e1c5e61078ebe3bf8ada38687862b9c5aa08783ee7124787179841e3af8efe3aea2d61e19be28be9bcd1e1c7868be9c1d107c3f6108841a107807a2d08b56620478717987862b98c161078ebe3bfa2fa7524e1b6f29d1e7309be22d38c16706841e38687853c1c52e6fc8f063af8efe6f952872b48ada0548006082841a08792851e1c16214545131e19bf21e18a0e14b8b321c5857e1599d1e7309bea7428c162d385e6019841a3b38e323b28e463aea2d6145800e313851273e862270d9cfe0c7810603e881a6dc9d151e1c5e6283852e019841a3af8efe2cc87162b58ada6f987861dc9c332b685aa08783ee717478717980661068ebe3bf8eba8d087862b48ada087822e0fb9c0e059820a02b80d2710846219a9c51702c52e1e1c7861685be714b85aa2b6821e0fb9be56fdc0b611b5be32b48ada0599be16edcad22b680be0864b3314b8a0e7419bf61798b326ed9c09620cb4e6205c0b14b8a0e7419bf61798b32169877a2b683ee7165c031df9d3d6fecc1a1455b732b4892324e892224d9b716f8c25299b5bb708785a92e7cb422e1a48a1074b330fd852e3c08efa3b0a2d6108841a1078006019807a2cc8ae62d08b562d3988215b85167379c3273d88c62608b9d620d88275f4f07106841e2d59c0a2d09c022d69bfa019807a6ed8f066f85c0702e98a16facad62b687716f7dbfe13c4a732b58ada5ba8a7261956df2b58ada5ff981a1d396dd620dbde70e9d8275c8f07260a609283ca0e6fa9c066208f0571cc772722588371d9c722b58ada1dc9c8a1e1988237a999571cc77a1c59c7214b8ad22b69c761618c967258c1a7248212704816298c82367235c93306852e2b48ada08781ae98c85a200381623c09c123b6821a0349c6a628cb8e11a58832b48ad662081c267b99da62899c9620cad22b682127048ad22b58ada5d199da07993f93c1ca0e7249bea14b85e6620831689e877a71f8f0671d627b72489da2b689be70f83ee0979bc21409c8e219882e601588370f8ada62083e6621c25e1404f0735a8f061bf58837248ad22768ada26f9c3e0f981c20979c8e2199bc220b988a621891e6205d531db9c893c1c5a63cf8f0574ac78a71f5c07)) (q (ReplayFast.packedGroup 6 0x3746297246a29575ecaa675e64cb646966d92fc1c209d483720d8fe53c4c98a3c4a361927c7c62808aa225a64933008501922cc8e67462930bea291223cc3e223646f88888ae7b34e672748dd1202c7ba202424f399824d8fecd5237440e320480e18f6c50616063ab323890d8dccb0e2ca8d098c9cb02318852a162631703d83318becc622df85898b7c09a74a627b2bfa545894e08286e85f67e061b72c28b2634261af13b845e14061871b099fd859c16608181cf00781cd851c16684dc0be081612f04b827502ac0aa93e47131fb87ea8b980922d98501100c0a211443ff0ff84021c461170598205813c28a1775f5b11d847a0368bb1775c18614a5dc7101840e1605d83760874e1d19acd760db1a1d49a8575fc42e1645d7b280a3a975dcb761145d7327189ca1a55d6f32e8da975ac0be04e5d671d6a3010c0c68e1a783021775d5b2de809e3965d533548ddd753cb6e2dc8995752cc2a1475d4704ca4fd750cb761155d2b2df8451749d9ee1d3997d748ccce16e864d747cc8e70da4922a088862faa49d745dd161404d4b3528b2a2c5a4c5746c75a1e65d17934813d1e7c75a1e75d0f0318141742cb7e3425cff101864573ec01e008820573dcbda2fba37972ec7ba25589f15abdcba24796ad737c1ae06e8055730ca2a0aea46d72ec91a24c96c5729e04e729854e14ca165729e1b6150a12d728cb022c48c09726c9c694b5c97104840a1a65c93274895a1778699703c2fa7038359723e19286989667db5c8b864a196228a19d721c9c28b75c0b04b9c0a6f85c7f02f8086050513344c91360155c7b4459112015410f0b1a50d042c10a000810d45bc2fa9414657195864632f85e1217d16a45b8055046c11a2175c772a183c153ecaa253e443f102843d2e7c4be2e75c731b0a5fd71ac4a68c55c672aca3f920fca0620f52270b99225718ca1e8f648ff29788fd717c7161e65c5b131a64d40fc5f240f5c532a4a4e1713c60a99458f714c98f5712ca9e94d5c1b2b59c19260cb7a26043c70bc83c5710c16e84d5c3f0c2a4c970eca0692f5c372b5a371108c3f610847d701d87d570cc9fa2a4a4e963ac64263a5c2b244890e204a5a5353cd4e351a37a8d68dd91fec9521fe48ef249880223b5c272a388ff05f88fd707c3d60bc835a0dfa3994c7ce0637f931d706c9561ee8a3634e89f1704e1fa7ad88ae87b523b1d19239703c9c61a65c0b2c68b0a6f08c09700c7161ea5bff34ea6556fce20e86b849e8455beb7d29f8617a9f596f9ddc67755be31ed87ba28c88616f7cbfe13f5bdb6f4a146153a11d6f4c532150a1856f3e5f61615bcb28c87b61ee8c02894596f2b589561ee8d5265b5bc31ed87ba04b8a322165bbf7a99ec214e9e956eec7be1eea585482c7b61ee92096edca9282fa5896dcc36e40c5b5728989896d3ca3625587ba350996f0be89f164dc2f28d458ef8a0a27e8eb43230c883a5637c30a1a758b71d69e41628c42e140588328ba559222ca368f941f707d888a242498326087f561ad8ee0a0801e0b257372f8a50140cca0640c4c2f2e58c2e2cb56df05e96d730d85215aac09e2dc98dd50ec01e00882193fbcbb62cb43fb0fe8fed4f0c02a07553ab026a4e54a1cb6a026844d492cba211e50872d88c09405c3729074ff32da84ea3c5c08e113473713987353c2ceca39180f93c1c53698d4e5f5b38dea5b54e3f37a9b5938cd322386cdea4c54a730799c0d1dccb4a405473f09f85c51cdcba20318481168cc16145400b2b68ad616887161dc800a29c873627789e2276873e1878695363cbaa11e45a316880092ccc0d211d4ae709687a91d0d43a37a94311cdcad62b6873666187425cc47372b58ada1cc87365d1473f1229d0a750849e13384d21cf9cb92b4ce0637b99ed29ccad6295d99637a999d283dc86741848e72d443f2e8843d276dd1a2958a0e2769cfd295dd1a1229c7671f849e1339c6a1079bc1283c48a12384b612e9ca61079bcd276c492130848a7469ca21079bc91dbc0c611f473f11e84762e880c66f645c30318475168dd3e74185a21279cb5168c48a7419d3e13384d26f49d5a107c0c601bcba211f400b002806e37a981101bcad6606400b01b877a002841e063852e179842e16485821cf876e170a65a3af8efe2769c1a168824270949db170a65a3af8efe1de9bd6170a65a3b28e463aea34201c818e2b69d227019ca215a9bca08880b203e8316713826a0f945c31709c111dbdd4605e9bb613b45c37259c761de81566f582263c08efa3bf8eda3908e5e2bc9c0671a856a6f0805e02c810206981ee2469c8d15ac4e632945674218dc1144d60637a95fd076cd8e701406f0029bea01b876e7009d0501bc00a107818e15a858216485661448ad62b6924a076806e1dc9c5d076cc2a1048ada17083ea04a84ee1408b5e2e88b2e17381da14a473f3259bdd144c512159851266585122b58ad237a9b4e002841e063856a1cf85c2160840e1648c2a2a689da37f9b61276d322) (ReplayFast.packedGroup 6 0x9dcd4f21c2818e141858d9c5c75e0f682f20f1a7160f3671b9c683cd9dbcab69b7435f366835d93ce4f22b7676b037847d9d9d6da368a5090cac2e61b1832920dca0a200892620d8add9d8cb5e143675f1698f023b69c058c3e30e3b4675b34e8ddd9d5dd4e265a3622318a2293067537cfa0161829ff99d3cb661fd4d7f22888261f34b472598d7e2d18ce569ccc66235535369c9a363829a6d4c7d31e4c58e024d4480b21388099d2e74a67a8e02665674b3818dfe66667476058dfe60441db07684259d0c0320088141876c5623fc460f7f9848e7f445ff1839f5282c85fe81d460f1839f7a17e9fa1183c60e17da1d99cfd7be37997c19ced5be37995b99cdcdfe37994619b6c032008813910acb4e10a8eba8b58c163b46543864a09e123a0f992bccb21714ef72d5860e01e842507bc1623bc81ee3988ef58f7cb421095bf71989bf58f4c492109628f11a800e1454de30c28de284bca8a0f454ff1ae94fd28cc3e2396a3d1202cb66302411f28c880a015811e2165d472a5893a91e5cc3080a399703c0be9355c0b0de83c15f1c2a692b9c394d3c35295083494b2c5724a151a300d80420834f330f887a5396ce5a0f8812e92f8f327518349396ce5a0f89c0a46882ee0bd9cde84b51a30f8a39d450cdea5f14e5b3cc83e204ba4be2c3802a396812e28ca28e27a88593ccc3e204b9cc2104840a84ba3de06381de3cca6da7038dfe4b291a245083660ba8a9e48883a13ccc3e28f781de04b9cc24d3840a104834a9b69c0e0b1919a4b0928e3cc92f19ccc40610284ed730dbc2730672b4bd92c64d49292646919d730c3e204b9cc29ca9cde0bda39d695dab66c0a32e695672f05e85299cac3e284b672765f991a651672337f973d8f5c3e28f55feb14084f203184857f1dfea7f15bf78d08e766fd8aee17166272cf882a042a6261f3671f75d858e111634b0f682f234ea3499c5e34a271a7159c6ca369c5c35a0d480be022a60593ec40693e84519c4c08e9c3cb6a114670b0f687a59c1c95e25482d59c0ccbe17566ff1d587a58e6c2f20df83c209c837a8e6606f2ab819681b94f1100c64210066fb02c805e088810197ecfb23a78385800e5fa800498f28a898d9bde1da82c85ea88060db16f86aa83666f32a98ead95bc75a3548a2695b66ef3459b56342663b12fa6399bac15606966e702e84699a9e05682384a68085fc77ed9fbe1349fc57d3df4e17fa09597ee6a697e854a7b566a7155854e7aa600382aa6a697e5feb7fa84be12da0017fadfea1319fe19b8cbb29524c3b30e851d9b7c29e40d66db0bc83da8a366d7254895a3454de33548de19b4c9ea0f043ab3f783a99b3c82a1f366cb1a098fd9b1c56275066c30dba3e98efe3be0de9c1d9a4cd3a9484c3f30f8521974c3e245b4647191864d6cce2723754f970c386953abc2a240d4bf34a98bdf0be8d427254a472fc8bde8de43af37a8e066cc43ab0eb83aa269a691267cf928a78a4523eceae9748f9626788f99a6ce069a6506333d90619afc412102868e48d5063289906171cca1671c48ff2a188fd5fbc9fa5fb496b27e896953ec9fe53e5c7f0949c7d775cc3e7754fbb0138fb9215ca2e2154a4b24a8a490c1c2fe0c153cf0b993cd3dfc9fe3df64c7354a4c55f7ca065f7494701a89458d9e3663294c433478dc123cca0a24f81e623c487f21f8c419aec62e92dccbe3455de72709de523dcdd61ca81e624b88f6269899e92d8a4e64548f320088f19adcbe636149af24b89ad9acc2a671466af3178ca9416c92e0798a0a40388023f788f23e490599aac58e75d85819a9c55279f66a31ef87b6237669f257895a176669b37a9b619a5d736140433303a8331966ca268da649303d907d0ccc6be0cc644300f804a1ee820624249af3e4a29e07983ae0ea89ae9104bd72fa8bd62cb413710b8136924659731288b1890c95696646479658645857e242857853a8695cff1049cfd94ec4ea32a496b2a48969400c87a24347e71f989893d9cf664004a470798a45936c75a5424a4793689ae23e4a3f21ea53923cceae8a78f963f78a3e23c48f73748dd631b872a97483aa2918a4e2b7a4f223d66932918add9a3cd521d68ddd974ceae8a78f963f7a5d19a2c87a70d668720389115fac2a65fa57f327582f65fc66838dda35993dc9c693d667f0a8897199dc02a01382c9353cd4e375598b24c99891bbc6ee53186da54e46ef1b786ee609666f0198b4e10966677378261260c0a6260473b1ce9951997c4fe13b8bee1154f572e087f53b9cf563b946e724983211b4c6d21b986ea52e665311f8699993c41210286a13fac4a21e14fa78a78fa53e1cf863fa663f0a4a43598dcb722dba31198cc0960b365ff1d98dd597cd2e224992e5969c75a1e9654704a82756cdcc8e6cd653724c9b296efcc466ef8546154a11d911e4461c2652f02f8055946e51a23465032ac819e0e464ff0449cde09b64fb2c2805593acd021f88995939ccf233264e30648391934c9e6)))) (q (q (q (ReplayFast.packedGroup 6 0xa058f5649599a6415893266e8c661fd88d53d5c276048a39e668892649390561fdcf568c987f5676d9b6676892667b59a3247892669c99a1a05d2522499259a04d9b224999d5a03d526a02d946a01c67e58e680377484a280966e3379926d9b3e7aa1c865c313ba5c214062630bca2619abcbfe32a651f124a181941c75a3548a46375634f0b985be8d3642f0b189913e2c2c69eb48b33e288b179bc93679b641b350a51d8e0c762754636f102840613c63672aaa3b985ac3ba08460d32e9a6e181ec36640c60731aa85be836a06381c848e85a602f0d99c4a78683a53d1cd2e367a4063d18dc1107c4e61075dcf1dd87a563ec2fa3ba869923cc2fa1db83590eac1e623c89ae0ea58eb34f8bd236258e318ea42d636d8da85fa0ee123a089636d8da818849e80b58db12484b683458d734f8d36632ccaa9578ca5630e5228a98bfe34f98ea7fa49a726998ce37a98d562fd7d60c9560f1ab960d5c0ddf6777848e77356131d58799572c6ae81e54eb1778695537c3de1e9548f0f887a9480ccda1aca38147dc6ae7fc51f30b9915790697d68db50bf01aa6cd3abc3e294149a763389a64804d4b1d69d52321a4c52facbea9ab49a76338e066318d3a2698d4a1438d8a3338a2620e9eee1e9872a1d691563ab94ea53990ba42fa32e8d994e13abca9a47c98fa3ab961147cca9a36690163a9906636d8c4632a515752391565724d4b6338e0663189a653798be35291f647c8b62899875e5c058bf2d88d766318d3a1d6a7a2375a2661e98a62014802e1ed883a62ec98a33f82c9352c9a6537839e35d8d3a2b58d4a33a960a47c96d9582c03e014831272e4d4b26998ce5378d4a38198c620e87a61ca9609352cb6235d8e066318d3a42f90ba5b6a2669d9a33e2ffa42632f8d4a1d78c8e3a398ba52354df26994de6338e0663189a634e9df220e87a68f99eee1ca9702582ca9a6328eae5824f2733882a670e86ae3c9571b2898d89291cd3a28b8a463625713289970f5b68d895c1e0f212fa0c5269d8ce5c192010e8c3a23f789a62b7570b0f8a5a55c1d1f647c8d3a8fc8e06631a77a8d29bfe899875a9a4904a647a33e5b68e8e3238cbe62e970a5c3971a5c19712249a57162ed8be63098ba8cb98e224998d962ed8ba95cc5be1aaa1c1899cd3a9d6a572375591f34ea76699558e7899991d583c75234b82e6367a3953b8d8e63b8960d9ffca1248967fb28482e60cc64d311e8d8e2eb8ddd8eae3aa2448a8293467f7793a4dd9fcc3ce0f289ee2a29d959fbc04a014838289067eb0d9a43138ae4060db8f4e3a68e29414c2aa41467e703aa421414caaa41458e70a798e5904ca9e0a7a4118c7e31e0cb67e30f79c3d639c2a2639635f1cba35d8e5c5be8e563b70d982e28ed624f0a4a24d053c36605349a3268a391585ccea8d64ee30a9829e5854a972a58add398c5f292b41eb02ea2a207a8e623b867df6008e066045a3768d9a2d9f6c90a32467d735a8bc99f4cb6693062cf2e284ae8b340ff02c806a2d2882635f823203f5bf709f9bf57fbc0320715fdf05a81c53ffcb8a3ff47d7259807638987d57ecc0929545e6301788a69b3543f229823e50f5e5f7ec9e6214c9e5d7ecc54a14d9fb13d9cf662f258d318e98d17f5dfde15485467f55fdf7f785367fb626304aa2619f3e2b6264655b0a89f81955ca2e350a5597f2cb5a1f4a5561085db77f29fb61259db59f2dc3e2a29d9d9f1caaa0a8873240d625789589f19f0cd521a763cf34ea3cd68dcdea3819a359efcdea4a74df737e8df669a67bb37c9a319edc2a225b667f2aaa67d9ecccfe8d8632b0a7a32a0e167af33fa5991e5c7161e5438b2aa82a20e267a7301a7a59eaca368ef645f0d9a45d9e9ca2e21960eb821a0ea123a179100cb7e10067a3104840a1a366cf2cfa6cd005c01600386621718aee11b628f2e38c1a8a3679f8d0a2d68a88aea3b44fff3ff846992dcaba1f688cd799c93296254675198dea517572b37a93855c9cd4228da4723608b6292d57230bb82b68d4571f63c8582631515b7069321455d722799915a4558dea37f972a5c98d3a5c3a426481836e289872a5c782a240ca4363338e8a1438f429d996da0d78dca16e8cc9799de6638198c5799d7064f28a1237a972a1d6970e5c2836e4f34a4b088832510ae0867c8a13e83a842a8814a1700e804608343b334982ea1d18a16079837229283b13ddccd633897b5392de660889db503fcf7639280fd41ac2f641a473b1cc87399e6e79a7ed6037151a0359e6dfd614f9e659e5c2fa0bc87655fcc2ee5fc6793323a5099e3cd4294860ab3509e01640cc3a85c8dd163de0aa64098f684860ab816a0aa14ea041980c202980678b1d7a78737999ed9e0c14a76e64537e0a45288060779e085f2181a0759e0e08217ea1b96ccc75a3549b32790677f2b5875a35489f229e8dd5645c80224a81e6645677b9958b622224fa70d9a43238a89a63e98e8938acaaa38a677735086958f6c36e53c870a063a3d9) (ReplayFast.packedGroup 6 0x6faccfe6fa5bf31c59d7d6faca2a90b45f77d29bea17b85f68255bbf13aa7116d7cfe2791a43567cc3de9bf59db03d9da566ecd422b6830a72e4a6f29e8a6e27c59a7282a3f5488c3662a787a61ca9222907597765d854a14fa12565ddeae14c9e9d65ccc2a991595b821a17a15285321539eba84f902a8814c7b1c589a531dcc762ba8c79655ca9e63b58cf633a69a6eb595328786de8ed58cf3808dfe6d758076018d5e358a182823854a7af580760198ce35aa0961529ec5633e0ba1529ee1601e1b235aa1890abcc620ab4447028863611157ff2dfa6b95feccbe9c0a2ba0c08052897527b1e687aa09692570eea135493de468f648b32b188723f288b146dc9fe8c794f9420c22676147f77a99e7a14c9e95073c166073a4d50dec63a74a43330cc94b603b98050ccc0ea03c951506fc1be1d5875e0cb83da1e4837a658997e67b93f2549963a4958de667a83326778cfe8a9850e49e98110ccc36e0b982a2281a4365f38e923338e828a98332604437b0cb875e46d8d220f6875e41487561d787f61d792761e483da06f875e0de908237a924e33fa2a6143981a49ecbfa03a86be0529e110dec1be1d790821d78dea0db8a1267982a290d97ce3a48cce3a0a2a69fe98190cbc32e0de5257658a80e67b437b0de875e3484f5334881fa67b432f0cb87aa3d4875e46dcdea6614f531d792761d5875e3d49936414836e49587161fd8dea46d525749587f53d4c72a1d7875606f8f52420cdea4fe4f5336682922a7a4363a29e463d08fe24038f52269871637a996a8cd994d3d4c52e1c8863e37a850e39fcbfa66d432f06f87561d7872a658997e67b93f23678d2e39f9c021ea98ce58e8ab606494f23a28e923a7907a3a090763708c6e2ef8bfe2fe924a0cb981254985960bc8a368d4835a0af86369d081c67a29ea61249e7539fc75e67b997e3678756658872a6518e7e54982f28d4829258ea3363d38e9a65fa43658e4e7f65f875665899461d7a80667b4bbf143a48632641bf1d5875e1ca83de2ef81be658997e67b8f5267aa80a65f8d2e3679c021ea963a5fe995239f90823708c6e329832f0db82e62ff8bfa60499ae1af80f6286a3925ff832e16e82920a8927a19459530db8ab66339e468e290660d7870a36d85ba333850e8a98bfa60499ae1af80f65ff86520a4839614da3215ffcff276e57fb6338d2e65f8d9e3118db232a8ca29ab8bfa31ba17260499ae37086be28690826ef8bce4b2a67e729927b33f99dd3d4c75e2efa78506fc1be5498bbf1d781be2ef8f52495927737a9641495d05237a924f0b9998665386ae8144f532ef81be0f787561d78f521c590523488dea66196420db91b746d8cce33f903267951b7143a2a62fe981a49299b61af9fce03d9fe21239dba3fc9fbd414cdea54b4f530f787a92efc7561d787f737a996906fc7f637a875e06f8bbe1fdc75e67b81be07ecde667a41bf1d781be49d8dea0bc83de8e781be493875648d81fa1fd41bf06f875e9ea8e2b49e867737a926906fc7f625882f20f787561d78e2a414a26228da3528e781be0d6a2ea04885c246d92568e6820219d8f525fe467719d97f63d4d8da9c39d2a143467725385be95ca0e274da1c2601980a57b981a19d867227f88023d4a405495c0520b551b70bc835a170812265499325ff86aa636a17e83ba70e1299bf1414c75e41499863799981414c7561d7905265a8de665950531d7905267c8dea67a50531d79052379994d414c7f61d792023d5cde65904e2b1d792769b8804e00a87f625882f20f782d68d44d2337a8bbf37f99f11fdc7f61d78bbe6798d2228d8df26784d231fd8bbe497926265e875665781be0bc83de3ab83528ef980e8baa5726504bbf0f782f20df87561d78ada254834e28a8eae0d4835a7d682c60aea2ea044a4fa2ef905648d923e46da07248b4cdb1aaa0612efcdea49e47f70f782f20df926649a905667741fb58e89fe1ca997e07e994649a92669ea837b9e299e907ec5be2aa82aa0d78ce23d28faa25c41bf0bc83de8e7837e1d5837a2ef87f6658926649a997e66b99d28e6905624681fa09499de670834a0d689fe06f829228d963a01599ea2aa82b665186b2336a38d2efc3de0bc837e8e7837aa058bbe415875e67687563d589266569976673963238a8d2264f4f572efa8161d5995665c99aa58a8e2a64e8d239ea8df2a044bbf4938926495437b0bc83de1d5875e1ca82020f083622a1837a242890e27087ba31b8352707829249d923648f926643f8d2e3678a9e370826e420818e93347f70f787f6080926649aa3991fdc7f60bc83de8e7875e676926649a87aa379a6ce67a47f70bc83de0df826e08087f6499926a0f782f20df826e08087f609d812a8e787561d790563d58a3667a99da65899ae677963a6048d221b08bbe4149c026514f570f7826e0bc837e08087f63d5a39e1d5875e1caa3be676996265f99ae58e99462468f466708c6e668cc663284f5708099d11fdc276048a39e)) (q (ReplayFast.packedGroup 6 0x12ca1812c8c49e12b84aa781449b2c8849a9a9849e12ba0652c8cb225c184b6131a0d52c8e02280784d280c449b123849a9474b1b60e8afb37a9841290d65637a965d268ca360f6a4ed053c5be1d183720ba86ae9b7814e29089a11d4e1b60b28995159c75234b856605c412f04b924126bc29e71247cb282a2963e487c9267caba6d548fb3818dea4c843a32a7836624b81e623e899e0e8412f04b89ae49c4ac72a7a3b9234c7b61ef8aba2344a731d79c5d26dc75e1e949af37f92690f1c75e0f1498b06f83cd21dc1c269c485f319a4b519dc76237843ab1d89d9e0c2a12d082c36e2a7a282064a0bd04bc12e49686767a5820a43c935645283aa8a098ee3f892a2791a4361ed82920a89c1e4d243ab249920a4cb420b440820a04b842a0db9e9648290c649aa8160ea926110ac02e014842a78382c917ec75e53745f71ab85be7dd442b34e8ad61ed8a262628a623759d961d696090fbc5f67d285f217e9f4d082c12e72e90e24c5925a4499e960fb87b6249842a8a098ee2898fe24a09e4633f82091f2cfde2a5442b4c382a26d7a2810eac2a2792a5890cbc3de093c1be1e9420b98f899104bc3aa08283da04b832e1f2420b093842a082885e0ea437b0de913d217c65a19ec7761e6442b04b820a7a29e960ea8a364969bfe34e9c1a0b78bfa1e687aa1ca833a458926a42587b624b81e641683223a88f9a26b9329082c12e00b867a2179bfe21d820a1c8863e28da6922fe934d082c02e19e8876634812e01281c62179c1a0ea9bfe00f820a09387920cfa75a32587221798b2201285220148b2619685e200fa5c210a874645849af298898921dc3aa0938716458a32e48c485f19e9e960ea824e196812e496885e77348732fe8141217cb262c88daa366885e01280520e09e8a19685e22b18b0a1e488761c58d1626b85be74c870674ba2423d38fce2ae9e4e21ca4de462487700b8b22012852207198d22699976817a04614d9e8119ec3aa8f1850e04b88761e4867921dc3aa2228d9a093885e7a29e960148b2619685e221d871626b85be1c1a1be8798f4e1828e9a793838e93790f926bd2a237a929121dc88a0128052143824e217803e04b820a2c9865a178925a00b8b222c68b0a14881c62ff8bfa120844e0508c9229c887626b89b67859eba84fa0ea08e8f0529ce1e27c688ea877442b1968b1a00f848200b8b0a113842a26989b680e442b785995a10a806682149b700b8b0a113865a2c6803e1208662269997680a49af833866287148778448662882485f1d1874a46a467b28d802e00f8bfe2fe81420d643ab72e925a093812e42a83aa45f82f238691590ead31624b87460ea83ef4829301093c12e28d9cba496804a00f824e42a92aa6d399ba45f820a0fb8a71093c12e093867a9e392c6428925a24b872a00b8b22014804a2c6803e2ffa6926f292b20ea885e0f699361ea9fea32498c215d8c9919ec24e04b925a00b8052012803e9e392c6428892e9a49bca1f292d64ac885e1d383a9093c12e28d802e2c9805200f867a1f2824e0be8d428d197e61a5814217786320d5424f2c6803e472848209347cb012803e0f682f208383cd093d0a24b1925a00b8052012803e082885e48e81e624b9f227c189ae12a849e093467b04b925a00b8052012803e1ca867a4b190a224b87ca27b82f28cf885e0ea92b11f2c12e19e90a24b1872a496802e00f87ca48281411f2c92e28d802e014804a00f835a0f6885e0ea92b22fe9be119eca3600b8b1a00f82fa350a3465f9814211f98fa0d5412f72e925a79e9e9649a812e3ab8f321ca83e200b80520128b1a00f9bc223c92b271e8a0a249867a0b782f221787af944a54d19edc1a0ffcdea4b5412f4969cba79e83e21e9926a4969cba79e83e21ed802e014804a00f812e19d8eae0ff9c026fa92164d29132222a34a333a62246543ff00b8b0a11492321968b1a00f84820148b2617885be0ff91ee336a0d90ffc5be1ca80522c9865a178a34a70682de458910280b9fba1809ff104bd26a4969cba79e812e0db9e8a8d2837b37a914904bd26a37a872a49a925a72e9e7a0f88a3604ba4ee0d6834a0b782920de914a80b91a90dec96200b80520f8834a0b5888a18f87a904bd25a72e9e7a49a9e9604b925225883fe2ee872a0de82de0ba9c1a06f91a90ffc3e200b8052995850e1ea9c9a18f82d50dec9261968b1a00f812a12080e627e894e0f8821e1eb802e66989b63de8d1e8fc8cce1ea8f7e0de87ca3668f4234c8d2a2b18fca0ff870a1c188762be866619e8efa831a02214c85ad23cca36350a2aa23c98fa5f94eaf28da52227b8ead7a5ca9a2ad913d7a2c3720db90f979ed3166f0930228289264499e8a45f8a9a79ea5122a68ade9378fe24aa9e4698fa2a979eca9a0f58ade45f8fde8a7a4de4aa82fa79e5e8b0bc9e7b37a9159769cd3a97f5d870f5a26175fc2f27065d3716f9f7972ece0649a58bb1ed802e0148a262ae98ba8c44a972478a95707ca2633f8991) (ReplayFast.packedGroup 6 0x739a3de3b18f3e72f8633739845b35a878a1bf429b09f9c2e01e9cbe12d8106739a3de3ae800272780166f180c610284160fd8a76255895225791be60d86325c09cea1538e8e1629cde02198ce4e980560509c1657c8152925829a116983118cdce627489ba73c8d86359983d116c1e2383401709f9c2e0418002727840a256895625489d626e80e6130831e0d594ba550801673c8ef62598eca7368e461168ba22d99cbe1818b2e18c9bee08e854a04294e22068c5a1c4463372f841673a854e16294e1181c952027a74e20685db7388246042445b73c89d226e9ce63618d665524017041827e70b831e130807a0009c9e5c09cea99b8eca3848e461169bee1769c1602c801603e45db73a840a255895e0348166015809e7368d7e738445b5c09cea105818e155843b16289a509fc10625482d20c5895e0b5808a6f184c20299cda2d685c66fb80721098eca3919cbe08e831a0424107179860218185ea70b9cf2731810673984c61719bee257843a09f9cda1169bc5171c0969c1445b5c09cea0419ce620a85561e141072d8a6d5000c45a00085e643c8e1d000c49225485da3b28e460008b5a2d38b562d09cda73a9cf273996aa9829bee6f1807202d87ee04080fa206831e2609c2d000c0021989cc6256865a25785e1005c22e72f40030009bee176810673680823b28e463ae8e768d0849211684160059bc602d9bc673685c672f84ee6f19cda27389ba738885a20982464eb45c708781020c6c826738401711984622bb801202e85c67059cc610498cd000c5da0419cda0208eca3ae8e768d0800212483f6005831909fc952257808a18c82d5005dcce0059c45006cd5a1be40171ec8e121e4837670b8016207846e73c401711689d2275869a731801609f801a02e8e52705481f256895e18985dd11bcf6e2299ce10ddc952257808a5cb431b176810673680823b28e463ae8e768d080021ca84926ec894a2549bc602d87ee3c280fa0409c2e0c58a1a0c6881e73382d218f862273c9cc61988e6240f846e0dd8b923f08f4e36687091fbc23a72f41070419bee01c849273887ee02480a66f19c2e02d823e3c247ef7389bee3b38fda3b28e4629d89522968f7a7398b8a2f1881a94687ed3dec952982a74e6f1881a02d9271041cece3f68eca3918492254809e6309ce6982a74e6f1881a01980b60418f7a0c58f9e70b58c3254809e2e28bc62f0881a359a52673c45db176849225498e1000c492116895227489d61a78e1e0008ed63af98c2638cb5a2d39cda73a96aa6fba65a1529cbd630c0023b58ebe27489d6116869e38785db8f4805a019807a6f19c2e6309c45000c9d2275845a1a78e1e735866a12489521768e763ae8002920846e7398ae28f480820199cda9829bc5000c492254800202da3d28f79bc62d69ce69829cd9387c5e617aa69e73145db735866a12484667339cd619a84922bb85da73185c60048461176cb8a7399cd63879cee19a89d2275845a1a78492256895e10485da188862670b9cf23258ef673a8eca384846225480ba02d9c166f1a60a6339cda6fb88ae3db58cf0218956257816694b58c3254895e5cbc3420b34f9f254895e98c4f0b1258066180831e3c2a3d1250c7ce3e789415c6e19e7aa854684857075c1854a154853681257075c19e8614c9ea15c1c53a1539e715c0cb6e9b5560b1b8983d540c03e01282054c8cd5a37998cd27fc9fe8e14e3f4c88e3e6d854df24d8932517543f3819b794eac9e637389054cbc82650f532337b98cd4c0e4527139f521819fa14b5e0769bd52b36cf8dfe6ce478722b8e99145cc1a05687868bd851549cc23e04047f71fd9272815853680f5273152853e847526b797a79938ad10238a5263334a49d07cc3de07c525b01aa625494c93a81b4e9b0208e990caca1e0ca4f471d28f45490c75e9fc523b0209fc948cc2fa9f05217281a7b5462cd526404d7f2d28d7d458cd3a9de515b152a63943cc95e43c4d3314e8d31452c2528515133281a67d1bbc7be1bb48ff29d88fd223c57a4ea4187061888d30fc18630f50632ae9061440dbba04b4aaf2aba59543cc9d672446ef910812d1b4c6d21bb50c734e90f21d690c664b50f334ea77a6ff923248ba265431e34a6ff99325cb90c61ea83e2937994658693d68a78a9e3f7900e2fe9939431d22e48c9bfe9d987928d2972e0ba99320dc872a9de9bfe1968c6e3728bfe8cfa53236397f664e993e651892664598da4f5844a15c9bbe09d4ba754084860368ba542acd3e2e8a6552c5cafe2c58d3e2f890a35c68d151ebca9e1eb50970d9a4e13f3c08694f4f9b55382a25974f7f80085922694f7b0c781053a8d8e29f34e9b2d6a3b21084e1b1da8de306f877536ac09e5aa88c6964a55134cc1621684d2b8238d5e8254b2776d8d2a2c99fad34ac4a21279701336d5f260a93a679b982d1f9caba1f94b2712d9fcd2c8cb222c9a26e13484ce77a4b272c89dde83184d683c4b232c88b2612884a67874b272c89df6))) (q (q (ReplayFast.packedGroup 6 0x16198f626944672dd8b6e4c0445f1a99ff9116e7f63d3442777e84b2866441b28d97e50fdc6a60ddc5be86e431b11380220cd4297103895a25582950a6dc8212d9d390a5cc2a8f8427f1298015068cbaa11f818b00ca269054c95a255a569042c4f21268e8d041c58e26941032ea848502cc95a255a55d029c3ba0fa407b12786622e38465018ca7a3994003254800271b9cce018807a3fc9bbe982857215d863a18d861e7369bee73a9cf27329c2e7318b521f5407b0009c6e733810273c807a73680a66fb80767398b3e732810602c86361879c2e7318966389846d041c00271b9cce0409cf27399cca3599cbe13489ba2748d860299bee01e9cda29d8a5a2dd9cea237855222b989a10d991102cc00271b9cce018810273c9ce67328d6626e89d236180a66fb807a736808e29d8a5a115857673a88de02c88ae73185f26924103256895227489ba2df863a3628d11029c0a60009c6e018808e73385726349cf201e9cda739895227489ba1719c2e7328d86259860a3599a61029c00271b80620239cce15c98d273c9ce601e9cda2cf85e618d861e7329c2e7318d6601f8cb20688b4501edce60009c6e018808e7339cbe101895227489d626ea2e22e09ce20298572633a56211398d2705861e137813273c8d8608d8079029c9520009c6e8b880627388b8202a9ce60239cce72f8a7627489d629689ba6fb88da09085768a6844e634861e137813273c8d8601edcca731869a7278d661989415018dcca6f19cce0009c6e27589ba0419c2e0d5831e0189ce604280a66fb809a15c807a04098d254f860a73c40a7018800271b89ba25489ce0299cbe6f1823a0428062739800271b9cce0419c2e0c789ba275835613389ce7368862496882a22b953e73a860a5c09cf1042c0627399bc60009c6e733810670b831e26e89d60d5895227389d218e9cf23618d6656c896673680a7219a2e1018dbc60009c6e733810670b831e26e89d60d59cbe133840629d895a25589522968b6a0189bee02984e22e894ce2cb810a18e9cf22599cda02aa2b631688d9042dbee733800271b8a7629697da8c2857673688de73a88ae5324107254895e02886360b540a772780b60179cbe08e84ce0c780fa38e80a602c9cc617b9bf502cc95a25785dd029dcbe1339cce0009c6e179861e6fd9cc5018c00271b8b6a6f19cbe1339cce27489d626e809a15c92ca1158e8613885e61879c2e0d59c9e1a69cc6018831e6fd80b61988e3a3cd94e603e859a1bc407b27389ba21940172e2a6e5004d32238f40037329cce7119cbe12d81060009c9e254801200580c60dd80860979c2e01e80a614b854e0749cea22496aa7389cda2d684263b28e121f3881a20881421399ce5029c37670b807a0009c9e12d8106254841a3b38fda02980b273984e69828e8e736857e3a69cea2289ce102cc4b69f540a70dd9c2e01e810612d841a3b18f3e0009c9e0318086097881a050813e139831618c40170049cbe12d81061059bc60298016739850202c810320b9ce102cc06604184b61068eca39180027278b9e0069cee3939c15029c066254852e1539cea5aa9cda7388b5a20984263b28e1239187ce0068892705825607440176f1806612d81060009c9e1028956257841a3b28e46005801a70580d205980560259c2e0c785d9006c0b208b8101005dbc6254881a0069c2e025a74e005401b6f1806604184b61068eca391831e18180170c69cd9004dcbe12d8016041800272789526fb8072152841a3ae8eca39da2c6391801a0549bc608e8012206831a7368b669d387ea029889270b81a60c7800e03e401308ea6fa0428102705831e0049c2e18f862273c9cc692b865a11741532e89cbe6fb854a102841625689561398e8e0ab8589006dbee01c810672f84b6152841a3b18f3e739845a7399cbe12d8016105895225789ce27489ba0c5801a6f185020c79c2e18f82ce73c8d860298d66736886220a988d006dbee0009c9e1028a7e29d8956254895e031815209f9cda0248056062825a00693ed09fdbee12d854a48e81a32089ce1054c37670b8b4201c810612d854a1068ebe3bf8ece3f68eca8b180160009c9e0a888be705825a0548092736896673c86260689cee2e18bc21ba85a5068c9d227598fe1a583ba73e415301c810612d854a1068eca8b1800272780c61028956257805605481a2006c24273840170418002727895227489ba09f9c2e0059bc60069cbe12d86fa739829673c8d863599a620a896590a5c27e70b807a0069c4672f84b604184160009c9e0059bc61be9ce68f78eca3848eba2d0829a0c580c610283f629d8956254895e5c09cea153871202198ce09780567459c163b8815220681b60a59d5a1f49cd90a5c2a20a593729259652078910a38347135c084391bec95213998360a895f1006c0166f1827e70b807a0418002727895a2549cbe12d86fa139a60a1cd9836736865a2d689661099cf23b18b623cf801a34446fb09f9cbe12d9c2e01e8106) (ReplayFast.packedGroup 6 0xce947a5a2911e4468da237f86065a3433b2738a8a2d4833a2f183c632c8c5a43f88bd32cd1168cb90f9316ccb23168dfe344e32e5784cb35b3a4ca577433b273875a0ce87a52d4d6562d486f251c910e44188bd0cecda22f1833a441910e181833a2d49655316d67237f966d0cecbc6316a32e0ce8b85327cdfe58e49bb73d847d0cecda2298888a6ff8b62345833a32789ba2f79111327ca62273888a3689bfe2d88d160ce875a37291126474c5b2a289ce2f183c636895de43d90fa37f86065784bc71bc946d2e7c4367fa49cf0fd89ce275d6a637f96a1273c3f61bc947e449912222fcda2181478734e8da22b585d65c988be64745c71c683f63698a8a0fa83f21d8830a17183d289c82569cb80269c7971d1bcc3f61e18b86586871a5a891264488d3a0c58da22a08a6229196961bc8d8a1438a2633382d25a78d169ac84662de893223396991bcc3f61e18b8644991221bc43771ab83751e1d63a2738b8658687865988fae5a18a262754b93249a491275d11e4468b911e1c9ce447911a2e1961a34e8da22a0875a9a3a50695b830259f96862ea8ce28dea6b21e18926270a5865a049cf2e1961a273875a9a3a7a234e8ad638a88be2918c8e58d962a58c8ce2249a6b1273d0fe2e1961a2e789ce3c9875e0c58bc658da75a34e89d52f1c42a44d49cf2e1875e9d68da2175961a444911627381f23238ce20a99376599892e7144b9f2e78f265874b9f2f18d3a0c58da22e7842a5c449cf59a911628989cd2f1d0f68cb91112e7d5da8cb966907ccda22d585d61d7a75a8d68da62a283de07c83ca7bb87a29cba3ce1c881ba8be4b9334e8da25c34b872c296392d9c2a65a74b579a38c8e1d68d522a2a7e20c2a43e0f491a289c4b5337f96592d1c2ae32a4b0b37f963d29fc6d667647871e197e5275cad622f49cf8d68cf68f349bb368a75a6ff916230b498398d8c9a255cb662d8a311252c5be349a391116c746116a33522fca8a2988a2677c8d8a2e5905d0cec7b6706833a6d547df2bf8a7a2988cc68c480360a087de952486b1b7a5ad18cc9e6377460b0098141166ca9e40343f70fd8e06651445f02e8ffd0fdc77a1c6859a11787ea0fd8da218285d618c87620fa463318ca1e9182c77a1c6859a11787ea0fd8d3a18283ea1d8a43d218c52a16046f336896d9182c77a1c6859a11787ea0fd8da2298860a1bc8b0a00b87b69bb85fe8a984511bcc77a1c6859a11787ea0fd860a3818d3a36888621bc840617f886a4284863218850e2dfa2521a986ce55548632da88691e1cb6236246f31de871a166845e1fa83f61bc83ea3688da62cb8d3a29e8ad69d683b68fb8a26345a5c5182cd3a3688da629e8a622b582d299d8a261c49df233d8b2e3628b9a89983b661a43f734e8da229e8ad628d860a372886217587860cea3f29959c1a2e68b628de8e064b083f64bc47873688dca21885d634e8da6298888a9958b629bb87b621a84061e1486b89486a61b296da2ff91c5182c86a7e288be887860a87a48bf3688da629e8ad622f48df2dfa37922fca3687a860217ba09a87284062df85d65fe9b4e0be8bb22cb486b368a04e872a1ea17c85ea887a09a9a48401219e35695f485b90d8fbe0d7445f11787eb3818e0267a47333818859117c45e18dce0658e445f1de871a18d839e1cc845d18dc77a1c6859a3818da28018dca1fa87323e9a76e8cb863621890e643a95ae5b68a2690e48632b58bde6d3991d18de00637286351face0634e8da24bc97864bda76e5b6a65655b445f2a29c3e381845e6a14733166877a1c688662188da22a29c3e175a0067fd8dca16f8e0618dd2c255592c6647459b1de871a2a286361fa859a70f8732219ce065cf47331cc8862381956d218c6ce7fe47ef52a8dfe529477f37f95dd166c7ea18d8d521ca877a1c68da23698a8a16687ee0c283d2993877e9cb83021a5847289ca04e014a37a5cd83f21198256096858e9a5a2ae143477f1ca863635487ee0c28da21f5872a18d8d521fb830a993859a3688a621df8f12270910273d881e3558c9e753a379207cda2298a35a7538ca91dfc77a1c68d0e1df8cd633899e1171ca8a0c285c60f447ef1de87ea0fa45c735485c5166c7ea1fb872a2a286360c283d23548da216683011fbc77a0fa47eb18d8d521ca877a1c68da229887ea1fb881e1f48d0e7e888623818e026e8486338182aa216ce025b3477f880877e869481f368872a18d8d521fa82fa993877a1c68da629e8ad628d9b4e0c09e420d58bb22cb881e33d9725207c81e36147ef368872a35487ea0be8cce1fb8a363618356207dbbe4c047ef3388cd6368872a35487ea29887d23819ba11fac2fa1f5e04e1a547d328a8f111cdccd63389ac118dc77a1c68da2175872a18da35e1cd47875cda3091cdce066584713014802e1ed82ca6d546fb38192c11bccda28d646eb381978518dce0665f46331e2a18d181ca36176d6da90e45c71a8859b3939d51160c58263c89a512ccb7621a446f)) (q (ReplayFast.packedGroup 6 0x3a4974a5d68e820ca42832988da23c4828a3ee8a7a2b58d0a8d6a37a33182822e68ca51c4c6161c88da2181828a22f833a3648a6234e8a7e1c48a2621085da013840610390ca3318cce4598bf30db8ab620790163a99e46419839236d818e3118589210cda221087d6291c29e053a76e1caa75a9afa359210cd3a3688bf236247d7210a439185c7223688606175828a0ce88be2ad82d218587d629194920db829e17d97663389031291ca3a273c29e05389ce6574a3b8cb9509210cda243096d91f5d10236887d621090ca5b6850e4328da23458afe63248432079102368836e36490169bc8ea64a29e468e296da0e4870a0638506143a2fa345481f1d1992d1f5d1020db8da2459975252587375b6850e3339031185cd0e18587365d29752525975a1b18cd20a89f851cdcc5a32c9a0269886a31d1a6f1185cda21758d0e18583ee10586a21cd87d6335991a43495520aa8f2a7768d6a73d9fa91cdc36e0a799520539ac21cd90311f5d55a56c85be0aa8ce27df46a33438f761a894aa528920252646a30a79f7e7e186de846461710183ee18546070fd875a9e88605185d0ca4a591664839289181c3f69a38c86440875a3548da2181830e18583f69a38da28d6875a1e69cf61c88c6232a461711f8301181c3f61d68d5236887d63688d520fda68e44086168d68606321881e29e8a622b59cf62108b6226546070fda68e3218c8e44086161818a4635586a20a28a39355c3f61d68d520a2833a22f836e3688a623558d8665499ea2f199e1361d52a359cdfe5494d5728887d63c44cb30dba3a237f9a5d316d54637f9549291c61626e46a31d68d5229e8ad69dfa0d220586a200da27126ed94a37f9945181c60617146170fda68e368a35a321875a354a7765b6a2720c0850e00d8b6e9ab847d181c3f60a2833a22f836e181875a3548dfe5298cd60a786de4088e923c895ea185485f0a786d69f9460722f833a0fd875a9a38c8e4f2828a52a97ae0db8a825ef99562f1892624797b65e7885e5e9428b0fd8606354875a0bea64e4408289181c33a22f89ba0fd86062918c5a37f8a8a0f19741316ca8a0f18da26ff91022fcd15e5b64a47364845a37f91026598d921168da26ff92365b649bb0fd86061f4d0c61e1cdfe652428b0fd8a7a2b58d521d682fa9a39b3235287a648c9e423218c8e00d828a26e847e1e6a2921c8a0d210d8346140470337f9a01181d946298833a36886060a482aa1c087d267747033689bfe44092665b646070fd8a8a0f18da21c0919e46686062a283c65ef8a8a0f1a7211c0c8be8cb83f6298833a22f836e2ad8da21c09962354875a0be869681387d20e38e923ea99ea8f299dd1c0cda26ff91025b686f32f792c119acdfe50145c75d68dfe5d543f71bca74a1718d3a0ce88be0db83f63688da6298866a2fc87026a792aa2f19a9a29f8b2e28d98e919ac6f29d285c61c688be0fd878675f866a3729246647466b0bc8da219685d616f8a8a9d6a1ca0f498fe837866a86e478722f86f2171a74a0fda32e3688d3a45e917e1e147032b59b4e1c046f30fda74a1bc85c51e1d6da99547031e1991e3729e411bccda249f928218145c70fd8a461c099f649f928254ea74a1c6833a22f836e2ad8da23699a2e28486f20b49a2a0a890322b19f3e3338e9279185c63888faa3f89736688896e96288227e546f31c083f649f92829d28d3a3688da629886f11c0e74a0ce88be0db83f63688da61c090e243795862f18c5a5608cb22cb4c5b0fd8702561a74a34e833a22f836e2988bc629f95812f1c9fa90c4703291a74a34e871a0ce88be0db83f6298829e40887023a48faa70e8a7e0b49a9a7cf85c6119a6ad1c0c33a22f836e4088e923ea9c3a0fd871a291829e1c08da23698a629d28bc62cb8c5a32cca2663a4c5b0b49a9a7cfa35a8e083e92f1d3161c48a1290c930d1c0c41210392a699d9f667cf9f7a1c083ea1d89f89291c8be2918da219685d61c6833a0fd8bc60dd95852f1d5ca5444a47368a74a34e833a22f836e2ad83f63698a6254e928249f82e668b8a4668a86f328986f263a8b2d291ca1249f92820a88ac63a49e463a08faa3f8832625ba58a2098a466884b7b0aa829e5604b53008a4a122fc3f622f8b526b88dfe6b74b530fd88be4b78da24b696da34e833a682871a291a656362850e6b495622898cce345829e6b682d26b78b7a7e59f8e208a6b129fca261bc49cf338a07922fd97e22f895737f998122fc8be0ce99323688d3a28989560c5829e10a970e0c58a2699d8d8a00a803a0c58bfe2fe91ce0518a7e4b8495736889566ff910248f96d9255cd3a2898da243590da5c348bf0ce993222f997a0a78ab62a08d922988ce270e8fae9aca07a3ec8faa3a7906e0e18db60638c4622a88da5de8b5669f48bf3648dfe2ad8a8229888be33882aa27e8972714a4323ec8faa0d98e9e41b838636d818e31188aa236977a6bda34a55948bf3689b0e4bb92ea18195691bcc95633d8d790cec6f2) (ReplayFast.packedGroup 5 0x2d581061d7833a22f836e4088e923ea9c3a67a95ca28499566b092ce17e8376505925224b9aae9849ab50a0c4760fd80922d5828a0ce88be0db8dfe1a4952628793ce6af847622f833a0fd828a024875e2d58dfe549829e07c8106298828217e83762bf8dfe335836e2ada4363a48f223fd8e825498a1e0ca86de21a941218689b2217841635b98522ee9fe911dc10626e43773688da621941f336883f60248b5617581060a28b0e101a67634283ee4a58dfe4a341070fd80921d7828a0ce88be0dba75a2d58c8e04181f299d90c24088e927918faa3f89c3a0dd92be4b092ba28499562a589264ad9dc24ab4377572926507cca6234e83f6024875e9d68da2323812e8d68a7e07c96da0418c862d5828a0ce88be0db8ab611d83764088e923ea9c3a4fb885e61395ca62944778a98b7e7fa43770db95222f19525041c28a54183f6024875e1e6828a2988d3a0fd80921d7a75a3688c8e04b922e8d68a7e07c96da2d58c860ce88be0db87222e78d8e8cf850e0528cce2c8903260d40930a2833a22f8da2181809211d91021718a260dd86168bc810645985d9041c36e2ad8d92298881e95390363a98292791a38a419a3620e4870a333818e1418db6311854604146174408da243285d90ddc4761718a26440828a1f58a6211d8d3a1718a7e44080923688606175833a22f8a460dd8a264408da245a85d9171c0923688606175828a0ce88be0db82d217186160a79f7a16f90223a4995e3ea9c39185ca3a528949a0aa9d35171c28a5418476181833a22f85c6207a6f265045c7440836e36891661cd975111dc09218183f60a2833a22f836e36889ba11d85c64088e8a8a7a45d171c61611d85d60dd4093181828a22f833a1c4809211d829e17199520539965171c5c6185d90e5db45c7572a7225ef44771fba32e5568dfe5554093298828a18587120a080923164283014802e1ed8751024c71218186160fd87220ce88be2ad8da22a08a620a089c22718a22171865e342881e40d87de0a4a75615d8c6626587f2007802200a80928d68dde1e4a5c211d8b269798cd91f7c36e3688d92298903640582923a98996791a38a0e4870a063850616284068c2a35a73d8ca5197cab61f78c62207836e3648a6240d90160a48ea62659e468e28b820e4865e1c247df2bf8da27428b627fa847a126983e37f98390a0c28a1c48606185872222f833a3688da63648a622b58f120a48b5214a82822608dc632387de3339d0a90d8bf2))))) (q (ReplayFast.packedGroup 1 0xc3c6d68ed428b3c997690a0e07e65241f33688d520c0a68e2ea847e00d830e53a41070ab8ca1024c1060a2828254a828211d81f20fd8092) (ReplayFast.packedGroup 0 0xceca82298a60d)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(2,58550957),(4,66711744),(5,20217629527567),(6,4758337853920645636),(24,66968787),(27,31316856454),(30,10351840919839271),(36,66975412),(41,13219817402511),(42,28507736741),(44,8636626986706594),(51,1163753641890538370178698),(53,32130567823),(56,7294592625479815),(63,3840672102620681),(64,32125832838),(65,8531004201982626),(66,15966047651884),(67,7506732205027985),(69,3500750621911618697),(70,15969947820679),(71,1857435438436982527108),(75,105667),(77,13836953670297),(82,13766483845257),(83,1064788298824954388),(84,8636626584839842),(90,8811378329066123),(92,19670830431773),(97,27702433451),(98,62740103),(104,32122949799),(106,22181617672),(111,50691743),(115,7262022546824845),(116,27425579149),(118,1025597568283200200196),(122,941559976954068737546),(123,2002345645007969798),(124,4602516185720645800),(125,27835048587),(126,65076832),(127,27836097159),(130,1750215465683399185),(132,27690344591),(133,26757124263),(147,50675871),(159,20217631886863),(160,8738255421862452),(162,1681503369220876155929),(163,12252775786643),(165,16317849118379),(166,14525085540905),(171,8530935482505890),(172,16317171194027),(180,28501422229),(182,9855477985060881),(192,8672011196655782),(193,3735817413583510660),(195,3099872387152409),(198,8354387356111013),(200,1750392832935080982),(202,19257708261908),(203,50675345),(204,13766483780105),(205,31854777994),(206,17280324184781),(210,21515020424),(211,7505286945907333),(215,21586252686365),(221,8989294123908258),(222,66684444),(223,11016496292491),(225,38125447180),(226,9998206727893516),(230,6061620504050189),(232,3876957330356753),(233,19662099985430),(234,34273574542),(235,17481641017928),(236,2182526809497419281),(240,11016497343630),(241,17549412349081),(242,13078217176206),(243,13078217174158),(244,13078081645710),(251,16791486146613),(253,34291417268),(254,39487557129),(255,17480967307830),(256,32927468181),(262,33484271257),(263,61165193),(264,20075359784997),(265,8175711852450343),(266,8989154671952536),(270,16240656586796),(271,8530729735639207),(272,17480560967720),(273,13011110677141),(274,15692245061797),(275,15691170269828),(276,15692244011652),(277,15692245060228),(278,4296555239849501),(279,4229353627995663),(280,20210784423430),(281,16317301205045),(282,20217226874374),(283,31724754084),(286,30917873831),(287,30914203270),(288,15829951401606),(289,30917873286),(294,31182112809),(300,16317296233608),(318,31182898824),(322,203625),(323,65399016),(324,34135363612),(325,2001149307240847881),(326,45176458),(327,61429931),(328,31452124810),(329,31456581261),(330,61429386),(345,4476813809827357),(346,31988207241),(352,25277581452),(358,24202294082065),(360,20493045356042),(368,24471752329),(370,34141667356),(372,24474904210),(374,8989158569772194),(375,32527967890),(376,32528492178),(381,3211774283601949204),(382,34276195985),(383,8597929985124405),(386,7048439057683078),(387,12941583733285),(396,34288012990),(397,33308),(401,4476100042206569620),(405,6627193233942674),(410,8738113136650256),(413,17555458440846),(414,17480700488862),(415,4472477100292633),(419,25549431974),(424,2994733466794521),(436,6767791535354425),(441,896201096038465680406),(442,21223470110),(443,51199120),(444,17133067354166),(446,24470389302),(448,8738255407442996),(460,65045020),(462,24444698143),(463,10774259140945429),(464,17480554676240),(475,30914203273),(476,14647842317),(479,21238135836),(481,33333232180),(485,13288407915168),(487,17549419966112),(491,1750498386051349014),(498,7572182309449),(499,11406618723912196),(500,8985301941010996),(505,14872049166469),(506,127041),(508,15695473642116),(509,11704359481389),(510,8670639898856598),(514,8741766837915785),(517,15833181032070),(525,3419216906848264),(526,7470928281763884),(527,5848275627016),(530,22860613667),(533,17139657446069),(534,4268539525652),(535,1659192255990739473),(536,16105633552522),(540,4493794751793138820),(541,27566103185),(543,8812479994763946),(544,16247378221195),(546,34290919577),(547,31853726349),(556,577126495305366597022732),(557,4511953607518947994),(558,1182781566487173585507460),(564,28642215564),(565,31729223820),(567,4602519764505021090),(568,16448427742887),(571,11759152459977801),(572,8776738735734937),(573,2356472131953054465553),(574,34142519393),(575,16453804856975),(576,17142337858227),(577,31998186694),(578,27836124302),(579,31998186638),(580,31998184590),(581,16383071587470),(584,14183077026321),(592,923799119578130554884),(593,1804823127164985353),(594,577245857898997371646998),(597,65061434),(602,23380216818244),(603,11969020535539732),(604,11970670340647444),(609,32805067465),(610,13284375604366),(611,16797136153241),(612,16796599290004),(615,17139791923348),(616,17137095488136),(617,88108),(619,9999034584152601),(621,34276196511),(627,3825460101301156377),(629,33336360988),(630,58542121),(639,11970670339856969),(643,15349719844905),(645,27691655311),(652,8739770079720081),(655,31998188233),(656,34138515484),(658,2584130318511991168525),(660,7786519121491432474),(661,66682944),(667,17281662946454),(668,17549418125983),(677,24202298039885),(683,11686719445817868),(689,9999038878594073),(692,130113),(695,24202299093072),(697,13288130027145),(700,201485),(702,8949222590408744),(706,65061404),(709,17144093698217),(710,17478950348840),(712,31182098473),(713,11429486858281),(716,24471752335),(721,8530591885122210),(729,3825812288618639893),(734,3825818337415543317),(737,127004),(740,1750639056302920217),(742,8213862748890262),(745,4439649310555860135),(748,8142874722520726),(751,13387204548162652),(753,6677211658778),(754,24755145314344),(755,213845),(757,8530729728574626),(759,33468270233),(762,60136137),(779,4530145099213014178),(780,8425243860378778),(782,65886379),(783,53303467),(784,13457420926377022),(790,17066629294104),(797,49156775502),(798,25953659436),(807,61980),(816,17549015738547),(818,17212950832818),(835,33350330548),(836,4473138215412066844),(838,34279889606),(840,66711649),(842,8600951751733284),(844,20493046666767),(850,8987709012274850),(851,8989225404431522),(857,39907864),(863,11407237869474308),(865,65089560),(867,32125833383),(874,8354665730480776),(880,13449173917031486),(884,34291182830),(885,34291182782),(886,34291178686),(887,34290130110),(888,34141994678),(893,17066622747188),(900,207685),(901,7081983121665035268),(902,66682550),(906,195),(907,923491852253352173572),(908,34142519360),(909,221977),(912,203529),(914,5639138527158799),(915,32122162831),(917,150285),(918,8739562842305169),(919,34156376092),(922,217873),(923,4494256693794400930),(924,17280321821324),(925,199475),(926,147225),(927,17488228449352),(928,215833),(931,23129511976),(935,221981),(936,3898617360413706900),(939,17137098109585),(940,203637),(941,221983),(944,203557),(948,10492233063878159),(950,203559),(953,188199),(954,64317077),(955,20555726346256),(956,20493313791503),(961,3908838338076685),(963,187205),(965,15691170269833),(966,196405),(967,213813),(968,215861),(969,5849088813593),(972,25953907345),(974,203577),(975,204601),(976,211771),(977,4475982331013661),(980,130296),(981,66646556),(983,14661582138504),(985,22349963628584),(986,11442425605167148),(988,17131724417160),(991,31724750988),(992,215881),(993,181065),(994,17139791915673),(995,213837),(996,211791),(997,16930540708999),(998,4582000870678620181),(1002,215893),(1003,11422951961),(1005,7444104811786046486),(1009,34123071516),(1010,7444245549811274778),(1011,11839114910345),(1012,7083676930625537058),(1013,199535),(1018,20218437193225),(1019,595936515325344499743935650),(1020,31317904009),(1022,201581),(1023,4229353627995654),(1024,31998188174),(1025,4511425704497862283),(1027,24202299085329),(1029,19662107328025),(1033,1750498381620848652),(1034,62215821),(1035,3735819338133609604),(1036,7982875423769),(1037,3241227008094740),(1038,20280848437264),(1040,8777913827689634),(1041,19323213068825),(1042,8989152118129817),(1044,34131198488),(1045,1968078748044876128906),(1046,1750639056296619025),(1047,603204246493442935081223322),(1048,33480354509),(1049,213885),(1050,4439367835569164935),(1052,195413),(1054,211839),(1055,1750639122602799624),(1056,2887238926039522824),(1057,8742591882956968),(1061,9998689913027089),(1066,33480855193),(1071,22279223282185),(1073,8989151983645236),(1088,130755),(1100,23380213643801),(1104,8953894178701854),(1106,21243959945),(1109,2994733600485910),(1110,10281065629633037),(1112,34290911897),(1115,7612422760247953),(1122,34273581227),(1131,4494221511301360290),(1132,34273584287),(1133,785376304128700459016),(1143,17488077189160),(1148,2994733607303705),(1149,6273820743984153),(1151,17488088711252),(1152,4263158111562269),(1153,8989152120498850),(1154,65376963),(1156,850136516596331980808),(1157,11969020128410137),(1159,61984879),(1160,3482415081821843980),(1161,9857678894709273),(1168,17549412613774),(1170,31320527015),(1171,1972126354981316992726557),(1172,3418941756815889),(1173,6731298269631625),(1174,1894190602793263113),(1176,23380884757065),(1178,11704364767277),(1181,66634268),(1182,13288129500297),(1185,16034767653517),(1196,17069861017664),(1205,16792832002101),(1216,16792828323893),(1223,65111744),(1227,3681984076846471689),(1235,1995857161652729356420),(1236,8953898757848116),(1258,17556672713919),(1264,14041901505162),(1265,17075365308565),(1267,3100011436192793),(1268,5639276526051854),(1294,27690344069),(1295,17069305270337),(1305,17488070897680),(1315,25953383057),(1324,16792828330037),(1335,8735636010080841),(1339,62740111),(1340,38133316108),(1341,156459),(1342,23376050819604),(1343,9857680237408788),(1344,26213949583),(1392,8953893373395480),(1394,3416945937627673),(1410,2290644776101278410777),(1411,4472477100293657),(1412,25953398431),(1413,2356454091252603126946),(1450,31865277069),(1451,7261737586039324),(1461,32123213450),(1462,8989158574228642),(1463,32123213455),(1473,8315216172442157),(1474,17549418640017),(1477,31856872077),(1478,8316453928329261),(1480,17135485137555),(1481,8775501788309145),(1482,17474099886096),(1485,4494115958587740834),(1521,5848685621768),(1522,15971963998916),(1523,4087445892379668),(1524,26883437141),(1525,146201),(1527,2092913033848825864),(1528,33481140917),(1529,33484288183),(1530,2093088959878151705),(1531,23380216818196),(1532,1182643179314186465122948),(1535,32939009701),(1537,8600951756747309),(1553,5957588370137741),(1568,33484804777),(1569,8174409970164365),(1576,15967257449096),(1581,17549418652825),(1582,17139791922840),(1583,10033596720490504),(1586,8636832474039458),(1589,8777915305133218),(1590,22323175465),(1591,16930540702879),(1593,1172955595479802194952),(1594,65392344),(1596,12942121703469),(1597,16243074091053),(1599,32125832847),(1601,66646586),(1602,9859949053882897),(1606,8322989976095),(1607,8989158027117721),(1608,19662099986969),(1609,7444104398663094806),(1610,34291167934),(1620,8322178365977),(1621,3418389583510041),(1627,17552508808857),(1628,31854777999),(1634,7050081597692480),(1640,62495405),(1641,11547633910583816),(1660,25952075409),(1677,17480564113460),(1685,4474831342137285663),(1741,4602094729410680896),(1747,17140997254809),(1749,17140733544596),(1756,7982883289625),(1773,3418735993173004),(1775,31320001161),(1779,16249252829860),(1780,16225324520997),(1781,5478632319866641933),(1782,16240628226597),(1783,33464601736),(1785,15965241806889),(1786,17139789556377),(1788,8316799010820748),(1790,20493313791498),(1791,34290913433),(1792,25951558304),(1793,20218434833935),(1794,11016496293518),(1795,14175577119369),(1796,8317006100077112),(1801,2310156276534588028047),(1802,4294723363639204996),(1804,6677218756628),(1805,34279888073),(1806,45656336921),(1808,27425327757),(1810,19529358653972),(1812,7984500744212),(1814,18281157157),(1815,25953921709),(1816,9859944751049745),(1817,19526673773585),(1818,3697732239499279),(1820,13237654550507049),(1821,13971570371726),(1823,13766481484425),(1825,13696690890888),(1826,16244152506928),(1827,8598481078889008),(1829,33065617046),(1830,33193800340),(1832,17074032578728),(1833,8601227446249517),(1840,3735817413719831185),(1847,3500891359399975558),(1853,8989294794986146),(1855,25280464532),(1859,7048441742037636),(1860,31998186126),(1861,4186388964260782212),(1862,34276210871),(1863,17551302427810),(1864,12943593892403),(1865,34116501023),(1866,16860475116164),(1872,16310720350852),(1873,24202295128593),(1874,62216363),(1877,17477333438480),(1881,34291155639),(1882,5921439236297348),(1883,34157226730),(1884,29175148210),(1885,16310719302276),(1886,45665790484),(1887,17556937981593),(1888,17479199915551),(1889,17133874262673),(1892,16317984118956),(1893,17557085586079),(1895,34291150495),(1897,8989228222475422),(1899,32123213453),(1904,28642218644),(1905,25278367372),(1906,23128252557),(1907,17480698904734),(1909,104107),(1913,65392839),(1916,33484826837),(1920,33484810933),(1923,34290903733),(1926,147229),(1934,19734845469716),(1935,3241436388276756),(1937,213789),(1944,11406962991569417),(1945,24202297252425),(2006,7825802244214951),(2028,16313948932745),(2033,31181586473),(2037,16240655489549),(2039,2309849960698871880324),(2042,15973836477092),(2043,11839114382980),(2048,16243072505901),(2054,17486887361703),(2059,3417148868537364),(2061,3068225480511735821),(2067,32527967893),(2078,7982875949593),(2090,33476144821),(2100,2272956331818542517910),(2106,6696460158005289),(2117,10877042236038),(2135,8601229863741485),(2137,7189452900343437),(2138,14181890072719),(2140,62740651),(2145,3284962043658266665),(2155,12529670626952),(2166,16317833628297),(2193,10280714513697284),(2194,12528158519831),(2195,5553685191754542645),(2196,6626916070092853),(2197,595841864647958121852769412),(2198,4006810749037784198),(2201,4602448570858699938),(2202,62740106),(2205,62215823),(2206,33350340276),(2207,181021),(2208,24202295917081),(2209,12004196973291532),(2210,181077),(2211,5378642594998538279),(2215,211743),(2216,10351220562611727),(2217,65398953),(2220,13012184418957),(2222,32930621074),(2223,203589),(2224,166669),(2226,19528694905364),(2227,2165429059816541711),(2228,34291176167),(2229,199467),(2230,17137095488148),(2231,16860475116173),(2232,28506688165),(2233,27432946341),(2234,24474904213),(2235,23445697213460),(2239,31719771813),(2240,34291154103),(2241,16860746438821),(2242,26488164517),(2243,1913118077396995599),(2244,16797136956100),(2245,5047132831447527958),(2246,20280848439336),(2250,1973970868115464),(2251,7933291039),(2252,19535280224794),(2253,5660817893913029149),(2254,65394889),(2255,65400009),(2257,65376951),(2258,17556937457305),(2259,5588619562386745881),(2260,17132664728724),(2262,8988677133927586),(2265,19527747515417),(2266,16796599294612),(2267,60904099),(2268,33350314147),(2269,34289608370),(2270,8989294401258658),(2271,8989020060222626),(2272,34288004767),(2274,213819),(2276,577218187782886806533142),(2277,577218187782886807322134),(2279,13834129845393),(2280,8326472807449),(2281,23380884732441),(2282,34288017038),(2283,9998691797842457),(2285,3100080156195353),(2288,4258024136435341862),(2289,65398935),(2290,23380884744733),(2293,13838559029393),(2297,34290919640),(2298,4087445898672666),(2300,33484826777),(2302,34291178679),(2303,1894291770786889143430),(2304,17557075345041),(2306,33481142455),(2307,4421140471510807190),(2308,1749476388784845320),(2309,10102938838250006),(2310,33476931241),(2311,19662099985433),(2312,1659296984070367240),(2313,8989155074337442),(2314,14868009003144),(2317,38133316116),(2318,34290913496),(2321,10106306902643738),(2322,4602449396168492194),(2323,8989155079324834),(2325,16247378778764),(2326,26145242802268),(2328,4493834345769429666),(2329,25543392915),(2330,1755508912484799240746),(2331,6909075010134093),(2332,33481125529),(2333,13078217176217),(2334,24202299088921),(2335,19662106279450),(2338,34288222286),(2339,19657938711054),(2340,1750639125022396953),(2342,31729195077),(2345,8986267379913378),(2346,17212682104501),(2348,8953897131491892),(2350,7047339143139972),(2351,14110754415240),(2352,15695473642125),(2353,4601779719627959970),(2356,17549015732391),(2357,14175577119366),(2358,8985303417121816),(2359,38401764895),(2360,9998689912501265),(2361,8813030684322482),(2362,8072368135432852),(2363,14864923570824),(2364,23034067988560),(2365,33193800328),(2367,917737665011678831778953),(2368,19526677969434),(2370,34291184366),(2371,11635106588817),(2373,14592727393421),(2376,33484788377),(2378,16247378228876),(2380,34291182799),(2381,1958964513591634729536),(2382,31719770761),(2383,11839114910340),(2384,6909078514206761),(2385,11635106587276),(2386,1163827537165161588665478),(2387,19662099986966),(2389,33472999081),(2390,6624843858459161),(2392,15692245060237),(2393,4602343361617167522),(2397,2356453067808730606242),(2398,38267547167),(2399,4602061611485199522),(2400,19735533097489),(2401,34279888070),(2403,66974409),(2406,17143954774676),(2407,16383068421774),(2408,4602484650471949474),(2409,34276208288),(2410,17478938050612),(2412,4403268670215775896),(2413,14041762306692),(2414,11841933744778),(2415,7047339142091398),(2416,12529670623366),(2417,8989158845023394),(2418,27417975433),(2419,8988400770710690),(2420,7613111836422801),(2421,16310720352421),(2422,12941300879911),(2423,28494080647),(2424,8175715634696237),(2426,31326309001),(2427,1178142606882713872182420),(2428,7261746448605754),(2429,16249252828836),(2430,45775857676),(2431,8989227819822238),(2432,14250883759761),(2433,3500503850672786564),(2434,31328406153),(2437,60661450),(2438,16860746704530),(2439,6849771910817142285),(2440,4085449005219357),(2442,5857215541300956164),(2443,25028546304044),(2444,14588969297037),(2448,27836108423),(2449,31452124815),(2450,8775843361131652),(2451,16930540701334),(2452,4439647038512114822),(2453,33484820633),(2455,6345029452370052),(2456,978832084474884268047),(2457,917737665011197660434566),(2458,1884599387694229639184),(2460,17477337108510),(2461,24201998485),(2462,8948396614504478),(2464,4602273061315110050),(2465,32004480654),(2466,34279889609),(2467,34288009911),(2468,34290881177),(2472,16247378249356),(2474,3393052018089203844),(2475,65394857),(2476,4088064381053465),(2477,17144231348952),(2480,4087445900257821),(2481,16310720088708),(2482,16449637535375),(2484,13696692466830),(2486,11565311006345),(2487,3241229961411097),(2490,4830535838628321796),(2492,5849485163033),(2496,32931145907),(2497,28367202948),(2498,25953910425),(2499,16035841395332),(2501,8985372407709337),(2502,1177662016856293062292118),(2505,12385771351583),(2506,8739149050887264),(2508,44385928),(2509,34129113616),(2510,17488072982552),(2511,17488074555422),(2512,13766481745545),(2513,65097768),(2514,127168),(2515,16040144767620),(2516,16792827275317),(2518,34290916542),(2519,2001853407536631311),(2520,33484298981),(2521,8989158037357730),(2522,30922330279),(2523,4267729238553),(2524,760548746907725006950382106),(2525,17136699139222),(2528,3608801691962470408),(2532,34291184335),(2533,25819951767),(2535,13689750181400079),(2536,49901219),(2537,17138179461768),(2539,17139791915668),(2540,8776055981959828),(2542,4474338616369512500),(2543,17478949061172),(2545,2995146320525849),(2546,34273575071),(2548,16039071025805),(2550,4584082397618343054),(2551,50417704),(2554,6058736369181),(2555,17209723291294),(2559,9858297369999897),(2560,3392558813810020900)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29425,get4 s29425 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29425 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a1890a0998ece1ea8a8624289e63239c961da4267048834e099a5167214f7709c808609b4f6f1108dee38198b10c1c3061b386a652f430761286ae53140e3080826a06e9cde0c180e13d3cd8e08589113cdd58e37a95853cac6b61b8953121ec1fe21e8ebd17dc5f61c646d31b486ce1b294d537dd35237da7ba68b4f13610982637e98393c2d1d647a8dfa47845f70808d6e0f7827209b80863b38ee232385f53b8c20224389122a1a6d13b3c202015830671d81fd17dc2020f785f60bc898917dc2020f7826e09c80860b2a6021748ece3b885f64398dea43b45f717d92fa37a92f117dc29e17d92d237a92c13bdc7aa1da4ee39ef928d3b3d13a37a91453b2c6d2552960a68c44971259df9152e0b2869854a7b74ec760e982a24c982d391ce468284b330f8a50d098cb321708261005d03a0054ebf00780320754ebb09787a93a6cb3a357845d3a3ddfa7db831e85d4d6f1ef8d6d3a1ddee8568e673faa0c1398dd8e7b68fea7a34e539e78ef9391e14e14ca19538fdfc27f68e3b14c9fe5241c7ba1ef890604b4bbf2ef89a5389dd825da97861d297c1388c5be47d4e1f694891e6914aa35d99752572978127fcaa227f4e0f820a13a14ca175371cca22e58ca935bc7ba242812d355c02a01382ce73f4cdb01193c1332dd265cf4cc724c87ad32cc93221a45ef85d9f6e17ba16d2fcc26a53b8ca12efd71a2ef8bf214d9ed52fce1562efc55214e9e992e7c04200981d529fca7e7d14b838ae8699053c29e0534b7f00a804e0b54afb1a28682332843d264cafa2644b6328d916e23c4b574319505287c2aa2aaa2868f24993264a05526cc9b22874b53650961a0a89505150d706150474f24f99551cdd7ae249979d155c74e9bc45431cd8542155a035150de761509e91287ca1e8174afb6f6a03e14ea09129fc8be14e9f5529ede468cc4a472e68c0928ee50289f8a95287e1aa150a125274c34202282c926ec2fa9dd43730dca44693749b326ca0b614ca16126cc53a91a47c71f1893270c49971509f71264dbd284748bf7da9f621539f41027c09e9d347971e5886521ac2e228487ad1a3e4de3a9a38a791872a1c5a4360d7886a0a49d21185c68e2ea88bd180cdfe4ef45f317c861652c8eea180461718585f37fe9ff617a85f217ba0167f084027cf496f1009bbe143496b2ca8d15180dffa7f086027cf48bf11e847e3548f95185c8be9d4a2ba009861522fc0a28138b0611441f307ca301226cdea606486734e8092375481f0f881220d246e70f682f29c6a4750c8c3225bd96ea57196e637f83270c9948a5be8a3637a96fe0db91524539bfe1b9a3e65b88bc691296f11b9d15245390490c9c36e2a695ca0b996e237f96fa99e8a1234e9e025bc82a22b190323a49e463338e823ea8fe2360832625b8ade28b88265bb4323604832237f98150c8c32257d985247291c60d98dea6158d3a207981e0248bc69428dd6613872a9db86e652f481f37a985647191ca7839206412984e1caa6f252f432357b832261891d24738dea619881e783985e481904a1caa6f2530481f0d98dea6198d3a47391d260880922f1a50a375985e1caa76e53086e7222916258543230e795ee20788661b983222648d9a1168af90c8c3221d183662ad889a9378ea6791a38a0e3835e0a485ba260489b28d98ea47991e23338cee988889a0ab8e8d226c7463668366937a6223a98e8e791a38a1c5a7710c8ca361d18d9a0d98ab60ba8ace937a02e37a8ea63ad829247b91ea791a38a2f394f20d7818e16e98ea22f98aa2538322294889a627898233391ae25a8c529264983143a3c619386522f98f721c58f1522fdbea33fa7ae143a3c697a8f711b9c74636683662ad82ea2228cce260a4de116a6223a98e8e791a38a41994f21c28db6063850631186e61c5858d1b9cd3a470809222fa33e94c983660a86e660c498326089938cb9839260d1e2479904921acd9a0d987461c285062ada4de3a99e4641994f236d818e311858d219c86621a48bf2898d3a8f99e0e3628cea46e96d921ac74636682ea21aa4de116a02e37a8ea62c68292536a38a9bc835e62a85ba2898cfe19386521c58ea121ac7462ad94d2405a76e9bc90363a9983a62982928e28a2633fa7ae264835e14385ba2fea2e619448671d18d9a11694b65fda6f2783980d210cdea581481f20798523819849207c81e21095fe38195f9210cab621091e2479986261d9e3e0a48dee62c8d3a97f904a29894d29f1886662948432108dea0ba874680b829238191da475987e34ea5fe4128a62531a6f261c8867289a7b1207c81e60e982637e87ee610481f207a32e61888433819859207c5e6614984a37e98561fbc09276947df6ffa44a22247d7786a54d1d4e7662ef47375c1a06a84a853e7ac471383486991a4c9d230c9041197e2a66358d89185c62e74a46072d280761f3420f05e820d175d996604997e65899de549963a1ad91f1171ca2627c45472aea45511dc53a08b8d3253d85a9) (ReplayFast.packedGroup 6 0x5e589328a0a4923f78fe20c98f4210b924d1d4cd9a34ea33e2aca4de21a8ea624c891e4199b6e32387512c1d76632c9aa1203cc3a3a29e468a78fe2203a28224c9aa1260c9d266f89822d9a3462e089328a0886a3f8872a7919c5e30e89a5260cd4227499be2ac875a260a7a237589a63648c3a7918e9e3f890768a089323128db6333a3e628b932a2c14d4f0249d6530ec36e940434f0d399dd110c44299548cf2ff8ca5027ccaa233809e23643770dd8d4d274c89227499dd279cc3a94249d31769635260c75a32245db17689e51c4d7261c446cf0088529176c6ce65e85da66f40574d29346015468f0f887221ea45f731988769828ca9176c34e221a34a26085fe17685f517fca362f7996e17f45db2228cee17693ee6578a9e9378ea67918e2a269868e71745db2228cce28d910227485da269a6224af4983221a34a34e8092942a53231b89824fb99ce0e89739260d48e274872114fe4de3a9a38a79187460db8a9e1ea9c02269837271283921c18e2a14f85360a485ba4fb9fb62cc863a2604ecf38687a53b2cd9a0a48a9e20482d68b2a4663a2872a3b1cf428cd48f391c8bfe28d98ea23c4e2b0dba4e1383c3e61ea4c8b71788651b3cc8a1b34df71d883767674c8b32289e536ac71a7cf4c8b0d38e2a4978dea2c199e52e0cdea6dd4b6737a97b92c1c75a04246cf1b389e5297e37697149e73819991274cc6621d81c28ce8caa8b8a60a273cbf216246cf1b3834d1b8c75e1e646cf65e86e24fb836e2a786ce2218d3a8cf89ce26981920e49e463f8859a66a49cf7179c02245c75e0f9491337a9ac5221cdea679487b572881337a9a65203e4de5ce46e31b8834d201cdfe4d046e337a99e644085fa657973a34ea33e2a7a4de1d18ea64198d9a548925e66a886a1d4892632399cd1b3cdea65086ce5549ac62738d3a0249d962a846cf57295b68cb8d3a0249d9652846bb024a50919de34a37a9b1117fc75a28da57621945f746491964124593245812d13ecdfe5ed44672fea33e110d8d6143426737a82650f0c1b28ff43b71d792050d3cdfe6784307410a33d0b2c75e219426737f9ba9085cdfe6c341ff56d9ac65ee96ca69981bb28483664f3411b06485967aa410b4818865038cbfe19740970f58ee1016c20235b85f6099834e164805a025811a038810a04581ba325850106ec20209a8d6e400890e70a888606e846631a410b10385fe04284fa2ffa371038c20235b859201680e2046c4065c5811609a40e301682020d383de35b80e210281161408bfe19d8df5038c4f213b8bfe045929649f8e0a4a3405b08085920d383de09985f635b811a03880960168c8e3258d8e21e81fe0c18f11016c20202583de35b90029679d1224483b608581fe0b2887a0c1981e46e8ec652e86ba70aa08a8839f2683ba2120168b4207643074c08306986a2510b2c20235b891208581fe27989c22438a8229d9d122b68b5e291a402360a61a0f0a2521b28305025c2ca274809609a43c33c48f2a85da082123a0e507fc4061109d75042c25e16040e317d82660d383de164811a080810a03881fe3238c963c4887a11f876e0079d760f086e20f3ce0655143c387d9c5a82041ff0c282020428ada2439d122448ca629d89c227988122d78a4607f8d81042cc8a9a140e317d82660d383de164811a080830a35b80e2244890a3238c962a183d2042887a0f38f0a6328cb62e0410b11f868200782ca75d85ee1e2a251038c5f6099834e164811a0808d6e204830a2799c96015880627083de07f847e360869a0f085de2c18b1e302852a1108e0e4c0810a27480e1110e5d602380e1046c5f6099834e16483de0808ada1b398c6318811a967890e744891232983b629d8a8227089e6204880e291a40236081fe080876a96741ff8aea651046d8c63188c660808d6e3238c8a3258b66110887a102847e1db801e07f881209a82ca114902e2978daa1a0811a0048f366d58b7a1b5a2512d9cc96323821e3d39a3621e83062d9487b1268b220239d751b3c5f60d385920f7852e9758eca322851a63c825e21e86cd3b2c202400890e32988867644c3f023a6a91b3c52e9758c9611f9be660045930d385f632a859232886ce080826a37e8c826f38c3e2694dfb026a70d1b3c25e6ef8f7d164ccaa0d383de09985f60808d6e37e825e27481166efa00216484123b290ba63186ce8944dfb0d383de17d8ece101840e19d98f6161922a4868dfa6314ecf080826a32a8bee35b8ece13880e2958467708086753b3c2023b38677323891219d88129704c3f14b98f630f9dae2434ecf32a8bfe0d383de0044ecb0978116800859247e45ff104840617f4b7b592953a6899a2e6889a2a0a887c52d9e17687da0e671a9f1d1b4cb7a2d9947d0f3c50e004434f0808f760d343cb37b96d10f0c6d23b2434f08085f60d389ea2428a860c28ee23238ef60f2434f0808d6e3b38ee232385f60f08a8624289e60f39c963bd426717d820235b83d60bc8ee20f083ce)) (q (ReplayFast.packedGroup 6 0x37b9461042c7da5f24097042809637b8e0616799ed1cbca7a3a945f32898cf69ad421733f8215167ca264409e0e16785f22f7841a912a47117cce061de871a0faa41a17c9945167c77a78387ed0b0c2c21f942178f182150f5d1ae8a9410b37b8109085ccfe1d8410b381809667b8e06085810a65842170f58d3a1cb82f29a4878a085859e219872a1e38f5a3d0997e366a336651472f196997e1cb9e0e1ce80929e4812d1e2ca2633f82c61e29be90f5c3d64fc478b3e2a5ed1d8cf8a0b19bea3dca5ea143405b07d80590f5cdee0f546a724c9aa90f5c3d61a946cb24ca4910f5c0967838e0604288661ca877a1c691021ce9d860f586ca7fe473b289a3e633d8739025ce0602599dd1d4dfda7f08e3a269473b024a50a289a3e633aa35a4a390e64bc92c216f829e21644fb2aa84f91c9dc0a01647130d9836e5e246fb04aa4291bad04239b46e734f8d360ab46cb08598521b299fd1adc93e6bc409737b80961a9ce0667b459f16798111a4cdee3819b91194c2a297e91310fdc9620fd45ff0bd81120d645d727c8bb29da453f0aa8f9913ee2ee53e409702587e9112cafe2fb9fe9110ce06517420f02f820d0fdc2aa2d443bf3548762637434f049a5c1054de1287ea1ee87c80fe7c74097025834d027c3be07f40971de80960fda50a31f8c8e34e8ad6258809e8cfa6568fc8a360be8bde0548711027cd3a8cf877a0fda50a3218c7e32388669a48a362b5a5fe9e5809e00e802a2df83568d483d6050409f9958c962f9a33e8fc8a36054809e1c689f20a1818a205443b00d82ee95243cf0f39ff90a1c5868b7858d027c726112846e2699dae80040970278096440904a1be82ea1de8d3a8fca65602780960e7a5fe440904a10384060138d920d98cce2aa8286377872a9538ea679190660e383920a4818e195871e91685890a1c3663728c961ce89b295389a63a98a7a162409f2b58bde6d39049025c96202591020a19049025ca3663a8d3a8cfa69275f904a00e802a027881632380969428dde0508a8293b83ba243409f75f904a103840600a80460bc8d3a8cfa6568fc8a362b589f229b8a5a29da50a325809e10e83d6110443b072854210e44439039c550f3c78a7f9434f0d383ce25882d2219872a1de839e0faa6f254182aa36a43cf0d388660f387621de83ea19489620b482a27ce878a7cd43cf0d383cd104cc669ab43cf104877a1c683ce38195461a995550f3c9620b49f820aa83cd104c2a234ea33e5f4877a0fda50a3238c6e2aa844233389725f38fa23ec8a4e0db8f9238d94fe6a09a8623b9a790d3c412258834e440868e333a07a14f434f175910233b8cfa13e8cce81e839e1de83ea17f8e060d3955517fccee7fe863a38190e653496da7f145d70e78d3a1de896297f910236883269714413258841217591021a38cce17f468f0c986771438bd22f996da8dea4a917fc5fe194ce0652945ff40c836e1ba45d71de87660a191024814413104810b34e830a1d8a64e8e0810a323812d14fce0654944131108cfa33b841213ed1022ffa36e8d688cd110e2a6104ce061de8962175434f1ad94d10c9c41200a804e10182ce19442d70518b250a1ce06466426797d846d085c6b61a9983907fcabe70941073188bee32a408b123a0a1014c05258d405710b9bf296d8585014c05207f82166c2867609940530db81fe08583da27499be0c9834e67782668b689a20a4808a01493ee065893a4098a0a2448b821ea8eca2fe863e143405307fa2da268808a28d98ea2748abe0f682f22b6a39e04480560b5868e9c1804e0148286730881611089f22f98d361a48105015c3da8b689a202281120bc837e5c88dea015426767781fe085832609943c70af881d0d3c1fe08583262b687569e8834e09983b76d386e50d3c7569e8933e1b991fd0c9e34a0f1875e2a28dda323812e0c988069c543274cea715085c3266c292ee4ba81fe27499be0858dea6c48d3a647a33e31b8c8e6ba87ca6bf43270c9888667743270c993ee27499be06581fe53c9e463f899de166834e13e97962fe9bfd0d3cdfe27499be06594f23a2a29e937995e07f85fe678432707f83e20c9834e37a8de66e888f2773434f36697ba6e9826623c9ac6116853e20443275ce8d9a07f83e2440970a27499be6778dfe6788a3634e91621e998ea8cf872a0c9834e0ba845a14f87ae2829a390d3d2be6a8991e31b8c8e1f299cd0c9c91e24c93266dba37a94c42db0f89c010b2c6d60b641ff58d997a54899de0d381fe0c9880e0b2887a244432728489d266f83b61d4a2823f89e4630e89a60c99c011d4c75266f43b727499be29c89a630e9e463f8a28224c910221593260ed43270f792524fb41ff677834e27483262038aa237a81fe34e8866024872a9db886a94c8e1d203c9d266f8d4e204a34665589322e0432727499be26083262448b661d1886a1d4c9322158b810c9c98227499be34ea33e20389a61c58c8a355872a4408b0634ea33e2ac8d5a3668752) (ReplayFast.packedGroup 6 0x1248e4a8164493124848e85d449738e8496816511b2898a2e8b84e732988e71299ca6694a51172b5808e9638f79226c89a604511383fa1f212ba231443c02a072510b665809658e50eb4918e0649950073628a2e05240cf40180cd3e5dde69e94e031108f9624f892a43a8e026d14f974429b2624b9b2d0ebc3ae3e548df10188dd442ce0250f4bb335aa2cd0ccc3322ec935d2b4cef27bf482f2b49e35131c4c6889882e78944cb889a0fa12ba1ed131c8222099e2d130c4c28299dd2136a081130c4ca13084c678b44cb87d84ca78450fb6728dea6704bb743ea2364429ed5237cd3a942850e7798bb62374def63a84850ebc3ae37b9b7d2b4ddee3bc9d99295cad229545c725485c5442c8a688a510700486922f98bfa1fc90fb91b88aa2289ec943dcf8a1b3893e6e48de66e3492383f9de208c9f01151c9221b3893e24a9b85061ccaa0618bbd099c54623541872e18ca23218c7e3cd8c8e04b8d3a0999d028679d062f98bfa5b6a37a43190f616389968b8818543dcc86323812e2ff8c7e4028d3d117df0e117a0c93ffe5da3ff4ee33b8a5563ee49e32789ea943ce19a12ba175174e176832866285b4183323812e3218c7e8de8d4a14a9dd685c8042060842e1748a8e9a08aba34350ef08c9f0d43adb4a3819b991b3db6637f9b690a1dd2a1b382853d6d48603b96b90cfc3460cf89f13cdc406103846d2fccdfa3d649d72fc858d18dc4061ba426732a82662ef91023288c8618d8b8634e8c7e432840652389d62f98bfa352a37a3639d960c890da1638dfa4a18f360979c01436d00214a8bf2435c0320088145151e2e6151a2e13d6dbbe09a41872358abe061499733a9df1061c18626542673288bbe31f82661018ca2323812e18d8b86275879a1ea9d1a363875e0f983226ff904a8c28dfa6ef88d606a8f59245e69224550d391c83e52efd64237a9639275e6ae2e1463718d962510dd1023218c8e2b58c3610185fa1e687aa7468dce37283e214a9dd685c8032010818210b84360c4881617487ee9a0895a3438bbe2a341ab3f681a91ccc73227550cb32890c711b8c3609950c313f879a49587a912fc4be12384a682944bf80984be84050bb83f88a283e50a308d90977c0848e7bf50832c5850d41ad3fa37a93f1415d57e381959d40fd44e37a945540bd36a37a9361409e2267ca9c6a83e50231d08e06167500b10191ae8b750072b6a25538cd1ae0a148fb23e935637b8e31400c55e76b4ee32e0a4723ee44431108ee1238d18a2384ff780384a67f4453b758853a7344fdb091823a7b34fcf757853a0004b972e58b6a3024fc353b8c36775a7d93efcdaa78a82367664fbb13c8baa7fa4b832e085013e9d00a3cf848a179862e1bf86f685b831e1989dfa137a0c93d5c8aa86546931a48f553c4cf1261d8f1237f98791d9d72a4df4473369a37a95f84721d94f9f4fd8dfe4fc47eb0ba87e93e6e37a8fe413b27089c62eda565030c0c204e833e1ea4f970eb9b2d172d48237a94850f2c5ca38183c93d5db4237a9b39397cf563974df3513945237c94553d6cf5a133a0e670484a24ec41ab763824206a422f08b9d8e0899d993e4d38237f937d2efc97627c458f1638bbd3e2e736519422f08b823a7954f7b050814a28d90693ddddee14e9e31135c4d6128a1013cdcf363d6dde23d3c49e7844f371288f2b133a0e53c4ce0238198ad3c3d4d237a94d93c2ddee78d9de21698f023be8eda8b5a28d01ede367849de201e9e093bdd5c256e4ee78c68fe9110ce021104ee350d8dfe50c4ecb3b29e2e133a1f53b2c4d61349e113a8ddee78c8d327664e6f7849f1e87e847684e4e4b127a08138ee80212e848e7784e1f0979fe5375dc067ca4dab091822e7cb4d930959fd135fc2561ea454f809a0ca153a105355e19e34fcdb2869478385da1a28638dbe1e0999d33dcf0e1f34cb301f87cd001dbfa001a24531cc06a98a881d2dccb729304bdf58b9632246962929fc0ea29f4bb34f980f64e84a7f03b988903cd36203c9591079c1e658c4997401852922fca7e22f85322654b830219d152dfc52e1c84b6727685d50f0c18e95142f706c90560bb82f60f04b0778ea48d2a8d5021b98ca929ec1c209b44330a482a296680510d3c01e10c834d0edc7569e88ada0ed4a771db8269112c4361124a7377ea196209a19129bcb6a2644a5b079a489278ddfa0889f0d274cc1a273c0b626ccb8e11a8ee631c487b21e816696e84ed261c42e13c498393f8271244cc6617d81c2273490f03b80f253048ff2419c29220c1b222044471118ea1221c6228ba460722b860521ec2523f348572aa9215207c06a35f48132d09159203c0525a742c328a82c1201ca6a23f47ef3218c7e323812e2cb47eb1d1a3951f9c17a49e47cb27897f107ac16207a47bf2ad90951eed3d2392822e420478f770863e261478b63f84f1025ce020254763333a621025ce0602599e9164c7ba1ef859117ccd3a17c8cfe33a8d3a024a5a11cec1c209a459f))) (q (q (ReplayFast.packedGroup 6 0x6dc9a61da80b617985b239b8f023b68f3a118865a19881d68c1862a8578d621bf8db20c79f9903fe19e865a19229c8c71033c60203380d705b855e96e40cf18d803e180879a1ea809a05a8bee2f68c022248186025848a03f852e06d85a219c87b69d38ca20a089523cd9d06867a1221cf9f0e03583ba85a83e63208a2a2cb80ce32d8d3d1cfcc169e7a30e404a62d19cc52e18d879a1ea8ca211a82830a0a16a3238f5111ae19e865a1928488b4a2078c163da40ff00f87aa1e6809a3cd8bee30089a6997a5ba21e876a01281be0f9831611a80fe9d388c22638f5e33c8c2e1f2446b2fb8f5273d873d03fc0fe0a0cfbe3e740ff867a19686480fe7c3416b32a8636061809600f848a2fb8c029f4860271087aa1e6872a211821e0f882560f78ca22028e6e16c8f023be8eda3ce8eb28b58ea202d846a1188ae22bb865a19c816a10b82821ab86b2568959652a95ba14eca0a33142831968281075df16874847684c416b710809a3cd848a269a65e2e781d63f3853a1798852857816a1fb8e19214c0963588ce61bf896236c82a298c9f9905accba33c8abe05a484700f8602710809a300a7d218d8186025848a07481ca015852e0598846168484f73d8dd1211c7aa1e681be0f983162028daa0548f8a74693f64f586b24f6480b7228a721b347a340e9d8e3fa9ed91e0ce4a06a844118dc63632a476b3dd9df91cfcdd221fa37d168ddfa78c9dee1698f023be8efe3b6a2d63fe8ea2168816600381ca11a889298b463700f8bfe9d2460743ba195180c4ee00f44b727ba65512bc82a3d990bd109d3e2025936d09fe31a09f403f32a842600f8f362f48be612b84b634e9102352a37a7658321134c4d21e845f70239d290d1c3461ea44d31d684910d0d1de37f834112dc03e22644af061809660044931d78321109c03e9d143f318093b90d0cde662c42b784084d2839418b129849e87d4157124a05901fc42612984a278b403f32a818a00f807e0fc9bbe2da808e841821e061809612b858e7a38ca283f8c3622a81562fe83420ad87aa0f890d90d0c8d61ed911a18d42b76c89b3a44189266cd41577a3a10683f88aa371858e3fc852e2da82b62028c0a1f9a0fa2069f0201d8606055834112bc25e7f443f33dfa026097860d062c07e047e0ca3ca9de101fc4aa00f8186025849201f84a6127a1f6820a1fa3fc9bbe02383f216384ae2fe811e0b681460628ca1047dbbe3fca1fa0478db2880411f3cd81860258cee33fa60a17d9c1204744af7ada1fa371a1f220288aa23599c237f99c50fcc52e087855e094a13a7c78eee34c407f124821e867a05a85d84ae8668b6a3fc9bbe14b807e1ea82da096825e7c3858e7aa8dc6328a1960558c3622a83f22fe90d90fcc80a302a192206807618183438b081a501fe19e3cd8186025807e34f9bbe3fc8cee33f85f63879eaa3d5811f1a493065b6407f38782b500fc4b600f811e778808e72d9cae832a10683984d2840807e2fe8f7a35c834101fc4b600f811e778a0e683284d2840807e1e69cae72d8b6a02380c21ea8346328885221189f23738f510d1c14a0d18a4501fe10601f9f5e100834336ca10d01fcff214b8b6a84182b6157a0c23718c162028c0a83e90ba2068b4a01f411f00f8f2a832403f12d803e04784aa0fc84a6127808e1ea9d3a74fa1f66ef8bfa0528f7a085834235c80529829f82880896687b43f37409d0612a808e1eaa17612ba19a6ef8bfa0528f7a085834235c80529829c8d047c03e12d84aa04783f2129849e87d858e02380c22da8ff26ef852e0028186025879a1ea9eb687e9d3a1f99f1e08981be16b83e63c083468af8a46206884e181a1ed0fcdeaa43ca19e2da8ff26ef852e1798dc6865880a30288aa864881a2d286063d88e1239d901e3138af636ca1a6100862e7dba17685b86621cf411f00f84aa12d811e129849e87d808e03092862da8dfa14b855e002879a1eaa1fa74ea13a30581be0f983460d08b9a2919f82202881a87ba1f22d288a201fc07e33d8c4d047d0f28679286157a122305852e2da808e1ea8dc6865880a302a1922068b4a2288c4e404901a8b5a2be3b487ce7c3807e75a83427db403f12d8f36061809604784aa0fc876a129849e87d808e6ef8bfa052814228d803e02f9eb69099f1e08987411dac58e12a8f3643c9d02741808e2da8bfa0508f7a00f8d4234e904230d876a1e043f304784b612a8f360fc84a6127a1f60238dfa2fe814a0508a3600fa42629543f343c9d02741808e2fe8f7a34e8a55047c4aa04782b706180963718caa2028bb623592b1047c4b612a8dc63288caa2028b964a1881a14b855e047849e87ca13a87ea1ee3058b4a2289ffa31383f20d0901a7e0a2be32c411f32a9286157852e2068dfa0238f36867a196864a1222d288a23058c4e404901a8b5a2be3b487ce7c3807e0599d6a7db82b6047910223e4e4b77ea1967aa823e11044ab12a84a23d344ab77e84aa85d44b7392a0ca80984b68394e4b) (ReplayFast.packedGroup 6 0x9d185ae3bea2d607681ee0569bfa842849e87f41ef830849e84e41db7b69e9a3bc9e5501ec07a13f822d02dc4d6778407b0308906087a74a3d4a68e36e877a00080822dd840608b848a07b8162076857a35f8b1e3148b9e17885b23c08efa3b68fd601e8266842a1fe87580b61988461099cfea31d9f0223aa0fd08be74a3d4808210180022dd89060dd875e9a3811e0c840c300080829d28f5208b8ca602380622b58b7610184ea3fc89060308c568df8dd23688bd60d1422f08b808206a8f9d08bc002020888e08b84ea329422f00080821018f529d2888e1e6875e440848a15e8dba2dd84fe058822e314a165091c5b63c28f023b6824684283fa88f42473c18e6508ec5b23c08eda39885363a1411f12a811d088c22614d9f09075c342062c1d606282b5075d0f283241ab06a81d507bc48a36e8b7610184ea05881da3038c5626981ee14da0c285689ce77b41ef7b69e8e7a689d276341db088a0c9075ddfa7aa823e86540cb7aa87a27a3408303288ce032a74a160808261187a906dcca600087522418c560588732025931237f931902edb2e2469b45020c0ca06d80ba00080ca16080823148c5e3198ca624181d9020c0ca13c81d602e81ee03285821228c0297a879a1d78f9e45280828ea8545075c0ba00080ca36e858212284f612c890608b81660748c56075422f3e789223ef8223848a1a22749df907bc0ca233a749076ddca05841d744381638df884d02ec0ca06d8f51020c84a83fa0a2853a23a7cba22287c8b8e3069c0602e81621ec80822d68ed60768fd238585e617a8cae09e85de87340cb03281a69d181d69a384929d641d7032889906bcb6e9d840cb1608186032825e1839fc1032c002068890606185820218a0e06980c206b8bfa055a742052814228d803a03281c60a686e627c41af160818602181ae0599c7e7038a3e07241af0228f9e4288157055a0c9069e7de0688906295a74a43aa765022e196022a0fd068c4be832a5da86641871258e3a83240ab09580a9001c5a63c08efa3b0a2d6001415f868a1227c3a19623a81ed054d8861ea40fb99583e502ac0d20eea115003ceca866a1761369df9000c00e32880021638f7e8bf81a1000cca200380028bf90c5000c00e0578ca206990c63938d6e0878baa061809610287aa1e68caa09783e20f78d8e1a286861a08b6a4a18dfa01b9d1a400852e06b81c2002803603780fa0e08002075843e324a6422a08afa939840238c805202a834208884ce9568151088dc8a11a41d72c78c32075a0aa2af40037579d3a7089d0200084ce11d41d72e587fa9778645069ccaa432800e1388ca205787aa1e68d8e107875a1d5868a1a183e63d48f72100a3f105bcb660a69d01057c15e32a416b410a655057c00e328815e13890c5057cca2003815e068858d057c00e3288baa1028a5631f910201b924a068801e11ba70e2daa37a1fba4aa402a74903fcfbe1819df903eddfa3bb8ea1035e47240140cf91c90aa121405f0079fed00fc4429d99021003ccaa0038bfe00f400f033a1068328186025803e12280fe035858e3df9e8e154800e8408b36017a0e61f98d6a7c09bd63c08efe1428ffa2f28bc220681d698b405f033803e03584fe003e1068329e8e1548f7e72a9cb2061809612284ea778a0e608e85b63c08efe3908af2003a3c283f400f01781a6003836a0578ab636b80fa294831e3a7838d035c16a0339de203fa106832803e12284ee1ea80d60958ca27c08476400a0c1035c0fe00f879a1ea809a033a106832848a035a0c211d9f0205981ca0ee80ce8328f3600fa0fe1bb82463e2a4a685a40ff00f80fe05ba53a3df416f32a80fe02180ce841a0ca061809600f848a13a8bee300a0261538b4e269816e08781c238b87f2020a0f905bc0ce00f80fe13a846e05b8c020218f36072931e004a4a6380a0fd03fc03e13f80ce778a1068328186025803e12280fe3df9e8e08e85520178c0283989a616d842e3c08efe3908af207581a636c800e4aca10e03e88d64f1831e7d741d722488ae8b9a0f903fc03e0339de283284ee03fa0fe0918d9211040ff033a106832803e1229f0211da0c205b855e14640cf0338f7e00fa53a03389d600f80ce3dfa53a00f9bde03f8ca906cc1be4e2418308b89e103fc6360338f7e00f879a1ea8c0203fa16a09980ce03f86363df803e1ea879a85a8c0213aa2e606081aa3288c8e2ed8df1060cc023dfa2e613a9dfa7aaa1924cba19503fc03e18d80ce3df84ea03f818208b8f9d060cf363df8b6a13a858e1229d06740a19e77e9eaa7c380b60888f8a36e81828688c1226c40ff00f8c020338f7e13a848a8b980fe033803e3df84ea08b8c028b98bb64fa40ff77e9eaa7c380b608880fd033c03e06ca53a00f80ce06dcbfe13c41b300f9bde033c0ce05accaa00f84ea43240cf00f84fe05a8636061803e180809a1ea80ce08781c206c825632896d699789a63008bee0258f36122876a02d81b603fa74e3d487ee33c8d55)) (q (ReplayFast.packedGroup 6 0x1089ec9008c0220468111021e00e7bc9fe609f9fd101dc0020108c62295800a3258086077807605a80ca52381aa3c381d6700827653b81c5075c3de1448ab699ca48e0d98ea6791838e0a782a22c697e201441ab01f81aa0969c01032c16a000800a01080767718c6602188063188a563258c1e03281aa755807a1f981c730f858106ac1a201f808e11441a73fd9fe505ac0020028c960754077000800a325888e01d40cb71787aa143a16a0ee8cee98586ee2cb4087000804202184060028d6e3d486e615e8c663258d8a446889a43e911203288a61324087002800232580770688899010ca561de80020028c9630789a605a80422dd808e750844e12287aa01d8086087825a1478015028e19a86580a2208a191005c04a17980168329f0e866a12285d8b8a8a88d6a3b7845e3cf8b3a1bda1a618b85d1005c17a14da0c20059f09012deaa7a3804a7b44087000800a30780422dd8a5605a808e1139d421e687aa101808602f83ba081a16a1bb817e985819b0f58f51021c0020028c1e1478076269906a00882220444077295800200280422dd816a023844e3258eba01d81664304077000800a30780422dd8a5605a879a3ae87aa1018c9635b81be3d4904203e4043000800a32584f2000800a269808663c96de35b840e32581a205a8a563078342010948e14480763179042148a33e435407706889a631a81222db819e01d4043002800232581a20d089a602198f25b7840e05a8c1e755819a31780420cd419b06889a631a81222db819a01d40870218187000800a32584f1021c0020028c1e325816a068818631789a60d08086097902a38f40870219dca01081c5061cc6a13c8b6e143834105ac0020028c9613f816905ee15214d9ed105ac0020028c1e05a8b763258a5607681aa101807e975844e0d09d561e683c600b904209a82760ee828105ac0020028c9613d807e22641470f5a749050c1ee7aa40770688076978408b2898cea35e403f14ca149008c08a795400b002800289d80020028c2a00f851e158840e164816a000800a30a803e05e840e1478c62164a5ce14a802200ca37e3748da21d7856240aa68e05081a20c84143164a7662f5814209a826e0f88145050c14206181820fc417b002800205e85622dd803e30a840e89d833616480221138156329417b002800289d81a6000800a00f840e30a859205ac4f2055cb5e058413f9d98ca5044df0e08aa195022deaa08d9ecd01dc076152408300ca5bd01dde8e3a69e5500fc03e329404b0059e55010c04a05aa6d900fc00a00f8002876856230a902a01e804208b8f89010c5622d78bfe0c6403f00f877a020800a000804214b856e319a5ea01d848a2ff8c021f98112022821e01c85ae3c08ec23b6813e108a02682b9c067bf413f83e8dd688b407381681ee7c3a19201c8422395a6e9022cf8a022811b09082267cb408b07b90f6865407700f811a523800a103800230a89062d7808200f804214b856e319a5ea046808a2f48b2e410821e1de800a1f987aa1e6899604483de1ca805201d8f0e09e8511022c21e002834208f8077022a54222980761de87e605585ae3bf8af29ba9095046c0820008042319a5ea002856e14b803e1de87e6044811a755851206581236278dea625411b022a5422298156090903d044deaa7b69e8e08fa75e79540430009d4a002403f0048082000800a30a840e2f4829604f8a0e022803e010856e319a5ea1a4a542229823d010c0022838c2a1038b5e24190422f482962fe8bfe40a811a04881120cd804205e88fe09b88160cf411b435833500fcbfa0eb8b5e24190422ff8f7a021803e319869224d8932167874100fc90626983ca046803d08fdeaa7a3848e79f423b1b48b79020c1860208bfe226422f991826904fcbfe3db408313b808101ec07a04fa1963f69e2904fc23e0909df9020c1860d0407b7aa8fda763400b020807a002813e44088dd04fc406440a765047e656620813d002c00a32940a3122a19a85d9f6e3e98bc9002c08200080a2091800a01e40cb7aa9e8e1279eb5002dbbe1e687aa3fc800a13a808e2dd84062fe8bd231589060ab91ae1b986ea25689968fca64a3de80360f782ce1dd85ce19340a301e8082101822e0008082091807a6f7888e1de8266087948e08e852e02880ca01fa0ca848a1a277e85167aa40a3020824601e9bde0008266523888e2418406087823a1b982760f7828275d80a22f482ae14b877a04789963c3851201482a27d79f9e76a8ee67db42836f7879a1ca811e7808f0e144805209ee6f299c423b6f7888e1de8b76269844e028811e3c3823a3a34267000808201e9bde22381aa0479d55091c08201e8406295822f241a76623740b72ff887101fc07e02da0c907be192229a195076c4fe22340cb02d824603240b701f80b5056c53677b40c3026857a94f407b329808201e808e1018f520008b760308906087a74a1de84ea3fc9bbe223852e31582da8df8dd23688bd605180ae02f815e) (ReplayFast.packedGroup 6 0x1db8272363a47201083aa74683e9010c00200680160028baa1db8c9622384c2226401b00680160028042329404b0569d8d010cba229d401b005800a2ea8a75005c016002856a0058ca6010801635b800a10280021388b5e2ff8c0200680660ac8049019cbfe2d78c520588011012c9a60008e462d7800a2e8840a0048c6a0dda37a3748c264ea873202592b202e89322479b25006c00200284e201280422698016122821e1de902a391808622488c600f801a868a05a7c39dfa29c80662d688ea250401b16c80723c0806a209a2be39087ce006807d021c00a2ff8ba23af84869a38f5101fcb5a7bf407377b8532774403f827803e864404b005800a15a8269010c016002856a0008c56318801635b800a102826a15e85020588bfe3d4403382b8ad28104023290801e81e90320db974d007d54e37a9545005c0020028016007a74a0008c9600c850204a81320058fba0ea800a0078baa3078d6e10283d68a998ca33a804226988e200840430008c66071825e0b483ce08e9f3d00cc00200280160078baa3078d6e1028146010401f2b58c962ea840a17e879a7468dca7fa84862dd84de010801e00c80361fb826a10b838225688b9005c002325800a2ea8c1e35b840a806804a00483d68a981ae4109de6362a65601098ca32f8cea24281f627285022a18016045404b0008c960028baa122821e1de804a40aa172158826a14b8c6604c9fb201c85b63f08f027798ec20328112204a0a2827882222986cd012c00a0008c962ea8c1e35b840a012819a010404b0548581010c4de5c58269008c3ea38f40170b4828d002c0020028042323804a005807e0088c6231781cd008c0420028c8e005807e0758002325804a0478212285802206891023218c1e8dea37e765a7dd01fc00a0008c9600881a2010801640a804a323807e4e89812602892e8659f2e88ca0a2391a0fe0788b4209f8e0a3ff407f0618023010800a000801601291023218ad630784062dd809a15e87ee8de8c6a25688ca7f7401701280420028c8e01f8016160820e000800a005858232581a200884f2021401701f804a010800200291023238c9630784062dd87ee8df83762568016084a16a1d7808e4458119023c0020028042323804a10191022dd8376005807e307a37e32580fa084875e9d24017010800a10180022dd87ee2568c1e440a37e01f804a00880164458f9d005c0020028022010807e023804a109848a00884064408b760dd8c86325877a931809e269a1720058455027c42e06c4087010800a0128c8e4ed93ba0008c9685c852e319a66a06a407f000800a325807e01e804a05a93a1012c0420028002325804a021809e223825209781a29f792421e78321046c1a63c4409f000800a027811a32581a2012a7dd046c0860128042000800a4408c863258c1e1018b760238452918a749027c0862b98002002826e0128042325818a0274087012800a0008c9601fa7de021811a095804200280020128c9601f84d1046c0420028002325807e01282729f7809f0f79d1a0c84087000800a325807e01280424408c863238c1e09a827604684062dda37e8de83760ee943a11480863c491ae19da5fd021e4c60c8404b010800a3238002325804a021902a047825204c825e0278752087852e31981aa2f78096076409f000800a010808601291023218c1e10181465c540870028086027811b53b8581027c0860128042000800a4408c86307840605a8126046a74a00280023258b76319804210187ee25691020dd8c868de8c1e8df8ad690ea2a602289ca5ff869a027a5fd076d98e662999505ac002002811f32584fd021c0020028c9613c80420028c86000826a04c812604a804a4408c1e1018086046c14675040870028042321840600091022dda37a307a37e2cb804a122821e3238c9614b8c66158842e06aa74a90ea2a602289ca5ff869a97f839e2f78096047404b122800a0008c96012811a13d825e09480020028c96046902a1de80861d4411b3ae81d9012c0020028c9604680020028c9613c8002002826a0498132122877a0878c960128c1e0108c8605a843607a89a60059d4107ac52e3199fb206a81ea832a19a85d9f0e864a1222cf8bb107ad02616a88a63be86ce20881e906ae1967cba23271aa0fd05ac48a08791025239bde90ea2a613ca36e746811a0498a2644691ae5ff8052750a6c60b4852e31981aa05a85aa7d99ee63949f5d07ae102854a79e7cc41d70949c0d071c3ea09b41b34f793da06ca32e4f5407301c9ea906ac14217b85d267e416b2d483f60a9946d021c52e021411f0b4823a7b99f6e7d99f5e9988aea07a40fb13c8d8a995808e28ba4b901de23278a882a888404300280023258a5601080763d487aa13ca36e1e6850e10b8b1603e811a0f78d6e1b982ae1978cbe272869a1dd40fb0008c9613c9bde023879a8db87aa03e80be0ee8aa204740fb000879a8db87aa35b86e606f80f9046c7aa09684fd044e0a6108a225032de7e)))) (q (q (q (ReplayFast.packedGroup 6 0x282a50222c95963a280c256a401b01a80d22ac8892036945e42b90b25098a120db8c3a28e9e465168fe291e9d1e00640db06799ea24e9d463f89e463e39c662938aad034c06a1c5889207480d2035cdfe65f40d3312819e2ac889230e8d9a3a7907636d8d623579e6a033c7927b09ebe3258b5e3768da631a406b1c589a601a80ce4d88dfe4d940cf01a81920338d6655c95ba0db8a9e9389e463f8859a565878e9a285da56a892e6ed40cf5678dfe568406b01a8f9d02ecaba93a406b01a80ba37f80ce660820a24f99b1033ca9e064878e9a285da0a883867918fe291e892e67540cb323863234640171e38bea0058375030c09a21b9c3502ec06a37f9af64cd9332082892e24f9b8a7479b6901ad9c267a80ba65f819201a80521e399ae53c8e8a3a4a29e3a0990a1e9872a1d6875e405976902ed9ea0f987920648ab601a80521e399ae65f80ee38a8e923a58e8239a990a02e892a9229102328a68e3778c5e31492c28df40bb064824a07783aa65840b38cb9aa502bd4268cb941502ad7d60ca40a7185a68d020d4863eb883e0209675028cec63e8409f0d98b05026cd9a0db8fc9023ce2a7868171021ce821afa315020d4863d680ea955960501fc71e21da2e2244407b11c813901dc2e203b883d01cc3660b8802101ac2a20e18e923eaa3a5012cdf68e083aa0ef810639340430b9802100cda961af986d008ca068d982a262f40172c38b2a3418325004c2a22ad836e455a4220b980ee6a4400f1888695002e32e6ac400741c89fd000c00a00380d20008e4e01b8ca5000c00a003840a000802200184de010a27616081d6004931e929a5c9001c022002800e034840a000801600c804a89d8582845a4d6004931e3239d1e929a3822dc84862bf8b129738c6a02a852e12287320259fc27f69fe6804a00a2d68005012c032005800a00380d2012806a845404b005800e012800100cc016008800e002800201ca2761608166095801200c8ca62d781b500cc0d200c98fd01ce27635f858101ad61286b4017008800a0038002138801615e816696e8166034825632987aa63f801200ce7ca3238219005c0220058782005800a00384e200887aa1e6a16a3298c8e01e8f89005c00a1388ca60088072004800a10280022dd931e0dd8ad6087800e01a84e212280d230798fe9b28c8e1fb8dca9a0827637d821a256817e05d8a8e01d89a631a803222488b600580a605e83164969eca14da14901dc42e343897625f86fa0294073002800e13880221e68ca663f80671d68f51005e19a85d8d6a0054023002800e0348bfe00884de033807228b80660948b81019c002002800e00884de012e27616040232ff8ca60088bfe140800e00080c201940232ff85028a9800206b8022002840a01297163298cee2ea87ee23e98c901ce41a37b40670128bfe1408022003800a63f807a3e5a41a019911a1318075012cbfe0128ca501ac56265c404b2ff8502002800e03480ce8a9802263f82769068a265ff80a675c40232ff800a00380d21ea80ce1e683ba00883e500cc04a77e401777ea19a005a191008c00e1ea800a1e680aa0eea2a63338bfe14080d2033800206b877a356848a102821e00c80523298f968b897fe5f48c1e2ea98fe02c875a902a27675b89be008842e19080a22698c6a05e889201c40230b4802217b806a2248c66269817a01cc07214d9d8e12b9ec901cddee12ba14901acc1e31a81fe14b836216da3ea3c085ca8af82a676a9e5a7e59f927989f8d010c79a1f987aa02a858100cc50e2898cfe9029082121401705084ad003c0429d2800a00380321db8bae031806e17080160354043002800e00c876e2ea85c2005a68e3d4876e2eb80c601b80ce4014033003800a1398ca600ca74a00c800a00384e61378fba7468f5100cc002002800e13984de30780163eea4729558ee20208861003c0fe0058f9e003800a1028592005813e010400f002803236380160008c9603f8426746800d00cc01600c80fe3e740330008032164800a102806a9428c223689736329406b005804303f906900cc0020108016002806a00c80fe1108c967468502040857a017406b0028baa0008c1e01080161028c9635b83d65c58ee1010c0160608f9e01085920608016002840a000806a9428c223689736109a75a34ea6561d78e0d01ac1820059069010c182005804210940675108e0650b404306080163e7800a2ea80023078182005840a1e6a2a635b91ae41a9d1a06c403f06b8305003c00e755403303f8f89006d4465379451005c042329804235b8016002840a0008ba22d7924a3e68f522958016002924a3508bfa0008ba21db806e03680de02b8036010801a40a888e087877a523889a1e689da05b80321a085c635d89a65aa805298c92d61929c8e391803e64e882601c403314b856e05785ae3bea2d620b84ba00c404335b8002005801a223800a1028baa3258d8e1db847e13080420d08f123528c623178ebd010c00232580160028baa) (ReplayFast.packedGroup 6 0x8d289a6440904a1bc913a9889199004c02203080060858052222863a18f87162a48016440904a48f807a34ea33e9489bfe28d802e4d39dca1e489a6004a75900bc07a8d283e23cca3521ca89a60b7915e43f836e0e9872e49a402300180224409246412401700a802e41240133258541001c0060048016440804a036875a18980a5012c012005804a021950e4409e0e014923e481872a5cca6f258840870048016012871600189a6033808654940cf021801651b9102783805234ea33e5f480ce481a4261ca89c2524a4da54582ea1eb892624c951e3469519033d0b60c9876243340870059102783805234ea33e5f4832203392061ca80fe89295ce405961e58a80863aa40ff6dc82a203f40cf0c98cce6dc90fd012c71601e9e0e34e9d961d785fa2a2a75a323812e48184062859dca49083d220e89ca1508c9690e403363691cd004c00603380120129b5a4c49316561867682a8032333810e6d440db35486768f19c95012c0123548006033804a6b8a33e82a803259e956261697766b681126b4404b0048006033871e036958a43890de531811a909804a18e8d760fa9fc5036c01235480228cfa0aa440811a33396260369b72045a281046e0aa1a3411794d85d9036cfe279180da664411303d807100cc0320ef407f2548a2617540338e08e4e0ea401300c9ade00c9a9e561800661d86be0088d3a783a33e6d4807e50c80125a8407f61d9b2e03d9a9e1af82e66cb9b525a8807e0a891b66ce407b85c89e500cd5120088d3a0019e0e8cf96261c78a9a00c9ad269d985a92486ca24f9ad601f941d00cca9a0dba7de01e9a9a6a482a22b180f613e8e92791a42200c8faa3f8885616687c221d940d01eca9a0b986be455807a17640ff2168cce16e8a5d01ec6ca6ca4007001807a00580fe1d68d521438d8a1899d7103fc11201ec0fe00881168a9a36e90e8cee33e91021fb8079045c02203f800624091b1041c0da17640ff2ff80230339999001c00600880167838052044850e333863a03f8106466913a81e90e5041c016044810614341132ff8015043d79281e96a101ec07a942402300180ce6d680221438cce7839b526b795866dc96a1008c0060339b5a7839b5256193164c48bf6899872a00897929bc96a1008c0060339b5a6b78c066cb9e0e6d49a9e56180225a8400700180162ffa2a68db810733b8cfa1fb8ca503fcd3a36289ca765875e2a2a75a1e283d1001c0069d29e0e6b6956269d82e62ffa2a6333863a2a4967a14082a203997dd001c71e10ba74a7838d3a03f95822a68d9a2ffa2a68cf8fba3268cce55e8c463198db6001905503fde0e34ea2a63338cee33e80fe448880e2a68d9a1fb8bfe8cf8c9a5a58c463198db6001969903fc36e40c930a1fb88cd03ed68a55ba07a5e140231c7836e0a882e600884fa03e80e603b9b3a6d19432080873903ec36e36682a22538a1a0b9915690d8e8a3d09926199866e1c140db0db8ac5033cd5a03080ce03640df53b8589036cd5a0308dfe66540d789a858902ac0aa90d40d33158155033c0961cc40c31c589a6030963e030998203080161c599ea03385fa0f8970a3cc872a5d08d9a0db996693782ea0dc8ea680b8506791829253ca502943834a0639fd6671926a3178f15033c0ca03397424fd80ba65940cf9a38c6e32397424fd83a267540c332780160328dfe03040cb1d7a709030d73e0358dfe0e780161c58ad603091020f8970a03289520b18a2a043a3d67d68322111849a728851e49999621b087f626482f676440cb00580c23cc872a0f8970a0d98ace0e78ab6014894e2808cd265882ea34980ca0a4a3d6943832266b9c72413809a3ed992621b87fe96199d1032ccd23668ab675e8fa23ec8faa3d08e9e41b870a9878395030c01603083662ad99629378ea6791a4e24fc40c31c5875a62da7a2759a68e462862618785ce29887ee26380523349ca63178c96074980502ee57a1ef40170058b8501acdfe5a340171c589a60058d85006cdfe54a401701a8dfe660801a01a8dfe1c580161e9872a1d6875e03080525d08d9a4408ab6488992240d926e659818e0678ea60a4a6220dc99c68e28276333850602ea36a0d79fd649a8f1627089c616e8c523fc84de8dda6823fb40c39bc9741005cd9a006806a37f91022ad87920f7801601497420db9102284926e0dd80c26718a3a30e99d63a28c8e8a7a68e9379965005c36e2b0894e8d98e8a3a49e468a78fca3ea8fe2215a47a22580ce5e980ca0058735033e48e67188e603299d501ad97e67a80d23668c4a06788924408ab61c58c3a3a7907636d8cce3588d5e03687920338cda0dd8b0201a85262d78b76860a14214c8d29034d9ea65f836e8e8805267080d2036c7a61ca875a1d7973e36690166588ea61b183727919fe214d94f1034d1021e480c24998375030caba31787e2340833a64aa31101acb027b0a2161498a6d006c716269806a2ac819e00680d255c95ba4d992520db8d9a2b0893a312899a)) (q (ReplayFast.packedGroup 6 0x339741054cdfe047413337f9141028c05227e80ba028831604c888a333a6c22d54147799a28a27f413302880ba0db80522f180ce00380e1028c0ba028805204c8143219836e04fcbc61caa6f2541413302e80a2014813e04c836e37a8bc655386a2681413f0db8bc603841338d1805202880ba0db89fa2a78dea2f1800214f954e690807a5f387c60278cce69381de8a9850e2fc8911028c05203380ba04c8a3663a80a22b58d3a1ae888a4589bfe9a491028cf8c8e32580423458b2a4e2813b28d948e0f885fe01e812e73780de26040a304c80ce27e813a27e80ce2a78d9a37a939e5d797720aa8ce23cc89721ca80a104ec8f210683e2333a6c24e3413304c80ff219872a03391020db8bc6525916603f41330db80ce37a8bc65d7412f10085f60d2411f033975a52a95ca5db40cf00680cd046cdea687401b00683da09341172ffa36e016410737a9419038cdea50240bf64180bd016ca36038401b03380ba041875e2198092006805a7598dda1e1810a2848dfe32381166a29b02489892e411411765595ca24b9ab5042cdfe50995ca5054097269809600041070068a1201680ba37a80ee000807a041810a045811a0478052289812657292fa4bf80e261941270ff92d20389855047cfae338a6c26a3411b0a78a9e1b580ea0b297c68caa4123a0805206381966be9a8e3f98aba319907e166a33a915892e6b9410b37f8dea2848a9e6c7836e65592522f1885e24f892e6e580520d09b826e78c022888109045ca1203ca3460148ce29aca6c21ad4107016801a02e80ee37a8f8a50a836e5728bc650680f201440ef37a8a122a780da687940a4949a4e000807a319a33a69080ee4038fe2791a43653c81060a4818e2ae899e91587c220d9a59006d05202e875e219801903cc30a1d58ada2898d42906807f01f869d016c0ce17e805a033c06e000405b02e99f203c905228483de0168a9e37a80ce48995ca3a09b063f9a47a2a580022499afa01e9af231999068ce80bd033da8e6ae836e65580022f18926247807a0149aaa0339ab1044dfea043c5769ab40f302e801e03699f20f7805a04b8dea696800201e929e6879a062a780f20148a2663a808a6908b920388b1903cc2e64559b721af8cce8a98b19036cdfe92c405b03689ea0bf8059036c2020df8725022cbfa0228b45033c7da21d40c3363924a32640bf37a9b1d02ec006000409b2ad809902dcbe242040a70018655025c0062df408f0019d19022cd36022408734d899501ec0061c8406f0018719017c0068ac40570018055010c95e10e402f0f88b61008c75a07c40170019611003c3e223c87763cc400700b800600399ed004cc660708a65003c00e00b81f9003c08600b997e1c589a600b963a00b800e00493f208580522a980160089962023973d008c3da0bc807a262401300580063788f31003c00e00b9639003c02e4428ab600b80061c589a6010800e008805e004978650883661ef9d82786a41d004c02e2ad87162698042003802201783e600180128a9850e2fe814a33287760cc9dbd017d56e4d894a60239555008c02e1c589a6010800e54980226a1839a0178cce33f8652014405f508a2a614398622fe86be16580ea0529df5008c02e1c589a6010800e549801206fa2a61438bfa0528006658906a22683321d2859677f400f00b800682a80520038cca02d9525003c02e010a0aa014a3463508716269830a1d5a77600385ba189861e8a9850e052805e0a8806e6bb9862508890e008406f0a8894e2ad8d962b2836e6dca4362168cde3a28e9236f8f420268faa1c3885614188be3259fa676c889629f8945017e3460c287569dd86268a9814a1438d421a7871626980064d88f0e06480f21659d8a017806d010c02e0cb80a654980423338cfe00480fa014404300ba2a614383222fe80425e19a866bb82e205c86be90540431438bfa8a983221c5802e001804201489522899e0211189de0258cca7d6a0ea1af9961010c36e155979a5da80f601040a70cb802e82a805202980ba333801203e40bb029a0aa014a3460cb802e001a2a68f180ba1e4a77616e80be5e19aee044986102fc2a2332885902ec7a61ca80b79bc973d029c02e549401700588f100bcdea00b8006661402f00b80870018a5500bcc7a14b871e0018d220218dea00b800600583da0f89746590906a02e996901ec9a28b6807a02f82be02d408702180063b340970018775021c02e23c8006348407b995850e18f9c9900bc52e00b871d012c9266698f8691e402f0128dea001802e590836e348801201e80863a2a436940843267240878a79746937996901ed6420db8a9a82aa3460148ac63a49e463ea8fe2215a47a5d199b6209807100bcdea00b404b14b871e37a800600b832e34896424fe8012082850e24f8e7d00bc00654b40231659da1005c792106862626e40133338cfe6dc8051001c006025963a38180070018022030801200592f24bd9049005c0060088716030888a0048cce) (ReplayFast.packedGroup 6 0x1e480ce10aa33e17c8bfe00e802a10182d60c8401f01c800a2898012033801e45c9176913401f01c9e0e219872a0249d669428d3a2898952440a5323218ba6007950e1f7a6928cf840697c8031007e76e21a9a0e2479a11002c00a033801e004800a00b803e0278a9e0d98dea0259afa4bf92fa6a382ea022942a7199e461198fe24039af1022d2fa4bf807228998ea0228f326bc872a14e409f0338dea046978e55d81ba6a3403f001802e033867900bc072289803e00b82fa8d1a41a23c97e60f8808626e809b1e48001021ceea8ae80a20d5402f00f800a00b8072289a41a37a957668780d6619403f82a807100bc0ce007cdea5e3400b0db801237a8002001802e007800a00f9c664948e8a282a29e93783fe4b484666aa403f00b8dea0078002001803e027807228998ea01e8012002852e03380ae8cb81060ff92d20f885fe3cc8eae022872a0c884826aa893214e82de8d4835a25b98d900fc03e0078a1200b8dea01c8a268cba3b61b5812500fc00201e801e37a800600b801200280868ce8c56482a7be00f40870b880868cb86a665540876819a421d18539007c002001807228997e6021809a087801e8d188f20378792009a2ba26e401f026821e00b800200180e6007409b01c8a263508d8a2ee97e6333802e37a8012038a34623c83e2515809a51240e301c8a263508d8a2ee97e633380020018dea8d1a41a038809a690959a0359891026cd9a2a78ac228289322b78fde3f88fe679190663e094f236d88ae227883226a8099038cdea69395a604880d7284830d00bc0020018dea004807203397aa46a91a65d7802e5dc95ca52b80e24e79252282846603540e3033975e5dc95ca00394ad00bc07228980ce8d198ea5e88a0a24c9252655939e00b94ad02bd2a24a79a0626987460ba808a14e9a41027d55e8cb954d002c00a6934013004809e255401302780ae02e801201c80ce03880929428c6e0e88aba2b580929fb8d3a03fa5324b987dd038c072289809e02b836602e80120878aba2a7809637a811a319a33a0009af24038fe279189ae0e4957606382c291580866c180de41682ea6a3409f02b80ba366809e37f8f520249d66652845a659409f02b80ba004821e01c89520338a260008096319a33a03882c263a8086037809e2b5886634e888a9a487922e98f7a04b8b260c8409f37a8d9a027845a65a40e302e801202b807203380fe03880e7033821e0f98dea2a787a61caa6de54b40e302e8012087801f03b801d02bc0ce02b815a03380ae45d917202e807237a978e1f780fd02bc01203380ae0258dfe5d08dea01c8a2a2ae80ce2a78c668ce80d6403893e3f88fe67918f8253ca43606382929a8a45626787c203897b246387dd038ca0a200883620c80e62ee84b60d540d746191821f797a102bc0ba00480ce0258dea31980ae04c8d4e05440af01c80ce03fa33a5e894ae1d3975d004c0d602e801201c8aba0338dfe0388ad60249d669fb810a1f7866a02b9399042c0ce426908e427a32e42940e337a80ba0258c66035807200482c228a80ce3e280e24e7942a8cea32e021800204180df0be8d425f9a41a23c879226e83023ba9d0e0d540d702e809600483e202fc1c231988766688a7a951a30a037401300480ba02f8dfe03594064d98f8a3538109035cdea00480ba02f80963198072033a33a03f80d650a40ff62e809234e9d6694c804d035c0722898dea0d98a9e038936a8cb8a120b8829e0419212906833102fc09631980722ae81c221d99a22208e7291588da1f68c6e21b80d60d98dfe03f9a1a02f95727598a124f39a8903fcdfe2a780fe7599a5602c8a0a249a4f223b40ff37f8dea3bd9b9e0369b822499955035e6ae8c280d5004c0722ae80ce37a8dfe004939a42390924e7906278380fd004cdfe37a80722ae80ce2a78002001807a0708c6621d801266888d239c8dc691588da1f68a6a04e813e047978904fe6ae013832252b97725e88b925ec413b75981324698a2641797e5013c6ba3218d3a4188ad62ae80fe00e804e99d8312770881617140ff1ae8a2617ca5b29a040b302c9a3d028c0361824073014807202880ce2f18dfe1c440a301480720aa85e602889fa0338ce237aa7ea9b09c525e3892e0248d3a94c977d01cc07202e87d202e809f37a994d01cc0fe028805227e8a9e04e813e8a082a201c8232027413b04e80fe014801e54d8142316413f3f98e823f89e463f7a29e0d982a20b8a48e292838903fc0a20878052033813a525974e37f975a03f80ed04ec0a200180ce0878e0d028c052028813a02e813e0d98bc637f9a1904fc15e02e8052028813a0d9813e2f193fd04fc866440805204f8042222916225a413f0d9813d057c0ba01480a204e83660148bc6046413b03391724e4917637a978e02e974e02482aa3389d665fb97623ec8e369ff949e05680430248ad634e86ba28d888a6ffa6928cfa5323218c960108139056cdfe5e240a302e80a20148dfe0db8bc66524157))) (q (q (ReplayFast.packedGroup 6 0x342840699d83ee4a340331e9872a1d7803265180372ad811a9b781060a780aa5da40330429a1500ac0ca9ca802a00c803a011a32e4a38035011d2c200d403b4668037026837500cc09a022402b032805e006994665fa32e658401b5ef97865d5976a33586b234992020db8d9a8cd85be8e480523d282de28a8f228938351001c012006800610b802a2ff87aa62884f203188ce0408016434401b004803200a8bfe8a9801a0c287568d183b603ca776009e2ba5ff8026745401b004802a8a98cce2ffa36e02d801a00d913e5b496565a2966e01685be1d28d2e520a34e1ab8f2e3c786121059fe900dc02a004a2a69c08bfe8db801a37a837a29096765a4805a16f85ca00086ae388879201ca1bd00cc01a004802a2ff8032577937e5958036906a34691c8a265ac948201d805100dc0e65954033004802a2ff801a00ca41a91c8a260148dea4e195e659794860b8808100cc01a037402b397801b0048ad601f80320019c02717842e00a86e20f989164408f9204d803a5ac966e577968a5b383b200696c63a9a4a63238bce5af806249880520b18a2a029803600982ee8968056034898500eca9a37f95e25ada582006403300c875e3228b8500cc09201f8012440813e9a48bfe34ea2a602d83e68dba43a7faa53217ca7021ea911a156857615c821201480d603680320799ef67ba9efa1dc9e5100cd5d65748e2251a401b587a4de588401302b80fe01f803201180862b6803a00687560c283427178012618983a0148ce26dc408703f80460f9808600c80fe01f8341047ddf201440ff00c804603f811e0069811047c0320c840ff57f851237f96020c880ce1b8403b0f6801a534403302e80ae00e80460f9801a4fc997e0db952600c994500ec04603f803a021c0ba0008792021403b00e8f5103fc0ae00e80460f6800a1dd9c5e04e40eb1438b2217d849900ec0460f680ae01f803a033800100ec00a5cf800a017803a00080061e480929348dda3238a5a0849f067c4849e7c8403b02e803902bc0ae2ef40e7037968a577a32e59b40af0118b8602b80cf001879221940af01180ae1b883e502bcb862229bfe00a91025b6a7664128b1e32580a30a19bcd021ca360be89ba106a346021408f67b874a658405f03f997d011c046017808e1e99c021ca87561d68b1a3c38512002809f9db96f5023c05e011808e027800a1ea80061e9872a1d59526028a34605280ae03a9dba1b5994502bd3969db9401028c0960338f89027c08e01780461ea80061d98e5e1728a4203a86d68d1a781023e5a6017407f0238d4d017c046017807e02794d261495fe62c986219f80ba2c6409f002807e017884101fc05e26d8321017c046017809e01f966e555941270099fe6a1836e00c407f002807d027c05e027804602880e670095261af80ae03a9dba0528bfa7f185f614340af02b942103bd9ee1d2997d039c0a20178046520968a5b486be70087a659580ee06f95dd028c05e00280a270087a606f80e5017c05e658800a587405f011809e1e5875e34e811e70087aa8cf80921ae814a94c8d8e2c9821201787ba4fc411f02787961d7800a5889c02573a32e586409f011811e0278e5e0258f8a70080cf0db80cd047c9b60119c021e9872a04f800a00e812665f836e5cf811e549413f2c2803d019c3228d28511011c04623c8ece01987aa0028006011a34a04ed97e5cf99628cb9945037cdea037969104cca3604b850e3609bbe93d40673b380468d28d3a1ea8006024a50a31ba532573963a4db88f658c404701180661e9404704c804600287a606f973d04cc04639780ca1df95e1011c046049d63e00299e9011c0460029c029c99961048c6da86140470e79c02011411f0b89c6239e83a500ec03a517411b55b94a6555991a56e410b5e19b16654956d041daca05397bd01ac03e01a8046344967103bcd9e03b40ff65887465cf40ef34b87e9039cdea03740e302a9bad011cdfe00f402b011802a101840e77181ca3198585037d5e6597a32e59d40db51e96623eb9645035d37a4d693763c99371033e73a00c80b396a9a6902bd02e518940219f9411028cdea5a4409f0028e5d025db1a3799b15022d2f24bd837501fcdea59d4073588874a590403f577966e5a2965664696cd00ed4225009396646941100ccab6217401f0079ac900bcde65b3401f3799acd004cd4201f400b37f80120028155004c00a0078dfe00b803a004800a02e801e37f802e00f80320d987021d1a4de0ba8ea614e9e4602c9c6628c866900fda4a8cb9aad00cc01e002802e37f803200ee32e659403300780ba0028dfe00b801203692961c09a4a4a6954a1d182ea21a853a24780b27479a5500bc0ba0028d4e3d4401f255800b01c800a033801e00b910245787dd007c00a01c9e0e0248a2634e88660078d8a8b480961caa50a2b5802e440a5321f7a33e325803a101840e205858a171818e0b787d653c402f01c89520029e0e0249d6634e88662898002362a2d22e9a3e6) (ReplayFast.packedGroup 5 0x285fa01f8069008c00e00183e204aa4f6948a73292f8b322b591025c280921ea8dd2112834e221a7069a08d0e25f897a0ae85fe999a60670940139db867e5da400f008994600a802201f8036332800e00494d202795fd004c02200a807e332801200ca76e5cf4033008800e54940172ad95be0a78015004c01200aa34601f800e00894825a295de5b496b21b582e228680f6639402b0089946001832e0038022017802a58e400f0018f3206f8012001802200391024998041008c00a2ef800600485fa00883221ae8d8e03a8bba34ea33e323800a0118a9a00c9472593965203d804900cc00600486ba17e80220c88d8e03a8c9631f800a34e804600c805600e95ce02880ce01340571b586aa51d404f34ea33e00186ba323800a17e910200e946e5fa80527ff804e17c96ae44b404700180120f88a3604c98ea00288f211e806603a92762fe80060f880be002910201098da44b893244a403f02ca73e9ce9d269db40133d4804600f800617e802200499460178029004c00617e80220c8804600483e2396948e016805667a8cd6651405b030857e098405700ea27a04b90861264047002803f2c296ce00f807e3f1403f2c2803e00185fa397403b83da18a12384a2129a0967889bbe886403767c800500cccce338811d00acab65cfa6de549402755ba6de5e1401b595968a5208f2659b401756f90365f040130489a6a1aa9ac9001c01a00a801200c80060058d420c287561a5a5562ff80f2009a2a5001c032001801a00a8d4200483e6700800a2ff801d00cc01a00a8d42948801100ac0ba001800a006801200a80322ffa2a602d9fea333a7021058046015800215d87923268c6e6518ab600d9a866b39556366808e00e403703b803616f8f4686f86ae56f40571d78c89011c24e00a403b6dca3ae0148e8a289907a3108d8900ddb1a55b8d9634b829e1ab8dc23c6861900cc02a001800a00680128d2800202d8bfe0459fea4bd93564b1929215d921e3d1402b001800a00680122ff80b67fa802a0f987a60078d3a1dd402b2ff805e9a4a5220008d1e15d8c9a31b996200a9a165d59a6e366856500ac02a5e18f465f0402b0d9a47e8cb8eb66c6908a3658dc1007c50e3628cce27d8a2601480fa6dca6c2551401b02e8f52353800600a800a02c8096007801a8cba73e0f6a73a0a7867e038401b002809600780b21e9872a06f800a8cb801a00d402b0018012024800a112802a00c83e61d79d963768cc235187ee)) (q (ReplayFast.packedGroup 3 0x17c80520068aaa9db828a009403b01aa76e04297be5da8d9a0db86de0b9894900ac02200a40333ea906e36d8c469ab402b0029525008c00a00380060f88b3204a80220a4a4f692fa522396802a3799b8e6de97be5b387a600c9ba228aa5d21dd40330d98ab253e8fb23a783c20e5402b001800e0f8812a93da522008800a5b49bae6c697c20db991a6b3a5d228a80520f08a1d002c00a586800a003802a8a98cce00c803a8d1a41a289805237a96ba05184125b0403b00c800e001802a2ff80b600280de0f781121ea4033003802a2ff807e1ae8fba043800100ac00a3978006) (ReplayFast.packedGroup 2 0x3802200a801a00ba2a6333801636580129068a260148aa600c9c39004ce260078ab60048025007d5de5a2960e59b4017003802e2ff801a008800a5b480163898d42007402f006802a008800a00e803e00b403b5b497c26549bad006c02a008800a003910201f805e00e8bfe8a9a36e))))) (ReplayFast.packedGroup 1 0x201b807a02e800a651800e00183de17e87a600d8e19003c00a))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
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
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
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
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z956:=zu 18 0 [26,2,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1062:=zu 20 0 [28,4,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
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
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1367:=zu 26 0 [27,30,58] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1375:=zu 26 0 [24,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1947:=zu 37 0 [36,39,5] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2193:=zu 41 1 [43,45,57] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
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
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3160:=zu 61 0 [60,63,53] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3248:=zu 62 1 [60,58,54] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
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
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3548:=zb 23 3 (by decide)
  have Z3550:=zb 23 4 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3563:=zb 25 0 (by decide)
  have Z3564:=zb 25 1 (by decide)
  have Z3566:=zb 25 2 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3570:=zb 25 5 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3581:=zb 27 0 (by decide)
  have Z3583:=zb 27 2 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3593:=zb 28 2 (by decide)
  have Z3595:=zb 28 4 (by decide)
  have Z3596:=zb 28 5 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3637:=zb 33 3 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3671:=zb 37 0 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3688:=zb 38 5 (by decide)
  have Z3690:=zb 39 1 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3710:=zb 41 2 (by decide)
  have Z3713:=zb 41 4 (by decide)
  have Z3715:=zb 41 5 (by decide)
  have Z3716:=zb 42 0 (by decide)
  have Z3719:=zb 42 2 (by decide)
  have Z3721:=zb 42 3 (by decide)
  have Z3722:=zb 42 4 (by decide)
  have Z3724:=zb 42 5 (by decide)
  have Z3733:=zb 44 0 (by decide)
  have Z3735:=zb 44 1 (by decide)
  have Z3739:=zb 44 4 (by decide)
  have Z3741:=zb 44 5 (by decide)
  have Z3756:=m.conC 4 (by decide)
  have Z3758:=zb 47 0 (by decide)
  have Z3759:=zb 47 1 (by decide)
  have Z3760:=zb 47 2 (by decide)
  have Z3761:=zb 47 3 (by decide)
  have Z3763:=m.conC 10 (by decide)
  have Z3764:=zb 47 5 (by decide)
  have Z3765:=zb 48 0 (by decide)
  have Z3767:=zb 48 1 (by decide)
  have Z3793:=zb 51 0 (by decide)
  intro h16 h23 h30 h62 h64 h78 h87 h88 h92 h93 h104 h112 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s29425 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 51 1 (by decide)),(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),bk1.1.1.1.1.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [7,25,47] [] 0 0 (by decide)) u112 112),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [19,22,31] [] 0 0 (by decide)) u23 23) u87 87),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u120 Z2673 120),(zp false [5,51] [46] 0 1 (by decide)),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z164,(R (R (R (zp true [13,22] [32] 0 1 (by decide)) u23 23) u78 78) u87 87),(R (zp false [18,29,51] [] 0 0 (by decide)) u30 30),Z164⟩,⟨(R (R Z1041 u88 88) u92 92),(zp true [11,21,62] [] 0 0 (by decide)),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2041,(R (zp true [21,28,59] [] 0 0 (by decide)) u93 93),Z2041,Z2041⟩,⟨Z2992,(R (R (zp false [23,29] [40] 1 0 (by decide)) u30 30) u88 88),Z2992,Z2992⟩⟩,⟨⟨Z335,(zp true [21,26] [32] 0 1 (by decide)),(R (R (zp false [27,29,57] [] 0 0 (by decide)) u30 30) u92 92),Z335⟩,⟨Z1321,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z1321,Z1321⟩,⟨bk43.2.1.2.2.1.1,(zp true [25,26,59] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R u64 (R u62 Z3277 62) 64),(R (R (zp false [3,23,39] [] 0 0 (by decide)) u88 88) u104 104),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [31,35] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1477,(R (R (zp true [14,21,22] [] 0 0 (by decide)) u23 23) u87 87),Z1477,Z1477⟩,⟨bk113.1.1.1.2.2.1,(R (zp true [28,38,59] [] 0 0 (by decide)) u93 93),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3547,(R (zp false [6,18,29] [] 0 0 (by decide)) u30 30),Z3547,Z3547⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 57 2 (by decide)),(R (zp false [17,20,29] [] 0 0 (by decide)) u30 30),bk65.1.1.2.2.2.1⟩,⟨Z927,(R (zp true [7,35,47] [] 0 0 (by decide)) u112 112),Z927,Z927⟩,⟨Z1866,(zp true [19,25,62] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨Z2731,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),Z2731,Z2731⟩⟩,⟨⟨Z190,(R (zp true [13,59] [16] 1 0 (by decide)) u78 78),(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),Z190⟩,⟨Z1102,(zp true [11,25,41] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨(R Z2072 u56 56),(R (R (zp true [22,25,41] [] 0 0 (by decide)) u23 23) u87 87),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z369,(R (R (R (zp true [22,28] [32] 0 1 (by decide)) u23 23) u87 87) u93 93),(R (zp false [29,53,57] [] 0 0 (by decide)) u30 30),Z369⟩,⟨Z1353,(R (R (R (zp true [13,22,62] [] 0 0 (by decide)) u23 23) u78 78) u87 87),Z1353,Z1353⟩,⟨bk45.2.1.1.1.1,(zp true [25,35,62] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3353,(R (zp false [3,39,51] [] 0 0 (by decide)) u104 104),Z3353,Z3353⟩⟩,⟨⟨Z602,(zp true [41,59] [16] 1 0 (by decide)),Z602,Z602⟩,⟨Z1582,(R (R (zp true [14,22,59] [] 0 0 (by decide)) u23 23) u87 87),Z1582,Z1582⟩,⟨bk49.1.2.1.2.1,(zp true [31,37,62] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3589,(zp false [9,17,20] [] 0 0 (by decide)),Z3589,Z3589⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 62 1 (by decide)),(R (R (zp false [17,27,29] [] 0 0 (by decide)) u30 30) u92 92),bk1.1.2.1.1.2.1⟩,⟨Z986,(R (R (zp true [11,13,47] [] 0 0 (by decide)) u78 78) u112 112),Z986,Z986⟩,⟨bk109.1.1.2.1.2,(zp true [19,35,37] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u120 Z2816 120),(R (zp false [17,29] [40] 1 0 (by decide)) u30 30),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [14,35] [16] 1 0 (by decide)),(R (R (zp false [23,27,51] [] 0 0 (by decide)) u88 88) u92 92),bk65.2.1.2.2.2.2⟩,⟨(R Z1142 u88 88),(zp true [11,31,41] [] 0 0 (by decide)),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2201,(R (R (R (zp true [22,28,59] [] 0 0 (by decide)) u23 23) u87 87) u93 93),Z2201,Z2201⟩,⟨(R (R Z3101 u92 92) u128 128),(zp false [53,57] [46] 0 1 (by decide)),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [25,31] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1397,(R (R (zp true [13,28,38] [] 0 0 (by decide)) u78 78) u93 93),Z1397,Z1397⟩,⟨bk109.1.2.1.2.1,(R (zp true [26,28,38] [] 0 0 (by decide)) u93 93),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3434,(zp false [5,17,30] [] 0 0 (by decide)),Z3434,Z3434⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u64 Z1632 64),(R (zp true [14,28,41] [] 0 0 (by decide)) u93 93),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk113.1.2.1.2.1,(zp true [35,59,62] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3654,(R (R (zp false [9,27,29] [] 0 0 (by decide)) u30 30) u92 92),Z3654,Z3654⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (R (zp true [11,22] [16] 1 0 (by decide)) u23 23) u87 87),(R (zp false [18,20,29] [] 0 0 (by decide)) u30 30),bk65.2.1.1.2.2.2⟩,⟨Z1003,(R (zp true [11,19,28] [] 0 0 (by decide)) u93 93),Z1003,Z1003⟩,⟨Z1987,(R (R (R (zp true [21,22,28] [] 0 0 (by decide)) u23 23) u87 87) u93 93),Z1987,Z1987⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z289,(zp true [19,25] [32] 0 1 (by decide)),(R (R (zp false [24,27,39] [] 0 0 (by decide)) u92 92) u104 104),Z289⟩,⟨Z1276,(zp true [11,59,62] [] 0 0 (by decide)),Z1276,Z1276⟩,⟨bk107.1.2.2.2.1.2,(R (R (R (zp true [22,37,47] [] 0 0 (by decide)) u23 23) u87 87) u112 112),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3237,(R (R (zp false [3,15,39] [] 0 0 (by decide)) u16 16) u104 104),Z3237,Z3237⟩⟩,⟨⟨Z500,(R (zp true [26,47] [16] 1 0 (by decide)) u112 112),Z500,Z500⟩,⟨Z1422,(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),Z1422,Z1422⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp true [26,41,59] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3491,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),Z3491,Z3491⟩⟩,⟨⟨Z772,(zp true [7,19,62] [] 0 0 (by decide)),Z772,Z772⟩,⟨Z1731,(R (zp true [14,47,62] [] 0 0 (by decide)) u112 112),Z1731,Z1731⟩,⟨(R Z2650 u56 56),(zp false [3,17] [46] 0 1 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3722,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u30 30),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 53 0 (by decide)),(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u30 30),bk1.1.1.2.1.2.2⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [7,26,47] [] 0 0 (by decide)) u112 112),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨bk107.1.1.2.2.2.1,(R (R (R (zp true [19,22,47] [] 0 0 (by decide)) u23 23) u87 87) u112 112),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.2.2.1.1.2.2,(zp false [6,17] [46] 0 1 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z172,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),(zp false [18,30,54] [] 0 0 (by decide)),Z172⟩,⟨(R Z1064 u23 23),(R (R (zp true [11,22,31] [] 0 0 (by decide)) u23 23) u87 87),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R Z2047 u104 104),(zp true [21,37,59] [] 0 0 (by decide)),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2996,(R (zp false [23,33] [46] 0 1 (by decide)) u88 88),Z2996,Z2996⟩⟩,⟨⟨(R Z350 u87 87),(zp true [21,37] [32] 0 1 (by decide)),(R (R (zp false [27,39,54] [] 0 0 (by decide)) u92 92) u104 104),(R Z350 u87 87)⟩,⟨(R Z1329 u30 30),(R (R (zp true [13,21,28] [] 0 0 (by decide)) u78 78) u93 93),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨bk43.2.1.2.2.1.2,(R (zp true [25,28,38] [] 0 0 (by decide)) u93 93),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3318,(R (R (zp false [3,27,29] [] 0 0 (by decide)) u30 30) u92 92),Z3318,Z3318⟩⟩,⟨⟨Z559,(R (zp true [31,47] [16] 1 0 (by decide)) u112 112),Z559,Z559⟩,⟨Z1492,(zp true [14,21,35] [] 0 0 (by decide)),Z1492,Z1492⟩,⟨bk113.1.1.2.1.2.2,(R (zp true [28,41,62] [] 0 0 (by decide)) u93 93),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3555,(R (zp false [6,23,30] [] 0 0 (by decide)) u88 88),Z3555,Z3555⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 59 1 (by decide)),(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),bk65.1.2.1.1.1⟩,⟨Z933,(zp true [7,37,59] [] 0 0 (by decide)),Z933,Z933⟩,⟨Z1883,(R (zp true [19,26,47] [] 0 0 (by decide)) u112 112),Z1883,Z1883⟩,⟨(R u120 Z2763 120),(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z194,(zp true [14,19] [32] 0 1 (by decide)),(R (zp false [20,29,51] [] 0 0 (by decide)) u30 30),Z194⟩,⟨Z1111,(zp true [11,26,41] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (R (R (zp true [22,26,28] [] 0 0 (by decide)) u23 23) u87 87) u93 93),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [29,33] [46] 0 1 (by decide)) u30 30),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z380,(R (R (zp true [22,35] [32] 0 1 (by decide)) u23 23) u87 87),Z380,Z380⟩,⟨(R Z1357 u92 92),(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2312 45),(zp true [25,38,41] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3373,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),Z3373,Z3373⟩⟩,⟨⟨(R Z614 u92 92),(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1591,(zp true [14,25,41] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk49.1.2.2.2.2.2,(R (zp true [31,41,47] [] 0 0 (by decide)) u112 112),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3596,(R (zp false [9,17,29] [] 0 0 (by decide)) u30 30),Z3596,Z3596⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zp true [7,14] [32] 0 1 (by decide)),(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),bk65.1.2.1.2.1.1⟩,⟨Z991,(R (R (zp true [11,14,22] [] 0 0 (by decide)) u23 23) u87 87),Z991,Z991⟩,⟨Z1943,(zp true [19,35,62] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨(R Z2839 u87 87),(zp false [17,51] [46] 0 1 (by decide)),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z261,(zp true [14,41] [16] 1 0 (by decide)),(R (R (zp false [23,29,33] [] 0 0 (by decide)) u30 30) u88 88),Z261⟩,⟨(R Z1147 u88 88),(R (zp true [11,35,47] [] 0 0 (by decide)) u112 112),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2205,(R (R (zp true [22,31,41] [] 0 0 (by decide)) u23 23) u87 87),Z2205,Z2205⟩,⟨Z3105,(R (zp false [3,5,39] [] 0 0 (by decide)) u104 104),Z3105,Z3105⟩⟩,⟨⟨Z459,(R (zp true [25,47] [32] 0 1 (by decide)) u112 112),Z459,Z459⟩,⟨(R Z1408 u92 92),(R (R (zp true [13,28,62] [] 0 0 (by decide)) u78 78) u93 93),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk45.2.2.1.1.2.1,(zp true [26,31,35] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3454,(R (zp false [5,20,23] [] 0 0 (by decide)) u88 88),Z3454,Z3454⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (zp true [7,14,28] [] 0 0 (by decide)) u93 93),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1654,(R (zp true [14,31,47] [] 0 0 (by decide)) u112 112),Z1654,Z1654⟩,⟨bk49.2.1.1.2.2.1,(R (zp true [37,47,62] [] 0 0 (by decide)) u112 112),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩,⟨Z3680,(R (R (zp false [9,29,39] [] 0 0 (by decide)) u30 30) u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [11,26] [32] 0 1 (by decide)),(R (R (zp false [18,23,39] [] 0 0 (by decide)) u88 88) u104 104),bk65.2.1.1.2.1.2⟩,⟨Z1007,(R (zp true [11,19,47] [] 0 0 (by decide)) u112 112),Z1007,Z1007⟩,⟨(R Z1991 u104 104),(R (R (zp true [21,22,59] [] 0 0 (by decide)) u23 23) u87 87),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u62 Z2958 62),(R (zp false [20,29] [46] 0 1 (by decide)) u30 30),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R Z297 u78 78),(R (zp true [19,28] [32] 0 1 (by decide)) u93 93),(R (zp false [24,29,53] [] 0 0 (by decide)) u30 30),(R Z297 u78 78)⟩,⟨(R Z1301 u93 93),(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨bk107.1.2.2.1.2.2,(R (R (R (zp true [22,38,47] [] 0 0 (by decide)) u23 23) u87 87) u112 112),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R Z3258 u128 128),(R (zp false [3,17,29] [] 0 0 (by decide)) u30 30),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z508 u78 78),(zp true [26,62] [16] 1 0 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1426,(R (R (zp true [13,47,62] [] 0 0 (by decide)) u78 78) u112 112),Z1426,Z1426⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp true [28,31,35] [] 0 0 (by decide)) u93 93),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3498,(R (zp false [5,29,51] [] 0 0 (by decide)) u30 30),Z3498,Z3498⟩⟩,⟨⟨Z776,(zp true [7,21,62] [] 0 0 (by decide)),Z776,Z776⟩,⟨Z1755,(R (zp true [19,21,28] [] 0 0 (by decide)) u93 93),Z1755,Z1755⟩,⟨(R u120 Z2659 120),(R (zp false [3,29] [46] 0 1 (by decide)) u30 30),(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3739,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u30 30),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 53 5 (by decide)),(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk65.1.1.1.2.1⟩,⟨Z906,(R (R (zp true [7,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z906,Z906⟩,⟨Z1849,(R (zp true [19,25,28] [] 0 0 (by decide)) u93 93),Z1849,Z1849⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [6,29] [40] 1 0 (by decide)) u30 30),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z178,(R (zp true [13,31] [16] 1 0 (by decide)) u78 78),(R (R (zp false [20,23,29] [] 0 0 (by decide)) u30 30) u88 88),Z178⟩,⟨(R Z1091 u87 87),(R (R (zp true [11,22,41] [] 0 0 (by decide)) u23 23) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2053,(R (zp true [21,47,59] [] 0 0 (by decide)) u112 112),Z2053,Z2053⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [23,54] [46] 0 1 (by decide)) u88 88),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z354,(zp true [21,59] [16] 1 0 (by decide)),(R (R (zp false [29,33,39] [] 0 0 (by decide)) u30 30) u104 104),Z354⟩,⟨Z1339,(R (R (R (R (zp true [13,22,28] [] 0 0 (by decide)) u23 23) u78 78) u87 87) u93 93),Z1339,Z1339⟩,⟨bk107.2.1.2.1.2.1,(zp true [25,31,35] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3322,(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),Z3322,Z3322⟩⟩,⟨⟨(R Z586 u16 16),(zp true [31,62] [32] 0 1 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R (R Z1570 u78 78) u93 93) u126 126),(R (zp true [14,21,47] [] 0 0 (by decide)) u112 112),(R (R (R Z1570 u78 78) u93 93) u126 126),(R (R (R Z1570 u78 78) u93 93) u126 126)⟩,⟨bk113.1.1.2.2.2.2,(zp true [31,35,37] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3566,(R (zp false [6,27,30] [] 0 0 (by decide)) u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(m.conC 1 (by decide)),(R (R (zp false [17,23,39] [] 0 0 (by decide)) u88 88) u104 104),bk1.1.2.1.2.2.1⟩,⟨(R Z957 u23 23),(R (zp true [7,47,62] [] 0 0 (by decide)) u112 112),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1887,(R (R (zp true [19,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1887,Z1887⟩,⟨(R u120 Z2773 120),(R (zp false [15,33] [46] 0 1 (by decide)) u16 16),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (R (zp true [14,22] [32] 0 1 (by decide)) u23 23) u87 87),(zp false [20,30,53] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨Z1128,(R (zp true [11,28,31] [] 0 0 (by decide)) u93 93),Z1128,Z1128⟩,⟨Z2155,(R (R (R (zp true [22,26,47] [] 0 0 (by decide)) u23 23) u87 87) u112 112),Z2155,Z2155⟩,⟨(R u64 Z3065 64),(R (zp false [29,53] [46] 0 1 (by decide)) u30 30),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z400 u88 88),(R (R (zp true [22,41] [32] 0 1 (by decide)) u23 23) u87 87),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1362,(R (R (zp true [13,26,28] [] 0 0 (by decide)) u78 78) u93 93),Z1362,Z1362⟩,⟨bk109.2.1.1.1.1,(zp true [25,41,59] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3388,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z3388,Z3388⟩⟩,⟨⟨Z618,(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),Z618,Z618⟩,⟨Z1617,(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),Z1617,Z1617⟩,⟨bk113.1.2.2.1.2.1,(zp true [31,59,62] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3632,(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zp true [7,26] [32] 0 1 (by decide)),(R (R (zp false [17,29,39] [] 0 0 (by decide)) u30 30) u104 104),bk65.1.2.2.1.2.2⟩,⟨Z995,(zp true [11,14,41] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1955,(zp true [19,38,62] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z268,(zp true [14,59] [16] 1 0 (by decide)),(R (R (zp false [23,29,54] [] 0 0 (by decide)) u30 30) u88 88),Z268⟩,⟨(R Z1222 u23 23),(zp true [11,37,59] [] 0 0 (by decide)),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨bk43.2.1.1.1.1,(R (R (zp true [22,35,37] [] 0 0 (by decide)) u23 23) u87 87),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [3,9,23] [] 0 0 (by decide)) u88 88),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z472,(zp true [25,62] [32] 0 1 (by decide)),Z472,Z472⟩,⟨Z1412,(R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u112 112),Z1412,Z1412⟩,⟨bk45.2.1.2.2.1,(zp true [26,35,41] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3460,(zp false [5,20,53] [] 0 0 (by decide)),Z3460,Z3460⟩⟩,⟨⟨(R Z746 u16 16),(R (R (zp true [7,19,22] [] 0 0 (by decide)) u23 23) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1675 u88 88) u128 128),(zp true [14,35,62] [] 0 0 (by decide)),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨bk113.2.1.2.1.1,(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3707,(R (zp false [9,29,57] [] 0 0 (by decide)) u30 30),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z139,(zp true [11,31] [32] 0 1 (by decide)),(R (zp false [18,24,39] [] 0 0 (by decide)) u104 104),Z139⟩,⟨Z1019,(zp true [11,21,25] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨(R Z1995 u104 104),(zp true [21,25,38] [] 0 0 (by decide)),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R u62 Z2965 62),(R (zp false [20,39] [40] 1 0 (by decide)) u104 104),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z307,(R (zp true [19,47] [16] 1 0 (by decide)) u112 112),(zp false [24,30,54] [] 0 0 (by decide)),Z307⟩,⟨(R Z1306 u93 93),(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨bk107.2.1.1.1.2.1,(R (R (zp true [22,41,59] [] 0 0 (by decide)) u23 23) u87 87),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3263,(R (zp false [3,18,29] [] 0 0 (by decide)) u30 30),Z3263,Z3263⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [28,35] [16] 1 0 (by decide)) u93 93),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1430,(zp true [14,19,25] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk49.1.1.1.1.2.2,(R (zp true [28,31,59] [] 0 0 (by decide)) u93 93),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3505,(zp false [5,51,57] [] 0 0 (by decide)),Z3505,Z3505⟩⟩,⟨⟨Z820,(R (R (zp true [7,22,31] [] 0 0 (by decide)) u23 23) u87 87),Z820,Z820⟩,⟨Z1774,(zp true [19,21,38] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨Z2663,(zp false [5,9] [46] 0 1 (by decide)),Z2663,Z2663⟩,⟨Z3759,(R (R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u88 88) u92 92),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 54 5 (by decide)),(zp false [17,18,51] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z921,(R (zp true [7,31,47] [] 0 0 (by decide)) u112 112),Z921,Z921⟩,⟨Z1858,(zp true [19,25,38] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨bk113.2.2.1.2.2.2,(zp false [9,20] [46] 0 1 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z186,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(R (zp false [20,24,29] [] 0 0 (by decide)) u30 30),Z186⟩,⟨Z1096,(zp true [11,25,26] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z2060,(R (R (R (zp true [22,25,28] [] 0 0 (by decide)) u23 23) u87 87) u93 93),Z2060,Z2060⟩,⟨bk43.2.2.1.2.2.1,(zp false [24,30] [46] 0 1 (by decide)),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨Z360,(R (R (zp true [22,25] [32] 0 1 (by decide)) u23 23) u87 87),(R (R (zp false [29,39,51] [] 0 0 (by decide)) u30 30) u104 104),Z360⟩,⟨Z1343,(R (R (R (zp true [13,22,38] [] 0 0 (by decide)) u23 23) u78 78) u87 87),Z1343,Z1343⟩,⟨bk107.2.1.1.2.2.1,(zp true [25,31,59] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3328,(R (zp false [3,29,53] [] 0 0 (by decide)) u30 30),Z3328,Z3328⟩⟩,⟨⟨(R Z590 u16 16),(zp true [37,59] [16] 1 0 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1575,(R (R (R (zp true [14,22,28] [] 0 0 (by decide)) u23 23) u87 87) u93 93),Z1575,Z1575⟩,⟨Z2522,(zp true [31,35,62] [] 0 0 (by decide)),Z2522,Z2522⟩,⟨Z3578,(R (zp false [6,29,51] [] 0 0 (by decide)) u30 30),Z3578,Z3578⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 61 4 (by decide)),(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),bk1.1.2.1.2.2.2⟩,⟨Z971,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),Z971,Z971⟩,⟨bk45.1.1.2.2.1,(zp true [19,31,41] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R (R Z2809 u23 23) u56 56),(zp false [17,20] [46] 0 1 (by decide)),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (zp true [14,28] [16] 1 0 (by decide)) u93 93),(R (zp false [23,24,53] [] 0 0 (by decide)) u88 88),bk65.2.2.1.2.1.1⟩,⟨Z1138,(R (zp true [11,28,59] [] 0 0 (by decide)) u93 93),Z1138,Z1138⟩,⟨Z2178,(R (R (R (zp true [22,28,35] [] 0 0 (by decide)) u23 23) u87 87) u93 93),Z2178,Z2178⟩,⟨Z3080,(zp false [33,53] [46] 0 1 (by decide)),Z3080,Z3080⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R (zp true [22,59] [32] 0 1 (by decide)) u23 23) u87 87),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1368,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1368,Z1368⟩,⟨bk109.2.1.1.1.2,(zp true [25,59,62] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3412,(zp false [5,17,20] [] 0 0 (by decide)),Z3412,Z3412⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R (R Z1622 u87 87) u93 93),(zp true [14,26,62] [] 0 0 (by decide)),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨bk113.1.2.2.2.1,(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3639,(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [7,59] [32] 0 1 (by decide)),(R (zp false [17,29,57] [] 0 0 (by decide)) u30 30),bk1.2.1.2.1.2.2⟩,⟨Z999,(zp true [11,19,21] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1967,(R (zp true [19,47,62] [] 0 0 (by decide)) u112 112),Z1967,Z1967⟩,⟨bk49.2.2.2.1.1,(R (zp false [18,29] [46] 0 0 (by decide)) u30 30),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z277,(zp true [19,21] [32] 0 1 (by decide)),(R (zp false [23,51,57] [] 0 0 (by decide)) u88 88),Z277⟩,⟨(R (R Z1226 u23 23) u56 56),(zp true [11,41,59] [] 0 0 (by decide)),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨bk43.2.1.1.2.1.2,(R (R (zp true [22,35,59] [] 0 0 (by decide)) u23 23) u87 87),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u64 (R u62 Z3169 62) 64),(zp false [3,9,54] [] 0 0 (by decide)),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨Z484,(zp true [26,35] [32] 0 1 (by decide)),Z484,Z484⟩,⟨Z1417,(R (R (zp true [13,35,47] [] 0 0 (by decide)) u78 78) u112 112),Z1417,Z1417⟩,⟨bk45.2.1.2.1.1,(zp true [26,37,62] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3465,(R (zp false [5,23,53] [] 0 0 (by decide)) u88 88),Z3465,Z3465⟩⟩,⟨⟨Z750,(zp true [7,19,37] [] 0 0 (by decide)),Z750,Z750⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [14,38,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.1.1.2.1,(zp false [20] [40,46] 1 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3715,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z160,(zp true [11,62] [32] 0 1 (by decide)),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z160⟩,⟨(R (R Z1037 u88 88) u92 92),(zp true [11,21,38] [] 0 0 (by decide)),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2018,(R (zp true [21,26,47] [] 0 0 (by decide)) u112 112),Z2018,Z2018⟩,⟨Z2982,(zp false [20,57] [40] 1 0 (by decide)),Z2982,Z2982⟩⟩,⟨⟨Z328,(R (R (zp true [21,22] [16] 1 0 (by decide)) u23 23) u87 87),(R (R (R (zp false [27,29,39] [] 0 0 (by decide)) u30 30) u92 92) u104 104),Z328⟩,⟨Z1311,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),Z1311,Z1311⟩,⟨(R u107 Z2241 107),(R (R (zp true [22,59,62] [] 0 0 (by decide)) u23 23) u87 87),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 Z3270 64),(R (zp false [3,20,39] [] 0 0 (by decide)) u104 104),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [28,47] [16] 1 0 (by decide)) u93 93) u112 112),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1434,(zp true [14,19,41] [] 0 0 (by decide)),Z1434,Z1434⟩,⟨bk49.1.1.2.1.1,(R (zp true [28,35,62] [] 0 0 (by decide)) u93 93),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩,⟨Z3521,(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u30 30),Z3521,Z3521⟩⟩,⟨⟨(R (R Z829 u78 78) u112 112),(R (R (R (zp true [7,22,47] [] 0 0 (by decide)) u23 23) u87 87) u112 112),(R (R Z829 u78 78) u112 112),(R (R Z829 u78 78) u112 112)⟩,⟨Z1780,(zp true [19,21,62] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨Z2668,(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),Z2668,Z2668⟩,⟨Z3764,(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 51 2 (by decide)),(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u30 30),bk1.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [7,25,59] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [19,22,35] [] 0 0 (by decide)) u23 23) u87 87),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2674,(zp false [5,53] [46] 0 1 (by decide)),Z2674,Z2674⟩⟩,⟨⟨Z165,(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),(R (zp false [18,29,53] [] 0 0 (by decide)) u30 30),Z165⟩,⟨Z1042,(R (R (zp true [11,22,25] [] 0 0 (by decide)) u23 23) u87 87),Z1042,Z1042⟩,⟨(R Z2043 u104 104),(R (zp true [21,28,62] [] 0 0 (by decide)) u93 93),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R Z2993 u126 126),(R (R (zp false [23,29] [46] 0 1 (by decide)) u30 30) u88 88),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R Z347 u87 87),(R (zp true [21,28] [16] 1 0 (by decide)) u93 93),(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),(R Z347 u87 87)⟩,⟨Z1322,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z1322,Z1322⟩,⟨bk43.2.1.2.1.1,(zp true [25,26,62] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R u64 (R u62 Z3280 62) 64),(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [31,37] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R Z1489 u30 30),(zp true [14,21,25] [] 0 0 (by decide)),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨bk113.1.1.1.2.2.2,(R (zp true [28,38,62] [] 0 0 (by decide)) u93 93),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3548,(zp false [6,18,30] [] 0 0 (by decide)),Z3548,Z3548⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 57 3 (by decide)),(zp false [17,20,30] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z930,(zp true [7,35,59] [] 0 0 (by decide)),Z930,Z930⟩,⟨Z1873,(R (zp true [19,26,28] [] 0 0 (by decide)) u93 93),Z1873,Z1873⟩,⟨Z2734,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z2734,Z2734⟩⟩,⟨⟨Z191,(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z191⟩,⟨Z1105,(R (zp true [11,25,47] [] 0 0 (by decide)) u112 112),Z1105,Z1105⟩,⟨(R Z2075 u56 56),(R (R (R (zp true [22,25,47] [] 0 0 (by decide)) u23 23) u87 87) u112 112),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨bk107.2.2.2.1.1,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z372,(R (R (zp true [22,31] [16] 1 0 (by decide)) u23 23) u87 87),Z372,Z372⟩,⟨(R Z1354 u92 92),(R (R (zp true [13,25,28] [] 0 0 (by decide)) u78 78) u93 93),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨bk45.1.2.2.1.2.2,(zp true [25,37,41] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3357,(R (zp false [3,39,53] [] 0 0 (by decide)) u104 104),Z3357,Z3357⟩⟩,⟨⟨Z609,(zp true [41,62] [16] 1 0 (by decide)),Z609,Z609⟩,⟨Z1584,(R (R (zp true [14,22,62] [] 0 0 (by decide)) u23 23) u87 87),Z1584,Z1584⟩,⟨bk49.1.2.2.2.1,(R (zp true [31,38,47] [] 0 0 (by decide)) u112 112),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3591,(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 62 4 (by decide)),(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),bk65.1.2.1.2.1.2⟩,⟨(R Z988 u87 87),(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨bk109.1.1.2.2.2.2,(zp true [19,35,38] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u120 Z2818 120),(R (zp false [17,29] [46] 0 1 (by decide)) u30 30),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [14,35] [32] 0 1 (by decide)),(R (R (zp false [23,27,53] [] 0 0 (by decide)) u88 88) u92 92),bk65.2.2.1.1.1⟩,⟨(R Z1143 u88 88),(R (zp true [11,31,47] [] 0 0 (by decide)) u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2202,(R (R (R (zp true [22,28,62] [] 0 0 (by decide)) u23 23) u87 87) u93 93),Z2202,Z2202⟩,⟨(R Z3102 u92 92),(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [25,37] [32] 0 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1403,(R (R (zp true [13,28,41] [] 0 0 (by decide)) u78 78) u93 93),Z1403,Z1403⟩,⟨bk109.1.2.1.1.2,(R (R (zp true [26,28,47] [] 0 0 (by decide)) u93 93) u112 112),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3439,(zp false [5,17,53] [] 0 0 (by decide)),Z3439,Z3439⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u64 Z1634 64),(R (R (zp true [14,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk49.2.1.2.1.2.1,(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3656,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Z3656,Z3656⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (R (zp true [11,22] [32] 0 1 (by decide)) u23 23) u87 87),(R (R (zp false [18,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk65.2.1.2.1.1⟩,⟨Z1004,(zp true [11,19,31] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1988,(R (R (zp true [21,22,31] [] 0 0 (by decide)) u23 23) u87 87),Z1988,Z1988⟩,⟨bk113.2.2.2.2.2.2,(zp false [20,24] [40] 1 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R Z294 u78 78),(zp true [19,26] [16] 1 0 (by decide)),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),(R Z294 u78 78)⟩,⟨Z1278,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z1278,Z1278⟩,⟨bk107.2.1.1.1.1,(R (R (zp true [22,37,59] [] 0 0 (by decide)) u23 23) u87 87),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3248,(zp false [3,17,18] [] 0 0 (by decide)),Z3248,Z3248⟩⟩,⟨⟨Z501,(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),Z501,Z501⟩,⟨Z1423,(R (R (zp true [13,38,47] [] 0 0 (by decide)) u78 78) u112 112),Z1423,Z1423⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp true [26,41,62] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3493,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),Z3493,Z3493⟩⟩,⟨⟨Z773,(R (R (zp true [7,21,22] [] 0 0 (by decide)) u23 23) u87 87),Z773,Z773⟩,⟨Z1742,(zp true [14,59,62] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨(R Z2651 u56 56),(zp false [3,20] [40] 1 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3724,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 53 1 (by decide)),(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u30 30),bk1.1.1.2.2.2.1⟩,⟨Z883,(zp true [7,26,59] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1833,(R (R (zp true [19,22,59] [] 0 0 (by decide)) u23 23) u87 87),Z1833,Z1833⟩,⟨bk49.2.1.2.2.2.2,(zp false [6,20] [40] 1 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z173,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R (zp false [18,39,51] [] 0 0 (by decide)) u104 104),Z173⟩,⟨(R Z1065 u23 23),(R (R (zp true [11,22,35] [] 0 0 (by decide)) u23 23) u87 87),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2048,(R (zp true [21,38,47] [] 0 0 (by decide)) u112 112),Z2048,Z2048⟩,⟨(R Z2997 u126 126),(R (R (zp false [23,39] [46] 0 1 (by decide)) u88 88) u104 104),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z351 u87 87),(zp true [21,41] [32] 0 1 (by decide)),(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),(R Z351 u87 87)⟩,⟨(R Z1330 u30 30),(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨bk43.2.1.1.2.2.2,(R (R (zp true [25,28,47] [] 0 0 (by decide)) u93 93) u112 112),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3319,(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),Z3319,Z3319⟩⟩,⟨⟨Z565,(R (zp true [31,47] [32] 0 1 (by decide)) u112 112),Z565,Z565⟩,⟨Z1556,(zp true [14,21,37] [] 0 0 (by decide)),Z1556,Z1556⟩,⟨bk113.1.1.2.2.1,(R (R (zp true [28,47,59] [] 0 0 (by decide)) u93 93) u112 112),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3557,(R (zp false [6,24,29] [] 0 0 (by decide)) u30 30),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 59 2 (by decide)),(R (R (zp false [17,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R u65 Z34 65)⟩,⟨Z934,(zp true [7,37,62] [] 0 0 (by decide)),Z934,Z934⟩,⟨(R Z1884 u104 104),(zp true [19,26,62] [] 0 0 (by decide)),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u120 Z2764 120),(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u30 30),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [14,21] [16] 1 0 (by decide)),(R (zp false [20,29,53] [] 0 0 (by decide)) u30 30),bk1.2.2.1.2.1.2⟩,⟨Z1114,(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),Z1114,Z1114⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp true [22,26,35] [] 0 0 (by decide)) u23 23) u87 87),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk107.2.2.1.2.2.1,(R (R (zp false [29,39] [46] 0 1 (by decide)) u30 30) u104 104),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z381,(R (R (zp true [22,38] [16] 1 0 (by decide)) u23 23) u87 87),Z381,Z381⟩,⟨(R Z1359 u92 92),(R (R (zp true [13,25,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk109.1.2.2.2.2.2,(zp true [25,38,59] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3375,(R (zp false [5,6,29] [] 0 0 (by decide)) u30 30),Z3375,Z3375⟩⟩,⟨⟨(R Z615 u92 92),(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1604,(R (zp true [14,25,47] [] 0 0 (by decide)) u112 112),Z1604,Z1604⟩,⟨bk49.1.2.2.2.2.1,(zp true [31,41,62] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3613,(zp false [9,17,53] [] 0 0 (by decide)),Z3613,Z3613⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (R (zp true [7,22] [32] 0 1 (by decide)) u23 23) u87 87),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk65.1.2.2.1.2.1⟩,⟨Z992,(zp true [11,14,25] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1944,(R (zp true [19,37,47] [] 0 0 (by decide)) u112 112),Z1944,Z1944⟩,⟨(R u120 Z2867 120),(zp false [17,54] [46] 0 1 (by decide)),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z262,(zp true [14,41] [32] 0 1 (by decide)),(R (R (R (zp false [23,29,39] [] 0 0 (by decide)) u30 30) u88 88) u104 104),Z262⟩,⟨Z1213,(zp true [11,35,59] [] 0 0 (by decide)),Z1213,Z1213⟩,⟨Z2206,(R (R (R (zp true [22,31,47] [] 0 0 (by decide)) u23 23) u87 87) u112 112),Z2206,Z2206⟩,⟨(R u62 bk45.2.2.2.2.1.1 62),(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),(R u62 bk45.2.2.2.2.1.1 62),(R u62 bk45.2.2.2.2.1.1 62)⟩⟩,⟨⟨Z463,(zp true [25,59] [16] 1 0 (by decide)),Z463,Z463⟩,⟨(R Z1409 u92 92),(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk45.2.2.1.1.1,(zp true [26,31,37] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3455,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),Z3455,Z3455⟩⟩,⟨⟨(R Z696 u30 30),(R (zp true [7,14,47] [] 0 0 (by decide)) u112 112),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R Z1672 u88 88) u92 92),(zp true [14,35,41] [] 0 0 (by decide)),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨bk113.2.1.2.1.2.2,(zp true [37,59,62] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3684,(R (zp false [9,29,51] [] 0 0 (by decide)) u30 30),Z3684,Z3684⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (zp true [11,28] [16] 1 0 (by decide)) u93 93),(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),bk65.2.1.1.2.2.1⟩,⟨Z1008,(zp true [11,19,59] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨(R Z1992 u104 104),(R (R (zp true [21,22,62] [] 0 0 (by decide)) u23 23) u87 87),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R u62 Z2959 62),(zp false [20,30] [40] 1 0 (by decide)),(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨(R Z298 u78 78),(zp true [19,31] [16] 1 0 (by decide)),(R (zp false [24,29,54] [] 0 0 (by decide)) u30 30),(R Z298 u78 78)⟩,⟨(R Z1302 u93 93),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨bk107.1.2.2.1.1,(R (R (zp true [22,38,59] [] 0 0 (by decide)) u23 23) u87 87),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R Z3260 u128 128),(zp false [3,17,51] [] 0 0 (by decide)),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z510 u78 78),(zp true [26,62] [32] 0 1 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1427,(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),Z1427,Z1427⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp true [28,31,37] [] 0 0 (by decide)) u93 93),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3500,(R (zp false [5,29,53] [] 0 0 (by decide)) u30 30),Z3500,Z3500⟩⟩,⟨⟨Z808,(R (R (zp true [7,22,25] [] 0 0 (by decide)) u23 23) u87 87),Z808,Z808⟩,⟨Z1756,(zp true [19,21,31] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨(R u120 Z2660 120),(R (zp false [3,39] [40] 1 0 (by decide)) u104 104),(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3741,(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u88 88),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 54 0 (by decide)),(R (zp false [17,18,29] [] 0 0 (by decide)) u30 30),bk65.1.1.1.2.2.1⟩,⟨Z907,(R (zp true [7,28,59] [] 0 0 (by decide)) u93 93),Z907,Z907⟩,⟨Z1850,(zp true [19,25,31] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [6,39] [46] 0 1 (by decide)) u104 104),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z179,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),Z179⟩,⟨(R Z1093 u93 93),(R (R (R (zp true [11,22,47] [] 0 0 (by decide)) u23 23) u87 87) u112 112),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2054,(R (zp true [21,47,62] [] 0 0 (by decide)) u112 112),Z2054,Z2054⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [23,57] [46] 0 1 (by decide)) u88 88),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z356,(zp true [21,59] [32] 0 1 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u30 30),Z356⟩,⟨Z1340,(R (R (R (zp true [13,22,31] [] 0 0 (by decide)) u23 23) u78 78) u87 87),Z1340,Z1340⟩,⟨bk107.2.1.2.2.1.1,(zp true [25,31,37] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3324,(R (zp false [3,29,33] [] 0 0 (by decide)) u30 30),Z3324,Z3324⟩⟩,⟨⟨(R Z587 u16 16),(zp true [35,41] [16] 1 0 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1571 u78 78) u126 126),(zp true [14,21,59] [] 0 0 (by decide)),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨bk113.1.2.1.1.2.2,(zp true [31,35,38] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3569,(R (R (zp false [6,27,39] [] 0 0 (by decide)) u92 92) u104 104),Z3569,Z3569⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 61 1 (by decide)),(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),bk1.1.2.1.1.2.2⟩,⟨(R Z958 u23 23),(zp true [7,59,62] [] 0 0 (by decide)),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R Z1888 u104 104),(R (zp true [19,28,62] [] 0 0 (by decide)) u93 93),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u120 Z2776 120),(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [14,25] [16] 1 0 (by decide)),(zp false [20,53,57] [] 0 0 (by decide)),bk65.2.2.1.2.1.2⟩,⟨Z1129,(R (zp true [11,28,37] [] 0 0 (by decide)) u93 93),Z1129,Z1129⟩,⟨Z2175,(R (R (zp true [22,26,59] [] 0 0 (by decide)) u23 23) u87 87),Z2175,Z2175⟩,⟨Z3067,(R (zp false [30,39] [46] 0 1 (by decide)) u104 104),Z3067,Z3067⟩⟩,⟨⟨(R Z401 u104 104),(R (R (R (zp true [22,47] [16] 1 0 (by decide)) u23 23) u87 87) u112 112),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1364,(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),Z1364,Z1364⟩,⟨bk109.1.2.2.1.2,(zp true [25,41,62] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3392,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u88 88),Z3392,Z3392⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [7,11,59] [] 0 0 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R (R Z1619 u87 87) u93 93),(zp true [14,26,41] [] 0 0 (by decide)),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨bk113.1.2.1.2.2.2,(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3633,(R (zp false [9,20,29] [] 0 0 (by decide)) u30 30),Z3633,Z3633⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zp true [7,28] [16] 1 0 (by decide)) u93 93),(R (zp false [17,29,51] [] 0 0 (by decide)) u30 30),bk65.1.2.2.2.1.1⟩,⟨Z996,(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),Z996,Z996⟩,⟨Z1956,(R (zp true [19,41,47] [] 0 0 (by decide)) u112 112),Z1956,Z1956⟩,⟨(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z270,(zp true [14,62] [16] 1 0 (by decide)),(R (R (zp false [23,29,57] [] 0 0 (by decide)) u30 30) u88 88),Z270⟩,⟨(R (R Z1223 u23 23) u56 56),(zp true [11,37,62] [] 0 0 (by decide)),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨bk43.1.2.2.2.1.1,(R (R (zp true [22,35,38] [] 0 0 (by decide)) u23 23) u87 87),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [3,9,27] [] 0 0 (by decide)) u92 92),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z475,(zp true [26,31] [16] 1 0 (by decide)),Z475,Z475⟩,⟨Z1414,(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),Z1414,Z1414⟩,⟨(R u62 bk45.2.1.2.2.2.1 62),(zp true [26,35,59] [] 0 0 (by decide)),(R u62 bk45.2.1.2.2.2.1 62),(R u62 bk45.2.1.2.2.2.1 62)⟩,⟨Z3462,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z3462,Z3462⟩⟩,⟨⟨(R Z747 u16 16),(zp true [7,19,25] [] 0 0 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(zp true [14,37,59] [] 0 0 (by decide)),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨bk113.2.1.1.2.1,(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3708,(R (zp false [9,39,54] [] 0 0 (by decide)) u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z141,(R (zp true [11,47] [16] 1 0 (by decide)) u112 112),(R (R (zp false [18,27,29] [] 0 0 (by decide)) u30 30) u92 92),Z141⟩,⟨Z1025,(zp true [11,21,26] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z2000,(zp true [21,25,41] [] 0 0 (by decide)),Z2000,Z2000⟩,⟨Z2970,(zp false [20,51] [40] 1 0 (by decide)),Z2970,Z2970⟩⟩,⟨⟨Z309,(R (zp true [19,47] [32] 0 1 (by decide)) u112 112),(zp false [24,30,57] [] 0 0 (by decide)),Z309⟩,⟨Z1307,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1307,Z1307⟩,⟨bk107.1.2.1.2.2.2,(R (R (zp true [22,41,62] [] 0 0 (by decide)) u23 23) u87 87),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u64 (R u62 Z3265 62) 64),(R (zp false [3,18,39] [] 0 0 (by decide)) u104 104),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [28,38] [16] 1 0 (by decide)) u93 93),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1431,(zp true [14,19,26] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk49.1.1.1.2.1,(R (zp true [28,35,38] [] 0 0 (by decide)) u93 93),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3506,(R (zp false [6,9,29] [] 0 0 (by decide)) u30 30),Z3506,Z3506⟩⟩,⟨⟨(R (R Z825 u78 78) u112 112),(R (R (zp true [7,22,35] [] 0 0 (by decide)) u23 23) u87 87),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨Z1775,(zp true [19,21,41] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨(R u120 Z2665 120),(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3760,(R (R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u30 30) u88 88),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(m.conC 9 (by decide)),(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),bk65.1.1.2.1.2.2⟩,⟨Z922,(zp true [7,31,59] [] 0 0 (by decide)),Z922,Z922⟩,⟨Z1859,(zp true [19,25,41] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [9,23] [46] 0 1 (by decide)) u88 88),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z187,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),(zp false [20,24,53] [] 0 0 (by decide)),Z187⟩,⟨Z1098,(R (zp true [11,25,28] [] 0 0 (by decide)) u93 93),Z1098,Z1098⟩,⟨Z2062,(R (R (zp true [22,25,31] [] 0 0 (by decide)) u23 23) u87 87),Z2062,Z2062⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [24,39] [46] 0 0 (by decide)) u104 104),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z363,(R (R (zp true [22,26] [16] 1 0 (by decide)) u23 23) u87 87),(R (R (zp false [29,39,53] [] 0 0 (by decide)) u30 30) u104 104),Z363⟩,⟨Z1350,(R (R (R (zp true [13,22,41] [] 0 0 (by decide)) u23 23) u78 78) u87 87),Z1350,Z1350⟩,⟨bk107.2.2.1.1.1,(zp true [25,31,62] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3339,(R (zp false [3,29,54] [] 0 0 (by decide)) u30 30),Z3339,Z3339⟩⟩,⟨⟨(R Z591 u16 16),(zp true [37,59] [32] 0 1 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1576,(R (R (zp true [14,22,31] [] 0 0 (by decide)) u23 23) u87 87),Z1576,Z1576⟩,⟨bk49.1.2.1.2.2.2,(zp true [31,37,38] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3581,(R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u88 88),Z3581,Z3581⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 61 5 (by decide)),(R (zp false [17,24,29] [] 0 0 (by decide)) u30 30),bk1.1.2.2.1.1⟩,⟨(R Z983 u87 87),(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨bk45.1.2.1.1.2.1,(R (zp true [19,31,47] [] 0 0 (by decide)) u112 112),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨(R (R Z2811 u23 23) u56 56),(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (zp true [14,28] [32] 0 1 (by decide)) u93 93),(R (R (R (zp false [23,27,29] [] 0 0 (by decide)) u30 30) u88 88) u92 92),bk65.2.2.1.2.2.1⟩,⟨Z1139,(R (zp true [11,28,62] [] 0 0 (by decide)) u93 93),Z1139,Z1139⟩,⟨Z2193,(R (R (R (zp true [22,28,38] [] 0 0 (by decide)) u23 23) u87 87) u93 93),Z2193,Z2193⟩,⟨Z3092,(R (zp false [39,51] [46] 0 1 (by decide)) u104 104),Z3092,Z3092⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R (zp true [22,62] [16] 1 0 (by decide)) u23 23) u87 87),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1369,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1369,Z1369⟩,⟨bk109.1.2.1.2.2.2,(R (zp true [26,28,31] [] 0 0 (by decide)) u93 93),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3417,(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),Z3417,Z3417⟩⟩,⟨⟨bk45.1.1.2.1.2.2,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨(R (R Z1624 u87 87) u93 93),(R (zp true [14,28,31] [] 0 0 (by decide)) u93 93),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨bk113.1.2.2.1.2.2,(zp true [35,41,62] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3641,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [11,14] [16] 1 0 (by decide)),(zp false [17,30,53] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z1000,(R (R (zp true [11,19,22] [] 0 0 (by decide)) u23 23) u87 87),Z1000,Z1000⟩,⟨Z1975,(zp true [19,59,62] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [18,29] [46] 0 1 (by decide)) u30 30),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z283,(R (R (zp true [19,22] [16] 1 0 (by decide)) u23 23) u87 87),(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),Z283⟩,⟨(R Z1227 u56 56),(zp true [11,41,62] [] 0 0 (by decide)),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u43 Z2225 43),(R (R (zp true [22,35,62] [] 0 0 (by decide)) u23 23) u87 87),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u62 (R Z3183 u30 30) 62),(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u88 88),(R u62 (R Z3183 u30 30) 62),(R u62 (R Z3183 u30 30) 62)⟩⟩,⟨⟨Z488,(zp true [26,37] [16] 1 0 (by decide)),Z488,Z488⟩,⟨Z1418,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),Z1418,Z1418⟩,⟨(R u62 bk45.2.2.1.2.1 62),(zp true [26,38,59] [] 0 0 (by decide)),(R u62 bk45.2.2.1.2.1 62),(R u62 bk45.2.2.1.2.1 62)⟩,⟨Z3467,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u30 30) u92 92),Z3467,Z3467⟩⟩,⟨⟨Z756,(zp true [7,19,38] [] 0 0 (by decide)),Z756,Z756⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [14,41,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2626,(zp false [3,5] [46] 0 1 (by decide)),Z2626,Z2626⟩,⟨Z3716,(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z161,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),(R (zp false [18,27,57] [] 0 0 (by decide)) u92 92),Z161⟩,⟨(R Z1038 u88 88),(zp true [11,21,41] [] 0 0 (by decide)),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2020,(zp true [21,26,62] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨Z2986,(zp false [20,57] [46] 0 1 (by decide)),Z2986,Z2986⟩⟩,⟨⟨Z330,(R (R (zp true [21,22] [32] 0 1 (by decide)) u23 23) u87 87),(R (R (zp false [27,29,51] [] 0 0 (by decide)) u30 30) u92 92),Z330⟩,⟨Z1315,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z1315,Z1315⟩,⟨Z2242,(zp true [25,26,31] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨(R u64 Z3271 64),(R (R (zp false [3,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [28,47] [32] 0 1 (by decide)) u93 93) u112 112),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1435,(R (zp true [14,19,47] [] 0 0 (by decide)) u112 112),Z1435,Z1435⟩,⟨bk49.1.1.2.2.2.2,(R (zp true [28,37,59] [] 0 0 (by decide)) u93 93),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3524,(R (zp false [6,15,33] [] 0 0 (by decide)) u16 16),Z3524,Z3524⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [7,22,59] [] 0 0 (by decide)) u23 23) u87 87),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1781,(R (R (zp true [19,22,25] [] 0 0 (by decide)) u23 23) u87 87),Z1781,Z1781⟩,⟨Z2669,(R (zp false [5,29] [46] 0 1 (by decide)) u30 30),Z2669,Z2669⟩,⟨Z3765,(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u30 30),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 51 3 (by decide)),(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u30 30),bk1.1.1.1.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [7,25,62] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp true [19,22,38] [] 0 0 (by decide)) u23 23) u87 87),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2678,(zp false [5,57] [46] 0 1 (by decide)),Z2678,Z2678⟩⟩,⟨⟨Z166,(R (zp true [13,25] [32] 0 0 (by decide)) u78 78),(R (zp false [18,29,54] [] 0 0 (by decide)) u30 30),Z166⟩,⟨Z1062,(R (R (zp true [11,22,26] [] 0 0 (by decide)) u23 23) u87 87),Z1062,Z1062⟩,⟨(R Z2044 u104 104),(R (zp true [21,35,47] [] 0 0 (by decide)) u112 112),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R Z2994 u126 126),(R (zp false [23,30] [46] 0 1 (by decide)) u88 88),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z348,(R (zp true [21,28] [32] 0 1 (by decide)) u93 93),(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),Z348⟩,⟨Z1323,(R (R (R (zp true [13,21,22] [] 0 0 (by decide)) u23 23) u78 78) u87 87),Z1323,Z1323⟩,⟨bk43.2.1.2.2.2.1,(R (zp true [25,28,31] [] 0 0 (by decide)) u93 93),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R u64 Z3283 64),(R (zp false [3,24,29] [] 0 0 (by decide)) u30 30),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [31,41] [16] 1 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R Z1490 u30 30),(zp true [14,21,26] [] 0 0 (by decide)),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨bk113.1.1.1.1.2.2,(R (R (zp true [28,41,47] [] 0 0 (by decide)) u93 93) u112 112),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3550,(R (zp false [6,20,29] [] 0 0 (by decide)) u30 30),Z3550,Z3550⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(m.conC 2 (by decide)),(zp false [17,20,53] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z931,(zp true [7,35,62] [] 0 0 (by decide)),Z931,Z931⟩,⟨Z1877,(zp true [19,26,31] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨(R u62 Z2754 62),(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z192,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),(R (zp false [20,29,33] [] 0 0 (by decide)) u30 30),Z192⟩,⟨Z1107,(zp true [11,25,59] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z2102,(R (R (zp true [22,25,59] [] 0 0 (by decide)) u23 23) u87 87),Z2102,Z2102⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R Z375 u16 16),(R (R (zp true [22,31] [32] 0 1 (by decide)) u23 23) u87 87),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1355 u92 92),(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨bk45.1.2.2.1.1,(zp true [25,37,59] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3359,(R (zp false [3,39,54] [] 0 0 (by decide)) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R Z612 u92 92),(zp true [41,62] [32] 0 1 (by decide)),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1585,(zp true [14,25,26] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk49.1.2.2.1.2.2,(zp true [31,38,59] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3593,(zp false [9,17,24] [] 0 0 (by decide)),Z3593,Z3593⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 62 5 (by decide)),(R (R (zp false [17,27,39] [] 0 0 (by decide)) u92 92) u104 104),bk65.1.2.1.2.2.1⟩,⟨Z989,(zp true [11,14,19] [] 0 0 (by decide)),Z989,Z989⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [19,35,47] [] 0 0 (by decide)) u112 112),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u120 Z2819 120),(zp false [17,30] [46] 0 1 (by decide)),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z244,(zp true [14,37] [32] 0 1 (by decide)),(R (R (zp false [23,27,57] [] 0 0 (by decide)) u88 88) u92 92),Z244⟩,⟨(R Z1144 u88 88),(zp true [11,31,59] [] 0 0 (by decide)),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2203,(R (R (zp true [22,31,35] [] 0 0 (by decide)) u23 23) u87 87),Z2203,Z2203⟩,⟨(R (R Z3103 u92 92) u128 128),(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [25,41] [16] 1 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1404,(R (R (R (zp true [13,28,47] [] 0 0 (by decide)) u78 78) u93 93) u112 112),Z1404,Z1404⟩,⟨bk109.2.1.2.1.1,(R (zp true [26,28,59] [] 0 0 (by decide)) u93 93),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3451,(R (zp false [5,18,23] [] 0 0 (by decide)) u88 88),Z3451,Z3451⟩⟩,⟨⟨(R Z693 u16 16),(R (R (zp true [7,14,22] [] 0 0 (by decide)) u23 23) u87 87),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u64 Z1643 64),(R (zp true [14,28,59] [] 0 0 (by decide)) u93 93),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk49.2.1.1.2.2.2,(zp true [37,38,59] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3671,(R (zp false [9,29,30] [] 0 0 (by decide)) u30 30),Z3671,Z3671⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [11,25] [16] 1 0 (by decide)),(R (R (zp false [18,23,29] [] 0 0 (by decide)) u30 30) u88 88),bk65.2.1.2.1.2.1⟩,⟨Z1005,(zp true [11,19,37] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1989,(R (R (zp true [21,22,41] [] 0 0 (by decide)) u23 23) u87 87),Z1989,Z1989⟩,⟨Z2942,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z2942,Z2942⟩⟩,⟨⟨(R Z295 u78 78),(zp true [19,26] [32] 0 1 (by decide)),(R (zp false [24,29,30] [] 0 0 (by decide)) u30 30),(R Z295 u78 78)⟩,⟨Z1279,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z1279,Z1279⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp true [22,37,62] [] 0 0 (by decide)) u23 23) u87 87),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3252,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),Z3252,Z3252⟩⟩,⟨⟨(R Z506 u78 78),(zp true [26,59] [16] 1 0 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1424,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1424,Z1424⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3495,(R (zp false [5,29,33] [] 0 0 (by decide)) u30 30),Z3495,Z3495⟩⟩,⟨⟨Z774,(zp true [7,21,26] [] 0 0 (by decide)),Z774,Z774⟩,⟨Z1745,(zp true [19,21,25] [] 0 0 (by decide)),Z1745,Z1745⟩,⟨(R Z2653 u56 56),(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3733,(R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u88 88),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 53 2 (by decide)),(zp false [17,18,20] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z904,(zp true [7,26,62] [] 0 0 (by decide)),Z904,Z904⟩,⟨Z1837,(R (R (zp true [19,22,62] [] 0 0 (by decide)) u23 23) u87 87),Z1837,Z1837⟩,⟨bk49.2.2.1.2.1,(R (zp false [6,23] [46] 0 1 (by decide)) u88 88),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z174,(R (R (zp true [13,28] [16] 1 0 (by decide)) u78 78) u93 93),(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),Z174⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R (zp true [11,22,37] [] 0 0 (by decide)) u23 23) u87 87),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z2050,(zp true [21,38,59] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨(R Z2998 u126 126),(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R Z352 u87 87),(R (zp true [21,47] [16] 1 0 (by decide)) u112 112),(R (zp false [27,51,57] [] 0 0 (by decide)) u92 92),(R Z352 u87 87)⟩,⟨(R Z1333 u30 30),(R (R (R (zp true [13,22,25] [] 0 0 (by decide)) u23 23) u78 78) u87 87),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨bk43.2.1.1.2.2.1,(R (zp true [25,28,59] [] 0 0 (by decide)) u93 93),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3320,(R (R (zp false [3,27,39] [] 0 0 (by decide)) u92 92) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z573,(zp true [31,59] [16] 1 0 (by decide)),Z573,Z573⟩,⟨(R (R (R Z1568 u78 78) u93 93) u126 126),(zp true [14,21,38] [] 0 0 (by decide)),(R (R (R Z1568 u78 78) u93 93) u126 126),(R (R (R Z1568 u78 78) u93 93) u126 126)⟩,⟨bk113.1.1.2.1.2.1,(R (R (zp true [28,47,62] [] 0 0 (by decide)) u93 93) u112 112),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3563,(zp false [6,24,30] [] 0 0 (by decide)),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z35,(m.conC 8 (by decide)),(R (R (zp false [17,23,29] [] 0 0 (by decide)) u30 30) u88 88),Z35⟩,⟨Z936,(zp true [7,38,59] [] 0 0 (by decide)),Z936,Z936⟩,⟨(R Z1885 u104 104),(R (zp true [19,28,31] [] 0 0 (by decide)) u93 93),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2770,(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u30 30),Z2770,Z2770⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [14,21] [32] 0 1 (by decide)),(R (zp false [20,29,54] [] 0 0 (by decide)) u30 30),bk1.2.2.1.1.2.2⟩,⟨Z1126,(zp true [11,26,59] [] 0 0 (by decide)),Z1126,Z1126⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (R (zp true [22,26,38] [] 0 0 (by decide)) u23 23) u87 87),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z3052,(R (zp false [29,51] [46] 0 1 (by decide)) u30 30),Z3052,Z3052⟩⟩,⟨⟨Z384,(R (R (zp true [22,38] [32] 0 1 (by decide)) u23 23) u87 87),Z384,Z384⟩,⟨Z1360,(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),Z1360,Z1360⟩,⟨bk109.1.2.2.2.2.1,(zp true [25,38,62] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3378,(R (zp false [5,9,29] [] 0 0 (by decide)) u30 30),Z3378,Z3378⟩⟩,⟨⟨(R Z616 u92 92),(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1605,(zp true [14,25,59] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk49.1.2.1.1.2.2,(R (zp true [31,47,59] [] 0 0 (by decide)) u112 112),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3614,(zp false [9,17,57] [] 0 0 (by decide)),Z3614,Z3614⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zp true [7,25] [16] 1 0 (by decide)),(R (zp false [17,29,30] [] 0 0 (by decide)) u30 30),bk65.1.2.1.2.2.2⟩,⟨Z993,(zp true [11,14,26] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1947,(zp true [19,37,59] [] 0 0 (by decide)),Z1947,Z1947⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(zp false [17,57] [46] 0 1 (by decide)),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z263,(R (zp true [14,47] [16] 1 0 (by decide)) u112 112),(R (R (zp false [23,29,51] [] 0 0 (by decide)) u30 30) u88 88),Z263⟩,⟨Z1215,(zp true [11,35,62] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨bk43.1.2.2.2.2.1,(R (R (zp true [22,31,59] [] 0 0 (by decide)) u23 23) u87 87),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨(R u62 bk45.2.2.2.1.1 62),(R (zp false [3,6,29] [] 0 0 (by decide)) u30 30),(R u62 bk45.2.2.2.1.1 62),(R u62 bk45.2.2.2.1.1 62)⟩⟩,⟨⟨Z466,(zp true [25,59] [32] 0 1 (by decide)),Z466,Z466⟩,⟨(R Z1410 u92 92),(R (zp true [13,31,37] [] 0 0 (by decide)) u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u62 bk45.2.2.1.1.2.2 62),(zp true [26,31,41] [] 0 0 (by decide)),(R u62 bk45.2.2.1.1.2.2 62),(R u62 bk45.2.2.1.1.2.2 62)⟩,⟨Z3456,(R (zp false [5,20,29] [] 0 0 (by decide)) u30 30),Z3456,Z3456⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(zp true [7,14,59] [] 0 0 (by decide)),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R (zp true [14,35,47] [] 0 0 (by decide)) u112 112),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨bk113.2.1.2.2.1,(R (zp true [38,47,59] [] 0 0 (by decide)) u112 112),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3688,(R (zp false [9,29,53] [] 0 0 (by decide)) u30 30),Z3688,Z3688⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (zp true [11,28] [32] 0 1 (by decide)) u93 93),(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),bk65.2.1.1.1.2.1⟩,⟨Z1009,(zp true [11,19,62] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨(R Z1993 u104 104),(zp true [21,25,35] [] 0 0 (by decide)),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2962,(zp false [20,33] [40] 1 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨(R Z299 u78 78),(zp true [19,31] [32] 0 1 (by decide)),(R (zp false [24,29,57] [] 0 0 (by decide)) u30 30),(R Z299 u78 78)⟩,⟨Z1304,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1304,Z1304⟩,⟨bk107.2.1.1.1.2.2,(R (R (zp true [22,38,62] [] 0 0 (by decide)) u23 23) u87 87),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R Z3261 u128 128),(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z511 u78 78),(R (zp true [28,31] [16] 1 0 (by decide)) u93 93),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1428,(zp true [14,19,21] [] 0 0 (by decide)),Z1428,Z1428⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp true [28,31,41] [] 0 0 (by decide)) u93 93),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3501,(R (zp false [5,29,54] [] 0 0 (by decide)) u30 30),Z3501,Z3501⟩⟩,⟨⟨Z809,(R (R (zp true [7,22,26] [] 0 0 (by decide)) u23 23) u87 87),Z809,Z809⟩,⟨Z1768,(zp true [19,21,35] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨(R u120 Z2661 120),(zp false [3,51] [46] 0 1 (by decide)),(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3756,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u30 30),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 54 1 (by decide)),(zp false [17,18,30] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z908,(R (zp true [7,28,62] [] 0 0 (by decide)) u93 93),Z908,Z908⟩,⟨Z1853,(zp true [19,25,35] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk113.2.2.1.1.1,(zp false [9,17] [46] 0 1 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z184,(R (zp true [13,35] [16] 1 0 (by decide)) u78 78),(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),Z184⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R (zp true [11,22,59] [] 0 0 (by decide)) u23 23) u87 87),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2056,(zp true [21,59,62] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨bk43.2.2.1.2.2.2,(R (zp false [24,29] [46] 0 1 (by decide)) u30 30),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨Z357,(zp true [21,62] [16] 1 0 (by decide)),(R (zp false [29,33,53] [] 0 0 (by decide)) u30 30),Z357⟩,⟨Z1341,(R (R (R (zp true [13,22,35] [] 0 0 (by decide)) u23 23) u78 78) u87 87),Z1341,Z1341⟩,⟨bk107.2.1.2.1.1,(zp true [25,31,41] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3325,(R (R (zp false [3,29,39] [] 0 0 (by decide)) u30 30) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R Z588 u16 16),(zp true [35,41] [32] 0 1 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1572,(zp true [14,21,62] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk113.1.2.1.1.2.1,(zp true [31,35,41] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3570,(R (zp false [6,29,33] [] 0 0 (by decide)) u30 30),Z3570,Z3570⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(m.conC 7 (by decide)),(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),bk1.1.2.1.2.1.1⟩,⟨(R Z959 u23 23),(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1889 u104 104),(zp true [19,31,35] [] 0 0 (by decide)),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R Z2785 u126 126),(zp false [17,18] [46] 0 1 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zp true [14,26] [16] 1 0 (by decide)),(R (R (zp false [23,24,27] [] 0 0 (by decide)) u88 88) u92 92),bk65.2.2.1.1.2.1⟩,⟨Z1130,(R (zp true [11,28,41] [] 0 0 (by decide)) u93 93),Z1130,Z1130⟩,⟨Z2176,(R (R (zp true [22,26,62] [] 0 0 (by decide)) u23 23) u87 87),Z2176,Z2176⟩,⟨(R u64 Z3070 64),(zp false [30,53] [46] 0 1 (by decide)),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R (R (zp true [22,47] [32] 0 1 (by decide)) u23 23) u87 87) u112 112),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1365,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1365,Z1365⟩,⟨bk109.2.1.1.2.1,(R (zp true [25,47,59] [] 0 0 (by decide)) u112 112),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3395,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z3395,Z3395⟩⟩,⟨⟨bk45.1.1.1.1.2.2,(zp true [7,11,62] [] 0 0 (by decide)),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨(R (R Z1620 u87 87) u93 93),(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨bk113.1.2.1.2.2.1,(zp true [35,37,59] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3635,(zp false [9,20,53] [] 0 0 (by decide)),Z3635,Z3635⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zp true [7,31] [32] 0 1 (by decide)),(R (zp false [17,29,53] [] 0 0 (by decide)) u30 30),bk65.1.2.1.1.2.1⟩,⟨Z997,(zp true [11,14,59] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1959,(zp true [19,41,62] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R (zp false [18,29] [40] 0 0 (by decide)) u30 30),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z272,(zp true [14,62] [32] 0 1 (by decide)),(R (zp false [23,30,53] [] 0 0 (by decide)) u88 88),Z272⟩,⟨(R (R Z1224 u23 23) u56 56),(zp true [11,38,59] [] 0 0 (by decide)),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨bk43.1.2.2.1.2.1,(R (R (zp true [22,35,41] [] 0 0 (by decide)) u23 23) u87 87),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R (R Z3153 u93 93) u126 126),(R (zp false [3,9,29] [] 0 0 (by decide)) u30 30),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨Z478,(zp true [26,31] [32] 0 1 (by decide)),Z478,Z478⟩,⟨Z1415,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),Z1415,Z1415⟩,⟨bk45.2.1.2.1.2.2,(zp true [26,35,62] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3463,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u30 30) u88 88),Z3463,Z3463⟩⟩,⟨⟨(R Z748 u16 16),(zp true [7,19,31] [] 0 0 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(zp true [14,37,62] [] 0 0 (by decide)),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨bk113.2.1.1.1.2.2,(zp true [41,59,62] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3710,(zp false [9,51,57] [] 0 0 (by decide)),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z158,(R (zp true [11,47] [32] 0 1 (by decide)) u112 112),(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),Z158⟩,⟨Z1031,(R (zp true [11,21,28] [] 0 0 (by decide)) u93 93),Z1031,Z1031⟩,⟨Z2006,(R (zp true [21,25,47] [] 0 0 (by decide)) u112 112),Z2006,Z2006⟩,⟨Z2975,(zp false [20,53] [40] 1 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨(R Z321 u23 23),(zp true [19,62] [16] 1 0 (by decide)),(R (R (zp false [27,29,30] [] 0 0 (by decide)) u30 30) u92 92),(R Z321 u23 23)⟩,⟨Z1309,(R (zp true [13,19,21] [] 0 0 (by decide)) u78 78),Z1309,Z1309⟩,⟨bk107.1.2.1.2.2.1,(R (R (R (zp true [22,47,59] [] 0 0 (by decide)) u23 23) u87 87) u112 112),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u64 (R u62 Z3267 62) 64),(zp false [3,18,51] [] 0 0 (by decide)),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [28,41] [16] 1 0 (by decide)) u93 93),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1432,(R (zp true [14,19,28] [] 0 0 (by decide)) u93 93),Z1432,Z1432⟩,⟨bk49.1.1.2.1.2.1,(R (zp true [28,35,41] [] 0 0 (by decide)) u93 93),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3517,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),Z3517,Z3517⟩⟩,⟨⟨(R (R Z826 u78 78) u112 112),(R (R (zp true [7,22,37] [] 0 0 (by decide)) u23 23) u87 87),(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨Z1778,(R (zp true [19,21,47] [] 0 0 (by decide)) u112 112),Z1778,Z1778⟩,⟨(R u120 Z2666 120),(zp false [5,17] [46] 0 1 (by decide)),(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3761,(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u88 88),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 57 0 (by decide)),(zp false [17,20,24] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z923,(zp true [7,31,62] [] 0 0 (by decide)),Z923,Z923⟩,⟨Z1862,(R (zp true [19,25,47] [] 0 0 (by decide)) u112 112),Z1862,Z1862⟩,⟨bk113.2.1.2.2.2.2,(zp false [9,53] [46] 0 1 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z188,(R (R (zp true [13,47] [16] 1 0 (by decide)) u78 78) u112 112),(R (R (zp false [20,27,29] [] 0 0 (by decide)) u30 30) u92 92),Z188⟩,⟨Z1099,(zp true [11,25,31] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z2064,(R (R (zp true [22,25,35] [] 0 0 (by decide)) u23 23) u87 87),Z2064,Z2064⟩,⟨bk107.2.2.2.2.1.2,(R (R (zp false [27,29] [40] 1 0 (by decide)) u30 30) u92 92),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z365,(R (R (zp true [22,26] [32] 0 1 (by decide)) u23 23) u87 87),(R (R (zp false [29,39,54] [] 0 0 (by decide)) u30 30) u104 104),Z365⟩,⟨Z1351,(R (R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u23 23) u78 78) u87 87) u112 112),Z1351,Z1351⟩,⟨(R Z2294 u112 112),(zp true [25,35,41] [] 0 0 (by decide)),(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨Z3351,(R (zp false [3,30,39] [] 0 0 (by decide)) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z592,(R (zp true [41,47] [16] 1 0 (by decide)) u112 112),Z592,Z592⟩,⟨Z1578,(R (R (zp true [14,22,41] [] 0 0 (by decide)) u23 23) u87 87),Z1578,Z1578⟩,⟨bk49.1.2.2.1.1,(R (zp true [31,37,47] [] 0 0 (by decide)) u112 112),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3583,(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z3583,Z3583⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 62 0 (by decide)),(zp false [17,24,53] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨(R Z984 u87 87),(R (R (zp true [11,13,28] [] 0 0 (by decide)) u78 78) u93 93),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨bk109.1.1.2.1.1,(zp true [19,31,59] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R (R Z2812 u23 23) u56 56),(zp false [17,24] [46] 0 1 (by decide)),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [14,31] [16] 1 0 (by decide)),(R (R (zp false [23,27,30] [] 0 0 (by decide)) u88 88) u92 92),bk65.2.2.1.2.2.2⟩,⟨Z1140,(zp true [11,31,35] [] 0 0 (by decide)),Z1140,Z1140⟩,⟨Z2197,(R (R (R (zp true [22,28,41] [] 0 0 (by decide)) u23 23) u87 87) u93 93),Z2197,Z2197⟩,⟨(R Z3099 u128 128),(R (zp false [39,54] [46] 0 1 (by decide)) u104 104),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z406,(R (R (zp true [22,62] [32] 0 1 (by decide)) u23 23) u87 87),Z406,Z406⟩,⟨Z1375,(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u93 93),Z1375,Z1375⟩,⟨bk109.1.2.2.1.1,(R (zp true [26,28,35] [] 0 0 (by decide)) u93 93),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3432,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),Z3432,Z3432⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [7,13,28] [] 0 0 (by decide)) u78 78) u93 93),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1625,(R (zp true [14,28,37] [] 0 0 (by decide)) u93 93),Z1625,Z1625⟩,⟨bk113.2.1.1.1.1,(R (zp true [35,47,59] [] 0 0 (by decide)) u112 112),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3652,(R (zp false [9,24,29] [] 0 0 (by decide)) u30 30),Z3652,Z3652⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [11,21] [16] 1 0 (by decide)),(zp false [17,51,57] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1001,(zp true [11,19,25] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1979,(R (R (zp true [21,22,25] [] 0 0 (by decide)) u23 23) u87 87),Z1979,Z1979⟩,⟨bk113.2.2.2.2.1.1,(zp false [18,30] [46] 0 1 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z285,(zp true [19,25] [16] 1 0 (by decide)),(R (R (zp false [24,27,29] [] 0 0 (by decide)) u30 30) u92 92),Z285⟩,⟨Z1254,(R (zp true [11,47,59] [] 0 0 (by decide)) u112 112),Z1254,Z1254⟩,⟨bk107.1.2.2.2.2.1,(R (R (zp true [22,37,38] [] 0 0 (by decide)) u23 23) u87 87),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3211,(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z3211,Z3211⟩⟩,⟨⟨Z489,(zp true [26,38] [16] 1 0 (by decide)),Z489,Z489⟩,⟨Z1419,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z1419,Z1419⟩,⟨bk109.2.1.2.2.1,(zp true [26,38,62] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3488,(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),Z3488,Z3488⟩⟩,⟨⟨Z758,(R (zp true [7,19,47] [] 0 0 (by decide)) u112 112),Z758,Z758⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [14,41,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2628,(zp false [3,6] [46] 0 1 (by decide)),Z2628,Z2628⟩,⟨Z3719,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z162,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(R (zp false [18,29,33] [] 0 0 (by decide)) u30 30),Z162⟩,⟨(R Z1039 u92 92),(R (zp true [11,21,47] [] 0 0 (by decide)) u112 112),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2021,(R (zp true [21,28,41] [] 0 0 (by decide)) u93 93),Z2021,Z2021⟩,⟨Z2987,(R (zp false [23,24] [46] 0 1 (by decide)) u88 88),Z2987,Z2987⟩⟩,⟨⟨Z331,(zp true [21,25] [16] 1 0 (by decide)),(R (R (zp false [27,29,53] [] 0 0 (by decide)) u30 30) u92 92),Z331⟩,⟨Z1316,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z1316,Z1316⟩,⟨bk43.2.1.2.1.2.2,(zp true [25,26,37] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R u64 Z3274 64),(R (R (zp false [3,23,29] [] 0 0 (by decide)) u30 30) u88 88),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [28,62] [16] 1 0 (by decide)) u93 93),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1437,(zp true [14,19,59] [] 0 0 (by decide)),Z1437,Z1437⟩,⟨(R u49 Z2505 49),(R (zp true [28,37,62] [] 0 0 (by decide)) u93 93),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3545,(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),Z3545,Z3545⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [7,22,62] [] 0 0 (by decide)) u23 23) u87 87),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1782,(R (R (zp true [19,22,26] [] 0 0 (by decide)) u23 23) u87 87),Z1782,Z1782⟩,⟨(R u120 Z2671 120),(zp false [5,33] [46] 0 1 (by decide)),(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨Z3767,(R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u30 30) u92 92),Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 51 5 (by decide)),(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u30 30),bk1.1.1.2.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [7,26,31] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [19,22,41] [] 0 0 (by decide)) u23 23) u87 87),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2681,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Z2681,Z2681⟩⟩,⟨⟨Z167,(R (zp true [13,25] [32] 0 1 (by decide)) u78 78),(R (zp false [18,29,57] [] 0 0 (by decide)) u30 30),Z167⟩,⟨(R Z1063 u23 23),(R (R (R (zp true [11,22,28] [] 0 0 (by decide)) u23 23) u87 87) u93 93),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R Z2046 u104 104),(zp true [21,35,62] [] 0 0 (by decide)),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R Z2995 u126 126),(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R Z349 u87 87),(zp true [21,37] [16] 1 0 (by decide)),(R (R (zp false [27,39,51] [] 0 0 (by decide)) u92 92) u104 104),(R Z349 u87 87)⟩,⟨Z1327,(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),Z1327,Z1327⟩,⟨bk43.2.1.2.2.2.2,(R (zp true [25,28,37] [] 0 0 (by decide)) u93 93),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3317,(R (zp false [3,24,39] [] 0 0 (by decide)) u104 104),Z3317,Z3317⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [31,41] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R Z1491 u30 30),(R (zp true [14,21,28] [] 0 0 (by decide)) u93 93),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨bk113.1.1.1.1.2.1,(R (zp true [28,41,59] [] 0 0 (by decide)) u93 93),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3553,(R (R (zp false [6,23,29] [] 0 0 (by decide)) u30 30) u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 59 0 (by decide)),(zp false [17,20,57] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨Z932,(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),Z932,Z932⟩,⟨Z1879,(zp true [19,26,41] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨(R Z2757 u56 56),(R (R (zp false [15,23] [46] 0 1 (by decide)) u16 16) u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z193,(zp true [14,19] [16] 1 0 (by decide)),(R (R (zp false [20,29,39] [] 0 0 (by decide)) u30 30) u104 104),Z193⟩,⟨Z1108,(zp true [11,25,62] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (R (zp true [22,25,62] [] 0 0 (by decide)) u23 23) u87 87),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [29,30] [46] 0 1 (by decide)) u30 30),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R Z378 u16 16),(R (R (zp true [22,35] [16] 1 0 (by decide)) u23 23) u87 87),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1356 u92 92),(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨bk45.1.2.1.2.1,(zp true [25,37,62] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3372,(R (zp false [3,39,57] [] 0 0 (by decide)) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z613,(R (zp true [47,59] [16] 1 0 (by decide)) u112 112),Z613,Z613⟩,⟨Z1588,(R (zp true [14,25,28] [] 0 0 (by decide)) u93 93),Z1588,Z1588⟩,⟨bk49.1.2.2.1.2.1,(zp true [31,38,62] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3595,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),Z3595,Z3595⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zp true [7,14] [16] 1 0 (by decide)),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk65.1.2.1.1.2.2⟩,⟨Z990,(zp true [11,14,21] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1939,(zp true [19,35,59] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨(R u120 Z2821 120),(R (zp false [17,39] [46] 0 1 (by decide)) u104 104),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z247,(zp true [14,38] [16] 1 0 (by decide)),(R (R (zp false [23,29,30] [] 0 0 (by decide)) u30 30) u88 88),Z247⟩,⟨(R Z1145 u88 88),(zp true [11,31,62] [] 0 0 (by decide)),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2204,(R (R (zp true [22,31,37] [] 0 0 (by decide)) u23 23) u87 87),Z2204,Z2204⟩,⟨(R (R Z3104 u92 92) u128 128),(R (zp false [3,5,29] [] 0 0 (by decide)) u30 30),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z455,(R (zp true [25,47] [16] 1 0 (by decide)) u112 112),Z455,Z455⟩,⟨(R Z1407 u92 92),(R (R (zp true [13,28,59] [] 0 0 (by decide)) u78 78) u93 93),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2328 109),(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3452,(R (zp false [5,18,29] [] 0 0 (by decide)) u30 30),Z3452,Z3452⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(zp true [7,14,25] [] 0 0 (by decide)),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R Z1646 u16 16) u30 30),(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨bk49.2.1.1.1.2.1,(R (zp true [37,47,59] [] 0 0 (by decide)) u112 112),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3672,(R (zp false [9,29,33] [] 0 0 (by decide)) u30 30),Z3672,Z3672⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zp true [11,26] [16] 1 0 (by decide)),(R (zp false [18,23,30] [] 0 0 (by decide)) u88 88),bk65.2.1.1.2.1.1⟩,⟨Z1006,(zp true [11,19,41] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨(R Z1990 u104 104),(R (R (R (zp true [21,22,47] [] 0 0 (by decide)) u23 23) u87 87) u112 112),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2946,(R (zp false [20,29] [40] 1 0 (by decide)) u30 30),Z2946,Z2946⟩⟩,⟨⟨Z296,(R (zp true [19,28] [16] 1 0 (by decide)) u93 93),(R (R (zp false [24,29,39] [] 0 0 (by decide)) u30 30) u104 104),Z296⟩,⟨Z1284,(R (R (R (zp true [13,14,22] [] 0 0 (by decide)) u23 23) u78 78) u87 87),Z1284,Z1284⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp true [22,38,41] [] 0 0 (by decide)) u23 23) u87 87),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3255,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),Z3255,Z3255⟩⟩,⟨⟨(R Z507 u78 78),(zp true [26,59] [32] 0 1 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1425,(R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u112 112),Z1425,Z1425⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3496,(R (R (zp false [5,29,39] [] 0 0 (by decide)) u30 30) u104 104),Z3496,Z3496⟩⟩,⟨⟨Z775,(R (zp true [7,21,47] [] 0 0 (by decide)) u112 112),Z775,Z775⟩,⟨Z1754,(zp true [19,21,26] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨(R Z2654 u56 56),(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3735,(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 53 4 (by decide)),(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),bk65.1.1.1.1.2.1⟩,⟨Z905,(R (zp true [7,28,31] [] 0 0 (by decide)) u93 93),Z905,Z905⟩,⟨Z1841,(zp true [19,25,26] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨bk113.2.2.1.2.1,(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z176,(R (R (zp true [13,28] [32] 0 1 (by decide)) u78 78) u93 93),(R (R (zp false [20,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z176⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R (zp true [11,22,38] [] 0 0 (by decide)) u23 23) u87 87),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z2051,(R (zp true [21,41,47] [] 0 0 (by decide)) u112 112),Z2051,Z2051⟩,⟨Z2999,(R (zp false [23,53] [46] 0 1 (by decide)) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z353,(R (zp true [21,47] [32] 0 1 (by decide)) u112 112),(R (zp false [29,30,57] [] 0 0 (by decide)) u30 30),Z353⟩,⟨Z1338,(R (R (R (zp true [13,22,26] [] 0 0 (by decide)) u23 23) u78 78) u87 87),Z1338,Z1338⟩,⟨bk43.2.2.1.1.1,(R (zp true [25,28,62] [] 0 0 (by decide)) u93 93),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3321,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),Z3321,Z3321⟩⟩,⟨⟨Z579,(zp true [31,59] [32] 0 1 (by decide)),Z579,Z579⟩,⟨(R (R (R Z1569 u78 78) u93 93) u126 126),(zp true [14,21,41] [] 0 0 (by decide)),(R (R (R Z1569 u78 78) u93 93) u126 126),(R (R (R Z1569 u78 78) u93 93) u126 126)⟩,⟨bk113.1.2.1.1.1,(R (zp true [28,59,62] [] 0 0 (by decide)) u93 93),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3564,(R (R (zp false [6,27,29] [] 0 0 (by decide)) u30 30) u92 92),Z3564,Z3564⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(m.conC 0 (by decide)),(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),bk1.1.2.1.2.1.2⟩,⟨Z956,(R (zp true [7,47,59] [] 0 0 (by decide)) u112 112),Z956,Z956⟩,⟨(R Z1886 u104 104),(R (zp true [19,28,41] [] 0 0 (by decide)) u93 93),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u120 Z2772 120),(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(R (R (zp true [14,22] [16] 1 0 (by decide)) u23 23) u87 87),(R (zp false [20,29,57] [] 0 0 (by decide)) u30 30),bk1.2.2.1.2.1.1⟩,⟨Z1127,(zp true [11,26,62] [] 0 0 (by decide)),Z1127,Z1127⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (R (zp true [22,26,41] [] 0 0 (by decide)) u23 23) u87 87),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u64 Z3063 64),(R (zp false [29,53] [40] 1 0 (by decide)) u30 30),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z390,(R (R (zp true [22,41] [16] 1 0 (by decide)) u23 23) u87 87),Z390,Z390⟩,⟨Z1361,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),Z1361,Z1361⟩,⟨bk109.1.2.2.2.1,(R (zp true [25,41,47] [] 0 0 (by decide)) u112 112),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3382,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z3382,Z3382⟩⟩,⟨⟨(R Z617 u92 92),(R (R (zp true [7,11,22] [] 0 0 (by decide)) u23 23) u87 87),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1608,(zp true [14,25,62] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk113.1.2.2.1.1,(R (zp true [31,47,62] [] 0 0 (by decide)) u112 112),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3620,(R (zp false [9,18,29] [] 0 0 (by decide)) u30 30),Z3620,Z3620⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zp true [7,26] [16] 1 0 (by decide)),(R (zp false [17,29,33] [] 0 0 (by decide)) u30 30),bk65.1.2.2.1.1⟩,⟨Z994,(R (zp true [11,14,28] [] 0 0 (by decide)) u93 93),Z994,Z994⟩,⟨Z1953,(zp true [19,37,62] [] 0 0 (by decide)),Z1953,Z1953⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(zp false [18,20] [40] 1 0 (by decide)),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z267,(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),(R (R (zp false [23,29,53] [] 0 0 (by decide)) u30 30) u88 88),Z267⟩,⟨Z1218,(R (zp true [11,37,47] [] 0 0 (by decide)) u112 112),Z1218,Z1218⟩,⟨bk43.1.2.2.2.1.2,(R (R (zp true [22,31,62] [] 0 0 (by decide)) u23 23) u87 87),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [3,6,39] [] 0 0 (by decide)) u104 104),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z471,(zp true [25,62] [16] 1 0 (by decide)),Z471,Z471⟩,⟨(R Z1411 u92 92),(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk45.2.1.2.2.2.2,(R (zp true [26,31,47] [] 0 0 (by decide)) u112 112),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3458,(zp false [5,20,30] [] 0 0 (by decide)),Z3458,Z3458⟩⟩,⟨⟨Z724,(zp true [7,14,62] [] 0 0 (by decide)),Z724,Z724⟩,⟨(R (R Z1674 u92 92) u128 128),(zp true [14,35,59] [] 0 0 (by decide)),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨bk113.2.1.2.1.2.1,(zp true [38,59,62] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3690,(R (zp false [9,29,54] [] 0 0 (by decide)) u30 30),Z3690,Z3690⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [11,31] [16] 1 0 (by decide)),(R (zp false [18,24,29] [] 0 0 (by decide)) u30 30),bk65.2.1.1.1.2.2⟩,⟨Z1018,(R (R (zp true [11,21,22] [] 0 0 (by decide)) u23 23) u87 87),Z1018,Z1018⟩,⟨Z1994,(zp true [21,25,37] [] 0 0 (by decide)),Z1994,Z1994⟩,⟨(R u62 Z2963 62),(zp false [20,33] [46] 0 1 (by decide)),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z300,(zp true [19,37] [32] 0 1 (by decide)),(R (zp false [24,30,39] [] 0 0 (by decide)) u104 104),Z300⟩,⟨(R Z1305 u93 93),(R (R (zp true [13,14,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨bk107.2.1.1.2.1.1,(R (R (R (zp true [22,41,47] [] 0 0 (by decide)) u23 23) u87 87) u112 112),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R Z3262 u128 128),(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z512,(R (zp true [28,31] [32] 0 1 (by decide)) u93 93),Z512,Z512⟩,⟨Z1429,(R (R (zp true [14,19,22] [] 0 0 (by decide)) u23 23) u87 87),Z1429,Z1429⟩,⟨(R Z2457 u16 16),(R (R (zp true [28,31,47] [] 0 0 (by decide)) u93 93) u112 112),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3503,(R (zp false [5,29,57] [] 0 0 (by decide)) u30 30),Z3503,Z3503⟩⟩,⟨⟨Z811,(R (R (R (zp true [7,22,28] [] 0 0 (by decide)) u23 23) u87 87) u93 93),Z811,Z811⟩,⟨Z1771,(zp true [19,21,37] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨Z2662,(zp false [3,53] [46] 0 1 (by decide)),Z2662,Z2662⟩,⟨Z3758,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(m.conC 3 (by decide)),(R (zp false [17,18,39] [] 0 0 (by decide)) u104 104),bk65.1.1.1.1.2.2⟩,⟨Z920,(zp true [7,31,35] [] 0 0 (by decide)),Z920,Z920⟩,⟨Z1856,(zp true [19,25,37] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨bk113.2.2.2.1.1,(zp false [9,20] [40] 1 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z185,(R (zp true [13,37] [16] 1 0 (by decide)) u78 78),(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),Z185⟩,⟨Z1095,(R (R (zp true [11,22,62] [] 0 0 (by decide)) u23 23) u87 87),Z1095,Z1095⟩,⟨Z2058,(R (R (zp true [22,25,26] [] 0 0 (by decide)) u23 23) u87 87),Z2058,Z2058⟩,⟨bk43.2.2.2.2.2.1,(zp false [24,30] [40] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z359,(R (R (zp true [22,25] [16] 1 0 (by decide)) u23 23) u87 87),(R (zp false [29,33,54] [] 0 0 (by decide)) u30 30),Z359⟩,⟨Z1342,(R (R (R (zp true [13,22,37] [] 0 0 (by decide)) u23 23) u78 78) u87 87),Z1342,Z1342⟩,⟨bk107.2.1.1.2.2.2,(R (zp true [25,31,47] [] 0 0 (by decide)) u112 112),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3326,(R (zp false [3,29,51] [] 0 0 (by decide)) u30 30),Z3326,Z3326⟩⟩,⟨⟨Z589,(zp true [35,62] [32] 0 1 (by decide)),Z589,Z589⟩,⟨Z1573,(R (R (zp true [14,22,25] [] 0 0 (by decide)) u23 23) u87 87),Z1573,Z1573⟩,⟨(R u113 Z2521 113),(R (zp true [31,35,47] [] 0 0 (by decide)) u112 112),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3574,(R (R (zp false [6,29,39] [] 0 0 (by decide)) u30 30) u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 61 2 (by decide)),(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),bk1.1.2.2.1.2.1⟩,⟨Z960,(R (R (R (zp true [11,13,22] [] 0 0 (by decide)) u23 23) u78 78) u87 87),Z960,Z960⟩,⟨Z1890,(zp true [19,31,37] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨Z2787,(zp false [17,20] [40] 1 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zp true [14,26] [32] 0 1 (by decide)),(R (R (zp false [23,24,29] [] 0 0 (by decide)) u30 30) u88 88),bk65.2.2.1.1.2.2⟩,⟨Z1131,(R (R (zp true [11,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1131,Z1131⟩,⟨Z2177,(R (R (R (zp true [22,28,31] [] 0 0 (by decide)) u23 23) u87 87) u93 93),Z2177,Z2177⟩,⟨Z3076,(R (zp false [33,39] [46] 0 1 (by decide)) u104 104),Z3076,Z3076⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R (zp true [22,59] [16] 1 0 (by decide)) u23 23) u87 87),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1367,(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u112 112),Z1367,Z1367⟩,⟨bk109.2.1.1.2.2.2,(R (zp true [25,47,62] [] 0 0 (by decide)) u112 112),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3399,(R (R (zp false [5,15,39] [] 0 0 (by decide)) u16 16) u104 104),Z3399,Z3399⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (R (zp true [7,13,22] [] 0 0 (by decide)) u23 23) u78 78) u87 87),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R Z1621 u93 93),(zp true [14,26,59] [] 0 0 (by decide)),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨bk113.1.2.2.2.2.1,(zp true [35,38,41] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3637,(R (R (zp false [9,23,29] [] 0 0 (by decide)) u30 30) u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z88,(zp true [7,59] [16] 1 0 (by decide)),(R (zp false [17,29,54] [] 0 0 (by decide)) u30 30),Z88⟩,⟨Z998,(zp true [11,14,62] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1962,(R (zp true [19,47,59] [] 0 0 (by decide)) u112 112),Z1962,Z1962⟩,⟨Z2893,(R (zp false [18,29] [40] 1 0 (by decide)) u30 30),Z2893,Z2893⟩⟩,⟨⟨Z276,(zp true [19,21] [16] 1 0 (by decide)),(R (R (zp false [23,39,51] [] 0 0 (by decide)) u88 88) u104 104),Z276⟩,⟨(R (R Z1225 u23 23) u56 56),(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨bk43.1.2.1.2.2.1,(R (R (R (zp true [22,35,47] [] 0 0 (by decide)) u23 23) u87 87) u112 112),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u64 (R u62 Z3160 62) 64),(R (zp false [3,9,39] [] 0 0 (by decide)) u104 104),(R u64 (R u62 Z3160 62) 64),(R u64 (R u62 Z3160 62) 64)⟩⟩,⟨⟨Z483,(zp true [26,35] [16] 1 0 (by decide)),Z483,Z483⟩,⟨Z1416,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),Z1416,Z1416⟩,⟨(R u62 bk45.2.1.2.1.2.1 62),(zp true [26,37,59] [] 0 0 (by decide)),(R u62 bk45.2.1.2.1.2.1 62),(R u62 bk45.2.1.2.1.2.1 62)⟩,⟨Z3464,(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),Z3464,Z3464⟩⟩,⟨⟨(R Z749 u16 16),(zp true [7,19,35] [] 0 0 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1678,(zp true [14,38,59] [] 0 0 (by decide)),Z1678,Z1678⟩,⟨bk113.2.1.1.2.2.2,(R (zp true [47,59,62] [] 0 0 (by decide)) u112 112),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3713,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z159,(zp true [11,62] [16] 1 0 (by decide)),(R (R (zp false [18,27,39] [] 0 0 (by decide)) u92 92) u104 104),Z159⟩,⟨(R (R Z1036 u88 88) u92 92),(zp true [11,21,35] [] 0 0 (by decide)),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2017,(R (zp true [21,26,28] [] 0 0 (by decide)) u93 93),Z2017,Z2017⟩,⟨Z2976,(zp false [20,54] [40] 1 0 (by decide)),Z2976,Z2976⟩⟩,⟨⟨(R Z323 u23 23),(zp true [19,62] [32] 0 1 (by decide)),(R (R (zp false [27,29,33] [] 0 0 (by decide)) u30 30) u92 92),(R Z323 u23 23)⟩,⟨Z1310,(R (R (R (zp true [13,19,22] [] 0 0 (by decide)) u23 23) u78 78) u87 87),Z1310,Z1310⟩,⟨bk107.2.1.1.2.1.2,(R (R (R (zp true [22,47,62] [] 0 0 (by decide)) u23 23) u87 87) u112 112),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R u64 (R u62 Z3268 62) 64),(R (zp false [3,20,29] [] 0 0 (by decide)) u30 30),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [28,41] [32] 0 1 (by decide)) u93 93),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1433,(zp true [14,19,35] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk49.1.1.2.1.2.2,(R (R (zp true [28,35,47] [] 0 0 (by decide)) u93 93) u112 112),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3519,(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u88 88),Z3519,Z3519⟩⟩,⟨⟨(R (R Z827 u78 78) u112 112),(R (R (zp true [7,22,41] [] 0 0 (by decide)) u23 23) u87 87),(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,⟨Z1779,(zp true [19,21,59] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨(R u120 Z2667 120),(zp false [5,20] [40] 1 0 (by decide)),(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3763,(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u88 88),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 57 1 (by decide)),(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),bk65.1.1.2.1.1⟩,⟨Z926,(zp true [7,35,37] [] 0 0 (by decide)),Z926,Z926⟩,⟨Z1863,(zp true [19,25,59] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z189,(R (R (zp true [13,47] [32] 0 1 (by decide)) u78 78) u112 112),(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),Z189⟩,⟨Z1101,(zp true [11,25,35] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z2067,(R (R (zp true [22,25,38] [] 0 0 (by decide)) u23 23) u87 87),Z2067,Z2067⟩,⟨bk107.2.2.2.1.2.2,(R (R (zp false [27,29] [46] 0 1 (by decide)) u30 30) u92 92),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z366,(R (R (R (zp true [22,28] [16] 1 0 (by decide)) u23 23) u87 87) u93 93),(R (zp false [29,51,54] [] 0 0 (by decide)) u30 30),Z366⟩,⟨Z1352,(R (R (R (zp true [13,22,59] [] 0 0 (by decide)) u23 23) u78 78) u87 87),Z1352,Z1352⟩,⟨bk45.1.2.2.2.1,(zp true [25,35,59] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3352,(R (zp false [3,33,39] [] 0 0 (by decide)) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z596,(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),Z596,Z596⟩,⟨Z1579,(R (R (R (zp true [14,22,47] [] 0 0 (by decide)) u23 23) u87 87) u112 112),Z1579,Z1579⟩,⟨bk49.1.2.1.2.2.1,(zp true [31,37,59] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3585,(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u30 30),Z3585,Z3585⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(m.conC 6 (by decide)),(zp false [17,24,57] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨(R Z985 u87 87),(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨bk109.1.1.2.2.1,(zp true [19,31,62] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u120 Z2815 120),(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [14,31] [32] 0 1 (by decide)),(R (R (R (zp false [23,27,39] [] 0 0 (by decide)) u88 88) u92 92) u104 104),bk65.2.2.2.1.1⟩,⟨Z1141,(zp true [11,31,37] [] 0 0 (by decide)),Z1141,Z1141⟩,⟨Z2200,(R (R (R (R (zp true [22,28,47] [] 0 0 (by decide)) u23 23) u87 87) u93 93) u112 112),Z2200,Z2200⟩,⟨(R (R Z3100 u92 92) u128 128),(zp false [51,53] [46] 0 1 (by decide)),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [25,31] [16] 1 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1383,(R (R (zp true [13,28,35] [] 0 0 (by decide)) u78 78) u93 93),Z1383,Z1383⟩,⟨bk109.1.2.1.2.2.1,(R (zp true [26,28,37] [] 0 0 (by decide)) u93 93),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3433,(R (zp false [5,17,29] [] 0 0 (by decide)) u30 30),Z3433,Z3433⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [7,13,47] [] 0 0 (by decide)) u78 78) u112 112),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1630,(R (zp true [14,28,38] [] 0 0 (by decide)) u93 93),Z1630,Z1630⟩,⟨bk113.1.2.2.2.2.2,(R (zp true [35,47,62] [] 0 0 (by decide)) u112 112),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3653,(zp false [9,24,57] [] 0 0 (by decide)),Z3653,Z3653⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [11,21] [32] 0 1 (by decide)),(zp false [17,53,57] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z1002,(zp true [11,19,26] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1986,(R (R (zp true [21,22,26] [] 0 0 (by decide)) u23 23) u87 87),Z1986,Z1986⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z286,(zp true [19,25] [32] 0 0 (by decide)),(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),Z286⟩,⟨Z1255,(R (zp true [11,47,62] [] 0 0 (by decide)) u112 112),Z1255,Z1255⟩,⟨bk107.1.2.2.2.2.2,(R (R (zp true [22,37,41] [] 0 0 (by decide)) u23 23) u87 87),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R u64 Z3220 64),(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z499,(zp true [26,41] [16] 1 0 (by decide)),Z499,Z499⟩,⟨Z1421,(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u112 112),Z1421,Z1421⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,⟨Z3489,(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),Z3489,Z3489⟩⟩,⟨⟨Z764,(zp true [7,19,59] [] 0 0 (by decide)),Z764,Z764⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [14,47,59] [] 0 0 (by decide)) u112 112),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2648,(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),Z2648,Z2648⟩,⟨Z3721,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z163,(R (R (R (zp true [13,22] [16] 1 0 (by decide)) u23 23) u78 78) u87 87),(R (R (zp false [18,29,39] [] 0 0 (by decide)) u30 30) u104 104),Z163⟩,⟨(R (R Z1040 u88 88) u92 92),(zp true [11,21,59] [] 0 0 (by decide)),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2038,(R (R (zp true [21,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z2038,Z2038⟩,⟨Z2988,(R (R (zp false [23,27] [46] 0 1 (by decide)) u88 88) u92 92),Z2988,Z2988⟩⟩,⟨⟨Z333,(zp true [21,26] [16] 1 0 (by decide)),(R (R (zp false [27,29,54] [] 0 0 (by decide)) u30 30) u92 92),Z333⟩,⟨Z1317,(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u112 112),Z1317,Z1317⟩,⟨bk43.2.1.2.1.2.1,(R (zp true [25,26,47] [] 0 0 (by decide)) u112 112),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R u64 (R u62 Z3276 62) 64),(R (zp false [3,23,30] [] 0 0 (by decide)) u88 88),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [28,62] [32] 0 1 (by decide)) u93 93),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1439,(zp true [14,19,62] [] 0 0 (by decide)),Z1439,Z1439⟩,⟨bk113.1.1.1.2.1,(R (zp true [28,38,41] [] 0 0 (by decide)) u93 93),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3546,(R (zp false [6,17,29] [] 0 0 (by decide)) u30 30),Z3546,Z3546⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,25,28] [] 0 0 (by decide)) u93 93),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1784,(R (R (R (zp true [19,22,28] [] 0 0 (by decide)) u23 23) u87 87) u93 93),Z1784,Z1784⟩,⟨(R u120 Z2672 120),(R (zp false [5,39] [46] 0 1 (by decide)) u104 104),(R u120 Z2672 120),(R u120 Z2672 120)⟩,⟨Z3793,(R (R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u92 92) u104 104),Z3793,Z3793⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
