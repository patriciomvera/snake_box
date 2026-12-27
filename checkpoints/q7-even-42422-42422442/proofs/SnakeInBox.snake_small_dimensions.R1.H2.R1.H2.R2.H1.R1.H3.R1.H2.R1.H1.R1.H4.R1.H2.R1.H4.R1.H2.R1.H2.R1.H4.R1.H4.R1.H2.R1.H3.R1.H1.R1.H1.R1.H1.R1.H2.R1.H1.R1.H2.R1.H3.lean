import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s35253 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473693) (lf 11811815472) (lf 57349)) (node (lf 57727112241189) (lf 1144021520621748288) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486430125394151096454) (lf 112162400469046) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751488355205487820840) (lf 8560090965708674318344) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 92918464454791) (lf 3457357) (lf 92918464454791) (lf 92918464454791)) (node (lf 130304007577765) (lf 1080943082922737680) (lf 130304007577765) (lf 130304007577765)) (node (lf 131405532717199) (lf 1116994970222805044) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104127393965) (lf 738678309348737038) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 44533509398541) (lf 3473791) (lf 44533509398541) (lf 44533509398541)) (node (lf 1387172460461703188) (lf 1134993975837884446) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1630359) (lf 9371954898024021098554) (lf 1630359) (lf 1630359)) (node (lf 68727329300533) (lf 1044928582776586282) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1279072873453092876) (lf 13691805772) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 69823216705591) (lf 9150422822457658785832) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709958095064) (lf 129757338665068) (lf 123709958095064) (lf 123709958095064)) (node (lf 139105067245757) (lf 11006509092) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1335443) (lf 3227943) (lf 129754318340146) (lf 1335443)) (node (lf 15637749927) (lf 1144026468625399884) (lf 15637749927) (lf 15637749927)) (node (lf 972888033719779464) (lf 109964048269376) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 136905372803273) (lf 738678309214519308) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10403029131) (lf 3408225) (lf 10403029131) (lf 10403029131)) (node (lf 26941055115281) (lf 8265006115321614434320) (lf 26941055115281) (lf 26941055115281)) (node (lf 62127843434513) (lf 1117005965339246644) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192090831) (lf 103364831641620) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 720655664502898824) (lf 819744752982736926) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12282290327) (lf 9371783745845017919518) (lf 12282290327) (lf 12282290327)) (node (lf 761931) (lf 9298086860234290741312) (lf 761931) (lf 761931)) (node (lf 17114800375) (lf 12617777232) (lf 17114800375) (lf 17114800375))) (node (node (lf 8191210140627843104910) (lf 107214597963828) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9371810785588751548574) (lf 9372062974519473537064) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1892547) (lf 1004407182319927344) (lf 1892547) (lf 1892547)) (node (lf 14093884494345342271550) (lf 8707664934791293583398) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 13221568645) (lf 3309875) (lf 130855037943876) (lf 13221568645)) (node (lf 90068884532266470469812234) (lf 6346391609265000529936) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 59928551710733) (lf 138552156323916) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726059) (lf 8560027917512914272268) (lf 15906726059) (lf 15906726059))) (node (node (lf 81000834017446539126980612) (lf 3178861) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132503030833321) (lf 6862945487022662680606) (lf 132503030833321) (lf 132503030833321)) (node (lf 16443449541) (lf 8264979114614571089974) (lf 16443449541) (lf 16443449541)) (node (lf 62129856913489) (lf 97866467393556) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10000416900) (lf 918841537642201128) (lf 10000416900) (lf 10000416900)) (node (lf 11585104749883086422042) (lf 9298275992726942973982) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 2056415) (lf 9371954905720602493000) (lf 2056415) (lf 2056415)) (node (lf 136905775554793) (lf 846768000416923684) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1368227) (lf 139651063988276) (lf 1368227) (lf 1368227)) (node (lf 106115557105825) (lf 1116987273641361452) (lf 106115557105825) (lf 106115557105825)) (node (lf 6778560549) (lf 16376389748) (lf 6778560549) (lf 6778560549)) (node (lf 3285391) (lf 846774597889441834) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355786375) (lf 3375425) (lf 13355786375) (lf 13355786375)) (node (lf 26941055082509) (lf 8855211853688846254096) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960629901) (lf 139654889193596) (lf 130306960629901) (lf 130306960629901)) (node (lf 110016824868412175078228012) (lf 96766418878476) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 113809185431691) (lf 3449251) (lf 113809185431691) (lf 113809185431691)) (node (lf 63225878470707) (lf 100066161770526) (lf 63225878470707) (lf 63225878470707)) (node (lf 680007) (lf 8265006138411358617658) (lf 680007) (lf 680007)) (node (lf 132507124990128) (lf 855774099891798052) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1261056275651919880) (lf 1335348) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 139101174472891) (lf 819747494782468136) (lf 139101174472891) (lf 139101174472891)) (node (lf 1810637) (lf 855758701561626632) (lf 1810637) (lf 1810637)) (node (lf 16980599019) (lf 8560081973902582349860) (lf 16980599019) (lf 16980599019))) (node (node (lf 1368103) (lf 918841538850160698) (lf 1368103) (lf 1368103)) (node (lf 15369576645) (lf 9150593961442522431532) (lf 15369576645) (lf 15369576645)) (node (lf 16040927463) (lf 10738532360) (lf 16040927463) (lf 16040927463)) (node (lf 3326221) (lf 130853293113386) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1106053) (lf 3408159) (lf 9003074054247129382960) (lf 1106053)) (node (lf 26940786647049) (lf 1008916280780783688) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120437257) (lf 136351656640566) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905372803303) (lf 12617580552) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 756683911430455428) (lf 3457359) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 103915460010125) (lf 6863008529720864587792) (lf 103915460010125) (lf 103915460010125)) (node (lf 1071978770998050958) (lf 1080969471201902644) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9298240007368015970476) (lf 90169483231246) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10035389090457605750792) (lf 112163272884259) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 34638307680279) (lf 7527091324072197799966) (lf 34638307680279) (lf 34638307680279)) (node (lf 6510288969) (lf 9372080998813587701818) (lf 6510288969) (lf 6510288969)) (node (lf 16712114419) (lf 801737501433020464) (lf 16712114419) (lf 16712114419))) (node (node (lf 156136825323532) (lf 16107724912) (lf 156136825323532) (lf 156136825323532)) (node (lf 106115691405495) (lf 7527136365566029725736) (lf 106115691405495) (lf 106115691405495)) (node (lf 123709958062240) (lf 1004393987374891044) (lf 123709958062240) (lf 123709958062240)) (node (lf 139104664395965) (lf 129753378816036) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1409359877) (lf 3195179) (lf 12752224318) (lf 1409359877)) (node (lf 128104984289445) (lf 1117015863829921888) (lf 128104984289445) (lf 128104984289445)) (node (lf 1044953874296242312) (lf 131954281152576) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9150666052579048063176) (lf 103364831576076) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11476787339) (lf 3514795) (lf 11476787339) (lf 11476787339)) (node (lf 35737416572945) (lf 8855355968876922372112) (lf 35737416572945) (lf 35737416572945)) (node (lf 62128917192781) (lf 1135030259721961524) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773485263) (lf 846766899831537684) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 792721505079361672) (lf 878307491057238046) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 16711688375) (lf 9150485867354883948574) (lf 16711688375) (lf 16711688375)) (node (lf 680011) (lf 9298167925027583557696) (lf 680011) (lf 680011)) (node (lf 16577880247) (lf 1062953976402378814) (lf 16577880247) (lf 16577880247))) (node (node (lf 123705863954577) (lf 109964249595956) (lf 123705863954577) (lf 123705863954577)) (node (lf 1581121) (lf 102266124582956) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 1044957721042681906) (lf 1990851) (lf 1990851)) (node (lf 140204310388927) (lf 1044926379995037734) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 11074183301) (lf 3522869) (lf 16375513168) (lf 11074183301)) (node (lf 837764100167843978) (lf 6862900443329807499280) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 59928551661581) (lf 136353267253326) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846250155) (lf 91268860657676) (lf 16846250155) (lf 16846250155))) (node (node (lf 112709673787525) (lf 3342701) (lf 112709673787525) (lf 112709673787525)) (node (lf 106114751733905) (lf 8855193846986918133790) (lf 106114751733905) (lf 106114751733905)) (node (lf 16443482261) (lf 8265006136212335362102) (lf 16443482261) (lf 16443482261)) (node (lf 62129722695729) (lf 12617678868) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 188423) (lf 1144006675268616232) (lf 188423) (lf 188423)) (node (lf 103916399648923) (lf 11274715176) (lf 103916399648923) (lf 103916399648923)) (node (lf 2056347) (lf 9372062994310682837068) (lf 2056347) (lf 2056347)) (node (lf 16712114393) (lf 6494019616045590200356) (lf 16712114393) (lf 16712114393))) (node (node (lf 29140078370853) (lf 878307492667850806) (lf 29140078370853) (lf 29140078370853)) (node (lf 565315) (lf 8264961094718503436332) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 9002641686692668473352) (lf 15638241445) (lf 15638241445)) (node (lf 3482023) (lf 103365502173226) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208417415) (lf 3522881) (lf 11208417415) (lf 11208417415)) (node (lf 97318390292645) (lf 105562780467216) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062970472097464460) (lf 927841584031383604) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127639757) (lf 855787292689154060) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 711647915559436422) (lf 3187075) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 133603213631667) (lf 131951999451166) (lf 133603213631667) (lf 133603213631667)) (node (lf 974919) (lf 8265042167208377647162) (lf 974919) (lf 974919)) (node (lf 7852679219) (lf 1098968479770247204) (lf 7852679219) (lf 7852679219))) (node (node (lf 253979) (lf 12215148598) (lf 253979) (lf 253979)) (node (lf 138551351550138) (lf 918826688061014056) (lf 138551351550138) (lf 138551351550138)) (node (lf 778319) (lf 1004393985764278284) (lf 778319) (lf 778319)) (node (lf 17114816699) (lf 846774597486788644) (lf 17114816699) (lf 17114816699))) (node (node (lf 88859811120682653817520134) (lf 1116999922454822970) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15369543813) (lf 12482723892) (lf 15369543813) (lf 15369543813)) (node (lf 16577847527) (lf 8560027915313891016712) (lf 16577847527) (lf 16577847527)) (node (lf 3457297) (lf 97868346441776) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597573) (lf 3522847) (lf 855787295239290930) (lf 1597573)) (node (lf 97318121824421) (lf 1144024267454660680) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135164195684672269221896) (lf 109963645616186) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136904835915945) (lf 9003074032256896827400) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 900812294115631238) (lf 3342673) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 6936768500368374268044) (lf 9371765723749927010320) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750412365) (lf 1008916274136809524) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826572574799) (lf 12617629710) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 88520417992841) (lf 864780748316999696) (lf 88520417992841) (lf 88520417992841)) (node (lf 11437512784544503480342) (lf 9297978755151535980574) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 729161) (lf 9371846814931498893376) (lf 729161) (lf 729161)) (node (lf 16712114405) (lf 1044931881311469616) (lf 16712114405) (lf 16712114405))) (node (node (lf 10551960982613777399822) (lf 16644595832) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140200686117047) (lf 8855355982071061905448) (lf 140200686117047) (lf 140200686117047)) (node (lf 106994141370981130044981282) (lf 1044957720103157796) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1139548161054572732) (lf 93469628776486) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 2483134469) (lf 3178801) (lf 15839232108) (lf 2483134469)) (node (lf 11879653513) (lf 1135030264486920288) (lf 11879653513) (lf 11879653513)) (node (lf 5302214667) (lf 123158724870216) (lf 5302214667) (lf 5302214667)) (node (lf 9150666052579047833768) (lf 1062937482385784844) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1155085) (lf 3228003) (lf 1155085) (lf 1155085)) (node (lf 11215908654132547092496) (lf 9298167898639304491024) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 53331750363153) (lf 1144046255204073524) (lf 53331750363153) (lf 53331750363153)) (node (lf 1080995317913796814) (lf 6494019607249497178132) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10403094675) (lf 1135014319085289502) (lf 10403094675) (lf 10403094675)) (node (lf 136352328237224) (lf 9371864810638310735902) (lf 136352328237224) (lf 136352328237224)) (node (lf 614427) (lf 9372026958916594040896) (lf 614427) (lf 614427)) (node (lf 9372063017957968363702) (lf 127554087092304) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 123158188531870) (lf 131954482479156) (lf 123158188531870) (lf 123158188531870)) (node (lf 175926223028272) (lf 131952938975276) (lf 175926223028272) (lf 175926223028272)) (node (lf 7315726437) (lf 1827004) (lf 7315726437) (lf 7315726437)) (node (lf 1148553160883421374) (lf 134151559610406) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1105927) (lf 3359035) (lf 134155988795496) (lf 1105927)) (node (lf 1053944578863022218) (lf 92368640737296) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100344827939109294114947084) (lf 136354475212896) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930661) (lf 7010528436916257636364) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7527046280383705464964) (lf 3482023) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 864788446778294416) (lf 94568603549726) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 134155184308372) (lf 9150503894947532996662) (lf 134155184308372) (lf 134155184308372)) (node (lf 13577312605488510795824) (lf 129752305074196) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12282159251) (lf 94568939159596) (lf 12282159251) (lf 12282159251)) (node (lf 105015911276699) (lf 109962437656616) (lf 105015911276699) (lf 105015911276699)) (node (lf 8389402717) (lf 9372026976508780085344) (lf 8389402717) (lf 8389402717)) (node (lf 8523849851) (lf 8560054952304818077732) (lf 8523849851) (lf 8523849851))) (node (node (lf 88255274414894044026257412) (lf 927841589735833654) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630403) (lf 9371783753541599313964) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 846758102933078024) (lf 16443547845) (lf 16443547845)) (node (lf 3211529) (lf 8707718980185845383210) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1140924423) (lf 3227973) (lf 1140924423) (lf 1140924423)) (node (lf 103915460059301) (lf 131951059927056) (lf 103915460059301) (lf 103915460059301)) (node (lf 61028331806735) (lf 1135007169977434164) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057823949) (lf 107761535320076) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9346855575561) (lf 3416479) (lf 9346855575561) (lf 9346855575561)) (node (lf 1089971177395601554) (lf 819741997224329246) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1827033) (lf 9150503897146556252218) (lf 1827033) (lf 1827033)) (node (lf 16577880243) (lf 103365234393126) (lf 16577880243) (lf 16577880243))) (node (node (lf 3959676955) (lf 12483584058) (lf 3959676955) (lf 3959676955)) (node (lf 1564735) (lf 1134999473396023336) (lf 1564735) (lf 1564735)) (node (lf 1827023) (lf 14966423564) (lf 1827023) (lf 1827023)) (node (lf 2072701) (lf 1044938478649671716) (lf 2072701) (lf 2072701))) (node (node (lf 819747502366670982) (lf 918841539252813888) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 6912860231) (lf 13825065012) (lf 6912860231) (lf 6912860231)) (node (lf 15503777959) (lf 846770197561163784) (lf 15503777959) (lf 15503777959)) (node (lf 3408153) (lf 1062952877964492848) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1597575) (lf 3309861) (lf 8707746006181656166450) (lf 1597575)) (node (lf 11879653543) (lf 1008918479804039244) (lf 11879653543) (lf 11879653543)) (node (lf 128106595147913) (lf 131953878499386) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789388457) (lf 6493920523659648335884) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 2885804043) (lf 3359067) (lf 2885804043) (lf 2885804043)) (node (lf 8707709974640019669132) (lf 9297996761853464100880) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843434569) (lf 1008918473160097844) (lf 62127843434569) (lf 62127843434569)) (node (lf 13503521126143666995278) (lf 130851414065166) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 97316510998665) (lf 10940039198) (lf 97316510998665) (lf 97316510998665)) (node (lf 16577388723) (lf 7600896314765679738910) (lf 16577388723) (lf 16577388723)) (node (lf 2040025) (lf 9371864829330008408128) (lf 2040025) (lf 2040025)) (node (lf 8523817079) (lf 103366039699506) (lf 8523817079) (lf 8523817079))) (node (node (lf 105014032031895) (lf 17047249022) (lf 105014032031895) (lf 105014032031895)) (node (lf 140200551866527) (lf 9150593959243499175976) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876163) (lf 14966636582) (lf 1876163) (lf 1876163)) (node (lf 2089087) (lf 8707655927592038826022) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630814725) (lf 3162419) (lf 13153992772) (lf 4630814725)) (node (lf 8560081976655523119240) (lf 1144046259834699888) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15772278987) (lf 139651399532616) (lf 15772278987) (lf 15772278987)) (node (lf 7449960491) (lf 6493992581253686394892) (lf 7449960491) (lf 7449960491))) (node (node (lf 3020038157) (lf 3211625) (lf 3020038157) (lf 3020038157)) (node (lf 11216124835161333628944) (lf 9372080975723843518480) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 101553901350691461164236816) (lf 7084387493895012302902) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1974385) (lf 846773496901402644) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 837761900606865448) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 9371954882630858309662) (lf 1531963) (lf 1531963)) (node (lf 1810635) (lf 9298077857433082495048) (lf 1810635) (lf 1810635)) (node (lf 1693419988264583256) (lf 15973220462) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 319523) (lf 138551552344116) (lf 319523) (lf 319523)) (node (lf 12953575601) (lf 837764092583641132) (lf 12953575601) (lf 12953575601)) (node (lf 7852630117) (lf 1099005867393450088) (lf 7852630117) (lf 7852630117)) (node (lf 3195139) (lf 7231916403891613597738) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617368583) (lf 3162431) (lf 2617368583) (lf 2617368583)) (node (lf 59926672416811) (lf 8855193839290336739344) (lf 59926672416811) (lf 59926672416811)) (node (lf 130305886871693) (lf 138554572243056) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792233005) (lf 6567833600744187363340) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1171471) (lf 3252619) (lf 1171471) (lf 1171471)) (node (lf 1080969475564830864) (lf 8264916051025648255006) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 778329) (lf 9150593966940080570422) (lf 778329) (lf 778329)) (node (lf 132507057856689) (lf 765702107344224292) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 819742003734659206) (lf 837764099630121004) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9224227824150619963546) (lf 131952670539816) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1024093) (lf 9372063014101892137072) (lf 1024093) (lf 1024093)) (node (lf 8523833459) (lf 6567833613938326896676) (lf 8523833459) (lf 8523833459))) (node (node (lf 1026915284316102818) (lf 1135014320695902262) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 11953940559313576148996) (lf 7600977387255553949740) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449944167) (lf 792721504474628104) (lf 7449944167) (lf 7449944167)) (node (lf 3178765) (lf 11409162282) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2751602697) (lf 3408201) (lf 2751602697) (lf 2751602697)) (node (lf 130304812884139) (lf 819734300642934800) (lf 130304812884139) (lf 130304812884139)) (node (lf 100949364644900102929465358) (lf 918836583665713204) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057627309) (lf 129751768203276) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 44531361898505) (lf 3359103) (lf 44531361898505) (lf 44531361898505)) (node (lf 64324987412517) (lf 927828389891833886) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827015) (lf 9150512904345811009594) (lf 1827015) (lf 1827015)) (node (lf 68727597867123) (lf 792727003643379754) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12550627475) (lf 13087801408) (lf 12550627475) (lf 12550627475)) (node (lf 35738356211743) (lf 7379535391378320605224) (lf 35738356211743) (lf 35738356211743)) (node (lf 12986944728738600517712) (lf 122606956314666) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1711436586065756252) (lf 8707718976887310499876) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1035927981061849222) (lf 1080971125838446656) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13490512007) (lf 16912449588) (lf 13490512007) (lf 13490512007)) (node (lf 66528037642313) (lf 8560081958509419560968) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522841) (lf 882802289357127728) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 90117) (lf 3490077) (lf 8707908134668730171440) (lf 90117)) (node (lf 26940786663433) (lf 918844288233209928) (lf 26940786663433) (lf 26940786663433)) (node (lf 1646665) (lf 113261912113206) (lf 1646665) (lf 1646665)) (node (lf 108807456308923179341512744) (lf 8707664918298619166728) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 92918464454789) (lf 3539277) (lf 92918464454789) (lf 92918464454789)) (node (lf 103915728511117) (lf 1116971880478572560) (lf 103915728511117) (lf 103915728511117)) (node (lf 131405532684431) (lf 1144016568389681204) (lf 131405532684431) (lf 131405532684431)) (node (lf 9298240007368016167116) (lf 792721504877281294) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 44533509398537) (lf 3506559) (lf 44533509398537) (lf 44533509398537)) (node (lf 1387172460461588500) (lf 1144001175226843166) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 2023575) (lf 9298239979323086733370) (lf 2023575) (lf 2023575)) (node (lf 13724918087124272316468) (lf 1062942981286101034) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 156136825372692) (lf 13826023502) (lf 156136825372692) (lf 156136825372692)) (node (lf 69823216705567) (lf 9297996775047603634216) (lf 69823216705567) (lf 69823216705567)) (node (lf 1013431976714764448) (lf 134155385176180) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 139105067180221) (lf 8781695104366632828964) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1597587) (lf 3309863) (lf 130853829984306) (lf 1597587)) (node (lf 128104447402121) (lf 1008919579315667022) (lf 128104447402121) (lf 128104447402121)) (node (lf 1044945627757707400) (lf 112163071557696) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136905372803241) (lf 747685508469276684) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11476770955) (lf 3440993) (lf 11476770955) (lf 11476770955)) (node (lf 62125695672361) (lf 8855301925681393827856) (lf 62125695672361) (lf 62125695672361)) (node (lf 53331750395977) (lf 1144027563506122804) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735783) (lf 10738630676) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 792713258540826760) (lf 878301993499017246) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 16577388711) (lf 8265006123018195828766) (lf 16577388711) (lf 16577388711)) (node (lf 1007709) (lf 9371873836529263165504) (lf 1007709) (lf 1007709)) (node (lf 16712130791) (lf 129754989854828) (lf 16712130791) (lf 16712130791))) (node (node (lf 8191210140627843072142) (lf 102265520603188) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1144019871287689374) (lf 9372080988917983051816) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1990891) (lf 1044957720908464176) (lf 1990891) (lf 1990891)) (node (lf 115457101795695841518534718) (lf 97867675353126) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10000375941) (lf 3391797) (lf 15570108496) (lf 10000375941)) (node (lf 10994736881380117200906) (lf 86871082516496) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59928820162629) (lf 139651667968076) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846282987) (lf 8707601870102859120652) (lf 16846282987) (lf 16846282987))) (node (node (lf 95117487743115) (lf 3195245) (lf 95117487743115) (lf 95117487743115)) (node (lf 106114751766673) (lf 7084306415907579953182) (lf 106114751766673) (lf 106114751766673)) (node (lf 16443449493) (lf 9150422830154240180278) (lf 16443449493) (lf 16443449493)) (node (lf 62129856913457) (lf 855787293226024980) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1237015) (lf 1008898686447255592) (lf 1237015) (lf 1237015)) (node (lf 105016045559987) (lf 9372062969021915398174) (lf 105016045559987) (lf 105016045559987)) (node (lf 1826971) (lf 8855446073854818779212) (lf 1826971) (lf 1826971)) (node (lf 16712130805) (lf 747687703466000420) (lf 16712130805) (lf 16712130805))) (node (node (lf 1400995) (lf 837769597188259894) (lf 1400995) (lf 1400995)) (node (lf 12953460897) (lf 1135001672419278892) (lf 12953460897) (lf 12953460897)) (node (lf 15906709733) (lf 720652915320127496) (lf 15906709733) (lf 15906709733)) (node (lf 3293443) (lf 8707664936990316838954) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134610055) (lf 3408193) (lf 10134610055) (lf 10134610055)) (node (lf 59926672416805) (lf 9150359758868735950864) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062970472097464516) (lf 837769590141796404) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 110016824881924623227781164) (lf 846774595876175884) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 87420906365063) (lf 3473785) (lf 87420906365063) (lf 87420906365063)) (node (lf 92487031301390908245950482) (lf 102265185058846) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 974931) (lf 8855301948771138011194) (lf 974931) (lf 974931)) (node (lf 132507124957360) (lf 882795697656070180) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 153937533648904) (lf 548916) (lf 153937533648904) (lf 153937533648904)) (node (lf 139100906021037) (lf 837761893560385576) (lf 139100906021037) (lf 139100906021037)) (node (lf 2072797) (lf 1044957718224109576) (lf 2072797) (lf 2072797)) (node (lf 16980598971) (lf 8707655926492527198244) (lf 16980598971) (lf 16980598971))) (node (node (lf 10846928731713944436742) (lf 1008908582051905594) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 13490495621) (lf 9371954890327439704108) (lf 13490495621) (lf 13490495621)) (node (lf 16577798375) (lf 6125057697579801018376) (lf 16577798375) (lf 16577798375)) (node (lf 3162383) (lf 134151828045866) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138821) (lf 3440927) (lf 129754184122416) (lf 1138821)) (node (lf 57727649128485) (lf 1080973874818842696) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259970569) (lf 138550679928886) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404873) (lf 9127460872) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 900799099506311300) (lf 3539279) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130304812884133) (lf 8264961079325340647440) (lf 130304812884133) (lf 130304812884133)) (node (lf 1071978770998018190) (lf 1116998268757737524) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 9298226494919463764140) (lf 846770197963816974) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 79724190736521) (lf 13087408144) (lf 79724190736521) (lf 79724190736521)) (node (lf 65425170161715) (lf 7600878300367170224158) (lf 65425170161715) (lf 65425170161715)) (node (lf 8120967257) (lf 7600959383852160712768) (lf 8120967257) (lf 8120967257)) (node (lf 16980549875) (lf 103365905481776) (lf 16980549875) (lf 16980549875))) (node (node (lf 1302559) (lf 16643981347) (lf 1302559) (lf 1302559)) (node (lf 106115691405471) (lf 8265006128515753967656) (lf 106115691405471) (lf 106115691405471)) (node (lf 843877) (lf 1004399484933111844) (lf 843877) (lf 843877)) (node (lf 139104127525053) (lf 130852890460196) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 2483101701) (lf 3244331) (lf 13154877508) (lf 2483101701)) (node (lf 11342749833) (lf 1117015860944044099) (lf 11342749833) (lf 11342749833)) (node (lf 1663051) (lf 136352327729216) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063144) (lf 855771899526365196) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13624270987) (lf 3539297) (lf 13624270987) (lf 13624270987)) (node (lf 62126769446953) (lf 9150503874056812068880) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750395921) (lf 1144037459110920244) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203773452495) (lf 8707601874500905631764) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3422724115) (lf 918841536971112478) (lf 3422724115) (lf 3422724115)) (node (lf 16711606441) (lf 9298059819944828796958) (lf 16711606441) (lf 16711606441)) (node (lf 1007699) (lf 9371954901322555981888) (lf 1007699) (lf 1007699)) (node (lf 17114783975) (lf 1098982773421408318) (lf 17114783975) (lf 17114783975))) (node (node (lf 123708011454623) (lf 112163272884276) (lf 123708011454623) (lf 123708011454623)) (node (lf 175926223028272) (lf 105564659515436) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990819) (lf 14966734898) (lf 1990819) (lf 1990819)) (node (lf 1148555360443678942) (lf 127554489745446) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 13221666949) (lf 3359031) (lf 9003074085033454960744) (lf 13221666949)) (node (lf 1053944578930204834) (lf 7084261372214724771856) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 100344827939109294114947140) (lf 138552290541646) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15772246187) (lf 6494019602851450667020) (lf 15772246187) (lf 15772246187))) (node (node (lf 112711552868493) (lf 3162479) (lf 112711552868493) (lf 112711552868493)) (node (lf 132504104607913) (lf 9150341752166807830558) (lf 132504104607913) (lf 132504104607913)) (node (lf 16443285653) (lf 8265042165009354391606) (lf 16443285653) (lf 16443285653)) (node (lf 62129722499121) (lf 8707745989688981749780) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 450583) (lf 1144021519011135528) (lf 450583) (lf 450583)) (node (lf 138001394393267) (lf 100066832859176) (lf 138001394393267) (lf 138001394393267)) (node (lf 1126021967398912154) (lf 9298167932724164952142) (lf 1126021967398912154) (lf 1126021967398912154)) (node (lf 16712016089) (lf 6567806592340562624548) (lf 16712016089) (lf 16712016089))) (node (node (lf 55528894341157) (lf 900819991971561526) (lf 55528894341157) (lf 55528894341157)) (node (lf 581699) (lf 9150404810258172526636) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 76974940848136) (lf 16443613413) (lf 16443613413)) (node (lf 3514795) (lf 1044938479052324906) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 13356032135) (lf 13356032135)) (node (lf 103915728511147) (lf 109960827043856) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707854107422429315212) (lf 1008906378532012084) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639725) (lf 1062952875548573708) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 927820697673220230) (lf 3219847) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 133602945163411) (lf 136350046027806) (lf 133602945163411) (lf 133602945163411)) (node (lf 581655) (lf 8855337977568157040698) (lf 581655) (lf 581655)) (node (lf 16577896691) (lf 11007164452) (lf 16577896691) (lf 16577896691))) (node (node (lf 221203) (lf 12214362166) (lf 221203) (lf 221203)) (node (lf 1135012671898730668) (lf 1008898681950601256) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1040479) (lf 122608164110348) (lf 1040479) (lf 1040479)) (node (lf 16846315707) (lf 8707664933691781955620) (lf 16846315707) (lf 16846315707))) (node (node (lf 100616656707719) (lf 1135014320964337722) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412634141899923931268) (lf 12885426228) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 90169080578056) (lf 16040911047) (lf 16040911047)) (node (lf 3522833) (lf 882808892869345328) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1138823) (lf 3178789) (lf 1044938479589195826) (lf 1138823)) (node (lf 11342766245) (lf 1144024269602144328) (lf 11342766245) (lf 11342766245)) (node (lf 99135754527527676485877768) (lf 112162668904506) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108608430249) (lf 129751499767816) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 900812294115631236) (lf 3359063) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 8707709976289488486564) (lf 8264979093723850162192) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843434573) (lf 1080973869248479284) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826438324303) (lf 107761669537806) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 97316511015049) (lf 878307490117713936) (lf 97316511015049) (lf 97316511015049)) (node (lf 12819292339) (lf 9371765731446508404766) (lf 12819292339) (lf 12819292339)) (node (lf 991321) (lf 8265060184905422045248) (lf 991321) (lf 991321)) (node (lf 16980549861) (lf 1062946279820984368) (lf 16980549861) (lf 16980549861))) (node (node (lf 10551960982613777367054) (lf 16912769148) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140200686117023) (lf 9371864816135868874792) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892581) (lf 14966620196) (lf 1892581) (lf 1892581)) (node (lf 1139548160517701820) (lf 846773498109362214) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 4630618117) (lf 3211569) (lf 15973449838) (lf 4630618117)) (node (lf 15637815465) (lf 1144037461594194016) (lf 15637815465) (lf 15637815465)) (node (lf 13893214411) (lf 131954818023496) (lf 13893214411) (lf 13893214411)) (node (lf 9150666052578913616040) (lf 10738565132) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 42332338626571) (lf 3309923) (lf 42332338626571) (lf 42332338626571)) (node (lf 11216124835161333661736) (lf 9371954874934276915216) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 62127843385361) (lf 1135043453861691444) (lf 62127843385361) (lf 62127843385361)) (node (lf 1144046262788374734) (lf 846770198366470164) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 12013707411) (lf 1144021518340046878) (lf 12013707411) (lf 12013707411)) (node (lf 16644571318) (lf 8855446048566051340318) (lf 16644571318) (lf 16644571318)) (node (lf 1007643) (lf 9372062987713613070400) (lf 1007643) (lf 1007643)) (node (lf 2039929) (lf 1310800) (lf 2039929) (lf 2039929))) (node (node (lf 1008911880453079184) (lf 136350381572148) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 21475369008) (lf 138550008840236) (lf 21475369008) (lf 21475369008)) (node (lf 7852597349) (lf 1044957721847988286) (lf 7852597349) (lf 7852597349)) (node (lf 9408965512754617893054) (lf 6567833617236861780010) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1006706695) (lf 3391803) (lf 130857722298476) (lf 1006706695)) (node (lf 1417261) (lf 6862945479326081286160) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114897932) (lf 138553498501216) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930637) (lf 8707628891700623392780) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 918828891648401546) (lf 3539313) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1080969475564863656) (lf 774706000816341022) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 134154915709076) (lf 9371864823832450269238) (lf 134154915709076) (lf 134154915709076)) (node (lf 132507192107241) (lf 130851816718356) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671546503) (lf 107213926858796) (lf 10671546503) (lf 10671546503)) (node (lf 7010609527555859234970) (lf 112161460944936) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 794717) (lf 9298276029010826690656) (lf 794717) (lf 794717)) (node (lf 8389615731) (lf 8707628904894762926116) (lf 8389615731) (lf 8389615731))) (node (node (lf 95119098552453) (lf 1008906383028650038) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663171) (lf 7527172396562072010796) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 8707529810309797806088) (lf 16443547813) (lf 16443547813)) (node (lf 3227913) (lf 104465013653546) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2751537159) (lf 3293509) (lf 2751537159) (lf 2751537159)) (node (lf 95119232770189) (lf 136349106503696) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028197556295) (lf 1144014369366392884) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507057823917) (lf 9395896332) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 26939175854093) (lf 3441021) (lf 26939175854093) (lf 26939175854093)) (node (lf 1089973376418857106) (lf 837756396002246686) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1777863) (lf 9371864826031473524794) (lf 1777863) (lf 1777863)) (node (lf 16846315699) (lf 91270203179046) (lf 16846315699) (lf 16846315699))) (node (node (lf 10671579283) (lf 12482797626) (lf 10671579283) (lf 10671579283)) (node (lf 35738356244535) (lf 1144006672784982056) (lf 35738356244535) (lf 35738356244535)) (node (lf 2089183) (lf 122606285127700) (lf 2089183) (lf 2089183)) (node (lf 68727732084845) (lf 1062952877159186468) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1035927981128999074) (lf 1008911880586788928) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 98531217785703672605851654) (lf 15033172020) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266164902) (lf 93467615510536) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424537) (lf 12617908272) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204363) (lf 3326245) (lf 11946033202) (lf 1204363)) (node (lf 97318121824393) (lf 1080976073842098252) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107668906181) (lf 136351925076026) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835899593) (lf 846758103201513484) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 2885902347) (lf 3391835) (lf 2885902347) (lf 2885902347)) (node (lf 8707709976289488437388) (lf 9371783738148436525072) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523123217) (lf 1117004865827602484) (lf 44535523123217) (lf 44535523123217)) (node (lf 13503584177088541573198) (lf 738678309751390228) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 97317584773261) (lf 13087522846) (lf 97317584773261) (lf 97317584773261)) (node (lf 12819292327) (lf 8264979101420431556638) (lf 12819292327) (lf 12819292327)) (node (lf 15101272265) (lf 8265069192104676802624) (lf 15101272265) (lf 15101272265)) (node (lf 8121147447) (lf 855781796473192498) (lf 8121147447) (lf 8121147447))) (node (node (lf 105014031999119) (lf 100059182432291) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200551833759) (lf 9298167911833444024360) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876131) (lf 122608164356138) (lf 1876131) (lf 1876131)) (node (lf 14093884496544902529118) (lf 9002803832771928522790) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 9463472261) (lf 3195187) (lf 127556503011396) (lf 9463472261)) (node (lf 10994520700901422022666) (lf 1135043458626453624) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 13893197963) (lf 123158993305676) (lf 13893197963) (lf 13893197963)) (node (lf 16040960235) (lf 6567779557548658819084) (lf 16040960235) (lf 16040960235))) (node (node (lf 5167521805) (lf 3228009) (lf 5167521805) (lf 5167521805)) (node (lf 91882494649641645356941328) (lf 92369580261406) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 680003) (lf 7379535399074901999670) (lf 680003) (lf 680003)) (node (lf 62129856946281) (lf 8707655917696434176020) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 172051) (lf 878304193193394216) (lf 172051) (lf 172051)) (node (lf 34638576115755) (lf 9150666011339979096094) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056413) (lf 9371864833728054919240) (lf 2056413) (lf 2056413)) (node (lf 13872496543863466164312) (lf 16375873652) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 352291) (lf 139646432870435) (lf 352291) (lf 352291)) (node (lf 12953575585) (lf 918828887084269612) (lf 12953575585) (lf 12953575585)) (node (lf 7315693637) (lf 15571083368) (lf 7315693637) (lf 7315693637)) (node (lf 3227907) (lf 8707655929791062081578) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9597689991) (lf 3211583) (lf 9597689991) (lf 9597689991)) (node (lf 24741897609229) (lf 9297915697060171284496) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960629957) (lf 139654083887216) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016824881924623630630988) (lf 846773496364531724) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 43432789811215) (lf 3375481) (lf 43432789811215) (lf 43432789811215)) (node (lf 8855301943827363070096) (lf 9150359766565317345310) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 729159) (lf 9298167919530025418806) (lf 729159) (lf 729159)) (node (lf 132507124990184) (lf 792723705108496420) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 153933104447496) (lf 1008900885470511148) (lf 153933104447496) (lf 153933104447496)) (node (lf 9224218816401005428890) (lf 136350717116456) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1843421) (lf 9372081032898448162936) (lf 1843421) (lf 1843421)) (node (lf 8523833403) (lf 846773497975144484) (lf 8523833403) (lf 8523833403))) (node (node (lf 8412490009117514285188) (lf 1144014371850010678) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953940561512599404548) (lf 8265060173910305767468) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047274567) (lf 103364831543304) (lf 7047274567) (lf 7047274567)) (node (lf 3195149) (lf 127554758180906) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4899086345) (lf 3424585) (lf 4899086345) (lf 4899086345)) (node (lf 130303739125901) (lf 837748699420852240) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644900102929432590) (lf 927843783054671924) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127590605) (lf 130851279847436) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 44533509398543) (lf 3383707) (lf 44533509398543) (lf 44533509398543)) (node (lf 64324987412501) (lf 1008893184392462366) (lf 64324987412501) (lf 64324987412501)) (node (lf 2023647) (lf 8855446063959214129210) (lf 2023647) (lf 2023647)) (node (lf 68727329415221) (lf 801734202898137130) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12550627467) (lf 13423370312) (lf 12550627467) (lf 12550627467)) (node (lf 69823350956087) (lf 7527109343968265453608) (lf 69823350956087) (lf 69823350956087)) (node (lf 12986944728738600517712) (lf 122607358967856) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1711436586065690716) (lf 104464611000356) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1384489) (lf 1116998271643877440) (lf 1384489) (lf 1384489)) (node (lf 15503843527) (lf 17046683700) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642281) (lf 8707655911099364409352) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375389) (lf 8707746005082144538672) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 90119) (lf 3522845) (lf 9003056039848619868208) (lf 90119)) (node (lf 57727649128487) (lf 927851487487967304) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259986953) (lf 123157516910646) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751488355205487591464) (lf 97865662087176) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 110510650499205) (lf 3359055) (lf 110510650499205) (lf 110510650499205)) (node (lf 130304812916909) (lf 1134986279256490000) (lf 130304812916909) (lf 130304812916909)) (node (lf 1071978770998051014) (lf 918839882200645684) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9298240007368016167084) (lf 10738581518) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10035389073414974177288) (lf 3539327) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1499191) (lf 6863008537417445982238) (lf 1499191) (lf 1499191)) (node (lf 1108007568620961942) (lf 9372026955618059157562) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 13724936101522781798452) (lf 1098971778305130538) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 156136825372684) (lf 15033720928) (lf 156136825372684) (lf 156136825372684)) (node (lf 69823216672799) (lf 9371783751342576058408) (lf 69823216672799) (lf 69823216672799)) (node (lf 1013431976714764448) (lf 1310803) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 139104664527069) (lf 127554355527716) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 7158066364012550996100) (lf 3326247) (lf 134152364916786) (lf 7158066364012550996100)) (node (lf 11879653541) (lf 1080987068958376032) (lf 11879653541) (lf 11879653541)) (node (lf 8560262138234951729288) (lf 113262583201856) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789159081) (lf 765699906978791436) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 13624254603) (lf 3473761) (lf 13624254603) (lf 13624254603)) (node (lf 62126769446957) (lf 7527172381168909221904) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843418185) (lf 1080987063388209204) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192058063) (lf 6272631656766815633428) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 792721505079378060) (lf 837759151492251678) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 9076653868811560468630) (lf 9298023791147809767454) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761883) (lf 8855446067257749012544) (lf 761883) (lf 761883)) (node (lf 16712130743) (lf 134153036365940) (lf 16712130743) (lf 16712130743))) (node (node (lf 8191210140077751713934) (lf 105564055535668) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1144019871287656606) (lf 11543150636) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1925315) (lf 11811840048) (lf 1925315) (lf 1925315)) (node (lf 140204578889967) (lf 12617826342) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 11074117765) (lf 3424565) (lf 15838576720) (lf 11074117765)) (node (lf 102815948431499) (lf 711647909451644944) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535388872717) (lf 123159127523406) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 90169349013516) (lf 16040943819) (lf 16040943819))) (node (node (lf 112709673787531) (lf 3244397) (lf 112709673787531) (lf 112709673787531)) (node (lf 132504104607917) (lf 7379454321087469649950) (lf 132504104607917) (lf 132504104607917)) (node (lf 16443482309) (lf 9297996782744185028662) (lf 16443482309) (lf 16443482309)) (node (lf 62129856716849) (lf 1044938477575929876) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 188435) (lf 1080956277062393896) (lf 188435) (lf 188435)) (node (lf 105016045559979) (lf 9372080983420424912926) (lf 105016045559979) (lf 105016045559979)) (node (lf 2056395) (lf 9298167931624653324364) (lf 2056395) (lf 2056395)) (node (lf 16712130793) (lf 8560036937906308562980) (lf 16712130793) (lf 16712130793))) (node (node (lf 1466531) (lf 878304194132918326) (lf 1466531) (lf 1466531)) (node (lf 869299194305052832) (lf 1144008871808237612) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16443580645) (lf 6567671468958578475016) (lf 16443580645) (lf 16443580645)) (node (lf 3326211) (lf 97867943788586) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208351879) (lf 3440961) (lf 11208351879) (lf 11208351879)) (node (lf 59926672416781) (lf 9664102416) (lf 59926672416781) (lf 59926672416781)) (node (lf 990904631520952460) (lf 900819985864507444) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104396091627) (lf 8707664920497642422284) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 113809185431687) (lf 3506553) (lf 113809185431687) (lf 113809185431687)) (node (lf 92487031319405306755432466) (lf 105563719991326) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 778311) (lf 9150449853951027707962) (lf 778311) (lf 778311)) (node (lf 132506990739632) (lf 90170691551268) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 153937533632520) (lf 1597492) (lf 153937533632520) (lf 153937533632520)) (node (lf 139101174472877) (lf 864783491727261736) (lf 139101174472877) (lf 139101174472877)) (node (lf 16980353229) (lf 14966390792) (lf 16980353229) (lf 16980353229)) (node (lf 17114816755) (lf 9002803831672416895012) (lf 17114816755) (lf 17114816755))) (node (node (lf 10847144912192706764834) (lf 1008913531397734458) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 15369609413) (lf 9372062976718496792620) (lf 15369609413) (lf 15369609413)) (node (lf 15638257863) (lf 6493992579054663139336) (lf 15638257863) (lf 15638257863)) (node (lf 3293455) (lf 8560090987698906873904) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1204357) (lf 3473695) (lf 130853695766576) (lf 1204357)) (node (lf 57727112224777) (lf 1117002671837872200) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874249) (lf 139650191573046) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789404841) (lf 9003056017858387312648) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7379454313395251101828) (lf 3211601) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130303739076749) (lf 9150404794865009737744) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092016033906830) (lf 1144019866924613684) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298240007367613317292) (lf 93468018163726) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 88520417992845) (lf 107212047810576) (lf 88520417992845) (lf 88520417992845)) (node (lf 11437512784544503578646) (lf 8264961087021922041886) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 794713) (lf 8265042170506912530496) (lf 794713) (lf 794713)) (node (lf 139104933028069) (lf 855780696961564720) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10551960965571011592206) (lf 16644333688) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140200686117051) (lf 8855301938875533361192) (lf 140200686117051) (lf 140200686117051)) (node (lf 876645) (lf 122608164306980) (lf 876645) (lf 876645)) (node (lf 1139548161054703836) (lf 134151425392676) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 4630585349) (lf 3309867) (lf 1540176) (lf 4630585349)) (node (lf 15637749925) (lf 1117015865977405536) (lf 15637749925) (lf 15637749925)) (node (lf 5302231115) (lf 138551351017536) (lf 5302231115) (lf 5302231115)) (node (lf 8855486620552901755048) (lf 882793497290637324) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11476885643) (lf 3162467) (lf 11476885643) (lf 11476885643)) (node (lf 62125695639569) (lf 8855446040869469945872) (lf 62125695639569) (lf 62125695639569)) (node (lf 62127843418129) (lf 1117024657037197364) (lf 62127843418129) (lf 62127843418129)) (node (lf 9372026984762366017742) (lf 90169885884436) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 82814444134824463330082835) (lf 1008895937332641822) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16711688361) (lf 9371846796239801221150) (lf 16711688361) (lf 16711688361)) (node (lf 679963) (lf 9150666030031676768320) (lf 679963) (lf 679963)) (node (lf 17114783927) (lf 12751994942) (lf 17114783927) (lf 17114783927))) (node (node (lf 123708011454609) (lf 123156241842228) (lf 123708011454609) (lf 123708011454609)) (node (lf 21475369022) (lf 112161729380396) (lf 21475369022) (lf 21475369022)) (node (lf 8929278100447367282850) (lf 1540179) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1148555360443547838) (lf 9003074048749571244070) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 13221798021) (lf 3408183) (lf 129757942218856) (lf 13221798021)) (node (lf 1053936882281627786) (lf 9150296708473952649232) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100344237589254090412032012) (lf 139651802185806) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 6567806579146423091212) (lf 1941613) (lf 1941613))) (node (node (lf 774698310208405636) (lf 3342703) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 132503030800529) (lf 9297915704756752678942) (lf 132503030800529) (lf 132503030800529)) (node (lf 134155184308420) (lf 9371846809433940754486) (lf 134155184308420) (lf 134155184308420)) (node (lf 62129454063665) (lf 9932767252) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3691241495) (lf 11544059948) (lf 3691241495) (lf 3691241495)) (node (lf 103916399583387) (lf 102265856147496) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810525) (lf 9150666047623862812768) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933528) (lf 846770199440212004) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88255274378863047984037892) (lf 918834390481076278) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 614467) (lf 7527109346167288709164) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 720654014831771656) (lf 15906676933) (lf 15906676933)) (node (lf 3547567) (lf 1062952877561839658) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7305658333200028598407) (lf 3178821) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318390292621) (lf 113259361976336) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062970472097415308) (lf 1080963973643681844) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 130307900154029) (lf 12617613324) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 927828394254614662) (lf 3375485) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 837769598262853778) (lf 138549069316126) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 974871) (lf 9150485882748046737466) (lf 974871) (lf 974871)) (node (lf 16846332147) (lf 765703206855852070) (lf 16846332147) (lf 16846332147))) (node (node (lf 221195) (lf 13087719478) (lf 221195) (lf 221195)) (node (lf 138551150198956) (lf 1080956277062271016) (lf 138551150198956) (lf 138551150198956)) (node (lf 778271) (lf 1004410478438940684) (lf 778271) (lf 778271)) (node (lf 16846250171) (lf 97867541135396) (lf 16846250171) (lf 16846250171))) (node (node (lf 127005875314855) (lf 1144021520219095098) (lf 127005875314855) (lf 127005875314855)) (node (lf 1630279) (lf 13422362676) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 6494001586253917896712) (lf 16040911015) (lf 16040911015)) (node (lf 3358995) (lf 103365904826416) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 1098981675117740082) (lf 1204359)) (node (lf 92919941079177) (lf 927853686511222860) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485861384) (lf 113262180548666) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136905372803301) (lf 134149546344456) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1006739467) (lf 3424599) (lf 1006739467) (lf 1006739467)) (node (lf 8707655931444491223180) (lf 8855274904083629555728) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535523155985) (lf 1117002666804314164) (lf 44535523155985) (lf 44535523155985)) (node (lf 69826438291535) (lf 9530114062) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 97317584773263) (lf 1008913528579162128) (lf 97317584773263) (lf 97317584773263)) (node (lf 12282388647) (lf 7379535385880762466334) (lf 12282388647) (lf 12282388647)) (node (lf 1843417) (lf 8855355995265201438784) (lf 1843417) (lf 1843417)) (node (lf 1135043461982863588) (lf 1098975076840013872) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 88521357582479) (lf 16913031292) (lf 88521357582479) (lf 88521357582479)) (node (lf 105015911309471) (lf 8855364989270316662824) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925349) (lf 1004399485067329574) (lf 1925349) (lf 1925349)) (node (lf 9335178535360133824700) (lf 792724799251415078) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2483200005) (lf 3244337) (lf 16376103028) (lf 2483200005)) (node (lf 128104984289417) (lf 1144037463741677664) (lf 128104984289417) (lf 128104984289417)) (node (lf 15772262603) (lf 136352864600136) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 6125057699778824273932) (lf 7449976939) (lf 7449976939))) (node (node (lf 3020005387) (lf 3342691) (lf 3020005387) (lf 3020005387)) (node (lf 11216124826914660876304) (lf 9298239956233342550032) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62128917192721) (lf 1144050653250650164) (lf 62128917192721) (lf 62128917192721)) (node (lf 1144046262788341966) (lf 8707628896098669903892) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 12013723795) (lf 11275624488) (lf 12013723795) (lf 12013723795)) (node (lf 16644489384) (lf 9150593953745941037086) (lf 16644489384) (lf 16644489384)) (node (lf 104576584825608356753915930) (lf 9372081002112122585152) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13872496543863466164312) (lf 15570567272) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 123158188531856) (lf 136352529055796) (lf 123158188531856) (lf 123158188531856)) (node (lf 12953575613) (lf 139649520484396) (lf 12953575613) (lf 12953575613)) (node (lf 7047258181) (lf 13154017348) (lf 7047258181) (lf 7047258181)) (node (lf 3162371) (lf 846773498377797674) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617319431) (lf 3440955) (lf 134156257230956) (lf 2617319431)) (node (lf 26941055131685) (lf 7084306408210998558736) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871749) (lf 139653010145376) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930605) (lf 9002776796880513089548) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 918828891447050372) (lf 3178869) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1080961228892078224) (lf 6862963501421172195358) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 134155184144532) (lf 9150512902146787754038) (lf 134155184144532) (lf 134155184144532)) (node (lf 132507192107185) (lf 134150351650836) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12282224791) (lf 819749701120606252) (lf 12282224791) (lf 12282224791)) (node (lf 9224227824150620029098) (lf 113260972589096) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389369933) (lf 9372063005305799114848) (lf 8389369933) (lf 8389369933)) (node (lf 8389615723) (lf 9002776810074652622884) (lf 8389615723) (lf 8389615723))) (node (node (lf 125905692598437) (lf 1008913531129298998) (lf 125905692598437) (lf 125905692598437)) (node (lf 1613893) (lf 7600959372857044434988) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 738678308946083848) (lf 15369543845) (lf 15369543845)) (node (lf 3293449) (lf 8707746001783609655338) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4899020807) (lf 3342661) (lf 4899020807) (lf 4899020807)) (node (lf 130303739125925) (lf 138548129792016) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929465414) (lf 864793387331960884) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091597) (lf 127552744914956) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 44531361898509) (lf 3506557) (lf 44531361898509) (lf 44531361898509)) (node (lf 8929061901273685835922) (lf 900806791724957726) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2023641) (lf 8265069188806141919290) (lf 2023641) (lf 2023641)) (node (lf 1126035163149394098) (lf 1044926383753330726) (lf 1126035163149394098) (lf 1126035163149394098))) (node (node (lf 10671579275) (lf 13087752250) (lf 10671579275) (lf 10671579275)) (node (lf 35738356244511) (lf 8264961092519480180776) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826975) (lf 14966489108) (lf 1826975) (lf 1826975)) (node (lf 14020088513050675347548) (lf 1098981674178215972) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1035920284480454790) (lf 1008913531800387648) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893181639) (lf 16107044916) (lf 13893181639) (lf 13893181639)) (node (lf 1908841) (lf 6567833598545164107784) (lf 1908841) (lf 1908841)) (node (lf 3473689) (lf 8707718983484380266544) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1335435) (lf 3162407) (lf 8707908135768241799218) (lf 1335435)) (node (lf 128104984289447) (lf 1117004870861127756) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595131529) (lf 138550948364346) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835899561) (lf 8707529812508821061644) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5033517067) (lf 3318163) (lf 5033517067) (lf 5033517067)) (node (lf 1450033) (lf 7379562399781945344016) (lf 1450033) (lf 1450033)) (node (lf 62128917192783) (lf 1135019264605519924) (lf 62128917192783) (lf 62128917192783)) (node (lf 13503584177088541540430) (lf 765699907515662356) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 97317584773257) (lf 86864908541982) (lf 97317584773257) (lf 97317584773257)) (node (lf 12819292311) (lf 8855274911780210950174) (lf 12819292311) (lf 12819292311)) (node (lf 16711950553) (lf 8855365002464456196160) (lf 16711950553) (lf 16711950553)) (node (lf 8523800631) (lf 11946688562) (lf 8523800631) (lf 8523800631))) (node (node (lf 8191075032088930599054) (lf 100066497314868) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 864796144299327646) (lf 9371954888128416448552) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1925351) (lf 14966669354) (lf 1925351) (lf 1925351)) (node (lf 14093884496544902398014) (lf 96768163708966) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 10000343173) (lf 3227955) (lf 9003074065242245660740) (lf 10000343173)) (node (lf 10994736881380184383522) (lf 1144050655733727352) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8634004080183119200394) (lf 131955086458956) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846266603) (lf 846766899294666764) (lf 16846266603) (lf 16846266603))) (node (node (lf 42334217707533) (lf 3309929) (lf 42334217707533) (lf 42334217707533)) (node (lf 106114751766697) (lf 756691602306826270) (lf 106114751766697) (lf 106114751766697)) (node (lf 942163) (lf 7527109351664846848054) (lf 942163) (lf 942163)) (node (lf 62129856946257) (lf 96766955749396) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 172037) (lf 864783498371137576) (lf 172037) (lf 172037)) (node (lf 11585104751532957909018) (lf 9298239963929923944478) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1810587) (lf 8855446071655795523656) (lf 1810587) (lf 1810587)) (node (lf 1693419988264484952) (lf 6272640672762163413028) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 417827) (lf 139648916504628) (lf 417827) (lf 417827)) (node (lf 12953559217) (lf 1008900880973856812) (lf 12953559217) (lf 12953559217)) (node (lf 7315693605) (lf 15839518828) (lf 7315693605) (lf 7315693605)) (node (lf 3252619) (lf 9002803834970951778346) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10134560903) (lf 3326271) (lf 10134560903) (lf 10134560903)) (node (lf 59926403964965) (lf 774698304234946576) (lf 59926403964965) (lf 59926403964965)) (node (lf 121509793800333) (lf 138555109113976) (lf 121509793800333) (lf 121509793800333)) (node (lf 110016824881924623630630956) (lf 7010555458514021908492) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9961593089371192508422) (lf 3408249) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1466419) (lf 9371720695450234617886) (lf 1466419) (lf 1466419)) (node (lf 974937) (lf 9371954895824997842998) (lf 974937) (lf 974937)) (node (lf 1085498367919587504) (lf 801730904363253796) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1261056275651919880) (lf 1116987276527599660) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 9224227823600260169882) (lf 138549740404776) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101305037) (lf 1004392885984198664) (lf 15101305037) (lf 15101305037)) (node (lf 17114833147) (lf 7010555471708161441828) (lf 17114833147) (lf 17114833147))) (node (node (lf 1026913085091496068) (lf 1144021519950659638) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13758963909) (lf 9150503889449974857772) (lf 13758963909) (lf 13758963909)) (node (lf 7047274535) (lf 87970057682952) (lf 7047274535) (lf 7047274535)) (node (lf 3244301) (lf 9003074050948594499626) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4899282953) (lf 3457353) (lf 4899282953) (lf 4899282953)) (node (lf 103915728511141) (lf 900799095143563280) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364644899552838074382) (lf 1008908577555300404) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127590573) (lf 134149814779916) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 26939175837705) (lf 3408255) (lf 26939175837705) (lf 26939175837705)) (node (lf 64324987297813) (lf 1080950779504132126) (lf 64324987297813) (lf 64324987297813)) (node (lf 1826967) (lf 9150593969139103825978) (lf 1826967) (lf 1826967)) (node (lf 68727597867109) (lf 103365502828586) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 837756402512576650) (lf 13690830883) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823350956063) (lf 8264979106917989695528) (lf 69823350956063) (lf 69823350956063)) (node (lf 1585320401457348696) (lf 122607493185586) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1711436585663037532) (lf 107763145932836) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 26940786663461) (lf 1135014321366990912) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893165191) (lf 102266795671606) (lf 13893165191) (lf 13893165191)) (node (lf 62129453998121) (lf 9002803816279254106120) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391773) (lf 107763951239216) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359007) (lf 127555160834096) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 1008916278633300040) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874309) (lf 131953610063926) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205353373736) (lf 855787292420718600) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 110512261177481) (lf 3440975) (lf 110512261177481) (lf 110512261177481)) (node (lf 130304007577741) (lf 1143993478645448720) (lf 130304007577741) (lf 130304007577741)) (node (lf 999912930287337614) (lf 1008911876090232884) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8855504637150434525356) (lf 846766899428884494) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10035389090457605750796) (lf 107214597963811) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 34638307680295) (lf 7379517371482252951582) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777753) (lf 9372062984415078187066) (lf 1777753) (lf 1777753)) (node (lf 139104933028083) (lf 11409817642) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1279072873453092876) (lf 15033983072) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 11732417495893935570974) (lf 7379562412976084877352) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 123709958095008) (lf 1826976) (lf 123709958095008) (lf 123709958095008)) (node (lf 139104664527037) (lf 9003074047650059616292) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 872488965) (lf 3162411) (lf 1062953978281427006) (lf 872488965)) (node (lf 97318121808009) (lf 1117015860944044067) (lf 97318121808009) (lf 97318121808009)) (node (lf 1044953874296258696) (lf 123158187999296) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 136904835670185) (lf 792721504743063564) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10403045515) (lf 3490145) (lf 10403045515) (lf 10403045515)) (node (lf 62125695672337) (lf 8265060158517142978576) (lf 62125695672337) (lf 62125695672337)) (node (lf 44535388905489) (lf 1117015860944044084) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203907735759) (lf 6493992585651732906004) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 792721505079378056) (lf 878304192522305566) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 12953510057) (lf 8855337962174994251806) (lf 12953510057) (lf 12953510057)) (node (lf 778267) (lf 9150593972437638709312) (lf 778267) (lf 778267)) (node (lf 17114783987) (lf 1540256) (lf 17114783987) (lf 17114783987))) (node (node (lf 106113677910161) (lf 107215269134388) (lf 106113677910161) (lf 106113677910161)) (node (lf 1144019321196298398) (lf 100067101294636) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1925283) (lf 14966718512) (lf 1925283) (lf 1925283)) (node (lf 140204578824383) (lf 107763280150566) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 13221601413) (lf 3506485) (lf 15972810832) (lf 13221601413)) (node (lf 129205167038635) (lf 6715326490739862650896) (lf 129205167038635) (lf 129205167038635)) (node (lf 59928820162573) (lf 131955220676686) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 7231871351402665394188) (lf 16040943787) (lf 16040943787))) (node (node (lf 95117487743109) (lf 3309933) (lf 95117487743109) (lf 95117487743109)) (node (lf 132503030833297) (lf 8264898036627138740254) (lf 132503030833297) (lf 132503030833297)) (node (lf 14832672917) (lf 9371783759039157452854) (lf 14832672917) (lf 14832672917)) (node (lf 62129722695761) (lf 1098981673104474132) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 253975) (lf 1080971124227833896) (lf 253975) (lf 253975)) (node (lf 103916399648939) (lf 94569274638376) (lf 103916399648939) (lf 103916399648939)) (node (lf 1663131) (lf 9371954907919625748556) (lf 1663131) (lf 1663131)) (node (lf 16712114409) (lf 91270471270436) (lf 16712114409) (lf 16712114409))) (node (node (lf 1351717) (lf 864791194952532022) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 6863008545114027376684) (lf 1597507) (lf 1597507)) (node (lf 15638241477) (lf 846753704886501384) (lf 15638241477) (lf 15638241477)) (node (lf 3350935) (lf 882808892466692138) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3506497) (lf 13355835527) (lf 13355835527)) (node (lf 59926403915789) (lf 100065222246416) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062962225558880396) (lf 918834384642424884) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057873069) (lf 97865930522636) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 113810124972175) (lf 3539321) (lf 113810124972175) (lf 113810124972175)) (node (lf 102816619585683) (lf 123155906297886) (lf 102816619585683) (lf 102816619585683)) (node (lf 778263) (lf 7600959380553625829434) (lf 778263) (lf 778263)) (node (lf 1990771) (lf 1062939682751217700) (lf 1990771) (lf 1990771))) (node (node (lf 1269787) (lf 12214255651) (lf 1269787) (lf 1269787)) (node (lf 105565801365676) (lf 900812289283096616) (lf 105565801365676) (lf 105565801365676)) (node (lf 794719) (lf 122606285062156) (lf 794719) (lf 794719)) (node (lf 17114816747) (lf 96768029491236) (lf 17114816747) (lf 17114816747))) (node (node (lf 10847144904496058220550) (lf 1116994973108994106) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13758931077) (lf 12214255668) (lf 13758931077) (lf 13758931077)) (node (lf 15638257831) (lf 846766899026231304) (lf 15638257831) (lf 15638257831)) (node (lf 3326223) (lf 8707664940288851722288) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1335429) (lf 3490079) (lf 134152230699056) (lf 1335429)) (node (lf 57727649128457) (lf 1135017070347386952) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527527676485877828) (lf 105565599039546) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136904835915977) (lf 127552476479496) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 900812293645844612) (lf 3244369) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 130304812884109) (lf 9297978747454954586128) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523156041) (lf 918844280247222324) (lf 44535523156041) (lf 44535523156041)) (node (lf 1957999) (lf 846773496498749454) (lf 1957999) (lf 1957999))) (node (node (lf 97316511015053) (lf 878301992559493136) (lf 97316511015053) (lf 97316511015053)) (node (lf 11437512780695877238806) (lf 9150404802561591132190) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8120901705) (lf 8855337980866691924032) (lf 8120901705) (lf 8120901705)) (node (lf 16980582645) (lf 882802294725836848) (lf 16980582645) (lf 16980582645))) (node (node (lf 10551960982613777399830) (lf 16643981379) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115691372703) (lf 9150449844055423057960) (lf 106115691372703) (lf 106115691372703)) (node (lf 876647) (lf 1004407181514620964) (lf 876647) (lf 876647)) (node (lf 1139548161054703804) (lf 846770199574429734) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1409392645) (lf 3326251) (lf 15570796648) (lf 1409392645)) (node (lf 128104447385737) (lf 1135030262339436640) (lf 128104447385737) (lf 128104447385737)) (node (lf 7181295691) (lf 139650862661696) (lf 7181295691) (lf 7181295691)) (node (lf 9150634525732254580904) (lf 1044923083876270092) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13624500363) (lf 3195235) (lf 13624500363) (lf 13624500363)) (node (lf 62126769446929) (lf 9150593946049359642640) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192777) (lf 1135039055815114804) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144046262788374758) (lf 8707610881700160389140) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10134659219) (lf 1008913529518686238) (lf 10134659219) (lf 10134659219)) (node (lf 12886393000) (lf 8265060166213724373022) (lf 12886393000) (lf 12886393000)) (node (lf 1007691) (lf 9298239982621621616704) (lf 1007691) (lf 1007691)) (node (lf 16577781943) (lf 13154648132) (lf 16577781943) (lf 16577781943))) (node (node (lf 123156108132496) (lf 123158389325876) (lf 123156108132496) (lf 123156108132496)) (node (lf 175926223028272) (lf 123156845821996) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 1540191) (lf 1876069) (lf 1876069)) (node (lf 1148555359906676926) (lf 129753513033766) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 7231862348606289805445) (lf 3424567) (lf 130857453863016) (lf 7231862348606289805445)) (node (lf 8633913990596238000266) (lf 9297870661063897497616) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100344827885064449117683724) (lf 131956428636256) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792478797) (lf 846770197829599244) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 918813498284261508) (lf 3457393) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 132504104607889) (lf 9371702681051725103134) (lf 132504104607889) (lf 132504104607889)) (node (lf 120960776175764) (lf 8265060179407863906358) (lf 120960776175764) (lf 120960776175764)) (node (lf 13577312605488510992464) (lf 8707908119275567382548) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10671546515) (lf 13087637548) (lf 10671546515) (lf 10671546515)) (node (lf 138001394393259) (lf 105564391079976) (lf 138001394393259) (lf 138001394393259)) (node (lf 6510321741) (lf 9298240000213807661152) (lf 6510321741) (lf 6510321741)) (node (lf 2056315) (lf 7010528450110397169700) (lf 2056315) (lf 2056315))) (node (node (lf 88255274414891845003001860) (lf 918841538581725238) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1614019) (lf 8264979109117012951084) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 846754804398145544) (lf 15906676901) (lf 15906676901)) (node (lf 3178761) (lf 12617859114) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1122313) (lf 3195205) (lf 1122313) (lf 1122313)) (node (lf 130304007577771) (lf 123154966773776) (lf 130304007577771) (lf 130304007577771)) (node (lf 1695823) (lf 1116992771199516724) (lf 1695823) (lf 1695823)) (node (lf 139104396091621) (lf 104463000387596) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1187857) (lf 3391869) (lf 1187857) (lf 1187857)) (node (lf 1089973376620322978) (lf 139648580960286) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 103367511432038938879508502) (lf 8265060181606887161914) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16443662515) (lf 792724804620124198) (lf 16443662515) (lf 16443662515))) (node (node (lf 483355) (lf 12482723875) (lf 483355) (lf 483355)) (node (lf 138551351550124) (lf 1116985074618105896) (lf 138551351550124) (lf 138551351550124)) (node (lf 1843423) (lf 1044957718492545036) (lf 1843423) (lf 1843423)) (node (lf 9372081034555501134010) (lf 855787294299766820) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 127004935774343) (lf 900827140743299136) (lf 127004935774343) (lf 127004935774343)) (node (lf 5302198343) (lf 13690830900) (lf 5302198343) (lf 5302198343)) (node (lf 16577781927) (lf 8560036922513145774088) (lf 16577781927) (lf 16577781927)) (node (lf 3375385) (lf 1044938479454978096) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335431) (lf 3227941) (lf 12617924658) (lf 1335431)) (node (lf 128104447402149) (lf 1008918477656555596) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147973) (lf 123157785346106) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789388489) (lf 846754804666581004) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 2885787659) (lf 3490135) (lf 2885787659) (lf 2885787659)) (node (lf 8707709976289488486540) (lf 9150422809263519252496) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750412361) (lf 1144024264971190324) (lf 53331750412361) (lf 53331750412361)) (node (lf 13503584177088541573222) (lf 129751902421006) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 88520417976457) (lf 1135014318145765392) (lf 88520417976457) (lf 88520417976457)) (node (lf 12282388631) (lf 7527109338470707314718) (lf 12282388631) (lf 12282388631)) (node (lf 1777865) (lf 9298077853035035983936) (lf 1777865) (lf 1777865)) (node (lf 2023543) (lf 11812470832) (lf 2023543) (lf 2023543))) (node (node (lf 105014166282391) (lf 17046986878) (lf 105014166282391) (lf 105014166282391)) (node (lf 140200551866551) (lf 8855446054063609479208) (lf 140200551866551) (lf 140200551866551)) (node (lf 1990885) (lf 1044957720237375526) (lf 1990885) (lf 1990885)) (node (lf 1139544861982818492) (lf 8560081975002093977638) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 4630683653) (lf 3309873) (lf 129755123646526) (lf 4630683653)) (node (lf 15637749897) (lf 1135039060579942512) (lf 15637749897) (lf 15637749897)) (node (lf 13758980235) (lf 138551887888456) (lf 13758980235) (lf 13758980235)) (node (lf 7315742763) (lf 6272631652368769122316) (lf 7315742763) (lf 7315742763))) (node (node (lf 5167489035) (lf 3178857) (lf 5167489035) (lf 5167489035)) (node (lf 11216124835161333661712) (lf 9372062961325334003728) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 101553901283135817486237712) (lf 1144052852273938484) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1144045712696983758) (lf 93468420816916) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12013756563) (lf 13087604776) (lf 12013756563) (lf 12013756563)) (node (lf 16644571304) (lf 9298167906335885885470) (lf 16644571304) (lf 16644571304)) (node (lf 1827037) (lf 8265060189303468556360) (lf 1827037) (lf 1827037)) (node (lf 1693419988264583272) (lf 15839002732) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 303139) (lf 138549404860468) (lf 303139) (lf 303139)) (node (lf 106115691421873) (lf 819749693805723692) (lf 106115691421873) (lf 106115691421873)) (node (lf 7047258149) (lf 680016) (lf 7047258149) (lf 7047258149)) (node (lf 3187075) (lf 7010555475006696325162) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764803079) (lf 3506491) (lf 134156391448686) (lf 4764803079)) (node (lf 26941055131661) (lf 7527028265980833103888) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 136355548954736) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722466349) (lf 93467883945996) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 918828891648401540) (lf 3195253) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1080969475564863632) (lf 7527046288075924013086) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 729171) (lf 9371873831031705026614) (lf 729171) (lf 729171)) (node (lf 132507192074417) (lf 747687708834709540) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12282159239) (lf 878301994438541356) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150620029082) (lf 123156577386536) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 761933) (lf 9372081019704308629600) (lf 761933) (lf 761933)) (node (lf 8389615675) (lf 93469494558756) (lf 8389615675) (lf 8389615675))) (node (node (lf 774711505958748292) (lf 1116999922186387510) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 97926681079912863791333380) (lf 8265042159511796252716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 765699906710355976) (lf 1892455) (lf 1892455)) (node (lf 3326217) (lf 107763548586026) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1140924421) (lf 3162439) (lf 1140924421) (lf 1140924421)) (node (lf 103915460059277) (lf 139647641436176) (lf 103915460059277) (lf 103915460059277)) (node (lf 100948774286038799349235726) (lf 900822184887795764) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091565) (lf 9003074034455920082956) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 26939175854089) (lf 3539325) (lf 26939175854089) (lf 26939175854089)) (node (lf 29140480991253) (lf 918821190502875166) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777815) (lf 8855364999165921312826) (lf 1777815) (lf 1777815)) (node (lf 2007157) (lf 11141382182) (lf 2007157) (lf 2007157))) (node (node (lf 12550660251) (lf 12886237248) (lf 12550660251) (lf 12550660251)) (node (lf 69823350956091) (lf 9371765736944066543656) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843297) (lf 122606553661476) (lf 1843297) (lf 1843297)) (node (lf 1711436586065756268) (lf 12617809956) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 8486322021408760414342) (lf 1080969471201927232) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15503794375) (lf 16643981364) (lf 15503794375) (lf 15503794375)) (node (lf 66527500755017) (lf 846773496096096264) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490073) (lf 104465416306736) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1597579) (lf 3211559) (lf 127555295051826) (lf 1597579)) (node (lf 11342766217) (lf 1135019269370642508) (lf 11342766217) (lf 11342766217)) (node (lf 1044953874296258756) (lf 139650460008506) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 128108474212521) (lf 81373255860236) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9597722763) (lf 3375457) (lf 9597722763) (lf 9597722763)) (node (lf 35737416605737) (lf 7527136352371890192400) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750412305) (lf 1144026463994478644) (lf 53331750412305) (lf 53331750412305)) (node (lf 140203907735787) (lf 792721505279934484) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 6493974569610265067656) (lf 86865915314206) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16577454263) (lf 9150422816960100646942) (lf 16577454263) (lf 16577454263)) (node (lf 16711885001) (lf 9150512907644345892928) (lf 16711885001) (lf 16711885001)) (node (lf 16712130803) (lf 107764757299268) (lf 16712130803) (lf 16712130803))) (node (node (lf 8191210140627843104918) (lf 100060054863924) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1144019871287689398) (lf 9298239969427482083368) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1990887) (lf 122608164405296) (lf 1990887) (lf 1990887)) (node (lf 14093884496544365527102) (lf 846774597621006374) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 11074084997) (lf 3277107) (lf 129755526299716) (lf 11074084997)) (node (lf 10994736873683535806474) (lf 1144052856904466556) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1679437) (lf 136353133035596) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 7010501415318493364236) (lf 15906726091) (lf 15906726091))) (node (node (lf 5167751181) (lf 3342697) (lf 5167751181) (lf 5167751181)) (node (lf 97318390276241) (lf 6715371534432717832222) (lf 97318390276241) (lf 97318390276241)) (node (lf 679955) (lf 7600896327959819272246) (lf 679955) (lf 679955)) (node (lf 62129856946225) (lf 846774596413046804) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 434197) (lf 900827139132686376) (lf 434197) (lf 434197)) (node (lf 11585104751532957843482) (lf 9372026940224896368670) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1827019) (lf 9298167929425630068808) (lf 1827019) (lf 1827019)) (node (lf 1693419988130267224) (lf 6494001601647080685604) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1351843) (lf 139646432993332) (lf 1351843) (lf 1351843)) (node (lf 12953559201) (lf 1080958476085526572) (lf 12953559201) (lf 12953559201)) (node (lf 7852564549) (lf 15973736558) (lf 7852564549) (lf 7852564549)) (node (lf 3260675) (lf 96768432144426) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 11208302727) (lf 11208302727)) (node (lf 59926403964941) (lf 6862963493724590800912) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886822541) (lf 139654620758136) (lf 130305886822541) (lf 130305886822541)) (node (lf 110016382146554406048989228) (lf 8707655913298387664908) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 87420906365067) (lf 3424633) (lf 87420906365067) (lf 87420906365067)) (node (lf 32439284441139) (lf 10603626526) (lf 32439284441139) (lf 32439284441139)) (node (lf 729111) (lf 9372080996614564446262) (lf 729111) (lf 729111)) (node (lf 1085498367919587504) (lf 103365100175396) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 153937533648916) (lf 426019) (lf 153937533648916) (lf 153937533648916)) (node (lf 106115557187757) (lf 139649252048936) (lf 106115557187757) (lf 106115557187757)) (node (lf 16980386013) (lf 1004399483054063624) (lf 16980386013) (lf 16980386013)) (node (lf 16980599027) (lf 792723699739787300) (lf 16980599027) (lf 16980599027))) (node (node (lf 1026915284114751620) (lf 864793393975787578) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713432342661) (lf 8265069181109560524844) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927719) (lf 1062937482117349384) (lf 7449927719) (lf 7449927719)) (node (lf 3293453) (lf 129753781469226) (lf 3293453) (lf 3293453)))) (node (node (node (lf 79791760605864921497911300) (lf 3391821) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318390243469) (lf 1008885487811067920) (lf 97318390243469) (lf 97318390243469)) (node (lf 113813078204559) (lf 1080966172666970164) (lf 113813078204559) (lf 113813078204559)) (node (lf 130307497500845) (lf 846758103335731214) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 44531361882121) (lf 3441023) (lf 44531361882121) (lf 44531361882121)) (node (lf 1387137825643986964) (lf 1116979577059967006) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 2023623) (lf 9298167921729048674362) (lf 2023623) (lf 2023623)) (node (lf 68727597867061) (lf 882798996190953514) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 156132396138508) (lf 13690830915) (lf 156132396138508) (lf 156132396138508)) (node (lf 34638576148511) (lf 8855274917277769089064) (lf 34638576148511) (lf 34638576148511)) (node (lf 1585320401457315920) (lf 122608298491966) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 139105067245805) (lf 1044925280483409956) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 22542605918217) (lf 1144019869408149568) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503777927) (lf 105565330604086) (lf 15503777927) (lf 15503777927)) (node (lf 66527500509225) (lf 96766150443016) (lf 66527500509225) (lf 66527500509225)) (node (lf 3440925) (lf 1044931877553176624) (lf 3440925) (lf 3440925)))))))
set_option maxRecDepth 524288 in
private def p35253 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15ac8ce51cb8aea0e3c8e4c155033d471e2be889f11f6467640388f9233923f62b588fc8b0b15bc2c251c582ea037c0ce51c3875a229c8e0c8a910cd46fe44f91bd91f623e28ddc7632373159433a8792a36f15ac38e837b0f3946d62b5871d070a1e728d9c39502aa41ca8cfd19f100546c631086e2a35f14342be45858a32156c2c251ad8f3a46ae47c88fb235321841d648fd8aa245fc47e88ef09ba23c4450857ca34f0fd421351a5a1321de28d1c8f111dd46862b6837502e2063a8cfc8a911ea1de243cc8f110f123f62b5875122fe1e7447788f111f946760c784ed0f39466e3b48721233315cc1c687aca32f17843d551958ef215f484cd09911dd464e39085730c1216b43b3869f0f554646388918f8c0e16b2386c7070e1a16b28c6c8a9101d462e84d81828ffb23c43fe51898abe16128c3c8a7115223928c2c37920d6460e1d69181900e23ec430517f8ea21de28bec16920d645ee0c19179900e45de47d87fa8d1b15bc34641cd807207328bac56107ba133a8b9c51302c545c605190bc903b01fc40e88e90f9d17be2f885ef0a0945be32386aea2db1da48b5c72d0f5944f689986ef004616b2889c1c10be2444a888c1c122220c8c28285f1227944460e081f306621c8c88851698b46169c09b82f2a2cf118406a516583862234562824ca2c7010c06a516191ca1fde45487f6a2bf170c315515d8b8a18aa8adc5c7214e18ba8acc5c30d0d455e08780cca26f0a3c89b51558c82028c13d824ea17f42fc40a51538f0e172c34551518bda1aba06bc0ad0a95034e069800b01ad453e28f850488db17b4323846d03f14536320824aa28707148a1514b8ba21c528a4c6392281451e2f3821d21dd1f2e27984f50f9545162f086aea28704cc8645141813208fa89fc55b09a144f603581f4a27702a41265139879211241ed51378086035482f836ea26b152c052845701a944ce0e286ef05e121ce44e8872a2630354897c45908c2152a896c3bd050a44ae3c3836ea25308640fb5127826644960218140a24709b40518248a24318dc330511f8bc616b288cc6bb223144761fc802487b30f241ec511b902a42fc15951198c6a197288bc5170a094456369862ca22701ac0fb51118be2141245dc8d91175443e0bd817900491f6e47587daa21b20ac3de90b48f6b1ed4003510b80ca09342ce81f8a21303cc158510782f20d5a882c81d11d2440e41882b08f731ee4003419b833603a2880c5d90d86180287fc6490a9543f646c88c4a0bf1e2c3c180a49073438415c45bf879216fc1ed47f9837e417a22dc45b08aa152a3e6c8e910711e5e0b187cd0ff11e3e3c7853b0f2d43ee0358504a1f3178431650f78bc218aa87ac65d056643ce85f88c2a1e306fc022828903ad1ede31b81bb0f6d43be03281f4a1971f6c85fc8eb10651ede04b84490f6d42de0df90be919306fc85b47b78cbe23043db90ca8f8f1f1c46450ed91d22072875c097089242ec12050e9837e01342ea81dc9043230432f47bd8f7a208245ac5910f8e22d2873c3d100ce120c2f58400a1cb18f431f854aa1c70acc870c81d11d220c286fc01b048a0bca86ec1bf0ba61bbc0ef800d05e1436e3778714a1b3207c414c8eb1051433e10881bf21b2076c2c98595219d4366004800b03ea1674126483f8c8209323e0c7c1107d435e5d582cb168d435641387d8a1a70f3c02685d507d5434628c84d2904f23a4413483b903e23ac41d50cf83ea11b6009824c88cf11b429c84668fbf22743ef50cd91b221c2865c827047d432637782f2a18f06fc02685d503b54316462881791b2205a861c64b015e093a860c1330dde0d1c17950bf8ba61bbc179800d03bd22c63de88b10b2142f6323824ca177197c85cc82711d2230285bc2ed05de00342cb81de8d1b156c28a85828d131a242ca868ca16b06ec02c81e6a16723ec40350b18b9a1e32762ca8300f63252594cf7105fa3b12593c0550bba079a562c0af0a95238e2d686a50d0d21f62f6863b0d6d1f2e2b787ab0a8a1212319c633158a2ca42fd8b268f93238c47287c90f9621f43fb841309d60582857c8d110f918ce3198acb0bf22b22319c5fd0bfe2cea318c6330b2618c2856c56f0a2a14126f4c20503fa37a2855c56f0a3a1612849c571212542a6051826d0199429e20d84170a09429632386b0a1471db43b585aca14341e40d2909f82ea0092214c3f707f207e2211c42909e6108a303c6450c86152a302c6070b16181284ec553030215ec84dc7fd213323c44504f0f885a1132771cee3044a3c3a84bce21044a389a273c4ed09ce1e7284ac57107ea10cc243509387ea122a848c3f50ade121a847c7690f5d42362b7855d0b01422e3b18794a1131da437982f28d6b191c12846b38d6a1674359508782c6421640388fb0fdd420e3ce9081901e22a4481507f82de0cf283ec64b0a9522361a680ad049d12e620483d709720d5643788eb11190d4e1aa854906a541ee2ec86390d3141e60a78173034941de334867b0b5941d605d8106a0d715b40b4906a8cfb19ac33e85aca0e705dc0cf507185be0c32837c2df060141b62898738a0d70de48335069833e05cc0a05067829a063a832c54f09561132831c567096a14342bf45798a1a15e2052c0a1014a152a830c5a70b2a417e02481dea0bb04cc178505b836e073282cc043019d) (ReplayFast.packedGroup 6 0x70c44641d9837e07620edc1bf03b5075e0df81d683ef07040fb41f9838207e2124c1c30491160e2b7858283eb07040fa41f3838207ca0f8c1c103e110f61e9843c87d70f3c1f544878ae2121a2c4c56f0b1110061e8840084a3070c128424b8386092a127c1c3049d09360e1824c891315c424444858ae21212245c571091512362b8848c8f6715cc3d947ab8ae61eaa3d7c5730f5d0bce0e282f285eb071417a42f1838a0bc2176c1c505d90bbe0e282eea0bb071482e41a38aea068a0cec575033941ce2ba9072833f15d40cf41a18aea06823d6c5730f591ec62b987b0a4b30e5492c526f8eba49ba921c3912485470639391c0a2ab070c8aa51478382451a861c1c32185433e13490cea0f315d483c41a58aea0692975c3f70a094ba60a585798a1a159c0b1920d0af14b9e21984688f2f1e5c45551fb828e47ea972c51f0c421d32971c03b01114b861cd91c8a5a315443a8871925a149c63899270a32f1cac8cb52df8e261c2c8e652dd8eba45aa94cc665247149d62b883f50a0947162ba91c4a1fb159c93a4871a1fa21c28d7c55923b9229e0b4920690f30fbc787841110f221fa3f9c567235e229c45188a911c223943f99298a3a3159c8e852db81be038c01252998a2601f42ff9298a5b3029c0be457d8ace15f2968c50b25a14b5e3ab9194a5ab476c0ad516182c6458439e52d38e321d442ac86ff25a346843bc529b8ada4a6a8cec1bf23394b3e09c815aa59b04e426852cb8ec21d7c2d652c98e321cf243dc8e110f54b1e906815aa58719bc961480590d62012962c15b23b2477294cd29902c54b0e33285aca58317d437151df8eb60ddc8ef84dd23594afe2478bdaa47f15ac3ad923ea57b1cf446d88f991f615ac47c879ca57715bc8c451df8aa6159c1bb91de907b236441e52b9a30e1cf295bc75b0ad60e0438e879ca56b154c3ad92b382de0e0c8e3d1c709be4ac626e9082a55f1d6c1c09220a55b15cc35387ab0f5e1cb41ce52ab8a161d6c1c191c6a3e715d41fa91f2a5531c6c39e516b8aea0e6c8b552a78aea1a9c07387ab09fe122a952c0c900494a8e05d8184a54302ec2558e72a53f13348f783e10d0d4a7609f928307654a6e0a3818e901f15b4407529989da1cf294bc7fd10c54a5631d9238a427146490952638a1a154c0b4814724c54a4e2a981690ada0df440383ac8f87001c44e87c2a523154c0b492118ada4842947c35302f642f60e190bca51b051c0af528b80f2058a944c1390305419e2b6838520cd45b62b9916ca15f42bc3fa47eb90d61faa442c51d0b0315bc2c0483f91f622120b2c1c3107d056e0b284df02b54a1e3a691c123254a16299852303054a0e0af9281a416219293fc8690765492e2b3924a919f2344467527d8aca19d43c6527b8a961e3490b8675087949e639186090e9949de282874d0c42100293ac14b241d49ce2b2878ca4e30f84266526f8ae61c843d6526d82ce060a909c70f242549ae1bd91e0a4d3229c45488670765492e8e19228a30715b48c151a18e7223be92588eea3030dd40a383ad23024682933d1a310c549962ac9263827e4864930d1d902bd497e1c190838ad6420a92ec13f0dfe4936289924ca35b15ac8d6525b8ea2495a92cc57502aa05dc0d252578dfe465292ac16f2431494e219854aa4a31c2c2d6524f886648ca912c5670aa21d44912524d82be458439c524b91e22372924c803115223d2923c757248b1bfc3bc441388261cd2841d083031d490e396922f8ae648ba920c53b0a7a0d5a8d9c575236545b61cb916ca47f1c641bb91ac901f203c0c751c98a7a14dc8e445878ade161a8cac5670a1615448ca523d861a0cf4426c84d10a723c4429484b91f6212a91dd1bd11b5224e47d889309dd48e6393872b0b5948de29991b4a46b15bc28d858090d321ac434488991a22222919c67508d148c68328531030948be3ae87aca45b01ec0b152078ada0e14903522b8dfe1ce2914c50b0aa615f2913c5670e361d6c1c092258f3a46fc2be522386e60eb2910c2df20fd487e2ba839920e54876287921b8bf21cf2209c4e9082548161b09204a43304fc0c1415d80f6057290bc6650ec21e328cec5c903b145de0b487510706060c8bb919ca42b15d490a52078ea2481c8335215871641ca909c56309a147462a991ae900f218443388fb1152201c45391d1031d48468d781471156063c408c86b1021213e470884ea41f154c28691af02be4836451920b91c21fca904c7230e3e16b2903d0812369460e8c1818ea3571d448d552058ec61e42901c4ef0fde23ec449520190c2219c47d88a9100e229c0c785250af946ae1bd91ab236d0eae43083aaa3c315ac2a991e0a3ff0be477551fd8ae60e4c0cf85490f5947ee286856702e2475c0c751f98ece1d942d651f78086050400d80d4a3831d9437a480f901e47041d751f58ae61da41cc87b2a3e7039c24351f18ac213428f7c3dd099947b62198464a3d7170c34251e9816206128f3c1850162047a8f2c8a9114d456631d86d322b1478e09982eca3c314348efd1c30af947760b78182a3b7060c8ecc7fd0fe145ee0b4814722f6063a8ebd08502bd024e0a391a0812302440048092a32718548c951158bc2170c88a51d581a6474e05d8e6ca3a3137c2be51cf8eae1de2808c2df2021473634f86a30b59471e2b591c6a33b)) (q (ReplayFast.packedGroup 6 0x215a9fec07902b54fee2b2867508c54fe625580bb164d4f169e2815aa7ef147c310841ea7eb1f0c40c905aa7e722843fe939ea7e323d440188e8a7df04fc84e400790ea001a9f6c0450199235e05488d6a7d7170c3c753e9916a01c4003518ba31647429f3d1af27cb426c8e853e38dee4f8644d92eea7bf028c12653dda46e227a971c05f25c54f6e1e9854aa7b322ac3f58108a7af1a9c24253d58dee48129e9c5e123f14f4632580af04994f3e02281dea79b1c6439c53cb8b2a09329e4c6130c3e16b29e3c5cb0c7616b29e2c079168d4f0e3b48356a78317ec39f538981b64e2423c53bf81b606329bcc17126f14ef603c92e88d5721d440d46a98d561aa42d653bb8b9a0faa833c16920cd4ee60b4818ea76f100428247c58f8a23929dac59f0e2941ce1b89072a767426c2be53b191ca4ebe8f2857ca75b1bb438a53ab8cea19bc1f553a9813e03329d3c7690f654e961fa8484a7472284985c7fd23464c2a9d0c52f08a14e7e0b48182a53319bc94c539d885a14d29cdc71f0de94e6633a86e4a72f0fbc914539580ca07e2410c59110414e4e3ae93918e421eaa987c16703493cc617486f49de71c74987461d8c3a16b2772cf311de60804772538f911222929c6c49124514e2e1bf817125e94e26298818ca70f0dc43d65385a37a20fc3a886910f3613a423d53838c761a1a9c0c4ff09194d3e05d934ea6ff0e6c0cf537d87ba45da9bdc68f0f354de61c1929a82c3052c0b05377808e0faa9bac4ed0af14dce281819e882321ec20853398a221bdc26a83d5267210429b8c54508d54dbe0f6872f0be54db6058846aa6d71f0c41b536980b6022a9b3c75126a71c649a9536587324d7a9b1c08b26c300540a0535f8ed21eb29aec88910194d6e965854aa6b31d443cd535782be4d562768738a6a71a443cd5351808200ec233534f8aae1ff443f81810a6211329a6c04301994d2e21a85aca0ef41dc21a8462a69314bc3cd5347814a034291bd0b3237a48dc83351298a2a44a2969c51325a54d1644e88b8a6871d449a0c7190f354cfe0bb81a4a67b006c0a0533b815242f298fc385263e46d299cc4eb02c54cde2758410a66b193436853338e321e72966c6f725994cc6303848108794cbe1fa8486a65b49e49658790a657052c0b153298e324892993c3ef08ed104e2fc8412a64b10d42a55323859a021c3128129024e108c0239321813e035288cc15722314c7e481918d03254c760a3816903194c6e2a9857d02d24c6644f90b303194c560439314a62f46fc2be53158a3e189c8d35313914215ea988c14f00494c3e3a8879ca61b06740bb839ea6174a143bc53098ca61b42983c5d107d542fe82d90bf05754c162168476a60714c423b53018b6e416a97fc5ed03f14bf63e18894a5f71cb43d652ad8ab2473a207c89b081e4ab41ea86f709a94be602692f78baa077a96fd1870afd4ab62fc873e881f21ec44d85f9081e13a439e52aba5be1eaa914c42d08e9489e3fe88e8a41f154c979520180960faa3ddc7bb0181464621984868f771eec3ee517b91c61b8a8bbc3f5083d459e047914d807a0104267406180c214128a0c3e5099944f637b91398272134a894c55b0b0144660a88024a2171c248c848e38c76238a875c5bb21d512e61e484b8a1bf4a9c95650a18ab245da84ec567241d41a62b392008adb15b48bd48078ace201a3e4c5110f9137a62ba90a0964f159c84e48fb8aea41a2478c171255523ae285922691d3156490c48e1838a44f23dbc25f0f6d07362e081cc91bf15648bf48d98ace48a246bc1c3221523462d89118919b070c8a648cb83724502461c5bb227122fe147916691670704894446d838611b2457c2031bd122a600e90de90d7081c59341918ada06420f1c1b903c515fe2b3857e85c706f417142e5837a0b920f3c1b903cd07960dc81e4847f06ec11f423b837608ea120c1bb048108f60dd823c848706ec12143d787920f5a1edc3c907b507460db81d088ef15a423b479d8ad61e720c6c56d0319064e2b681928f3f15ac3cf479b8ad61e6a3d1c56b0f4511f62b4847c88f715a423d44758ad211d223cc56908f1073e0db81ce909321ac42447c591521f12401c8a910051eee46c87ba8fa723643e9487791d621da3dcc8eb0f7122b647588d690df23ac437481591d6205244ec8eb1185220646888808fd323443f444ef91c213ba44dc8e111bd211647088448fdb23c43f6487f91e221fa421c8f1108514d647d8534825b23ec096485191f6214242fc85f1199226642f88be9123217c448487590be21d23f2c89d0fc91f5644e87d48b2323a42c843f391d20fca3dac8e90f69225e47488ca90b323a442c47e391d21f8a2c8c8ad0b212256459859090ef22bc2c84535913214d23f6c89b0a6913be44a84ee8f8b225c27743f390ee0fca096c7ed0259001e3e280068f7f1efc00347bb8f76001a92fc75b02e2497a0f4c1b903d14bd60a6818f8ada063a979c50d0af7159c2bd52f18dde04d418b82f0a3df145c2b091ee8f4315ac3d052ef8e3641b2938c56324e1465e2b99196a5db06b42c351e3838a478a8c4c573231116fe01b85bea29306ec8a4513b838644ea877c1c121dd45c60e19170a19307148644429838210a2852c5ed2149423e2b9908ea113071484446b583861ad20efc1bf03bd07760df81dc911b) (q (ReplayFast.packedGroup 6 0x1cf42d9842709de0f2c2ed8057080a01fc3e787d10fae0fcc3da88ad113205b421886030fda4d9c3ac8704884f32741d4852b097a1e6c6d28427106a20f43de844c884f1b0c15c41cfa2522fcca7294db039e50645fd41cf8d3e44a45f994650aa25394a6d814d0e36142c2be889f114642cc44d920b27161ce4a7086f70272519c1b8921b25be14ec8f887af22522fcca72850b29b61c6c0a694650aa215f4451920b02c6227c859946706e21a7c9c5921b25be14ec3d684ff113601bc39e85f517de53c40e784a9081a109c64954f1a8ca1dc415e83c30d122e9432c8f36a43713d428b87ad0ed231fc90d8c76839f536c8948bf329ca142c38d814d28ca15442be88a32416058c44f90b310965384a3383710272226c39e85f50e721be437e86f7271614ec3d684f50e4e1cac26983cf039e06fc2ea804d0b5a077c3238be906be3ca20e7c06f00524e2c0a681fb04720784187812b05ca1f3440981cf1f011a7e8948bf328ca1544a7294db029a1c6c28582cb29e653d42bd889f1142228c859884b10fe226c9058c9d0e721cf437b86fd0df253c4a70853b0272519c1b887ad0f5e13d434f84d317de258c4b0896524720f8403a8beca9eb1c6c285857d1146226c39e85f50dc61a9c5f7849117e153ce28585610afa53c60a6889f114642cc96f938b09ea519c1b887ad29db1da45f4546597f25194a76912929df47445f95419829a1c6c285838527bb50649ee857ca9db536c44f94eba166519c1c28bfaa8cb536c0a694e522522fcca3294e991464742a32c56311364b7c97784f50dee519294cc79325321e42a6dc32717cd50d61b89290a5bf226c90594daa437142c25792df2435505628b91ef22ea1bdc09c9414993b06e40de830e97872f0c32a865317752f0e64e8657178517dea1a88a080eb17dc03a54e78a2e469aa72c32d17ed14a62948474a9c715442bd4ca1895612d4258849f193632b464a8ca126fb189428b937ca15f07140e183531345105628985f900f6058c8578414a9c3144c0af54db8a26536c97754df8a5e11d2a6ed36717e1536e966815ea9b346f43cd54cb8a2a156ca6486ef20ba532aa0ac71b2829535e37794d58b961c52a63c4cd298e1342a69c3bf0b05534617786f30de21eb2a67c7690f5a1c9c1788357299b05dc0d754cb8e2a174426754c989a2133409994c780960502794c53b0a7a0d62715ce2b1dc2225479454c5a5964eb2901c5ef03f1129e05d84a7020935862b4814b0e36144c1f7807b28ba35849014de9a0f2530c0d28de90a8e0ff424354c38a02054c24394c188760092a5fc48b091214042a381a4a97b145c8ba54bb8c7e10f2a5cc517084d52de12686470c821b82a5ac56328ca13d426852ab8086011c267509fa92e427a94cc75d25324aaa96dc5c30471427e96d909ea9674dcca37922f099e13443b283e90e29427ea4b81a30342054c84f54b1a4721ec2a18c0830102009244ac0452861193e04f80ea889b0b94435830e816f14342be40758946154428685670af2057c014840500ea102c4498529097e1134225864f016e22528ccc769233152be0438126a95b180ca55c899103552a60d3838b0789529e0bb81a0a94b13dc2808424a9474bbc8c3d18723a152861fe80e5090d527e1318f4ea93b2bdc2488af8a89b021ca26549b9e323a8417b8edea9331c6c95752258e3a4892a4bc173029e067aa4ac6ab07ad524e0a79214a9231ce4477877ca91f051c84e548d82964982a45c60300fe1f5445e548991424742a43c14b27dd498609f855324c24952a42c42d08f1520e3fe8188a903144c9ab547f8dee4932a3ec6770f2551ee3b18356a8f315143d754778296051c578542182965082988c153262151963ae9464a8eb4dcc2c1947389ea51c627b91fc8f8b1f1439e484990920c029b9c53d0a760e4c9b9946f87261eb2a36c13f1d4550063269400a8d713d43d645878aba161aa34c55f0b0d519e0b4929aa8cb1e441da922ea8c7194ca30c7570ef5517e28d8588a8bb144c03d932aa8b701bc21054598b461a1aa2bc43d0a95515637f92d6a8a7154495751d7829a475c97a501ba092406c17c8f80a8a3205c3ee544f8cb21deaa26c62508454abe37f92aea89719dc14d5445a88a5134a258fb4a89b09541308e4ea897096c72d54459eb651147a6544984aa098c7e6544784ba3fc2a22c2571c79395612a82611ca9510e0978158a8830124a1fc5d303bd50f633b8292a877051c8eb929aa47748ec39e5439a37e15eaa1bc5e50bc61412a1ac87f08a14fae2e293eaa86706ec12a81cca83b40d480b82f91eed3c96a0e8f2491f323e42bd54318b9e0a340ef542f828e052c639839315e150b60a5815ea857461c2bd54298e321c6c66e54278a26226c905873d09da057aa12c00b0499508e3b1879328360d6aa10c147161d507e04c823aa83b3c6417c8edea83709ec0b253cb81464f2aa0cc5250a46420aa0bc2bd053550560a5924c90932124473541389ee067a957d1a1248d21360a582df07021c74957884d061920a64148832816f02dc3e1541182de503e2ac8184a81b12d4979540b8a164eca9cfc553273d41a61bc814d20d20eb29f9c55327e62362a04c7c70cbd42e685c823ea80f209c11f5405827e057aa01c7fd0309500634786dca4bf1c640a3925e91f323e444f53ff9006) (ReplayFast.packedGroup 6 0x1ec84e813900ae073ca5186f7097a13bc26984f7030112f6a51850d23a2228c905814b02c601ec84e8139114221fc3fe8af50a2e505425e8af689df44a45f9800729461bdc0a5909d027214348e888a32416058c02b84ef09ee47c438280b9017603f45dd82bd1e2d1c168948bf3000e528c37b814b213a04e427784f723e2015c28691d11146482c0b180750af1187e02384048af338cc0698047057a033c78b809f01ee3a12277d12917e6015c003850d23a2228c905814b02c601eca5186f7213a04e40c084d10a7a109c0cf4405813e033a0c0d2150aa613d428b8c7711d647f464b4007a2522fcc8e888a110fe1ff42a98057039e0cb41938c6f15e2060430f8c67017610142a991d11142228c4cd899f0c3e319c003813911561fac44d84ef0a7a158c638870518ca01ec253857901b2050c0ce4705a3a2228c905889b0a1a145c26986f70e7e1ce496b85f509da318c0b1921500de5292003c0bb0ffa001c9a7461fa3a2228c905887b1136154c286861e830312d425584b1093e31b46338c6526fa31a202bc1cf22522fcc196832707860eec02b8c6f15e2069c53c8181096a12ac258849f18da319c6328c690c4a1b8c28b83dd083e120c84a4181a3a2228c905887b1136154c286818118ce187e2b0861f09de04e4a70815b09da01ec39c8c650dee47ba30fc50d07aa0f74632807b266e15e2277c50d099e135428b86f718ca1ce403d93748303474445587eb1146226c45087fd0aa6267c4cd850d01760f2c1ea8007027213bc37b87390e2e1c64639935f0f5a1d74631941118e1001e90594e10302509c0ad8145029205b42da807700f6001a277c4d509a614f427b8517034a319406c807b094d0f2e05d91d1114221fc3fe85532461015e0e7912917e60cb40a5805715fe15d40d38a83079632840bb855323a242742bc88a102723b1443f851722ea326c05d84ef09a2133c1ea85d120ca10ac2a58763275913be02b832d039e2bfc0d38a8322522fcc0a5909d027232842a985791d8a145c8ba8c9b01764744450887f0ffa01bc1e583bb077e0f0c193856324823ca425e84ef09a644cc377801b001a41e438a80cf0c3e174c2e58239282e235a277c4c507c639f405180ce897b02ec2a986f709a610161ea923083c31434258807b0afe4834995405782960eec1df83c322522fcc286832703f6528c8e8909d00ea0f2c37b88a3027206bc19c81771136482c85792a902c617d403781e1121a015c5438769211e533c9af83590c8e005427a872b247207e426985d5047107868948bf323a2228c905945d07960eec1df83c303c22fb2003c00707b10786451889b0a1a4aa42fa92ef0dee1c6c0a5920b02c601bc0af8139113e212c28b917525be134c9208f2907c60f8416e830f03c208e40ef827323a62fba1e5c14b00ea44a45f9832d0796320453d91d10aa6528c84e88a111461bdc09c87fd10fe482ca2e8c770a2e45d42698c7907aa02ec91843cb829601d48948bf3065a0f2c541855323a242740b78ca1114204e42bc87fd1d8a145c8ba92a319350f2e03a912917e6143438d83cb23a2227c45088a3237a1ff444d920b256e1ce454386f70aa605bca2e8c9723de4a8c64f43cb829644a45f984050272461c1e54431a3ca4742202d129213a2fca1e5d12917e6143438d87390dee0efc1e18075296a4744451920b07964caa1f9c1c1037e08e21e5d1d111421ff45fc816f281e3fcc07e8a6480eb073c03a81a715bd01d61e58799059244a45f9850d065a0c9c03a814309da052ca3b942f033e068c63789a1133a14f42a480e3213e474422680831146226c39c873d0dee17d411c843107d3012426a4075865a2fdc03a871707960c9c19681cf07d20e4c8948bf30e3626844ce909f213a04e4a3894b287d32bfc38d8af080eb0f2c164912917e614340e78567065a0fcc1f48aff0aa6528c8e8909d113e2284451813910fe226c905873d265601bc202851725be01d4213c3b51e4d101657a84051b0a13ba03ac5b30bea1bdc48e891f15fe14ec2b0856328d62bdc58084d30df20f5403a8af5234e2be4a4e8f0f016204a21f4c3f307960b248948bf3065a0c9c1c99497084e13dc2818153245e0fa438285db097a020c3ac823903f211342c993ad09a2012c2664759809201342674705a6e60f2a34fc5a10b4a1ac21f4c3cb26e60f2c1c9922f292e44a45f9832d0bb612f434f85c507d2133234fc393245e0cb434f804b099a4eb4a37469f872652ca2edc59b001e16ac0a0871509a1109e1e5839307e60b248948bf30a1a0cb40cf853d0d3e17d411b8427097a26cc8c3873c884f109c2ed81392139176e1c9819f0a7a176a34fc32707960e4c0cf85490346038c226853d059244a45f9832d12c212f40418431047201242edc4cf09ea47f225ed497213e05041e789b509aa1bdca51444d83f21cac2f687b288630b240418427808e04a21f9c3cb059244a45f9850d039e0cb41938c6f13422674578839323a2427484f88a302720024041889b0e721cf437b85f5084e067c29e854909a2135427a804d07e5109e00484f70a06134c268804d0a760fce11c92ff0f650f2e1938be7065a2fdc164912917e614340fd8bfb21fa0f2c995920b29d10f2e077805780521c6c0a5850d0ace154ca5191d1027623ac44f88a11146212c8de889b193a)))) (q (q (ReplayFast.packedGroup 6 0x1584219867122630f9423150b18aca4d6a813c5c30b961d32809c509092e15ea7e5c50929c53f06284857e9ee301942264f6582aa0e3c0d381a29cc7127434889010f361374274857b271e11d2480c901120622248f2847509b615ea6f2c553238615f24cfce5b1eb6099c7f8494d84960944051829a87d701042e3841d07d5247e139804501a9243608b846491d709d441e45798ac615e2470c251052115e64758f65245e1d7448f87910b4a1664395924311c215e448f901691d715e448f875d038a06fc0e18f7111d624347e5800f003a034481b845f0f2523ae475891f245e1cac93782bd058a409c6f248eb91d6070c48f81bf001e00747e048eb8386247c0e2835324de490c16183c5035a23aa486c94d2026070c48f81c506a6169c0df8021001e00742cd8579245e1cac281875d0f5e15cc73190370f261a1c4cf811b121940de007801d0aca0352809c1c3123e07141a985a7004200743ae87af0ae646e435382cf087a0f140d3817d1fdf158c2a54fcb9cc625327e0c29305221a040674f718042003c91784f51bdb158c0a084ce9bcb247c2bc81c5037e24d47b48de5038207141008f9e9bcb07148094b6d8b9a17443c74b6796da17e45b34de39bca082c102820f1bc537966f2820d040237b271dcf711fe5379671d8de49ee33ddc1308e6c9edf3f2c7b882551fdd3d962b190b09dcb00f40474e639ed23f0412d8e629cd347fc7bb4a2394462be4727825d1c792be612f9186944739ac7b9825b1f99270e10082051eb52686369915e92bb28b42fc8a0892b3173c0ed495592aa256450584a91405256625784a3143525565128a090932288a459c4ab1dc922b619d8fce8f6b1fac45545798ac6247c3ae87af0f2618ec3da81c30af248ba3dac91f245e1d743d787930c7615e44b082dd123e0d4c3ae87931166490c4aa8681123e49bc91784f50eba1ebc3c9863b13361ed492188b305ba0d4c4aa81bf003a22b40678291057a0cd24aac95505be2562456c2dd123e0d4c917875d0f5e1e4c31d926f1166490c45682c3078a06b42bc88eb866a001c4d0898c915b48bc3ae87af123e1e4c31d84f5133623ac39584ff0ae622b43ae87af123e1e4c31d926f245e490c1e281ad0af2257457c895091670b7448f922f0e5613fc27a875d0f5e15cc12990370ac61e4c4cd863b1eca1ed447589c31166267c456c6d50d0e1ac4219854b090e22b496c499f84a60f14a2281a7014a05f489848b3a45e1d743d7891f1166094c2b182dd206e267c7348fcf13871d743d7891f0f2618ec0e1824f003e42c2459c2dd04a640dc2b192431ede42c44e1875d0f5e48bc48f87931eca267c0e19445002e1cac45991ff9cda096c7e74f6f85ba094c81b85630eba247c3d7922f0f2613d44cd8f650c761ed48ff899f07a60f3c23248b39ede22cc1838f40a3ff18ec12985730d0e1b548329347288947f62e981d8a04f4fac3154e6984a60cec734825f04b6409c7b28f6ea30f099c7a65175808a075a858c91f245e13d43ae87af0f26266c94a5037923e1d743d7928f06ad267e91784f50eba15cc0698565133d3fde00383349fa7500c4044f8786fe2b7a7b2c63b0b9e1ed40ef457989ea1d742b1899b0af1247e1df891e9337158c38990b1099915e64cd801f0af13d6684d81849eab1ff49894f4b9eaa3e1c12c8f649dab0be476a4f0f9ece39141328f889b4b3cdc12f8f0697930cec783491f9e1e490c5f383bd1e1e2f246d2891f245e13d495d836106ca1d743d792430ae6158c7ac8ff71fa633042898f4a9fef430c323888d0a953f4e737833b1f7e3dee7ab82f904c63f8c3c38fde9eb3158c27a81bf0eb2077c2ca859913353d2e4e189c5027e266c75185950ff23d2a737cfd31fee095412c82571ef640dc44a8e6e9e1f3c3c0038f58a15f50ac39e50658c8e092a7b5d2ab02513c3e787891f05be48bc27a92bb06c2305a4cdc5630eba48e4389899b0f193c3e7878f59a4de490c19a4f4b8aa63c5c2be8eeb11420bdc13094829e1f154c6d2850b123e48bc38b8f2d0afa0c1c4518ef71136084c8ff873897930d841b28bc9175138ee1038f3e97930d94921922f09ea4aec48f8e3b179239345db4ec58a1617ec95c857c9c9b154c9f292549c770b7c5d24da5a48649bc1b0891f181249bc60d82df17ed328611381d6993b329c67e82df19b1326e7f48f6d04c64082636c14b18cb14349304bcf979e31947f382551ed5319612c825d1eb12f3e7e18fb304c63d2a2bcc4f50f6a23ac91c80190af126864b489711342261257cc95b12aa25644d0c50b2919267e05292ab0199266e27a94c7099a1734475491d923a38ec12a8e58923f0d8492194d11e39247612d82571eb1243631d912f019a05f445681a291d70084011923891af39347d982611e9522b607386b0907b173c0ec47b5801e004491c47058bda4e520c4cbcf01722a4a0bfc17f0a4a06222bcc141004a0f3c26744ef8a1615f225ec5630cde1c4c3c641cf88f214842bd41818f5e1ec439591f880eb153c2bd40578726427a003c07514ca44a45f991d11146482c45091a300ea015c28681cf065a0c9c003814b213a058c09c818115fe3b1428b9175193602ec2bc84d3099e1bdc29d853d0ac632cc9568c810716524c899835706be034c7194181a2522fcc28691d11146482c003814b02c6) (ReplayFast.packedGroup 6 0x56e6320824eab6f06fc0e18290ab6b0e14602445399b60c9c5cd444f889e148422955b1ab620e0c1bf8cdcab6334041c28cc08d0756c42e6854b0eda1a0aad9c6b90bf62d9aad8c5cd0c7e1a0aad7c5cf03b91dbe376876eab5b051c92655ab8b2a168c38a55a981b611daad3c1470e324932ad2c05b01114bee1c892faab47174c13f952081a309b406855a1828e4efaacfcf391e2e1b0c79a559d8e5a1ec2acdc4f10a9556663779570ab2f172c2e684d4ab2b24043d055938dfe4d5aac8c49100e9563e2e781de82bf0e140af40d181460342ac6d0e90845562e2e981dcab1331541c18c16a7c34f84479558787763c9aac2c57107ea445aac1c38d211d560665d807b151155fe84c91ceaafb07247bb557b84aa3baaabcc6670b5955de32c80bd08a155d61b88578aae7124468e53578a1615f4451889b24164d5aab8c5d30e292b162b98769158a0d62ab7c07b267155b60a39556a53f07247754aad8a2e4a7a477c07b15591cde4778736aab30de41ba8cc6a9f753ecaac8b20aacb146c8d351d785560a945a351a986fa46a48dad0b3237a55920afc14b02be475c3f78533237a46d2ab5c17106ea203a9d0c523274155a61798324aacf194c3bb556586fa558e9998533253542161ba81472a2a42148b955618a261cf28b0c51322c13fee306861923f13f76127859503bd3f561e885048187030c06380249f7b39f417c8e669e973d2c7de826304aa3f727ded00904ba3ef27dccfb904ca095c7ea4fb99ff6097c7dc555f907a07642e9878caab30dd4aac473f80b600ec04647378e6e137439f555d8e5a1c9c17845838b0613cc27b84872ab7151c0ce555986e60ddc589536784ce4d9a947c205251d518e2aa9462a547155c951540582965012aabc51325154f0628993c0a66314e4998531f829a4c7aaaac2572461511e01e8088a8070824a01532b84aa511a954c513255112fe289932a825b12fc09651b78ea246da4d0c5e11341554e02e9442923f028c48f4ca1807e32829bfc0a90491448e0aa937e839b06dc0e650c18386448a461c03311851bce0e290c08de31bc42d1859f0d621bcc3d9461d8a2a1872a3ac1ab28e949c628b9270aaa31d6c1bb9332aa9f1a44a6f879ea38f1d441be91c6a983122c24483fd29815536395872723f247343d7554b8a964cc60559330aa9305dc2ba87630aca152aaa3c17703395516216921aaa870dcc4b655418a2a156c266553f879e0f442d085990a36107c21080870c553d16357848c9bf3089c0ed4def8a921e4a6f1c9890d2226624aec95d144922be6f18df9115e3d141048deeaa7b0e0c3ce953b89da063aa9cc011003e4fec06a5537929a0a4aa9ac7630f2554ce19681dcaa631d8c2a54a15a7ee4fec502ca150922128c5024a15942a125c50153fb879e0f4c9fd4f9787a60f449eb4df99bc637e47b081ff1f2d4fde1e783d127ed54be1149522a613146426751bfa41e426c92a443b81c210ec243477da3fe1a0c31e87aa895b12b4984461d8ab6133a308c6110c39190e2f086430b591dde3bb85230ef9367e8e891bf256d366e2918533242136366cf8d8d1b353576a8e8d5caa5b002400580ec9327264c4ca85acaa4f0924125800b2a4d54ae0e281c306b5506e051941aa1c30164870486b837221aa6afc05f011135766ae8d5ea84716741264dbba95618026ccc35b0146508a6b2cb471b32369c0fe8203040a364c6b2950f1b75363612a8d8caa53003c06a4959808a2562a93c59503b535e66bc8d76aa4b028c1244d799af609546bc55238b92548602281da9b0335dc6c082631af536766ce825b1ae1547e18d83a4aa3b179c0f955198dd20b926b5cd6b2a323632a8dc20b04c22d1aa8cc2611b3d545e1338dbcaa2b05c494d550f8b9208bc01f81daa68f088ca874e638faa20626d1c59d0d0d36463f180dc9ac7095c9a342db8db20b6a6aecd5d1ac608246c84d5d841635726c5c42d0ea2398a6afcd8b1abe08346d155138bce07da3dbc5bb0f6d5446374812b05c5543e2f3805f03ed540e31b823ea9f3540ca7c5161828e45826aec20f1ab954363488c4aaa1717b40f955098c72501aa83c06503e1541631a865eaa0715cc2ba9503183e0df457155038ae615d41ba837715dd5406238907aa9ff017c0fa54fd80be07c2840c829056d365e02f8d958bce07d26c4cd95210236241058d96a10308140fe8d909b2b362c6d182011b2914de2a0853728f91e8e84087a2a9f70df41bd8377160953e62b98575181e2b941c18c2ea56715643ab92b2a9ef0154a5a54f58436017c2f681f4a9e7026411f54f1902643b40f254e98c7208faa72c6c329c7176430154db80b252d2a67c05903cd52d62ef81e6a96715c42b986d30d6552b633685aca93b0164a46c5dd03cd520e05486b4a8e346f43cf546b8fa620d2a32c1e728bb180ca17c899104950ae04c9295a52a0ac2a0ac5ed21dd503e28f808ea80709549cac02b20b54df60358065090d4dd6320826f22754d9e2de92d926b7431432f53138bb24c4a9a3c09725714c4e2db94ad25b300c482d52b98c720ad494ac829047d4a3e02c928ea1970ad486580c0a51f1774870c2b521c2079a930c58b0b1e197a918c097047d486e1f7849708ed483624e8478880b00ec0858404a3ff18ec34151b98a32158c38784cca30f1a941fd84848ce3)) (q (ReplayFast.packedGroup 6 0x36c24f96a70afe149429084db03224d74ad4488b89be222ab56c52525e5222e06d888b08f15aae24f8d9aad5306440c9853309cd5a9e24f92f31b36227aa9dc60f07ee107a3d0d0b3237a1e7c3d085332a755a9614b95af052138f61328e3c8f2b5104ae28794ac5750fcb1581dead471d8c1ac56a18ea21deaaa7c7a109d2553ab4fc7210e9a188c19750698a1a41a2b33c6070d5d342e68596671a1d342e2578d0aad3b12d49de53dd8a1a051c1c2871d27b9420e38e9082ac2714648f8556380fa4ba2981c019003e0f4407484869b3720fc85980db0326064427593028c2f366c0a3850b0e32558cb09460b8c2e182c2d6569b8cf211a423384352b7a0a6414b82c121d155ae0a3956aad331cb48f883e509ee59548fc569787f64b2ab47c81725b12a76b478a9d096a343ab4ac505002e1002b49c5f90d9d5a467ab8f8904be3912b47c4b1095e2a8ab46c55122fd5a2e3408794ad1342643bd437986ea0de2b43c7572d0b19543bd56838f361a3c37156818c4a107ab3fc433091159ce2b88433230e59ca929c57124a559f61f384cea8ff04e4a3f56278a1617e4b2f84af1146589c207567ba12a18a2b3cc86f117159de06d9388882701ec20953358d1e4cd29c4d38909d611eab3ac433274959ce3388494ace314942bd566f8e5a0e443d841cf901a42cc444889f039d4f5e21993d6acdb046c372523387f6122a809c5652465104624b84112025599e25796669a171274685566b87f614128f4d1c1239946260078021028141de83b946923d1437e3ae90dea0ef462483b8c26a793029406a5077a312051c9f78bea810f021c15f961c8c27159404391ef07ba1c2c211861320ee4f22b34c4d109aa145c869554daa9a1eb2b33c4971a39599612e8efcac9b3bac0fe8ef6aab346b48f3d559075946268f494692312479caf0964cacc7051c8c151e791b222ac43488a3241622843fe889f2166154c0b4814722e6479c0c65189acca598c8f4916d23125932b31d6632ccb1ccc19956638e5a47a43ae87ad06e2492aaebc4af0a1e158c2075189a312575ab30c2671e25597e257857eacbb217c4125307899e4c1c26851e781b201bc8f353b1a75e219a95ec719257a1cf429193b0a57b1c6495e565b8092075ab2ccde11dd607fc77b51e7a3ce0ecab2bc2e90b594a2694484d0acab07140e08324abcf0eb438c91ad2ab3218c3fe9284900f201c1d6437986f22ff2917c37d2ab146261b883752bce462427a922eaca71bdc89f565182d204fca1d564f98761ff42ab8182ac9b051cb25c169230559263858f30ac8f080ca7b54af859a52bab22c1c503860d4a8f3c29d23cd590e45087fd273d5906a50910eac7f17342e584cc9117222c408818ca3d31a348f4563da35e58ee8ec928c8f8b144c38d87c4a4931564924563980de04a28f4d1a923d2309a924c6592c5e49243bd51e9a3d246a461651e98a16583c451920b113e42cc45087fd0aa247a2b1ac6f709a547a60b491e92c6958de2fc85ff171958d60b4814702c6063403780d9024158ce1bf921099d74f94a084ce799ce12bc24b8cf699cf339c24e8cea911b19044465087828e421c0c652118aa24842b18c5f9199557a6af48a74ac5f155c05f8184ac5b4614602562b87ca1352b14c3751bc9589e09c9426848b09141ad5625a5020ecab11c0b90309588615283b2ac074aac067404f87c645349558759009d1f2e3e586a70a7214ec24284ff0f554e5e2479396a35346a4b018bf8a36b142c1be8719028e46d46cd9613913e584c841560d8a16583ab01d6032c1a2fec8d4d60d0d1a581c0a391a927de355ab0fc3dd084558760658128ac370dd45f45619845643c2b0bd10f0a9558561f295408823104445156138a4a15f2b06d60d2c230ea4297560f8aa215f2b06c3a90e6649fe8b6833291a749fc46948e7a4fe239a9aac4df26a9582e47b92aca297133c8a584d08a5f0da4793444b8aaa1dec297844aac133c5c6f082091dd5581e0b481470a264992b02c29d0db90aae15583b2ac071c641be8751235958061be8bfaabff1c64762530589224c12afec50b20d111de216847696f32de42fd8ceaabf71cbc97555f9855e313aafbc72d072e4e9aafac71b2921513e2aa944eabe7499c1d655f18c9610f224ad0a30a9511de24a8476a27f145489f55ef98b21bfc5fa511d87a24472af6c64d0eed570628a92ab054d49d688c95c124e957ae3ed87d0abd30abc62c55e786fa307a3e5c6a70f961602188c6f72a810c3612a8f7685cb226c905884f25524bbca709173061a0c44374812b05c957961be837919b9207643580551039578e62782a5175d20ee62782ab16ad0b96172883b10d557861be8c548103020401255df8e561ecaab1d0b3237a558a072c75d28f9020688c81eb01020394aeec3fd00d9576eaed8ce106fa3402aedc375070634aaaecc59b0b561c52aebcc272bab0dd460b55d38ce6174c14a55d1808a562a9dac5932769573e2cc85a90e2957362f781f68e6316842d487311fa9572e2cc85a10c513d162d083d10b4a0f4c7a255c9813e016c07455c7809207728b0c07922c15716024958eab8704cc17955c18e5e1ca433e55bf83e207cc03485ee854f145489f93070c3902f632b82a7017a397a6ccc7631b3156f6057825087f30fe488b54598b2e5162addd0c30a95) (q (ReplayFast.packedGroup 6 0x5dcc132825f1df15dce78182571e255dc67138e3104b23892bb7d0c709a55db628c84d0a5bf052c96f47a186fa1e827acc55302de02e47ac92f2aed717041ec86ab8d5607329f4c07727d10fa602683e8a8fb0d94a3e557787de126c23d5287885a55da407c721250d0ebe0b4880f075e13b44308863237a1ff4942879caeaf1594bab57698ac6484c38791b90f1a012c22d93baa7cb4f948ee57678e424d7abb2c1ad21555d8e955914d023d513eb178533289d564e2ac813f2b255d8609f976102fe1ffc3fe920b10c6056c08183b2aec3040407f947987664a040ad5381a8f24e02bafc70b0ec641741ab575d8026033abadc3d5269d4aee0d592baa6731c849b252cfa59e4ce28e3c169238d5d663fd87fd237a22843ce84dd0af95d5e3409720aeab03f41d946118c0e1842ba9c3df1fee52f21efc5470a7a0f7c0648464ab8f174cae356b58b6a5ad2ba8c1770ed20e641ac57058bbe18e4b82574fa1da209c85a858f11955d36119862cae97079ca178600a15f1c6485755df83e6542caef57498cee5c82ba3c39924dd5d162b083dd08c55d0ea22829117554b1e963857c81af430c32080d7049d5d068e191d0ae7f07140e1835cae7b0abc539429f853e2d62055c0ab01d50de61bc8ae106e62b8ab9dd73b1db53d2612f8f48ae773be412d8e26ae730cec1838bfcae6f0df40b48751235a13b48c14bafa2522eba8b0c5fb22c151262fa874ca65745b4b5d90650f55178e2f19437214e1464318514f8c5a18ac392914e9ee73dcca24932b1f693dce7ad8f7304b23d32b9ac0e71ec95cce114919cae634dd43c7572f871a15e2b96c5730e5a1412ac6c6212b1a22ba986c22526195a1613e8ca0ab4b00f411881132b49444688895bea45316f413392d889d320fc8de922909d21e6a84cc5592d0901d684c8074a7cf04fc9f3518b827e462a83fc75720fd4ca62859328a7634ec41d753af89ba4ebab95c6f711bd5ca638e837b2ab15c9e03581f4ae4b156492a57238aa214349d89222ae431d8c1b18792882314241f78410ae3f156c8a682a6ae3b124403a939d113d443688688caae371c843d85719ab2e1354268845f0a2e4ddab8bc5e721dd53ce31b94f2ae2b110c20483d6ae2718c42e292f10c56145ca1b571184a61a1ab87c6bd08e212dab86c4f706423da2774c2f705f63ba2888c32122215c0642f8698a61b09f40ec5015812e3dd631b82409ed3444c0fb80690a093b1e86281d09d7f1074b8043a5a61a0e9216dc28505b53aa675f8ea91eea0bec7b44ebfa02a3afc17c8ec6a02b0bf417b9014ae171afca8246e98d7a5412171c6e905c55bae01696eb00fd5c2606e87e510595c1e412882f2e0b079c002823eae0705543d985490349517e0d4945eae03171c317522d8a2248b2b7fc3930af15bf602d864eadf705cc0ce4bc99e5a2f2478e56f9876a0ccab7bc25d22415bd636c8630ade73a8c17b8f1cade33ddc76482f7202d5bbe704840b20551d062e287410e295bb600a801b01d504c6098817ca63305a498c92f2add7398c0e656e98aae15646a250af8a1642bab73c7fd11424bca6aecd5d2b7d5b96285931a91171c6c5738aed15be222c57145f7885a124432985f725e51ed6b5587b5020d5b8e5ab829f175d5b861cc817726be423c281933b03495b7e11d90d903c95b76ad7829703ad5b6e84d91aeadb300fcad9c5c903b92d9ead98b670bfe324a928c6ef05dd3d562aa80bb1eaa504225ec563097a49443c656d780a6009c078807eadab16c42ee840d0d8e180ab69c5b510d65b461eb886f103d5b3e1188088a33f02a41284e3d893e4e224cfc99f1c79013e28b804e95a31d442ac919f11d122265d7888915a15b36324824ead97142c2bf56c9907e46f42c156538ff623b48d792ad0272594ab63d0bd002607d2b62d3090e295b0e13881d6ad83082c96c56bf812a03024cfd6bf133e098473556bf84ce098c72d4e3d9ee638f44cf56bd8bde4edab5dc64904955ab609f856cad57153c25592f2a73b15a42a7939ca693158c3ae878c9fef04c40a044e19fee0cca239c4e108e61fb23d9c72d0f65160e23d847909d24d22290c0e70b0606a429c853d090e136e280819c85cb227c8de955111461c640a5837b05c9073e24f84db113e5ab42904193893e5aac0e7889f03251ee63b487aa81670f2440f882310de1ee43ea83d7016601fab5cc00d00160d1c138824f0b460bcab5bc0270b621124b5ac40b07ad5ace13a958ead531464199567781de2a7468684b31a4959c62b1870f2409503615792692819514e320913a9117142ca294889a4c62e92406c5530af9186e1be880c8c1f186c30791f8901b46f485996a88327064c0c884df2ce1136e41f90b32ced073e40681cf1112136c23d4521a5e615fc290888aa71315449794d9b81b642cc41f8d9b06e21ec434793888a4b366c44f8524a2831c448a054fb865225a28a0c519228148be91794fa8b0706a42c153318a8e4cc2adec36123753cc63948f308e7f042c39f464b8c9656f293bd27924ed49ee9ed927a881f143c2074415896610522edc0210bb5471e2a891c6a987053ca6156b18296499243cc48f10f143ae0dd90ea897300b425c5381a7021ec2b57c70f23dd5a9e2a89688aa7b05c48de90b30eb654f2ad4c37d0d221e829aec0db1891420e0a690828a4b) (ReplayFast.packedGroup 6 0x5ed62a08504a18b032472ec0850251197631a85bd0cba43149ca4e519ca2098412d8fb69ca3397412a8e509bdf14f46f7469d8ec65ed234dc69b0b1e1a72bdcc07d25a95ede2a991beac7758ec0bf57b5a4821e4abd9c27d23f95ec62b184ccaf5f0d841af8688aaf319ccabc57ad8b8a453abd5c85f105d5ea613582d287b318d41ec51eba1ca47aabd0c51d0e995e762a98ec509da42729d1d1d1027e4e8abcbc271068e3f726fcc2691bf15e2e115958a96a301e403d8b50884f0eec2135709980a5c2462a5135a26a5e261e791b8af0b188c36e57318d223ce289ac51922695c264268bf28de31bc4178509782ee1d8c90a838b06c206841ab8359212e52a2aa7c2cd0c461b921d5c2af06f6553c1d55479827e51e2b5ec0bb1885537e1f784990d22537c9a055e7827e579a838c14b20e14db6326936ca13702ecb55909b02fd5adeb2c8b46aa9f46f441f86910942553ab5ac6ff292159ce0d4858482bb14440ae5665873656728bcc759287d43ee87d96bc854f008c0088141054d063e0b4939f22f2063a83ed07d06b954461118d96a8bb1bbc82e53c78dca4f1c3715363807a4d8aa17c3832d594f4e01696b4a77b006401181591fa94cb6390971b27a61eb2885d10b0e994bde2b995bea58b0c6ca8552bfa732035294cc50d28094a2e286814b251546362b09672a26b46e4387856316da4cb284bd2f12e614046a23803d26c13c7e2ac96ac9e0b46349c54f0183460684281854928dd3bfe00f802302fa4f6a6e1c0bb00f2370a77ec3bb0af13bee25593bc9ddb20f48fe878e9dc701e496a4e9d8a2e133426883e311f53a0e2a9813f25893a068fe83e903ad38be0d391229c5b0dcc8084e2582d2051c9324e2382d250ea6eec5630eba4a626ebc4dd2479375638491cc97a72f4c24b92be97a72f5c2488bd29b9b0eec3464c8f8b861b4c3424b6986860bba45ec63b0daa1a1a436c0472269090e2e3937683ef02642389709048500de0fb803704be0964bc5825310da3b7c78f97851e1521b6775886d1c5a425c863486da79e43c42ea8ee28f9b1774301942f21690f6635e85df08e2037434c885f0fcd07de01b825f04b25e2c1298f2703ee3bac1ec8e272f4e3c421ecc2252e6643c471741f79e4e00dc12f82592f16094c0fb840b080e1f341ec90f103ae00fc6e143d9844a0f623e6cedb1c4237541de9797023237720fbcf27006e097c12c978b03ee1f3476d90f11c4d1f360fb8f27006e1f3412f825321e2075cb4281d90012370c2c981f51c4607a610381e883ef00dcbc581f7005a21b445e82311ba922f6112886d84b23b6c1ecc22b1bb107de01b82592f1607dc2ee886d044a5e2c0fb85dd04323b5a0fbc03704b25e2c1ec81f710da08943e6d78b1dd50f660fd83d9006e0964bc590b50f9a21b676d82131ddd1f361128eea87b316ec40f9665104907de0fd81e9006e097c12c978b04a607dc1ec82271c423a0401d811927510f661298edb1c4e3a0c01f979c83ef094c6ea8dd91b863734022915683d31774205802d0b765b4c435865728b900de77e92f71dfe16ec647978b1db219341299789006e08ac112822d1bae3be445e8f00806f3c142dd840303ae43c40ec8009001a012401f8e250b26165c2e48e9d1bae1124780803710da43b43e681e91e0a0f641038eed03ee0c1418a95111df50f668f78b68806f00dc1ec52f7af163b64869c04d04a64bda647d78b1db2434c11290d32f163b641298c8f2e663c02647d78b1db2094cb2d97a11bae5e2c76c8253218e3bfc2058e9d22ea389422496b710da43b40eb800d23fa07647828597191e07a617d8efb05e20c1418a8eed00aa177410381e8991f323cbd2c56107d1434ebc58ed90c9a094cbb99771008a075c129978b1db21934bb99771008a3be4a1f8f050b725e846eb90d30ff217242ea8f011dfe22f645e802d2f47102c1ec50d384a65e2c76c864d2ee65dc402297a11bae3a74bd18eff21a61174b1557a384a65e2c76c864d2ee65dc40228ef9287e3c142dc97a3117b21cc45e97a4af4f17249e757a583f6084c1168eed1e02177420586c90c055e8e01482532f163b6432697732ee20114a1f8f050b720f64205822d1e015e86bc58ed92f3f08acbcd579d82164ea2bcdc2532f3300fc0eb579784620b42bcac05d0111519610085dd00b25192bc9c08b2f23004c066578f84665e363a38336aa3304aca8c5157813e455abc5c25d1e0d5e2612991fd0ba64f3cbc482252ee55e261129770accb21bc44c83d70cae180a791d6651e455d2e2ee974a9bbf08c419b4aabaf122aacbbe82532f1632846ef825f1bad5e2e555977d04a6173c6f08df9807e37e2555caab2f133c1c12d8eeaa2d30d248b45787888a03fc55242db877a08cc16d57819dfa096c76f56f584a65bd2986c5d326195bd6112883c95572aac2e9977d04a608940ec4da58f0e56ac3454aabaefa094cb7a8da52f025e1c05c8aaaaf0f1464ae284d32f0b08948634da5aefa36942e7930cadeb5df4bc196f501fe3ccabc1c253009208940eb56f5aefa094cb7a8da4af033c8c12f8efcadeb089439990c709a6145cb7a8f2f1e6a3ccc205844515492aae05f8aaaaeff5dfc71282551c415dfe13082571db15df6bba977b9c663c5c12b8f06aef3168c34557778ff250fcb6284c10eb15dd612980d2aee7))))) (q (q (q (ReplayFast.packedGroup 6 0x26e2278c5530a1612742bd88a10ffa05bc27881830ac225044d744f18ac205bc3ab84f0921315cc48449558eb64d4a153c2a7131113c68e884f11141251e30e9541127f04e437b895c8b2316942d485a10b32264a278c559079e0f4c3fe91a3030a4db43bd42a7854e261c2508339130613c42c8893f0ae65bfc3ae85631dfd24fe9fd8553127e288424889fc927f4fec4c0875b02de142cb8e8d85034e24fa2c8c59123a1250609c94bc8b2322842a989410b2220424a0c7fd02de0f3c1e981850162158423248118aa622843fe9255079e287c96b91af0dee04e4269851714061fcc00389408b23154c45087fd24aa0f3c28589b923461ff42a9816f0eae5044b8e877b089236d2278c90b0942260c2c885530a16127c2bd88a10ffa227c8598339079e46fc40884f113724b5c7aa91af0dee04e426984d509ea14ec2b08a2128de24aa278c563136213c44a396ff1381251ebe0893292135bfcbe0459193061c642a9850b093e15ec44f91bd0eb61e6c34a86930d72251c4ca8f590aa6142c2bd88a123461ff41e783c725ae3d548d786fd0df21bdc3bd81390cbe13544608561121216424a3c983093e26a400880190116382c03d897a927f266495a891a922b1a3cb37479d835a1a32153c4a10d1a06b428d82a68bff1e742fc85ff128d1e7650585fb127d12864aa879d12f212844da8517122a05bc46c8553114222ac3fe88690306488c09c83cf099e134c2b186f725ae276248ac9b50a2e0f3c894891513a926d64da8517079e05bc46c85531142228c3fe889b030604e48c0891b2f761c5cb1a906c936b26d42ad9234936b26d439685172f764604497451b879e00441e880190a363944ad049b5879e00441e88019141a146c72889b52b41283691f8a34936b0f3c1e8851b084201bc91f908528be24ca250c79d12aa12842a9816f11b222843fe818302720f3c28b84cf09a6158c37b92d7132912863cf879d094254fc4c34915a502488c09c886527c6134a250c9b50f3a1e7c4c18011003e283450e8a25122a28c42508a2d0dee47bc50c80cf017639ca516c16f255a257447a8139100652f49518a18943b0f3c2d485990e2a5502506c79d1353004428b83cf135126d64aa879d079e23642a988a10ffa477409c89b50a2e5a024dac55311b222843fe91dd0272468c0b783cf0a2e52f426986f7255a245c9518a1e93630f3c00889a9804637b24aac79f0f3a2554be18a2c92bb15648d7880511ee473a4aac0110046050428b83cf099e134c2a685630dee4744abf8a3a8f3b1e7c4c1879d2f8625744aa8a2d093a154c8df89b492ab1e74be18955130e260c4ae850b093a15fc4c1895d11421ff44d481390aa647724d4c563079e135437b88a32416226c2b19481027e26a24aeca0b144a125c2a991bf13612556be1879d13121e7c4c183cf07a625545168a0d147612747e587570aa222848d194630ef62874326856108c525563cf89550ac2550c3ab9703135125560b7879f2b96260c4aa8db7208625742fc8a0f14061d5c9c45703ab961bfcae79051232a2572aa1ca31135f589c50749a9935e589c4d447c582961f1251ccf891cf2096c7ef45818a2a16023cec79d054f28e4153479d92f625e44c189870a125c0c0b7879d13321424ac8889f107e551406c93970d1e5f547a795430a123792beac91b0a1258a23ced591113e46f43ad83770f3a138cb8e570393065c0c4c357d39f9e3fcc12c9030ae07125cb8189810b4a16a42d085992e8b4fec4c957038eae15447e588a10ffa468c3bd864d079e5044058846713015a062b184ceab430224210529b8cf25d12908c1a90d193f5630e94412a813d3e1cd97029ca30f3c1e8851b2d0128e628a908c93df260c2d285a10d721a443569046902305c4ad0479faf86260c3cf97cd102228d44f789fda37e27024f7c497093a284c9fb8a389023204447ec0110046050447e492985be3b0247ec7210ae60f3c28c84cf0a761eb4a378391277920463cf88fd140223f4be189f513065f3440889ef0a3e4fdc8e888a10ffa468c49489fd0d3e4e4a494c3cf235e44f49564811892e46fc4d3479faf8623f41e7881113ea14343cf8929142a27241c09225237227f250ac5752f8d20464088905865225b2408cd9f2f9d1e7ebe18987070605c42869211253642cc408889f120a260c3cf857f142a3f5271fce511eba3d3c12b8e3eafa303f46b157cfaf86261abe6c5530ab24342a03c7570ab250448d7877b005e025c9cec0c121aa540a9c4c491273a227c9c44a159306125c50a93f7141d3f561e791b9146d23f67ea88fc8f3f1d6c348879e91fb460447e94072f86477c8685407879e46e451f50d1879e501a47ed0d10aea5f0c47e97c782aa5f1a47ec3cf0ab25f3cbe689d513ba04e41bb88d511f95f3e8d5972314693f567ea91812f1224c4868d0d111424744be1892ea1a30f3c3fe91a3235e43449565407a37228c2868c13911ab1bdc86847038e06501c46a57cda7ca27527eac7210a3215cc7ea83cf23720ea419c8011004605041b484cf0a763c9c0cb87aca503144c911928128595f2e0b491db25195f263b197c4af8f14643928fd4af8b15d40bb93daaf870f3c008802302821872be0c75d1dfd5efe0b785532816060ab6cc22f2db13c8e7918edea12f069c84b57bd8e4a5eee2ba81551fa9) (ReplayFast.packedGroup 6 0xd846cc49af8ac258aa4d5c513245526a60bd8ac4934f18dc8754983a606064a4aec5092cbd255e286928c92a71ca4b24494b8ab657024a0c049028124ee01c83da8f6b12ac3da493382d2588a498c03b275124ae3b58f30922f08b4ac5490fa3fa5dba484c5c1292a0732483c427073d2416023845f29724eea480c5bd20b523fe46a945124512356018844701ea0302443c349026e4322441d1690c0d1e8613182651c411cc617b82fb1f191a7e2b0967c8bff17fc34f8f5f040a3dfa34fc20103fa3ffa2ffcfa91f2a082c7a145918aca0db22c4c64122a514ae76a8eac85cb4dfc172451b8b7a4e52228d0011ce6099482242e5834205d412441cf876a525a0d5c38b01ce529a0a6c2df06fe05c40a696ad1c46148c6eb4193832606ac0e785912c0e2592153c5532745073e4ae82a705ca073c4bc894f07571d8c2b1947c839f44a417282a712ba06ac0c9898327f60eac50c855309de22843fe81cf13550eae4d483ab0922123c50443ab817e05a41d5856306c202fc2ab842d0ec61e4c326845111062014b1743ab82d227d42858b27027e269a172d129032606ac1728987236a270409f93f285cb25748b6898703560eac0c942a7af9e0b9415381ab032625744cc916d12f20eaeafe896c85cb0a9c0d581930a16260c172849d0afe227cad4897885cb1e644fc88d9113e378c3d042a78356064cbe782a70a162034451889b11421ff438c81cf000e1cf44d485fe854f2574b97899883570a9c0d582e52f8627920d5c8871236007c00c81ab2366235492c41ab9306064c48d8731035613dc2c443118a064d920d5c503028605dc29581a9032e06ac9af83cf07560c4447f89dc8623144c1e783110d3d0eae0088019122e276451f83ab06f628dc28d808b1ac2283a0d5c1ab079e272447fc71b0c3a51fcaa047319236007c00c87310732487c99f88d5835203aa398c91b0aea064c39985150e61221e17289868a9b221c47f94de85cb246c17282a70a9a25d2449c71b1211153647c854d034e0e2c0c98733003e0064075933f09ee0fc23d1d5cf0d5b050426a454d83261ccc90a84f711f20fc61e7801100460504ae784d2878f04fc9ab42e5923625744bc854d133223e42a681931306235428b82e5113e2362172c3cf07a20b9435691b30f464962172d1bd0e3215dc399850b0aea15a40da91b31b0a1cc40a18893078e276446c93ef05c90f1e1f8850b0ad20f1c2a887512c1e4d0c8db88a111461a4c4878907234611cc90588df22e605ac0b686f90dfa4fa246ac8f911aa25ea47cc5632f9123564c18193092e3f0444f91bd107e537c45588691146226c45091a30e3215342d285a10d6e16444c485532d4255841d9864d0bea5812356c5a50b5216842cc899312f246ac4b6454da2da1da4be2854d0326142c2be88a32416226c44f883f079e1ab44b692ef227a50b2356c7692f8a15841cc817709ea13dc28b91f5034a1a3c06c86ac8f47044421046ad93062814a42847b07de280a34fc7192342237a2fbc48f00fa382a295c56f07a6157ca984525870a1c743d190668327064cbe744e9ac4a50b21d5c3ab13b112862ae81a92155064e4c884a10326257499c8998832725744c889b5032612844c089830922153c21684e90bee1c74aca871d09d212442a785690d2214340a5857b11f2227c295889307de14922fbca1512d913a650a83710bee25b41bd84e88bef12442a794a701b214342bd889f107e5b24aa286910a4b25044bd44e9834e25e2250c9b513020a9c4ba8991094213a448d87210d3e50d49d344e9931216942d086ad1332260c34889830922411a250c91b130626444da93f712f614244c0959111421ff44b281cf827e4e7a0c9c9b513220a9c4c1890b09425e244dc85250d1e064c0e7892683271a3c4c1849f09d21c849af8371032624ac4989485271e38f2274c68f1306127c0e7892b126224cc3a884e88a4b16942d485a10b32264c29285f7124e1ee449945f78bee26643dcc7210f7117de24f89ed0e42366c44f89ae8a4b26e424f87511236149498f837d120a25e2274c54f085a2404274879b113e13742bd44a189425e244c844a1932226d42c8895d1306242c24f8f330942260c485849f1276466c46a89890aa202ec2fb493b927612844c189f113f227ac99c8a00927715dc1d481b491ab286c4f78a20894324ec4bc8983054e242c46a8551093e4ce4979889f0942228c90591bd079e0f444a9850d12ae27740a58efb245a058c4a58a1300de188c28f842492af127c2a892f3113e46f48db896c92a728848db89ce91ab15444f089af11421ff48d183cf01764a8c0bf8533027223543bc493b8aa2242c153895313c21464bde89c51df60cb449d49539306242c2a8849f25e6228c90588a110fe0e2c28c97bd12a64a1c4e792991355254e1e780110b52008c0a082f1261249041af89532532255a4fec1b5236527ae2a78d8a9373036c48d49b5902226424d7c3cf1c7a46e44f5495d854e25d24a0d3f7131124260a5889290230f3c008802302821e7e2b0930889e3489c45044a1803e00640759258854f1e7c4c8898306721284be7850b0aa60a9c24e857b113e22848de87fd12aa13c492a856312122702278c9832f9e128415385530a1612742bd88a1234613c44a09463102125062a9850b093a15ec45087fd24aa)) (q (ReplayFast.packedGroup 6 0x307491088552416213ca0284dd20e1362e3b4876505de1d741d4836916d21d746b04d858eba302a6b0ce2d1815323e28c87210a9214ec2b985eb22152da63ae876918392c9e3b4875d2c212b16428886090af3c1442b4a57875a46b49d78866947f16f4763865e946f09e44664a3596be0e1455d49eb8d7e18d4224865e93330814a4e48418fbe21024c8c9911025265618d950683cb0c140f24993842a53fa4c8c8272a05262686a80c0930f59e430149818faa20dc158497b845a56ca4bcc21f1abd25d62db82010bba180a4b6c40b146d259636a863b0d61254e02980f700fd253e10d8d9686ab0f5c1aa84b68b5303e42d443d981ea0f622d4c4430b5124de2ef94db2cba1a6248dc409088a295c3128aa492173fc472d825f1f69240e481826104ca095c7a949039206390c12a8e52920709641318e36919f164c2ca86ae911f223c7389039088e40fa452c4092f0d11fe2b8847f0a95223e4479045088a39e2447c443089239ca367c7c70cc1189e31c94f721b208fa30dc02701fe01fa1ecc05907b116a65098409219a223cb8743d9812a0f622d2c729223d1686afc8a6e8aff5a9c2bf4599aefe5cea256c32b05dd0eae0bb93c281d306bc1e2401faf86261c07485a50b5216842cc83ab003e26449fb897b0962128c48589810c4e5d1200fc3ab003e25e407489c913320f4c0c983d1090e5f0c4c385a50b5216842cc84ad13264fec4c084ab1216039c8da891a875703a44e489992f86261c00f897903260f441e9848701b216942d485a10b320eac4c993fb1302153c36789910a1615ec44f91bd0c36554448d88f912e91b3e2d485990b4a16841d5978913250eae07489c913325f0c4c3801f12f2064c1e883d3090a1a3c24380d90ae20eac4c893f712f63f2c44f91bd0c3646dc48d97c712d90eae2a888a4803f03a44e4899903260f441e984850d1e5f0c4c386cf075626542a8801f1322229628594392685007e07489c913320eac4ca87512f86261c367819307a60f44243801f01ce246c242868f01b24fdc4bd8fcb113e46f43cd84ed14690eae1e783ab237226421d5d7c3130e03a49fd89810a9e064c1e983d1090e007c073891b0d9e27244cc88f11e6625d408683ab1ce602fc4a746cf83260f4c1e88487003e039c48d80e901b25f0c4c385a50b5216842cc862713264fec4c084a312f64fdc0a396e51321189e0c983d307a2121c073891b01d227244cc84850d1e0364be189870ea212b44c893f712f61424406931b113e13b4a6c44adaf8612b44c3408b8a164d0c48191e51019007ebe18987121603a44e4899903260f441e984850d1e00442d285a9003e16842cc91d1113e46f4045897b27ee26449a1899327f6260406792a081175f0c4c3890b0022006420184b100f6022c705441f8ab62212074d7c3130e064c1e980e91236107c99780d9091b14340a3931a883f261c4bd8989095e03a448d819307a60f4424380d9028e28d2074c0e90213064c1e983d101ce121a074c98903260f4c2d283d10b421b3c4a980e91302121431386ae81d326244c380e912f62574451889b0212266440889910e324872084c6cf021223f44c8410992a61b3c4c396ff095a2652083c3d103260f4c24340e9930e242c367898903260f4c1e8801f0032041c074848d13d642544c096ab113e42cc51f841e820f262448586cf130e12d40c983d307a2483c08481071302036424689eb0c4f5bfc20fc9950ca6107a083c9891216041c15689370d9e189c19689908c4f145c4c381091302153c45587eb114221fc44f90b31312242c36784b5079e0f4405d810500de10942fa8627147e42bc4cc4627930226244ca86532742495c4b241098d9e26244858107055a24dc4c385a10b4a064cb3a86af2dfe26540848991095b564c4b2410983260f3c28f862722ed041e4c3890b131212d41e783d1020e264428f84ad01b25f3456288ab0fd6516c08444ad930e242c3678989032627ac84a89812d56227c45290b3119e28fc2568994820f1b3c4c38989121612d40c983cf2d96227c45588a521661fac4678b27147e265425680d9020e02c405d89812cea4cd42334b27832616942d086af13d659d406c9075130128feb9796ff248625d448d938b12d912b60c983d307a2123484a868f095a2602367c989130e242c4bc85532819107e0c9868f1216261c25a8551158a229446788a123461a9c1e783d10da21b3c51f85f5164e466c4c8969312f6145c20f4b27930e1544a308974958b4bcc4c34a3f92f22624157890a947732940e48b9691a316c42ec88d1268a180a272c5032e1911ce272847280af069c02b4a37805a5b4a51ac553263128c62558f54945b142c95e490980722422512c2712a4d2886289942c943f1564b504a1d87263c0250dc0392ed5286628a971e942b1cb49954a138b765c52507c11d2d9d28362de96f694170984b6049a784be269a49dc5c11275282612c94f2940b5ae4bcb4a038e425e82500c2fb2a3127e631d8c8e93e30c4c5b449ef821657223a0c6eb0e81260e2a996e892a70f4c4c1476b8ed6254a4f6c771235127ae7a2819293c300fcbc549dd84fe54ba446c27911192566146895893b302bcaf849cf8ac245024e4cf9703252716877859d227527060c992768a1f0f3cb4c44138a1e104a207c4af081d26e6289943a936b) (q (ReplayFast.packedGroup 6 0x36c0ae8cf9212233b261bc5590ed215143a7853b1ba204fc8e888a10ffa468c0bf877b01621934329846919e1183e3ae876906d200a43b38549036206d41cd8155186e0694844810d233e045400696dd2e85178e390853b0ae623f428c84d1099a1d34a63832d0c1e171409785e30c59375e1df902896d30e443968b692cdd05c60b896329ba31bfc3a791949b6f59bc3538db587221cb42a48e2f02aa2da40d296ed2111366e2a4853b033e525c6ccc4f7298d362e1c9949728e6531a2e2c5c70b8a133242bc37f10ae48825b4c155064a069419394148f4b1e943b2875d0a8a14ec2b9914b16d258fc5c184cb08d506a6894875d0352314a5c1c5930a76531c2668015025e0f849db4b698a761d742ed83f10f4a1d9438a91f9298e17ac09797b4835306a47268b68909f14341b98de483531d745fc40298eba00a45fc81a900522f9c3b48029109e2e0c6c5972317e5362eba08c7c97070dcc5f4484f909e2c9e29d8884909f280c0d4c84f035200a45fb484f8a92213c8918155073606943b480290eba0ea41b487670e9e44a40da919f022a04347f9855917e62fa446c88a10ffa468ca08877b0c9a099414b8ba4909f213c014918115bd213e3b4802917d10c760d88f26835306a43b48029063a06a41b8971b0ed200a43ae83a906d2152429d9123110a05541b881a529060ea40da811501ce043408880ef1f9e3fcc8168e6d1c12025c013825717e62fc424b8491093a0cac5f68bf521965054ac6431dac362b7a0d4c7690eba0ea41b490290ed200a41cd8adf23022fa2032ca65055e2fd2014c75d0ed20ea41b481a90052019418e832f17061c843a783ad10c6468c2ac87790dee14643a6822d28390c765c1875d0ed20ea41b48029164e0194427831d2051213e19587210a76213c1cd88850361213e2b98325186e213a5c1c75d0ed20ea41b480290eca0bbc18990288b032dd416f8b7c80cb1da40d4802900ca0eb443187fd2e4a306a297d1af27fe41fa032c1a900521d3c1d68863234615649224029875200a43ae87690a5d00a60328b8306560dc4032872d0b020554b2a8b830eba1da41d483690eca00a46cc95c3064a07b411082130432362c3538193278e50726ccc02906e20194396858102aa59542a481a517060ea43b2875d0a76452c2798515036a04544e48ffb1b324dbc36f959723f136663b2853b239a565c3724d8b86e25672014c58107521d743b4836906e20194014912902aa15240d28767036a0454073959d1fe640b435886cd0bc240ba014c0650b0205541b88549034a2e0c0fd872d0eba1da41d483690eca1d9c29d959d290644a40da80ef022a043408880e70d62164c0f693b50bc20c9411c90892b8600340ef966904a610fc7048ff31f9e3b247368029012e432a6c2c515229530de2a48155186e06925c1c13f170616061d481b10a7616026b0c3691d912e0e1d48d610a762e0a6b0c3710a9201940aa81a503521d743b483a906d21d943b381b5233e04540868c372112570c0068eb31d72386cb5282572dc64f9c5d44c378e5a362a032c06514070ea419940658eba1da41d4836903521d94177837100ca38b429d8519186e0c245014c378352019437b816f27e24ab2501d3e718090de60118011079e0504984430ba3125bc2184c4d1099a280c1e785c723124cb2032cc370ed20dc43ae83a906d20de40328309066615240d281530ed21d741d483692e364bfc7d243098ed21d94177830880cb30dc3b4876505de1d741d4836900ca0c26183901680cb30dc6cc83791b3606543b4876505de1d741d483690ae60c247cf806524050c2661b837106160c240d4875d0ed20ea41b48d610e4236126cdc7690eca0bbc1b8875d07520da42a4819f0342140c3d887051e320c1c77843798ed20de26ccc3a92d5136163d887051f49358692e8c1a986f1da45fe49b98ab21d3c29d87fd2346060c966877890ab43a42e996c4895b0124ad94375ab860c920d4c1a90eba2bb442a8769075206a41ba839d06560dc43ae816913710dd642a81a90ed21d741d483690eca2bb460e816906ea12b44dccc5d027e26e2256cc1d065612b46b048558ed21d7460e8c3710aa0a74ab54c3783521d74576485590aa06a41d4853b03622e0e442833690ab15cc3ae876907520da40d488550a760cdc8558f0b1de230dc5c18acd17360dd409f91fa986f080c6298e83183921561d48f27109f36140d841a98ed21d741d483690eca1d9c2a48b27109e1cb40aa839b034a06a42bb919f036a039c08681150222064c61b88552dba00341798d8b864a5054ace48558eba30dc396965510aa084c1924c37852251145d9485586561d943ae87690a8a14ec84495c3062a003442a8a0f0e2a30dc0ef897b1b165a6cb344d8b98ba3fcc8179035205a1b34af74c378eba152429d857304720a447fd91ea941f173c96d4855852e11a442a90b72cd121561498f73176506a64278b270ed21d741d4836910aa0e6c2a48155034a0ea43b287670eba1da48cf8c1d18a606a453a813f115a4224ae18015001a5bb43e595e91d72283c16c8dd1046601ecab28c36915b22b480b4d85a222147419b4855909e0e6c0aa872d164e1da43ae83a906d21d9429d857318a606a453a813f1d86570c19285152222087c703807b246a30da427c7690eba1d3c6c583711b0a) (ReplayFast.packedGroup 6 0x10961e18f2687ef1454a634375915a40a2184c4250ba20fdc01483091b6e0dd4a3a839301b606a46288c6d0a1a5edc4eb847507fe2a34518849f19a219c466a44258ba2036c0d4802906120e4ca3a8db70e9e495c09f86ff02de23a43ff88450606071c2ac92d500de144cb5883f706ea1d7429d87a308ea0ffc19a8a8b00f60b2c7fd8ccb07c2145c11c84290849174601483091b6e0dd427043ff8eca1d9c8e694b087ef1da43b28029061236dc17783750eba14ec2cd81bf23121c544b08ea9077e362a1bac029061251d41c981a901b605bcb8d8db70d4e0fdc1ba918911d21ff445083ff13a6274428697b72b22125c4e694bd13950ffe636898486eb14ec390802906120e4cb8d87650d4e064c1ba43f78a761c84014830907265c6c3b286a7032625841bac18923990c260d480db06ea1e9428c830928ee2b7c0b785d1277226e440443098a761e943908029031227243b283750352036c39d83f7061231b457343f78a3214ec390818913921da43b282ef0eba24848c991cd23f2203cb8d832d07722afc25392f70be622bc1fb83ff22cd1e96894837509c20dd406d81a9027e1e94b03814d18111e963d28b0f2b262c323d2c75d0ed231b44458b348f47008c00883cf0f451cee09f814d1e3e0dc4b8d94fb239917461bf8be686eb00a43ae853b0e5a0e441ba965509ee0ca42ed437580521d943ae853b06ea13dc194914b00520c9c014966f0eca27248e6872d06ea13dc19486a702a2050402187a50a76171401e857317061744a52875d2ae21d9c3b4877904a258fc09c815702861a8c06d81a903ea251c39d87cb059e0b141e183bd14462b6456b8b47116629023e5c0292cde1a9c1ba81430eca27248e6872d09ee0ca409c853b0b8a05440a0803d0ae62e0c2e894a502ae1a8c0fa81a901b61d74ab889470e761d3c4578aeb157a495c563473b8352036c0b785590e76581c6328c508e772d24bdc8bec8a1f00249b04375805259bc35186a70f961cec1ba87e90a1e141c71281a88fd300a4b3786a307221cb43b2875d0ed214ec2b983f90a2e452cae18325064e07d21bac7cb005259bc35183910e5a1d943ae87690a7615cc1ba83f90a2e452cae18325000e07d21bac7cb005259bc35386a301b60dd40d4450f87221cb42b9972d21f61004192801521110dd61c8872d0eca1d743b4853b0ae60dd45fb966f0d1e0e4428987e917e614ec96b960d0dee227c26a883f17da2fc4287939717dd1fa609c963c8e771cec56f47cb865200a239dc0290352036c0b78aeb2cde1a8c1c8872d0e9e495c39d43758a2a361487d83748e771bfc2ac813f0a2623a496a92650ffe13b4422889b0e760c0c180820d05ba0c9419381f5158e01ac85647b1827e3b8a39bc7372559147625a851c80eb12a403a94628a5f18c4817451d8ab24bcc4dc88a0894f571c42a4029894e14ec44280288613147416f816f027e23a429787ff06e221143e583088053036c3d881a900524f9c61347cb8dee41ba3d8c02917d51de6005933c8c1f43ec192452d8bde0c92253c75d0ed20da40d480db02de156401485450e9e14ec894852d027e321c2538567114236b43fe91a30fda06143bd80b1088219342348c848a5b00a40d480db225205bc2ac81830ffa2284253852d27ce349a296c1a90ab2036c0b781830ffe482c422875d0ed20da401485490dfe4b5ca7096071442050c59183031992448c1cd9665034a071c0da9483021a0454ba14527900a23dc92344a79916583464340db8ed200a460780db0c1e1da460c40db81b62c9c3bc89248313146467840db8ef206a4a7685590ed204fc06d85132c0e249c3e58b1b13c611d40c496b11b6e330223ac3930eca1d9c3ae87690a76069c02b82cf28e6525c50e83c50012531c8cf836d0186574c38a41898ed2036cb038559027e1f2c58d83930a8a2a4c0c486a7274a4e04b3287b119d2036466084ff00f628849eb87f519de1fa425341898ab204fc06d96070f961da45498b1b0a8a33d423a8ce90a4e330451087f10ffa05fc0c480bb253633ba293cdb52cdd11d6298852d0a4e144c03d849b07de056c3f7883f112611d448a8cc08f97144c3b4853b28ea4bb491a87cb14922c5458c807b0ad2126c1f792d502b614b429887ef112620fc582891508e91de60d494ed0ef237443b48c1a8ef306a4a7687650ed214ec390851919e2143447e8971239a5c6c1c98e2515c5183ea76802918ea1de459387790c1e05a40d4876913ca278c28c8c37937252224f2cc37124b1da460b460f8c1e1da46728927191e278ca3a8924924f2794a3a8926991f183c3b48c1719ca1de43b4853b28ea42ac28e97650652292409f83bf0ef21ae42f187210ed20cb41e183bb0e8e2b04b8d8079055a323c6fb8eb92aa65ed2678c5c50e221d32672c02918eb1da4607460f8ef21d743b48c7506d23c9c2bb80290ed24744451920b253232e4195860e99c35ce477b4c758ef206a429d82a70dee30dc8c4976c986f06a43bc82a70dee1ae42f147798352156401487690e9e30dc6728c750dfe1de447a88f30fee226c678925719c133c63b48ce50eca1d7429d8d850272520261bc76917d206a461b85590e9e036c676c6ff0ef223d447987f7113604fca4040db8ed2151467e813f28ea2c7c0b4814711d21fec3ff90b32416063406c879d152e)))) (q (q (ReplayFast.packedGroup 6 0x3d72540c8fd04b23aaa4c8c097132248a253ec2631da129060a38c64946b006c00680cc94034ad455e49e59f7e096c73049d7a01627461338e60939b502c0c249cb9fea09747db49b98146458a4c2ce451ece095c7ab49478f161e0c06b4929807a0502493c553030924964928f7904aa3f42492c259293d24562e993ce849f0bbc17685a30036093a47fc25d1d7523f675a8eb104c63a92459c13f0a2658ea456c29d1e1e098c1308e7891271de47fb9456910b3cdc1e0900a90af12d49ec906290ab1d8c2b2968a908323d4401817e90532dcc56796071745208601492fa901f1cb43f747f58e421fbe01487ac8f8728d45a547c1877a3c9a3dfc5610a32133225fc5b9104111ee23d8aba861f0dcc9108ac5075904ee38d94a3255204ec25f80530f7e1f0c3e08823140221ac187447b96962d343ab88571691108632996b487c725c400f8427034e427ca4b800b101e305c1f18c13019210848e58bfd08f6306416788ad218a50c460887ef169911ee0d38427084206840738c15101e305c24e880f182e483c451920b034e10848e58bfd101e215460b4421834e0f8c609842712e2007c84f80c9108222b460c888501b20f7c6088421182a0fbc4078c170fea15249078893113e20fc414847a915b0b3c0944893901e305c1f18c13084e25c40d3801f213e0f7c60887f5241e228c905855317fa558c94c888b800e2d32442c841101e305c1f18c13084e25c40d3801f213e0f7c60887f50aa603247b2811f17fa0b24ab18b4c90830f8c609842712e2069c00f909f0a8e14f4064804108c910862a3853d0192039c232804102410f8e21381a707c6305407381a10346151c280848687c7203c60b842712e2069c00f909f085a124442082cf241e227c41f83e30a7a0214608921b01b2068c27b9762810b145c0428f6a87c7124400f8971213e483c44f883f033e068427b850101b2551460883e3010a1082420c80f182e3064248842d241e227c451883f241621045fe8855a5322fa2420c1a7084e3d948e580d90a9211e4414c68f0d221ecc60f481d86522ff2407c1a70d191fbe03e87ef0feb109c4b881a7003e427c25184af092e304c60c8c1501920b3c07381248fdf154c97447ed91425aaa3ddc55923b6538214fc2a5053d05ae4818f631f76096c72f407382fe060c0ad802702da05ac03c80730f7516062c08b6a8fd309349e8824b02f6152a3e5d7732ee11ec613388fe8f533b5c77083071db91e9eaa581a48f4b156498547a3877e3c5a1d5c39907551d9e35d95048ecb16ec01983d68e7716dc106905a8e0f1f4c30d464f8b26368a2f1c2070a39174604b81ff04b6189a293c7070de91476013881c894f043c3274429806e38c4781825b1dcd0e462b092528337146428240638bc218ec35787a90f4e52cc2e3819b00c6029c2a5845b0ac647fa0cdc5c7214e141428c862880c7018c0cd43798b9e0a2c3fc430984b203dc50482e390520ad20d4c5532dce05fa0c6c5590a26581ca4c8b0c81b7141c8a540758a8a14ec8984057ac0e28a2014c0290eca1d7429d8057231201d439683912caa13dc194914a80eb015c4b08057231200a40d480db27ce071429d813f125206fc0e289d30a2a534cb78405780ea036c0d493e700520b8c19481a901b601d40b7855900ae4fc492340578a8a06a406d802900ea0b8c0c6805702de156459a879d149a1ec41938aca831b04fc0b785592c0e051c92a87fb0ffe0ca4859920b18a206343ce80d914e605749ae909118690b8e02b807501b606a42ac82e324aa0c2437f8c09027e05345754309827e15643ff8805108a23dc837924718110b8e03a8309005206a406d85590bc61bdc92a88052c15015e03a8429061200a40d480db02de15643b2875d0a760e4ca3a851d27ce0b8cb8d83790bc6146419686f70e8e129ca85852716ea1ec445780571515149e09f82df0602211447992ac8a3b04fca3a85590a922da416e925506521ffc422851d27ce314228ec6ff06010b8e9f3855924aa149c6284057a29a015a03ac0290352036c0b7807528ea0b8c28c8c3717e50b8e03a802928ea2fcc29d807505c600a41c981a901b605bc2a4851d186e13dc28b819f034e2a0cb138a7c8a3b05bc2ac853b0a3a12d428385170af6228445187fd234621ec9058183239e04e4ab78bec85c700a4a3a8393061206a406d816f0ab214ec65291d11142228c3fe91a310f6482c0c191cf02721bdc61b8d9b0a2e069c6498a81096255ba03ac5d1061200a40d480db0ab21cec0d6807515f61e8c8e88767114101d6077816f0ab21d3c0a38bf50f4a05c4286807523a24c6c44f88a110a21ff48d18183030a5a1c8e79407027a04ec04a83410182210417147a5835a2fca3d1c74f0a762bf457f8afb0a2601d48ca8af70dee47bcb138af48e771cec184802901b606a43b28f2d000e19c4b37832917ea14ec56f801f17ee2d2428985fb2c7a1cdc79a81390dee190c2e384d48e77109c01445d195be14ec3ae87650352174439d81a901b60c241b880290ab254544048767a346473c37b85e28e77156456f83710ada4a4409c8d8517e517462e880290352036c0b787650eba14ec56f8a65028e1564193832916922fdc03c955725aa482c09c88a31b0a53ba2e8c0db0ba219c67c38be68ba300a423acdd71e5910a601483bd0052) (ReplayFast.packedGroup 6 0x2142b18011034e0efc167877f0e16289429b94451b1a02942a589cb0879190e19380850652158c00883bf059e1e3c3c987130e161d8c3b0894d05262804a2295392cda1b842f086430c5e169ca5e869c94030a4c512430b838a0c2c4a8453784a614f42a185491bde035ca2280a10a6e05f24e5c6750cca2334a22810d2a721a7447192330b591a7600e952881c356245734011810a038433b80112cda031c4bd4011859e0214070867712160efc3c785d3037e0a5c193958b00220b3c37286e11106178432383892cae1a72485d6d90dc9220e09194830dc1038604283bf01c1214e12b8e6c814f242c053880904ae39aa404cfcd014f099412c8e4e810b02141da80a68c2f006c29bc00d01a90c4e5408ea685d700ec06a41918f0e0e0a053c191010a029c167832705d619dc3c789e12b16031c08f40a7814e0b3c194808506260e241c783712486094c44582eb1e460b3c129888b288a51a433a853723ee526a29bcbf315be2fec30b8bf68323021429b825305d60e249bf838f06e20ed41898327059e51a406c944502163c8c33a94450162094c8fb949b17e60644b048abc8323154c0b48fd30321169e8c4880889fb20f427e4537859e029c29b867706ca1e3c19389e12b16031c0944537814e0214175c3b501c30c9c77640a7810a0e2416780e1064e029a070c2cf0cee0d9429b8def052654dc32587611fdd029e5a3831b170502161678327078a0d9405380850dba46741b089cb1449021616783c506ca0d84193888b0f161e0c33a883d010a28946bc8599059e0f141b280a501aa00ec0934085859e0f141b28361144a0b3c1e28365064e20f41b0888b0cea02149908598810b0b3c053808501c2179c37140e1810a003416783c50f0e1e2c1b08d99186d0216008800f059e0f143c1878725861ca437a8315010a0b3c1e2836506c20c9c445883d0f0e1e2c60897190b31021616783c506ca0d84194832711161e0c007801125861e1c39486f5062a20f433786750f1647dc01e80850c5e22bc2cc8b46814f169c6328a01059e0c9c1e2836106ca029c07082eb139613f68ce86e485d715c43c587870f0619d43378eff05d605f4aa542eb8042238c39482eb0de9029e92182cf064e31942d38853140250541e2836106ca1adc2c985e103b24e644e5878b0f06029c61b8015003603b2053c4fd02ae552c05380ec90a70b3c1e283650b2a19940ec89ca8b4f31941678327140250541e2836506c2222c9218575292e47240aa9735032630dc35b85a71106427c19284f510a531961678327140250541e28365182130de2cf872f2ad130465a38f171dee2e0c102919d1e692e0eb268f16944b2ea45d28e4d175d280616783c506ca0d84193946924863d944928a011396049c5128b69977a2f145dc92b515a528960378ba91d062eba4e5c2cf078a0d841b289ca94031e2c3c38675024a27368fb97189397222c1c14925a1e2075c01f811e92073efc1318fde911b3d5c5678f66911754949bf812490a7158c1b292ab164e531c3c3816a829b04fc0a64809a59612f23d0c3b7077e3cb224bc9251395073e1de87a1039e125c1df836106ca430c2b191b924264be43bc81312b725b346c0854a8f430efc0e783650f420ef42cc92f923711e8624b83bf06c20d9400383bd21e235e41c1878b0f0e1e0c3d04383806e240c4298f12839f0efc00383bd1012073c01b87cb1116240a0e7c809092e0e0c57f83bd000e073c0b783bf06c2289427780b10d1a273457d480986c20d943c587870f06202486195b9111a006cacd94c690130d94003883d0f061e1c3c58497077a0efc1b088088707138492183bd076a073c0b783bf07062fea481c0371e05222e78990f110a7095477348098b3235e43d0d05f2e3204c489791f687071d6c9bc838310123c34429833f04ae096412a8e2a8b0f28045b944ef89de1e8477382611c6113be76d96611c4d125e21383bd039e0efc1b08365092e13bc1728bf302de154c8e88d9f11422f9c3fe91c903060614b17813901625dcc5f785990f0e0fa44d744efadfe2fea228c3bf0b3105ae481816a839f0d841b283bf08a22bcc24b8c7d0aa65bfc641858718f216440e78c8109de227c45088a3237a1ff45b48183027252f463b87f311152da60b3853323964ccc631837128264b7a0e7c36108a2073c579458786c20efc2288af3092e31f4b7f8c830b0e32040e7c3bf0ac61c3c28c81cf298d161e2a984ef113e22848de87fd2c5e059c29991cb15064cca24bc515257511461b08169077e0d942288b69101242cc3fe889f2c5e31e42c8858718fa154c9cf8185027202c424b94bd18ed125e28484970af511461b083bf170629ec1b28c63182202c405f8c790b22161c63e85530652320427788a10ffa4e7c09c94bd18ee125c61b8c7f059e19d42284c37827213bcaeb88a2892f12bc24b8c7f249e31ea608cc6302d21a341948c7d139a32025c1c16901721a3463e8553030a1fec3fe90b311422da463184ef065232025b4c16920ce4bd4aba8c82964f158c97c91792f612c662b184d4962b2c5412b825f1d752c5670c82591c392b662a9940b24a913368bc84cc939b154c4e64acf84aa09647c44ac584aa098472b49e593ca3d9a55dc63b0da645120b5c16b1576099c7a44abb9c7209747254a8397d20e045f349cb9396)) (q (ReplayFast.packedGroup 6 0x28a2228c00f002e0cac047443d8eb6249ca3887fa87c726944d689a323be26f2054c0e7020e0b3c0d38127024a00ec0c881f70d4e02a20fbc0e70912122c2a384da8323039c01294c32ab65282054d735034e06ac29080a9135a26744d18d9f137902a61f18997109a25a2041c54b087a1a9c899801b120e0d6ca9580c30499006e0c9857127b50036167800d06ca02a4a1e86770f1e0a5c063891703ed0036041800d003504de7758f1d24a2478c03acf3b05fa3a8a00dc3611449004648e88d6801b020c09b80a9059e11440418191001a19d43c589cc801b00440418361032200340e7813701520b3c7a58bcf05f20bec18991f7008649f40a0808500ea006a0c8c083026e0efc05482cf032113f633786752372482402592e52775006ea9c80210c2e4b2c93e400d85de0bb43af801b001a49f406a4137859e04dc27e44859cee0bec7324137826e020c1b0801111924be41df80a9059e1ae411683b5273212145e486659e6e38cc78389a71e5d12162b186652b1e454c1f44137a5f20b3c9e789150b924e648fb8b188107020c09b8045061b563ca1f878e83ef0b3c44a86e4826f0b3c09b830d1eb504de16780a903ee020c0088137090a3dbc18683a90d7203bc4448de711c63d04167950b0dc5238e107883910d522261678f6f07521ae4077811702160f143718e87258a3d044e1853f90725272186c0a9059e00440fb8083026e12147b9866f1ede4e6418682550a7e100c9bb8fc7080e3f2229fc01103ee020c09b8485061a095416780a91ede1ae437188e3041616dc0778975116e43b4a4e8e8b021637c401585e8861b0b3c054801103ee020c09b8485061a37dc0158f6f0a7e16dc7b9866f27321ae407786e3111217a4471d50b1501222e004801301a92226201840d08164ddc7fc45e980aa1774a45430d802202a41678f6f0a7e3dcc33793990d72045c08583c50dc64b145408ef90b6e3a3c18687cd0806101c9bb8fea8a7f0b3c100820d150253f46fb4485859e2d1c29f85e9200e08041068f9d090a37fa2f4c2cf041608240fe8e0f090a3eaa29fc2cf1f0a3d9c10782051bd63d1c242c05f06a34bfc3714137802207dc02c800701060b3c9cc91f72de2185c178408383ee02a400882cf0a7e511409b8059111241741a8800706161de4a0e8713098626c4041877f298a121436e812f0bda0666a188238810714fc05482cf288a04dc00881f700b241741a880071b62507426189b10e261de4185856327321e4c332917b258610f4449854b0012003404182390bde05640d38199078912163bf94c50dba17ac2f497b486a3004429f80a9059e51148948b4706a212145c14351968e53f416784852c1104de90980a90a7e004402c835107761384b7882f105de04dcb5143518a7e02a41679445002207dc9cc888b061601642b192130cca19bc1e284e1066a5bc499182f105de0d4400d800d00461d8c983917b087a566a445c53f00221e3c38785630982016417796f109c114fe0548011059e222c86e853f1bde029c4298a248a7f222c2e981df007e0b3c09482cf03ee4e6444585d303be002c01f853f0f0a1dfc006801121ba02a40d388e302fa0eec1a9453f8a7e1b8c998812291c7566c8bc488ba5f21e3cae28b1890a71d8c1ad45e38816178a2f2cff30497214c7e741f783ee08b477641f78152004416781f7288a17945a3824b01520b3c0fb9445034e1d82444c30b22691d8689488888bcb02a416781f7288a44a411b8129090b069c44443d3ae9e20c21e8c0dd0fca20da18bc58d0d310c367e482551fd907de16780a903ee0bce7e7830d1fe507de02c81f684972e0c9a3960883ef0b3c12586752252199436983170d3a2d1c17993eb0b5a17942f38b83021a122c0fb431785e64fac30680590d3a16b2179c3d107a612140c9424b80221e3c3a38335000e158c02c84c10f260bbc2a296f10996118c8fb40a985e60c5c332824d04960d843b1801b002202b405483bb06ae44cc2b187908e17028c8aa96cd0f25190ead88b0d16360e0459c460b8ec65aea175c0a305d517fea1281da81530b3c18b866528360934054812485e70c5c167856309820bcc1df888a85e7158c17984c186c254d218bc677062e158cb90431786ca0b3c33b878f062e09cc4f08882862f158ca3e876106ca19dc167894c85e72334b5d8792810b1b842f086e480b3158c3af870b0f2100461948563002202140d683bf059e0eec19386430cee19d4337866505e60ce43b19645240a1dac4e5835906a6150c2a38319062e0c5402c8111021a51145a388af03ee56148c3862e83ef064c3058b552059016635c8a010b5a238c02c86d30bd6445c28284c103ee22bc2ff8117288a2d565e98bdf17b2128c5ea41f7968e51147b7811703ee3dda540cf8f04aa3e4a0fbcfa50b6e3a44b77946480b303bc02c8e91206640b47f98fa508e207f45aa40599f163d5c7448f811e8e016431c81f691c7280447184889397158c1798085077e0eec3b186430cca19dc1938011059e272c1264a0187a2121c0c949cb82f6028c1ab87e9062a35ac6b242f38c8619dc46682f28a6f1de400d800b0ac6531c58c851727750bce32186750cee158c0088085034e06b41df9243059e14dc3c8875f139a51145b4941d2b8653241798b190a2e00349dd45378c86199433786750cee) (q (ReplayFast.packedGroup 6 0xc6c1788ea885c70b340e182e306a2045ca22829106150d4600782cd07e6048c36986232cfe576433b80d48103039c08380db024e0b3421e8083034e01b42908081135a0d4408b83f30bea1b4c31194bf07c626cc1b88a2d13790d460e1944505222542040c0e7020e036c09382cd087a020c0c881a72862048c04083330c4608e407381a303f252841fe8539120a4c22040c127059a039c08394310246036c21e806d24b20d44040443d837e2254a18812286a3031c8aa82f31749049e04181a7024e0cba0c8c1411252010c09141278106036c09380e7034e0cdc0c8848909161b8c29c84f30e8e531a0c8c06d0106069c06d812701ce49640d181070a421a9c36986b506a2064421e8451022e136c471893d122e009226dc451018e0bcc5a34451a88a0a445a3443d915e045ca228291144906460df81912b5d0d460e081f5258a00246f441a38d4a48ca0c8c83d007e24f2093c1a701ce0b1c36a86d92cfe1224245843909e613fc19b874d204e1c3c34540db8106069c03680e70a42036c1a88191053a046c16386d72e6652fc244909306e24f44511812717550646370819101ce048c1d281a7065e49640d143a5808a56ca0d1c6a101ce068c1d28a248323069c073811d022e5b644cf829b03210d4606d823701b6188c1668083034e01b4073852106a206fc0e183e31ee60a4c199895b24b2241a1a8c2cd01ce048c06d8619020e0d4410b893d279d0f8e07383e286a30d4416680e70246036c30c86250c46020c0d38107087a5284243802509e6010c02384d2887b039c091853908664ddc1998081008613521a8c2cd01ce048c06d86230106069c03683a506a20f8e3538f4f06650e961298f7327a245c4244435181b6188c07386f7059a048c04181a70a420e940638350874b2eac5d283e317c62f841d295e687c70f8c5f283c78aa60f1a1f1d1e1074b0dec5129259174d0d4604181a701ce041c040894885c707140df8ea883ef0b8ca0f41a3858e039c083829b052654dc08b81c324b2242c49e4191865e49645124127968e2e94ba08bd700fa51e206dc08300da59b436d86e5023a0b1c16690bd01b6288c5a381259c123ddc106902e81b74be4233888f175a39b4818825f1f9d020e03680e70a4207dc35280830012003c46b8351059e0b1c36a90bd03ea036c46b8ca1008a048206dc0db0242288c0209351065e223c8d98bbb17b639345e640db80763c8cb5b408383ee1a9c03680e7020e14840c881270a02055424385390a8a151c0d0952b06e20e7c00680830282166c2d58715037e071406d8ea9135a26744de9225136d020e073806d024e14042438545020e06442a3952b02aa07dc35381a1073e0b3c09284330a72140c27b80170d4215d421e862101061d32093c0e7020e06440e181bf002e07dc353806d0a4206740d18547028247cc24384f307c610f41d28451024e0b1c36a8f23061510f6167832d011e049a1f1c19d0a7a068caa385ab087a0b34093812507c60e94006914a87c70b347b28237038606fc1f1943d257d0f8e2d581bf0b36071438a8ea907c510f600b808f024e0b3c19b40a9ade22582036c0e7015201b408384db087a064446b82c7111205541a8832e91af049c01d812486a3041c1669431024d01b605480e700da496448e80e700da496405484db087a041c1a8836f1272250c46b943102460a3c4a4499788125baa4a4d54f0665250e49c80a906a20dbc073806d24b2136c21e81070a42250ca188123127a0a3c110966c92872d3c5a58943174649ac5cd4943829646ac9f78b9c927b039c09180c70186530caee493981ce01b492c81fb01520cba485d50b2226122a46bcb7116e62d848d58b6486a301b41b180a909b610f4073810711ae045c48b8025008a0d8c48b80e724b2242c199862306a208e248bd4a10866222a485c0e724b20cba46bc06d01ce496405484db087a041c0919431065d01b605484db087a039c083836706d20b1c33b806d1bd252fc06386b5024600fc14a406d81520d9c1b48677058e136c21e80e7032e235c03682891216048a036c39f0d6a0d9c1b48677058e041c14a811701860ff418d806c91af19dc16386e089b7039c35394bf0732437c1b4443d8152039c21e84db122e496446b891d859a0cba46bc91702ee039c92c81c3038a1484091806f11ae0dbc3b1835d06de462490996f891af070c0df8363052a19e446b89c7134a521c4f948d791ae24744ed94871465247648e89d3130604fc493c50d258d24761bd91ab23c228ba48bc1c3037e0d9c1b482c70cee0a5226dc1bf0382039c290811b022e245c11c86230666496448e89071466136c4f1491d934a277c4f98ad913f5245e0738521065e49641b380cb122e26944ef8e4d13e5245e47181c1120e26b45198a1713c648fc2ab813f02de28a496a958d00fa281a483c3e31c9a25c2471c93d1292250c8ef893891af26944d6899d24d626f221ec00f0152039c2ba843d0242049c14188890a02121c29c854508664f2221ec0a901ce10f409282c7059a22240aa832e9113551c1b3443d8152039c21e84f70a020554243853908662224464d4af065d22262cd93772312133a21ec0b103ee1a3c0738521033a551c0d181670a8e0e7c1b891f308a2222421e89df13c6492c4f3488993fe28f49258a32887b10f44f984dba47e) (ReplayFast.packedGroup 6 0x22848d1887f0ffa14343e28a11983a24fe7268bf891c3310460993e717dd213e61d8c4f18a6305c0b794630f5723d440188e917e50b8699c82910a320b843d591d10a1a19b445088e10ffa21fc8d187c58f8a1282170c2e1109e319c7268cbc909f4744451920b2532213c63c48e19816213c60e47ab989e314c6028c1728c6499c91142e1999e33bc6a282e11a85112eab386f70ca6112c3bd466da3a2228c9058c0725322fd22bfcc0123a2228c905929917dd128625486530afe112e225928507aa44e2148c4a10521184628c85750e4a05548d99259150214122a2c57502ee1d8cbb4430ba31200a48b5872126ca478c3d585190aea1d34a6391c1065e05cc308429187520a4418593fb0cda1c3c90996af0a32273c93e92790272151496590131466284405885530a124ecc0bf466da672238a185c8e1061631542a9866d23a1236ea5e893f23dd19b645091a30cda236cb09466d82721de41d483690ac2273c3fe91a30cda05fc94291dd0dee02c468487bf2d361dec1f381df04922be45e84127945a34046ab8cdd024e32aa185c5190aea281c392815523660e5492c850506162a0608880e3022a28f487384010c121b8a51ec6212c3d28a687e8c0c91c3273c28c89c912164ce43908575075200a4b4f96110fea4e449538709032e1a8c8e684572d290a4614888e10752484c09c88e318aa285e2a991d111421ff48ee8c1e91c71c3c2b2875d11c523862b285752e8e05dc3b1870f23721464aa4845b21160d8ca6493d106ba0dc41d6886723ca474462a4291942e0a445148c550aa6474445091a309d2236e37b88d78cda04fc64191cf196d19b63fe91dd0f4a3422274c5190e4a15d40aa85050ac247bca63874d002a05cca1b88d70801115e2b089cf10221464a5e83dd2a7646242d6975326490f7e37b961285230f7c148443588ae45ac5f343df805214648b591d11146482c45091a30ffa14342a983df0dee10d409f845718e24ab46314457909e2fa221ac7fd23ba50b43d28cc487bf14342a9856109a204e446d42918052158428c829102ea05cca63916b07520da428c83df08ae3b221efc54707520da42b081391fee132c60292ab07be1d64274846b053a578c33688e0852300a48b58291086a115e09f8c6b18fa32941708ca8886b0ea46b042918aea158440880290a9610d421b864b07520da44e785190e4204e48c48c0508ae1c2426585ad2a7613a414e883b2bc6032c14881d3262214142f5939088af15842a5864b0f7e47bc22d845709d20a7414b95e291b7477446d44e989d214446748d3d05c234fa514ca29145b154c28691d11142228c3fe920b145a04fc641884f18e528b68ee942d198d28a66808d571aa20b8466e4a17a672281c62a89c7a3a222ac4348c5b0556271a503cc5514034744451920b181a4a645fd48d78aea039c46b967f0bd6599a4ffd0e50d090c2e073830b11ad27ee152909d1aa127ce1bb8c1a93cf5bec03642e398ae0b8c62449df8e461c7cabc49db966e46ac586449b86fa2b9a245c37b180911de05f8aa6885f0d8c16843ef89360fbc993957708ee10bc24549cb803e0092349c6930d2a22d24e3c32b16bd270e195883a936f15948f643af86fa0eba4d9c5050bde5c9a4d6c377182d269e0da8f26848b2134654415782ae44648878244934b3b3476986c51d79238e47183670f2119fe33f94ac934730248358aea932f5cf462b437386e6306a4adc15b00f22e0230cc2c10c310dce1b98c0892a304544a4d3650732140c99f4943873205dc1ae493d9dde3c441038dd8874b0a4c1d2829692770a4cae88296873b27241ce83fe92734694b07491da3ba4e7c57149179d7a478c7f4490b87361fd2483cce719f6339c6748ce7093233d2471c68124e5236ea168bfc91af039c8c847c58dee559a381c3712ecd186633986190dc9194621f84048ad31564676433fa686500450f430fac424a5cb1742e18ab205bc3ab837311ae488c187886110c621443fe91a320fe0cfca0892ad0ef60b8431b80970ca21c0a294c5690e3617e424c921d07de236c3e2883f0a51235e2ac968724ce5882444c01f213d2156004975c8f6b0d7c79346ab81761ed2352c5450a8e0d5a350d1a30ffa513a29cc5390a8a1e42292c68f0a490b96172803687ff0ffcaa64549a24615248b5462586ca3c9a2aec07b082114860b7962289ff1c2c7b944f386ee036a26dc2c506ca0f12245c695097d11fe014939088a35034603443d84ba402a21cc36310a90fcea0d82f287c7555c2768ec486b71274b64435191422032188c3bf0306059c8e540c5818a4a92185c501267d06ae0d381aa85c71a4490641f786be5b820d1c0b902fd0646188921e824f1d5c18740db8a1a470cb0740c7871e427a061d50d18c102ae1a7834d13b2152a041c55d24a5019e033854b08fe02aa040c6ab127501b635c80ef01ce041c0368083034e036c09381fb059a064421e808105c650c4091830b0d4e1b4ca0d82390346094c06180c700a207aca5083fd1bd20e7c2a28547120a0ce41ad9133206a0d441f181f71d720bf47ad43e39d0e0bf473f43519f8e3d346f889971f91068e073810728620b3411c81230346245c0fc83152de10c2e16680e70246068c083967f297e1224a6085390a8a10e4063830b0b5a1a2c3c886ef2de10c2e2cb8a0f0b96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x229c655429180e60ea40d8829107c210ec1cf4457a52611060a393ef196d10ee0a3929127de58021cfd1d1115621a445087fd0a1a154c56f813f258e05fc1d9806f073d0f865738397828e0e5c6ab837d2c950e5e5f995e11e3d0a460398291072e0b843819290872f0a4457683a9072e0da41f08b1d07f7393457e43e187c21bdc2a991d12746228457991a3239d0f8601483a90362154c28c850d23a222843fe887f23460c2c25083e10ac2584c8f79253027247744838f2087c32c5c7268af6872f154c1d481b1072e2bf409f850d23a24b1c45088ab00de1ff4434817f07660e7e058829d02510e5e8b683970dee154c9d18ade872f146428691d111421ff443f91a3094215fcb09813921fa2b82148c3a9036258446298ae72c5a313c0b482910dee1c241cb8c3b0f56559a1cbc0290ae6115c5f98c310a223892148d5f70d1e0e5c2ac8169005215cc28c83a912560a4461d8653065620ec46986d1094a124c1d988630ffa0c2c0c1973f0272134c1e7839f07c21aa4622439f827e3242148c5190ac2584ca6394c9025e0a421a8d18519b50b861d482e0831f4e7c0c787fd09be0d421bbc7f506e2201a170c1b12c2101ce20f8072833b0dc438e40ebadda41e2039c07305c20ddc21d839f0aea0ea40da85190ac61c3c90991b91362012ca63877923123fdc00a812f033a03ac220439f8ee243443cc8575075206d428c85630e1e484ca638779231200540b9812f292e06741cf80eb81d61c9428283fb00ce0624965443b86ee138a1bdc13f0e3909161228cfe86ef0dec1bb43cbad560f2c84d88a107aa04e48d1972b09a50dde03983a9036a46cc2748c0b00e60ea40da91b305c20ddc3a891d1113e10ec8de93ef028641cc27344e980e60b84935837786ee0ea40da91b318090dde8d58c5285c301cc1bb82e109d1112e8dc83cf24261c3c2b1921709fa5e12170c5b90bee0ea40da82e1242646e402583d5079e1c3c2b185190aea184439281550a0a531c8c48ff70796067422580672dda273cb4b461187520b8451645f78aa60ea4170921302724f9454d45b987520b8462a456b8a1a4744bb0813f115606a496388692ea913ce7268a8689d30ddc271c073075206d4b08437ba42623e48c4854486ef01cc1bb84e3075206d48d9837a89c74ce41d489fd19b90dde1bb830506f74ce45004377a672315214fd2530eda428c904966a80e759cc039412786ee154c3ad975923b902a690981392e5101ce05480730a3215d41d4812706f6158c387844102aa532414f82918e4a14641484441a3a222843fe8553242604e48ee926b17f90dee09385190aea0dec3928155065626cc8f091d1115621a445088430a1a154c1b88377064a2fa45a682dd027e0ecc17f8209258d0dee935837b075b39345fe437b98c613cc638430b8a7a059c9444127824e484c09c89ad0e39049e0938cff19521d6c1bb830a824f26b409386f72be6237a093c5190ea215642b583ad024e46b44308863027204fc27187fd234647c463e8c992822287c0b784410a6901ce054837b02ee15d403985f7053f0dc48f04073a3a222843fe889f237a20fc28c85750b721c940aa91b3072a496428280d901c6039c08683ed00e62fe49f7813f09da4a143cd950d1896316498284e9188101ce392851923a222ac43488a3241622848d187fd0aa6287cb46864d0dee0cac4d98325299215841d989c10a32141414f874d286e100420b84d3111e04e44bf897d00e62d4a2dcd26b181649ac8e888a3241622848d187fd113e46f43a88a1f2d1a16e421d93ef027e23a437d814309da05240a284e702fe056c0b6879b06e2009c31a933f12d6259c97e80e70d2a300a21dd26b17cd0dee05481770aea0dec1ca843b0bef14643b185630e1e152ca6486a506ba41f41b191648877314c21d91b324b2043408a80e70e4a055408885190aea184419589b3187631145ab958d0bee30c2308c32b10760ecc8008e6110c6468c61d8447143d10ee21d84e9a4b2039c308443b8f3213a437b88df11ee21a44e183b280db10ec036437b86f631ac245c13f09161c768f3812686f71c741bd91ab2ab204e409f92131951137609f926c861704fc093d1ad075a13b426e928281534844054830b024d1516909870f0ac615d40bb87630a8a1e443c6836321ca13f4556430b98aa484c09c8a17242604e438785630a3215d41d494c7299204bc5148725072a0a46192832b2221049e054829106161f1428c8983024e1c9462a844b0656235c37b81550aea26cc28283ed2e820dc419294c90a7a069406c80e7109d235e8e888a12346235a3e2cc550a32260c2ba8a070e4a05548d992590a0a0364073811502220fb419589b30f8a213e8e8889f107e4c1462647c5993e2e4c09f850d2b1a4b1c03e8d3a86170a44054830a8897327c7268cf2861731544c18c43138e1464185814b23a2143445093ef0ffa21fc8d18cb10f8a32da185ccdf180e474425488a10ffa21fc8d1844a815302a41d482e18ac61c3c90991b9079e0c2a054c3a905c24ce448589c900520da49c885192d3e1c243889251239a06fc8c480a885c30a443908519267200a4170839b0f661a3c42788e10aea055428283ed23a2227c41f938d15022a9c6578e4d1a052a9e8e888a10ffa055455393e717e92a9e63f8cf711d2039c9874a81a3a2) (ReplayFast.packedGroup 6 0x236404940178e66005a059c027016510b60fd958c882712cc20943fd8e8e5c4a1fbc09511a90f964d68c5487c3174cbbb43cf8b9636921e5c55912650ec62ad851505360a4c0519602855f0abc57440a5814a580a1d7d60115bd05e60498733140505462ad85150ade53241fb892b2c2a05e40a883a0873f11c449b417b8ab615bc30e913f073e0f949da817a874301cc397852c82f705ec21b8494873f156c28a856f227e361434f87290dde4464307439780ca0eca1bbcc1d23022bb21b9c6c9205d0d4697c8fd4861f024c171c6ff0ad204fc29987a50f7623749aa42ab8b8a18a2041c08307fa443a049d1290125063e4268cd882b715c4397966a824f4aac3ac829481b710b42474093824e005c04980db25262baa049c09302b506267268cb4824f005c093809301b6056c8ef8c1a824f06240aa8575075246cc1ca817724b206d406c80e7022a036c09385630ec61dac2a5973f0856474444f883f0326005c5fb8c4927de486c2758c35260a145cafd9271269630fa093c093024e056c8e888a12346227c8de801718ba2fdc3a88a1f27de1934276937b0dc1024e0c780db012645b40c442a99aaa336459a88a71aa50a96014916a824f049c15280db0127005c8e8889f21660aa40498c1a854b049c15280db002e2bac9498c5e8553005c57542a581b6049c8b691d1113e42cc00b89a282b31c4c8454127802e05640938997054a036c2868553002e4ec44f98c5e854b005c1d48159036a06768d98332824f036c1d4801702b206d40c8899723a222ac434819d0a92049a0cec30506e60ec20acc0db033a05dc06d818f002e15d48e88189113e0c1492c883f02b2036407385630ec6152c21582e318bd067600b8c1b1c9a2fda0c7c02922d6062606d812723a2228c905801725322fda0adc01718bd056600b91d1113e302492c80d901ce315c62f8c5d189212749c24127802e302206dc01718a102a638792130ac6485c3b184fd0f1901ce851907d0b59005e8948073002e02a428c85630e1e484c8dc921724f20f3c02580db0e4a056c97293ab0b4d036e09380db0aa646e41e792130272146438792790ac6485c076918909fa12f43b1922f0ad9049e06d855323720f3c28c870f24f2158c90b9213075206c40769189299213f425e85a70e9e1d8c2ea83a1245e049c52b8b02824f3cac77082f91e35036e8dc83cf0a321c3c93c8563242e484c1d481b101b603b48c494c92bca44d427e832f097a169c3a787630baa0e841b38f2b1dc23c6c16082f9089632ac2928c6a81b746e41e785190e1e49e42b1921724262c3449684fd269212f457d8b390ec6213458d40a9802e01cc054818f075206c406d92130272523a06dcae9242646e40258ff70e1e158c28c94c90752056409c8adf0312036c09391d1115621a4155832b1581062690991b9009604e43878763031206741ae835706565b0c1b18f2507520d7419597a923ae3c2478a82f91db506263b181892e822b741b8836306ad063e5738169075205640c7830f1aa1063e909918923720f3c025877922323fdc38785630a3253241d481b115ce05a40ac82a5031e576cb31418fa42646e4025870f0ac614643b5818e854b05a49098139054a0aa4187c37d2cc50aa60b4921302722f8c0a389fb253a0c3c2888d472d5e3502152ccab177a0a941d7418f879e10e41b1908b10a64eec33e826f065657ec41d8d7a82b3484c8c492132372012c1e7870f0ac614642b9916d27261d749a488e313364e0c33593bb0a6e49d444940a980e6005c0ac80a9242604e4154837d031d0aa62a980ed242604e41548c07273e1ff443188a10556418c979895d16ee2a4424e8ccd262a335a154c553242604e48be40a9855202a457042a981da2bba0c4d2130272588443188670ffa47940bf895d017e2cb4b578b3082b303b490981392c5a2c34b948b3881db46e41e792130e1e158c28c872124de4e4c3ae934903121d343c8863b232e03b429391890b5903b61a191e281b7154c9f28b20802f01cc00b80db01da0d440ac82a908ae0d448e3837717f50aa6039801701b60564076832b05520dde2a9856a85532af4154926923a1056607683511486498c0ac4351875206cc8b6961081db2b9c0768396861707ec0404291a4c629920acca87238e2a1206dc073002e036cb16855302d20ddc1a840db85220ea40ac8553073e0c2c5788b1116264e8c37b80da873f0ea4185926b05c10c2e28c85730e4211fcb4f93bd02b61c2448c91cc82b314641d48159125a24bc390847f2d3e056c6ea429185220c2c2a99185180e50340b48a8f14f2051c2869264861758b4148cae70aa60a44228855321fa503409f8afc8523291ca438a4481b714643cc81590aa646ac8e889231242291c45080db07961ff49178b09061647bc3df918d160e0f542ae8b0a82b7146438886150e99005e0398291002e0e7c21d83e106fa519c405920b2e6e32a409f96ad2ca2056c4c1851100de28f469f43e1abc20f821cfc3a903620e7c00b8400891f123c993440195f62ce409f849b0e390d461a89293028e41a49f78c7287c332ac78f8d5686a357941a88f1f07c10b865819487162505664ed8b38802f005c076d16d05c1005e1d4847f0d461a9c4e487210ae614640d8969f0e121c448e68017003a008407681590a0a232420043e198d6)) (q (ReplayFast.packedGroup 6 0x249ca13928502fe059c14e820f0da2069407e879b01624dfc3618d631752511475995c51011013e012804f15be038e89483a9036210dc455886911421ff42a98174809f024c21b88ab10d2006c071814924b244a41d491b3036a039c5d2962101be228c44d8513009e2fd45fd93cd0dee1d8c0bb857500cb158c93d404f886e22ac43483b301c6052492c91b322520ea40da810d01be045400d836f009e0194a5b833f04962ed20a4c6a317cd038e0bb8575086e22ac43488a110861ff445180930aa6006cba0830f027e0ecc1b88927284e05fc14e806f0bea05e402787631fde4f441ae82dd05fe071ca8d83150471013e3818582804b44a401281790d524b745734025a2521004245837b24b246cc89483a9036a0454071810d01be04243548763072a05dcb9f85750036024c28985631fde4f441ae82e7004a013caf181490afe1bdc5d783e913c9013e245837b24b244a41d491b3036a1aa43b1839502ee037c00d85751fde4f441ae82dd0ac6039c049851317e6315409f85690dee49ea00dd1290752006c0d8809303a6013c83b8ade809f074c0b984371146482c44f90b302f205b439683770126144c15781692c52051c948895717d245cc1b88139003e29944b0836300f6158c9df8bed1352013c5f891192b090abe0e9801b15bd074e0b98437115621a445087fd0aa644a41d4801b0362498c0bac13f0766249c0bf829d00de03f40588129148505ce8948bf302da006c0bc80930a2644a4308965122da57520b6d1290752006c0d88377012605b42a9843711421ff40b9907715be04fc7938363123905ce0b68437115621a400d817524c60ecc0b982ae82eb05b400d83af2e8105ce21b88ab10d222843fe80930aa6006c1bb9263027e39349ab83b3124e05fc37b856301fa183c524416da252006c0b680930a262fcc09f8e230e3a2ce20b6d5e109362ce20a4c0930a2644a42768719253a32aa0a2c5750f4d006e0bc8155028a0ddc0a481d30736005c1d496650d1e0e5c0b684510e5a59542ba85630036059c0ba8173086e22843fe85530126060c5fa81392c4e2fb488b804f2239006e1bb856302f205540a280930292074c1cd801707525994347839702da1144396875d2caa10dc4518575034a006c30380e72a960cdc35886130b3e07b419295c317ea103c5f64451886e227c41f93ef1c9a0f9427581670a62069406c80e708fa30521cbc179225205141d481d3029210dc4558869036a448c0b3839707cb10dc45087fd0aa648620e9c149086e22ac43488a3113622843fe889f237a024c0a281d307ca1b4438c84512ac230645f4813f07664a14361934087cb05e41bb857507c9074e0a4817902aa44a41d481b523661374368414982f20ddc2ba814903a61e641bd83e5aeae0d8c3b1839502ee49641ac80e713b23fba0e9c3770b7205e20b6c15507361cb4b2a875d06c605dc92c91b306ae5d4407380df0222038c08a833705ce091c0c985a70d6105260bc9129075206d48d9837b073605142d091230a8e059c9708bf302f2055489483a9036a024c1d988652416226c43187fd028a0ddc09f94792902060ca13817f0dee155c0588e9d02da34dc340814882db17e4477414988d234da0a2c37702f24b7435c815504a644a400b83a903a60f9436884dd01de024c21b88a311361c64ab08451115621a445087fd0aa60ecc5f4896f12e64fbc09f81450292249c0bf8183041e009c0b6869689bb44a41d481b508a210dc45087fd0aa65d041b8819f09ba2fa2368cc1f1c9a2fea1f2c3a9002e44a40bc837703a64b741bdd12907ca3154894845106f631f20e9c3630ec60e540bb9259236659141ab8359036a0ba417388a9058e042408680e3289600940e9833686ef05e435487290da2024c38b8c6122da0dda368c1790e521b443548583927e307489483a922da49648d980d9036a039c21b88ab10d2228c44d889f237a20fc04985130766318438c93cd2ac257bc62586cd0d86160a394d12907521aa404995930e5206c44f68ade8e5305e435486d100cb024cba08371086e22ac43483b32b26227c8de806517d211444078bfa80cb01948b6925901ce2fd4a6e8bfa8da31b440bc872d0d525d041b887ee8e2f46d457646d18d521b44381c437115621a4451889b11421ff444f91bd01260ecc14e8c610e322fe4ab0813f0bea4a14b4146d18d520cfc049959317f50cfe0498437115621a41d9829d1146226c45091a3113e46f438c833f0bea5582245d12918aa122c5f946a9a2522fcc1878c528d4710dc451920b0126144c935940517f51a5e9b582b48cd7431c233461d8e2e1eb230acfe905ee3d9a308d12915cd0cfe19f80928c1f0d8c33b908a848b091466d45f78bbe079cb2e869688ef02e423b45b9a2524b7462a45a992a206421adc69106b5169e01281d3214a178411c4589858e5872157c2af148515fe47387388ad711445f4456990924f322a4c017075249fa0adc43302b642c2299d363143114b628a855b2556033c3bc894a8a4f1aec46845258b621d9a27ec3bd0f4513a612e899089cf00b42d444e38b6a5e8a26fc0950f61134eb2d890e87ef099c1fb44bd8d825402252c2072da912863b48942892b09dc4dc449380561cea247c4490ec911fe085893088af09e42c44451a47e024a225c02d142510ee2db8a0a886f) (q (ReplayFast.packedGroup 6 0x5714830824d2fa5038ea5481a701c60e3c1e24161875e061c0418153027e3b2489482531aaa355c0b086ff034e40d40119441008638ea1d7c08302a604fc76491290ef2094c9a68e6d017211dc55983af139e1fe421bcf7704ce096c818843582ca3f3a0c3c08302a604fc76491291b62094c00b8d291a56156496987511a4e10d46928655213240c447a95c50d12200c7bb8561139e1a144ff864102ce3f3c12d8186886b005c09f8ec9083e0dec3bc8253059a188c7f9902f086a3ddc179826302ca40c221ad2f904565134b778d0c883f094c5c581c92cb63dda207c3c31c7505d61228d56804746240a080230ab2031ca4980e30a264b4c0ba437b84a6005c55081b501723a841f28e2882a7020c0a9837b039e013a1bdc08302a62fcc129837b06dd054e18783bf0106054c3468329064e0ed409f825309fa103c75194972cb63bac0e48261158e22cc5cc42a985f207245cd8ac7173a05a4568415dac7e27fa0a9c083061e0dec09f825302a6158c0ae851924261c3c59394c7065a04bc20f415d86c204fc07185132df20aa40ae95b11c4505760ae8b3885530efca4b840e82a70aa40a985190106094c187837b027e0efc19684d328da143ca21841f8a1e0ed41df8475081e361c77581332b9a072478e8ef7060e2dd21bec55904c60984420877a8553020c129836d061e04fc1df9493081d057e3488c4482a70c3c1bd813f02a6058415482e30a26336c0af8b3682c3355459c96071aad054e041830f06f6094c1b6837d0356069c0c99493242a054c1de816118a24b4c629440f9d4613f44a081411dd6010c1308e3286fb020c129836d061e04fc1be83af01720efca498ea3224a38ca1f2c77926990ebe1d78ab082c304fc0418cdd1aaa355c519871b0a26156437f89ab2922239432c87f71a8e05840629638875f4b4c557437d9aaa0b8c6ab437b8ab61454a6942af84a6073c1b641c7834e46ca0c1c5972ef1057658d884d1619055e219964124a5038607086550cae345a070cd2f0cb23452052d4411eed020e5d7830f038e05740708bf3010602940c182af03160ca40ab42af86ca2fe20c1d67117f1029604180a517ee497c5f4415795060e9c81440a58f3a14542ad835f0ade2fe453287632eae2fbc05291d28107020c0b4920706522f9a041c08302ae42845f44157828e05a409c879d055e44fc53d8c810dee237c47688f5216646f4401931d277e4d0c95180d918f61a3cb3f8c78810705a490387510ab20dec0c1856d100a0dc447b88df0ef60d7c3b88bf717ce020c3ce8bef14ca194c0ab95ee86f70d7c0b492070ab21dc409c879d227e1bdc46f88ed11ea42cc4019467030a0dc45f38a65010602ec5f740e186fa0c3c89480e106f6314a070c37d038e057489483e5027e062c07083ae87cb314c628813f028e05a4ad394e10dee1fc421c964e86fb071c187815d22523c7cb038c51065256d20aecbfb038e0c3c62a83e502ba0ca41f2813f0f3a103c1b28ec90a1e04fc764832716be0df453b440f8f3a14542ad94d31ab62ae42078401884a3fca1f2c15d07ca107c200837b86ca0dea20fd67118c10f960ae83e4881f05a428988b301e603f4843440199be053468443e58f3a0f94606814d183d0f9653b8c5f18c222ccbab96bc82bb04fc0b488e90ffe156c3ce920b028e29dc0ae923518710ebe0a381690ada388c29192b0872f561c814437782d20ddc91b87fb25090dee1949671067f0cfc9094377870a420a0bdc0171849055e2ad80ef058a48d47f985330a5a054670480fd1cd9020e2ac855b0a2a176c1f8856f02a21bdc46f88f51006060c09c8d85297a1a7c37686eb05d205ec0ab80830a090abea9e9652838f44a45f9912915ce071c1879129175e0abc1b2813f06520ddc1938ec90a1e0d941cb80ef001a0dea1cbc13f1d922d5c537837d80f2511c704437b94de5cd462a8c1718a2313c5ab8c450a261c642fd923b12a90dde2b1838f02aa0d942ba876302ee46cc92c8357034e019c18c85051d92130c90242af855e158c1b2813f071605dc764975f24090cfe8dc870f23c6012c5b6953328390c3e894802485bb30a43488c24838f44a40e38bf2852304e4b0941c7838e05248948ae7175e0a4416e8329055d0b761c5835f05ba0f141618a6e85bb069c537429186520a44157d709182d0a4609f832d06be03bc764850f288e382403c8b5683a74cdc0ae41c7a25205ca0c7cb3716724b4c59a417985860d7ca544175a8524abc680417398a60b8c62841498292107c012416da41650120a4c04f0292005c6468d3505c634ca0a4c01718564b4c61640e39aaa33f40c78ca68127005c614404f802e2faa012c017184d006eb6c8e08802f024c00b8147003610dc451920b22e622ac43483b302d2154c45087fd030a03f41d49129031606c483b82908037006c1bb875d004a1cb400b814702d24e1c8c1401ba2520ea400b818b0362051c0b4801b012641dc8c1837d17c62acc05c88b319550096894962d002f0094027801715be009402780e3002f005c01485490869005e0149129002e0ea49f7974107ca050c1b88167033e06d4501916d0f661a3c228404f804a013c0a4974101c60eba0a4c1490ad61b420a4c3a900360d9c21b88ab10d222843fe889f237a228c049855327de5d0409f8e4d07ca0ecc0a184ed06e2) (ReplayFast.packedGroup 6 0x453a38ec5ed2a161c740fa47298a3e024238ec01322da1ad238bc5692b064302322c5e10d661abc4678645265e43e2388c5eb090d17562ea804d03ba0b040ef407d96a201f2352c5ed0c8e07eca8581f5258a0c5400986b522da1a949be86b68e0717742db860129564b62354c1f103e6004ca1146a38b6e08346dd84928d3f45b4a41438587020e1458e46978b9243da236ca1508d91a462f085c90c5d1a3601f8d5e8d0b0114026846a8cb71d3432cc725065d06060df908f0f5e06040ea96cc8caf009c03f46498c92371c0798dce8c9303dc07e8e168c27209cb824611a1c6591a1bec5e70e960df2307c00301b9181e20384168bff16f49ad851a8b83040c85f45a781ee42fa299c7bd10d501462d38f77008a09fc29985a71eee09fc2b48fcf0b620144704811929ea089c7d290c720560b5435c902d080e1f3428840518b4e3ddc13f843f00a23e9481684a5117221bc11293d3218e40aa2dfc96d2055014603785ed042250540fa90c71d22014481596ef27a600b443a87d700fe16e607c902c8b4f15a47e78637087e09742d08e0929ea3e9410094f51f4a17742b48fcf04ba18dc2d8910d1d2240b4363865f118a205c48080352b4a3b222d0c5b1087e124c40d87c70486197a2c1c2690c8e17fa2bfc4030fa6186c816456d85b215ae1e187c08ad3191c29145578bb2382421f845f205a40acb7786c10b6a261c9e94555881a40b22a6c5c1007207fc02a84092da252d22a4c11905a906e60dc86bb0bb218d4a5a974b103e227443b86f90cb514ce0fd81d6873f129c299902d073e3a42299c04722ad129e70484a7205514b61138df904d2174c2ea9035205616fcb2d8ec88a4709b49ef43d7846a3ddc2de843f0a5a3f3c29185bd0e7e100c20e902d20561ba401c887107ad14b608c803b2151148e7489149105e1f1c374902c8a2311fc74844ffa1d240aa273c27322e1137631b94092e0d0ad636580fb21c20ad487992608973040c22f8959205607ec01684092f4e40bc36685b50bd2084c7d244a7adde4f4cb3c81d08937173c14088bd2066247c022895913ba3f3c8ab81fb042240bc81686391d223e94360839e89170454793447789ce40aa23ac0d304fe094c068c0d1205911a6366853e88a716dc2ee8975116e22e4876881503ce000482d4451a9d2000c82d441b8646141220bc4431211090e363902c83a7177430188992e0d074635d94e281a33ddc7048db103a240ac06881fb024a07fc121841b082e3e942f384e5222e0c8cadf40d1808e16f4704802b0a36206440d87d50f8e226406884510b26171c817840d0d8e129403f8fa500a2074c0fa44519c124ddc201851700fe014402980551d223e948a391a7094d034607784ab096a034421cc4390cbd07467bb85bd1c1200ac6d884090886112c484887303f604940ff88c710323e9437481d10bce40cc27286d72a3a07d418a806b2f5a507221cc6371f9d0aa604b809505523f3a21bd02d01fe111c55484af1549107e81690310dca110c20f44358b9a4dda20fc243205504360868f26880b047479343af822e3c9a1cbc5d11f490df63a28f68847b40c47e7863703f6094c11a8227043640bc14c8fa5080a17748868e90847743b4413941f047608f474880050b1e18e40f39033282a3e921bdd41b12b20bca1bbd2f920550c4e08b8e3a85534dd4748424583fe2d1a10cc649233d074e0fd82330462089410c902f1c123ddc7d285b7272a52ac4ba415f82be315203eca6b00fa294200dc20503fa080c817801b1eed072e1bf8396830f096c7364175ab0e15e20b0c5552d41056e32590fe82931b242d8974a814f165c2d18684814b0c4c47e825511fd020e03d851110f6482c0e94043808644a45f940438046054c0418253027e3b243bc8563014e056c052804302820c347fb8133136a1c2c179811b1e4d02961298e6d029202920adc08302a604fc7648023014e44a42b191890a1e1de46d88253002e34ac4fa841f02c247dc02180c50c260c347fb812f026634347bb9017283a144417c84c30e1e1c4c6938333279a056c44d8d1b0a9a34941668675237613fa0b0c253002e39b405f8d13014a57143348f7704b609347e740a584a640c43c782670149029e09f8ec90ac61de4129934d1cda02e4894837b014e0526ae28f7704b610d2053c25309821e3c3c980a71526450cb6683b906e9038e1308ede814f094c053899f0f2a1d8cb664023804605240a9808301c61e745f940e384a644a453f80b91cda034c07183e52979038e53f8c9100f6382401d97928047054c6d8808304a604fc7649129030e0ebc0e5802301c63fcc21c8f771c76098c8fb8043206215844e78ff713fd038e3bc8db104a60b2421b81411fee075c0998f77283a072451d871109922e6c32a89ff2061008e0e583af030e020c0a9813f2252008c7f9816101c605d46a78b3705460ddc2294175827e3b2412982e30ea235341be86551eee571481840e3a952069c07183c525a60e3c1224023875e061c0418153027e3b24894877904a60b2421b814103ae04cc0118f770552405a011c1412312069c0848023018e524c0ba443784a6010c02484371cd9072e1d780ef030e020c0a9813f1d92094c35c82cf1fe610e47bb8e3b0396098c8fb9031087e158422f8459205a3c9c815890d0972382221cc77904a6)))) (q (q (ReplayFast.packedGroup 6 0x227423f809f047e3824002851b03ce3ddc9308045087e0352028c0512062000c2b6902f03723f3c12181fb057a0b241138e6d059612c45d842278b6245c406990a9206610fc023803b094d06e67d282430b620b2415e82cb03f62ec412e825f1eee39b411380450aaa4ea43e68e9080a3005c7d29031000607ec2bf902f00a23fcc36481b91cda09945d5829b03a708ac00b8e0901fa0aec2998834837315fc817903100a23fcc36480171f4a000c0fd81b9047a1b94816860703a609cc296847f01de14fc74841d3a0623fcc36485b10bba3f3cbe9863709ba128c0e9423d837215fc817903100a23fcc36480171f4a000c0fd8f7704c609a4748810b134d06e62bf902f206201447f986c90b62005c7d2800303f6382411c8055008a0334139852d123e0c34077843f0a7e3a4499d86dd206627dc3038d2f0c6a17dc0dc92d12e9503368188ff30d92005cbe980cc80a3000c11880031c1208940288e6d0afe40bc7d29031000607ec7bb922910362264252902c80a315fc81780172062000c1cf8119044e00ec8548f771f9e09745d582c1047a014481986bb012515562aa8e08873f40bc7d28243012616c40fd82cd0582034c21f8051206618d41cf44179fe6005c8188fcf2fa618dc20b457f8ada3fcc8188003083e08b48188ff303f60fae7bb83eb046e38221f5c5bd04c6005c00d4309802e07ec1f58f77045e382418480f71f9e0ae441a87bd2c8e139c81943eb802e098c2de82b3106a20cc40b87bd113a4e540e694cf1c1240ac930843f07d515b611980028a9312bc550453b9072591a297d74f220514b6051827327d912c605c8a70893f5d3c409444b802e29a2026ce6d2796548200dc02b0b8240b2001c04d1f4a000c7f9903100362d6420fc6cb2059105e07b942a87af40cc35f8610856b040c816400380061b947f99031002e18841eb801b168e105c70482b52db20a6a15ad02d1fe640c439f8e91056a10fc20f441780360f5c35c902d02060aec41a8817219a146c22584ff1eed000e00186e484d3438c4cc40039fe640c400b826907ae000c70486e10bc23afc816902b08860ad474890311fe60f5c81685e11d7e40acb6c8b4720623ddc14d841708061cfa001c3d7168e1ae402a8611206640b408182bb106a20c440b87d3104e146c7bb8691080615fc03f8e6d000609cca818fce87af094c13282631cda548c7bb426980363fca0ffc03f2b150336871886a809b03348188fa51cda07fc026826907ae3ddc0ed82c3168e431c776849f0caa2d7224fce6d05862d1c05f846717210f5e00b8267006248a45a3881905861f545c68b8b07ae382408984399d22137c81643d781de015403f84af205909a62b6804d83fe005c0668e6d2062013416382cf1756099c05f8f770cd62e22026c6b904d21ccc0ff8017019a39b47d2903107ae3ddc026849f205e17742d886011172227443784390e22295221cc5b1017202ec296843887af1ae4399801704ce1c0c5a3902f058a18845c58a55205a12c45c3426983fe005c0668e6d1f4a40c41eb853b0ada10945c682691c12177c247c243205d09a601380ef002e2e345c58b8f0a5e15243e887db10de123c81590c704a609a47e78097018212a4816453b87ae07fc00b80cd1cda3e948188f7704ce48a45a388190faa14ec07782c3171e14bc34b854980aa195a297c017080658dc297453b8ada0f5e0ff8017019a39b481883d71eee152416382cf1756431c05f84671711013635c8e6d1f4a40c47048027009a40bc2d881db058a2d1c86380b92dde17a20edc017169d013673681db205a013407f902b08ce246a0edc0170b9240b40ed80ff058a29521ebc6b9002e099c91485bd168e206c16382c50f8e2e2c5c78a5501764d9c331875524ae2d920ffd0311f4a033473683d703fe1b1a1ecc133125107fe0ff8207004e3ddc81785c91e4e14ec0778115205a3a44223809507b240cc2c18fcf04be4e721ebc0cd1cda3e9481883d70baa382420283d7134e1c4616297988bab005c7369031040e40bc36b902d206603fc22383d91d223c9c1e18115153e175423346c79c1210142a44697880a38222efc5c90d2e18c46fc902d206610747e786bd0f6e40aa29dc42505b1127e35c80171f4a1b5c2e4950f205a40cc6fc8253058a177c31a8fcf012e08fc5348c27105e127cb8043d79f4a3ddc0ff82011c1240bc36b902d20660f6474881130a9109fe9e886b322de4cec38841d983b2075c2ca9424848b14ec9b840e1802e3452066c0cd01c215a41369031206609140878e91205a4f4423886bd0912311a122c26d05a903860668549021e04648188fa51f9e3a448168e0901c20b0c1228f7713ba431c81785b1040e1b1cb7787cc848b097412240e19f4a005c08c8e0920621cec7bb827f2b460f5c5d5878f01c11cee0ff8b4e8c0f005c69245498ad6269a1ebc43f1f4a2774863902f205625b42a48e08819b0f5c2b4826d1f4a40cc00b80cd021e0b3c748902d27a211c42448c24819b15a481980a304da034c9f680cd087e3ddc023803b205638242a6902c87af0f5c13f917487af0f5c36b90311f4a3f3c7bb902f205a18dc2ee825d040201443038b47221a40ac163861f1d210f5e21290311f4a3f3c7bb9033002e09745a78c27175607fc10082c71c1240bc53483d7205a12ac611473980d2) (ReplayFast.packedGroup 6 0x74434c970b0a1221e2086c0d100063ddc8188ff304c600e481986bf04421b745d840fb80723ddc81880d11fe6098c04d801700062eac14d80a301f617b435a801b22de08fc4a4831c803740c47f982630b7a1ae400d86e481f7034400b90311fe640cc35f8c29206203447f990330d7e00e40fd8f7704c6005c00186dd0446382488d851a80733ddc81880d10136000c01c80fb1fe6098c2de810d20661afc5ac40fba0623fcc2de8263021a1b8201cc0fb20623ddc2de8ff304c6043481986350d7e08241058e09205e4d1c2f38329062a3afc8158039205a1b84221915d283a28fa07dcf77206216f47f9826301f6043600b85ed282a08bc74894ff0d723824104802b0b4d03ee8188ff3002e40cc35f80fb0dc22e3207dcff30412082c1b940d19eee026c00180d1021a17b407d82bd059611b48b740fba062026c08685691cda000c2f6821d205e07ec07d916f047e10e2086c003043a40bc0fd809b206240cc31a86bb0372043415e82c9042906e6001821d205e40c481986bb0c6a086c70481fb0136005c07d8d25037239b4133936726262eac21f8403057e10da0dcd0330d76005c136822727a2043c748902d091211c468e40fb83f6005c16682c1044e03ec5d540d18006026c00b80d129ea50540dc8569045e382474882c71cda0b1435280f114a9034621280d0842b089c07dc2671cd9034600b8b4f000640cc81880d1024a1b6c20282d881a336c42f39147129e54742728e911c120c8c4d9874b22b611dc816409ba06236c4001809b0d72034407d8ff30d9240bc10b830881f7034404d86b9206236c400182110612123a068c09b2062034420f8ff281a3026c818800301a2087424740d1884a3f3c8188f7704ba026c35c801700062eac14c8215171603ec81994f505b2032c0684215802e000c10a903329ea0494186951c842b40c404d80fb8d7a40b204dc00301f6084c07d81fb013640c47e78637002e000c7bb825d0b7a04347f9823b042a40ca11dc2b3106a20c440b882708a1085610f81fb1c12105c19387051d21006e0fd80170446006c70441bb906a205ca01410d83f6086c15e82c90596382453085ff087e475207dcfcf002e40c40018215021a3fccbe98377052e03eca0a8e9114120e7c413902f10620acc15b820f01de4b8c70440fb821a40c47e782151fe65f4c1bb829701f618dc0dd80171b5a40cc1cf902f0b6217641d28b97128a43d41598835106220cc45d88b1112e08ec44e86030ea641ec0b7970b0a125c721d2cff3041e382400183af0d190e7e001821501f636c41844377a18e40ac8ba839e81f70434be98ff3042a3f3c00b903100060e9407d8376874b3fcc8188637002e431c81585bb074a50547488a090f6e20bc4138e6d0f8e20c432f82b7087e03bc06943a5a18e40ac81886dd2a460e7e3db8e6c86131724134c23d2a3908568188fcf00063ddc12e810d1fe60a4c5a3820904163824a88902e821b109404dc0170006026c0fd82690422085c10a8ff32fa638245d58417052e3a44372902d020604345514269813640c47e78637002e000c7bb825d17560a64149821d04360b0415f902f1c1234942d0847481373f3c00b903100060c247f997d3013603eea0a8e911412209c41880fb056d026e1348309002e5f4c5d58297008a3fcc7e790311b5a36bc819958b0f1e40d41bb8d251a5e154c3b989a701de0adc418882729d2027404d8535113e47421bbc3a50db90dce8178d971c110c2600b8003061217b40f9830da58a0c32184c2691f9e024c00b9031061239b412f8bab058e269a186c31506ea0d4c607430993ba1b6a134d0311f9e18dc00b80031eee09745d58299052609a42f694f506e607d40f98e0922da0c3409292c5062a1b5c1ba8ce284d3005c7e790311eee09745d58293053216f431b800304d2197c21f830918510dce7bb80171b6217b4a7a81f503e6382418681250dae233c11e430d97562e342ff82c7087e2152184c0171f9e40c47bb825d17560a4c14c82c710aa365436d4269a06640c412e88c1104e4524748810f228e1b6c16c424d8dd655c2121d415024508fe34f8704847b179c6ca806b0e7108be2f6871d22dd074e00b8a9e837317b4b63405181e2112a01dd7ab0979001600497908007000c0fd90311f4a005c0288ff3000a00ec7368265037240bc36482691d22074c11741b9a0623fcc73681fb03723a44116822fa0623fcc7368265002e3ddc14d92292676205481988330d7e0aca0dcc265002e07ec8848835102e48a404fc22d1eed00ee7f980171f4a40c40fd809f205e1b240dc8e91045e00ec296827302164cec1eb8e08807740bc7d281fb1eee08e4085803b08a6100c9b4422f83f63e947f9902f0d9206e4748825304c611fc7bb8e0903d20dda0dcc0170a7e03ee07d902c813f3fcc818841f013d0336129824c813f3fcc0fd822d07d500160288ff3002e40c400181fb1f9e5f4c31b80051cda025caaa84e9252a209c7bb80fd10623824159822f06e5001602897d31f9e3fcc00b8fa52062000c0fd8005205e17742d886c9019a09a426e8e090ca23a42002c051000a0a4c1168002800b0144be98ff3002e3e94818800303f6001481786c9019a09a42888e08800b0144be98fcf1fe63e948188003083e18dc00b81fb05660c2441a883110663a4440b87bd104e)) (q (ReplayFast.packedGroup 6 0x55547bb828d1cd9011e7f980191c12005c0018e9101ee011c817902d0d9a10346928aa31a1e048c211845f120a34541fa9572808f3fcc00c8017008e40cc81686c51851011e7f98e091d2203dc0fd8019002e000c0238fa5042e40b402690a52836048c5518aa1153a12a484a8a9e809b3ddc7f980f7002e3f3c179942b056216340dd40478bc2000c31d85c31fe6382474880f700a607ec6d88107008e070c00d85ad13f245643af85650fd1011e0018ff3002e3f3c113809f03ce163ca15401b802e000c129827b04ea079c1588e6d1eee162cb478834803310940238e09002e000c7f980190d7203e40818209041e3ddc81789590bce1b4c7369033205a006c0268e9104363f3c1258639210248c2026c9590b9e1ae400b8053012a11c406e87e70fc6224441882b7049602fc02684b7080618ba081c0f90032011c0818e91282a5c5c371410381f2006435c8ff31c12005c07b810320660ae441a88310fa61f8c37180530006170c816847104da03742018409012a40ac736845f26ed040e07b80530d72005c00186d3205a40bc206822304d903e6081801901f21b8a081c103047a011a081c019008e040c70442238faa20dc15c41039d223fcc07b8221205e40b420681fb0d72005c15c88350fa6254c01582131eed00667f980471c120064817820f020608ec06c9415044640cc3618b9705760ad452c42bb834e123456441039fe6382400c902f008e08ec11e9033205a103408186c30bb2083c00b82b9189e30cc41a8831084622ec44b94e50b1a1a6424883dd187909cea29821b04a603ec7bb423d864e1c1211dcff31c120064817820f002e3a4407b823b2066176436182b9106a20c445d8897205a1034238831729c908ee7048e910032011c2f680030c763fcc07b8053205e083c00b86b10d5e11bc11d941b08da39b4129809507a2442211dcff3002e000c7e7809901ba1f8c41883090561027e44a82f28033011c6d880030bce170c00c81fb0c560ca41be4019808e179c00c809f21de03e61108046813f3fcc819902d0d8a000c2e185e71d2211c41108b95212618b200ccdb1000608842e1823d0031011e70480031f4a027c13982cf0daa0b2c36c9033205a40bc10380f91d224dd47e7823b008e39b207cc0f914a109ce04f8fa51c123fcc13986e31f4a382404f8ff304e640bc2ee82030d72015400b8003205a040c29f8e91061a079a139c203002e000c36982728477081c00182a90ba2189c7bb8253017e431c2df409f884a027a023c003021e2564143915701a63ddc023843f0a9a40aa04fcfa51c12005c7f9820304e63e9404f823b1c123fcc1018055002e000c160902f061a40b408186cd081a0aeca35826c83cf44140f3430d84a64cec184c2f3112a092a160cff30406015400b80030b8644548168403020608fc4c0826d8006186c03f8e6d005625647bb423b9c123fcc10180171d2209b4817823b04e740cc117902c84db3fcc70480f70406005c0018999104643b43ea883105620dec1298e091cda38ecb6b90c72ddd08ee001863b0b86268488a85e10d6242541fa848723fe1c3c29c409f9f4a382400181fb0476027c9ba82c9057a3f3c119902f04da40cc1398e6d0552189c25886c1205909ce001855701a509b6704809f046640bc15e82c903f63e94816826d048710fc2068055000621ac4b6882320561f5422f861b1cd9027e11d81fb1c123e9402a801700063fcc507902d020608bc819823f013e40bc11c86cd081a225415d8e6d0e0e20d2117c103045d027e7f98103047e3fcc0fd8055002e0ac441a88170f7a079c2c59395013d08fe7f9800304a64cec9c182f30972092a11dce0900063a4411d82c9057a0cb481680f9048608fc817840d04da29bc5388a6b093a4254536426da05a382400188bd01a61734736902b08462292121d02d1d2240cc2388a6f14e229b4257909314d508fe2e188bd0bc259ec4b2423b9d2207ec7d28e09002e000c7f98a0f01ee40b411790330c7611a481785e115761ac41968629212a0fd48ff8687090e5cbc129864b05620f4c7e7422f8d8a14ea113c0171f9e092c2974223932a0f1210dc27528a5085631d915083a30c8420d4019aa2600642f3915f0b8618b428f81c10c7652cc9048f6883731c3429c402d805a138a0a8c10b2df9043651a817c81f716dc01590be81a31464384874c8137053cb7d40398c8200e4466404d8c4623aa01cc7630fd1006e0a88df71cb603fc7f64013af0238a2001c0030036084c001809b0036433c06880390bda5054a85899303ea139c12180130d6a0e2492c80e88073000c00d809b219e3fcc81890330d7e00e45ac80030136006c8678ff3009a3a44b8b90ef205e164c1078e0901e700fc0ee404da062000c04d801b219e3fcc8198017009a09cc73680f309fd01368678ff3002e27148638e9120560134079c5bb0d7e099407989eb21e60ada068d0cf1fe6005c06885ed282a264c2738649048629a2068d0cf1fe6005c81890330d7e30a401cd0cf0dc1006e04d800301a200e407d810d0bda191c4a6801b22de0e343b4916d2332113400380150a1e5574b78401b80363dda086c0fb007207ec7bb903101a23fcc0019033044240bc36e810d282e02c42ec86350d7e098c2de8017056643d46278835106220cc2ac88171176225c44e851b039a) (q (ReplayFast.packedGroup 6 0x1dac3b1973f027e154c00b8c2b18424d5c93885170dee53241d040658ec6005c68f93cd0dee01920b1c163002e30b4ac98c2a82c71c948e888a10ffa227c41f8017185a309447485310656486c5a78211085a30820a1c06d002e0684063c04f00db030c0d380c700da485406dc14327dd01b68e888a324161434a028e4d00da2ff2063c0c300da031c27081a7242a050c27b91d11146482c28682cf02f20cb40b1806f09a658245a440c785622fea036d1d111421ff40d3800d038e472c0b3806d1c9a23a460e406d834e472c0b38f6501b20e3c8e48329038e474445091a3113e20fc286806d03260b3c00686b902f632dc6418ca3137a33ac10b92ad018e02c409c86f71cba135464b83e701b6327a0bdd1d1113e46f441f88a102da154c5f48bf712c6257c5fc875b02c24d0c111863508e61a54982823c80db05ec280814f00d905ee07391c513cd030e0bd91d11146482c28680c3002e2fac146d40517fd05ee061809301860a7c8e8889f107e005c146925901b2039c029817b093a52141ad84791a3210acaa4428d81860a3214fc15523a222843fe889f107e15d400b829f191234c46978e4d11d2564c67185311a5a4964392819b01b2039c1f682dd08fa347214fd1d11142468c2a98017051a49648d9811501ce1acc029900d208e1b2c24e8d232d423482146c01717d606867268c0e8187030c0d090970da24744451920b0a1a0ac4726940517f906860d391b31eca5cd406c81a1035730647268bf483431b448e8889f06b605b660a8e4d17e1030e0d380c302ee0e2c0e381ab242a06840a1866d0a1a03648e8829f113e228c0b682a88187030c14684e1056b4744451920b0a1a50147268cc32b263312158cbe71b3e2fa2061c1a72e6a472c359816723a23ce445087fd01862fd48e888a10ffa39344748d0281871acc06188e917f65cc45f842a981b22fec1ad8bf0853f474444f8c0727de31cc1ad8c68851b4744451920b0a1a0a34a02829f1962367c63f429fa3a2228c905850d280a22848d18be91b3e32dc10b946305374ab409c83df193d0a368e888a10ffa154c5f3925517f9092e065824a850f0a043ba85250e690a0637e86f90d2508f68ca823d02c109fe037801884f70e4c3fa40fb8ab203ea0b0c55102c1014e35c8052821b080438140a18142043213ac51f2a75034638f80d084e7117c21a413b82762882137c571053d0636ac9818c84db1db483e426991f21512033c4f900cd092e33f829a84874c5c95b423f88ba21b211ec6f9097d08ee78788ad13a22212117c8ad13ae3c3a114c9e5158a2612113c25306d5088e12982e4843b395c1338f568437005c59140c7834e031a10bd6db2c1d08562a88938842314644d941e78a321d320ddc3cd097603ea083c107235d06e69f092ac830f1a843f64161ad125832092c0371e6d048612b8fde80f712cc03d889b10f6482c9678412820f476451041039e5e112479b40fb8eae05bc29a40f9802e308a07bc7872015037664f96071661027e09f94e081070f540414099802e2c9204ac5770085018e00b8a4a80a70b74617404d896617e403d87c92439011e32985132be9006e32981608007006c001802b0032122c16c40038056006c00c82d31c1240b4023902f081a006c74885b900a600ac001825305023ddc09284931cc609b2023c04d2066382400d802b00320b4c0018287008e39b2026c02b003217840019115134218ec2e18107002e19143588721265e42543be89770371011e00185c31b6209bc1408fcf04d20e5c7bb402b8032382400b8003005603bc2dc8e91008e40b4b3b80ff084639b422f861e8057006c00c8003009a4dd47e7802b04223ddc04a844a8057013400d8019002e3e948168063206600ac7bb8229205e1b042458aa2805738240fd801b000601349ba8fa500c640cca7b88230faa40b402a8fcf0032005c015809500fe15245514063a05a382402a804d03f6006c00c80170006018c817840d09162a8c55082d70952094c1438e6d0552009c06095eb0cad018e001863b26ea3f3c0fd80170b8608a42f08abb1eee1ac42418481012a244c551891115420b5c91c91f9095e12a412987ad1212018c8154095802e0afc08781871755013600d80191c12005c748804d1f4a08748178095206640b4360840d08e2343c8498d1c812b006c0268fa5043a40bc1088f771c1200ac748805303f6000c31d85ed042a1ac423780951f9e0264816840d00fe36443e7409584de11b2026ce091d22014c0fd8047205e013481994db104640b43ea87e5081a11c4307807e809b3a4400d80191c12000c816804d1f9e09bc2b4906504fe0b5c09089490361013620685dd00a6000c85a851d0486208c736849b0faa3ddc015807e808f08cc00dc01b1fe600647048017008e40bc1078b4e808f006c00185c3008e36c413440479c123fcc7d282030032005c5a7801b9fe6382415a804703f63fcc7048017000640b400d902f0d9a09cc026902d1fe6006c81786cd03f6382400b82131eee0bcc07d404d8006006c8168ff3205e1b3400c80171c12103468784230b9a011c0fd8fa5047208bc819823f1756013413a8fce8037088400185c3205a011c0fd8ff30032382400b8fa500aa08bc819823f1756013400d8fce809b015400b80030562079c41a88310b16163c40b88272806) (ReplayFast.packedGroup 6 0x3acaae80da818f031c1d540df80360e4c3fa96ff005201ec97d82b480f7006c1c987f5009a1382036c4f50e4e452a026c82100374744451920b0a1a01eca02813f113601b400d804d2ce2158c60493d5290101f62b1920480f701b400d804d2ce21382036c04d00361434032855323a2228445187fd1136482c036813f1c9a501454481a3178e0d9419f8cc32902249c37b958123de145c65e97b107aa12ac9a7406d809a006c28680650aa601f403d84e1000e4744451920b11421ff42868553020a148406f806d133a0d9489a410596c64a2c631407b809a019400385530a1a01f48e888a3241601ec06f82b118e5037e286824325162dca03eca8714f2090c53d407b94f631fc5b1969d18c501b65db8bb904862f12026c01b009a01b41c780de80db006c026806d027e01942a991d10652393445088a30ffa482c188832700f619dc3c786f726ae256c54b407b827e3bb403d81a3278901ee529957d14bd0136193804d071e05dc00d83610ec60d64036813f00f6091c1ab82e924b259140aa80650aea154c2b1814f00ce1cbc88b807d124d01ee1c7836102ee1d8c0828358809b019403683290aa6393403d832723a2228c905813f27fa226c4508e4d0aa62e145bf8b81096a1c64a409427009a249c37b85f516f201bc8f784232eb62dea03dca9715362a5438c8ec5064e294a036c38f003601b403d80df82ee0d843b18359020a158cba4407b800e01ea06cc2f30e1638ea03dc065003601b45328155071e15d403d83650cee0b143c78def1276069410c864b1fdd01ee8e88143144901b603d925901b2037c003806c829f23e42b1867d02b216b2082c57527a23fba036cbf500da2d2203dc0df00360ca408286d1035607ec0a791d1113e46f4451850d17d22fdc0b7875b12aa4fe49a0816d17de1a3c2b2967500f62fb20a7c14f096a4744450887f113e46f445187710a1a04e42b1889b17d22fdc3ad871900f64d045f68517297a133c2688bef07aa1bdc05d844f0a4e1cd20a7d1d1028722843fe85530a422fa2082c0df06520412084ccb1196a0f8c5b941058aa64744451920b03562fdc1f18b48810712d4bdb406d80f20ab442b401b80da006c8e888a324162fe409f93fd23a2228c905850d280a302c1938b5c80db006c0328a748037006c8e888a32416143403281090106041409f94052b260a9c84d86f718be0e2c036832919a504165fd80838212006c8e888a3241622848d187fd113e20fc28685530286041409f94052b260a9c0d196a1213605fc37d80b1029e020a0b1c637217609020a7c6b90dee05dc00f898f187e26344c58c0923de463492c8c35189203641f740838c9a1bdc61f8c5723de12d461a808308cd041600d81090286053c5fb84e123a2227c8de934326521c644b0895f003e258c35c875102ee0ce4451889b1142468c286818b0aa6005c1829259070e036442d885d10b222744188163020a2fbc8c6828717e104168e888ab0fd6005c05d84ab0d56041403c82b282c725844af801f12c6154c0c3917f17de0a048c68bf0829f006c084814323a2228c905855317ee2fd41f180071691050e1c591d11146482c2868065028604fca0282a721361bdc03683291801050e8e888a324160ca41968be725162d22084c06501be564c53980df23a2228c905850d280a01941948a6681bf0194532401b9422006c03280df0212050c0a78e4d2b26341a0a7d1d11142468c3fe850d0aa6320c51882170a4250449568c9f02722f1405886f70ac2236c26a867925ce325c1ea855d1945050e0a18e4d2b26306a0a1cbe90ea21ae48e888a123461ff444f91bd0a1a154c2b38a3103761484a0880b12d4219345fb895f17de4d0c2b0863525ce08f434a816c821304242798a9a82131d4453292571c9a2a5a06fd1d11146482c28680df0212050c72694050652331a084d1d11146482c45091a30ffa14340328553021204fc7269405054e5a8484d817f0dee19340588329197a15843df91ef25ce0f5465d9581082232fa084d1d1113e46f41948a831de62f9a06fc06514ca4744451920b0a1a0194726940506522a2200dc01b1c9a307400d8e4d2b26306c00d91d11146482c28694051c9a207200dc0df0356474445091a311461434084801b190632dc65a8a31255a327c37b856123de01ec64b401b97f2474445091a30aa645fc00d8bef0dee47bc2b08bf72c4e2fb2084c1090287474445091a30a1a320c65b8a310536085a084c3290561037e8e888a3241614340328a651c9a501454d8a991512496c1948a9681b712840fb83aa818f03ac378406d8a3215840368021298d01b628c81770ac2273c40894c7029e09bc0754065818e01b4199806d01b6031c03280170a1a474472688a32416501499c8cb881b7013c063c06507261fd403680c72dfe069c15a80db243d031e036806507261fd427040c387261fd40d394972dfe00a44e482cf26e64beca378a1d28e60cd439380df1ee2531c2ed95710e820662036c2a500cb01940368017018e14348e880a99146482c146406582aa01b406185750aa6005c8e8889f107e050c0bb9259072a46cc08480d901be039c0888115009e04fc0b187632e7e02a40328d231a664fbc9ab84eb0dee4c147f78d19085647bc90d8d1080cb1d8c8e888a31136227c41f850d00ca3fbc215921b0ac6))))) (q (q (q (ReplayFast.packedGroup 6 0x4fd204fc14b027e144c38d809f29c21fc43fe884302fe02ec06782df020e0c0417f8d4f1a8a1bdc04091ef082a34fa067c17319fd027e5588a930ab24aba04ac0c716d62df45cd816f0ab223a43ab87fb100a214447b924717320ca42c08b75067a21341b887f5173901e604f836500f2021628c85630e1e46e4909805913621e443c794c72312012c33e85410d024eec097804c80f301e414e809f06ca1002041c1a1031d01e6894809501be027c1b280670106033c0428143196a355455b80791d0502161b28067010619dc3c789e90ac61c4ca3e80852595020e08480830287050c0214083996a35646aa8083156d04266408a9719fa04fc03c814e812b042406f80948213037c08481a58036010a084c1fb066a037c04f836500ce06bc084867709b61e3c18d817a82130694084804301531c642a988f11d8a02a2084c0430aa607ec46c88a3241613cc7268108834b063c38c81a1163633ec8b08a9283431c642a98ec5163a498c63f418f990634140c78d0082f707ec78b8ef71706080c0ff8de081bf027c92180ed01bd027e04f8095013e05ec3fa83bb0b0905ee06f817b013d037e41080de819f007400781bf038656dc06786790525064e410833482e731f41718cfc813f019c04f80c702cf2084021409f80ce059c04f83b502e6061e3fa815282e70ed40fd84fd008600a4a6895df18a6305c6028c5117e61bfc16f8737040a3e8a04fc16701be561c04f416780ce031a06fc1fb0669027e3fa804280fb025cb6f406782e6064c1948067038e0d7c161838901be027c0d0807d0dee2d241e38b5681bf06b41e2409f82ce5cbc033800d00fa064c0e383290dee037c573809f194a35446a6813f2b4d027e0a38c51278223945f987f7013d037e0b3835f0326019c006972f0652071c03e86f70a1a4744451889b01be061c59d93cd167d061e9e08aea829f154c493406780ce0f0c3da41459dee061c1008eea80cf059c033972f0129019e0c9838906be0f140b3975700fa59143b18173035e53342ba925902aa0d641ab82470dde0c6418a8563029e51f40a2806707fa17ca03ec07d02cd064e0b381732ce20cd20bdc5770045059e894816682db48e49af401583e607c42cf801505e10186bca80610111059e0b3817b0085059e00d817b0046064c194817b02da059c5889487160105b60b68217114e08420b6c16d05c1064e0bd81730326154c0bd81a5058606ac0fb816716822c048e895ff0fe604fc4518b3d1656249ca13851700de081a0fbc441168906ae0d581f70432564c5754219a3a2228c44d889f237a14342a98aff0e3257fc9a1873d04322bf20fbc55303ee142c38c88d924b63b1444f88a317ea46f444d93430e7a086634792c0835705b40d542078bea083c10386e50dc6469c43e8f9c842f4744451920b15be4a645704211a4c62f9a0d5cb4303562d120c9cb5b03262d74108925b16910846b038b72834b0694011855303ee293457f813f00f2249a0fbd26317ed069601188d91146482c0d281f7149e2c0409f93fc83ef06ac0ddd25b15bd06ae1718b02834b059c46c88a3241605b492d956d14c9068ea7e8d5c83432e64565926316dd064e5668abd2b262b1a0c7c13f2f3905ee8b6817a830f3cd41e1900682f7466c0b9833482f3080c77a4173a252061c0bc817307162b9a0b9c179065a31440b9972f02f2158c3b1947d030e0af4003832706be50a4573817706ae04fc03e97570dee5174978924d028a052c4d28c0682e7061c0bc8007065a05cc1c5838d1b9a063a0b9c35f02f20c9c196817329960d4c12380230a2a0fc42ad835f2c8a0af43b4817b26be09340c9923882e705e40b94199961a1c6c59b8b3308422cba0b9c007065a05ca0c3d129030e5cbc0bc8007064e0cb409f807d0dee3144a1495ac830f05e40c3838d0085064e2ad879d211a58fc1d8418782f2008c0bc8007065a061c2ad8c512c0e314a0c3c179000e0c9c196835f030e1bdc8948c51027e051cb03924d0e36336a0c3c76902f613d48cc4179830e001c193832d02f2062e286801b0aa615f4451889b027e4fbc87e84ed284226ac5884187800e0c9c196817900fa1bdc8e8801b0aa6228c905850d027e50149ab8b0e82f7532488394c682f3498c003417196ce2dbc65685fd192905b60b480eb17f5037e2a9857704fe14340a38797016d031e06f80c701be059e0a393ef17f1037e0b681670036037ca2a8ade81bf059c00d80df15d505b600d8ae302cf05e40b680df0036059c0b480eb02e231ba0bcc16d25662084368416d82d203ac5f440df81be109c3fa40df81be307406f832902b205a4075816c81bf05e495a80df18c105e606380df81be0ca495a8e4d02e231ca06fc3290036154c2868e4d01bd05b664188a718c5059ea2a86712521041600d810482b3006c57994871609050e00d92b5020b393457f40eb89e2474206fcaf315e2090c58140db909a291a063c01b15d902a600d83fa80f713f4200404d8e464baa00dc017003601348e8807b0a1a02a203dc57700ca006c0da91b3009a005c0d0404d809e006e03d801b2dfe14348e888a3241650140268c0b00f6474445087fd027e019400d96ff07261fd428688a32416501402680eb034600a406f80db02ee564c84d8bcb19a20d7c1c880c681d72a3cac98a8c81b70e4ca3787af0d4e) (ReplayFast.packedGroup 6 0x1ff49cf8aec80f31cb48cc40458712000c00383a90aee006c02281af00f22ecc1b087630ac61e4c1e28d87064e1b6441e8039053a435c1a98315028901e600d8577035e0114003807906c21d8cade85630f26034c6c38327107a00e40094079803615dc0d78f27064e006c00184fd00f20a845429263149d01e600d8b7124c62b3203bc01b24c62b6a022c0450712001c19382d5003615dc07440458006001c1b08bb3064e13f40228a5b173e2dc405c84b5027e06a2022c2a105462ad2001c771018e0c9c194800300ee006c0038577168e01e497c979903ae596c8fe84d5008a158406780cb059e03741df801881bb001c0eb8045233a5e6497c83890ee2047c06f80dd1bb6271449e820f02f1037e27e8de1041e3cd2065c577035e370c06540798ad603ec03b8007168e2084194800723a2228c44d88a10ffa15dc03d80df1eee01e409c820b062a5bc407240fb877a001c194882100ee2d1c1df91d11dd63c5c5c188a11146082c18a87fd11363c7406f82f701cb2f045e2850b259101de03b8771018d01de00183290ee201dc0728327000e4be492c91b3071220f48ce83bf07861b7499d80dc81cb039403b92592366001c2bb83c31c7611fc00c40e580ee0efc8d94077864e01da06ec3531e520b9c06e40c38ac20324b0b40a789de030c1c140778712208419480070aee01ec14e8077035e0efc072801880ef01ec2a8800700ee134c0eb91fd0a0e01141f4960f0ac222848d186a1014e5a84076c2651c6501de03d829d000e0f146c38eeb04aa098c1308f071e6e01dc719834d069e582489782ea81d7097c7df40778aa21dc403b96a1086223d2001c01b00050376acc80dc81bf4e7c9428adb24ae2b4a001c327000503761f486ac814f03746a44087a5f21332001c329000620840434003814e001c2bb80df077e0f0c00180e5af320c4a06fc32900f61dc40638551000e3c9c07285070a2e583c31888a11e6a1ff43198169030a0994a8d80df1e6d03966c3800709a63bac130826304aa38cc79b8f072f5e11841a6815c81bf20f477540cf95ae2eecb038bdc8197298cac98a5c814f208419480a7010f001c0438adb03762b72054cbc1177e57fc5e240a7865202a428b83270ee215dc0d78f27018e001c2698eeb00f6098c13082551e6e38cc78397af014e535423097190187028c9a640a98aee06bc19386311e6a05c4319816901d502567758f3704ce38ca043c16901d62e92042ce4d02b1020e384892a80e3498c0c5406780362a2a023ccb7005731c49ee8b008053056c128402398aa0e04602400780ce01c4041832d064e001c3ce802b005200340638983008e030c0114047818e011c0b7813f012a144cbe58b0d166e0b7c38d814b0eae037c91e404799fe2c6cb038cfc805301c4041879d000e0c9c0338029077e069c0238efd008639340434047800e0c9c1968084805318940338083065a01c43ce80c7008e00a4628404780e21e74629402980ce020c038879d0a260cb419380070056031c0548043072600a44c180470c3a4aba023ccff19f633f46608cef0dfe011a054c13f1306033c04a85132f96066204accd9029a2cd2042c0c7019e02a40c680fa805701c41618067019600ac33c80850b120efc4418296810b00ac33c807101060b0c11b86e48057020c03880cb0f3a02141b28681282e08ac0154087a4c60562042c07101060cb41618067010a0efc1dd81a7020e032cadb85610ae600a43d687af1dfe1cac393806d04961de409881d5231d0216033808300e21e740038327065a021c06380e5010a5be4021839301290216033807101060cb419380070f3a021c07280c7058604fc2b080cb004600a4a6887ad0f5e13d439587270d1e0fc42ed82ab0cfe4b9c076808519b634fc6a785291a9503b66a68c9d203e245c364902081cb031c0674095818e0254054ccdb029a2cda04ac0fb010b1bfc0dc87372c62301a041d129010603b4021408381ca02140418094810b0d94042408381da006c03380830152041495a8188815332049318b1e810701c407280ed001a006c1b28067010604240548cb114822cfa084c1090152393458141098bf6142c2b192b5101a228c44d93c10dee5efc09c95d709a22c6428b90e90c622ca464b40ed81ca490c076819281cb019c0728107818e010a072c067018e03945cd810704f6064a083c47b06522dac1718b9881f733f466c81cb16690396410807105860cd401487f527220ed4a85807881bf0dfc57340799fe600647d281fd040a3ddcb6c902e80ef20a45d04071a25201e4038807701be039419389d313aa03ec66d83651bba010a07dc327065a3364171800681cb059c5ba40df80e2019c063801b06ca06bcac384da80ef01c403c806700ee037c1b2856301ca010a06fcb57065a001c09f80cf18a6041c628407780ce031c1b28071060a019c00d856301ca06bc1d384da80e3019c038836501be0c9c00380fb075a01da07dc0df000e01c41b2948700ed037e0388079012b019c04a92430086006c04f8e4d0b0d027e5b1809da4c62b0204ac365010a0cd203bc175008501c603c806704a6031c04a832d064e001c0388cdb05c63362038c13f0296027c5138a2b155e33f46a98c9d02de15643ab91af2d624b543fd87ff09b2135c03b807110a204b442280fb068241bc17f809d0e02)) (q (ReplayFast.packedGroup 6 0x75a0c6c25305a1062e12982d28313094c12441818cce03720bfc2c701b905f633c80dc8287094c344413784a61a2a06ac25301a9041e14a80dc81af19cc06e40d384a60db2062c25306dd029e1298366814308ac1298351003102760038eed000b0d841df83bd018a44a400380dd039e0d8406980a1001a00141de80a7077e0ed42bc809d01ae2dd455f8b770aa650ba04ec09d16f9035e16f8136814f0efc1b0800701ba073c0e48edb0546301c1da85791dc20e1459f837f1a09028606983bd000a0efc1b0800701ba035c0538d771dba028427789470b3102861df8d7706c2001c06e81cf0012028408385911d363ba43c387812b760e0a06bc00701ba093c1768a350b31029e1de83bf000e03740e780d71e120be417b8f151d3e1e1c05340d7800e03740e783bd000a0efc13096f3077e0d8400380dd014e1e0c3c581070b32359c06b4107877e029c3c18361000e037400480a122aa35e489740a7800e029c06e40f7a18e20f48ba814281a720840228152818b001c06e883d22ea549c3e54023919a5aec3c64005877a0d84003817d001216441df810722ea5bfc00780dd225203dc0028427292e03141f280230f0e5c62011c023092d00260038003001a034a002c00f077e001c0048005084e222207bc04501ed05f61de800702fa431cb2d91fd163105f61b083bf02fa001c06e8a3709dd05f61df80368047006c0118c1682f343b430940c38a1e3b9205ac6470169007e00f80c282db007c0b64175803e06020abc01f02ad01ce00f807282e7007c4ef40c5803e03120b8c01f23d105be00f920882cf007c1ff415d803e16920adc01f2af1056600f92c2828f007c88c40c7803e4b2a05bc01f214502d600f85ac8117006c015407194725a4412e821c805701c405a800701ba0114015875123a2022c0b088a30d1e193432a889b17ea0b3c36f85f525522f9a015c04500e200ac05a40718e66011403840b598c21e7462a80b5008a006c17040b5808a154400380dd028e02dc44f88a11146212c3fe889b2416031cac9848d02d24e7c19c89bb137e02d4639414f808a4f74633414d80362bda0a2c3b506b9050e122955e806f001c01b40598b46165c00380590d1505066858d0d1a361264692413d88b61314341413b9e5a338478e412d8782001c01080dc817f15843cf94d509a900de2cc80dc800702fc1df80070006037401b891f01db001c06e83bd01da3c5a08fcdcb04ca37fa084cfe71cca095c7e140fb962a3ad2001c003000e03740e78bf5178602fe05f83bf1e6d000e05f800701ba0efc0928007023e037405f8003045e47dc1df83470211000e05f811f0f4203ec1e083b72252001c06e812d012a043ca53929f000e037400187170249000e3e1800316ad04b605f800701a6025207dc0070592034c07d40e9800e0374074816a823f02fc08f800701ba0ef41df8382823f041c07d410999363bac17b8a7d1d7903ee1de80fa820f001ca9240fb81f602fe00397af119a0ef400380bf107a1a241df80dd0f0e1e2c4e68598817f042405f80070d121e1c3c597af225203741de83b5064e15e408389cd0c8638fa084c0bf000e1a2407bd6ff008502fe02280f7000e037434481cf0f0e5ebc326801b0212301c25480bf2f6e2c1205fc0bf0a9e05a4b1788010ffa2204450844f0af60f5428397b08213001c34480f701ba073c08481692c5e1ffc90592988213001c34497af008a037404281ce820f0de4b3440f7800e1a243c1912901ee041c66792fb02a5041e0228c0081ef001c34497af28b20c14177800701ba073c07b82df182503de1df8f1c814b19dc06e405789420da2010cf071dd6096c719401d9dd63c7417c8f3a801f005c007897680231cc4295400f820e0ed41de800f06c2001c06e81cf038606fc1148e6f206e1a74008801d1ece3efc17c825d01ee403a00ec1c3037e3dec89481bf00420074567825506761e0c22c8d9313c6152c00d817c8023070c0df81c51eda3f1412a8fe8801f258400380dd0b56070c0df81c10b3607140848057025a047c0078e3f002204ec18382f9065a1c5472a8f9a801f04b408481070b56003c00e859b065a1c5405288bf23125c6209dc1c3037e07040e28e3f00220c1c79f8f3d04ae38d2096c057020e001c06e81bf0382071408f893503920efc3d4411f876a041a02bc969020e0ca41df9129000e0db402291b3145e015c49640a5800e03740e181bf0042003c0e28bcf1e960bec0a080a482130ef4083c107000e03740e181bf07720bca083c107038607141a98970820f070c0e28374816b04f40c280b50275041600385e501b9025600380dd01f60f0404a40fb800e08ec06e40e9878210a2072c2991446037206fd6f31dd503763b0801b175d033e03581d08197005c56140a984ee4f7a04fc01b004901e66ce8d9280ef364ca8b8d70808b01140638045000e15dc921807700362da49318e4d15a901de02283270ad6158c0038e8100ee006c06c82af1dd60724726809e80ef001c1df83c301b1011603c8327000701141c4800306c2001c8fe883d211607647944045808a000c00680070652032c5a380a9000e032c19480030ec60d842b180770f21032e001836101960d8479340cb878638ec179856328361302054c553015101de37b83c700ed000e0228003038e2fe48e8813f1142) (q (ReplayFast.packedGroup 6 0x206c44c802d0bb24404a72873308164ed4a6a86e7116a18e46f980b7843e53fa016c05f039a20644398001017e073c02b8181014a061439993b5019e02dc50d802d080e05e20c2c05f039a206c44c8001017e073c02b85b703021ae430086050bae102c20380cf016e05e610f8e0a819f15cc2b886b71b7d02de0fa81f30986033a000c0bf039e000405280d7275a001c1998139034e07f2000c1cf00ae06fc265805f000216dc05b40018b6e22dc45c90ed102a073496c905b1c8e0004a4640b78e6602fc35c800f0c02175c384815a80df001c1b4405f839e015c0d381cb038a082c1008f9d041607ec00384c32222068c2a0854306360d74a7c8da080af073c0d381c5000e01bc0bc805703f6017c14c84c32221017e0fd802b016e0be46d48fe52222082402f8e00816f07ec8028db904124444706805f807a017ca07833680af01bc0bc8057005602dc17c9050816f01bc0bc901e80af01bc0bc81cf017e069c0078007051a0a6402b806b00d207bc0ad86eb0986141202bc007034e01bc0bc829900ae13d428183232405015e03780bf01ae02940d38007016e015c0cb81f9030a4ed42f687b8832f003c18d8166830b003c1ce40b7800e069c0378179053202fc05280b7030a547c18d81f9276a17c43a48505032e3cd205bc28d043e02fc06b8181014a1ae40d381bf038a003c3b780b70bda413c8038e0f1cea5f447ed4185800e069c05f80a5054206141ae83688543001c0e7813905410a662ba85730a82150ca8f835d29f236ca0bcc1cb0056001c0bc8293044244443a5833682f3001c3a38221066d01be0e780bf014a069c0df82a30da605e403780bf014a001c0e7813901ae069c3a393ad066607f61b482a102ee0e541ae406f827200ac894829900de08dc5ae8b570aa2249a0bcc179039600ac00381fd0562011a0bcc1cb038a001c0bc82b105670a6c01542b183f65e320bcc0bf0da6073c0d381cb038a00ac7df8f9d201a0a6c0bc84cb102607347fe42ad802e42fa151c00705460a3c79a41cf839e0ab414b82af800e02fc0528368839f0ab40e780bf01ae02940d38007275a06141b4835d072a0cca156c1cb011644a400381b0839f072c0e742a981ae056c05b86f4839f0044015419f80561e1c00840bfa252001c04f80be827b4bc4377888713e2067a05fc2a9039607140159129000e06c46c380df1d463bac17e8f3b0f0e172c377888706d2436c1a58747027a02fc0e74015862a0052155c2a503490aa609c800705420a8e8948007013d0a868948025053f005ca478ae485373d9c80782f91fd10a6614c829b05f23f147338e050ba23e8a14dcfe31cfa3ec42e88e148533408c17c9056852f4ce40d2413b82763c1a14ac1b101bd0a4e6d58d9305f23702148c6ef2d890a3e89481b084c3185475e424f816e0d7210ac72d0649053e00e802a802300447b6814f20490786015807580ea3baa0e7c3430b9647fc847959f012506160bb836882c33e0482482fd1d99053e17e8ec0829b44a400b8b8a8283005c0a040b99aee35cc17b8d7c812b0d1c127408b81be00aa036cd771af609846b3404f8ee20da2023cfb11e8e0be47d1402ba2522fcc00b8beb00362b7c0b480470056001c0e791d111421ff49cf962f02722fbc1c6919b0ac201b49af402b80362b7c0228007039e14340278c7118e605a43a8802b2c1e08549248c6f11421bdc0a787fd05224e7a027c007039e013c00d8adf0aa605a405c8cb723a222843fe91a30d424e7c0c2808b193e04e40588cb50ac2584c28c80870dee57b404a40b980364f7456f404f809e006c56f8007039e05a405c8a87240e2a1205cc01b15be05a42a9800701720614a7587fa809f01145f34047809e0abc003402b8a161ccc3cc871900562fac14787512c1e058444f88a3115619348de889b10d24d64ab083b30d1e17d4361829d0dba2fd2015c0070f32142c02280472c1a1d4445082150d421bdc015829315e2053452291ef03c22bd2149d60d11421ff4a0c83cb14f10a3e5808cb7236a32ca146c00703b509b61368270833716ec890406580ca010a050c0a1000d04267d9810904be39620b7c16f03350a2e00b801b1a510a267338e1f05f639f2129cebd1fd20bec807409397ea024c0218045290e301a07bc25301ed008e12980228307094c30540dd84a6060a043c253010d001e00380dc847f094c11f40d984a603620ecc25303b100e61298038850f094c354428584a645d2141c2532699049e09380dc82e705cc06e416584a60592140c61901b909fe129861684fb094c445427b84a6249213cc2530c9d09de129891484e3094c3f4424f84a6093a137c2532a49056e0ad80dc84d7094cb2d426784a6467212ec25307c109461299382849b094c895424b84a60f3a124c25322a5091e12991fc848b094cb66424384a64f42120c253135d08f6129943e8477094cac7422384a6571210ec253119908661299458842f094c7ee421184a6557a107c2532675081e12990bc8407094c65041ff84a620f20fbc253288107c612991f683bf094c8b141d784a6430a0eac253216d0746129906083970a2c06e41c784a6077a0e2c28501b9070613e80dc837f0a3c06e41bb851203720dcc36301b906b613b80dc83570a0c06e41a784f203720d0c27101b9066612380dc832709ac06e418f84a6) (ReplayFast.packedGroup 6 0x506c00380e32eea0b3c44a80dd05e5038e0718007112a03741f940e3800e09e410c81432eea037413e83b907860b24087812728d215e4a0d81f50256024c24480e3008a057c79c40e3800e09fc07183531e5244cc90240e3800e09fc17a813a81bb038c22b80dc81c70efc00081f1112a078206ec3b50006002400080dd01a65dd413f81f1059e038cad585cb0c7a18ec19491b1226609cc1ae853d2d8904fe2e594d5275a44bc06e412b919e0942093c1430c7e14e42e597108243190406b410d821a0bca08fc16500165aca086d7d3112a1792074c2050291039607480e4816b070c05a40fb82d6041a071c2490001035e0668006817b3c2c0718e288167049c05980c480ff21ac412889910461f542ee80550b6a102c4b68603017a01fa059c10d04ee08f4005803f048e035c109822d0f021e2405980fb201609dc086823d001600fc12380d7042608b43c08789016603ec730825f1f7e09dc11e800b007e091c06b810d042608b43c08789016603ec6d382430a9503ee0908a0501f6047c70940fba1a604841a280fb1cf203f47d7904d0bc640fa07dc0fb04d904260f48e4881f709946b48d6d03d235ba059c23d001607540c4810d04ee0484730810901d6043486982771cc23ee40de8247045a084c0fd823d007e07dc07d8dfb1f32400c095840b00aa16d4059886a824304d41328120826b395c12c8e78824f0efc13b810d022338cc79b82651e2d0436123810d0ac2092c196824c821b1e1c06b81f7018a08f412e80d30dda174c8698291001605940a240d7a1a609dc29e854701ae1e1c12e846501b9035e086823d0016035c13b83bf0f95043613b81012252029c0d8834d0f9504060bb80a681af0d340c440b58bc202d2068c01b1541033e1a6826c817f0b2400240b7869e0912052c4470dd2542446040838672013a03ec1690aa6462c015406b823a045c0834057802e00ac894800700ae086c3878d291e3e0dc40c34057800e1bdc387802b054e04fc8e89643013100b6000800f0ef2143c37981330992049c4e540278126005600a86c50d96414a00ad0450d7e411a000d129000e015c0d88001005a00548998135001e02fc05294d70e661bbc0ad8519004e1ae40e581bf1c663cd47758d87021a17bc77b401580ae02fc0528001005a535c0e29129000e0cac0ed81b1002a05ea034d4f91afd00b6003912900ae06c400780bf01ae00b40b381cb005601d409c829f02a5015e01680bf01ae003c0b381a4809b44a40da4047802e001c0159129004a498c572402d80020d0c1574027817e003c013815b00020294003802d065e188c199402d85d20da2013c007017e18343048336800300b400081a70396001c01385750ae615042a1951f06ba53e46c74027805a001c0e7804d066e087c0fd81bf039602fc0c0817d01ae00040238069004e1ae40d38056804f003c01586d30bda05c435b8e4520363e347c281010b6602dc2378f850d7237ac013840d00d63df4a73920080d711141aa4069805a00040e78139017e05f405281cb037e193401580070dee132c261830300be4444422822111e6108c7228f851bd63df43bb8f81081a111469c404d808e00b400081cf017e1ae40d381cb037e001c02684c30e8e017c88881fb00d217b402bc0571ead01a600780d102b5015e7228deb1f16025c07e92b8809b00b4003804d0a324442026c0bf001e05cc016822103cd011e00081cb038a3d9a016c047017e02940038369005a073c0df81c5225206d40d880ef00ae013409781951252048a02bc001017e035c0c081cb001e001c0b98f8502ba0cca026c1a70aea00b400080bf039606fc0e2800700d20ccc06b8181001e001c0b7804d02b61c24154404d8d7218242f58f611c823d4402b8d631f0500b605f80a5001e44a4003802d00d605cc02681b106d20554034c39506490136016806b017e003c2fa81cf014a072c0e28007065601a46c488af007a0da43bc80c30a32020c0a3804d02b501a60168001017e02940d381cb037e001c034836880d700b42fa8001034e072c0df81c52252001c19b81fb04720abc034828f036a044492c406986720c1476c8ed71c42177403e404783960004775402d800e0ccc02385190059015e0fd832e808f000401581cf02721bdc181884511e6211c3fb80bf014a193401580070eee302c94c830e805b02fc007817328910006023802d0002015c05f80a50d7206fc007802b000e05e4034806b06660c8c0f682a906d101ae0fd85b70e660cac0fc85d70d46180445c881525b2033a034c0d70302003c003806b00d207bc0f5815b06664e6c2a0816e82f3073c28780bf000e0cdc399802d0002015c35c81c5005607d42eb86a302f237f417c8df482f3001c10581da805b00b40e7803d12f2011e015804705f23e8c0008179037e00ac0cb8fbc808f05e400081bf008e39f40cbc0570bba082c05f86b9000e10ec08688130e6643b40f28332808f00040e580470055061640992d8805b00b40bcc00103960714159402d805a00040df8fbd0055033e6e482f91b89017e10f9110805b015c10580ef0b6e02fc35c80310559000602f81cf00ae00040e284cb005a286c7fe402d9ffa101c8004001817e000402f81cf0996015c35c81bf0b6e39c481c803102020ab2000c00100be02fc02b85b7036e02940d383c9039a)))) (q (q (ReplayFast.packedGroup 6 0x7c004801301665e94b594027869e1e0c037401182120d1c00481ff0021007e04a8011877e022a004c01f011200240088026803f002401380110166002401380a3016e003c1df805d03be0a0c28782431b02007a02ec009004e0d1c0454027865a0422004c02700de0efc2b1805d0012023c3c682450ef259a4277408f804e0174037800901130efc05984ee80bb009c1df826f00de158c27781d721a61a1423580a3042d009e01380b3045e009c1b095ab015100be11b808e804f0efc02e8023000e03641de8089005e083c013402f800e1b7400197a50481009e01183bf077a001c017827b004d00be0448023077e0ef4003979f21a60d1c01584d50ac2247c076802e8113008c0448006804f001c29681108023008c0088007065a0762008c023068e001c1a7834d00560ef40088293045e125411f87be80470d1402c80270342008c044c1d101b5008e01381a1023e02241a3802b0046032c1294089804e0d3c1a3802b016a02249398895051102d609980268113009c1a3802b123e0a22013c347005644a4199916d12560224000819305360cdc04891b324b206d407380b50d66009a05ac6e50dc20a0405a4091805644a40d8801c811300ac1a38293069e03142b180bc80bb0d1c0a740598fea00da02bc02b1cce391417b8e1e809300f40038089012201741fc8721006f069401b4043a25206c40158043242604dc03a4043a25206c477581fb0a3200ac0ac8f2f23720314000805701023cdc00e8449224e38ca01bc519225206c4015814b027201640fd8043006e3bac0ac8f2f23720314000808114363cdc2518449035100de89481b106f21ccc1128049042608ac01b40598296001425695c70cb2079a002d1290362054c062800100de361c02c851901ba0cbc888800502f5037689481b10056007419782e9000a03720a9c51900561c3c2b191b9299243a400e414ba252051e0d88146809301244bd40cb844a0762063c2250319014e00b80528133019c7f9407d8e1e01ba002c005077a032c063916d236601f41de80c5005601640e48eeb21d246e203ec33901de00040dc817f0356064c0e080931dd63cdc7838e330062025c80a882d0fbe0304329804300fa0262063c0cb077a029c03780010382031c0a3d46d0055032e1de9129055606c2063c725001e00ac3bc851923721c3c2b1804b0e9a5324065878d0b8a051ca1b80c6800b001408480a7038201bc0a9802b0a321c3c2b18154800b054c0158339000a46cc1de80c5000206ac0c981c10a323cdc7838e330296405441590cd11863cbc0acc4cb098e0556a64801c82970ef40a9802b0296037c77580592f1e0c5479a82011ded054e89483c103690016002842e829b3cd43648f16829700ac89481b300e9052689481b30cc9051681f86c92075050e8058e611ffa3efc09dc033012e40542248988826f031402b4135a3de030a099c0c50341032e0998d7680b3053403e80ca805f00bc02c41339b060be46be412b8692029a093c2310319043e10084e88213001403741058236049200ac0150dc2024a074c133068655743d640e38736038a06ec0dd2b85038e0aa821481bb0d1c89380fa81b71de4066407f809225ec0f34067853a22b401181351cf239b405990d301b601fc73881c70b9239d4bcf82130212372a011c29d04ca095c8188fdf005602cc82a802300925ae4033402384ca434c81f81c7031e1724826979f0426384c0118fae80ff00ac024807e81b700ac0c7826b00ff5ae4144402f81b607ec116821301c600bc06e8e1120963eb403f903c81c73b3c7658dd300463aba06ec02f05f6406480e8fa100fe380a06dd0091d760bec7f340d9845a099a06bc3bf01890216042806281a736f46d382631b2500de78b8f371e6a3bdc01b8de0819f09bc0c180bd868a0d1c067406f81a601ba04ece751c8a080472440858512097c82a8067a0420bec76840639f8a3adc17d8fe280b3121470e40459f163f8412d8e7a807300e402c8067008a44a40da91b300fa018a033c03900ce052c01593ef0071019e894806700fa291a02cc08500b200ac894809d01b62134033409d810a4ad401c408580b22a2401c802b27ba021202cc44b008a00e63cc8152806f0154074402381fa178a009c013077e016406e8105002603740038641004600dc09b402380260efc02c8023000e158c902809d01b1008e01185750c82001c2e581370f0a00e2011c023017a157c003856f007102f60118641000e04dc2e585cd2a81008e0098023035d02be6c9854a80b30f0c00940238c82008c00980dd006f173c00383bf081d008e0039711001a04da009c0130c82001c01181370b96173c01b802b01a60d1c00e4037802619040038023026e173c06e84250179008e2b18013006e001c32097110b96481401140378026190406b85370026190406b80af015a00dc087800b0cde038c3bf81c301ba001c02c8fef02b213ec27c8d6b0daa1b641dc821d0be651ec18a8286821f002c33780e301ba001c1658d6b0a6e1dfc7f7403788ae14da009c037000e004c05081fe8027001c01b801281c7071c0034037806e038c06e812c806f038c06e803681c7038c06e800703fe08ec165803f02525df2071c007000603742f280070006050c06e80e31cd1004e06e8012813b028404e40e3813a0b245558e3281bb) (ReplayFast.packedGroup 6 0x53c49804031801200c2017c009006500160048005005e00b419b8033800e0ef4bcf8228805f0014893802f066e0ccc1158039007600cc048403ba24a04bc01e809b11f6042c0a8831f2b0a4d8a01cc117009900ce2658005005e0cdc10f822b03f6377c00489ef051e3c1c78b8eeb1dee3a147978255093e50ca017c009000e0efcbcf8f072af601ea002c009000a00bc00383bd065a5e6c114813503e100be002803d006600e4892850f006e04bc28c87210e9a141420c802e8073005c002802b005a0cbc39283d91f7a01fc722402d801208c41158030800b2784002832d005900c6114804e805b00dc02c807d0732010a002c9e1007a00240078005000e0ef41da8329045251740f8810909963fdc0618275139e093a002c7490e86278401e8009065e00cc02f800500c204741478117045200b40718036800b1d2400b874313c200f40188e330216449404d8004806715cc01b40319b0e018200bc0090162005c0188039000e00040838231006601346ef8d87009100ce01f8009016200e40008017020e08c401d8007006600c4015912903663c1c79a8f371dd6037c37789f100b20cc418a810f1ded00fe00480b10072000400b8107046200c4808803b225200e40038031036a04f400b808a8077002405880390002005c0838007006600c4118803f066d00e600b80b1001208a409680b1002e00241148031024d00ce018801701620024019822905b601c2019c031002e02c400480070002041c11a80330dae0b62019c0090162000400b8107046a00c4019805b0072010420e808c80730004058888f08ce001c07c4033801202c40008017020e08d4003803105b21ae4019803900123a347448e951d32025c2de80a48073001c018803901ea01347994039800e112a019c00100123f7c8298e97208a452423880f5105e00e442f869a806300cc0008031002e00240358f36806700cc00b80b1001208a403883bd046a1b640c540338066005c0588009007608a412d811d1dd500ee0198031002e02c40048001020e3e248268113208a16dc74b803b20a653d47d782012e9e061201dc03b2291013e0008106806700c400b80b100123f7c0008229023a0082018c0170162002432680fb00e2044c0bf803300623d5c7468fd90b7a137c22383f70fc21f1c3748fe129ea3e441008fdb0b8e10742f0974c8063005c00480b10c9a01c40358031088e3cca018c637012e005c00480b10c9a03ec038811301ca00c43ec87e1104e1f1c7ba833900c6013c50640639d1245244658f8b29ea3d1a018c017001202c4326807100d603bc06080311dd500ce00b80090162193407d811300e201ac077888f00c600cc03396bf0182025c7464067801202c4326807101ca03bc78387e10f8e04ec041819a80c7005c00480b10c9a01c407d8fd71efa3a4c31b80312d7e1f64413914911964104a7a8fa6807f1ca432d401780c6025c01f822b03ba16bc874958b01625a1402e8001000e5b64033806900da3cdc039814d002d01ce0319685016200fc02e8001045643a40ee85af00ce01b479b8637000e01a404b877121721982036c06701625a1401f805d000e013200bc0170002001c004802b22520da419c816302924154145801b052e1bfc6934069802e44a405d80d10366040a033c063007e08ac0ee85af21d202c4b42805d00025b640778067111e025c0008069028a00cc06087dd219a0f6a034c097000202c4004900b1ffa050c31b80330672030403787e10ee21b3a033c0b12d0a5b6401f805d000e000411590e9002e1b94233888f1a29018e01f822b21d202c4b42805d2db2018c0048fbf1fb600047ef86c9000e02c4372846701c1018e00480b12d0a00fc02e80011fbe111c7ec405d8476008a014c22b01e5009e004888d159e10f2011c00900ce402c0758e60803f018c144825704a500563c3813e8013002400a8007003e008c3ae82a5004e4e441994027801200540dc864b003e008c3ae85750d6a02b47f74023834a007e00480150372001c89481b100461de40988563003e0e8c0348028803f00542b180090372007a011d1290012001c0a3401580120684003802b225201bc1a38027052a01bc0048007068a016401581a1068e009c199916d0326098401193b5033200048949259236606d407386b70029009e004800700de008c1a28059000206b489484cb0992009c2ba805d036a0ccc92c80e708ce02aa02ec009000e01bc011834500b2132c0ce80278012001c037834500b2068400081ad225206c479b8eeb1c663cbc19b84490615007e2b98028802300ac6e080af05fa35d2004c0090022029c12680228013002400f8027077a008a013c011003e0d3c1a683450012090c01397b3047a174c0058207019a05d42d180370e2a1e24acd8086804f090c00f834f069a0d141a38009001e00ac01387892b36017405185230b2a16742d180732556035485484630236132c05c405d803e009c121834f069a01dc7f740278022031200fc0a700230ef4004c01f0012093400f80b3002208ba00fc009003d00460048011003f008c05340118022002400f8227068e035c059808a803f02cc3c3878901a6033a008c0b3014602dc00480c50de613243c380a7068a0d34069826c80130024a0d80090022088c1df806d0012004c2b080270c8209c2008c011064e)) (q (ReplayFast.packedGroup 5 0x29c3b1800924e609dc009c105004d00160008003014e031400280170012004c03886750029005e2b28763001e26dc0258156802b000c062800900e21e1c01880a70ec6000400a85a901d2024200ac0030012024c3598053008900160098003018a002403887870cea01e40188565014e1d8c002802b2252067c1a483430a960164219845502c205042118233066d004e0098003018a159411280f68027000400180c521a626dc0538005001e008c059805d0cf619a4111800d068605b409180652a590036004801f0055000e000800500260efc05f81290026000400680030aca02fc0648015004e11643c3845f0f065ec426a8ff72b3500561df80090059004e0098015077a225401440158012035c09240138012004c00b8022802700241de822900ba02cc009400180020efc026800080275e940094001802a00140048e331e0e378400e8339005e112c07880fd1d0a3c5c01980211dd6000479b90151056205c91484932cb2451c79a4033802a38cc0028de1005e112c07e8f17038200540178009018e5dea017c009000e0ef4bbd401d80123c1c00a8e33003a001c12b807a803b01bc00a8e33000a3784053801d00a23a1200ec771000a378400a8e33003a070478b80fd089500760008f37000a37840048f07002a38cc0188eeb003a3ce4017843f141a231440b922903f65054b2c402f800a378400a8e331e6603fc22381d2803b174477b91471e6a083435d865c802b005400e83bf002900760038009024a22541de802e802b002489481b5003a00540dd802d912a049200ac0051bc2361c004802b1dd601d406f86ef110e27c402c8333066e0c1418a81fb1dee01540f1881f102a00b400a8124805b00146f080010a363cda00ed129036a00140158779224e0a0c82c81ab037610fcb048eeb003a02042658f2e802f0f040924005802e58640028007077a00a61df802e804f00244468027120500160158017005a0014b0c8029022e037a017c0091e0e00bc775402980521bbc4f88017005a045c08c810b01de586400480591e0e3bac7998e851e2e0cdc12a821f046e3bdc79a86cd251d00b601480172c320014004804d005a1bbc4f88f071d463bac01a8059066e0ccc0fd8231043e08dc1828f171dee3cd412a8032805f095478b402d802e0134b0c8005011500a6014804d0056001400b961900e900a600b9619000a045c0f04017800a005c015802d005e00e401489e10b2e0a244f88059066d00e600b80051c3e00240158e4505fa39f40188039225a01c201cc017000a015c70f802b1c8a0bf473e8035005e00b40188e45065e5e3c18283151cea392404e80338bba) (q (ReplayFast.packedGroup 4 0xf0c0058007001a506c00580070ad60012006c00f001a004a005c015000e44a414280070016080c008400180020c7200ac0010141004e0008f768017000400380130476002c090810c801b098c006401380020264003401180020062007c0011fe5003600090308013000471d400580020bca001cf27000300040039129013e011c000c00d0026002400880032252003400081b10026002411180208003003400980050006031405387630002003c2ba8101002a1de41348fef0666496408a80e72976008a00ac003014e06448d98037066500460389783004500360018013000a031400480150f161e1c00696690451003600180a7001a0d0c02c800100220b3419b40118006031400a8787000a0034b7a80a70ec61e2c1a480110c7e565cb8840158006004c062800900e2008c869930d163100360098003018a029c3b18009001a01c4011930d00120214015400d8f161e1c0cf8211044a0032009c01700060314009827721a62c62009c015000200240094017800a07c200ac005000644a400a91370aea06c46c34015800603143c3878b2e310046008854a800b000c06280a70ec615940028015112a11643c38017033e04ac008912e802f001400a8003018a1e1c44a80010192029c3b1802b224e3fdc149912e802b00040028003018a) (ReplayFast.packedGroup 0 0x1129000a006c0018000800b0094001c0030786002c00380090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35253 : (runProg 6 (evenMask 217) (s35253,get4 s35253 0) p35253).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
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
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h30 h64 h76 h78 h87 h90 h92 h104 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u42 := (R u106 Z2155 106)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u105 := (R u109 (R u107 (R u106 Z2129 106) 107) 109)
  have good : Claims4 f s35253 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3455,(R (R (R Z7677 u64 64) u104 104) u128 128),(R u1 Z3 1)⟩,⟨Z993,Z4588,Z993,Z993⟩,⟨Z1833,(R (R Z5524 u23 23) u87 87),Z1833,Z1833⟩,⟨Z2650,Z6834,Z2650,Z2650⟩⟩,⟨⟨Z173,Z3675,Z173,Z173⟩,⟨Z1134,(R Z4834 u90 90),Z1134,Z1134⟩,⟨Z2038,(R Z5605 u90 90),Z2038,Z2038⟩,⟨Z2780,(R Z7053 u16 16),Z2780,Z2780⟩⟩,⟨⟨Z369,Z3884,Z369,Z369⟩,⟨(R (R Z1330 u28 28) u30 30),(R Z5245 u90 90),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u107 Z2239 107),Z5746,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2964,(R Z7327 u16 16),Z2964,Z2964⟩⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R (R Z4392 u23 23) u87 87),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z1585,Z5370,Z1585,Z1585⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z6280 u16 16),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3191,(R (R (R Z7478 u64 64) u104 104) u128 128),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3501,(R (R Z7729 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u92 Z1024 92),Z4648,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R Z1885 u104 104),(R (R Z5542 u23 23) u87 87),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2671,(R Z6917 u16 16),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z225 65),Z3759,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1213,Z4863,Z1213,Z1213⟩,⟨Z2059,(R Z5635 u90 90),Z2059,Z2059⟩,⟨Z2816,(R (R Z7179 u16 16) u30 30),Z2816,Z2816⟩⟩,⟨⟨(R Z401 u104 104),Z4206,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u92 Z1394 92),Z5267,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u45 Z2299 45),Z5772,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3031 107),(R (R (R Z7364 u16 16) u30 30) u104 104),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z774,(R Z4424 u90 90),Z774,Z774⟩,⟨Z1621,Z5416,Z1621,Z1621⟩,⟨(R u113 Z2513 113),Z6464,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3236 u64 64),Z7518,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3560,(R (R Z7831 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1067,Z4769,Z1067,Z1067⟩,⟨Z1953,(R (R Z5564 u23 23) u87 87),Z1953,Z1953⟩,⟨(R u113 Z2714 113),Z6941,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z270,Z3810,Z270,Z270⟩,⟨Z1240,Z5197,Z1240,Z1240⟩,⟨(R u106 Z2195 106),Z5658,(R u106 Z2195 106),(R u106 Z2195 106)⟩,⟨Z2846,(R (R Z7247 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z4284,(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R Z1491 u30 30),Z5310,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2320 109),Z5810,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3080,(R Z7402 u30 30),Z3080,Z3080⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4468 u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1665,(R Z5440 u90 90),Z1665,Z1665⟩,⟨(R u49 Z2532 49),(R (R Z6712 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3324,(R Z7579 u30 30),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3614,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1107,Z4809,Z1107,Z1107⟩,⟨Z1989,(R (R Z5586 u23 23) u87 87),Z1989,Z1989⟩,⟨Z2759,(R (R Z6981 u64 64) u128 128),Z2759,Z2759⟩⟩,⟨⟨Z330,Z3861,Z330,Z330⟩,⟨Z1267,(R (R Z5223 u23 23) u87 87),Z1267,Z1267⟩,⟨(R u43 Z2216 43),Z5712,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z2890 u104 104) u128 128),(R Z7299 u16 16),(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨(R (R u12 Z589 12) u28 28),(R (R (R Z4370 u23 23) u87 87) u90 90),(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨Z1549,(R Z5340 u90 90),Z1549,Z1549⟩,⟨(R u109 (R u106 Z2360 106) 109),Z5997,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R u109 Z3139 109),Z7429,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z936,Z4524,Z936,Z936⟩,⟨(R u106 Z1771 106),Z5500,(R u106 Z1771 106),(R u106 Z1771 106)⟩,⟨(R u113 Z2602 113),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3380,(R (R Z7631 u64 64) u128 128),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3462,Z7683,(R u65 Z19 65)⟩,⟨Z1001,Z4604,Z1001,Z1001⟩,⟨Z1850,(R (R Z5529 u23 23) u87 87),Z1850,Z1850⟩,⟨Z2659,(R (R (R Z6855 u30 30) u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R Z188 u76 76),Z3684,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1138,Z4838,Z1138,Z1138⟩,⟨(R Z2046 u104 104),(R Z5613 u90 90),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2784,(R (R Z7081 u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R Z378 u16 16),Z3942,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1372,Z5250,Z1372,Z1372⟩,⟨(R u43 Z2247 43),Z5752,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u106 Z2975 106),(R Z7332 u16 16),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R (R Z4408 u23 23) u87 87),(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨Z1599,Z5374,Z1599,Z1599⟩,⟨(R (R Z2486 u104 104) u128 128),Z6296,(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,⟨Z3203,(R (R Z7485 u64 64) u128 128),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3519,(R (R (R Z7775 u30 30) u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z1028,Z4698,Z1028,Z1028⟩,⟨(R Z1889 u104 104),(R (R Z5547 u23 23) u87 87),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2675,(R (R Z6923 u16 16) u30 30),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z232 65),Z3763,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1218,Z4879,Z1218,Z1218⟩,⟨Z2063,(R Z5645 u90 90),Z2063,Z2063⟩,⟨Z2827,(R Z7193 u30 30),Z2827,Z2827⟩⟩,⟨⟨(R Z405 u104 104),Z4216,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u92 Z1446 92),Z5282,(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u45 Z2306 45),Z5781,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3041 107),(R Z7373 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z812,(R Z4436 u90 90),Z812,Z812⟩,⟨Z1625,(R (R Z5420 u23 23) u87 87),Z1625,Z1625⟩,⟨(R u113 Z2518 113),Z6516,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3255,(R Z7552 u104 104),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3570,(R (R (R Z7842 u64 64) u104 104) u128 128),(R u65 Z69 65)⟩,⟨(R Z1089 u87 87),Z4773,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1962,(R (R Z5569 u23 23) u87 87),Z1962,Z1962⟩,⟨(R u113 Z2725 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z286,Z3817,Z286,Z286⟩,⟨Z1244,Z5204,Z1244,Z1244⟩,⟨(R u106 Z2200 106),Z5667,(R u106 Z2200 106),(R u106 Z2200 106)⟩,⟨Z2853,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z4310,(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨Z1498,(R (R (R Z5327 u23 23) u87 87) u90 90),Z1498,Z1498⟩,⟨(R u109 Z2327 109),Z5836,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u92 Z3094 92),Z7411,(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨Z894,Z4476,Z894,Z894⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5449,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2552 113),Z6729,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3335,(R (R Z7599 u30 30) u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3619,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1122,(R (R Z4816 u23 23) u87 87),Z1122,Z1122⟩,⟨(R Z1993 u104 104),(R Z5591 u90 90),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2768,(R Z7001 u30 30),Z2768,Z2768⟩⟩,⟨⟨(R Z347 u87 87),Z3866,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1293,(R (R Z5231 u23 23) u87 87),Z1293,Z1293⟩,⟨(R u43 Z2222 43),Z5720,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u49 Z2902 49),(R Z7305 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R Z4374 u23 23) u87 87),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R (R Z1568 u78 78) u90 90),(R Z5344 u90 90),(R (R Z1568 u78 78) u90 90),(R (R Z1568 u78 78) u90 90)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6048,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3147 109),(R Z7435 u30 30),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z960,Z4544,Z960,Z960⟩,⟨(R u106 Z1777 106),(R (R (R Z5510 u23 23) u87 87) u90 90),(R u106 Z1777 106),(R u106 Z1777 106)⟩,⟨(R u113 Z2612 113),Z6788,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3395,(R (R Z7642 u64 64) u128 128),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3467,(R Z7697 u30 30),(R u65 Z23 65)⟩,⟨Z1016,Z4618,Z1016,Z1016⟩,⟨Z1859,(R (R Z5533 u23 23) u87 87),Z1859,Z1859⟩,⟨Z2663,Z6879,Z2663,Z2663⟩⟩,⟨⟨(R Z192 u76 76),Z3696,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1142,Z4848,Z1142,Z1142⟩,⟨Z2051,(R Z5620 u90 90),Z2051,Z2051⟩,⟨Z2795,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨Z384,Z4010,Z384,Z384⟩,⟨(R Z1385 u28 28),Z5256,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z5760,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R u106 Z2986 106),(R Z7338 u16 16),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4412 u23 23) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1605,Z5393,Z1605,Z1605⟩,⟨(R u49 Z2505 49),Z6332,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3207 u128 128),(R (R Z7500 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3545,(R (R (R Z7793 u30 30) u64 64) u128 128),(R u1 Z41 1)⟩,⟨(R u92 Z1032 92),Z4704,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u45 Z1905 45),(R (R Z5554 u23 23) u87 87),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2679,(R Z6928 u16 16),Z2679,Z2679⟩⟩,⟨⟨Z247,Z3769,Z247,Z247⟩,⟨(R Z1222 u23 23),Z4896,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2067,(R Z5649 u90 90),Z2067,Z2067⟩,⟨(R Z2836 u87 87),Z7215,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u65 Z437 65),Z4248,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 (R Z1461 u90 90) 92),Z5291,(R u92 (R Z1461 u90 90) 92),(R u92 (R Z1461 u90 90) 92)⟩,⟨(R u45 Z2310 45),Z5785,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3047,(R (R Z7383 u16 16) u104 104),Z3047,Z3047⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R Z4456 u90 90),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z5427 u23 23) u87 87),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2523 49),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3262 u128 128),(R (R Z7566 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3589,(R (R Z7848 u64 64) u128 128),Z88⟩,⟨(R Z1094 u87 87),(R (R Z4785 u23 23) u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1967,(R (R Z5578 u23 23) u87 87),Z1967,Z1967⟩,⟨Z2745,Z6963,Z2745,Z2745⟩⟩,⟨⟨Z296,Z3830,Z296,Z296⟩,⟨(R Z1248 u87 87),(R (R Z5208 u23 23) u87 87),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u106 (R Z2204 u105 105) 106),Z5684,(R u106 (R Z2204 u105 105) 106),(R u106 (R Z2204 u105 105) 106)⟩,⟨(R Z2864 u64 64),(R (R Z7289 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4318 u90 90),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1504,(R (R Z5331 u23 23) u87 87),Z1504,Z1504⟩,⟨(R u45 Z2332 45),Z5865,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 Z3108 45),Z7418,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z908,Z4486,Z908,Z908⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5463,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2556 113),(R Z6755 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3352,Z7608,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3635,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1126,(R (R Z4822 u23 23) u87 87),Z1126,Z1126⟩,⟨Z2006,(R Z5596 u90 90),Z2006,Z2006⟩,⟨Z2772,(R (R Z7021 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨Z354,Z3875,Z354,Z354⟩,⟨(R Z1304 u90 90),(R Z5235 u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2227 107),Z5729,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2934 113),(R (R Z7311 u16 16) u30 30),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4378 u23 23) u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1572,(R Z5350 u90 90),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6100 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3158,(R Z7456 u30 30),Z3158,Z3158⟩⟩,⟨⟨(R Z983 u87 87),Z4560,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u43 Z1801 43),(R (R (R Z5514 u23 23) u87 87) u90 90),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2617 113),(R Z6809 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3433,(R Z7656 u30 30),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3495,Z7714,(R u65 Z27 65)⟩,⟨(R u92 Z1020 92),Z4632,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1873,(R (R Z5538 u23 23) u87 87),Z1873,Z1873⟩,⟨Z2667,Z6905,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z206 1),Z3733,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1146,Z4857,Z1146,Z1146⟩,⟨Z2055,(R Z5627 u90 90),Z2055,Z2055⟩,⟨(R Z2810 u23 23),(R (R Z7171 u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z391,(R (R Z4198 u23 23) u87 87),Z391,Z391⟩,⟨(R u92 Z1390 92),Z5261,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u107 (R u106 Z2271 106) 107),Z5767,(R u107 (R u106 Z2271 106) 107),(R u107 (R u106 Z2271 106) 107)⟩,⟨(R u43 Z3005 43),(R (R Z7344 u16 16) u30 30),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z762,(R (R Z4420 u23 23) u87 87),Z762,Z762⟩,⟨Z1614,Z5409,Z1614,Z1614⟩,⟨(R u113 Z2509 113),(R (R Z6400 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3211,Z7508,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3553,(R (R (R Z7822 u64 64) u104 104) u128 128),(R u1 Z45 1)⟩,⟨Z1038,Z4720,Z1038,Z1038⟩,⟨(R u109 Z1930 109),(R (R Z5558 u23 23) u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2694 49),Z6934,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u14 Z261 14),Z3794,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1226 u23 23),Z4903,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2075,Z5653,Z2075,Z2075⟩,⟨Z2840,(R Z7229 u30 30),Z2840,Z2840⟩⟩,⟨⟨Z459,Z4270,Z459,Z459⟩,⟨Z1466,Z5306,Z1466,Z1466⟩,⟨(R u109 Z2315 109),Z5794,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R (R Z7396 u16 16) u64 64) u128 128),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4464 u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u92 Z1656 92),(R Z5432 u90 90),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u49 Z2527 49),Z6684,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3319,Z7571,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3606,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1099,Z4795,Z1099,Z1099⟩,⟨Z1979,(R (R Z5582 u23 23) u87 87),Z1979,Z1979⟩,⟨Z2754,Z6971,Z2754,Z2754⟩⟩,⟨⟨Z300,Z3854,Z300,Z300⟩,⟨(R Z1252 u87 87),Z5217,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u43 Z2211 43),Z5699,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2879,(R Z7294 u16 16),Z2879,Z2879⟩⟩,⟨⟨(R Z559 u76 76),Z4326,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1516,(R (R Z5336 u23 23) u87 87),Z1516,Z1516⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5870,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u45 Z3117 45),Z7423,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z931 u90 90),Z4508,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R Z1755 u42 42),Z5481,(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨(R u49 Z2576 49),(R Z6767 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3372,(R (R (R Z7622 u64 64) u104 104) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3653,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1130,(R Z4826 u90 90),Z1130,Z1130⟩,⟨Z2020,(R Z5600 u90 90),Z2020,Z2020⟩,⟨Z2776,(R (R Z7033 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨Z360,Z3880,Z360,Z360⟩,⟨Z1316,(R Z5240 u90 90),Z1316,Z1316⟩,⟨(R u107 Z2235 107),Z5735,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2947,(R Z7320 u16 16),Z2947,Z2947⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4384 u23 23) u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1578,Z5364,Z1578,Z1578⟩,⟨(R Z2456 u64 64),(R Z6244 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7464,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R Z988 u87 87),Z4576,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u107 Z1819 107),(R (R (R Z5519 u23 23) u87 87) u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2645,Z6824,Z2645,Z2645⟩,⟨Z3439,(R Z7667 u104 104),Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3456,Z7678,(R u1 Z4 1)⟩,⟨Z995,Z4592,Z995,Z995⟩,⟨Z1837,(R (R Z5525 u23 23) u87 87),Z1837,Z1837⟩,⟨Z2651,Z6835,Z2651,Z2651⟩⟩,⟨⟨Z179,Z3679,Z179,Z179⟩,⟨Z1135,(R Z4835 u90 90),Z1135,Z1135⟩,⟨Z2041,(R Z5607 u90 90),Z2041,Z2041⟩,⟨Z2781,(R Z7056 u16 16),Z2781,Z2781⟩⟩,⟨⟨Z372,Z3885,Z372,Z372⟩,⟨(R (R Z1333 u28 28) u30 30),(R Z5246 u90 90),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u107 Z2240 107),Z5748,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2970 u42 42),(R Z7328 u16 16),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),(R (R Z4396 u23 23) u87 87),(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨Z1588,Z5371,Z1588,Z1588⟩,⟨(R Z2483 u104 104),(R Z6288 u16 16),(R Z2483 u104 104),(R Z2483 u104 104)⟩,⟨Z3193,Z7480,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3505,(R (R Z7731 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1025,Z4656,Z1025,Z1025⟩,⟨(R Z1886 u104 104),(R (R Z5543 u23 23) u87 87),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2672,(R Z6918 u16 16),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z226 65),Z3760,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1214,Z4864,Z1214,Z1214⟩,⟨Z2060,(R Z5637 u90 90),Z2060,Z2060⟩,⟨Z2818,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R Z402 u104 104),Z4208,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u92 Z1395 92),Z5272,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 Z2300 45),Z5773,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3033 107),(R (R Z7366 u16 16) u30 30),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z775,(R Z4426 u90 90),Z775,Z775⟩,⟨(R Z1622 u87 87),Z5417,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u113 Z2515 113),Z6476,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3237,(R (R Z7521 u64 64) u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3564,(R (R (R Z7836 u64 64) u104 104) u128 128),(R u65 Z66 65)⟩,⟨(R Z1068 u23 23),(R (R Z4770 u23 23) u87 87),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1955,(R (R Z5565 u23 23) u87 87),Z1955,Z1955⟩,⟨(R u113 Z2718 113),Z6942,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z276,Z3811,Z276,Z276⟩,⟨Z1241,Z5198,Z1241,Z1241⟩,⟨(R u106 Z2197 106),Z5660,(R u106 Z2197 106),(R u106 Z2197 106)⟩,⟨Z2847,(R Z7257 u30 30),Z2847,Z2847⟩⟩,⟨⟨Z512,Z4294,Z512,Z512⟩,⟨Z1493,Z5311,Z1493,Z1493⟩,⟨(R u109 Z2321 109),Z5828,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u92 Z3082 92),(R Z7405 u104 104),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4470,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u92 Z1668 92),(R Z5441 u90 90),(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u113 Z2549 113),(R Z6715 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3325,Z7584,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3615,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1108,Z4810,Z1108,Z1108⟩,⟨(R Z1990 u104 104),(R Z5587 u90 90),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2760,(R Z6983 u30 30),Z2760,Z2760⟩⟩,⟨⟨Z331,Z3862,Z331,Z331⟩,⟨Z1278,(R (R Z5224 u23 23) u87 87),Z1278,Z1278⟩,⟨(R u43 Z2217 43),Z5713,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R (R Z2891 u104 104) u128 128),(R Z7300 u16 16),(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R Z4371 u23 23) u87 87) u90 90),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1554,(R Z5341 u90 90),Z1554,Z1554⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6012,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R u109 Z3141 109),Z7430,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R Z957 u23 23),Z4534,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u106 Z1772 106),Z5502,(R u106 Z1772 106),(R u106 Z1772 106)⟩,⟨(R u113 Z2603 113),Z6779,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3382,(R (R Z7632 u64 64) u128 128),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3463,(R (R Z7684 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1002,Z4608,Z1002,Z1002⟩,⟨Z1853,(R (R Z5530 u23 23) u87 87),Z1853,Z1853⟩,⟨Z2660,(R (R (R Z6873 u64 64) u104 104) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R Z189 u76 76),Z3688,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1139,Z4844,Z1139,Z1139⟩,⟨(R Z2047 u104 104),(R Z5614 u90 90),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2785,(R Z7098 u30 30),Z2785,Z2785⟩⟩,⟨⟨Z380,(R (R Z3996 u23 23) u87 87),Z380,Z380⟩,⟨Z1373,Z5251,Z1373,Z1373⟩,⟨(R u43 Z2248 43),Z5754,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u106 Z2978 106),(R (R Z7334 u16 16) u30 30),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z724,(R (R Z4409 u23 23) u87 87),Z724,Z724⟩,⟨Z1601,Z5377,Z1601,Z1601⟩,⟨(R u49 Z2490 49),Z6304,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3204,(R (R Z7487 u64 64) u128 128),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3521,(R (R (R Z7781 u30 30) u64 64) u128 128),(R u1 Z38 1)⟩,⟨(R u92 Z1029 92),Z4699,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1890,(R (R Z5548 u23 23) u87 87),Z1890,Z1890⟩,⟨Z2676,(R Z6924 u16 16),Z2676,Z2676⟩⟩,⟨⟨(R u65 Z233 65),Z3764,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1219,Z4880,Z1219,Z1219⟩,⟨Z2064,(R Z5646 u90 90),Z2064,Z2064⟩,⟨Z2830,Z7198,Z2830,Z2830⟩⟩,⟨⟨(R u1 Z414 1),Z4224,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 Z1448 92),Z5283,(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u45 Z2307 45),Z5782,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3042 107),(R Z7375 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z813,(R Z4440 u90 90),Z813,Z813⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R Z5421 u23 23) u87 87),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2519 113),(R (R Z6532 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3258 u128 128),(R (R Z7560 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3572,Z7844,(R u65 Z70 65)⟩,⟨(R Z1090 u87 87),Z4774,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1964,(R (R Z5570 u23 23) u87 87),Z1964,Z1964⟩,⟨(R u113 Z2726 113),Z6959,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z289,Z3818,Z289,Z289⟩,⟨Z1245,Z5205,Z1245,Z1245⟩,⟨(R u106 Z2201 106),Z5675,(R u106 Z2201 106),(R u106 Z2201 106)⟩,⟨Z2856,Z7274,Z2856,Z2856⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4312,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1499,(R (R Z5328 u23 23) u87 87),Z1499,Z1499⟩,⟨(R u109 (R Z2328 u105 105) 109),Z5845,(R u109 (R Z2328 u105 105) 109),(R u109 (R Z2328 u105 105) 109)⟩,⟨(R u92 Z3098 92),Z7412,(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨Z901,Z4478,Z901,Z901⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5451,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2553 113),(R (R Z6730 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3337,(R Z7600 u30 30),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1123,(R (R Z4817 u23 23) u87 87),Z1123,Z1123⟩,⟨Z1994,(R Z5593 u90 90),Z1994,Z1994⟩,⟨Z2769,(R Z7005 u30 30),Z2769,Z2769⟩⟩,⟨⟨(R Z349 u87 87),Z3868,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1296,(R (R Z5232 u23 23) u87 87),Z1296,Z1296⟩,⟨(R u43 Z2223 43),Z5721,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2921 113),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R (R Z4375 u23 23) u87 87),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R Z1569 u78 78),(R Z5347 u90 90),(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6068 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3150 109),Z7440,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z970,Z4548,Z970,Z970⟩,⟨Z1780,(R (R (R Z5511 u23 23) u87 87) u90 90),Z1780,Z1780⟩,⟨(R u113 Z2613 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3399,(R Z7653 u30 30),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3488,(R Z7700 u30 30),(R u65 Z24 65)⟩,⟨(R u92 Z1017 92),Z4620,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1862,(R (R Z5534 u23 23) u87 87),Z1862,Z1862⟩,⟨Z2664,(R (R Z6880 u64 64) u128 128),Z2664,Z2664⟩⟩,⟨⟨(R Z193 u76 76),Z3716,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1143,Z4854,Z1143,Z1143⟩,⟨Z2052,(R Z5621 u90 90),Z2052,Z2052⟩,⟨Z2801,(R (R Z7157 u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨Z385,Z4012,Z385,Z385⟩,⟨(R u92 Z1387 92),Z5257,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u43 (R u12 Z2252 12) 43),Z5763,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨(R u106 Z2989 106),(R Z7339 u16 16),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4414 u23 23) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1608,Z5396,Z1608,Z1608⟩,⟨(R u113 Z2506 113),(R (R Z6348 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3208 u128 128),(R Z7503 u30 30),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3546,(R (R (R Z7795 u30 30) u64 64) u128 128),(R u1 Z42 1)⟩,⟨(R u92 Z1033 92),Z4706,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u109 Z1918 109),(R (R Z5555 u23 23) u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2680,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨Z251,Z3773,Z251,Z251⟩,⟨(R Z1223 u23 23),Z4897,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2068,(R Z5650 u90 90),Z2068,Z2068⟩,⟨(R Z2837 u87 87),(R Z7218 u30 30),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u65 Z440 65),Z4252,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 (R (R Z1462 u76 76) u90 90) 92),Z5303,(R u92 (R (R Z1462 u76 76) u90 90) 92),(R u92 (R (R Z1462 u76 76) u90 90) 92)⟩,⟨(R u45 Z2311 45),Z5787,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3052,(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R Z827 u78 78),(R Z4458 u90 90),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R Z5429 u23 23) u87 87),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2524 49),Z6612,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3263,Z7567,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3591,(R (R Z7850 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z1095,Z4788,Z1095,Z1095⟩,⟨Z1969,(R (R Z5579 u23 23) u87 87),Z1969,Z1969⟩,⟨Z2748,Z6967,Z2748,Z2748⟩⟩,⟨⟨(R Z297 u78 78),Z3832,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1249 u87 87),(R Z5209 u90 90),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u106 (R Z2205 u105 105) 106),Z5686,(R u106 (R Z2205 u105 105) 106),(R u106 (R Z2205 u105 105) 106)⟩,⟨Z2867,(R (R Z7291 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u107 Z556 107),(R Z4320 u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1513,(R (R Z5332 u23 23) u87 87),Z1513,Z1513⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5866,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u45 Z3111 45),Z7419,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z921,Z4494,Z921,Z921⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5473,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2557 113),Z6760,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3353,(R (R Z7611 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3639,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1127,(R (R Z4823 u23 23) u87 87),Z1127,Z1127⟩,⟨Z2008,(R Z5597 u90 90),Z2008,Z2008⟩,⟨Z2773,(R (R (R Z7026 u64 64) u104 104) u128 128),Z2773,Z2773⟩⟩,⟨⟨Z356,Z3876,Z356,Z356⟩,⟨(R Z1305 u90 90),(R Z5236 u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u107 Z2228 107),Z5731,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2937 113),(R (R Z7314 u16 16) u104 104),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4379 u23 23) u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1573,(R Z5351 u90 90),Z1573,Z1573⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6172 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3163,(R Z7457 u30 30),Z3163,Z3163⟩⟩,⟨⟨(R Z984 u87 87),Z4570,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1807,(R (R (R Z5516 u23 23) u87 87) u90 90),Z1807,Z1807⟩,⟨Z2626,(R (R Z6817 u64 64) u128 128),Z2626,Z2626⟩,⟨Z3434,(R (R (R Z7659 u30 30) u64 64) u128 128),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3496,(R (R (R Z7722 u64 64) u104 104) u128 128),(R u65 Z28 65)⟩,⟨Z1021,Z4636,Z1021,Z1021⟩,⟨Z1877,(R (R Z5539 u23 23) u87 87),Z1877,Z1877⟩,⟨Z2668,(R Z6908 u30 30),Z2668,Z2668⟩⟩,⟨⟨(R u1 Z211 1),Z3735,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1147,Z4858,Z1147,Z1147⟩,⟨Z2056,(R Z5629 u90 90),Z2056,Z2056⟩,⟨(R Z2811 u23 23),(R Z7173 u16 16),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z393,(R (R Z4200 u23 23) u87 87),Z393,Z393⟩,⟨(R u92 Z1391 92),Z5263,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u107 Z2273 107),Z5769,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 Z3009 43),(R Z7345 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z767,(R Z4421 u90 90),Z767,Z767⟩,⟨Z1617,Z5410,Z1617,Z1617⟩,⟨(R u113 Z2510 113),(R Z6416 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3232 u64 64),Z7510,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3555,(R (R Z7826 u64 64) u128 128),(R u65 Z62 65)⟩,⟨(R Z1063 u23 23),Z4724,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u109 Z1931 109),(R (R Z5561 u23 23) u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2708 113),Z6935,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3795,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1227,(R (R Z5194 u23 23) u87 87),Z1227,Z1227⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5654,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2841,Z7234,Z2841,Z2841⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4272,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1477,Z5307,Z1477,Z1477⟩,⟨(R u109 Z2316 109),Z5795,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3076 u28 28),(R (R (R Z7397 u16 16) u64 64) u128 128),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4465 u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u92 Z1657 92),(R Z5435 u90 90),(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u49 Z2528 49),(R (R Z6688 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3321,Z7574,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3608,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1101,Z4797,Z1101,Z1101⟩,⟨Z1986,(R (R Z5583 u23 23) u87 87),Z1986,Z1986⟩,⟨Z2755,(R Z6973 u30 30),Z2755,Z2755⟩⟩,⟨⟨Z309,Z3858,Z309,Z309⟩,⟨Z1253,Z5219,Z1253,Z1253⟩,⟨(R u43 Z2212 43),Z5700,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2887 u104 104) u128 128),(R Z7295 u16 16),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4350,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1517,(R (R Z5337 u23 23) u87 87),Z1517,Z1517⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5872,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R u45 Z3121 45),(R Z7425 u30 30),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z932,Z4510,Z932,Z932⟩,⟨(R Z1756 u42 42),Z5483,(R Z1756 u42 42),(R Z1756 u42 42)⟩,⟨(R u49 Z2578 49),(R (R Z6770 u16 16) u30 30),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3373,(R (R Z7626 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3654,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1131,(R Z4827 u90 90),Z1131,Z1131⟩,⟨Z2021,(R Z5601 u90 90),Z2021,Z2021⟩,⟨Z2777,(R (R Z7035 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨Z363,Z3881,Z363,Z363⟩,⟨Z1317,(R Z5242 u90 90),Z1317,Z1317⟩,⟨(R u107 Z2236 107),Z5743,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2953,(R Z7321 u16 16),Z2953,Z2953⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4388 u23 23) u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1579,Z5365,Z1579,Z1579⟩,⟨(R Z2457 u16 16),(R Z6248 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7467 u64 64) u128 128),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z989,Z4578,Z989,Z989⟩,⟨(R u107 Z1827 107),(R (R (R Z5520 u23 23) u87 87) u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2646,Z6825,Z2646,Z2646⟩,⟨Z3451,Z7669,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3458,Z7680,(R u1 Z8 1)⟩,⟨Z996,Z4596,Z996,Z996⟩,⟨Z1847,(R (R Z5527 u23 23) u87 87),Z1847,Z1847⟩,⟨Z2653,(R (R Z6838 u64 64) u128 128),Z2653,Z2653⟩⟩,⟨⟨Z180,Z3680,Z180,Z180⟩,⟨Z1136,(R Z4836 u90 90),Z1136,Z1136⟩,⟨(R Z2043 u104 104),(R Z5609 u90 90),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2782,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R Z375 u16 16),Z3886,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1360,Z5247,Z1360,Z1360⟩,⟨(R u107 (R Z2241 u105 105) 107),Z5749,(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,⟨(R Z2971 u42 42),(R Z7330 u16 16),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),(R (R Z4402 u23 23) u87 87),(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨Z1591,Z5372,Z1591,Z1591⟩,⟨(R Z2484 u128 128),(R (R (R Z6289 u16 16) u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3201,(R (R Z7482 u64 64) u128 128),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3506,(R (R Z7732 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u92 Z1026 92),Z4696,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1887,(R (R Z5544 u23 23) u87 87),Z1887,Z1887⟩,⟨Z2673,(R Z6919 u16 16),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z227 65),Z3761,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1216,Z4868,Z1216,Z1216⟩,⟨Z2061,(R Z5643 u90 90),Z2061,Z2061⟩,⟨Z2819,Z7189,Z2819,Z2819⟩⟩,⟨⟨(R Z403 u104 104),Z4210,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1412,Z5275,Z1412,Z1412⟩,⟨(R u45 Z2301 45),Z5779,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3035 107),(R (R Z7368 u16 16) u30 30),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z776,(R Z4430 u90 90),Z776,Z776⟩,⟨(R Z1623 u87 87),(R (R (R Z5418 u23 23) u87 87) u90 90),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2516 113),(R (R Z6489 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3248,(R (R (R Z7538 u30 30) u64 64) u128 128),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3566,(R (R (R Z7839 u64 64) u104 104) u128 128),(R u65 Z67 65)⟩,⟨Z1076,(R Z4771 u90 90),Z1076,Z1076⟩,⟨Z1956,(R (R Z5567 u23 23) u87 87),Z1956,Z1956⟩,⟨(R u113 Z2719 113),(R (R Z6945 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z277,Z3813,Z277,Z277⟩,⟨Z1242,Z5199,Z1242,Z1242⟩,⟨(R u106 Z2198 106),Z5661,(R u106 Z2198 106),(R u106 Z2198 106)⟩,⟨Z2850,(R Z7260 u30 30),Z2850,Z2850⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z4299,(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨Z1494,Z5312,Z1494,Z1494⟩,⟨(R u109 Z2325 109),Z5830,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u92 Z3087 92),Z7406,(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4472,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1675 u128 128),(R Z5442 u90 90),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2550 113),Z6720,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3327,(R (R Z7587 u64 64) u128 128),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1111,(R (R (R Z4813 u23 23) u87 87) u90 90),Z1111,Z1111⟩,⟨(R Z1991 u104 104),(R Z5589 u90 90),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2762,Z6988,Z2762,Z2762⟩⟩,⟨⟨Z333,Z3863,Z333,Z333⟩,⟨Z1279,(R (R Z5225 u23 23) u87 87),Z1279,Z1279⟩,⟨(R u43 Z2219 43),Z5714,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R (R Z2892 u104 104) u128 128),(R (R Z7301 u16 16) u104 104),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R Z4372 u23 23) u87 87) u90 90),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨Z1560,(R Z5342 u90 90),Z1560,Z1560⟩,⟨(R u109 Z2363 109),(R (R Z6028 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 Z3143 109),Z7432,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z958 u23 23),Z4536,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u106 Z1774 106),Z5507,(R u106 Z1774 106),(R u106 Z1774 106)⟩,⟨(R u113 Z2604 113),Z6781,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3388,Z7638,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3464,(R (R Z7686 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1005,Z4612,Z1005,Z1005⟩,⟨Z1856,(R (R Z5531 u23 23) u87 87),Z1856,Z1856⟩,⟨Z2661,Z6876,Z2661,Z2661⟩⟩,⟨⟨Z190,Z3690,Z190,Z190⟩,⟨Z1140,Z4846,Z1140,Z1140⟩,⟨Z2048,(R Z5616 u90 90),Z2048,Z2048⟩,⟨Z2786,(R (R Z7106 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨Z381,(R Z4000 u90 90),Z381,Z381⟩,⟨(R Z1383 u28 28),Z5253,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z5756,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z2983,(R Z7335 u16 16),Z2983,Z2983⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4410 u23 23) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1602,Z5378,Z1602,Z1602⟩,⟨(R u49 Z2491 49),(R Z6316 u30 30),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3205 u128 128),(R (R Z7488 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3524,(R (R (R (R Z7786 u30 30) u64 64) u104 104) u128 128),(R u1 Z39 1)⟩,⟨(R u92 Z1030 92),Z4700,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u45 Z1892 45),(R (R Z5549 u23 23) u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2677,(R Z6925 u16 16),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z237 65),Z3765,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1220,Z4894,Z1220,Z1220⟩,⟨Z2065,(R Z5647 u90 90),Z2065,Z2065⟩,⟨Z2834,(R (R Z7201 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨Z429,Z4234,Z429,Z429⟩,⟨(R u92 Z1457 92),Z5284,(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u45 Z2308 45),Z5783,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3044 107),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z823,(R Z4450 u90 90),Z823,Z823⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R Z5423 u23 23) u87 87),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2521 113),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3260 u128 128),Z7562,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3574,(R (R Z7845 u64 64) u128 128),(R u65 Z71 65)⟩,⟨(R Z1091 u87 87),Z4781,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1965,(R (R Z5571 u23 23) u87 87),Z1965,Z1965⟩,⟨Z2734,Z6960,Z2734,Z2734⟩⟩,⟨⟨(R Z294 u78 78),Z3825,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1246,Z5206,Z1246,Z1246⟩,⟨(R u106 (R Z2202 u105 105) 106),Z5679,(R u106 (R Z2202 u105 105) 106),(R u106 (R Z2202 u105 105) 106)⟩,⟨Z2859,(R (R (R Z7282 u64 64) u104 104) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4314 u23 23) u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1500,(R (R Z5329 u23 23) u87 87),Z1500,Z1500⟩,⟨Z2329,Z5863,Z2329,Z2329⟩,⟨(R Z3099 u128 128),(R Z7414 u30 30),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z906,Z4482,Z906,Z906⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5456,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2554 113),(R Z6732 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3339,(R Z7601 u30 30),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z139,Z3632,Z139,Z139⟩,⟨Z1124,(R (R Z4819 u23 23) u87 87),Z1124,Z1124⟩,⟨(R Z1995 u104 104),(R Z5594 u90 90),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2770,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨(R Z352 u87 87),Z3873,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1301 u90 90),(R (R Z5233 u23 23) u87 87),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u43 Z2224 43),Z5722,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2924 113),(R Z7307 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R (R Z4376 u23 23) u87 87),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R (R Z1570 u78 78) u90 90),(R Z5348 u90 90),(R (R Z1570 u78 78) u90 90),(R (R Z1570 u78 78) u90 90)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6076,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 Z3151 109),(R (R Z7443 u64 64) u128 128),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z971,Z4552,Z971,Z971⟩,⟨Z1784,(R (R (R Z5512 u23 23) u87 87) u90 90),Z1784,Z1784⟩,⟨(R u113 Z2614 113),Z6794,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3401,(R (R Z7654 u30 30) u104 104),Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,(R Z7703 u30 30),(R u65 Z25 65)⟩,⟨Z1018,Z4624,Z1018,Z1018⟩,⟨Z1863,(R (R Z5535 u23 23) u87 87),Z1863,Z1863⟩,⟨Z2665,(R (R Z6883 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z195 1),Z3719,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1144,Z4855,Z1144,Z1144⟩,⟨Z2053,(R Z5622 u90 90),Z2053,Z2053⟩,⟨Z2804,(R (R (R Z7162 u64 64) u104 104) u128 128),Z2804,Z2804⟩⟩,⟨⟨Z387,Z4032,Z387,Z387⟩,⟨(R u92 Z1388 92),Z5259,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u107 (R u106 Z2269 106) 107),Z5764,(R u107 (R u106 Z2269 106) 107),(R u107 (R u106 Z2269 106) 107)⟩,⟨(R Z2994 u90 90),(R Z7341 u16 16),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨Z755,(R (R Z4416 u23 23) u87 87),Z755,Z755⟩,⟨Z1610,Z5399,Z1610,Z1610⟩,⟨(R u113 Z2507 113),Z6356,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3209,(R Z7506 u104 104),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3547,(R (R (R Z7796 u30 30) u64 64) u128 128),(R u1 Z43 1)⟩,⟨Z1034,Z4708,Z1034,Z1034⟩,⟨(R u109 Z1924 109),(R (R Z5556 u23 23) u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2682 49),Z6932,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u14 Z255 14),Z3774,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R Z1224 u23 23),Z4899,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2069,(R Z5651 u90 90),Z2069,Z2069⟩,⟨(R Z2838 u87 87),Z7223,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4258 u23 23) u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 (R (R Z1463 u76 76) u90 90) 92),Z5304,(R u92 (R (R Z1463 u76 76) u90 90) 92),(R u92 (R (R Z1463 u76 76) u90 90) 92)⟩,⟨(R u45 Z2312 45),Z5788,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3073 u64 64),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R Z4460 u90 90),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨(R u92 Z1652 92),(R (R Z5430 u23 23) u87 87),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u49 Z2525 49),(R (R Z6649 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3317,(R Z7569 u30 30),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3593,(R (R Z7851 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1096,Z4789,Z1096,Z1096⟩,⟨Z1975,(R (R Z5580 u23 23) u87 87),Z1975,Z1975⟩,⟨Z2749,Z6969,Z2749,Z2749⟩⟩,⟨⟨(R Z298 u78 78),Z3842,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1250 u87 87),Z5211,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u106 (R Z2206 u105 105) 106),Z5690,(R u106 (R Z2206 u105 105) 106),(R u106 (R Z2206 u105 105) 106)⟩,⟨Z2870,(R (R Z7292 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨(R u107 Z557 107),Z4322,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1514,(R (R Z5333 u23 23) u87 87),Z1514,Z1514⟩,⟨(R u45 Z2337 45),Z5867,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 Z3113 45),Z7421,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z922,Z4496,Z922,Z922⟩,⟨Z1731,Z5474,Z1731,Z1731⟩,⟨(R u113 Z2558 113),(R Z6764 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3357,Z7614,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3641,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1128,(R (R Z4824 u23 23) u87 87),Z1128,Z1128⟩,⟨Z2017,(R Z5598 u90 90),Z2017,Z2017⟩,⟨Z2774,(R (R Z7030 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨Z357,Z3878,Z357,Z357⟩,⟨Z1306,(R Z5238 u90 90),Z1306,Z1306⟩,⟨(R u107 Z2229 107),Z5733,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2942 u105 105),(R Z7315 u16 16),(R Z2942 u105 105),(R Z2942 u105 105)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4380 u23 23) u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1575,Z5358,Z1575,Z1575⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6232 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3179 u64 64),(R Z7459 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z985 u87 87),Z4572,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u107 Z1815 107),(R (R (R Z5517 u23 23) u87 87) u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2628,Z6818,Z2628,Z2628⟩,⟨Z3436,Z7663,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3498,Z7723,(R u65 Z29 65)⟩,⟨Z1022,Z4640,Z1022,Z1022⟩,⟨Z1879,(R (R Z5540 u23 23) u87 87),Z1879,Z1879⟩,⟨Z2669,Z6913,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z213 1),Z3756,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1201,Z4859,Z1201,Z1201⟩,⟨Z2057,(R Z5630 u90 90),Z2057,Z2057⟩,⟨(R Z2812 u23 23),(R Z7175 u16 16),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z396,(R Z4201 u90 90),Z396,Z396⟩,⟨(R u92 Z1392 92),Z5264,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u107 Z2274 107),Z5770,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u43 Z3018 43),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z772,(R Z4422 u90 90),Z772,Z772⟩,⟨(R Z1619 u87 87),Z5411,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2511 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3234 u64 64),(R (R Z7511 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3557,Z7828,(R u65 Z63 65)⟩,⟨(R Z1064 u23 23),Z4726,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1939,(R (R Z5562 u23 23) u87 87),Z1939,Z1939⟩,⟨(R u113 Z2712 113),(R Z6937 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z263,Z3799,Z263,Z263⟩,⟨Z1238,(R Z5195 u90 90),Z1238,Z1238⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5655,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2843,(R (R Z7237 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4274,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R Z1489 u30 30),Z5308,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2317 109),Z5807,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7398,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4466 u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u92 Z1662 92),(R Z5438 u90 90),(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨(R u49 Z2529 49),(R (R Z6700 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3322,Z7576,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3612,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1102,(R Z4800 u90 90),Z1102,Z1102⟩,⟨Z1987,(R (R Z5584 u23 23) u87 87),Z1987,Z1987⟩,⟨Z2756,Z6974,Z2756,Z2756⟩⟩,⟨⟨(R Z323 u23 23),Z3859,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1254,Z5221,Z1254,Z1254⟩,⟨(R u43 Z2213 43),Z5701,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2888 u128 128),(R Z7296 u16 16),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4358,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1518,(R (R Z5338 u23 23) u87 87),Z1518,Z1518⟩,⟨(R u109 Z2357 109),Z5972,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 Z3134 109),Z7426,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z933 u90 90),Z4512,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u106 Z1768 106),Z5485,(R u106 Z1768 106),(R u106 Z1768 106)⟩,⟨(R u49 Z2579 49),(R (R Z6773 u16 16) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3375,Z7628,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3656,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1132,(R Z4829 u90 90),Z1132,Z1132⟩,⟨Z2022,(R Z5603 u90 90),Z2022,Z2022⟩,⟨Z2778,(R (R Z7036 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨Z365,Z3882,Z365,Z365⟩,⟨Z1327,(R Z5243 u90 90),Z1327,Z1327⟩,⟨(R u107 Z2237 107),Z5744,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2957,(R (R Z7323 u16 16) u30 30),Z2957,Z2957⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4389 u23 23) u87 87),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1582,Z5368,Z1582,Z1582⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6252 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7473 u64 64) u128 128),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z990,Z4584,Z990,Z990⟩,⟨(R u107 Z1828 107),(R (R Z5521 u23 23) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2647,Z6827,Z2647,Z2647⟩,⟨Z3452,(R (R Z7672 u64 64) u128 128),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3460,(R (R Z7681 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z999,Z4602,Z999,Z999⟩,⟨Z1849,(R (R Z5528 u23 23) u87 87),Z1849,Z1849⟩,⟨Z2654,(R Z6848 u30 30),Z2654,Z2654⟩⟩,⟨⟨Z186,Z3683,Z186,Z186⟩,⟨Z1137,(R Z4837 u90 90),Z1137,Z1137⟩,⟨(R Z2044 u104 104),(R Z5612 u90 90),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2783,(R Z7073 u30 30),Z2783,Z2783⟩⟩,⟨⟨(R Z377 u16 16),Z3926,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1371,Z5249,Z1371,Z1371⟩,⟨Z2242,Z5751,Z2242,Z2242⟩,⟨Z2973,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R (R u14 Z696 14) u30 30),(R (R Z4404 u23 23) u87 87),(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,⟨(R Z1593 u23 23),Z5373,(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R (R Z2485 u104 104) u128 128),(R (R (R Z6292 u16 16) u64 64) u128 128),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨Z3202,Z7484,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3517,(R Z7772 u30 30),(R u1 Z36 1)⟩,⟨Z1027,Z4697,Z1027,Z1027⟩,⟨(R Z1888 u104 104),(R (R Z5546 u23 23) u87 87),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2674,(R Z6920 u16 16),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z231 65),Z3762,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1217,Z4878,Z1217,Z1217⟩,⟨Z2062,(R Z5644 u90 90),Z2062,Z2062⟩,⟨Z2821,Z7190,Z2821,Z2821⟩⟩,⟨⟨(R Z404 u104 104),Z4212,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u92 Z1444 92),Z5281,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u45 Z2305 45),Z5780,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u107 Z3037 107),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z811,(R Z4432 u90 90),Z811,Z811⟩,⟨(R Z1624 u87 87),(R (R Z5419 u23 23) u87 87),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u113 Z2517 113),(R (R Z6492 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3252,(R (R Z7551 u64 64) u128 128),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3569,(R (R (R Z7841 u64 64) u104 104) u128 128),(R u65 Z68 65)⟩,⟨Z1077,Z4772,Z1077,Z1077⟩,⟨Z1959,(R (R Z5568 u23 23) u87 87),Z1959,Z1959⟩,⟨(R u113 Z2720 113),Z6952,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z285,Z3816,Z285,Z285⟩,⟨Z1243,Z5203,Z1243,Z1243⟩,⟨(R u106 Z2199 106),Z5662,(R u106 Z2199 106),(R u106 Z2199 106)⟩,⟨Z2852,(R Z7263 u30 30),Z2852,Z2852⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4300,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1497,(R (R Z5313 u23 23) u87 87),Z1497,Z1497⟩,⟨(R u109 Z2326 109),Z5831,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u92 Z3093 92),(R (R Z7410 u64 64) u128 128),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨Z883,Z4474,Z883,Z883⟩,⟨Z1678,Z5443,Z1678,Z1678⟩,⟨(R u113 Z2551 113),(R Z6722 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3328,(R Z7598 u30 30),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3618,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1114,(R (R Z4814 u23 23) u87 87),Z1114,Z1114⟩,⟨(R Z1992 u104 104),(R Z5590 u90 90),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2764,(R (R Z6991 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨Z335,Z3864,Z335,Z335⟩,⟨Z1292,(R (R Z5230 u23 23) u87 87),Z1292,Z1292⟩,⟨(R u43 Z2221 43),Z5718,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2893,(R Z7303 u16 16),Z2893,Z2893⟩⟩,⟨⟨Z618,(R (R Z4373 u23 23) u87 87),Z618,Z618⟩,⟨(R (R Z1566 u78 78) u90 90),(R Z5343 u90 90),(R (R Z1566 u78 78) u90 90),(R (R Z1566 u78 78) u90 90)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6040 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3145 109),(R (R Z7433 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z959 u23 23),Z4542,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u106 Z1775 106),(R (R (R Z5509 u23 23) u87 87) u90 90),(R u106 Z1775 106),(R u106 Z1775 106)⟩,⟨(R u113 Z2605 113),(R Z6784 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3390,Z7639,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3465,(R (R Z7687 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1008,Z4616,Z1008,Z1008⟩,⟨Z1858,(R (R Z5532 u23 23) u87 87),Z1858,Z1858⟩,⟨Z2662,(R (R Z6877 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R Z191 u76 76),Z3691,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1141,Z4847,Z1141,Z1141⟩,⟨Z2050,(R Z5617 u90 90),Z2050,Z2050⟩,⟨Z2787,(R Z7109 u30 30),Z2787,Z2787⟩⟩,⟨⟨Z382,Z4004,Z382,Z382⟩,⟨(R Z1384 u28 28),Z5255,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u43 Z2250 43),Z5757,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u106 Z2984 106),(R Z7336 u16 16),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4411 u23 23) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1604,Z5379,Z1604,Z1604⟩,⟨(R u49 Z2495 49),Z6320,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3206 u128 128),(R Z7492 u30 30),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3525,(R (R (R Z7790 u30 30) u64 64) u128 128),(R u1 Z40 1)⟩,⟨Z1031,Z4702,Z1031,Z1031⟩,⟨(R u45 Z1904 45),(R (R Z5550 u23 23) u87 87),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2678,(R Z6927 u16 16),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z239 65),Z3767,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1221,Z4895,Z1221,Z1221⟩,⟨Z2066,(R Z5648 u90 90),Z2066,Z2066⟩,⟨(R Z2835 u87 87),Z7211,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u65 Z434 65),Z4236,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 (R (R Z1460 u76 76) u90 90) 92),Z5287,(R u92 (R (R Z1460 u76 76) u90 90) 92),(R u92 (R (R Z1460 u76 76) u90 90) 92)⟩,⟨(R u45 Z2309 45),Z5784,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3045 107),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R Z4452 u90 90),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5426 u23 23) u87 87),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨Z2522,(R (R (R Z6599 u30 30) u64 64) u128 128),Z2522,Z2522⟩,⟨(R Z3261 u128 128),(R (R Z7563 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨Z87,Z3575,(R (R Z7847 u64 64) u128 128),Z87⟩,⟨Z1093,Z4782,Z1093,Z1093⟩,⟨Z1966,(R (R Z5577 u23 23) u87 87),Z1966,Z1966⟩,⟨Z2742,(R Z6962 u30 30),Z2742,Z2742⟩⟩,⟨⟨(R Z295 u78 78),Z3829,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1247,Z5207,Z1247,Z1247⟩,⟨(R u106 (R Z2203 u105 105) 106),Z5682,(R u106 (R Z2203 u105 105) 106),(R u106 (R Z2203 u105 105) 106)⟩,⟨(R Z2861 u64 64),Z7283,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4316 u23 23) u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1501,(R (R Z5330 u23 23) u87 87),Z1501,Z1501⟩,⟨(R u45 Z2331 45),Z5864,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3105,Z7415,Z3105,Z3105⟩⟩,⟨⟨Z907,Z4484,Z907,Z907⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5459,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2555 113),(R Z6739 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3351,(R (R (R Z7604 u30 30) u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z141,Z3633,Z141,Z141⟩,⟨Z1125,(R (R Z4821 u23 23) u87 87),Z1125,Z1125⟩,⟨Z1996,(R Z5595 u90 90),Z1996,Z1996⟩,⟨Z2771,(R (R Z7015 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨Z353,Z3874,Z353,Z353⟩,⟨(R Z1302 u90 90),(R (R Z5234 u23 23) u87 87),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u43 Z2225 43),Z5727,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2928 113),(R Z7308 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R (R Z4377 u23 23) u87 87),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R (R Z1571 u78 78) u90 90),(R Z5349 u90 90),(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6084,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3153,(R Z7453 u30 30),Z3153,Z3153⟩⟩,⟨⟨Z972,Z4556,Z972,Z972⟩,⟨(R u43 Z1789 43),(R (R (R Z5513 u23 23) u87 87) u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2616 113),Z6801,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3432,(R Z7655 u30 30),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3491,(R (R (R Z7704 u30 30) u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1019,Z4630,Z1019,Z1019⟩,⟨Z1866,(R (R Z5537 u23 23) u87 87),Z1866,Z1866⟩,⟨Z2666,(R Z6892 u30 30),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z200 1),Z3722,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1145,Z4856,Z1145,Z1145⟩,⟨Z2054,(R Z5624 u90 90),Z2054,Z2054⟩,⟨(R Z2809 u23 23),(R (R Z7169 u64 64) u128 128),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z390,Z4044,Z390,Z390⟩,⟨(R u92 Z1389 92),Z5260,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u107 (R u106 Z2270 106) 107),Z5766,(R u107 (R u106 Z2270 106) 107),(R u107 (R u106 Z2270 106) 107)⟩,⟨Z2999,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z756,(R (R Z4418 u23 23) u87 87),Z756,Z756⟩,⟨Z1611,Z5408,Z1611,Z1611⟩,⟨(R u113 Z2508 113),Z6384,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3210 u128 128),Z7507,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3550,(R (R Z7814 u64 64) u128 128),(R u1 Z44 1)⟩,⟨(R u92 Z1035 92),Z4716,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u109 Z1925 109),(R (R Z5557 u23 23) u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2688 49),Z6933,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u14 Z256 14),Z3793,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R Z1225 u23 23),Z4902,(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨Z2072,(R Z5652 u90 90),Z2072,Z2072⟩,⟨(R Z2839 u87 87),(R (R Z7226 u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4260 u23 23) u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 (R (R Z1465 u76 76) u90 90) 92),Z5305,(R u92 (R (R Z1465 u76 76) u90 90) 92),(R u92 (R (R Z1465 u76 76) u90 90) 92)⟩,⟨(R u109 Z2313 109),Z5791,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R (R Z7394 u16 16) u64 64) u128 128),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4462 u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1653,(R Z5431 u90 90),Z1653,Z1653⟩,⟨(R u49 Z2526 49),(R (R (R Z6669 u64 64) u104 104) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3318,Z7570,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3595,(R (R Z7852 u64 64) u128 128),(R u1 Z92 1)⟩,⟨Z1098,Z4791,Z1098,Z1098⟩,⟨Z1976,(R (R Z5581 u23 23) u87 87),Z1976,Z1976⟩,⟨Z2750,(R (R Z6970 u64 64) u128 128),Z2750,Z2750⟩⟩,⟨⟨(R Z299 u78 78),Z3843,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1251 u87 87),Z5214,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u43 Z2210 43),Z5692,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2873,(R Z7293 u16 16),Z2873,Z2873⟩⟩,⟨⟨(R u107 Z558 107),Z4324,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1515,(R (R Z5335 u23 23) u87 87),Z1515,Z1515⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5868,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u45 Z3115 45),(R (R Z7422 u64 64) u128 128),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z930 u90 90),Z4504,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1754,Z5476,Z1754,Z1754⟩,⟨Z2575,(R Z6766 u16 16),Z2575,Z2575⟩,⟨Z3359,(R (R Z7617 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3642,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1129,(R (R Z4825 u23 23) u87 87),Z1129,Z1129⟩,⟨Z2018,(R Z5599 u90 90),Z2018,Z2018⟩,⟨Z2775,Z7032,Z2775,Z2775⟩⟩,⟨⟨Z359,Z3879,Z359,Z359⟩,⟨Z1315,(R Z5239 u90 90),Z1315,Z1315⟩,⟨(R u107 Z2230 107),Z5734,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2946,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4382 u23 23) u87 87),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1576,Z5362,Z1576,Z1576⟩,⟨Z2435,(R Z6236 u16 16),Z2435,Z2435⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R (R Z7460 u30 30) u64 64) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z986,Z4575,Z986,Z986⟩,⟨(R u107 Z1818 107),(R (R (R Z5518 u23 23) u87 87) u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2636,(R Z6820 u30 30),Z2636,Z2636⟩,⟨Z3437,(R (R Z7666 u64 64) u128 128),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3500,(R (R Z7726 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u92 Z1023 92),Z4644,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R Z1884 u104 104),(R (R Z5541 u23 23) u87 87),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2670,(R (R Z6916 u64 64) u128 128),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z221 65),Z3758,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1212,Z4860,Z1212,Z1212⟩,⟨Z2058,(R Z5631 u90 90),Z2058,Z2058⟩,⟨Z2815,(R Z7176 u16 16),Z2815,Z2815⟩⟩,⟨⟨Z400,(R Z4203 u90 90),Z400,Z400⟩,⟨(R u92 Z1393 92),Z5265,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u107 Z2276 107),Z5771,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3028 107),(R (R Z7363 u16 16) u30 30),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z773,(R Z4423 u90 90),Z773,Z773⟩,⟨(R Z1620 u87 87),Z5413,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u113 Z2512 113),(R Z6460 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3235 u64 64),(R Z7513 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3559,(R (R Z7829 u64 64) u128 128),(R u65 Z64 65)⟩,⟨(R Z1065 u23 23),Z4732,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1943,(R (R Z5563 u23 23) u87 87),Z1943,Z1943⟩,⟨(R u113 Z2713 113),Z6938,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3800,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1239,Z5196,Z1239,Z1239⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5656,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2844,(R Z7239 u30 30),Z2844,Z2844⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4280,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R Z1490 u30 30),Z5309,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2319 109),Z5809,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7399,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4467 u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u92 Z1663 92),(R Z5439 u90 90),(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨(R u49 Z2530 49),(R (R Z6708 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3323,(R (R Z7577 u64 64) u128 128),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1105,Z4802,Z1105,Z1105⟩,⟨Z1988,(R (R Z5585 u23 23) u87 87),Z1988,Z1988⟩,⟨Z2757,Z6978,Z2757,Z2757⟩⟩,⟨⟨Z328,Z3860,Z328,Z328⟩,⟨Z1255,(R (R (R Z5222 u23 23) u87 87) u90 90),Z1255,Z1255⟩,⟨(R u43 Z2214 43),Z5707,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2889 u104 104),(R (R Z7298 u16 16) u30 30),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R Z4369 u23 23) u87 87) u90 90),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨Z1547,(R (R Z5339 u23 23) u87 87),Z1547,Z1547⟩,⟨(R u109 Z2358 109),Z5984,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 Z3137 109),(R Z7428 u104 104),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z934 u90 90),Z4514,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1770,Z5489,Z1770,Z1770⟩,⟨(R u49 Z2588 49),(R Z6775 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3378,(R (R Z7629 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z164,Z3672,Z164,Z164⟩,⟨Z1133,(R Z4833 u90 90),Z1133,Z1133⟩,⟨Z2035,(R Z5604 u90 90),Z2035,Z2035⟩,⟨Z2779,(R Z7044 u30 30),Z2779,Z2779⟩⟩,⟨⟨Z366,Z3883,Z366,Z366⟩,⟨(R (R Z1328 u28 28) u30 30),(R Z5244 u90 90),(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨(R u107 Z2238 107),Z5745,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2959,(R Z7325 u16 16),Z2959,Z2959⟩⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),(R (R Z4391 u23 23) u87 87),(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨Z1584,Z5369,Z1584,Z1584⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6264 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3189,(R Z7474 u104 104),Z3189,Z3189⟩⟩,⟨⟨Z992,Z4586,Z992,Z992⟩,⟨(R u107 Z1830 107),(R (R Z5522 u23 23) u87 87),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2648,(R (R Z6828 u64 64) u128 128),Z2648,Z2648⟩,⟨Z3454,(R Z7673 u104 104),Z3454,Z3454⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35253 ok35253)
