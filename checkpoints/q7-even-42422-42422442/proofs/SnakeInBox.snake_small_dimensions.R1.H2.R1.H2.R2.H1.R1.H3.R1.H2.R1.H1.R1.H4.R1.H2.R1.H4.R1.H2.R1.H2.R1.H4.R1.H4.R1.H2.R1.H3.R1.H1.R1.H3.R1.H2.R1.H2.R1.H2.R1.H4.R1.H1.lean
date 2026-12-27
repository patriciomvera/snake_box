import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s40460 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440925) (lf 7674647265562168016932) (lf 57349)) (node (lf 15637717129) (lf 12885426204) (lf 15637717129) (lf 15637717129)) (node (lf 141300197630113) (lf 1044957718492545036) (lf 141300197630113) (lf 141300197630113)) (node (lf 1843423) (lf 801728703997820940) (lf 1843423) (lf 1843423))) (node (node (lf 13490135177) (lf 3490125) (lf 1062952877561839658) (lf 13490135177)) (node (lf 11879669903) (lf 810731499300290584) (lf 11879669903) (lf 11879669903)) (node (lf 8560226109437932765320) (lf 130856044986478) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449944167) (lf 1153025967607234572) (lf 7449944167) (lf 7449944167))) (node (node (lf 46732801155093) (lf 1597468) (lf 855787295641944120) (lf 46732801155093)) (node (lf 134702591025317) (lf 1008908577555300380) (lf 134702591025317) (lf 134702591025317)) (node (lf 8781650092016033906830) (lf 140751649718314) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657385143260479568) (lf 1153022669609173012) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 12550627467) (lf 1008913529518686238) (lf 1153052362329145452) (lf 12550627467)) (node (lf 9224218816401005428890) (lf 7084387492795500675124) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1826967) (lf 1062977070374420584) (lf 1826967) (lf 1826967)) (node (lf 16443613373) (lf 1062947379332612146) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 1335443) (lf 3211559) (lf 1071960076413943844) (lf 1335443)) (node (lf 10994736873683535806474) (lf 139648580960286) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 97926681115943859833552900) (lf 116011094360078) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8302034753247350751392) (lf 9002749775282748817420) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 11476885643) (lf 3391835) (lf 8707664940288851722288) (lf 11476885643)) (node (lf 4362477613) (lf 6862963498122637312024) (lf 4362477613) (lf 4362477613)) (node (lf 1679437) (lf 122608164306980) (lf 1679437) (lf 1679437)) (node (lf 128108541542600) (lf 6567779558648170446862) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 954862087250813060) (lf 12885426211) (lf 1153051259327840312) (lf 954862087250813060)) (node (lf 12819259543) (lf 6641602572536254922782) (lf 12819259543) (lf 12819259543)) (node (lf 123709085556937) (lf 116011094655026) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443662517) (lf 1153051256911921172) (lf 16443662517) (lf 16443662517))) (node (node (lf 87421577519247) (lf 1008913530995081268) (lf 87421577519247) (lf 87421577519247)) (node (lf 69823350956063) (lf 9371810782835944980538) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101272277) (lf 6789032397843495747592) (lf 15101272277) (lf 15101272277)) (node (lf 141304358953199) (lf 130854501482606) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 11074084997) (lf 3309875) (lf 140749299908646) (lf 11074084997)) (node (lf 59926403964941) (lf 123157382692916) (lf 59926403964941) (lf 59926403964941)) (node (lf 6912811079) (lf 950356288330924052) (lf 6912811079) (lf 6912811079)) (node (lf 1990887) (lf 9002776796880513089548) (lf 1990887) (lf 1990887))) (node (node (lf 112159649513604) (lf 3244397) (lf 8707718983484380266544) (lf 112159649513604)) (node (lf 12550824083) (lf 8265006119719660945432) (lf 12550824083) (lf 12550824083)) (node (lf 130305886871693) (lf 122607358050342) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941613) (lf 1062937482922655764) (lf 1941613) (lf 1941613))) (node (node (lf 1253401) (lf 878300893584719896) (lf 140751448539216) (lf 1253401)) (node (lf 1581241) (lf 7379562407478526738462) (lf 1581241) (lf 1581241)) (node (lf 102762089264516544363790356) (lf 1098994319904112696) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852597305) (lf 140748495519780) (lf 7852597305) (lf 7852597305))) (node (node (lf 123158188531864) (lf 1144021520621748288) (lf 123158188531864) (lf 123158188531864)) (node (lf 17114325179) (lf 1004379691844468744) (lf 17114325179) (lf 17114325179)) (node (lf 1827037) (lf 6567779555349635563528) (lf 1827037) (lf 1827037)) (node (lf 3252619) (lf 140751448309840) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10134610055) (lf 3522881) (lf 1153018273038991402) (lf 10134610055)) (node (lf 97318390243469) (lf 113263120072776) (lf 97318390243469) (lf 97318390243469)) (node (lf 99135754527527676485877828) (lf 116009886548010) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693605) (lf 7010591487311040937996) (lf 7315693605) (lf 7315693605))) (node (node (lf 927828394254614662) (lf 3506553) (lf 1153055656837546032) (lf 927828394254614662)) (node (lf 11363716797751741530132) (lf 1144001175226662940) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1695823) (lf 950356289807319082) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 8707628896098669903892) (lf 16040943823) (lf 16040943823))) (node (node (lf 119307817394313) (lf 107215269134364) (lf 1153051259730493502) (lf 119307817394313)) (node (lf 105016045559979) (lf 8264952087519248678956) (lf 105016045559979) (lf 105016045559979)) (node (lf 679959) (lf 17181696188) (lf 679959) (lf 679959)) (node (lf 17114816747) (lf 1062942981286101034) (lf 17114816747) (lf 17114816747))) (node (node (lf 15369347237) (lf 10200776728) (lf 15369347237) (lf 15369347237)) (node (lf 141300197744829) (lf 950340894631034892) (lf 141300197744829) (lf 141300197744829)) (node (lf 6510321749) (lf 1153051256106614792) (lf 6510321749) (lf 6510321749)) (node (lf 3162383) (lf 7010528450110397169700) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359007) (lf 9002812838871671652388) (lf 77978150488493595035746308)) (node (lf 15637880969) (lf 14227767324) (lf 15637880969) (lf 15637880969)) (node (lf 9445602264933327044768) (lf 140751649472524) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1843297) (lf 882793497290637324) (lf 1843297) (lf 1843297))) (node (node (lf 2885787659) (lf 3457359) (lf 8560145027595900534826) (lf 2885787659)) (node (lf 16040468623) (lf 1008889885857382424) (lf 16040468623) (lf 16040468623)) (node (lf 1663051) (lf 134155385176180) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 8707908114877520871436) (lf 16040927463) (lf 16040927463))) (node (node (lf 99516071190675) (lf 13087522846) (lf 1098981675520393272) (lf 99516071190675)) (node (lf 134702859460757) (lf 1008911876090232860) (lf 134702859460757) (lf 134702859460757)) (node (lf 5436465229) (lf 1004403883784994864) (lf 5436465229) (lf 5436465229)) (node (lf 7852679219) (lf 1044938477575929876) (lf 7852679219) (lf 7852679219))) (node (node (lf 1279072873654468628) (lf 1144008874291871788) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12953559227) (lf 7527136372163099492404) (lf 12953559227) (lf 12953559227)) (node (lf 9076798002143725928598) (lf 1071986467847127148) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1153058959936815292) (lf 882806692772347960) (lf 1153058959936815292) (lf 1153058959936815292)))) (node (node (node (lf 872488965) (lf 3162411) (lf 1153025969217847332) (lf 872488965)) (node (lf 15772000427) (lf 109962706092076) (lf 15772000427) (lf 15772000427)) (node (lf 125908377215173) (lf 1062965520066510862) (lf 125908377215173) (lf 125908377215173)) (node (lf 876645) (lf 828739301008523276) (lf 876645) (lf 876645))) (node (node (lf 24740957888523) (lf 3375457) (lf 7010591507102250238000) (lf 24740957888523)) (node (lf 1581233) (lf 8264916047727113371672) (lf 1581233) (lf 1581233)) (node (lf 59928820162629) (lf 950373881590972452) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960491) (lf 9002812826777043746830) (lf 7449960491) (lf 7449960491))) (node (node (lf 1677910023) (lf 13423370312) (lf 1044939579771912254) (lf 1677910023)) (node (lf 135252279705750) (lf 7822194193255813709854) (lf 135252279705750) (lf 135252279705750)) (node (lf 123159329751240) (lf 1062965522482430002) (lf 123159329751240) (lf 123159329751240)) (node (lf 134705544077493) (lf 765702107344224292) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 8191210140627843104910) (lf 927843788759089210) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575611) (lf 8265060184905422045248) (lf 12953575611) (lf 12953575611)) (node (lf 15101272217) (lf 720654014831771656) (lf 15101272217) (lf 15101272217)) (node (lf 9445881521099197104318) (lf 1044939577892864062) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13221601413) (lf 3522869) (lf 129754989428774) (lf 13221601413)) (node (lf 59926403915789) (lf 112162668904506) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490512007) (lf 122608164175892) (lf 13490512007) (lf 13490512007)) (node (lf 1925315) (lf 846773496364531724) (lf 1925315) (lf 1925315))) (node (node (lf 112161729912964) (lf 3441009) (lf 1153029268558086192) (lf 112161729912964)) (node (lf 1482805) (lf 8265096191712208519192) (lf 1482805) (lf 1482805)) (node (lf 121510062301325) (lf 14966816806) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906726061) (lf 6272631656766815633428) (lf 15906726061) (lf 15906726061))) (node (node (lf 10330573011789929414664) (lf 900827138058944536) (lf 140753059151976) (lf 10330573011789929414664)) (node (lf 106115288703129) (lf 8265006123018195828766) (lf 106115288703129) (lf 106115288703129)) (node (lf 134704738771093) (lf 116011631607876) (lf 134704738771093) (lf 134704738771093)) (node (lf 13872483031964266987576) (lf 12617777190) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 417827) (lf 1008916280780783688) (lf 417827) (lf 417827)) (node (lf 17114325151) (lf 116007603847176) (lf 17114325151) (lf 17114325151)) (node (lf 1810587) (lf 6789167505832317108232) (lf 1810587) (lf 1810587)) (node (lf 3350935) (lf 140753058922600) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188963496369373188) (lf 3227973) (lf 9002812842170206535722) (lf 1188963496369373188)) (node (lf 130304007577741) (lf 113263388508236) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912455614661) (lf 116010423418930) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906709733) (lf 9002839847275296391180) (lf 15906709733) (lf 15906709733))) (node (node (lf 10134659219) (lf 3416479) (lf 1153022671622438962) (lf 10134659219)) (node (lf 101716973740197) (lf 918828887084204060) (lf 101716973740197) (lf 101716973740197)) (node (lf 100949364644900102929465358) (lf 116011094589482) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114718415) (lf 846773496901402644) (lf 17114718415) (lf 17114718415))) (node (node (lf 7969822186296669536392) (lf 116559171977244) (lf 1153049061109858372) (lf 7969822186296669536392)) (node (lf 103916399583387) (lf 8264979109117012951084) (lf 103916399583387) (lf 103916399583387)) (node (lf 974871) (lf 1062965523690389572) (lf 974871) (lf 974871)) (node (lf 17249034485) (lf 828759099197292592) (lf 17249034485) (lf 17249034485))) (node (node (lf 125906229502117) (lf 102264782405656) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691323553) (lf 1004392886252634124) (lf 106115691323553) (lf 106115691323553)) (node (lf 6241820701) (lf 6272559594774731063308) (lf 6241820701) (lf 6241820701)) (node (lf 3326223) (lf 6567833613938326896676) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1335429) (lf 3522847) (lf 8707691955289546227748) (lf 1335429)) (node (lf 127555698196616) (lf 98966650126366) (lf 127555698196616) (lf 127555698196616)) (node (lf 1614019) (lf 122606285078542) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348688) (lf 140748226920460) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 5033517067) (lf 3424597) (lf 8707908131370195288106) (lf 5033517067)) (node (lf 16040583311) (lf 6862900447727854010392) (lf 16040583311) (lf 16040583311)) (node (lf 99740291179273090748661770) (lf 950352990869733412) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911047) (lf 1153052355886694412) (lf 16040911047) (lf 16040911047))) (node (node (lf 117108257235077) (lf 13087637548) (lf 8707746009480191049784) (lf 117108257235077)) (node (lf 9002857885867424759956) (lf 1008916274136809500) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750395977) (lf 950367285326413872) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846315699) (lf 140750106034196) (lf 16846315699) (lf 16846315699))) (node (node (lf 1302559) (lf 864790095440904244) (lf 1302559) (lf 1302559)) (node (lf 106115557138605) (lf 7600959377255090946100) (lf 106115557138605) (lf 106115557138605)) (node (lf 729173) (lf 140753327874156) (lf 729173) (lf 729173)) (node (lf 1153055660864929980) (lf 1071957877122252856) (lf 1153055660864929980) (lf 1153055660864929980)))) (node (node (node (lf 1409392645) (lf 3326251) (lf 9003074047650059616292) (lf 1409392645)) (node (lf 15772115115) (lf 123156845821996) (lf 15772115115) (lf 15772115115)) (node (lf 125907840311429) (lf 140751649488910) (lf 125907840311429) (lf 125907840311429)) (node (lf 942187) (lf 6494019602851450667020) (lf 942187) (lf 942187))) (node (node (lf 9887797112474035109892) (lf 3490145) (lf 855787295105073200) (lf 9887797112474035109892)) (node (lf 11289920815357093109794) (lf 8264952076524132401176) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 100344827939109294114947140) (lf 1062972118612672548) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726091) (lf 738678309751390228) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671562903) (lf 14228676692) (lf 936856487249707076) (lf 10671562903)) (node (lf 35737953542169) (lf 7084360459103108497438) (lf 35737953542169) (lf 35737953542169)) (node (lf 1745107) (lf 140751649783858) (lf 1745107) (lf 1745107)) (node (lf 1040503) (lf 103365100175396) (lf 1040503) (lf 1040503))) (node (node (lf 123705863954585) (lf 918839888039215168) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575583) (lf 9371954901322555981888) (lf 12953575583) (lf 12953575583)) (node (lf 1007709) (lf 765699906710355976) (lf 1007709) (lf 1007709)) (node (lf 17249067201) (lf 936856485370658884) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 7231862348606289805445) (lf 3506491) (lf 6567833617236861780010) (lf 7231862348606289805445)) (node (lf 130304007577771) (lf 139650460008506) (lf 130304007577771) (lf 130304007577771)) (node (lf 8486430125394151096454) (lf 1062965520469164052) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8929278100447367282850) (lf 9002803818478277361676) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1216014782356905990) (lf 3277173) (lf 1153035865627951152) (lf 1216014782356905990)) (node (lf 29140480991253) (lf 810734797835190300) (lf 29140480991253) (lf 29140480991253)) (node (lf 130305886822541) (lf 122609505796134) (lf 130305886822541) (lf 130305886822541)) (node (lf 1067481769849749676) (lf 846766899831537684) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 101715094462613) (lf 1144021517937393688) (lf 140753461805166) (lf 101715094462613)) (node (lf 67624193450027) (lf 8265042151815214858270) (lf 67624193450027) (lf 67624193450027)) (node (lf 8117540287063797563540) (lf 127558315638888) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8523833459) (lf 134151156957222) (lf 8523833459) (lf 8523833459))) (node (node (lf 1351717) (lf 1144026468625399884) (lf 1351717) (lf 1351717)) (node (lf 1441187619047669808) (lf 116011094310920) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1728715) (lf 1153018270757289992) (lf 1728715) (lf 1728715)) (node (lf 3227913) (lf 1099009161700474990) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1188989885655097350) (lf 3375433) (lf 8560118005998136262698) (lf 1188989885655097350)) (node (lf 130304812884109) (lf 116562057658446) (lf 130304812884109) (lf 130304812884109)) (node (lf 128107132035269) (lf 14966816928) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443613413) (lf 936852085981970444) (lf 16443613413) (lf 16443613413))) (node (node (lf 12013756563) (lf 3441023) (lf 140750106279986) (lf 12013756563)) (node (lf 134702859460787) (lf 864790088797028380) (lf 134702859460787) (lf 134702859460787)) (node (lf 131405532717255) (lf 1004417077522071594) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449976881) (lf 6789203541226405904404) (lf 7449976881) (lf 7449976881))) (node (node (lf 2080612379) (lf 139648916504604) (lf 1153049061915164752) (lf 2080612379)) (node (lf 105015911211163) (lf 8265042159511796252716) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777863) (lf 140752455237700) (lf 1777863) (lf 1777863)) (node (lf 16846332093) (lf 1044931881311469616) (lf 16846332093) (lf 16846332093))) (node (node (lf 1324114368157466630) (lf 113259898847256) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 106115557171361) (lf 1004396184787566604) (lf 106115557171361) (lf 106115557171361)) (node (lf 1843421) (lf 846758103201513484) (lf 1843421) (lf 1843421)) (node (lf 3375385) (lf 7231916400593078714404) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597575) (lf 3260709) (lf 882808892064038948) (lf 1597575)) (node (lf 32438613270539) (lf 112160789856286) (lf 32438613270539) (lf 32438613270539)) (node (lf 46734412161093) (lf 1004396184921784334) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709622460577) (lf 6789140486433576091660) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 13624254603) (lf 3408215) (lf 1153055656434892842) (lf 13624254603)) (node (lf 1071961176731369614) (lf 7822131139562495524888) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 15772278987) (lf 950357388916310052) (lf 15772278987) (lf 15772278987)) (node (lf 860261) (lf 792721504877281294) (lf 860261) (lf 860261))) (node (node (lf 954846693886673028) (lf 13087703092) (lf 1153035866164822072) (lf 954846693886673028)) (node (lf 12819308723) (lf 1144027563506122780) (lf 12819308723) (lf 12819308723)) (node (lf 12396644407632502292552) (lf 1099000916437008432) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 7852564565) (lf 1153035863748902932) (lf 7852564565) (lf 7852564565))) (node (node (lf 88521357615255) (lf 954870335466537012) (lf 88521357615255) (lf 88521357615255)) (node (lf 864795044787683500) (lf 9371900851529957670964) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 6510288921) (lf 140753864745076) (lf 6510288921) (lf 6510288921)) (node (lf 14093884496544365527102) (lf 107764757299268) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4630683653) (lf 3309873) (lf 828755793682972710) (lf 4630683653)) (node (lf 26941055131661) (lf 109963242962996) (lf 26941055131661) (lf 26941055131661)) (node (lf 8412670170696942895236) (lf 950349691261059092) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990885) (lf 7010528436916257636364) (lf 1990885) (lf 1990885))) (node (node (lf 9887797121271134789636) (lf 3228003) (lf 1062952877964492848) (lf 9887797121271134789636)) (node (lf 12148170899) (lf 7600896311467144855576) (lf 12148170899) (lf 12148170899)) (node (lf 130306155323595) (lf 140751649669156) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943787) (lf 828750302298963988) (lf 16040943787) (lf 16040943787))) (node (node (lf 1237139) (lf 17046986878) (lf 1044949475376562256) (lf 1237139)) (node (lf 1405158271937314840) (lf 8264952079822667284510) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1744981) (lf 950373882933149752) (lf 1744981) (lf 1744981)) (node (lf 17114783975) (lf 1044925284241702948) (lf 17114783975) (lf 17114783975))) (node (node (lf 123156108132504) (lf 954870336271843392) (lf 123156108132504) (lf 123156108132504)) (node (lf 1564859) (lf 8265096218100487585864) (lf 1564859) (lf 1564859)) (node (lf 1007691) (lf 1044923083607834632) (lf 1007691) (lf 1007691)) (node (lf 3162371) (lf 140750643003460) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764803079) (lf 3408193) (lf 7231916403891613597738) (lf 4764803079)) (node (lf 103915460059277) (lf 116561118134336) (lf 103915460059277) (lf 103915460059277)) (node (lf 57729796874309) (lf 140752454844436) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258181) (lf 8707664920497642422284) (lf 7047258181) (lf 7047258181))) (node (node (lf 10671480967) (lf 3408249) (lf 8781713125362212110384) (lf 10671480967)) (node (lf 64325255864357) (lf 918821190502694940) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707800064226900869260) (lf 130856044576806) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826438324303) (lf 103364025434132) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 101715094446217) (lf 107214463729692) (lf 8781587032269226901566) (lf 101715094446217)) (node (lf 11585104751532957843482) (lf 8265096195010743402526) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 729159) (lf 130856850522222) (lf 729159) (lf 729159)) (node (lf 2056435) (lf 828755800662409258) (lf 2056435) (lf 2056435))) (node (node (lf 10773348927598900822020) (lf 1008922877850550356) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1441187619047669808) (lf 1071972718918615048) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1663131) (lf 936852085713534984) (lf 1663131) (lf 1663131)) (node (lf 3195149) (lf 6494019616045590200356) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13490004103) (lf 3244363) (lf 855787294702420010) (lf 13490004103)) (node (lf 8707709976289488486540) (lf 139652204838996) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107668971721) (lf 127557510103144) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443547813) (lf 1098981672567603212) (lf 16443547813) (lf 16443547813))) (node (node (lf 29138736029715) (lf 10939990040) (lf 9003074055346641010738) (lf 29138736029715)) (node (lf 103916265447589) (lf 864793387331960860) (lf 103916265447589) (lf 103916265447589)) (node (lf 8781650092566125297862) (lf 1062972119015325738) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315726417) (lf 1153019371074240532) (lf 7315726417) (lf 7315726417))) (node (node (lf 10671579283) (lf 878307491057238046) (lf 1153055658985029712) (lf 10671579283)) (node (lf 7010609527555859234970) (lf 8265069181109560524844) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2023635) (lf 1071972723750453328) (lf 2023635) (lf 2023635)) (node (lf 17248985277) (lf 140749300826160) (lf 17248985277) (lf 17248985277))) (node (node (lf 11879620745) (lf 10603446300) (lf 11879620745) (lf 11879620745)) (node (lf 141300197728417) (lf 122608164110348) (lf 141300197728417) (lf 141300197728417)) (node (lf 794719) (lf 738678309214519308) (lf 794719) (lf 794719)) (node (lf 3490073) (lf 6789203550022498926628) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 90117) (lf 3473693) (lf 8560090981101837107236) (lf 90117)) (node (lf 12416589961) (lf 13422362652) (lf 12416589961) (lf 12416589961)) (node (lf 7121298999747529801888) (lf 1071979316256817164) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1827023) (lf 828750301762093068) (lf 1827023) (lf 1827023))) (node (node (lf 900803497552822404) (lf 3359055) (lf 1071960076816597034) (lf 900803497552822404)) (node (lf 16040468651) (lf 837753097467166744) (lf 16040468651) (lf 16040468651)) (node (lf 8560262138234951729288) (lf 130852622024799) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274535) (lf 8707745985290935238668) (lf 7047274535) (lf 7047274535))) (node (node (lf 46731190509573) (lf 10603487262) (lf 936852088934760504) (lf 46731190509573)) (node (lf 134702591025301) (lf 1144016568389681180) (lf 134702591025301) (lf 134702591025301)) (node (lf 1712209) (lf 140752455024682) (lf 1712209) (lf 1712209)) (node (lf 1657385143260282928) (lf 855787293226024980) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 837756402512576650) (lf 1144021518340046878) (lf 1153055660864077932) (lf 837756402512576650)) (node (lf 9224227823600260169882) (lf 8264979113515059462196) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2023623) (lf 1071984262045827155) (lf 2023623) (lf 2023623)) (node (lf 16443482301) (lf 1098976176351641650) (lf 16443482301) (lf 16443482301)))) (node (node (node (lf 1597587) (lf 3227943) (lf 1098981674178215972) (lf 1597587)) (node (lf 10994736881380117200906) (lf 98967589650476) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 117111747322053) (lf 122608164126734) (lf 117111747322053) (lf 117111747322053)) (node (lf 9445746397716005191840) (lf 1153011673955860492) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 13624500363) (lf 3490139) (lf 9002812845468741419056) (lf 13624500363)) (node (lf 167130062790700) (lf 7379472332187444281368) (lf 167130062790700) (lf 167130062790700)) (node (lf 44535388921869) (lf 950363985986175012) (lf 44535388921869) (lf 44535388921869)) (node (lf 1925227) (lf 846766899428884494) (lf 1925227) (lf 1925227))) (node (node (lf 1237015) (lf 12886237248) (lf 1153052358839484472) (lf 1237015)) (node (lf 104465954128022) (lf 6862963501421172195358) (lf 104465954128022) (lf 104465954128022)) (node (lf 1008921229322191048) (lf 950367285460631602) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16443547861) (lf 1153052356423565332) (lf 16443547861) (lf 16443547861))) (node (node (lf 105014032031887) (lf 1144021519816441908) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216705567) (lf 9371954898024021098554) (lf 69823216705567) (lf 69823216705567)) (node (lf 14564368585) (lf 846753704886501384) (lf 14564368585) (lf 14564368585)) (node (lf 141304358887615) (lf 134153036365940) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13221568645) (lf 3391797) (lf 1062950674377408550) (lf 13221568645)) (node (lf 26941055082509) (lf 139650057355316) (lf 26941055082509) (lf 26941055082509)) (node (lf 4899528711) (lf 950357387842568212) (lf 4899528711) (lf 4899528711)) (node (lf 1892547) (lf 1153014972490792972) (lf 1892547) (lf 1892547))) (node (node (lf 918828891447050372) (lf 3342701) (lf 9002866888664269963312) (lf 918828891447050372)) (node (lf 16308986035) (lf 9371810764144247308312) (lf 16308986035) (lf 16308986035)) (node (lf 130306155323589) (lf 116010422517798) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315497005) (lf 1071944682177413140) (lf 7315497005) (lf 7315497005))) (node (node (lf 31337759301641) (lf 837759151089598488) (lf 1062977068025610344) (lf 31337759301641)) (node (lf 12953526425) (lf 7527136360068471586846) (lf 12953526425) (lf 12953526425)) (node (lf 102762974726248130400632852) (lf 140751649833016) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1693418338862825560) (lf 93469226123302) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 303139) (lf 918844288233209928) (lf 303139) (lf 303139)) (node (lf 140200551866527) (lf 950340894362599432) (lf 140200551866527) (lf 140200551866527)) (node (lf 1810643) (lf 846766899026231304) (lf 1810643) (lf 1810643)) (node (lf 3293443) (lf 1062977066146562152) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355835527) (lf 3547567) (lf 6789203553321033809962) (lf 13355835527)) (node (lf 130304007577765) (lf 116561655005256) (lf 130304007577765) (lf 130304007577765)) (node (lf 99135754527523827993837576) (lf 122606956314666) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7852564549) (lf 7231952416195958210572) (lf 7852564549) (lf 7852564549))) (node (node (lf 1204243) (lf 3539321) (lf 846777896961245234) (lf 1204243)) (node (lf 11363716796102272647188) (lf 810742494416699420) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 61028331806735) (lf 950357389318963242) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203773452495) (lf 9002776801278559600660) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 6789122479188201341064) (lf 109964249595932) (lf 1153052359242137662) (lf 6789122479188201341064)) (node (lf 103916399648939) (lf 9371756731943835041836) (lf 103916399648939) (lf 103916399648939)) (node (lf 778263) (lf 1062965523287736382) (lf 778263) (lf 778263)) (node (lf 17114816699) (lf 1098971778305130538) (lf 17114816699) (lf 17114816699))) (node (node (lf 12148056197) (lf 86871619387416) (lf 12148056197) (lf 12148056197)) (node (lf 106115691389105) (lf 1004384090159480844) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510321741) (lf 846754804666581004) (lf 6510321741) (lf 6510321741)) (node (lf 3211535) (lf 8707628904894762926116) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1106053) (lf 3408159) (lf 1153019372147982372) (lf 1106053)) (node (lf 101166882259080) (lf 15033171996) (lf 101166882259080) (lf 101166882259080)) (node (lf 9445602263833815416992) (lf 140752454778892) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 12986944728738600517712) (lf 1044923083876270092) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 5033271307) (lf 3342673) (lf 8707718980185845383210) (lf 5033271307)) (node (lf 12819193999) (lf 1143997876691763224) (lf 12819193999) (lf 12819193999)) (node (lf 5302231115) (lf 17181597856) (lf 5302231115) (lf 5302231115)) (node (lf 16577798375) (lf 1153049057351761932) (lf 16577798375) (lf 16577798375))) (node (node (lf 117108257235091) (lf 11543085091) (lf 140750106329144) (lf 117108257235091)) (node (lf 134702322458773) (lf 1144019866924613660) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750412361) (lf 116011094638640) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577896691) (lf 1062952876085444628) (lf 16577896691) (lf 16577896691))) (node (node (lf 1279072873654468620) (lf 1144021519279570988) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 103916399665325) (lf 7600923348458071916596) (lf 103916399665325) (lf 103916399665325)) (node (lf 1777753) (lf 1099008065611399276) (lf 1777753) (lf 1777753)) (node (lf 1153058959936684220) (lf 936849888300892216) (lf 1153058959936684220) (lf 1153058959936684220)))) (node (node (node (lf 1409359877) (lf 3195179) (lf 9002947946860493013028) (lf 1409359877)) (node (lf 102815948431499) (lf 112161729380396) (lf 102815948431499) (lf 102815948431499)) (node (lf 117111478853765) (lf 1062972117136277518) (lf 117111478853765) (lf 117111478853765)) (node (lf 942181) (lf 103363488563212) (lf 942181) (lf 942181))) (node (node (lf 24740957888517) (lf 3408225) (lf 8707691961886615994416) (lf 24740957888517)) (node (lf 12953460909) (lf 9371720692151699734552) (lf 12953460909) (lf 12953460909)) (node (lf 44535388872717) (lf 1004417077119418404) (lf 44535388872717) (lf 44535388872717)) (node (lf 7181262891) (lf 1062952875682791438) (lf 7181262891) (lf 7181262891))) (node (node (lf 2080563219) (lf 13691805772) (lf 1062953978281427006) (lf 2080563219)) (node (lf 135252682408086) (lf 8264916051025648255006) (lf 135252682408086) (lf 135252682408086)) (node (lf 123159329734856) (lf 1071972721737187378) (lf 123159329734856) (lf 123159329734856)) (node (lf 1103514964915290292) (lf 792723705108496420) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 8191210140627843072142) (lf 1008908582051905594) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575611) (lf 9371864829330008408128) (lf 12953575611) (lf 12953575611)) (node (lf 14564270233) (lf 846758102933078024) (lf 14564270233) (lf 14564270233)) (node (lf 9445881518900173848766) (lf 1062953976402378814) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 11074183301) (lf 3277113) (lf 17181409318) (lf 11074183301)) (node (lf 97318390292645) (lf 113262180548666) (lf 97318390292645) (lf 97318390292645)) (node (lf 15503843527) (lf 950373880517230612) (lf 15503843527) (lf 15503843527)) (node (lf 1925283) (lf 7231916387398939181068) (lf 1925283) (lf 1925283))) (node (node (lf 1171471) (lf 3457393) (lf 8560226095687728234544) (lf 1171471)) (node (lf 31339638579237) (lf 9371900836136794882072) (lf 31339638579237) (lf 31339638579237)) (node (lf 130306155323533) (lf 116011227922470) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676941) (lf 6493992585651732906004) (lf 15906676941) (lf 15906676941))) (node (node (lf 10330573028832560988180) (lf 918841536568459288) (lf 1071986466303623276) (lf 10330573028832560988180)) (node (lf 12416622745) (lf 9371810767442782191646) (lf 12416622745) (lf 12416622745)) (node (lf 134705007206597) (lf 122608701374532) (lf 134705007206597) (lf 134705007206597)) (node (lf 1693418338057388088) (lf 127554087092262) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1351843) (lf 1144024269602144328) (lf 1351843) (lf 1351843)) (node (lf 17114325151) (lf 950352988990685192) (lf 17114325151) (lf 17114325151)) (node (lf 1827019) (lf 846770197561163784) (lf 1827019) (lf 1827019)) (node (lf 3547567) (lf 1071986464424575084) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205143286557491204) (lf 3260741) (lf 1153019372550635562) (lf 9740205143286557491204)) (node (lf 103915460010125) (lf 116561923440716) (lf 103915460010125) (lf 103915460010125)) (node (lf 128106595147973) (lf 116010826072120) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443580645) (lf 1153022669072302092) (lf 16443580645) (lf 16443580645))) (node (node (lf 10403094675) (lf 3359103) (lf 855787295239290930) (lf 10403094675)) (node (lf 101716973740181) (lf 954857684640038940) (lf 101716973740181) (lf 101716973740181)) (node (lf 100949364644900102929432590) (lf 122608164356138) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1144045712696983758) (lf 8707655917696434176020) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 7969822190145161576584) (lf 116561319460892) (lf 1153051260133146692) (lf 7969822190145161576584)) (node (lf 138001394393259) (lf 9371783753541599313964) (lf 138001394393259) (lf 138001394393259)) (node (lf 103367511432038938879508502) (lf 1062972120760156228) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17249034477) (lf 103365905481776) (lf 17249034477) (lf 17249034477))) (node (node (lf 8412526040113556504708) (lf 105563317338136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197744817) (lf 116007872282636) (lf 141300197744817) (lf 141300197744817)) (node (lf 6241755165) (lf 6493920523659648335884) (lf 6241755165) (lf 6241755165)) (node (lf 3391763) (lf 6789194542823244169252) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 9002839860469435924516) (lf 1597573)) (node (lf 127555698294920) (lf 102265185058846) (lf 127555698294920) (lf 127555698294920)) (node (lf 1630403) (lf 950349690858405902) (lf 1630403) (lf 1630403)) (node (lf 1585320401457315920) (lf 6272631652368769122316) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 9597722763) (lf 3473749) (lf 1153049059365027882) (lf 9597722763)) (node (lf 104465417191566) (lf 7084261376612771282968) (lf 104465417191566) (lf 104465417191566)) (node (lf 13893214411) (lf 1004396186398179364) (lf 13893214411) (lf 13893214411)) (node (lf 1108016365787996358) (lf 1153055654421626892) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 117110136316053) (lf 12080021539) (lf 1153029269094957112) (lf 117110136316053)) (node (lf 9002839869819446395028) (lf 1144024264971190300) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5436448841) (lf 1062965522348212272) (lf 5436448841) (lf 5436448841)) (node (lf 9224480056519836713138) (lf 1153025968144105492) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10551960965571011592206) (lf 878307492533633076) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953559221) (lf 8265042163909842763828) (lf 12953559221) (lf 12953559221)) (node (lf 5973385241) (lf 140753461993582) (lf 5973385241) (lf 5973385241)) (node (lf 2089087) (lf 1098979474886524984) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483134469) (lf 3178801) (lf 1153051257985663012) (lf 2483134469)) (node (lf 8633913990596238000266) (lf 139649520484396) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8412670172896167502018) (lf 140752454795278) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 106994141370981130044981282) (lf 6567806579146423091212) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9887797121270128132100) (lf 3514795) (lf 882808892869345328) (lf 9887797121270128132100)) (node (lf 11289920812058490978322) (lf 9371756720948718764056) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 100344827885064449117683724) (lf 1071972720797663268) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726059) (lf 765699907515662356) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268893319) (lf 15033720928) (lf 1044942878306795588) (lf 10268893319)) (node (lf 4362543157) (lf 7379508364282998194206) (lf 4362543157) (lf 4362543157)) (node (lf 1728707) (lf 140752455090226) (lf 1728707) (lf 1728707)) (node (lf 974951) (lf 855774099891798052) (lf 974951) (lf 974951))) (node (node (lf 123708011454623) (lf 918841539252813888) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114341567) (lf 7600977402648716738632) (lf 17114341567) (lf 17114341567)) (node (lf 761883) (lf 792721504474628104) (lf 761883) (lf 761883)) (node (lf 141304358772929) (lf 1044942876427747396) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1105927) (lf 3162431) (lf 6789194546121779052586) (lf 1105927)) (node (lf 103915460059301) (lf 109964048269376) (lf 103915460059301) (lf 103915460059301)) (node (lf 1646665) (lf 1062972117538930708) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 1153018271025725452) (lf 1876069) (lf 1876069))) (node (node (lf 10671480971) (lf 3309941) (lf 8707908134668730171440) (lf 10671480971)) (node (lf 64324987412517) (lf 837756396002066460) (lf 64324987412517) (lf 64324987412517)) (node (lf 130306960629901) (lf 127558314950694) (lf 130306960629901) (lf 130306960629901)) (node (lf 1957999) (lf 8707601874500905631764) (lf 1957999) (lf 1957999))) (node (node (lf 88520954929289) (lf 89620801110044) (lf 140753864458356) (lf 88520954929289)) (node (lf 11584834533905444192282) (lf 9371846796239801221150) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9003002018649834406036) (lf 129756533588076) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523833451) (lf 17181179942) (lf 8523833451) (lf 8523833451))) (node (node (lf 10773132750418740527108) (lf 1008919579315667022) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1441187619047669808) (lf 122608164077576) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 2056403) (lf 8707691939896383438856) (lf 2056403) (lf 2056403)) (node (lf 3293449) (lf 140753461575790) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1188989885655097348) (lf 3408201) (lf 8707691958588081111082) (lf 1188989885655097348)) (node (lf 6936768500368374268044) (lf 123159127523406) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912455598217) (lf 116011228725310) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676933) (lf 1044938477039058956) (lf 15906676933) (lf 15906676933))) (node (node (lf 7748434236364146507923) (lf 3473791) (lf 8707718984583891894322) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 918833285130780700) (lf 99517816152213) (lf 99517816152213)) (node (lf 113813078204559) (lf 1044951123436044330) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449944145) (lf 846774596413046804) (lf 7449944145) (lf 7449944145))) (node (node (lf 1946378251) (lf 139651063988252) (lf 8781713142954398154832) (lf 1946378251)) (node (lf 138001528610987) (lf 9371846803936382615596) (lf 138001528610987) (lf 138001528610987)) (node (lf 2023641) (lf 1044951125986181200) (lf 2023641) (lf 2023641)) (node (lf 16846266557) (lf 1062946279820984368) (lf 16846266557) (lf 16846266557))) (node (node (lf 1324114368157466630) (lf 116558433779736) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 141300197728441) (lf 950360685840629772) (lf 141300197728441) (lf 141300197728441)) (node (lf 14832804045) (lf 8707529812508821061644) (lf 14832804045) (lf 14832804045)) (node (lf 3408153) (lf 8707655926492527198244) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204363) (lf 3309861) (lf 936852087592583204) (lf 1204363)) (node (lf 58827831877675) (lf 113260301500446) (lf 58827831877675) (lf 58827831877675)) (node (lf 97926681115943860034904130) (lf 1004399483456716814) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 141302345441441) (lf 846766899294666764) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 10403045515) (lf 3424599) (lf 6789203556619568693296) (lf 10403045515)) (node (lf 130854635831438) (lf 8264852997332330070040) (lf 130854635831438) (lf 130854635831438)) (node (lf 13893197963) (lf 1004400584444756004) (lf 13893197963) (lf 13893197963)) (node (lf 860233) (lf 828750301896310798) (lf 860233) (lf 860233))) (node (node (lf 954862087250813074) (lf 12483584058) (lf 8707908139066776682552) (lf 954862087250813074)) (node (lf 12416606359) (lf 1008922871206674460) (lf 12416606359) (lf 12416606359)) (node (lf 114912858317001) (lf 140751649767472) (lf 114912858317001) (lf 114912858317001)) (node (lf 7852433461) (lf 9003056024455457079316) (lf 7852433461) (lf 7852433461))) (node (node (lf 88521357615247) (lf 1008905279020367907) (lf 88521357615247) (lf 88521357615247)) (node (lf 1564735) (lf 9371954894725486215220) (lf 1564735) (lf 1564735)) (node (lf 729161) (lf 720652915320127496) (lf 729161) (lf 729161)) (node (lf 14093884494345342271550) (lf 114361827065936) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 4630814725) (lf 3162419) (lf 103365501861926) (lf 4630814725)) (node (lf 59926672416811) (lf 112162266251316) (lf 59926672416811) (lf 59926672416811)) (node (lf 8412670172895966150788) (lf 1004392886789505044) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876163) (lf 7231889365801174908940) (lf 1876163) (lf 1876163))) (node (node (lf 112711552835723) (lf 3309923) (lf 1098981674983522352) (lf 112711552835723)) (node (lf 16308936883) (lf 7822257240352062128152) (lf 16308936883) (lf 16308936883)) (node (lf 114912724082829) (lf 140752454975524) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846250155) (lf 103364831641620) (lf 16846250155) (lf 16846250155))) (node (node (lf 10671546503) (lf 17047249022) (lf 1062963873886077008) (lf 10671546503)) (node (lf 12953526453) (lf 9371756724247253647390) (lf 12953526453) (lf 12953526453)) (node (lf 51132995510293) (lf 1044951124375568440) (lf 51132995510293) (lf 51132995510293)) (node (lf 2089207) (lf 1062939682751217700) (lf 2089207) (lf 2089207))) (node (node (lf 1008911880453079192) (lf 1008911880586788928) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12819325087) (lf 8265069198701746569292) (lf 12819325087) (lf 12819325087)) (node (lf 614427) (lf 1062937482117349384) (lf 614427) (lf 614427)) (node (lf 3187075) (lf 1044949473497514064) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617368583) (lf 3440961) (lf 8560081977201117233194) (lf 2617368583)) (node (lf 130304812884139) (lf 123158187999296) (lf 130304812884139) (lf 130304812884139)) (node (lf 44535120437257) (lf 116009483894820) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258149) (lf 9002812825677532119052) (lf 7047258149) (lf 7047258149))) (node (node (lf 113810124955783) (lf 3424633) (lf 9003074054247129382960) (lf 113810124955783)) (node (lf 64325255864341) (lf 927828389891653660) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707854109071898132620) (lf 134154579509286) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826438291535) (lf 6494019607249497178132) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 119307280490633) (lf 102265520603164) (lf 8707908142365311565886) (lf 119307280490633)) (node (lf 11585104749883086422042) (lf 9371954882630858309662) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 974937) (lf 134154580099188) (lf 974937) (lf 974937)) (node (lf 2056427) (lf 103365502828586) (lf 2056427) (lf 2056427))) (node (node (lf 88255274414894044026257412) (lf 1144030866671910996) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 175926222979120) (lf 1099000913752653832) (lf 175926222979120) (lf 175926222979120)) (node (lf 2056347) (lf 1044938476770623496) (lf 2056347) (lf 2056347)) (node (lf 3244301) (lf 6567806592340562624548) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10268778629) (lf 3342667) (lf 882808892466692138) (lf 10268778629)) (node (lf 8707709974640019669132) (lf 139653010145376) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035209) (lf 129756533358700) (lf 128107132035209) (lf 128107132035209)) (node (lf 15369543845) (lf 140750105968652) (lf 15369543845) (lf 15369543845))) (node (node (lf 46731190509587) (lf 13087473688) (lf 1153051258925187122) (lf 46731190509587)) (node (lf 103916265447573) (lf 900822184887795740) (lf 103916265447573) (lf 103916265447573)) (node (lf 8191291231262545068174) (lf 1071972721200316458) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7315726385) (lf 846777894947979284) (lf 7315726385) (lf 7315726385))) (node (node (lf 10671579275) (lf 918841536971112478) (lf 8781713156148537688168) (lf 10671579275)) (node (lf 9224227824150620029098) (lf 8265096202707324796972) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1728663) (lf 1098994321514725456) (lf 1728663) (lf 1728663)) (node (lf 17248919773) (lf 828760198708920370) (lf 17248919773) (lf 17248919773))) (node (node (lf 15637815461) (lf 11543085084) (lf 15637815461) (lf 15637815461)) (node (lf 106115288670369) (lf 950367282910494732) (lf 106115288670369) (lf 106115288670369)) (node (lf 778319) (lf 87970325774348) (lf 778319) (lf 778319)) (node (lf 3522841) (lf 846774597486788644) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 90119) (lf 3490077) (lf 8707664933691781955620) (lf 90119)) (node (lf 15637881009) (lf 13690830876) (lf 15637881009) (lf 15637881009)) (node (lf 9445602264933595545776) (lf 1098994316951322636) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 2089183) (lf 103364831576076) (lf 2089183) (lf 2089183))) (node (node (lf 1138699) (lf 3408207) (lf 1098981674580869162) (lf 1138699)) (node (lf 12819243151) (lf 864774695634042904) (lf 12819243151) (lf 12819243151)) (node (lf 8560262142083443769480) (lf 130856850292846) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449927719) (lf 1153029266142167052) (lf 7449927719) (lf 7449927719))) (node (node (lf 46732801187861) (lf 10940039198) (lf 1044938479991849016) (lf 46732801187861)) (node (lf 103915996881045) (lf 900825483422728220) (lf 103915996881045) (lf 103915996881045)) (node (lf 44535523156041) (lf 950357389721616432) (lf 44535523156041) (lf 44535523156041)) (node (lf 1657385142991847472) (lf 882808890990297108) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1279038238836817932) (lf 810742494416699427) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115557187765) (lf 9371783757939645825076) (lf 106115557187765) (lf 106115557187765)) (node (lf 1630359) (lf 1071984268823871592) (lf 1630359) (lf 1630359)) (node (lf 15906611389) (lf 140749435043890) (lf 15906611389) (lf 15906611389)))) (node (node (node (lf 7158066364012550996100) (lf 3309863) (lf 140750106165284) (lf 7158066364012550996100)) (node (lf 12550774955) (lf 102266124582956) (lf 12550774955) (lf 12550774955)) (node (lf 125907840344261) (lf 1004417075643023374) (lf 125907840344261) (lf 125907840344261)) (node (lf 9445746397716005126304) (lf 765688905285812236) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 7453250302387237781643) (lf 3539291) (lf 1153019372953288752) (lf 7453250302387237781643)) (node (lf 1450157) (lf 7600833261072361553944) (lf 1450157) (lf 1450157)) (node (lf 42336231399437) (lf 1004407181514620964) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449976939) (lf 846770197963816974) (lf 7449976939) (lf 7449976939))) (node (node (lf 1677910035) (lf 12885450816) (lf 1153055657374416952) (lf 1677910035)) (node (lf 135252682408114) (lf 7379472335485979164702) (lf 135252682408114) (lf 135252682408114)) (node (lf 114912791199944) (lf 950373882530496562) (lf 114912791199944) (lf 114912791199944)) (node (lf 16443547829) (lf 1153055654958497812) (lf 16443547829) (lf 16443547829))) (node (node (lf 8191075032088930599054) (lf 864793393975787578) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1432179870104240158) (lf 7600959383852160712768) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 14564368537) (lf 8707493781512778776584) (lf 14564368537) (lf 14564368537)) (node (lf 9445881521099734106334) (lf 17181409440) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 10000375941) (lf 3424565) (lf 140749836845094) (lf 10000375941)) (node (lf 59926672416805) (lf 105565599039546) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893181639) (lf 950360686377500692) (lf 13893181639) (lf 13893181639)) (node (lf 1892515) (lf 6567833600744187363340) (lf 1892515) (lf 1892515))) (node (node (lf 112161729912970) (lf 3285391) (lf 1153025970023153712) (lf 112161729912970)) (node (lf 16308920467) (lf 9371846792941266337816) (lf 16308920467) (lf 16308920467)) (node (lf 114912724033677) (lf 116010825220134) (lf 114912724033677) (lf 114912724033677)) (node (lf 13429720636300764741676) (lf 1098966279941685268) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 31337759285257) (lf 864780748853870616) (lf 1071984267280367720) (lf 31337759285257)) (node (lf 1515673) (lf 7600923336363444011038) (lf 1515673) (lf 1515673)) (node (lf 134704738771141) (lf 140752455139384) (lf 134704738771141) (lf 134704738771141)) (node (lf 1693418338862825528) (lf 96767761055782) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 319523) (lf 1008916274136809507) (lf 319523) (lf 319523)) (node (lf 1564831) (lf 1004384089891045384) (lf 1564831) (lf 1564831)) (node (lf 1810635) (lf 8707601867903835865096) (lf 1810635) (lf 1810635)) (node (lf 3318163) (lf 1071984265401319528) (lf 3318163) (lf 3318163)))) (node (node (node (lf 891795199122014343) (lf 3178821) (lf 846774597889441834) (lf 891795199122014343)) (node (lf 103915728511117) (lf 123158724870216) (lf 103915728511117) (lf 103915728511117)) (node (lf 99135754527527676485877768) (lf 116010289201200) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852564517) (lf 8560117989505461846028) (lf 7852564517) (lf 7852564517))) (node (node (lf 3422724115) (lf 3187075) (lf 8707691962986127622194) (lf 3422724115)) (node (lf 11363716797751741415444) (lf 837764092583575580) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 100949364644900102929465414) (lf 950360687853895722) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718439) (lf 6567833605142233874452) (lf 17114718439) (lf 17114718439))) (node (node (lf 7969714099905612644488) (lf 112161125400604) (lf 8560226106682844512324) (lf 7969714099905612644488)) (node (lf 103916399648923) (lf 7379535393577343860780) (lf 103916399648923) (lf 103916399648923)) (node (lf 974919) (lf 1071972722542493758) (lf 974919) (lf 974919)) (node (lf 16846315707) (lf 140748898172970) (lf 16846315707) (lf 16846315707))) (node (node (lf 15369412773) (lf 94568200896536) (lf 15369412773) (lf 15369412773)) (node (lf 106115691389089) (lf 122606285062156) (lf 106115691389089) (lf 106115691389089)) (node (lf 6510321693) (lf 720657313635139596) (lf 6510321693) (lf 6510321693)) (node (lf 3244303) (lf 9002776810074652622884) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1138821) (lf 3440927) (lf 846777896021721124) (lf 1138821)) (node (lf 127555698294948) (lf 17046683676) (lf 127555698294948) (lf 127555698294948)) (node (lf 565315) (lf 950340894765252622) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 1062937482385784844) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 2885804043) (lf 3375445) (lf 1153025969620500522) (lf 2885804043)) (node (lf 16040583339) (lf 6346391613663047041048) (lf 16040583339) (lf 16040583339)) (node (lf 7181295691) (lf 17181696160) (lf 7181295691) (lf 7181295691)) (node (lf 15638257863) (lf 9003074034455920082956) (lf 15638257863) (lf 15638257863))) (node (node (lf 117110136283283) (lf 11544059948) (lf 8707718987882426777656) (lf 117110136283283)) (node (lf 6936804533563976614036) (lf 918844280247222300) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5436465225) (lf 122608164405296) (lf 5436465225) (lf 5436465225)) (node (lf 16443662515) (lf 1071960075340202004) (lf 16443662515) (lf 16443662515))) (node (node (lf 10478164980977407000588) (lf 837768490630152227) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12685107381) (lf 8265006135112823734324) (lf 12685107381) (lf 12685107381)) (node (lf 6510288981) (lf 1099008066416705644) (lf 6510288981) (lf 6510288981)) (node (lf 1153058959399813308) (lf 1044936279357980728) (lf 1153058959399813308) (lf 1153058959399813308)))) (node (node (node (lf 2483101701) (lf 3244331) (lf 1153035864822644772) (lf 2483101701)) (node (lf 129205167038635) (lf 113261241024556) (lf 129205167038635) (lf 129205167038635)) (node (lf 125908377247941) (lf 1071972719321268238) (lf 125908377247941) (lf 125908377247941)) (node (lf 876647) (lf 1062926485121449996) (lf 876647) (lf 876647))) (node (node (lf 42334217805837) (lf 3440993) (lf 9002839867066505691184) (lf 42334217805837)) (node (lf 1466419) (lf 7379508360984463310872) (lf 1466419) (lf 1466419)) (node (lf 59928820162573) (lf 1044951123033391140) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960235) (lf 140750105985038) (lf 16040960235) (lf 16040960235))) (node (node (lf 2080563207) (lf 13826023502) (lf 1098982775300456510) (lf 2080563207)) (node (lf 135252682358934) (lf 9371720695450234617886) (lf 135252682358934) (lf 135252682358934)) (node (lf 696403) (lf 1098994319501459506) (lf 696403) (lf 696403)) (node (lf 2023543) (lf 801730904363253796) (lf 2023543) (lf 2023543))) (node (node (lf 8191210140077751713934) (lf 1008913531397734458) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691405471) (lf 8265069192104676802624) (lf 106115691405471) (lf 106115691405471)) (node (lf 1008925627771322520) (lf 738678308946083848) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 9408965512754617893054) (lf 1071961175657136190) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221666949) (lf 3359035) (lf 140753058463782) (lf 13221666949)) (node (lf 103915728511147) (lf 116560715481146) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893165191) (lf 1044951121959649300) (lf 13893165191) (lf 13893165191)) (node (lf 1990851) (lf 8560081960708442816524) (lf 1990851) (lf 1990851))) (node (node (lf 1215988393071165446) (lf 3482023) (lf 8707800048277673082928) (lf 1215988393071165446)) (node (lf 31339638579221) (lf 9371954879332323426328) (lf 31339638579221) (lf 31339638579221)) (node (lf 130306960629957) (lf 116011630624806) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906676909) (lf 6567779561946705330196) (lf 15906676909) (lf 15906676909))) (node (node (lf 10330573028832560988168) (lf 954870333587488792) (lf 1099008064067895404) (lf 10330573028832560988168)) (node (lf 1531963) (lf 7527172388865490616350) (lf 1531963) (lf 1531963)) (node (lf 134704470204565) (lf 116012436914256) (lf 134704470204565) (lf 134704470204565)) (node (lf 1693417238545760312) (lf 129753110380582) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1400995) (lf 954875284275494988) (lf 1400995) (lf 1400995)) (node (lf 1581121) (lf 950357387037261832) (lf 1581121) (lf 1581121)) (node (lf 2056415) (lf 8707628889501600137224) (lf 2056415) (lf 2056415)) (node (lf 3178761) (lf 1099008062188847212) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1188989884648439812) (lf 3293509) (lf 846777896424374314) (lf 1188989884648439812)) (node (lf 130304812884133) (lf 123158993305676) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107132035271) (lf 122607895838776) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241477) (lf 855787292689154060) (lf 15638241477) (lf 15638241477))) (node (node (lf 12013707411) (lf 3383707) (lf 1062952878098710578) (lf 12013707411)) (node (lf 103915996995749) (lf 1144008871808172060) (lf 103915996995749) (lf 103915996995749)) (node (lf 114912858300559) (lf 950367284923760682) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449976937) (lf 9002803822876323872788) (lf 7449976937) (lf 7449976937))) (node (node (lf 7969822190145161560200) (lf 123156241842204) (lf 8707908152260916215888) (lf 7969822190145161560200)) (node (lf 105015911276715) (lf 7527172396562072010796) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777875) (lf 1099000917779185732) (lf 1777875) (lf 1777875)) (node (lf 17249034429) (lf 855780696961564720) (lf 17249034429) (lf 17249034429))) (node (node (lf 161630826807302) (lf 109961363914776) (lf 161630826807302) (lf 161630826807302)) (node (lf 141300197744801) (lf 122604942049292) (lf 141300197744801) (lf 141300197744801)) (node (lf 15101305045) (lf 6567707499954620760076) (lf 15101305045) (lf 15101305045)) (node (lf 3178773) (lf 846773497975144484) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138823) (lf 3195173) (lf 1153022670682914852) (lf 1138823)) (node (lf 1044936280432214152) (lf 105563719991326) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1663171) (lf 116008006500366) (lf 1663171) (lf 1663171)) (node (lf 141302345474209) (lf 6493992581253686394892) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 10403029131) (lf 3539285) (lf 9003074050948594499626) (lf 10403029131)) (node (lf 130854635831466) (lf 7379409281792660979736) (lf 130854635831466) (lf 130854635831466)) (node (lf 15772262603) (lf 950356289404665892) (lf 15772262603) (lf 15772262603)) (node (lf 1908841) (lf 738678309348737038) (lf 1908841) (lf 1908841))) (node (node (lf 117110136283269) (lf 12080930868) (lf 8560226100085774745656) (lf 117110136283269)) (node (lf 9002857884217955877012) (lf 1008918473160097820) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510223437) (lf 1071979318672736304) (lf 6510223437) (lf 6510223437)) (node (lf 2007157) (lf 1153029266679037972) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613777399830) (lf 900827139937992756) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559213) (lf 9371864822732938641460) (lf 12953559213) (lf 12953559213)) (node (lf 6510288969) (lf 140753462091886) (lf 6510288969) (lf 6510288969)) (node (lf 14093884496544902529118) (lf 140749837697080) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4630618117) (lf 3211569) (lf 1153055656032239652) (lf 4630618117)) (node (lf 1417261) (lf 102266661453876) (lf 1417261) (lf 1417261)) (node (lf 7822338331541218279556) (lf 116009215361044) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892581) (lf 6789167508031340363788) (lf 1892581) (lf 1892581))) (node (node (lf 9887797121271134789642) (lf 3539297) (lf 936852088397889584) (lf 9887797121271134789642)) (node (lf 92487031319405306755432466) (lf 7084387477402337886232) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 100344827939109294114947084) (lf 1098994318561935396) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846282987) (lf 792721505279934484) (lf 16846282987) (lf 16846282987))) (node (node (lf 1253527) (lf 15033172035) (lf 1062957276816310340) (lf 1253527)) (node (lf 3825639449) (lf 7527082316872943042590) (lf 3825639449) (lf 3825639449)) (node (lf 1990867) (lf 116011094704184) (lf 1990867) (lf 1990867)) (node (lf 17114783987) (lf 882795697656070180) (lf 17114783987) (lf 17114783987))) (node (node (lf 123708011454617) (lf 927847087293972544) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575583) (lf 8265060189303468556360) (lf 12953575583) (lf 12953575583)) (node (lf 680011) (lf 828750301493657608) (lf 680011) (lf 680011)) (node (lf 17248821441) (lf 1062957274937262148) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1006706695) (lf 3350935) (lf 846773498377797674) (lf 1006706695)) (node (lf 95119232770189) (lf 112163071557696) (lf 95119232770189) (lf 95119232770189)) (node (lf 40136939708425) (lf 1071972719723921428) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315726437) (lf 6789203536828359393292) (lf 7315726437) (lf 7315726437))) (node (node (lf 113810124955787) (lf 3252619) (lf 8781695110963702595632) (lf 113810124955787)) (node (lf 64324987412501) (lf 864777994168942620) (lf 64324987412501) (lf 64324987412501)) (node (lf 8707854109071898132676) (lf 129756532932646) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735147) (lf 9002749779680795328532) (lf 8523735147) (lf 8523735147))) (node (node (lf 88520954912905) (lf 107212987154460) (lf 8560226103384309628990) (lf 88520954912905)) (node (lf 11585104751532957909034) (lf 8265060166213724373022) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9002984002601856041108) (lf 129757338894444) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523833403) (lf 792727003643379754) (lf 8523833403) (lf 8523833403))) (node (node (lf 10773348927599370608674) (lf 1008922871206674467) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 175926223028280) (lf 1062965519663857672) (lf 175926223028280) (lf 175926223028280)) (node (lf 1728667) (lf 1153022668803866632) (lf 1728667) (lf 1728667)) (node (lf 3326217) (lf 140753864228980) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10268778631) (lf 3424585) (lf 9002839863767970807850) (lf 10268778631)) (node (lf 8707709976289488486564) (lf 139651802185806) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107668906181) (lf 122608298491966) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676901) (lf 1062952875548573708) (lf 15906676901) (lf 15906676901))) (node (node (lf 1220629) (lf 3506559) (lf 9002947954557074407474) (lf 1220629)) (node (lf 134702322573477) (lf 1008905279020367900) (lf 134702322573477) (lf 134702322573477)) (node (lf 131405532717199) (lf 1044957720505810986) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449944113) (lf 8707664924895688933396) (lf 7449944113) (lf 7449944113))) (node (node (lf 3959660571) (lf 774708756708950046) (lf 1153051260938453072) (lf 3959660571)) (node (lf 102816351084699) (lf 7822338316140471222316) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777815) (lf 1062965524495695952) (lf 1777815) (lf 1777815)) (node (lf 17248985325) (lf 1071953479075741744) (lf 17248985325) (lf 17248985325))) (node (node (lf 1324114368157466630) (lf 123155503644696) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 106115557105825) (lf 1004403881369075724) (lf 106115557105825) (lf 106115557105825)) (node (lf 1810645) (lf 9002677717688710758412) (lf 1810645) (lf 1810645)) (node (lf 3424537) (lf 9002803831672416895012) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335435) (lf 3326245) (lf 1044938478649671716) (lf 1335435)) (node (lf 10994520700901422022666) (lf 116558836432926) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 97926681079912863791333380) (lf 950357387439915022) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345375905) (lf 7010501415318493364236) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 11476787339) (lf 3490135) (lf 846774598292095024) (lf 11476787339)) (node (lf 130854635782286) (lf 9371657641756916432920) (lf 130854635782286) (lf 130854635782286)) (node (lf 15772246155) (lf 950360687451242532) (lf 15772246155) (lf 15772246155)) (node (lf 15638257865) (lf 1098966279539032078) (lf 15638257865) (lf 15638257865))) (node (node (lf 7822230218758660702340) (lf 12482797626) (lf 1153049060304551992) (lf 7822230218758660702340)) (node (lf 16577405107) (lf 1144030862041055260) (lf 16577405107) (lf 16577405107)) (node (lf 123709085573325) (lf 140752455073840) (lf 123709085573325) (lf 123709085573325)) (node (lf 13724904574675183108148) (lf 1153049057888632852) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 105014166282395) (lf 1008905283517022260) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738356244511) (lf 7527136375461634375738) (lf 35738356244511) (lf 35738356244511)) (node (lf 5973286937) (lf 6272523563778688778248) (lf 5973286937) (lf 5973286937)) (node (lf 115457101795695841518534718) (lf 127555966599272) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 9463472261) (lf 3195187) (lf 1062942977795899430) (lf 9463472261)) (node (lf 24741897609229) (lf 113261777895476) (lf 24741897609229) (lf 24741897609229)) (node (lf 1630279) (lf 116008409153556) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 8560054939110678544396) (lf 1876131) (lf 1876131))) (node (node (lf 112711552835717) (lf 3342691) (lf 140750106263600) (lf 112711552835717)) (node (lf 102816485367955) (lf 8264979098121896673304) (lf 102816485367955) (lf 102816485367955)) (node (lf 130305886871749) (lf 116009885581350) (lf 130305886871749) (lf 130305886871749)) (node (lf 15772246187) (lf 936836693356052500) (lf 15772246187) (lf 15772246187))) (node (node (lf 1302679) (lf 89620398440472) (lf 1071971073140834384) (lf 1302679)) (node (lf 1515701) (lf 7084387480700872769566) (lf 1515701) (lf 1515701)) (node (lf 64327135043605) (lf 1062965522885083192) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023655) (lf 1071946882005975076) (lf 2023655) (lf 2023655))) (node (node (lf 123158188531870) (lf 1008913531800387648) (lf 123158188531870) (lf 123158188531870)) (node (lf 17114325179) (lf 9371954907919625748556) (lf 17114325179) (lf 17114325179)) (node (lf 1007643) (lf 1098966279136378888) (lf 1007643) (lf 1007643)) (node (lf 3195139) (lf 1062963872007028816) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9597689991) (lf 3473729) (lf 8707655929791062081578) (lf 9597689991)) (node (lf 130303739125901) (lf 139650862661696) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729259970569) (lf 122606553661476) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852630117) (lf 1153019370537369612) (lf 7852630117) (lf 7852630117))) (node (node (lf 13892706439) (lf 3449251) (lf 1153051258790969392) (lf 13892706439)) (node (lf 64324987297813) (lf 954849988058529820) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707854107422429315212) (lf 17181597734) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203773485263) (lf 6789167512429386874900) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 119309428007061) (lf 107214866432028) (lf 1153049060707205182) (lf 119309428007061)) (node (lf 94905178124557991190806554) (lf 6862999537914772619308) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 729111) (lf 134155385405556) (lf 729111) (lf 729111)) (node (lf 2056379) (lf 882798996190953514) (lf 2056379) (lf 2056379))) (node (node (lf 12148121765) (lf 1144037461594194016) (lf 12148121765) (lf 12148121765)) (node (lf 106115691421873) (lf 140751649439752) (lf 106115691421873) (lf 106115691421873)) (node (lf 9224371956932425629850) (lf 1062952875280138248) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3293453) (lf 6789167521225479897124) (lf 3293453) (lf 3293453)))) (node (node (node (lf 110511187370117) (lf 3391821) (lf 936852087995236394) (lf 110511187370117)) (node (lf 8707709976289488437388) (lf 711652306021744664) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8560262142083443769540) (lf 129757338665068) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9003074085041038983332) (lf 8707718963693170966540) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 29139004497941) (lf 1335324) (lf 9003083062545895768114) (lf 29139004497941)) (node (lf 134702859493557) (lf 918836583665713180) (lf 134702859493557) (lf 134702859493557)) (node (lf 8781650092566125297806) (lf 1098994318964588586) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7315529777) (lf 8707691946493453205524) (lf 7315529777) (lf 7315529777))) (node (node (lf 12550660251) (lf 954870333990141982) (lf 1153051262549065832) (lf 12550660251)) (node (lf 9224227824150620029082) (lf 9371900847131911159852) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827015) (lf 140752455336016) (lf 1827015) (lf 1827015)) (node (lf 17248919741) (lf 103366039699506) (lf 17248919741) (lf 17248919741))) (node (node (lf 12416491657) (lf 12080021532) (lf 12416491657) (lf 12416491657)) (node (lf 141300197695665) (lf 1004410478438940684) (lf 141300197695665) (lf 141300197695665)) (node (lf 1040479) (lf 765699906978791436) (lf 1040479) (lf 1040479)) (node (lf 3375389) (lf 7010564478907416199204) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 155659) (lf 3522845) (lf 8781451909986754379812) (lf 155659)) (node (lf 15637815433) (lf 13825064988) (lf 15637815433) (lf 15637815433)) (node (lf 9445602264933595545760) (lf 1099000914021089292) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1826975) (lf 855771899526365196) (lf 1826975) (lf 1826975))) (node (node (lf 1006739467) (lf 3440975) (lf 140750106214442) (lf 1006739467)) (node (lf 16040583345) (lf 918817891967795224) (lf 16040583345) (lf 16040583345)) (node (lf 8560262142083443753096) (lf 134154579869812) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 6912794663) (lf 1153035863212032012) (lf 6912794663) (lf 6912794663))) (node (node (lf 83418980840614172431630340) (lf 10603749406) (lf 1062952878501363768) (lf 83418980840614172431630340)) (node (lf 134702859460773) (lf 927847081589604380) (lf 134702859460773) (lf 134702859460773)) (node (lf 53331750412365) (lf 950360688256548912) (lf 53331750412365) (lf 53331750412365)) (node (lf 1657384043480219696) (lf 936852086518841364) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 10478164980977407000588) (lf 837764092583575587) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115557187757) (lf 7379562419573154644020) (lf 106115557187757) (lf 106115557187757)) (node (lf 2023575) (lf 1099005867393450088) (lf 2023575) (lf 2023575)) (node (lf 1153058959936815324) (lf 103366442352696) (lf 1153058959936815324) (lf 1153058959936815324)))) (node (node (node (lf 1089541) (lf 3326247) (lf 8707718976887310499876) (lf 1089541)) (node (lf 11611234443) (lf 105564659515436) (lf 11611234443) (lf 11611234443)) (node (lf 112713432342661) (lf 1044957718626762766) (lf 112713432342661) (lf 112713432342661)) (node (lf 843877) (lf 792710503452688396) (lf 843877) (lf 843877))) (node (node (lf 1155085) (lf 3318163) (lf 846777896827027504) (lf 1155085)) (node (lf 12953460909) (lf 7822194189957278826520) (lf 12953460909) (lf 12953460909)) (node (lf 59928551710733) (lf 950367284521107492) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742763) (lf 1153018271159943182) (lf 7315742763) (lf 7315742763))) (node (node (lf 2080579607) (lf 13087801408) (lf 936853188714823742) (lf 2080579607)) (node (lf 1107989974287270038) (lf 7600833264370896437278) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 123159329751244) (lf 1044951123972915250) (lf 123159329751244) (lf 123159329751244)) (node (lf 16443416757) (lf 90170691207204) (lf 16443416757) (lf 16443416757))) (node (node (lf 8191210140627843104918) (lf 878307492936286266) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1432213955031851038) (lf 8265042170506912530496) (lf 1432213955031851038) (lf 1432213955031851038)) (node (lf 15101272265) (lf 1152998479547695112) (lf 15101272265) (lf 15101272265)) (node (lf 9445881521099733975230) (lf 936853186835775550) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11074117765) (lf 3506485) (lf 127555966140454) (lf 11074117765)) (node (lf 59926672416781) (lf 109963645616186) (lf 59926672416781) (lf 59926672416781)) (node (lf 15503794375) (lf 116011094409236) (lf 15503794375) (lf 15503794375)) (node (lf 1990891) (lf 6789194529629104635916) (lf 1990891) (lf 1990891))) (node (node (lf 918828891447050372) (lf 3375473) (lf 8707746005082144538672) (lf 918828891447050372)) (node (lf 8929061900174174208146) (lf 8265060162915189489688) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 130306960662733) (lf 14161510438) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906726093) (lf 140748226986004) (lf 15906726093) (lf 15906726093))) (node (node (lf 10330428896601853558792) (lf 878307490654584856) (lf 1099005865044639848) (lf 10330428896601853558792)) (node (lf 12953526453) (lf 7822284265248361283614) (lf 12953526453) (lf 12953526453)) (node (lf 119311307415701) (lf 122608298721342) (lf 119311307415701) (lf 119311307415701)) (node (lf 1693418338862694456) (lf 101165807632422) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 352291) (lf 1008916274136809539) (lf 352291) (lf 352291)) (node (lf 2089151) (lf 122606285029384) (lf 2089151) (lf 2089151)) (node (lf 2056413) (lf 6494019600652427411464) (lf 2056413) (lf 2056413)) (node (lf 3326211) (lf 1099005863165591656) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1122313) (lf 3195205) (lf 8707664936990316838954) (lf 1122313)) (node (lf 130304812916909) (lf 139651399532616) (lf 130304812916909) (lf 130304812916909)) (node (lf 99135754527527676485861384) (lf 122607358967856) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 6778560549) (lf 8707691942095406694412) (lf 6778560549) (lf 6778560549))) (node (node (lf 82814444134824463330082835) (lf 3219847) (lf 9002839868166017318962) (lf 82814444134824463330082835)) (node (lf 103916265447603) (lf 900814488306286620) (lf 103916265447603) (lf 103916265447603)) (node (lf 100948774286038799349235726) (lf 1004403883382341674) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040911055) (lf 6789194534027151147028) (lf 16040911055) (lf 16040911055))) (node (node (lf 7969822190145161576596) (lf 112163272884252) (lf 1153035866970128452) (lf 7969822190145161576596)) (node (lf 138001394393267) (lf 7822257251347178405932) (lf 138001394393267) (lf 138001394393267)) (node (lf 581655) (lf 1044951125180874820) (lf 581655) (lf 581655)) (node (lf 16846250171) (lf 801737501433020464) (lf 16846250171) (lf 16846250171))) (node (node (lf 15369281669) (lf 98966247473176) (lf 15369281669) (lf 15369281669)) (node (lf 141300197744825) (lf 950349690724188172) (lf 141300197744825) (lf 141300197744825)) (node (lf 6241820749) (lf 6051198665889813790732) (lf 6241820749) (lf 6241820749)) (node (lf 3293455) (lf 1153014974101405732) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1204357) (lf 3490079) (lf 7674674287159932289060) (lf 1204357)) (node (lf 127555161325704) (lf 94568603549726) (lf 127555161325704) (lf 127555161325704)) (node (lf 614467) (lf 116009215311886) (lf 614467) (lf 614467)) (node (lf 1585320401457348696) (lf 1098966279404814348) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 5033287691) (lf 3391829) (lf 8707746001783609655338) (lf 5033287691)) (node (lf 16040419471) (lf 6641539518842936737816) (lf 16040419471) (lf 16040419471)) (node (lf 5302214667) (lf 116009482895396) (lf 5302214667) (lf 5302214667)) (node (lf 16577847527) (lf 1153051256375050252) (lf 16577847527) (lf 16577847527))) (node (node (lf 99516071190661) (lf 11543273516) (lf 1153025970560024632) (lf 99516071190661)) (node (lf 9002857885867424759972) (lf 954873077803057180) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510223439) (lf 1004407182319927344) (lf 6510223439) (lf 6510223439)) (node (lf 16577880243) (lf 1098981673104474132) (lf 16577880243) (lf 16577880243))) (node (node (lf 1279072873654419468) (lf 837768491234181172) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12685107373) (lf 9371810779537410097204) (lf 12685107373) (lf 12685107373)) (node (lf 5973385289) (lf 140753327775852) (lf 5973385289) (lf 5973385289)) (node (lf 1126034063100707004) (lf 1062950677867495480) (lf 1126034063100707004) (lf 1126034063100707004)))) (node (node (node (lf 4630585349) (lf 3309867) (lf 1153049058962374692) (lf 4630585349)) (node (lf 12550758539) (lf 116559775957036) (lf 12550758539) (lf 12550758539)) (node (lf 117111747289221) (lf 1098994317085540366) (lf 117111747289221) (lf 117111747289221)) (node (lf 942183) (lf 140746883907596) (lf 942183) (lf 942183))) (node (node (lf 9887652997285959254020) (lf 3473761) (lf 1153022671488221232) (lf 9887652997285959254020)) (node (lf 11289668610479358230546) (lf 7822230218754297856024) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 59928551661581) (lf 1062965521542905892) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846266603) (lf 1153051256509267982) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268893331) (lf 14228414548) (lf 140750240579646) (lf 10268893331)) (node (lf 1515577) (lf 6862999530218191224862) (lf 1515577) (lf 1515577)) (node (lf 679955) (lf 1099000916571226162) (lf 679955) (lf 679955)) (node (lf 974963) (lf 828752502127525924) (lf 974963) (lf 974963))) (node (node (lf 106113677910169) (lf 1144021520219095098) (lf 106113677910169) (lf 106113677910169)) (node (lf 1581247) (lf 8265096213702441074752) (lf 1581247) (lf 1581247)) (node (lf 761931) (lf 87970057338888) (lf 761931) (lf 761931)) (node (lf 17249067233) (lf 140750240350270) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 13221798021) (lf 3391803) (lf 140753326932006) (lf 13221798021)) (node (lf 97318390292621) (lf 123157785346106) (lf 97318390292621) (lf 97318390292621)) (node (lf 15503777927) (lf 1044957719029415956) (lf 15503777927) (lf 15503777927)) (node (lf 1990819) (lf 8707655913298387664908) (lf 1990819) (lf 1990819))) (node (node (lf 1216014781350232070) (lf 3178869) (lf 8781587024572645507120) (lf 1216014781350232070)) (node (lf 64325255864371) (lf 774706000279355420) (lf 64325255864371) (lf 64325255864371)) (node (lf 121509793800333) (lf 116012436029478) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906480301) (lf 6789140490831622602772) (lf 15906480301) (lf 15906480301))) (node (node (lf 10330573028832560971784) (lf 1008913529116033048) (lf 140753327587436) (lf 10330573028832560971784)) (node (lf 34638576115755) (lf 7600959365160463040542) (lf 34638576115755) (lf 34638576115755)) (node (lf 9003002018649834406084) (lf 127557510332520) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056315) (lf 130852622024742) (lf 2056315) (lf 2056315))) (node (node (lf 1466531) (lf 1008918479804039244) (lf 1466531) (lf 1466531)) (node (lf 35738356228145) (lf 950360685572194312) (lf 35738356228145) (lf 35738356228145)) (node (lf 1826971) (lf 8707655911099364409352) (lf 1826971) (lf 1826971)) (node (lf 3211529) (lf 140753327358060) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740205143286557491204) (lf 3342661) (lf 7231952432688632627242) (lf 9740205143286557491204)) (node (lf 130303739076749) (lf 139651667968076) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455614601) (lf 14161510560) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241445) (lf 882808890453426188) (lf 15638241445) (lf 15638241445))) (node (node (lf 12013723795) (lf 3408255) (lf 1098981675117740082) (lf 12013723795)) (node (lf 103915996995733) (lf 837768490630152220) (lf 103915996995733) (lf 103915996995733)) (node (lf 131405666967695) (lf 950373881993625642) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449976913) (lf 1153018271562596372) (lf 7449976913) (lf 7449976913))) (node (node (lf 1269787) (lf 123158389325852) (lf 8781695128555888640080) (lf 1269787)) (node (lf 105015911276699) (lf 7822320301741961707564) (lf 105015911276699) (lf 105015911276699)) (node (lf 1827033) (lf 140751649931332) (lf 1827033) (lf 1827033)) (node (lf 16846332141) (lf 882802294725836848) (lf 16846332141) (lf 16846332141))) (node (node (lf 161635054706722) (lf 112160387203096) (lf 161635054706722) (lf 161635054706722)) (node (lf 106115557171377) (lf 950352989259120652) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101305037) (lf 6789068428839538032652) (lf 15101305037) (lf 15101305037)) (node (lf 3293461) (lf 7010555471708161441828) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 855787294299766820) (lf 1204359)) (node (lf 1400875) (lf 109961766567966) (lf 1400875) (lf 1400875)) (node (lf 1613893) (lf 950352989393338382) (lf 1613893) (lf 1613893)) (node (lf 141302345441489) (lf 6567779557548658819084) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 11476770955) (lf 3359063) (lf 1153051258388316202) (lf 11476770955)) (node (lf 130853696258190) (lf 7526983234382605828120) (lf 130853696258190) (lf 130853696258190)) (node (lf 13758980235) (lf 1004399484933111844) (lf 13758980235) (lf 13758980235)) (node (lf 860263) (lf 765699907113009166) (lf 860263) (lf 860263))) (node (node (lf 810731505810817156) (lf 12080144436) (lf 8707800052675719594040) (lf 810731505810817156)) (node (lf 9002857885867424645268) (lf 1008919572671741980) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510223433) (lf 1098994319367241776) (lf 6510223433) (lf 6510223433)) (node (lf 7852679253) (lf 8781587009179482718228) (lf 7852679253) (lf 7852679253))) (node (node (lf 10551960982613777399822) (lf 918841538447507508) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12685058221) (lf 8265069185507607035956) (lf 12685058221) (lf 12685058221)) (node (lf 794713) (lf 140753864646772) (lf 794713) (lf 794713)) (node (lf 14093884496544902398014) (lf 104466222415934) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2483200005) (lf 3244337) (lf 792726996127137830) (lf 2483200005)) (node (lf 26941055131685) (lf 105565196386356) (lf 26941055131685) (lf 26941055131685)) (node (lf 8412634141899923931268) (lf 122606285127700) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925349) (lf 846770197829599244) (lf 1925349) (lf 1925349))) (node (node (lf 81000834017453136196747268) (lf 3195235) (lf 1044938479454978096) (lf 81000834017453136196747268)) (node (lf 12550840499) (lf 7379535382582227583000) (lf 12550840499) (lf 12550840499)) (node (lf 100344827939109294114897932) (lf 1099000915631702052) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943819) (lf 801728704534691860) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671546515) (lf 15033983072) (lf 140750643232836) (lf 10671546515)) (node (lf 4362543129) (lf 7822230222052832739358) (lf 4362543129) (lf 4362543129)) (node (lf 1728659) (lf 122608164470840) (lf 1728659) (lf 1728659)) (node (lf 2023667) (lf 936838893184614436) (lf 2023667) (lf 2023667))) (node (node (lf 105563922088088) (lf 954868685058244672) (lf 105563922088088) (lf 105563922088088)) (node (lf 140200686117023) (lf 8265069196502723313736) (lf 140200686117023) (lf 140200686117023)) (node (lf 1007699) (lf 103364831543304) (lf 1007699) (lf 1007699)) (node (lf 141304291655872) (lf 1098986071956291652) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 2617319431) (lf 3375425) (lf 7010555475006696325162) (lf 2617319431)) (node (lf 130303739125925) (lf 113262583201856) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259986953) (lf 140751649538068) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852597349) (lf 846774595876175884) (lf 7852597349) (lf 7852597349))) (node (node (lf 13892706443) (lf 3375481) (lf 1153049059767681072) (lf 13892706443)) (node (lf 31339638464533) (lf 900806791724777500) (lf 31339638464533) (lf 31339638464533)) (node (lf 8117504253868195217548) (lf 129757338239014) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735119) (lf 1153011674492731412) (lf 8523735119) (lf 8523735119))) (node (node (lf 101715631349909) (lf 98966985670684) (lf 8707800055974254477374) (lf 101715631349909)) (node (lf 11585104751532957909018) (lf 8265069173412979130398) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9003002017000365523092) (lf 130856045215854) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089211) (lf 801734202898137130) (lf 2089211) (lf 2089211))) (node (node (lf 10773348923200854310916) (lf 1008922871206674499) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 175926223028272) (lf 1062972116733624328) (lf 175926223028272) (lf 175926223028272)) (node (lf 2056395) (lf 882808890184990728) (lf 2056395) (lf 2056395)) (node (lf 3178765) (lf 801730896981180452) (lf 3178765) (lf 3178765)))) (node (node (node (lf 110511187370119) (lf 3457353) (lf 1153022671085568042) (lf 110511187370119)) (node (lf 8707655931444491223180) (lf 123159530176596) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128106595131529) (lf 116011631378500) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547845) (lf 1071960074803331084) (lf 16443547845) (lf 16443547845))) (node (node (lf 15944596496403) (lf 3539327) (lf 1153035865762168882) (lf 15944596496403)) (node (lf 134702322573461) (lf 1144013269854748700) (lf 134702322573461) (lf 134702322573461)) (node (lf 131405532684431) (lf 1062965521945559082) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449747505) (lf 9002812830075578630164) (lf 7449747505) (lf 7449747505))) (node (node (lf 3959676955) (lf 864780749256523806) (lf 1153052360450097232) (lf 3959676955)) (node (lf 138001260109995) (lf 8265060173910305767468) (lf 138001260109995) (lf 138001260109995)) (node (lf 1728711) (lf 1062972121565462608) (lf 1728711) (lf 1728711)) (node (lf 17248985309) (lf 1098975076840013872) (lf 17248985309) (lf 17248985309))) (node (node (lf 12416589989) (lf 139648178307096) (lf 12416589989) (lf 12416589989)) (node (lf 141300197728433) (lf 116011094343692) (lf 141300197728433) (lf 141300197728433)) (node (lf 1810637) (lf 1153002877862707212) (lf 1810637) (lf 1810637)) (node (lf 3473689) (lf 1153018272636338212) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1597579) (lf 3162407) (lf 1062952877159186468) (lf 1597579)) (node (lf 10994736881380184383522) (lf 123155906297886) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 97926681115941660810297348) (lf 950360685974847502) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9445746397716005191888) (lf 8707601870102859120652) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 13624270987) (lf 3359067) (lf 7010564485504485965872) (lf 13624270987)) (node (lf 1450033) (lf 6641602569237720039448) (lf 1450033) (lf 1450033)) (node (lf 8634004080183119200394) (lf 116011094540324) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638241481) (lf 140748226936846) (lf 15638241481) (lf 15638241481))) (node (node (lf 954862087049461892) (lf 13087752250) (lf 9003074058645175894072) (lf 954862087049461892)) (node (lf 12819308695) (lf 1144037459110920220) (lf 12819308695) (lf 12819308695)) (node (lf 123709085573321) (lf 950360688390766642) (lf 123709085573321) (lf 123709085573321)) (node (lf 16443662549) (lf 9003074038853966594068) (lf 16443662549) (lf 16443662549))) (node (node (lf 105014166282383) (lf 1008905279020490804) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823350956091) (lf 8265006138411358617658) (lf 69823350956091) (lf 69823350956091)) (node (lf 729113) (lf 6493884492663606050824) (lf 729113) (lf 729113)) (node (lf 141304358985967) (lf 129754989854828) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 10000343173) (lf 3227955) (lf 1062946276330831910) (lf 10000343173)) (node (lf 59926403964965) (lf 116560312827956) (lf 59926403964965) (lf 59926403964965)) (node (lf 5302198343) (lf 950352989795991572) (lf 5302198343) (lf 5302198343)) (node (lf 1925351) (lf 8707628891700623392780) (lf 1925351) (lf 1925351))) (node (node (lf 94567463469188) (lf 3178861) (lf 8560145030894435418160) (lf 94567463469188)) (node (lf 133603213615283) (lf 9371783742546483036184) (lf 133603213615283) (lf 133603213615283)) (node (lf 112713566560397) (lf 122606955348006) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023324234301610) (lf 1044923084413141012) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1237127) (lf 107212584484888) (lf 1098992670905106512) (lf 1237127)) (node (lf 12416622745) (lf 8264979101420431556638) (lf 12416622745) (lf 12416622745)) (node (lf 102762974726248130400632900) (lf 1071972722139840568) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986913337) (lf 1098968479770247204) (lf 7986913337) (lf 7986913337))) (node (node (lf 1008911880453079192) (lf 1144019869408149568) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12819325087) (lf 950336496316022792) (lf 12819325087) (lf 12819325087)) (node (lf 104576584825608356753915930) (lf 140748226887688) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3227907) (lf 1098992669026058320) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10134560903) (lf 3506497) (lf 9002803834970951778346) (lf 10134560903)) (node (lf 103915728511141) (lf 112163608428616) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729796874249) (lf 14966587430) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693637) (lf 846777894411108364) (lf 7315693637) (lf 7315693637))) (node (node (lf 13892837519) (lf 3473785) (lf 1153052358302613552) (lf 13892837519)) (node (lf 11363446580124630417428) (lf 1008893184392282140) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 8707854109071898083468) (lf 17181696038) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718443) (lf 846770198366470164) (lf 17114718443) (lf 17114718443))) (node (node (lf 101715631349897) (lf 105564055535644) (lf 9003074061943710777406) (lf 101715631349897)) (node (lf 105016045559987) (lf 7379508371979579588652) (lf 105016045559987) (lf 105016045559987)) (node (lf 680007) (lf 17181597884) (lf 680007) (lf 680007)) (node (lf 17114816755) (lf 1044928582776586282) (lf 17114816755) (lf 17114816755))) (node (node (lf 11611185285) (lf 1144037463741677664) (lf 11611185285) (lf 11611185285)) (node (lf 106115691421857) (lf 1004380791624548364) (lf 106115691421857) (lf 106115691421857)) (node (lf 1810525) (lf 140750105935880) (lf 1810525) (lf 1810525)) (node (lf 3326221) (lf 846770199440212004) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13490004101) (lf 3457357) (lf 1044938479052324906) (lf 13490004101)) (node (lf 12819243179) (lf 774702701744455704) (lf 12819243179) (lf 12819243179)) (node (lf 7969930299079227113608) (lf 130852622024787) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1892455) (lf 9002866868873060663308) (lf 1892455) (lf 1892455))) (node (node (lf 46731190542357) (lf 548892) (lf 1153055656971763762) (lf 46731190542357)) (node (lf 101716973625493) (lf 954865381221548060) (lf 101716973625493) (lf 101716973625493)) (node (lf 8781650092566125265038) (lf 1099000916034355242) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7047094321) (lf 9002839851673342902292) (lf 7047094321) (lf 7047094321))) (node (node (lf 12550627475) (lf 1008895937332641822) (lf 1153052362060709992) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 9371954890327439704108) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2023647) (lf 1062977069569114216) (lf 2023647) (lf 2023647)) (node (lf 17248788669) (lf 1044932980823097394) (lf 17248788669) (lf 17248788669))) (node (node (lf 15637880997) (lf 12482723868) (lf 15637880997) (lf 15637880997)) (node (lf 141300197695649) (lf 1044951121422778380) (lf 141300197695649) (lf 141300197695649)) (node (lf 778271) (lf 792721504743063564) (lf 778271) (lf 778271)) (node (lf 3391773) (lf 7231925407792333471780) (lf 3391773) (lf 3391773)))))))
set_option maxRecDepth 524288 in
private def p40460 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c260b3816b007e49e293ed27d11d54c1e3039306a4f3181c1d8927900ba06aa93cc60707624afc93c817900494c1e1d69194a553179495452598a624962408d2a9024e22d40ca886310214c167c38fa305b23cc2981c5db0f154c062f285992552052c97fc8ad25fb23743fa52fb8eba1e2a404c85710be23b44598809116206542d9860ea50f4a1c0ca5283a50623aa97cc607077e465297bc60725eb0efc93d52f38c0a0edc0d385db0f4d4bc63b0875f0ca14bbe02281170036031a976c5350ebe1c4a975c6050ec60f0c3d652e98a6217cc2a952e78a62154a972c4230a9d4b8e298854ea5c322cc45852618d5a498296fc17503114b760c492db8ffe1fca93fc171024e49fc0ca52d9a34e052a96bc12725414b562f8878aa5a7202447692d190ae0f5a967c3c7225d4b3687890251e220b2c0ab910aa5971b7c3728650a5930f1c3d352c781fe4a562969294a58b0adc1bc52c3819646ac275816f0ace064a960c2b706f94a5e2fe9296a57f181c1d8813d034d4a5e30788a911da20244759296900b22cc4028188a533164c2969298a57b0f5495dc8b11166217a959c5e125654ae61d58406a56f22a495ac8ed11d54ace080929aa563041494e52af87764aae30392aaa55b08c432852ab827a4652954c5990c1d4a9e3cb88eb11da4a9642b83d4a547111424252a18bfe0e740bb8194a53f22ac8c7488f88ce21ce44788e910e5224646e8890a53b17a494dc52d0b1a150c8e7918ea533150c0a5888f11d21fca94bc1950ad21e5a94ac54311222374949c80103114a4634487a4a51f04d40b3480f9166203a946d1c303111ffe47487fea5171d1c944c8b111662382943c3d5250b2024941c8ed10ad4a0609a873b064d49fe0c4880924fb23b43fe527b826246528fdc60123f549e60bd81a683af00ec0eb52778be6108c2a85275866e167c0a6527380da207e40f88e50f9949c63b1926f8e761e9a936c6470c9603c4163526b808a031a934c2290ca1499e47087f991661fe2932c097017d498e3e58812a4c319a4368525f839a025c12c8232a4bb1acc04b825d046507be34281ee819302842ee40c5818a003406442f7839e0bda415c6a924b507c602d81c3105607c4313862d03aa495492d482b8386207c41088e511ce204c41581d50c52496a17bc0ed05ee480a92dc08d044149662f6855283df070c0f752578bba462425f80c6a4ab20a4409486d914e21b2929c82310254946063924f8982134c2ee524d81da492e0228116a49312fc2ee52478d4e1b12922c68b0ca1490e2248024a483022405b523f881a14f420f523d810e02ba91dc1c3046e087291cc661230d48de2d18588a46b03b4919c04d0a9a047a35bc04d0d6d48c60c0817f00491f6647387d8a45f17dc3c5522d905a1f048fc47b98f720022915c1c50d0a07ba914c17f06f9489e40f88e5244b20cc15147bd8f7a0022911c8d5118148863dd88d288771044268843a91a71034331853d084120ee0e5804b060a07aa3fdc5a30aa5133626684bd0bb91f2e472883a8f8b1f2c3fd47918f8a234a3c4c7890b8e1e42031c0630b1147f6208843a91a3231446847bb81ca1c240e488650f7620ec15948c3839647f23e4c7c91185208e472881e8f831f04411521f906222f631987c9117913de209806309ee1a44228521d8d5e1ac42ee521b903e239441952198ca2009439e9217827e0caa90ac8212427239c41548cf90762394467521190521f5a907c411009e19ec21b520d8f461eda905c411009e19ec21c47ef838a07ba3e2c7c50fdd20a64728828a413208441ec8e71079137e2ba832a89b3137c2e284d88fbb229c3ee52078fb6481646a8868a4071c3416341f5838a07d240bc8d5102d4806330803703b547fe35e80a3046547f633c870d058e003c0f548b98f8222e431951fb8bda168431051f9838e016c0f851f791da20228fac66d0d4147ce3398786a3e31c3417a872aa3db47c428991eca3e347b42848a60a3df144c34d916ca3db29a42868a5e83e7015c0f951eb8426082c8f4c66f0d41479e05185dca3cb1cc43a591e387b2478646d88dd10b521de466887696671a6c59951df8c0214c42d08588a3bb180428e849309f546d630191b488eb025c12780be88d711d42358588a3b71ad437551d98ece1d9432851d7a33e06b4243c17b004907ce34181f28903121c2b884808d6f10442a6867708751ad635b86b50bb9475624c85dd0d6a14028e9c5ab02d147462d5816aa39f22ac8e6c8e9111d472e2f485412393061c8e3c89111ba20028e2c5e5030e18348e1c7ff11d222aa8e0c49b0a0146fe79a81f71edd46f66fc81f71bfd158e2b485630f2d46ee30184450926146c27d51b9844a0a9414c51b78eba08941c7837ea36b111427f51b3888a180428f84faa3631d8c3d451af8c0214842f7861ea35b1d743c751ab8c0a1cec3b187ad23530a3c1bf51a7901223b43f851a58bfe05dc3aa819723471e5c40788b311e9468639e865082db1af42ee416382da15d40b1437b86d20284119437986f6176c1bc519f826e05e40d6519d8cd61a828cdc33307a9466636386cb0ca1465e36486cd0ca146560be81a6a3271bcc3779142a3230d2c0b4518f8bf216342f0860ea31b069c0bc8116a31716643055189812a02642ee4dc5807600bc6e251878386075a8c2c0450181) (q (ReplayFast.packedGroup 6 0xac215ac1c905690abe0e482ae8443071c110421d838e087210fc1c7043d088e0e38222883b103420e441f881a107a20dc40d08351086206842083ab070c0ea41db8386076a273c5fb09cd150e29685428a7f14b429f46118bf218423cbc5fd0f2d064e2ff81928f3317f43cc47958bfa1e523cec5fd0f3913ae2fd84ea89cb17ec27244e98bf613a20ecc1c303b1074e0e181d29093218c424489b9166226a43cc8b310f11efe46a87be8fa323543e8489d91ce22723dec8e70f79219e4738866902b239c40a487f919a21fa2b5c8dd0ad5226646e88da908b2374422487b91d221ea073c8e901cd21f6474887c908723a4421485591da2262426c8ed10991f1e42a87c691172154445486f90aa21ba3f3c8a70fcd1f4e45387d29097231442547b991ca1ee2429c8e510a51f8647287e08c6722ec319489d916e18ca2dfc8a50b7d226e45185be9133227c2df487b914216fa2b5c89b0ad521e644e856a8fd722642b5449190f212423e3c87b0921039e3f580e680131f1c00447bf8f7e00229eec73126a31d540bb9350a7b71a0c0fa460b8bf2182a0cac5ff03294f1e2cc860d8bf218329b1c01b058d4b962d185f325c91e6e2fe879aa69b17d49b152918c0a4a4293dc60724f54c5e3029316a637180498d48d38072234a415c1c7105547c633c91f0a407073c90148c385ea230a8d8c6052361470630191c083d7072c0f54433882210ca21cc41108711c4e29a871286f707341bd40f38a6e03ca312c6010c49188e30086228c431804310461f8c02187a2abc5310aad154629885508aab14c42aa449f882a127a21ac411086910de208843689f7180c27d445188261142119c1cd046513f630184fc89f3180c27c44ff8c0613fa280c6030a011eb630287ac8f4b18143d247a98c0a1ea2163c1cf058d06ae30381aa834b181c0d241a78c0e069a0d4c60703511e9e30287a68f5718143d553258b4e4f1a976c3bb26990ece1d993248e6b1cd4976525d839a49728ffc1cd23fd46be2d391aea33f181c8cf53d9827a0f140d6c60703594f5e2238588a7ab005c08e518b8b3217e40a692ff23154f4e24984daa7a31dd426c53638a621c8c9b152918e724a429c9c10127254f3e30184450b114f3616d82dd20194f2e1dd813d064d4f2629e8d16a78f18042f785210c41488e09a91d290d3488c4344881916622029e2c17103114f0e09a816890e721cc23052a98bf24aa23a4d3330e914f0609893188c1f17e430752dda5ba051a9dfc493277b17bc28e84d4a7770cfc089933ea77317fc0938194a76f17a407f92dea76b145c38253b3a5060f4a9d8c75b0eb219429d7c5c90bb61e3a43ac8dd10e94eb697f8146a7571b4c14a53a9916a4b7c403c863100d4e9e2f480ff028e4b6c96f533d8bfa1d5499e53a58e96235c475c8ed0bfa23ac3cb53158c024c5241fc8d5107d4e8e2f2875502ea0e8c94bd2970aba4e862ad91a2a73f1cec30286d3078e1eb29cec7572593181439d92c8a737165c3aa83a3252d4e5e3039396a7331d5c93753138b4a4c4a937c607079249ba9cbc3cb034d150629685408a9f181c2f885a90362188a214c54f25ca10a4368536d81fa4d869b683da8feb05349b087f4a72b03f42f493938e364a6299dc5ff26754e462b4874aa71f1ffc42c538d8bd24d6a9c5c43f08c94e2620c8460a70f012c08c5295820a4a523e1c009114e1f0a940c3bd250120462f281710bfe20429a0c2b707724d02989c72726254e163348650a707049c0a545538a6217d42a9538187420f529bfc12701fa052a938c60524e14df629680f50a854dee09a91d0a6f304d42c45377871a3e929bac58502c94dce46d936191ba4d82441c8ed11054b063ae838d2581053e01e80be828f053c2ae8146a5eb18040d892f4a6e316f42d88188a6df0b540c4536d82964dae97e885aa6d314b42c881050e3617a42a152e58a624b9293bc53124ed4d9e02480bea57717e498e92bb2335232e46688caa6cb17dc3c35281856e4a029b1c4290a9d4d8642d83da8ff714c42fa87270ff546561dd813d23294d7e0b78188a32b181c0e09194a63f164c98f53138a6217d4989535d8bee1e32458c8b11166217c1ed535b81fe0622943c5ff250d4a0619f9280a6b314c498951578dda1bcc8ab5357873a049c1ea928525414d5696d814aa6a71d549a8c3a3234717f48d152678b3e499a9a7d3330e8d4a9e2fe92a6a69b181c09e817d03594d2e0ba930aa69317d43c75347892617729a2c10b00494d0e38f8650a517165c8c7871b25154d0619f8322a4cf052c93387469f4304142f4871b25290c9636b8fa086470c8c2c38324a347468c0ca53258e764c9299fc1350b4a059a992c6050f624c92938c3bd24e14cf6398839f254d4cee0ca928507b14ce694183d6a66f03d40c453358bf24a3498e5333a39a2362998c333265f1c6c3a3530986864c22427c8e9109d4cb636f9328a6574ad446b489791da225c2b553298e6a1ce432845538b4a154a430c86310c14c9e4798889919a2222992c7570f4d4c8e39385f50f154c862c18482a63f03fc0a5531d8b2e1794307531b8f6a4c5298cc6070786465298bc7af262b17c431153138226154a988c59b261f1a6c3a552ada3b24ab2305c5950a2e182a986c41909614ab61dc837d06fe0b0c95652fb87124bea985c0fd0311) (ReplayFast.packedGroup 6 0x4d4c5b38389075226161a094d08e7f289c00389fb13ca1cfc0d98a0f0e6205c40939353285a28940458a228e7f0ecc51946338e823a2a003c007145d05ce07e833511c9001e51383b313f617a4296800715522aac2fc918f0e6222a445592b5239a4da454f833b01162a840ba93a30eaa2a3442a8795076204f424486d30dae2a9406f85010b060caa045c33b29b1001e0038a3080b30aa41094007944e27ec5bd83b30372463c45591cd26d2001ca808a22800f17a407f918f115647342a185410cc61c5c0b9873f0ffe22a42fc8a33000e049409489871449001e2f480ff231e22ac8e68541115a4bf43ff88a90bf214b40a4889708aa016401785e90a5a242c0368a250f9e05d43aa808b0fb2061c42a8007094a02ca0b9d18f115647349b4840d115a4bf43ff88a9256a17e407f85e9144e23940a3931f0ad20494094802f0d2e18cca808b63130a05ca319c40d256a17a45198633130f242c0454633930e05ce0c485bd02e61e543e18632a90f011c05f408b881a4ad42f4852d02ea1d540c388550f2a00d404584a5290d542606f829aaa0f027401248b980f20092248c8b90921521e36b86d5290d54163348788aa07124c06f8500aa030ec4a7fc33b24f118ce36a86328887110c23054fd81fe17a494654fba3864aa2a7cc0ff0bd24aa4a7bc8ab0ffe4f12946d28d255153d619a928aa9e710542ee54f187561012a77c5e10c1953b62c381aca9d71cc4a1654e982fa4b029c3c2b725820c4418780eb270d539e33a94e5808e07aaa71c7310e8d5386154820ca9bf084ca6ec07900fe009234fc69d0d3e1942a6dc6ad0ca153661d49278a9af18cc436841ca9ab04f419554d384620dfaa68c2a9080951be0bb946ea99f0ebc2024b7ba99e2a9c2cc8b7aa99f164c2c68aa88dc721bc40e46dd8dc61b7432854cda5ce4b8c3c38111299719cc21b54c9804a06960bd80d50349531e2288588a98b0414788544588fe51142424881910223d2a61c53f29834ccc3a154ad913221d42b5874b08ca048c19794aca97f0d2c0b5487990f22382a5ec56b11e152ee8c480bea973113406e91dca27f406c89f82d9220552de1cd832aa78716a49e154b5a386183aa59d2e10c1d52c604980bea95f1d8c3d654ad80ce05aaa55c13502d552a622284f8a94f46649d88786a44702041a29222a94b17cc97485510e2a105c98e54a38b7212d2a50c5730b0e0592a4fc049086952762c38166a937176426d54998092525e33b8438a92b10fc94a54058bc2163428884192809502ea058542a92710e433984daa92306b4a47c0d301b20092a46c75d071a1e3a9afc0df26be06b2a45c2c30e2552262b8858502d1521e3e38008a90b19ec8fe54838b0e05aa444c889115d5206098816aa8ff1a543a1547d8af21772a3dc4450a4d51e635686d0a8ef105c38a92e2a8eb1ebc9cc54738bae1e3a479c88911e61e6a447c4190bce223c2a0534fa69e150aa38c6d30f2951be1d193b8a8db012421b546b889e477a993c4e5264e1e52a34c587034d519e09e83c5034d519609e873b07920c9aa31c73d0d25518639d83c90f5951563989454a8bf005c08b545d87961d8c3d3545ba76217729bec71526f94fee2cc810127f5516619a814b28af15a43a354558dae1e52a29c33d0655514634a8482a89f010c01e84d8a89b105c26a544b89b6512626a804908714d9e26a809326cd511e1e28322a88b1a7c8fe5443808a02faa20c4950ca150fe9b4871b269d50f61e2832aa877125426a54398e6e0aec38954378b721e52a1ac5bd0f2d50ce117837ea8634624061542f8f5e4e72a16c3350e36040493351ab8b4246aaa15c7310f2950a60be81aca84f00fc04154258036045aa11c53d0e8550863608702a83f1d54a0ec7310f2d506e35a84f5093d506621f84e6a82f010c21a5415892a1772a09c093018d469609f91a4a7a34b9421193d08327049c0b88192a8231dcc2ee540f8bca183c0b888a923ee064aa06d2b70c1d502e8e688ab0c1d502620c85410962501e43f8892a7f7178438d93faa80b15048e688ab0c1921ce2f3841910e6150244dc89b11e9500e09b8024a80319dc21b53ff892613e29fec65b230d4fee30691cf0a854fe609b80f2a7ef205c8c353f58eae1ea29f9c7c30c65498e93182b2a7e30ae401253c78f5e4f1a9f7c7af24e14fb63368436a7d71a243d653e98dda13929c8c5a325cd4c7e97e88990b3e4e4498f53e78da60a6a9f2c58506554f8e04b80c6a63b4c743a153018d2a084a961c89925864c0420b87150aad4f8635c8232a7bf013c33d81eaa78f1cec9cdc7570f4d4db69448612a63b159423053018d361d32963c8a90c254b0e43a88990d3611842b2874aa5371d5c3d252958916139293fc5e5278d49e615b8322a4b74b8c9738115086d480697191d7809a10da8eac4b90bb9472e3de87cea38b00fc0218550a35717b430f51a5827200928c6c3b9258510a6298842891db0cc49b648e98bd24a52473c13d24f123962fc9300901317e440448dd8bfe49fa46dc5e9258d1eee16787ba91ab181c8eb48cd8a5a472a462c5f9238922ee303918c916f05dc9cd48b38bc24a6a453c60323a922961dc91aa91470e8c8d241d78cce075a450c5f92639227e0e2925a90c7070c90041978bfe065a0f6c1c503d9184e2fc86128567072415942b18392))) (q (ReplayFast.packedGroup 6 0x2fe2b1dc2350d821a9c1449632843f1a9c10f5639ac5e58e46ac421f843e204ab1cc2350592180c30286892c621bac14486a32c6633e465f8c190cc2016c0ea9637902658d641181ecac67308c04681f10442335c4168661102e0752b17c1dd2c5d58c634486030c0a1ab4375562f872e3282b16c68503e958ae04980e0ac530cf410653db80b64f6ab13c1710bca061ab12c7311145588e2cb8612a9df1634a7756218c02181c0de561f80ba0382b0ec08d2a27544c151561b8066074ab0cd2550441585e2d48622ac2b0b5c8115613861e15341865611806a107490380b0ac1f08dcb06c02d230d582e0199186ac1311cc9075513aa260882b03c06d2c0b21bc3ea560381120882b00c43f0a16139aaffc0df25d9563e01e958eabfb0b5c1668fe8abf757ec16b82cd200957ee80882d121c92ece28a8bb2976b14242868bb49767143c28b8bb2abf33b1c7a082d71f29446678c902d05ae4462a2dc5f728b557de23b866d008610e2afac5950a161832af9c0eb01360092af8c5e52bdf4af430754d98b2a145ca6c55ed9c923fb412490b8abd7010c3368477086d57a6359867504ae1b42af3cfcb1eea1bec7e255e584aa011c06355e38d36258a995c7312655578646588aeabbf17d42fb91fcabbb004400e80beabb719cc33b8788abb342f481282431cf5575e33c83010e5542de80e8e73048642daaeac5f70d961e32adfd5bf2049574e80d823d1ce156deae995b71c6e08fc70d55b7848256daae9ce75203e08f484055d1835a06e2ae7c00d00360462ae6c00b002e0462ae5c34729a157260f28725061d272634d89c8ab8f132c29349c393a6145c28a89c293a7272428689d2ab8b0d3c84355c3835e069aae0c51d0c3d56fe73d823d210d56f60da931aab7727fcadcc0ad14910b9638d82e4ab6f09247ef4e61a21a54bc73055b5a312510aad9d0a5215e0b3c16682cb21c23bbca9e8ff6a3e717d439191f325c521260ba88e885cb4da4082889510920b92ad8cfe5206208ec7fa55af9c4240c41238ff4ab5b0b4c79255ab9fee388c1239032ab530b2c7a050c5a0ee0b2c7f3508da3fe1ae41bd85dc9d0342348628237047608e481491612a5e3a02a93d5270e95569e1548408ab4b08fc76054fba9f64d2aad1d5a32b4a08fc11e8e58ab4b40141208e16ab47419c7ed82491c6555662cc9558900b1c541708805108d3bde77b95a3214208dc80255a3847608fc7f450e78036047a77bd06720a209147ed4ef1a31255c405f4ecd9de23bdc80482db1d993bde16c82d71ded3bc68738ef105ba3fe2ad0d5a11c2e08dc72255a1847a08e47f4559f9c6641441218fda8e931c6c3a4559d808a047aacdc01100264ca20c6c5eb015a0632accd549230d063e2f685a10c4506160c285b3031d565e2cb860eab2b178c30655938bc6145430655918092563e04980c0ab1b012c2ab558b8096013c2a8536d8c821a82987c5970a2e4db4987421f9052087aac4c59f0295561e2dc84e4ab0b2264988488189161b5c25a88810f29560e2d085ed2af74b8cabd92e6ab03465c3c6557f82fa06e2abed2e725c603b4abdc04d022d3cce2e385c906fd381e7038f332a5e3eaa995c74726561e52abcd19f2af206b446a85d9089a13eaabcc585027613ec24dc49b004955de27f84fd0b0a55d62ec81aca4ef168c93b55738c7e1a82ab8c04500921542ab7c669041d121eab081ab035204ec24347aba6521eaaa97c0472a5d4bc6978932d8f4e4cb43d4556d8b32183aab5c5d709a955a60be81a8aacf15d42c28482aacb09147f0552d87ca54b27becf7d1d760b44798556387e243c2ab0c179026e069aa05c5e12815557e371841ca7f305e49fc555d824e5432aadc22504f1556607e85e526ab4d549a5555789de149aa8bc03d018150fe24584e8a8131644a1f4fa18b223e82a01c22506f14fa636b879aa5e704eca0147b38a26122c9f49408876f1ecc1db86230ae615d4979487990f21d2aa34d51705c10ede2e485c7076e51a41db87a68e9316443a48542aaab1a6c7e4551f870e547aaa9c8990e95554632386d0aa9f127c2ee554daa7e394411e905ea2f345e487b82d32059552640b87daaa8f551caa5954920a9552e11b82431c6d552611e8e48aa8f3fb4aa0d5411fbd551611b82452101550e11f90b8aa8308e470d553f846e090c72053d580164f52a9ec04b2a7719e40f5468d8b2e1a3296cc12725b24ee2564c5b10c1d1a362c8859f159111b623c846d0b111a2e346868b0b1154e627d829109f154de33c872aaa6b1b9c27e54078bce12d4a038542aa0b19aca825533838e08dc0eb5531a2a643c41699024aa4354847d154d9a9b21832a97c67504de07aaa96c3e71f4954ae38d85e7269d54a620c8540aa4f4a2430655258b3e226497e874b0ad2052aa91c08d043954867be82d31e61547e1d5951d844a0dfaa8dc2ab04f954661168650aa2f212447155158b4e188aa89d213106954462f2950f8b2e52d29e2c5e5278953de2f294f711414dee040834526f5543607e88e4aa1705d40c554f1871253c29a9c731024e05c49a954d991d622a28e7c1751f412dee8e7936882431ffc94f411b8242003c08d4aa581fe2392550c0df23752a3644484ea930f17a4a7b918e8e7f032c9f3400793f6289c00381b30e7e2ca41d98b7d0f6a2a9c09381710e62) (q (ReplayFast.packedGroup 6 0x453416c901eac7b15cc19448818a1222029dec411082a4ef2b1cc5a10bda4b8a8b6d16d21961bc48b74ed59d9a3bfc1658ed4ac671a6c4a455d3aba641f2b17c7830bb9533e15394ceac3f05dcae3c3a32a371e5c9bcc56903294a5e1b885dca4ff498c839824520a5498e11b823f2155470e3ae878c9b33181429984131b2b1cec9bc4d8d8eba17726c3ce471cce08ec71a48db82ea236a6c0d27f23864d2a6bbc2510da135b675b82d31d6135ae4e889cb0832276a6aec3372b1135660ee830e9aa31cc4a7a47b3887e17ac2ce841901fe1504439888d11061eca6a5c5ed0aa134561dc832a86ab153421c435386aa16f41a948db8b26236a67ac5a9262d334619d840299431a54b144c8582e24a5a63ac6030c0228c4516850b1451314e62983af178d30466868c1119d5319e1d5925c88770124339843a989331246ae853d1a95314e6298d4683e707140f94c5f839a08cc3248024982308dc6504bf1837e32325e9cd551a1a09146504053879a014c5e3cc251ac10f96612878c80a70f3419e85810afe014c67a8c2280a7014c1e682c90b8215bc5f882ed05e20bbc97383e5186e317462f803718ce0764409882303da015c02d8bc717a63042633c6530cce19943308d6d1b1a012421d4bf1867a2fc2629c33d0afe1604a5b4c238c021604303856f037a059a458c8b1231d2f9662e8c7d048a319a029ccd100a60cf46298c1117ca31d46118c7098eb31b463383cf047231d41458c6280a7314c0298cd118222f9463a828b0522318c6428c5f0d521a14b018bdf97be20b267cc169060a082a668c3cd2c41014e1e6962100a633441c68c7099a318143038cd1165a0e745b54cd187420e7c59142b58e120ad2664cbf91942090c6864c5399a233241e68c5299a333446b0857f0b0233e2687c7d1105933e619482ef05920bb41788c0b18b2366465d8cdf006219940ec805b2c6d33d6177832899e3206c3e9806899af1f4c40d4cd385de0c9a1f3c24307cd33461e68c2499930f3430286010f6e3232611cc23191a1df463e824104fe318a5b6c4af16d932fe2e785cd2a3932960ab81ba989f08a413a4c338f6e1e2a615ca21073a2942611c57f0b020cb4173832a983320b4342805b0f8207d2315c62b0565300e38480e505650f9e38480e50cca0f9a5e2c6a704410f9e93181da87cb180430381ba844f01540344053872e014c0538c23054e089c0ee8272844f089c6118397178a351c1f283e719192f161138c23054e0e5c029823505922f146018c971a1e3064b0d4c03879a0b246018c2b1865300e6018ca498570f34145828d07da30aa619c40318ba0a2c146961b1822317c6608c84978b089c5e24c2b9b2a30cc66f922717f9089e1cd822718460a9c0ee83471856180c303961f041530ae029839718460a9c1a381dd014e546c10696310535308e1cb8c2b054a308c19e8c4e984707741cb8053014e08d41648273197e0a341458d591942308c664961b1983494c5fe4cbf872e351a627cc4f1a1930ae0ee8053046a0b2415296211855314e3008607069606ea615cc5d18ce300eb0d8815106a0a8a600c7dd015d2f161cb824b04ae2f1468686f11aa92fc62bf858106512fb641b8bdf8f821fba5edc0572c59014e1cb805283e302341104053ac5e077411a82c917e20a7c02981f1005a074c409882317b62fb413e8c032c622f7c6004bed83ba58bc5f8805303e20b2411a802d03a6204c4118815106a2f6c12e8bec984f015c0fa4c258c0a18043db4bed8c0a180415183cd184e1edc6ca4bdb80ce0a7c13a8d592c62083a0f8c05317e20a7cb1781dd05922f6c13a8273046a07c46ac4bd38c06181c61241f183e258c46a841f197a6180c3038bed03e23096049961e97db180c30095c683e31bfc6788c2503e233425edc0532c5e08d41648bdb04ba300cb188c010cb60754409882317bf2fb434181f500b60a3c5ef4bdb80a62f6c5f84c278c06181435c86eb051e19fc3448c270df630acb1d8cd6984f334cb1d8c2697b7180c3028d551ab21bec35c86eb0d1235425ebc81310461fba5e2cd59051a351a029d62f17e22fe45e2825d00a61bc45eb86030c021bc437a8bdb0a5211ec6c04c4f879e34da029c25d00a62f6e37b86f11aed014e1648235005a074c40d87d3012e09745ed8453005a180c303806d0de2014c02a80e118552f6e30186010a512f16b178bf117f20a7c0ee823504ea2f14409882310522f6a60dc6a904412f6e11a8ceb0d5232fa5e2c2c903a60754332865b0cce194c013802d006e352c2688437178a1adc6c395eb17b52f165e28477189d3066409882305160a3460d8cc11a2a2ff602d962c97e358bc1648bf11a1a093c5fe881310460a045f68bdf180f016c0f64bf19a1a58bc1648bf118312ff60e1823503ae074c0ea802d006e196c33286612c7e314c1348bfd17822f8c67c8c0697e308d45f88cf510260754330963c98a72f5c6298d8d1ad633e62a695f699eb1aa44118829197f0884002962d19912fc611a86030c022fc41348cf90cc21a940ea881d0f921b1425086ef0a4e33c260cd62f046a0b24b1c8d592c6633d432d81d51026208c1448c1927b632fab1dc05b03e958ce11a963b019607c4b19826917d958ceb1986a719ad58eeb1d9641051230aab20c26905122f7ab1fcd8104d23002b1ecd5504d2) (ReplayFast.packedGroup 6 0x5c44745751873a466ab6dc3bd2db5478e1d091e29127179c20c869b11255d3e471886107a911260998448a3c71cc4475855d23c54f5e39e93d6ae9b180c22285350e6e1622a18c23528615d2e8e28168ae931ceca57c3bd295d5d1e8b284338ce610ca449c59b11255d1609a834502d14a0eb2592832cad5d0e39287210ca15d061998177073a5d042ae9286ae830e740bb833323364a1cb9a885aa9871644a61573f8e2a156ab78c73102ee0e8c3aa96f1283a23bc478884f11321d0c1678356ae7b1f043ed573b86664cf29c4c513271154a62d3851f0c3d4c769079529086d224e29f8893239a21dc46c931ca3c7478c3a3573986fe5cde35e849eae6b2264a2b52598b424962b99c5a7088a147c23f52438826490ab98c33d0645115e22b856aaa5319cc13a48738bce1a6ca948873239a159446c9310ae5f0cf4b475217867a485ab96c5a12ae248dab95c1dd054a58a413a82290d3d51de3ec87ce8e9b226443a874d28ee1182b94c73b078e1eb2a1ac3370b3e1cc41d0943489ff111427f5727854a289ab57c2a52d5d5a1e15296868abf157c43d5725854a5abcaf59686ae471cec3d25721948a4f7452e44b1882e12c2b8fc04d29954a6e39d929aae3b08dc812571b97024f745c757198cd21a82b8bc48b297d5c560f9805724e55c4e3c79439232d5c46392872125955c3e39192e6ae1b1c8c366878eae1758d43e6570990da107a464d52511915c1e19b9356ae0b403487182d11df55ad60e596b49e373bb478f86fb1e355c0e31e86450d415c0631d86430d415bfe34586a0adfb1a84106534f8b224d3ab7dc13506555be619583230e6e0b1ab09c1cb2c255bde0279484adeb1cc4a9556f3891652fc47756f18e621d541d193a4a86b1d1c46b91f7256a50d49dc435d838e07241ae56ef80965b12b76c0f52dd7077418b56e98cd20852b73c0ed058d5b9639e8737232d48de2d092592802352a224c449246d554631c9550adc747fc2ee56e18d6608ca25bc1cb039a09ca259c4b30b5e12da9f6c47127d9102e154840aadbf0d04b6ec2a908055b6e37494aeadb30a9cb5856d78ae615d4193563d8aea58f2b6ac44900f2120a933c12724cd5b4e09383350e62499ab68cf8f1d8205146dd56cf86460cac09c82c6ad9b15bc2ee56cb81960a4ab64c6710ce6155a5dcc5910b362ee2b63c449090956562839594ad8b19d40f5422b84560dfab61c7570f1932866508742ad830ebc89756bf8e624d42a95c3352a555af61128294ad770d0419151c1813a0a6a27fd1c109fe037606e8024ad7319eca7256b7846e3d02b5ac1cd04e9137e2b984dead670e8ca0f56b1875e100ab57c1dd2c515ab62cb860f115a226497e9458a8f7120ca3d8480ad571ba43d685d709fa1404222852aad53177435a86e9093d4cee19a933aad4f072c18656a58e36150a02cc34100b14c0603f81e3041505362cf814d0e96019c98056a38f1e10a62d18428a9bf07341548231045e1a7ca6f56a18bc655b297fd2ff2ad95a7e2b985751a295a768e28164a6a3049c9a8533baa5615a499d52a38b4e147c95151279f2e187489351e5874223ac2ae91e4a207440c7c352a587424a94b4bd1f7256a5a5ab4dc3a1250e16f49535117a22e3e3ab4cd6931f3d528e2d894a2a7270b1c19652a5866e4a9299dc5e72725477e39e844b23bd23ae39883a107b24cec42b85bd11d522e62d3851f088a11f4242804311715a5e1d0941d0b7a4ee29d9d3b32c955a567b590b5a17a187485a5693a29e187489d5117a242187488b5691a3ee4ad40cb85bd28395a3e1dc9278a207440c30e910aad1b0a940ee968708f658a2b45c7af27355a266898d7f0dea3622b43c33d03ba082ab42d12b21020d3c8765683a0e61d0484a5681846618dc0f5567f882614cc2c447038d861c0ab3ec1ff08e20142b3dd113224212bc735567984fe0caab3bc2bd01e556c6ad89677048a08dc84a5677a1b608fc82f56759ca214f46f55059a0b2091c11c908ea0b3431c120905881e704bc079549d8ae65272b39c13300c959c66f98de7048a37aab37c5790a6a0b1c194566d826a58f40b550b3a16642ec29e8ee8a6eb15c49ba566b88920192b34c3a1073e2cba997c591265d599e28a850914e552fe29685e710f501ce4b4896b004901c6038800100e51d1609a94be8ab71d142ad874c911f144c34d888eaccb235c95a964aacc70f1cb30c73b026a597e1a2832aa383035c8e0565d877e55a2b2dc7310eaa1b5c99356598eae1e9c996857323e5595e15083d2acab169c28f8620aa57167c080952aaca704f41e281aaaca315c4310564f8dae1424381564d8dd60a52b0ac4172c7156eeadd8a24911f163c44748738b1e21ca6bbc6b31aed552e11c9602976b143c5da554385b65852aa0c2372a8514beaa5954081cf14bc07347c7881e1f1a1aac67706a957062f795c0ab8704c4ae155e5812e57929cbc13d272d53a61dd94e883af070c0eb530782624c1a6a5c5a11a9556f62d495bc876f06cc1db553d861654f29a6c5a32699592e3aa839f283959263ae838d2645591e15f8734930f04144c3561f86ae2144427880f11de587ab22d2d3032d126e27f84fd089a126a383c60b0a2e22bc4658706a60f06bc98352378a6248daa0dc5dd013e506ab21c17d0c0e1d742fb85dcac831ed40c7563fa20e)))) (q (q (ReplayFast.packedGroup 6 0x624629b8531023d50463c29410b11f193400982c7023e527419354d98bca5362b4ec5a502225a72c46c055311700a403658898cb207ccc43c41d310b219c4105851a6d2041444a8807030957b6af69850b107506ca7651c1a38208cac40c59d0ace050c23253598b4a4d62b98c5a32e6161fe35d8232b0fb43bc81182cb22114adeb1192b72c9513a644192b509d161ee2cf83370e8d5ede07a97b6880f0ec419d8406b0f30bb4129836330d60b1c00d96809d9f3b3c16a9012abdb61e4af682431ce961e612482451c91614680f98512bd961de79f8eb10a7a3cd2c3ac7570be21ebc3c55873854e0e1c20158718bea1d5c3c34f259e4a449416b9034b0df03ac08b543781024a8a275c73b0f5913a627584e90aca50dac36c131036206aac35c00f001a0d8c12982330c8e0b1ac34c0290caa12bcc33c45d083961967ca8f6907ee3e1ac31c1051be1618607f92d8b0bf049c0b9585d835e04d41a191d100fa239ac2dc5e50c1d616607f88dcb0af01e4b35585586624d5a079c17f01e5606e2c6981aa9171cdca454bb98b2e2ee2a56c59b295946362fd918ca94b166ca5252c38b364b0a778c5311de151662cf9458a99b17d4a6655b3859256ca3d9c5090f65614e24a86bea8e310f42b294710a01571e0bb92b523ee1d54ae3584187421b5c9bc46118c22463cc205379a3ee4ad43cc879b0b7a4de2c28c2471c35613ea9e96ef0f1d61361af832aaef754ecbbd81eab097105420884dcaadb46ec1449814974b145c5d245b3a5c2203cab685b327715a962cb96a4b093216cbb944b18d8212c2b89c7572e525c443729712b0330d2cc0c58478aea0cb2c22c3452215610e0659600b083143c538583faf9e1c8432887252f9d53ce29994f2b07b1cb4195583b82aa084ac1cc67b244610e2c1bc8172c1560d628b8a52b0671a6c3805831b04a0092c17c4dd09b2124c294582d9fce40cc1208e22b0574534842823b217560a609a9827868a0ca2c12c0752e8934561a28d14b04714d439540f3858203cab53c1cf2d4d60869898a5889fb124c27e581f8d9e1e3ab52c5e12d4951ce26c84db0a9a51cac0ec1271ab9606e2f0853eaed7124cbb58500b03302048e94ca199420c8a9a3c603268d605e217855099431c5417a8ca0aef3165c34d97d70a2e22b4bbc92c281bb035c06e5607ac0e1072a10c4930a36605426d86d328416056249851b2951604e1e0932c930b0ebc4c257f9884a1352999c71b26d24ccc2ad5627aff223baa5ac5e5296a589aa60c7572e51150ea608542974b143c5d2578986965e22c08c71b1125603e225858896f72dec8c748f38dae23cc94a54838ae6520aa19d23128660092c06c12f02120592c05c74b0e860b6c0c4580987720cb2c03c0a703094e560938335272960160088021022d5bae1cb96eaa70f0e349c358038e2a538ac00c7ff26955ffe97385570b46483abfec0cb05355fee2f081010e365ab2bfcc84f06b15fde33991fcafeb18e416357f3847e3d6abf8c02d0cc20762be2d2a72f8a0f52bf7c0ed2fdb012c08f57eb8832273abf4c06708c95f9e3448294afcb208c0fa5291a5225c648ce8786afc70f04bf0c38f28050d560268354a373032c36991b8afbf0a841eb57dd8a2e166c2fa92c2afb709247b957d9867a3e1abebc5170c255f5633d8438a437486c0f657d3a6ae2c0a9dac69b27695a5e07a92deaaa71544a0092e6a74b4e941ea54b3a966217a9d2d2872aa6216a93ac731274920361ce83a11605115e19b81270b3617fc39896970742468c46b87f1277216dc3a5927508ae2032be8c3a115920f52be7d4392f9b46643c75677821259da564c59715915f2e2d581112e614cde99b92e69593215c42f92b525c22b22be4c73125155f1e0e7832ca49317d4298875d0ef20d9492492e2af8b2164be1c7ff26e15f061449728af7f4af43094ac5a67a2b12bdec171250d5eee393925887170adc1c557b987825a2e98b85732d155ede38a9258af6b040c9f957b38e3e522abd8c7b71f495ebe1e78f6aaf5b5cec54557ab85761a7abd4caf702022c72bd3c38f1f495e960e781cd06f14dde3db9376af471c7cbb753498e4e4d22bd0c6730ce24b8abcfc0f527895e760228118af374b6c9c157998a1a4e2abcbc8f111321d0abcac6b306f55e4e3608d870482091c8295791867a5db2439c51310e55e3e02e8024af1b0f5c9c7818aa4fb49f496f578b87424ce699c964a95932b24a0e567782fe59daa49d49309ad5e2603d810f02c5527e262949eaf0f4e3cbc2c5eb015a062abc1c2ad06ad57c61ce95f0af0305dcb0f5735ae6a0f52bbfc8990e2a515abbec7292ef710b42ab577981ea5492947c33f251d5dde9c588771005584e0e79612aeeb0ef4a4a438b87720e2abb9c2a107b50e2e1c59402aee355c4060573188564714ab8958b00a14b4e9698194a92b0adcb9845058a0a5252bb7d2cb2e515db639d83c706555dae2bb85dc90f3166c34d843f0a5a21e2bb4c33725b15d9e07a94f6aca317bc28e965127fd5d968f09310aec7147431057618b521882bafc42d2c715d7624a82310d7d5d6e38d855aacc30ef4b3057598e760cb2a2bc55d28ad5cd6b9a9286aeaf1ba4b945755908a2002aa9c5692aa55cd642d855d2e691d3634d859b11321d342b293109127144c4495753868a059a474c5910e36) (q (ReplayFast.packedGroup 6 0x442656483d69fbf3f7c871d19322721bb489d4fdfa27a451437c914a94f329e4aa2954120a929e67f6901f04763f7a53bc0bf14d703142fb918894c71cc4bcb96b2949b293477d4a5994b20b3c16c8ffa94b3403416990e2949b4f348844a3f81da0ea4163422b804a48c41154a2f805a309c9299186943b1984124960a94131cc4944492f925e27cc53c8a6324e127ce497861114b20e249bf8a63125e184452c85f10bee282453b8a6b0b2e28fc4f99307143a05c4c2d88ab06861ffca7882ab2f0a28ba51fca09149a28fc531861114b2050419a80fd023664029bfc731149a28fc531892f0c2229649bf8a770b2e4bec38a976313e60cd43a398ff11c15d8e3088a5914c624bc97d8a4d0eba1e34338872b0e1a1c2c1d48343026a0c9a9bfc61114b224bc1d48a4d147e298cc5489f3066a167c398875d25f61e3438a86710e8e1cac470870d0ff20df40be8a0926fe28721c2c3850756572aa6cc34130e550762f7976294e30ffc7b54a638c2229641a08a4d147e298c4f983351412046c07e8eb914c627cc5268a3f141203f408d83350c2229641fc8efa94c7184452c8a4d147e1ed43d88a7714f21cc43088a59125e4c1c50e8a631412165c0b885e50c1e22ac45687ff1132602a531c61114b21a5434d8a6301020162526c61114b2022c49749318b3e49d2497c92f14ee29343088a59126206cc0da8a1d321627ca498c92f14ee184452c87b531fa0e4c7d2492f8c222964c84861114b263f419d8a4d0eaa24c449783af283a0e8c50e8a092b8627cc95488a9256a5364a1586d30dae542453854d98c220aa452c541d949a1d54398941d11ea63fc4f998e90c222964498892f30ba2824a6c8a62b1ff4b84c7f55c3826a0ebc0d795c3035657cc2b9832ab2071d540bb83a32c3d63a6c748a1cb1ff4aa450458fdb1fa2874526990331fe63a453c58ffb20e63fac85c12727ba64261d98a78b207640c4f99907824e641c9ee8a78b20f18441d98a58b20b0d04892590394ee1844ade8a58b1fb184452c8931125e04f41d898fd14ee640c1a198f0b207282451f861114b227cc08d833501fa1ed4c80c3411e0163f65268a3f141205d42f298fd13e64a3607e928cb1fb184452c98fb876204f41a181af2ac25be2c74d3a3141136060be98fa8c23640445492b507b229dc6c08a790c22592c5268a09257663a26c0d8ff1b022934c829901116a21841ec8a77079a050450481c12ee64abc5178a1d024e05cc1c58a3e9b031d5cc829903073613acc7e83d914ee0e7450e86e9027a29c428796632eda27cc19e8a3f1b022822c82c33731fd640e95e99008c2363f41ec8a77073e18445265901b1fa0f64acb8a76b1fb0f6453b85e5141152cea5983d6b1ef0cf4a6ac3c70e7653521ecc3d931ee2874c7e8a792b8e215c1ce83d7053e1d540bb961f055a24c4497941d2e0e5cec47789f3147e213cc148359042e6404bef8a2eb2030e5c0ee96e504e963f6c7e98ffacc627cac7ec3d931ee5c1c50e43d987b229328dcd663036d0f661ec93ef14f10f66c7b8a1d074246e453198fd32021a54c7f83d911d6215c093984113e650dc5385901b1fa4794c7fc29f054228bc11283a107725cbc14a8a3f0da6466c9bc8856a37363dc50e869b0e620e841dc98fd2622479446b82a126f25a448dc8a2eb1fb0cccc745415a82a1942c7dc3bf236d63e628e84fcb1ef04f4498892f31ee16a40d892f5149a4c5c53c87312c9623c444c98f9065e0f14c7858f9a6224dec53158f1836216a4c78986cb1ef27cc19b98f7149a4cf4a3a8a78b1ef0eec0be8a0913e60cdc9f794e914f228fc07e95ff236e29c451798f58dae5dcc42b8859256a1ffc9b8942ab1e71874b2958f1abe6069a308c3a1143a4bb4aff80cb14e21844c77c6d70a1e63b627488a8a81b165ca06964ab1d70efc1be58e9ae5e28fac73c731066e4a9ac72d14f204a08fc84357bf86621664bdf54eda9da1eb2c71c337267963863ae838f0f194d5607e833126a9637e3e1882ea5a30e849bc92d0b1bb025ca4358dba38a554ac6cc0bb017a0092c6bc13d31ab07040d354d7881a535ac69cf972f5e3e1ac68c3ab046548b6916889ead935b242ab92e709a2168ca36449d893a1afc2ed80a483e31a9c0f858cf8952116c20e57098cc200dcb8498c8b19b08d436858cb85a20b5479f5709903614f4b8458c985ba218a660ccc103b1631e7e78f790de23f4ac62c53d1f7d630e11f8862a1df43bc768902305aa3fea877d0ef1de60b4c78750ef85ba0b448774f15806e00ec78a58c18e161c3c18a58bf807a11d2c5ec0e5020d62ee38482b2b173199416e803703b1335e0178cd700d962de06787e7105d62d632d81d8b16707d40028220b1633ebc1ee8f78a2b345647d6861d22c562be1e586e901be55dac56c5ab2486009403b847eb157037c0e09652b15306d4b0b5247847e491a3c8c0e50a7a1c2408387910e39629ec5382d705a243a2c53cf0105963be2c52cec705a23e12c51d0251e220b4487858a19bbe117489b589f8d861072c4ec4990a01626e37a86fb230123ce28488f2b13303ac0c15873875661cac4bc6d709d1335e66b81d6aa4f165ca93540f8b2e503ac4ac8230f96309c31782b2ac0b196422e80712c0a1072c49cbdf04394a262cb869b0c164a243a155f382d6059c02e803f2be5) (ReplayFast.packedGroup 6 0x80c122823f1eaa19dc6d886c12fe60744cad83671bfa00dc75983092fe137f61b382c9047e19dc6d882491bfa1984360823503b2204c41194bb32d23d0c341803d017e024cb1d8e96a97708fc1228f550cee081c6d84c638ee21e0ca5d436783a2656c360823f049237f433b8db132d60d9c01e8c6332da5fcc11a80c5017e569426791890eda3d92ad2c23f049237f411a86771b62031401e80bf092e1b042fb84d486cf569401e8c6332da5fcc0e8823532ea65bc06280bf09421314264801b2312659c46987bb1eae0d9cca55975807a318ccb697f3046a031405f84c90ee24622cb5c23f049237f433b8db1007a318c360996d2fe608d406280bf0036047c08b85f30b4a4624cb584c50ee24b8acb5c23f049237f433b8db1007a08d41228f550d8202fc06285f3092e13542a697f1b2de081ccba4677847e09246fe823500ce65ac33b99771d66011405f801b023e045c2d294aa8cef0744360867732ce08fc1248dfd2fe608d416497f11026206c411886d32f265fc759804529623a5c02a81ed1e8565fe16488d31ec60bc47ab80e532fb62547a15979846a65c2cb5c245047e3d5410286c132d21b040e8867732ce117411f802d0d8662247a146778d825fcc122823f0cee3d54cbc95a5028a3d641f7996b32de0b74c5c88130f9665f41738c031ead65f6c5c88130f960b7411f82491bfa012463186c132da5fcc11a8399069a1d7415a8f5706ca3d943bf9256856b039415a59798d825fcccb68245047e09246fe8677009200b47aa8c630cc265fc0ec881310322344cbc8f63061265f2cbcc7cb028265e41778f57330214e408c80e331756606384871cb2f3050408b80e301da62ec7ab4677847e09246fe8049005a09147aa86610d8208d433b8eb332f265febf9804918c665b411a82c932fa65bc16c82d31eb23d5c1f780ed0732047c2fa875d0a8e1e1c8c49249018d65f602486b70a9a133c25f811f01d61dc42ee4677847e09246fe82451eaa318c33086c132da5fcc11a997d05920b4416e99771eae3d8c1f786770ee201241cc95df06ca495acbec049005a08d4cbcc1d910361f4ccbc8068b2ef0744cbb995ab2f701bccbcc05529623a5acbbc23f006e0b5c0a297f110361f4c7a1805700d165d63a09968b2e31284062596b8ef23d92cb3d96b1e69656e797823f1eb161a679887791e815b4611a953d0cf254eca728027009e0104cb8994732ce07ec0fb986932b63f0cb688f4d0d06015c03787cd1046309ac34c2411d663d747af8f591e861174c34814500ae65ce43787d500dd65c66f299451c1a38246cd81fb03ee197c7058dfb1c06117402b814500de1f3cc4fc867313d5216a428e04b2df3d8c11f8fccb2db318411f8c7ab2d73ed411f8f5cab4b569475959699ebe08fc7e157f3afe63e7acb3cdbb048236c2cb2c0432995658e1b2926cb2c33d6c11e8f30b2bf208c0f9595d93de02b44f0595b9f8611747da594f8e823d62a42cf9f04823d6a9c8c235329e65449c8995932ba19d4a42883b009e656c11c8eb31eba1e047b1853d125e1e14ac6595bb2a24e44cac994f32b61e04707595bb2a24e44cae9959290a013cca7871532b56576cae8dfd046e37e2caec24304723ca2cacce0504723d6aa42c235329e19d4b629951329220eccac995b241e1feca42595b8cea08d441d8e0f1c12379429e892f0f0a155acacd3910472653c3be8f64b2af1d047af5391b2a2653c7aa8f6b0f0a4e42caac7411ed14e466ff823d1e563dac3c082350cea20ec75a995532ae47f49c8920eb2af3ddc75a8f6f0aae654acaacf772b1a013c7b799538a7a24baca8c2350189653e11a9947018a6512ca6c36705da652e38882c6b2930c1ca9d5947b28e091c1208f54b28f3d8411c8f72b28b37fc706823b1bf9650e1c79127a24e44babc4d48f11a95326098978906964eb40b581670a4a01d408494c8b2830cc4a865379868a63c268ac1351a294a861d093788ac723bc40587550ac64a82c9fc667083e1b8e37181d6b00f03d4c03558d809e5632c9ed3970bb65182c9dc1c1037a04c4a1459398bd203fc1ce88dcb1db63b4a7759378bc25032c9ac6f10df63612c99c17125a60f5c2b4885710b24ad43ff93710f2d50e63ac9438b26317dc36798e0b25f03fc2a0592d87422042c95c5e525bd64a602a81290291649e19b94571ab94dae1ed936b028d501e2dd9406aaef037c3699576b24b0d1cb6e5923802a0302c90c5e901fe061ac8fc1b3263564762fa85dc8f7f1efc3f280ceb23704c41df9428b233091c7c7591780f605a2c8ac04102c5644e3678278a50b22ac45043d187a24a1496b591182024b62475c127066e23aac87c3eb210d64362629590b1e304c4c78590b839e0c8ac33c65930cd64260be876307860dfac59c6850d5262ca44fc823105247e4316889eb20f1cc43cd59018be6108c26a58ff8796037c3d685d70bb614042c281aca75b0d2c8e8c08123a1183e9d6860eb1fb1c6c19a934eb1d347fc35980c904651d6e1c987270bea1ed48d596390f121e2c33984c30eb61b4295ed2bd255161ce29392e50a51602e07a9258af2f02540605763859643e250ec6a7143a0224b0c56a9a4220882aa2c1cf039a0e0aaa0c535058d4f3690380b69b2b18146ca537f8d4e5864c61514584823f623cfc6050f3e5aa289ec731265d))) (q (ReplayFast.packedGroup 6 0x1622557c01f0046060ca794749820a1d22468c5f110d654523a4c5e90e9121ae0d98a0e8fdb06cc95746778bd26162317c17125b1133e3ff93b686cf016c8fc80cd0fce20920e3c4c527d9041e336946c80d70d9c33b8241020e37e40358f3500923cc462e8c5b046a031405f84cf1ebd041e0e3806b0cee090411d82350c5e041c7b78e091f12011cca48fb703f61d047d941078c5e071c33b823b046a19ec027883b03d6652416482ed10d63da47bb8eb51ece03943a08f71040236cc7a281450056569402b87cd0fda01bc08384530a725f52435c04f046a652412081fb10d6234410c8e031c161d0470748d19f763e2c3a08fbe90d708d40fd867b03f2013c0f582ed059220ec37c8ebf1efe36e47c68f4b028a00acad280570f231f34034462f80d619dc11d86c1046a52147cc8f6b03f63e7410c86f91f35106e0a2802b00dd071e0358677048208ec1b38235038e3cc40fb8f6a838f071c8de82f929ca19ec8df41c7838e37e479a86f91e6e086626280c4838f08640e342af8092495a10cc2f903ee3dbcb5c8dfe80d719dc120823b06ce08d46d8841b00d6071c17c81f71bfe52ec7b841c79e56081479c406b9b52019c6d8867706ce1e44cad806b02c63c9c10c8eb1028a09046fc802f0cbe105c2068057038e3cdc22d9973319d071e758814518ba316c11a81c71e5a0abc79f98771e860b6c55742af818a12ec264877118c6177400783652405071e07282cd038d0866758802f081a0b2431782f11e5a039479381c7838e015c0f68821107a1ef410c82ae8c5f09046fc8417046a61dc7ae841730ee3cfc32f886b11a2219441182c90e3a18bc3f78f2680d70d9c3c886771b5236c411a82411bf20114a588e951eaa317462d80c5017e026403584c91ebf46243b68f4080d70154017865f082e1b0479b84d508b6633c2f9886f02321f540a0806a9ebb00bc32f997108413d5600d80be8f2336a40178067083636c432f8677048208d47aa8e0b1f1a011cca48fc70f2220ec18286391e963d747bf82cf1ebe046c97781170a7212840718421312a21927afc0672cd93d7607696e7022e0d7ca4196fa8f2308d402399491f8e3e340178067082e3afc0b1814505b614f43c88f7f05da2abc7abc5f50aad1e4632f87909eab36a46d88677048208ec3608f5503f665127aac2350cde20ec017865f008e5394ca481fb05920bb47b48eb51eee3d9c0a287909b53106c33b823b1b523d546d981fb1b713d5610081f91ee136a61b38dad06ce106c79c86770476081c795441b8cee08ec1b3841b08ba36a47aa81f703fa36ca7aacf2b040636b274cc11f022e36be2d292e29b530d9c6d7995b1b520d9cc344daf8836117433b823b0d8236bcb688e9932aa3a640fc87411b693d0e2ab85f3018936be20d845d1b6219dc11d83071b5e3a667bb81f91b7936be20d845d0cee08ec3a08db503f23da26d4c7411e7d106e6d8865f0cee09041b382351b52009c01780391d3236bc3418f431bf236b4758820332b6031405f94b10942006c74a91f91042219c20d85390e82047c1848f3e9e873a6411a81f703f265246da87411b793a6611d82351e5636ccca481fd1ead36a633b823b1b521a0c7a28da90d0636c433b8241046a3d0c1b38da90d063c9a6d4c67704763a646d48f451d3236a46d88677048208d47a183671d3236a47934e999d3236c433b824104760d9c8fc82351eaa3d127abcf690e823dda7aacf271e8707dc7a38dfb0e82011cca48f509b5f36bc0fc8f269d33197cc4f88209b531eec33b824104760d9c11a8da91d3207e46fc8e951d6700f4a584e99846a3cac6ff8e99008252c26d4c2351b5a366c6d48e97808e52c26d8c67704760d9c7988f6b03f207ec6db8f9d1e921eee22e802f0d86622233bc6771eb20d9c79481f71d2e3d5233bcf5b1b623d7432f867708a60d9c79486c10f763accb6881fb32ae3d8a759c3671e5236c47ae865f0cee114c3dd86c1046a651cca2804732923d8ca72866f32ad37f601c923e8f771eec18280391d6536c61b38f291bfa36c410081f91ebe1bec7aa4dfd9e8637f47ac4f4386ce3ca402782350cf607ac17c8f5a9bfb3d0c1b38f29009e08d433d81eb059219dc22980571bfa3acc015814500de1f34ad28f5705da3d6aad2c0e5312937f61b38f29046a19ecc5e467786ce3ca433b8db11bfa07ec0fb8f5f1e863d64bf895a51eb962f641d8f5aab4b013c11a867b03d65694164804f0cf610e429c835505ea3acc7ab802b028a0394c5e98950fd95fc66fe83671e5207ec7af86770caa07dc3608f5b1b6211740178f590f765b44ad2c7411ec51eee18283071d663d8c91f83071ec60bb417c8f570f763d626fec23506ce3ca43609947328a011c7aa8f5b32923d8c6fe883b0cde3d7c74b994e9bfb08d41b38f290d82651cca280471eb619dc6d88eb3005637f47ae920f2faa133c29c977b05920bb417c8f571eb203940a2810732fa1fb26fec02b046a0d9c79486c1328e65140238f551eb665247b18dfd10de1f5474b8f59028a1eeccbd8f5708ba0bb47af94bb8cde539274bc1ff0df63d7a6fec02b046a0d9c79486c1328e65140238f5b32923d8c32e923f08ba3d7c33781ff03d63d6416482ed028a1e447ab467786ce3ca411a804104023d7c7ad99491ec607f4ca74367848a08fc7aa86771b62) (q (ReplayFast.packedGroup 6 0x25263db8b728a0b1414493892d0822104c4a48963120205d449b85a7132a366447d8337276e03fc9d388012a4a019ca2849958bf624ec76a87552c965bcc4954963925e141449380130b4610442fa855100464b8c393811712c6366449d4963ae7624624a4c505124e24b4208894912c622842f288ab0ffe4b7c07a892f0b465f524b1c96b0b46143c95b89730822004c2998023082617d42a892e30e4e365408b4949924e141448085e10a66104c450940d11561ffc9db88fb2f3624ea444d87725c5141649689270a0a17d420888890b4a4c4c97187151292165c2878963132a1a6cbf892b7139526562ad874306661cc4bf889a292c7235c47092b525c2592c45097f112e5252628288891b065c044e497f130f922264938d830a0a5c0444489c913a6253c19b85290bea1044009802322e244e488a87790aae0bec08b4889925a165c2878613125a143c45587ff111203d44a4992b127d25262fa83372ef264ac4b14889915a17d420885570e2a1c9c4a48337258622b497e88990bea649c4448962929317d420885570e4e25244a083332fb9222607e89948a0b360c76789271ad61d5c9cf98951386148c5dc9701125a1044494869b22ca45bc3d187a122aa0e74bf58505290a25ea282d59311121412bf5d7eb13b162564e185232e0245c48bbc69b125135ae4e18523125a104432486430dd61edc8bb91670dae35aa767cd830bee10440098415003e14a4767587d8c92190c49689df0dd61edcb68c6d722fd5216a4296630b59265619b89a12ef226526c1cd830c020d34b68587b8822004c011987aada317c43ab87af2da161ee6a5963930ef1c9c08b5871878a61b26c1c9270c92190c3759701125a24ecb2588f10dae1cc42fd98e3125210fc286869b22fe45bc6c188fb0c2e1874a564fc59f8a61a636b893ab0cf40cc747823d212d61863ab8aaeb0b308fc68157f3a10e42f411d914eafe314cc20985a51b295f562fa8550af3716ac6ca57659a9654f4b1c56d1a4de2aba76ac4110026105400f85ef0a423b3e26b84d50d9e02fa766ced51d9a0b3c1698ecead73148c8ba4a5994b261f2b0fc5db0f0d52fe24581770bf652fc405946f12751ece4b989db0f66272a3ccc7550dae1e62ad3c75d29e5561e07a95518b4a1542a79c60702fa53ca809c3890eba1044009864d004618ec3da878b022e352c3954ed59d9a3b5416682d1202552aebf98f30a90b181c09e967ea873174c2e68588a6d7386471a823f1ccd4ce6bcd8184a5f717d497152db8bde187a948c0ad14dd499e2f8861ea4871cec3db4dfd8cae11746fe51a18e1a480cb6780232341460612982ed06c65a027e3c6a72a95124626280c0888310fc22084909abb391c70c82371c692dce36b8fd2917b071434288bc964b17dc9a34aa38a1e28b636b98ec94571a6c93a475b8da6032cc7c43d987b21d6a514c757252127ce07e936a90d7121424084272485139e3fe880111064bf427385671ab91d6ea178a3287b34ce439883d90eb60cdc19a8a270f6a26141c9838916ba4d4459048418e2a03f4933475b8eb6289c1d787b5130a0d041c48f95221e21ac1d18a248eb70f6499c8841267a1d6a468c43f0a1a1b5cac3942a8eb70f340db8b2487b327ec1ec873126720f143ad8a2911a2289c99e8a252bfe4bb451680cb262214345b948d183221cc43da991f25b6168451194bb13e51d6e1978337144e1ed40d995a687b327ec1ec84531546169c99c88410eb653a4c8f8a2731c628923adc1b70eb63f1a1ecc731267217c41ec8a270f6a23449a88a23066a03f4933871525f628921ecc453154621041e681b72672638c512813d26721cc4a428a2329760e6c2d388410f2617c4300875d2bfe4bb40be80cb01a65514a798a2d0dae0f64298934d1de252ac9eb85dd28721c5438f865123b61de43c0987b092a3a448c088d7145612b427454bb81fa17a4c7e54ab8a6255f497285dd2e6e0e0aa42d33926f2288aa1cc13d02fa4f5c956537981fa242a99cc84113c94c6e0818f5d8d563d72488c323109e5e0a487c721287124363aa978090832104488890d141e0f149bc4841ab7a289c1d089fb108228a491180f51216288c989972f07b228942f495c70ffa4b7a485c73106665f12420c7312b7a289c1d088411446466c199976490831a6c2cd87312b7a289c0b8890f12160e842fe82c926265cbc1ec8a250a5a17a43aa8a632b8e158c9ee88a310f6587c38b87fd025604b404782b325be210408187c2a5b721ac203c393080d4ae6093969aa4af176426a523f8e6e0b0c193522f868652aa8dfc04d27d92b9e5738bdaa37b037cb294aa394524dec551455f8dae50acb2d855f11dd3afe1cf933896e71b5c27488d695472a8c5144b658dd264f2551c9e50b4e2a8c5b24b6fa4a607ca5b2d317144e28cc19b933d164b289495792a5141d2b9e929960c95472a8c2d3931a95472a8c573931b0f6a16845b780ff1d8e046c1c9834107663afc2038b7316ca4d4c5924fc7836e0f340034fbb87924fd27dbc5ef31513e36ac5953a82bb0cdc0ae4f898022601491b4f7f88f614aa7afc16d07053d76c6f82209eab0ebc2044f4ba5b605227a1c759245e554279ac6410e7a0b1c1934ebf87124ae26dcc02f30cd36c639398709b5313dc0d64c63809a10d20aec1710b2661820a8c15d02a2) (ReplayFast.packedGroup 6 0x1aa45ed921504410dce1b99296a48b1cdc922535b81da04629a9d6751c9535766ae93531fd608e47ee5353848608f4829533b88ba107a980c1553246509a975c76330254b0e0179888a56f00bcb02522185aa48824e8c03b13a1089e0148226936716344d9528180ea59ca923c03b327d48662c9992ea303197cc6751778cc2491a8b7c2432c1537b629b8dec8843199c2105165847607c28b1cd8d23010ad616a82b49b1b0bb4c3547658eca363209fc13f30ad456612d9794a22b028cb9b5013a77a05ca650c33d19413f462fb983e9f9717dcbe74fc58682537a7d6d90b24313e461cb97129eeb17d4b514f4f8a2e4b0a791c5f528e53c5e2cf97688a8716442a148738b2221ca76ac2092cf93b3e2d294cc9d87013cc1c4e198be65dea6f7c6032ed537b62bd966e8b2b1654beb4d998b324e0a6c6c7372f65360e39e98089ad717b4b964c83860a012c08b44218076108263fc20d02be083a5dcd6e506552dce55980ff15ed276e3b2948a93b300f493249d3828a01ba4e8c6672abe075a4e7c033095a02ca4e6c2f106ca03c490149c9b2c61ad24d1c245048e37e24ccc2d105aa40d24cac5f3302d25ae80882471c310e462b99846835356b476b407f87220ed40d48281013a558406c8c5f046618dc31f8647068225acc3c807e92d70ed4b5d407f8416083403f86a092cf37bc6fa82cf1bd92566330960c929f0d04204494983c64c04b7e4863abce218c37886f51f85218e7b986ed1ee106a61da83910c0e06a42e485d50bb64234154829a90a71f040f6439187220a3cb294687a30e189cb1d43a5827a5be21c8c24d0722096c1c38253046a06444a783b52ac20e94343885312ce3cf2429c85312d63b0a429c3b52ac20b4416e82d710a63dec9018f9290a70ed4ab083f31f0a25247e686f11fa11a1e75a8f2b05a20b747b389491eed0e961d28f751d6a3cac7b98863074f204c41181ee874b0f344ac8c8318fe3eb47e58f3d1d86218c40988191046214c4258fd307e63e443f781ed074a0e9c19c87330d0e04a43aa87950b3e52f24acc96712b225ae3788ec092cf1bc479d49598d0a00dc5eb81d2929f3d3c7a286f11e9925269579202925b4c642c392ea92531ba4c7f461183ba0d2c10543b7ae5e2562192c5f10c4a499c2d481b682e70c9449489a3076e24dc480896b11f6049c0b98966864b24a4308892d0c92190c3758325079a1edc5b9893a864b192432186eb12521844496832512922702192c92d1346184432486430dd60e24192893a928f0d0420149298c2224b432486430be224a4375894f128e25844b987b516e5251e4d1892d128e56f449349478be2004c011987b0232251c0459012928f27044a389b90dae03fc761494f876e192432186eb134624b44a785a70c42140c49d86d707420ee48ac494fae0245dc7e249298c225ee44d1461193460edc308894f125249c40c887af12de06ec94097f1134223a44ec4929925a0edc4d186111392192432186eb30d224ec1d089290772458a494c1910f6e18744ca899912512726308892693331ecc0db499588a6143434d970122dd25aeb3089a2929f184430483b7129b06440de46118c22192432183b30dd624ec4d1892d0dae0e248a8461188020fb4324864307661bac1db8191003e0064070829a876f0edc48f8611129a25ac4a78909082a14ccb218997139e2764a74933b134125ae484817d1391253648489a325ea184449b493f910e23c4468461192120edc308893f260e247a4a5c5b11329250617982f50aad24fe49f89a31282265c497871b12312506a8089a2927f268c4cb89a3127e25044b585e52a02266407e96ac9283165c4d997fb2a02256249fc9a3082a14ccb21893f129a165c496894b2b2a22ac8e693692a0225024d9c0ff28151846484861113470edc48f46118c22265e2fa95a692cf5cbc48c461192ce165c49689970c22276c4e89595115647344b9936929d2268a308c997125a1cc40098023003e00644d9861100e653a44ac8333251518464d98611114222ac8e6936929d224624d9c597136625844dc9595115647349b494e91325265e20a85332c85259e3b194f3082a14ccb2185f513a6259c4e688a1115647349b494e9132d274e976892d0b2e565445488830a0e1d8c065943f0da651824e5d6630f6d272630084150a6617c46c649c380d63dca4c1c6d71e2d25f61c7955a92c764ecb2e45058a7a3c2a1dbc505125a0edc4b1850f12fa22a4b11497da56a14ec1d9897292f717949ad49638a0a0ecc49683b70bca165c287860d11524ad429d893a8f6716ac2088413010211fa29dc75528a90ede49b892d0a0a14ecade87b30c92190c1db86eb12c6276c3da87310dae4d447e981b312f9258e2828951ab7a61ea1dbc505069a0eda3d9d87b129914ee4808175002614e401189c3023214141a6892d0c92190c3da83b70dd614ec3d985a7235e647c4a5896312f51eceb8087b301fe2544b1996d08f673c74791869b0dae272a29dc34d076e004c29c8023023214ec24585090abe260c3d98950876f17c430083b730c1260e2f88601069a169cc8f8aaf13061d3c3ab94bf12a114ee20885e70bd2259c3da91af2e02578c78e853b22d1270eade85048abf17ec3aa855e930761844c148898bea10440098023111215424cac5af264d258e4b3935313a1))))) (q (q (q (ReplayFast.packedGroup 6 0x2242988c511aea02cc5e685132bee2f2c5ea4c17995e1bf46544bef806600c461c4bcf853e0832219cb6f16ea0b9c17882ed039e1a8c1648cef179e00c42198d731a721d046bd4433839e33bc11c80890a6215dc2b686ff195a586c40d87dd0166128425584331acd2f6632d865719692f3e62586ff189910cebfb8433008612125bacb751a9a1bf46a94bcd895645d25bacd4d16de073c3518cef0dfe353a5b7c6a316de310c69082390062085c0448b7519322f6440d87dd0a6215dc2b68bcd179e349405984a1095a34a4bfb84330022010c677848497b30b24b0d4bcf979a085c044823916ea0b245e78bd90d5a19cc1cb86d097b332649bf8d2896db2db44094bcf993200c411c80890942130c69498c310361f740594bcd842e022411c8b75193200c41648d230cce076c40d87dd179a34b405984af0f0234a25e6c53132a52dd617c83071a3e34b45ba8d2310622f3a5bac0310a625bdc90584a108a602cc3ed87d116ea2f345e5c14500e12dd629895f7179d1a8e5b7823901122dd435182ed1a562f2c66146a396de34845ba82f505d208e404482170a62331c6ab8d5b17b24a5c6a78bd10d4657dc6a44b75847202241648b7519662f2c6474b75847200cc5ba881303a52dd611c8089104620a460d8b7519b12f7e51383f919712f663a08d34979f1d046934b758fde18b4aa54b6f855a0cf4553c5790af60ca2418c6a303f615e42bd95431a151a8e5b7802b047200d404486a31a7a12bc7e3921101651a8e015866f04022dbc0ee8b75047214c42bd856d0d4603d429e814502d22a9a351c02b0cde07745ba8663081a072c29a853310621a2432886a3179e30f441d8cc6979f015caa58bc390a620b25bac0a70b86105c2e884dd047214c45ea84af16ea14f45e1883b17a12dbe01582390402198c2068089039614c42bd856d19de07745b7883101ea14f40b48aa7028a537c5ec8bcb8d0a2f7c60d4831805608e40448831060a31545e19297187920c601582390112355c3548c1b10622f2c5e18bc905e622f43848bcc979708e40449297198d2dbe5e78d3f252e33125b6c829178900ae5b78c91005608045b78c91005607f45b78c9119d22ab4aaf8cfc955b14d42988679060e1caa015cce9005633845b78c9116da2dbc6488aad03fe33925b6ccf32cc233cc60b8b6f192233a45568ce505f22f2c2bb856d27be33b4241845d16da1e04b778cfd197a30fa5b6cced17de00ac67085d10b8633dc26e824716d932f65e58b6f192233a45568ce505f24f7c6768dfd1a02219260bc02b19c22dbc6488ce9155a339417c952f2b292ab65e58ce916de32442bd856d065e338c61f8169028a32f467995a52b5a2fbc023826b293e305cca48aad05b633f2ad6d5a5197a33cc5b78c9119d200ac67095ad27be59861369594ab5b2f2cad28cbd19e62dbc6488ce9065e338c61f81450ada15ec0b4857719da120c95b845d095e2ab467b82db0f0233f2ad2ccbd19e62dbc6488ce9060e56b265ecbcb16de32446748ce3187e598465e8bee99c714c429b804b060a047a65eccbd00ae00a41978ce9028a01a43e6967d2d46338c16695a4ad4714d429b85790af66134163567d99d22dbc64882c905da5694671566196de3244337832f19d215e42bd804704d607acaa1c2ed065152fe9138bdaa93f14c42bb856d0906121426296f699f714c429b97ec80572dbc6488cfb0055274e229920a8057527c5e58b6f1922550ca9e8c3f005607dc0fd8cbd19ca33cc02b8683297e33b422e89d32fca1f32a5fc05716de3244a9e8c3f005614c490593df08a60b2417a89d3297e338aaa1d54319f9557eaaf8ce4aa872dbc648954303ee3392aa1cb6f192207ecaaf549f96de07e46484cfb84be33a2677c689293d305e2988cee96df305c6728cfb197a0814679967d1796550c332802d2cc22dbc0ec567d99f6305c1018ce4aceb14f42578b74a5871174961554399fa550c674566f877e0e0a680d95f197933ee6748cfb2a8633f267dcce11a02091467b8cfb19d134066809661982e339429882c905ba30fcb2ec3450235340660b8ce50cca075440988231a0233cc1048bcb197a58ce02b81ec9a0333846808ce90efa5652a6dc7a307b21edaa4fc5350a6619a4a6d4c17982e32f2677c45308ba117c676949f19dd581602a806cabcf187429555ad8e8233f2acac6fb19ed557e3a08cf2aa871de46804cfb8efa3402630c0453121305e197955f182e0b241658ded19d20d7c6714c1798c2204c411955f0fde07b4342805b19f60a4460b4c61aa863182aafc32f0af215ec19555438cc2199467b8cfd0f0233a2630c1d9004e00b401b8bcb187e550c630555b807a14cc29b80932f1d550e298853702aa0462a80c5310a6e5e72a6fcbc9028a30f2a66c56d2d9933c601682d7028a33c40ec54bfab4a1f32a5ec05b09c6522e5fe88250fce033a82ac235047638dc41d8de89c9342e4724824120a9361ebc98d87047241ca855d79321553f8ea458243048e08e47f1548b9c26387c11b8e3e9c2708ec1228e12a90b090c1238caea8e70b64bb1545183d20c3a8bac4ad1ad1459e526835f1d993a1e7438e8522ce12b48b544f38c0615dc27985dc9d0f3a1c8ba84ab1d1d3a1e25484af1d0d293652695431da20b64787543f864a06f2a05c51314714ef6c17852aa52f) (q (ReplayFast.packedGroup 6 0x8f472748698cbe20fc43486c49a473974805823d20d534862f293a9231d347e16582cf2069340608d935b061d0dee1bd96e299fb651cca24cf781d662641c6811e99e733cc67b8fe10482387267bc249047e38e2679ce7d204e08f48454ceda6d609041248fdc99d315e4c414ce399c633a485182cb1fe933a616c82cf1fd1339672282cf1ca1338e8568feb05a6426a670c5f52e1d336e1a5991699b304f41e2949099ab58e48eb9258999f1b3c4be4ccd87e60fc47bc483f8cbe00d420e46318fca1f8c41f9213056618c41104cc383f2130c6614ccb80d2207c5ed4cc58592047a661d20b03f6121265ec23d193d32ce044823d252d32b62fb84da994f00a4b8a4ca380d638347b0823d1e7532762f89654992317dc26b4c8f82e64bc43754c818cea09b441d47aba3da3f023b0d57b02351d7e3af876125961eaa62ac84d06b50d3e1a790c4989b2934b738a5898971684abd4c45a25e57148784c438016517a61fc1751f4130f680a82cd201530c60069424985330a452c4c2fa4462bea616c0f5259930a60ab90ee983f0d04a704c1d86825b3a60bd10f07e244ba60ac6fb2179304e1a0976c981b0cd4080871b1dfd300e336866b25c52fbeab190e88b5f16bc9a54bdf866a56225ecc5e529f52f560d8961697a30a0c8434bcf83763e925e6c2cd1e212f260808a8896eb1a4422849d3826206c40d349cf81fa3c5a469c6752add20c62ed9396886b0ab419644338a6e55021f3c51d092651249e941db878a63c2072c11b2989010e16481db0056010c21a8bef10620f9c0e9881b0fba234c219828b01ca02cc04389d281cb2dd44e788d30086039430e8bc881cb2dd4250843301ca273c1f088d3008615ec0e098192bce2f225bac8d300862dd25e5c19f03792f265e486f10dfa35e25e4cd890dee35d25bacc7b0de232025b7c8db125d274e61486f1185910ce02188d313a60cf42198d3d0de234fa4e9c04311a6358c3788d6491a703943be89ce81cb331c07282c9086a2fbc41883e703a6204c411804324561fbc3418d8481cb076c015843511a6039433f82c917de20c41f381d31026208c3f78cc6939f357c21a8bef07ce010c0ed802b139e364c12d82c90f02365c1c696e1013a30c43328cc119b9273e0218d930de2363a1f3c435139e010c1f349cf886a273c64f4831886a090ca428831139f1df465c4435939e010c6ab89d3086a010c14f86f12d11274e21a804303b600ac2bb857916dd273e21a804303b600ac2bb8579060e0be44e789d316df1a4c15a49d393a635fa5b6cc511b1614f46b449d39b161d0469e49cf886a010cc9a443583b600ac29a843530f20be45534435886a234e0218d530a671bc46ab4435886a076c01595e909421acc0e685350a6614c46af9879060e1a7c9058c57006235bc6cb92211a6110d60ed802b2bd2128410080430a621df43ba8cc717a2311c6ab8d5b00522f6c02b8821104a219c3e988d313a50f9e65986f1195d03960e685350a660392174c5d10a62170cb7b920b08e2136a15ac1cd0a6a14cc35986750ca10396359938480870ba45f780431872090c0728c0d0592074c4098823180e30f2072c1db051e00aa021c1db00560a3c1748bef16da0b240728043056a0f9c1cb8c9e87cf08d416481d31026208c3e58c0718420b9c17e8c1d180630ba15ac235193a307c02d8b748087039411a82e917de2db40ed802b198e096c66282e705fa323c66d8cc3182a335404398c91026206c40a87e10f961f743e98835056a02cc4e784a1095e333c66683e700862f2414680550546332c1ce80cc87cf14c421a845308e658145e440e585d22fbc5b680e5198e0b2466282e705fa336c66183e7191d03961748bef03b600ac35186b9039a0b240728b6f193e2f2c6104b6f814e0b242e885350a6614c42e182fd16de2f2c65a8cad0d1233bc3289485195e19b426e9675194d2f2e02d824316eb58dc0e94b6f85fa0b9c1648b7481cb0b243418b6f05ce0bf40728b75982630741f38c2e81cb2f64341963b104220548b78c9901ca32d25b7cc9f1842090c0e992532c75274e03689d31a910ba65ba82f906020ba40ed802b039a1ae45b782c9051e34846ad8c471a9e30840728cc696eb076c01581cd0d722dbc5b682c90a6a311469d8d3530f20c1c1478d1f1a82307c66280e581ca4f6c90498ba96df14d429986890cde19425b6c32f03b61a8c01548318486327a351c5790af60a341954433865e15e42bd94b683b7076c5b786a3086620c40e78cef05da0cbc5e7483185921a8c5b781db08660bb411c8089042e0a7c053827710622dd41e78a2717962f7c1fc961b16da363a5e5c2391796586c62d4bcb847202244098829178a31ea5bac2390112328c6b18b6d2c3520c610b829f014e09dc11c883107c2536a418c2391972363cb0d92551f8d10ce0ed832f04720b242198317193e586c40988291abe3f1c3ba8d5288672dbc17a81db065e10cc10b8d5b16ea352441887411a9d2dd629896f72416130c2388d530df6353a0edcb6f03b62dd417682e719392dd65b781db1a6a0ba464f41db83b60cf469a41db847200cc5b7808905920bc41738d411a8619940ed881310522f143be8d3c88672dbc1648b7505da0b9c2198bef179e305c5e58d390dfa34f25e5c2390112586c409881b10521f743e98bc50472) (ReplayFast.packedGroup 6 0x1cf427a89c90dd52f8e1a783f507e20fe41c9909f14ef03b4887820a832f1a341fa83f1032e29dc5f18bef1aba34247f5933921d52fbe5f18a7707ea0fe416c8ff697c729dc0cb87730f021e141c48393069e10cc1fa83f1215a3fd468c91d71be929de0cb87810d1a0fd41f8838914ee08dc5f1907519fe37d499c953e97c729dc1218237032e1dcc3c0878505ba0b645fa8be294ef065c3c083f107f229dc79283f919764ce253bc68d07ea0fe48ad46bb9c4208e47f24351801e03c4928419787120e4c1a7868d07ea0fc41fc8395032e3f8c1a889ab0d7625ac16d93a92b611aee17b86ba93573f7411d901092d7361411d8ed28d775b9c07687112b3a17d43c34351846e49fc12282d91dfe42520cbc34f0d1a0fd41f88389032e49fc71c82d905ee56c20cbc34f055a1a340cb89ab07ea0fc41ef838907263fbc7f58ff31fb209041a88e47244225ac35d87710eb256c4b738c5492d70d3c156868d032e26ac1fa8395072617dc3c192ef18aa56c235dc38907260d3c1fc839527521e1a1a7c6bb0d1a26ac1fa83f107be0fe43ce834f1dee34c46998d230f0a339a35dc68d13560fc41ef83f9072a1e741a78d3320162fbc83582d921fe1e0435d8d310ee2287472e804514ed0d3e1a79029069e0b2c60b479db14e30f476b46bba2420b2c87d468d8f3a065c4d583f507e20f7c1fc8389072a0e4c1918c1f08661aec6ba8e7d1afe17c42fb87850bea1a3416283a503711a3608d8323058e006c00780c70d1a25ac424892e9cfb1d649b1987e9aff1e1cc7486b32c6247026bac389072a0e4c3c187711cf91aee1f883df07f20e241ca8393079a001c2fa8d750d761acc73e87869aeb422c0e68233234230c4792479d87120e548ff83f107be0fe41c98323026a10ccb7c832b003603b4078857f30fe58bc79241979aea06bc4fc89ab1e06365c156875507ea0f7c0bb83a306ae2144427880f11de065c0ca80cb0ad24f9c3ce4d7593c20e5419a905313f526ae1ca838913562b946ba9449150535d61ca838913562b946cb83f507f20e4c8298d7505ae0b6c7fb912d275240d26bac9ab07120e5457283f507e20fe4a1289ad82aa082a4d5c3891dc626ac4d69511278a284a4d6cd7501ea26ac3048ee31dba17d41fa83f107f20e241ca83930372169497387710f0226b48298d691afd26b607a92e726fe3bc4ab89203017e4e14afd80970476091464949ab9aea0fd41f883df07120e4ca2f89ab2b7a27a24d5c5f50a6226ac4d68abd0b4a04d41918c1f1806082c19596f901020554c6d857f0e7a4914078849528b5517e19a90531db94ea69bf92029dc706bc76e8389289227a276ec389072a28926bac389072a0f346ba83d9000e2da45b38987035e2c8a6bacd75020a24ba6bac38907263b8c08d95bd1aea24ba5f1c3f507e20e241ca83930f0a1e043b98ecd08664ea412182371dba49745f198e89dc70fe41f883f528493b7676e82d91dc5512619a9052a84b3bbc7928ed70f020914790512d87ea0fe41c4839522b635a465c8cbb225948861fa83f11fd6325c1c4839507264dfc910959d270a3b2c90182db1fe948861ca8393071203142fb81af07ea0fc42d292210ee21d6467196e725cd4ea677382d91dd94e169c293a91dce0b4484d53a985ae0b2c77253859fd657f4765537f8036003c05f4e479c2a391c16582d905ae391472882f71bd54ce63c2839318c2339a995d061047a394a978cd1b1a3a63a2966c21706b2213c47796b2a53f4374931c2491ca5488677885a10b4a06e290ac5e52183543c0c55057a18208fc82b50e7801a439a904c09724d5475e1fc878707ea0e241ca877331d2339caa65175859e32628adce231fee08e47f34ce78ee60e54ada4bf587260fc48ba83f907121e1c8ad8bf524ba339a8bacc6117e5456e1fa83f107120e54c7495b51ab9414e1fa83f107f20e241ca8d43202a42bc6a2823720a641dc896c7850ee663a2887c155218b00fc08b4d07848e341a6c7c4331b1d31560ba82d905b63b2c7698185047631543fe496ba18a443c4b58feaa21f0b7477382432ce143ae16e8ee7046e3b726fac2d71dda090c12282371bea3c7c92e8ee29e4b3c9484fd09f218b0b6416d8ed6a13f3c0416e9014a11718dc31c936304654226337883a9e273c4c854505d87ea0fe47fb5053a242091480a5027a0a6409c11b908aa0a708ecab24fe1a2b608ec8444f178cf25392789d0c3059e427a781c3b3141917062e085cd0f0d39f68ff8433139a1c3473e4eff83a241cc16b82cb1b0a0bdc77b4e7d8bba15fc60e4e399bfa0b5c76d8e1d847e3baa6fed26320a5365e1ef83f10645363e4e685dc9b0b3b8476d82451d9135e661f8d79035e0f7c1fc871b1b0a27e46c4c75507463c4cbc082cd182d361607a95bd1166282a6bccc3f13c214e41c9811b07e20fe46bc4d7f9dde56cc16b82db1fee230c8704d7982020cd47804d758e3616449b48849239a4a7c5274d73866a03f42cf93389adf1b0c4404d69853e56ac12282431d1d359e618986f2a9d35966b283f907ee3dca6b2cfcf07ea43726b1c63729c91ce63728739295d353e08981629a9b548c90a8c069a831d7469fc5f7303d34ee88090171a760b6416b912d05ee3c0a69dd101202e0b2c8754d398d9e17dcc174d358b624caa695c3972dd9349e7f18ff320ba))) (q (ReplayFast.packedGroup 6 0x30345ac4d798bca35d23a4c32317ca31641068a990d2a1d226bad8651f1e1bec37e95269ac70e245094d19866a33be0358f8e99cf0cd4c324487a91e121a594c00707c20fcc5944c3d8e36150a5cccdfd1fd527261fb83f30efa0f843bc877f000e0e241c989c902822cdc5cc8323186f137cabe4c0d86462f968ff957d0aea533407896f897c747fc63683230bba49b41bd4b998282046c6068add10a22bfa5cac045008e3b324e4c3f307c2001c1c4839313922cdeab083a493930fdc1f9877d07c21de40038389072627244d18a82953f169427a49c990a229f44d1c13506465be419580ed293921463aa81770746268c428884f101e23bca8d49a386b20d5c1568a9e8b670fcc3be83e10f6a1de4003839507261a3403f8755166e2b4457a96b3074623bc47a884f0b660d645408217134633bc6738741139208048448162966f01fc34683930f6a290459ad3a3142127267f090be9347409c4e4480ba1ce62621adc007072a268c3bf877d0eda0fdc1ad806b19fa28b463e8c7b2312521a1adc393000e1a3403f817513460f843d883f7072a0e243bf877d0eda2e541f987b50ef2085c59b853106b642342b784f517c90d6e1ad8b3b1736049cbfe940e86b705d43aa880b16721794acb88a9115621343ff835b2f0a06241568b3501ea5b5c9744b95828214e407f811b186a3ad461b8ec100d6091c122837b1bca358c7584b37966e0ecc5cc83af101528b60358b67145a3dca4d1c34113452d9e0358f60945b08dc79d480b8eaa51bc1d1880b1eda213c1ac8239047608dc70349a38552001c7aa494f929e268c79d82431c19253e79597db1bfd01fe1da800716ce01fc3da894e80ff28b41c989e7072627f41c98a410d1a05d45b380070712179495488ab0ffe06240c580f500fe001cca3877d129d2d9e1f78007165355841c4839307492b2e7f18be2945b0ed40988007072606ac555891514592aae06f8172945b56f41c98a4107260ecc5218393000e2aac09881ab0196069c2e4956101be523c51e969d145a24ba555c1310356037c51e850b30ba28e241dc16f257d1a361c98389146913d62fa8197a7be2e52003c393072a0e240cb80071076365a003caab072a1a3427a8393032e4f7c1f883df0712001c5728acb1af22baa003caab072a1a341ec84f50726065c9ef83f107be0fe41c48acb000e35e4082871b1166293a003c3cd000e06bc5b38d8916512b2e2fa8c3c95570e5434683d909ea0e4c0cb93df07660e247818b6b16fe05d42f28fa111422df445585f50ffe4d2c96f958715552afe56591cf157d33fe09a81690ae60c9a5b9c24720a11a3627a819707e20f7c1c483950d1a2dcc68c8393072a0e241f8819707ea33fc6cb4d65859e348a67fcc59107633fc62a8d2305b63b84693cedb048e37a2691d05f1c82091c84a4d19832e0fd41f88389072a085c68c8d23014e08e41208d9711862dcc62a82db21b5348e68c839307f20fc40cb8d230f0254bc74982db1cd5348e10b819707ea0fc41c483950726365c4618cff18aa0b6c728823b1d1934666cb8393072a0e241fc819707ea20ec67f8df704723bba684cd09047209047754d099bd608ec6f94b73832e0fc41ef8389072a0e4cb628b73001e0e94b7c8135037133fea72937f2fe933be854823b04723982673d0c30472339a41dc83b0c725b9a673d0c31cfe08eca97915e98b3422c6c681ea98ab361c8554a9f9e2608ec54f4b959f1a4b8a54fd0f3221a0b3c8af44f5872a0e4c0cb83b307e20f7c1c48a9f07260e2451a8b73072613d44fe4b73872a0e240cb83df07e20c8c46183931bda072c1fa83f90c0217c40d98b73329a5be416387870aea18e4320864731d2187c14a829309de323a5b9c323002e006c09c916306560a54149857301c213bc30f44f5872629041ca8389032e0f7c1f8832307264f7c1fa83f916e606bc09a832b2df21cdc00b801b001e4dfcc3c96c5052a0a4c07084f509de32b47438a3a96e70e541c4819707be0fc419188c3055a4a142f28175072a0e4c0cb93df07ea0ecc1ef87ff109e0624bc288a111524ad45b987550e620d6c3ca821727552dce07a8b73172a2e642fb8556953f4f7c1e68b5d07b22d8c5718b6102ea4e8c2f28b21035e001c54f85f5255222ac3ff818901ea30f62ab868d91860c8a0cbc3950726065c51183f507e20f7c1ca89ab0d192fbe07881828d1b1a341fa83f107be0fe41c483951ad21e143c08773225a2fbc60b49ab841627644d54c1d846e08ec8194c17846e090c7214bf5a6563fda346c3df07e20fd43468bf50f0a0ecc1ca820d04160a4c14a89ab0cd21a2435686d10dd613bc27a84d708ee1a825fac68d0ee61e141fa83f907120e549784befadc202740e6820d053633bc6bf468d87ea0fe486e83f50d1a0fe4931905c97c7349c53bca770492451253bce15047e38c2346c68d07ea0fe47fb9061047e35924e4d0571fdd26ae1058eb305251a361c4839524be191c1f883df07264dfc1638322869f49fc4d5419787e20fe41c4839507261a341a7819717c6272483b9015320a1e049019121143a4dfc73549c997de0b5c1a783f507e20e4c53b838907260d3c219868d07ea0ecc1f883df07f23c9462c89c897df2f8c1c48393069e10cc34683f507660f7c1fc8cbb206a27263c187710e1a363c60e8293052a) (q (ReplayFast.packedGroup 6 0x513628e944ca98b122426a54b78b92176c619537da6fa0c3aa28c72528a1529e1b08363064d528e0568a6ca93f0924702546fa33260ba188c1750eaa0e7c18892dea8bf0cc41ed54498bee529a552c123154950f60539912862303d41885439826250f2a14cbb9275d35661cb8d58a84b0f348ca540f874264ca9ffc1b128394eae26c84db084a51021f3c5ef07cd4df69be830ca75314749ff53938ad2215c42c92b50ffe4dc43ca5385817602f49799490a6d705f41df951ca6c7037cc8d53398502421a995d48f32354c661e298d6a5e305f41df98d4a5df17dc89283990f1510c62fb919908621352966c7250d964d92965c7212c8d4afe1ac823903154a1689783cf2215336e0878cdaa4ff17bc931c51d27a549461508f6aa4533de41e78faea4430814a6a51d785ce0cb28e7c3cb16ca55840b98486a3933aec7cc853d1f45471e3ab87aca3870f0c0be8382827704ecb35515f897613242ee412f802e04bca6351458dd205cc965512d87963f82418c83124dd44963679364a21b069406d802493e70cc44f950f3865e076a6fed7971bf91d6e968875b2c8943ae24998150dc21b9cba6865123325fe2874c38f1d0d430e1e18962a17f4e3c0c250ad836e5452855d7872ee542a606f957523653eee6c083d89b531fc43f992b50ffe4dc4a2a461981be477230bc3c9027a1cec30285210c324e5cc9e81ab0baa176c27b926f0c2e162230cc3c9027a1cec290861d0c3249bc7dd85db1b5250e284fc737064d426e15391b72fc208942e48bb91d0f3a1c8d6508d826605aa835c7ff204d417e1ca96d8a0bb04d4bb6455f8916157a82bc6c31ccd414e36194a291cb03d447250518bae17641be5035870e0d04a6745018a0240a62e285d70f15409e0ba9784a023175c2ec951e9dc704d47714cd1876233427f9c50d30653fbe3da94ce9fd70e8cb604bcda2163c445e682db2406454a7f1c22930a53f86ab0948f03553f661d881ab3216037c0b995c29e2704d4c1e8f12982704f46094311af060c427b9c3ff1f2d3db61919687057201ec03a97889ec326acaf64f1399420774b438155062d3c0e03d820a9dff0ccc1ed4ee7847e43726a0c38f1a813b8e3ae83b9056e0e346c1837904623f4276ec1bd1f4939861cd8e61031113a628784e89077001c41d81889daf0aa40dc84029d6b03f419a8efa9d0f47c413a48a587f22292740c585285129c653890bc96fb36045be4e6182de63522c3d3190b0e5172674c76319d116de2db8e609cff561449f4ce982fa181c1e1945d19d246c273ed143203a09247394e618b6a4c9a3ccc3a30f3139362d481b102620592725c5ef268d1b8e37184209c9300840088157022d391e6a584c52355374e1208dd29c733b9c85682d52135183e2cc860e99db33b4839936b047a404259bcb372b3938c681190bb048639e2713d0bb046e421270ace151c0e0914a394e1585960b3cad74d1f9a3e43a480582d921fd326616e90a2987330e464c82d5196930ee64d8c3b05aa32da703ce171fd2091c8024bcd979a43c26ffcfd505ba3b1a68fcd1f202a0b4c8924d5dab42567a35dcd5d19c60b2c16786ba9b3f367c7138e4b0f7639326fec75d070137d622e8ca69bd742f45f2cbe5210d37967988d979eb608dc7b54d89a10e5c7485e44f98826105427c81729b0f429c72f8247220d0af615e922895c7025c11949c9872627245714d7f8eba0afc39098c10e2535e61c491c29aeb00ec6b1c66719813466806906d046e429a686c5f50eb21c7c3c54ceb8bf65c5a61ed0bb1cf208e48424bf9a14e3ba4166909c97cb08e473d4be39a1a33ac11c8bf8973339245cc8be3047239d25f1d0811733091c11d8e36966f006c00780c692d725ac7654b3585b63cfa594c53132392afe3278737004a0b143894abb8c821cf49c94a9ba0c2091484b4a999fce30747fb48518022008408f435b820a4da40c6d1c703190d3e1a78b9880ff27241ad839300fe1a36ade89e680ff0e4c03f89c910a21a3459a83931481272634688510eaa01fc1c98ad102ee0e8c96689c9053e2144346807f07262b441d185b3075e3a024e4c8510d1a01fc1c98ad1074616cc00398b090a30ecc1c98a428b67001c1c4839507261dfc3da87b10efa0fdc2d9885113922bdc54c8b9a93930fcc1f0800707120e4c4d189c8953354442f2817103165e140539947129e47fc9ef84dd14dd2a5e04b8c5e939321442d983f707e61db43be87b107c21ed43bc877f000e0e241ca839313922a6454b8acc953317940b88a970b2e228455f88ab0ffe4f140c580f5014e3d5c9ef894e93932a2c19a8c6b1f1e2f8c03548518b660fcc3d883e1000e0e241c98b3714411d2608285e90c1747249b445b387ee0e4c305868d00fe16cc0bb817515a1182e3b6877d0f6a1de43bf800707120e541c989c90c160f841f983f70e6221444d18a970e922af254bc3351ae664647b4474982e217945bd859730b635d445583350ffe2aec0c5832317ca651a305cb2913920fdc1f9876d0efa0f843da87790efe001c1c483950726358c3aa874913460c8c15682950da650ac47788430c162a6c07e833524fe0b7a305c8ef239a4da447a92e10bca165c68c95930c162a6454b92e515291d2639889a30e920cd454d85e506462f9462c820d15321a54606c10518791d263a494bb1af2) (ReplayFast.packedGroup 6 0x51d4199970e90ef13942f687a913ee1cc419989ef0bd636041ec995d21561b0c2de88812bfe27c236ed3790736551409e93d70eca3d7c156957d0e2a51a4a7146bf90ee1afc36e83370b420f340db9317151d21de35f86dd10ee237c4e7d8e31469237e35f9475148521de51c83370d36156c42d97731f751ea63d78ce88d7f1b7435f87a9254a638c50986dd0f524de41cd92a50d7e03f419b84e50b4217b443b8b4d0bd6559243bc7a90e621b7407e859f066e13947c4987b0b4217b429886010d364c442ad88df11c2216c40088f110ee1fe4bb98eff26e22f7c1ec87950246159c1c786f70de21184b4c84170d925e8497d87650ca21dd434591488f531afc36e80fd066e13943d448a78b3e4bf42ad93830d362d4a443c4e514de17ac07e83370b4217b442d9773233657ec1ec47a98b4217b41e681b723f64c5c2818a6f0bd6288453381710e9a4a4a3d2c38f2c8d1afe36e84e528ea1e94c7186bf148e1b7419b84e528ea1e94c7186bf26f20e6c07e869b0ab65bccb308801027a17ac9af46bf89ca5bb435f47a5866e29bc2f58a670d36156c42d88012ee64d2c1ec8d8114a11afe2f685310c021d740be85dd25da027ca0d85a12bfe36048f68525222a127c1ec84f52356574c31b86b10ef21afa36ec9e7110e279c2728f8930f616842f68531139e1ebc3ab93170c3e47cc2928cd50e3e1b743d287a90b064ca40ce819f114d273e27283330b4217b44f789ed2e1e144c6c0874d0b5f61241ec44e5b0f616842f685310c0213948d78521269a49dc972842327a230c462198050e3e1dd426a9571004a1254074951c89cb16bc1e685a109ca557c53089cf151f284496c8a42939f29841e685a109ca17b40db91fb283a140c4e792a5142e59c450d49cf89ca0f342d0955f14c203f4c3d89391442299c0b89855139e607434d8a5107361f1409c88e32e7d29861e685a109ca557c4438a8f2d122aca443c3cd0b42557c39fc9e32cfa27da272c4e50b5f0ccc19b89e689cb51d42f697150a62139451c8a430d36638c2ad8a35127e05f43ae934714791396b8a859f01fa139453398e3148e3604aff83d927262982272c5ed2e2a03f434d952510b62004bb9818507b2029c367926309ca638c6c0966089cb03f434d952510b60f541cd83db053e221c4008a751b0229442d7850d087e506439f84e4ae2b27b47409713a8ea27da740c7312622235c44c92b5127e592c4f88e8113d1547632884470d1611f2562c73d2a392ade5628ab6ae1f27dcb7ed33d13d15bce537933d14915bb62d085ed2ae203046188d6aa60300f498044918092124224dc4f909355b8e3b3975c9aff0e346bf4ccd87de333250ec23f143929de53b8e13848e384a99dc65926755b5e1978a58a413096490449c9872a2722b68c02d27f920fe257883ea43317a490c5181805e46028b7c65b22dd54462d29510838f01240e356cd8046623a220c40f088150cebd29432ad83164cc8844ff89f213fa1b3c08d06cd3d0e7a187888ac70e8c2b156ad820263f2b51d1892ee10c2693b830925c95a261d087312d365f141ea80f510b65dfc92c546b8e7a51aaa1ac13d2d114b662cf8171286a0e8438a980b25b15a264ed953e827317b42d086010a6255f462589db2ebe05fc09c953ea32304d48c8567d87420ccc485919b2f7a03d442d855d24b22264c0144638d36166c2315527aa4e4522601cc032dfd59865288a472cc2292ab3ad7512e82216438a87ff2d2e49622adc8992a4a5edc2ad56718e9a24fab35c6fb22915986b2a893eacb34f7cbb256558bda1684286874cac8f5dcc1ec4db18e4e063c2f685a10a6218043ab8db130ea47cc1cb86d128f248740ce87a8ac630f2c3af562f8f5e46ac3938db1098658e2b0dc75d0a621804393838d26921334b1c5617a5e6536aafec2ef05e24962394c7292ebd57ee1cd8804ab4b0becad255f398061a824cac115132956b68d785212b595716ab88e4726fe045aae1c5ed0a6218048d784232f9614849e89189315956be1c783d8ab5b49dcc0393d0ab4b0bf492c55a1a4e21e7cba4559581be594c1e2813d21525eecaca81150c3a55e2acfc73b125156562f685a10e4e5eec92d8115021a18f48f995878bb63362abac10b01e555be15080ad2f19559640283d92ac702b485fd0bf2ee52016bf091b7055a55f40b78804aabf06dc98b554f8e4e58e4bdd81150be21ebc6d890ad29955536301873d301d550eab8958b04ed3b3e3ab97230e7604d42d291f3262614c49e786dd0e3e3b3aaa0c3cb2cb14cb6261914e8ebf1d7c99651c3865e53522c3c1c121861d8c9788587125a0a3c2fa85753212470c1c687792af954fe6c18f5fa3b23d7c32855278c3a44e2a8ec5ed24b2312cabe80e90651546ea5c92311c950c1e13c830704ed3cae7b38f7705a63caa900c3971ab234fc0e793b08d7f1afcc2985c524024b9aa88c1111329543e8a294aea9f7049cca04e818a3a124c1df80df1d0213eaa6dc17d077e536aa70c7352289537e02691cea9b75514a4854c592723362a0ad1d928294bbe0858111291d3b3e9778ecea66f17240b79336a8a313ec0b953f1882e53121f3c3970be21b3c28e94b921d64f4c1f380bd01764fc4a2854c78b5204c40d8833f078a519cb29990b01be05ccaf9539386620a84bb986d7272623b20edc33f03b5)))) (q (q (ReplayFast.packedGroup 6 0x112427285ed026206c4b4e923701ea242c1cd891f12363f82226c1a506661e4c22484e52e76168450993ff2cc10696a1781a5066611242268a512cea5d042f5871525ca5bca226c1a5066611245338a51073a5d44bde885b0ad256120d2c44909ca16842f68531034a11345098a2102ea1ebc30f91af143217ac6ca93c708d20e6c2a880f50b5d11362f697cb17aa04c40d887af127224ec27341a5889213942d085ed0c020f3427f81a514421ebc3ab861f155e24147678524834b13942f68bd5026206c43d7969d246e042c3d481a5127224ec012910d089a4a023d4c4e50d7b06c429291fa8b5f06249c7919a89ff13fca178a2089ff1ca427295110bda2f5409881b10f5e24e4273c3c51fc1112627293130b4217b429886010eba139c3b281352aea112439885af2f964d349eb86bd122a246450895c302e228ec3d284ff14791e961d093e911e623d42b3880f03291af6224967d09ca04d42d086010a6216bc9eb934d0bda5f2caba876509ce241448484ff143613942d784e7120a1d74aba89092b8628641998509068a488c88180f5071e1af41ec45af8892139409a84e7262616842f685310b5e28441d08a39122a246434d87a5147a55344408a3b28160ee43d448818b4204d4298954d0eca1d742f686012a2214749a38493233248c426a84db304a0d546a08ef08f4b16bc272931309ce11245088a3907421434c2088572fbe0ee4ca183d88b5f1124b3e84e509ce112419988810e62285c50c93110a26238c2d788610f492206398875d0a6254443948905142e4c4444c893f2a36286a3d4d5f322ba455430e8fa88e531684208817320264bec3ba95c08e0b1b5c38288c711064ad44684449a7de13949898a4309ca04d43b293ef09ce16842f685310c020ccc3d48171127224ec3948a6f21560f641c7888114ce5f2c9eb9197068a441c88184ad0891220627284e706661ea40b893ef0e5229bc85583d9071e144c2d74729a7de1394199893b127255d43ae85312a22570c533951b14ea1434b2a885b2ee61ca41ec47a9a7de288227fc51f0ca21b8427f4449877255d43ae838f236e5f84a19979708920c7472f4729871e16be1a2910289cf4bd4272c9cf0e52139cc71833725b2284c4e785ed0b421394bdd80f50e52139cc7183370e4e4b8c2d792e52e4a0f64add90be8b5f139439385af19aa18f44e7872909ce638c3c9833730f65654b3045af939e1394bdd872909ce638c3c98337021a0454c3d813d078a246cbc494b92cc1139e1e684e509ce1ea42d78729066e28849ab8a5089cf1394273888114de16bc39483370bda168439392e314a205d485588de8ab7156c400488189ca139c394859f066e5eec07a872725ca22041ec82a12ee64d8442d856911324c44533488189ca139cbdd810d022a61ec1cb86cf2692176ca6245af8e520cdc27297bb022a17b42d0872725c614c43009649291a1ebc2d78a6f299622041ec8429215605bc90e4881871613922d7c88109ca59243d78729066e5eec07a872725ca350445385ae8e53273c44384e52f7603d42f685a10e52250c44287272e4a4b8a4a1c9cf110e2a3c4e788870bda1684272872725c65eecc3d85310c020e5c4f7934d12864d2436496fd065e04f448793d72c2619424a1d34d072e043408a853112860cbc09e93d72c264ec24a1c5db267a250c66c49ef89ca0e5c39497bb021a04542f685a10e4e4b8cc3d925b299618f4ac393488e53273c44384e52f7603d44f78729110b0f64150940f1d7e2a42394c88713de1394393839713c60e840b885ed0b424b8c1e681b723f6130c9a4874f0e62468c091850314c20cbc39497bb01ea61ec2988f9f281e1bec4424a6193de273c443933d2d122a424f7c4e50e4e4b944e788872f7661ec4f78a61151f0f641508ebf13d12986197810d022a0e5c36793490bb633641e2990a93df1e4c7408ab6939f5cbc27248dfae4a0f62443c3cd09ca221c3d489f6910f139427389f6910b18041cb92010d16549c7ce488189ca1afe2f685a10e4e4b8cbdd81150a6218040be875d291a0e3435f921d29964dac21447a9ac5e553a36ed27d2c951afe0be961a89cf1ebcb178db089cb1b7419b83cd0bda1afc27290ad0f5e139c54744e589ce139436e87a928ea21de4e78a428f531ea451d85eb0e620cdc6c083d9015a42ac36185bd110257fc51e47a98bda1ea4521473faa320dfa36ec4e713cd1af6199956289cf1af41e685ed0d7e139c85687af09ca1cfc36e8805a54a638c50946dd8dba29ba39fc6bf079a139c0db8c9d0d7a03f42cf85ed066613942d0873f254a4de41cd8a190bd6286c9c9880507b11cfe35e80fd0b3e0f342f686bf09ce42b43d78333110e4bf49c18a208d7b17b435f84e7079a42b43d7873e89cf0ccc35f84e510ee03f427386bd0e62638c9bc839b149204f48548a4b09161b5c2848da92b12159c94a93272f86221235ec4e710ee1afc35e94750dbb0ccc2f580fd0b3e29440ba92df26aa4b743fe88010ffe159c03388830ab6216434a8eff25461bfc37a929514e91af6272947514dd139e43b80fd0b3e17b435f8333269a1394c3d85a10a6218040be875d0dba17b429886010eba05f42ee84890f5203f49a685a114de24e409e93d707764bb43b280cb0ca21af424c837f14ea0e3c28484e707b24a440c2487790ee) (q (ReplayFast.packedGroup 6 0x1cec09e97c70eae49bc0d5912d2f820a3c0ef82730efa09da05dc09113e902ae05d838f077a5e94ba487630e725f8c11286e905863ccc0b9976f232e46b439180aa817702441e6838f1b0206ecbd84091812205c40d283e7074224bc2f4835d01760f64150838b2c8a4b44bc680cb0da61b5cadd98f9149502ee1f3809106ba02f41d081a5125e05742f4852d0e6205c42ff823501760c1c3aa856327ba2434451887b0ffe213c095812d0392023c20792df26360d62183c9e914920cfcb43884900ce1b7452340bb817a0e5c0d2892f0bd202441f383a102e21b3c05d87550ac64cf475f87ff109e0cbc14f950b06220d640538217060d02ee04883e7034a24bc05e835d074205742c8873102e227a405d96af2d0e2124c20869500ce291c438979887170e840b887550ac63afc3ff884f257d0d7605e809107ce069449783a102ba17a439881710c120d341c6835d07b20a84bef964525a64b44a07978d10b6159c09686d50dae040c05480ad113221d406787e50fc61fa43e087d12426222c0f680690446118c28c9695224e09fc81d435d871602f60d2892f0bd214b404883e707421cc40b885ff0892245c48980bd0f5228d205ec44901220f9c1d081a5125e05744f38919122a17a40b885f1017a28ec68a835d2ade0f621aec225054a5b9434b40bd88920f9c04881a502e202f41ec82a125a2139c36b8a3c817b17c41c7835c81770e5c2f485910be21b3c80986990a3a124c93184d5014e02ec05e8417119a03d419e81dd2dd65a9c1868715292e0ae4a61869511711a6680989a9157216a409a833f03ba0a94b438cdb04fa01d405d802502120ae41864697871e09d4743827903be37f2308c5e9125d0f9ea1781a5125e17a42c88697012205c42248a4314a20e74c9c89f70b5204d419f8699053e0a841ec81dd0c222124b57806714ce1a541f38a6f0dbb224c44787151a550f9e1cb893b12721b3c1f3827d14ea029c286977703151a662f4817107ae4b4c42c885b0ace15a43ff889910ea062407a91912446019c2318a668d2f11249f7875a86bb1b3c1dc8225054a3a1cbf040918d2e0cbc1ae81a5125e17a42c8880f012211245088a1302ea1d54b25839f1d7e23bc150884f239a0f641ab839703ba0ab49be4697901e02441ae933d1425110699e8b2e86bb5cbc407809108922842055c2a51d0d024643981a5015624bc2f481b10b5204c42248091065e059c36e8894812311240558131036206944978873088217a42c8852d0bfa229c0ba87552c960e7c93a88ef11e223dc34c8697109e21ec44c886106ba0d6420786ab0122538cb2b8717243e0882453ca35275a291a220c873034a02ac49785e90a5a17c40d885a90c42140c09887310bfa112434d88a7065e059ca4080f500ce150c44787170e3222540ba87552c960e7c47788f1109e21eca56835d06b21aac0488440914f112405588730e624c4446b92b52c96225648f8a351236076a443c32f10d70f14c85886a90e74bd4055c89531c60cdc0d2892f01fe21cc055813d078a291c8548a4b110e63d41ec48878892638c51a890f1236247c1cb833d110d02ae0d2892f112a13fc38c833701fe21cc2c88d8107b20a84bb9936110b2216c09487ff239a4bf40c29219028e02ac0569606912b225454788950892279c48783c5027a21cc3c9839711f627b4b8788f9065e221a44ac44929d2279a443cbb92e551c162868704910b226449f4873910a069449787310be2229c07f833731c613fc38a88950d36221c9888873263e0f6446c8a49127e0e5c8e686cf1a7e292c90c85d72899229e3c988952e1e27a419781750eaa592c1cf88ef078a2442382c69b0e09221e3988886912b53a4442c449110a638c51a88851b020cdc39883d9110f4c448f09772910b11244f34881a82e318c726480fa85e11244078a211272290c49d81da90d761b455598f090930204b43480f901e11240d2892f14a227dc5218337276e4e9c3ff806710b25dccb438a32904f3404b7544ff8bd213fa407d3ef14421124a748a428f531d542b193dd1d7e228c43d87ff109e04ac096808f25be542c1ac810304723d723d2c8bd104d1b7607a86dc88c7164434d942308c51d6eb978a428d7b125ca494631a3ae53522d7c69f0a42537443544ff81fe0cdc94c8569269d13969b9874688930694224844d91d224ba224c333034a0f34224892f0b22041438d93692666502444a869b0ad21f145ef844d09ca06c44248a2127de284a272ccf526f6299a226c5f12e262a7454a87af2159112619981a50e62502449741a589ca4c4c22481a5089a1cc427f8171074228d4b44978b121a1d542b195c727ba228c197829f055a1ffc427885710e215742b3812b025a0d64c14808d0e7a5f7c31880cf0f4a28ecad68a3923d61a6c28697e889ff11340d2844909ca4c4c27f8a3502ea16bc5088a3b036217ac8fd8c9d0a06157c51e45af889a13949898449034a13fc2f68a11026206c4b4e9237021616bc48a8919221a61c22d7c4e5262611340d28a1108921af427fd3130b4217b43948a35122a2844b2581b111e247ec9928503147243cc3a644e787421d6a226c1a509ca4c4ca178a42834b0694b3e81a52e761132234c13109cd11362f684e5089a5f2c224891f1426246c09881b109cd113622681a508925cec50981a52e76) (ReplayFast.packedGroup 6 0x2ac39d89292f8e05cc7c840ab872e0f34048802702824c642ed87b7015652da173c091004e05041e682e7017b070405e42fd8e465e8a05ec13d078a1cecbe38091079a53040138141263205e42ed816f232a0cdcb2980bd239e5f04053803d0092011c022832d041e480c34a8f57125e4c7c400992085cf02441738a7a85f3228445587ff0bca4c2c01342e7804e05041e68091232a638c52742b38592009c19b8f9505f20bf417d82e71e823f547638f850cca1c2407f80f70e3a233c15944ff827a0f2439d863089d317cc26e442d826e05e4c6a438b804e072638a8727136624ba0cac027066e15d409188e525cd04ae45088ab0ffe17940138337028202441e6950d257603f40918e6081574c8c38a84ff125d00c60ee8397104d009e2ff838b114222a432b812b11561ffc2f292df01ea22d4430839d07ae542c9d184e9006202ac1a5884d004e02441e681bd1466527411c81c9305104ae32b838b02e2228445491f70cc60e840ca812d02565a44950842d006222ac3ff85e5004e02ac04883cd037a4eec3db892f1ea6071434287ef104a53dc0c58103010e24743e14663885a2942274c091004e00c41e681bd09d1195e216838b0bca009c32b940d1425195e0138a20885b5cbc018c38b0156195c33180312746598c52140318cc6195c216838b114222a4055898f131a598c5c283a12d2261040b888a1115247dc0ca812d025622ac3ff85e529ee062c01880870f7d198e32b842d0716228445492b5004e02ac597964b2cc62cea32bc38b25760e6c45088ab239a4da421680ab004e02441e6892f026a0d1419184e701da5be2216c027015602441e6842d068a34540de838b01565d9ca4e44e7868a06f499f442d8156598c013842d015604d404883cd0f6e0ee41a28d15037a4744a418f95166648a41038fc888a31c5432b442d815604d41c588a1115647343ff85e525764da41cd84e72e921cec49797c70a6216943b285f51b2a1a448a286e90e464d3497d933708a210b400a95a089cf0e2c45088b510c23bfc45591cd26d20ccc45688990ffe22a495a8597015624bc273873129c61d2c38a855301ea4dc437a879489cf02441e687b70716228445a88611dfe0ccc01380ab09ce0e3cc224657871e52dc8db44e785422cb21c5c0ab0cae139c3318793004e02441e681bd0d2e4eec2748699149e24bc2f4838a8d33024451844e9879a13a234bd72f0caf024434c80ab09ce198c1d081710e62024495383d52d365f14b9a85b10ea61d4442b88590aba04ac09680f50e2a4a84b4887ff274a1a040c586570062021c2a9869711d2267c4cd93f28d2f27544eb93f28cc702440138a1e8bff598c05545bb872e1dd462797428ac74b2c39c85f723325234b8896e32e85146685282d11fed13a61cb97b0804f02ac27485630a32009c2f2940d123e042228cc027114222b444c85e5281a165c3988131078a0d141918a3506560e9419994090ae603b4a71892f0e2a17d49734027a9d20efc0be875d2a8a3604c8d80cb26c605cc45088ab239a1ffc45492b5110617942cb87310bfe0cbc1998323147a244c5118519058203d4977811f030a06249b8892f004e02b42dd87950a824a7438b96010db21b6c33194d68bff1e4c04883cd0bfd158e27480ab01221a5c49b810982620f14a29857319b60cfcc8581090ac51a5e04886970d330ccc52046978f2602441e6933d149e17fe1e2834532160c8c09892f926c6646c28c82c10eba05cc0aa92ef2b3a536c0258f0305020a243db90772246411480a8e6b196637522b1c5630bfd042608482b927f113a605584e909ce598c11a869902620f1419f990b12761a5a34cc8a1116a21844568899115647342cb8131068a0f141958a430ae61cb419993691dfe1d2c497829f0d2a13d410646978ac6514c19185730572336c2ffd8252f11158e19f83c50262043c084943908d2523cbc4858302aa59ca274c0ab09ce598c2b188a1115a226445591cd0ffe17942cb8a5125be03d42ff84e9148517fe1e2813106664da449785a50bea4b9c38a87470e5a597a274c3c5067e642c2ff80f525be2dac4d784e88bff04c41e294530ae6336c19f83230572642cc1292232f12262cb8096ae8ac70f1445088ab239a05f49b1991b2cc605cc6c092c113122d8c28c936925de2df228cc3c5068a642c68a857326c605cc0be813101e605a403d8cd889cf02acb3184e689d30cfc1e281311ed9139e0488a7a88c708d411b82391e62539c70244499d66024ca43820a881f03142f98ef087cf532c13e435383ba31fa183c1573075072615683528177003435e40ab860e072405d88a1116a218405597df0742278a183c3070176228445a886101560a84bef8eff13c627dc4f3839d2eea27a21aec7572ead0c1e18388a1116a21840559773065e04f4bb689f6815702ac4f2430781220f340e080ab159a2aa4150813d29820f2441881ab05120a3c928877d138502ae05d80ab0bca50344f48091079a0c1c0dd80ab0f261edcbd343118dae13a2183c0ab039302ec2f2940d01220f340e092af13d106960489424815702ac05d88a1034a27dc4f483c701220f340dd88b510c207244f383971f2e0e744f141c9aea2278a0d2c0bb114222ac3ff85e513ee02441e694c1263205bc0c580a7038202f20aec46d0d4102f6acf81730792))) (q (ReplayFast.packedGroup 6 0x3f49a587fd1002215497e85612b111a5ebaf94408cc716845624657804e2972329c141036e3e1a318cf73225d17fe8ec873e8b6f0ff41fd8fa48b0f24bc08d80ff1e2115a639894ba88d3176498c41958e6e0b0c9e5414d829a11a42b4819516562ce45ad83950e620d0c2c38b590bd2041438d85430d2a5b641d78059183e0c8c0aa91f11e1d161e1a18135072a260459c897f0a6216942fa82a7075e533c1718323024a5be4195800f02160b14078857f2dca154c67085512446194435a87691fc65002171c5f50b4a04d4aba82252fc246dc5dc82ad030225f48d6954304ea0094053871503a2609407a81852eaa0b8a0cad307026206bc2c3892f0bd20ec41a1990b2d9a617482f8b7f16c22dc439881948b0f06bc09885a50bea5a741d88343245e06acc858aab11cd15a60a6852f804e296a278c4f10b1111a60a689f488833e8449742f9a33e02420a6c3d9029a0be42204451804e2852220c0272b7a28521c5c69b1806549a17cc34510d50ace0d881310be25a74ade8027056606c4098969d09c205cc0d883c508d20d14c8542b3878a594cab080df01b205cc4da9788834b1cc436b81a5087e16da0d2c7310bfa1a6c49f843f29590656082871b0d36150a0a6c0e502971ed4095c3951309039601389ea817b166c988869b059e1d0a048c3b5012102ae398940881230d041d2405381ca24ba013c02700a60244a7c892f0bea02f40558727032a5e42055c02700a602444508337116a2184a7d80ab2ee6288a05ec02700a6024419b94fb0b3e57c4c968a432e5e2942048c091004e014c19b9357149e04acbba80bc8257009c02981270b3e04ac0a582a111d9052e0488a40825702440558a30817b02440138053024e05c419b9287074229ea029c027066e014c45088b510c25dcc0a587572e521ba40b980bd121e014c0138337114222d443083db053e22b497e88990bca02440a083cd025606ec0558975164e5dbcbc8833d0a1e194c0f281231e5e3d1c0a6918b0e6628ba029c14b0eae02440138141079a04ac0dd80bd00a602ac19b8b2b130225fc48797292ede1b9436f977310b21ffc0d28b3f276e409c4978b550a6217d47e886cb06f60cf467741a582961d5cb9483c70122009c0a083cd025606ec05e838d258a0a0c928414b8296069445088b510c202440138141079a04ac0dd80bd066e4af41ed839b053e0cf41918f9531a60bb43be8f2f048a3e3a0d2c12b017a02ac0138b2d31c65cbc591414b8122009c0a083cd025606ec05e937708a104ae05e98f70256228445a8861079a024401381412632176c2e483c5066e1edc1c5878b0f0e0acc8ac83db03360a7c149412bb1ee0f34048802702824c642ed816f078a04f48ca8337088204acc7189dd13be1edcbb990ab10b22ef43ff890f259a4edc497872728921cf4a29412b879a02440138141232a110498c85db0b92167c19b8ba30e621edc15084e50e2a0704159878a8253397c85382432019049639e832a817b02ac0138337017a228445a8861024a052c3ab88a1116a218445587ff0bca02ac0138337028202441e6812b079604a41cc83db0e765ca4acf813d26325f1c36f81730b9205bc0bd897b0312062c119892f01ea029c17e8f571eea4f7c297977916bd04a60138337028202441e6858725e22a944974125817a009c19b8125034a4af409496691675069645088b510c2009c19b812b2ee602ac0138b5d31c62d8a092c0bd114222d443080ab004e0cdc092814b82525dcc5904129804e02f445088b510c222b405583372ff64aec07e8eff125e0e6c14f814a824b009c0a081a4817b02ac0138337028202441e682f9073202f43ab8125167226844ce8b6117065ca4acf93190da61b7c5cb85c92ee6216442e87ff11964edc49782fd0f1e3dd43608ff31725049605e8757079a02ac17c8399004e050404880fd2e521ba436f8173025206ec595897f1d760a8408d812505fa3dd2094d7290dd205cc36f86d3078e1cec01380fd01560cdc0a08091079a04f498c97c70b9205bc7d0892f05fa1e3c7ba86c10bfe0a84092c02701fa167c19b809107b627cc476885910b615a409281290ffe22640c2802901524c4403689c5138e472a2ffcb7916e21a6c4648ff2817b0be405e8451804e024432b40bd88820f340558399004e050404893190b92176c15080bc888302ac013809116fe638c5b440bd804e167c19b8091079a02f4272871518650be6013814101220f348ca8a1e8297167c42292fd2a4a052c0a386950246019c10781d109ea0b7c2b9843481570be41cb8091004e05041e680ab03760cdcbec42f9804e167c19b844108a20be42ff95f129f224bc51a87572e521ba40b986e5078e0e3c8db87652f4a465c17e93ae8bff114417c80ab142111460488a410122009c2cf80fd0bfe05c409398551ae6607447680a70fe60a7c3ff81890bd6293c6678a6c888318c417c8027088264b452144418c620be445088ad113202ac013859f066e02441e68b3b0882538c1dc845085f3009c05594fb25762f6417c839b02de46dc509465796b6638c59f4631804e02442ff92a514f517fe0558091143d0b9e1cd8450817b009c2cf80910ad21cc44768b9a8157009c0a08091079a02ac05e8027079a02440a0919501560b9c095887681570f34048802702824c642e483c5027a) (q (ReplayFast.packedGroup 6 0x408473b823d21050ace01382b31429194e52b81a514a518c65a281a5168118be01381b11429161e27a937f081e1d643ae8769058e30a22b4d21d0da1122e2d085f10c024dfc2078769189502f605e8a7a85cf17d411a82e7191a3e947088fd50ee23bc2173c5f5046a16cc7028fa318e21da477840bd817a195a16fd30731f5052e0d78131261104aea9e9024817b56f44fb40ab825602ac05e814b05be0f645b042df87b203f409381710b3e0cd42b48d730e622f7c49780a70fe21fcc3fb87c50bea4ad43ff88cb11c606249b8874b0bd61e5434d86d70de61bd45bb8b7128422de20a5c3d916fd02f6173812b015602f416f814b02820644b5f865317050b9e09580ab017a0b7c15380fd024e0cd43988bdf05561fc43f9839b23ee4ad43ff819326e2032c9f3879485bf02f416f814b17350b7e09580ab017a052c07e812702e20cd46b98bdf05ce029c3f9839b072a1ffc42182a7031217ac5de86cf04fa074416f82ad2d750b9e2cf862e817b04ac0558657017a009c5c680fd004e0cd4b5f96d305560b9c5cf42ab824e05c446e862f0b624e8205ec1270282064401382ab2e360e3c05e892f023603fc1c3c1b71d7502f61dc97e1058246dc112838f0eba17c40a08c4b0b4217c43008141032206dc0c791fb017a1dd407a8d4b054a09e4262855e85570aac9ca892e85570aac01396bf14890aae0a085a10bda03f41dc97e12afa1c54b6940bd8b4217b40c78ebb0eea61bcac5804504f502ae05e8a310b0e02f409582ab125e02ac0b888e909150b8e52796b314f502ae2c382ab125e02f4171832f06862b340558ab085c7161c1c3812b017a0aac49783a92f4a23a455889a1026a426a155c587017a04ac1718631068618c40b882ab09172e6c5c187310eaa0e8cb5988ef109e0d6410b88a301960ebc153829285571a641ca8171149e1d541d196b32b8e243434b88ef0ffa122c166884f0bd606141ac80a7042e0aac13c86cf14d91a661ca89dd05561a64331c5f5026a16941cd8323080a5be4195800f021603c42bf855319c2154491187690cc6468234cc5f5072a277c4ee81350b4a0ebc69d8d4706460494b7c958b03c20b1408580f1276219442a985512446198e5948495280118c65668abd0eaa05c41d196b311de213c1ac821706ae2ac41ca87ff0c621a5c24582cd0bd60aac0c2943d158d0b8e2c380bd0cc629041d483430bea0e1cbd285a5054e089417196d90c86104c20881730aa20554b5e91eb052613bc23f4631aa5a18c2171c3a906860e1c15382e28d2f3e1c88583ed2201198e2c380bd02560644329c1b929b1161e29780bd82560f640a580bc8ac33fac4f440bd87b2195c01380e50ac228dc22680bd02e2009c5228a552d661d541d185eb11de213c1ab848bad6623c444c88ef0ffe05c49ee936f0b0e4b7a05ec531026a16a43008171004e1b3c8098923148a1cc4b598755074623bc478884f11320d5c05e848b14a5161e16694568ac3009c51b83d902e211042b08587026a17c4b4e85a90c421d94013838f0eba1804491892714aa157c9bd8a530a4a1a6c8ef91972be61e3c7399143280212bc89945878ac21d941c7875d026a16a42f88601004e248c4938a550abe161c8ef91970f1e1c8c328822d04f609e40fd943714a6144c1c54587924e248c3b28531071e04d42d485f10c02295c284838b14a64d349eb91970ca208b41528278871714c4300845307151586298875d004e1b3c8098d412a22248c38a8731029a294c2cd869b0e86226449f951b14ad157e29896a289174d342af814dab86042c93b412b891604ac0a68a408abf4f5c9d8414d829a122c095855f16560d0419a8395028206e47c3455f829a122c0958a3101fa0d0419a83b1072a360477d832301da0242095c7b502560f62253c1410b0d122e24584a3804e28da245c14d0a5e11440138a2709163604253448b8916009c51381411b0261ec2d08531027a0cbc30080270abe4d349eb856114aa29744918a450bd6167c9d884a30e2a538cc0088d88ac34d34c3d85f10d9e49dc9728561300a4d0a2b0c4230a4250ea2afcd81004e29745228a530b3e1cc43aa869b262249d446b889907364ad449f82a52856295c3699508894f24bc2b48027187e2e82251c601028217c462581791652122429880270cae17f425187550abe392c2538a548abf05d40138a570a7623c4b2a8a5325ca29542f5855b8a12157a251c0271489122e0138a270916128c19a865289470504251811b1d69128e25183352215128e0138a27028203f432b8d81066a3bec61885fd004e289c5228755004e0cd42d085f101fa3e1c881861d0ab62954bb885eb1cbe128c2b0455ba2063bec3678f23220e029c37c855b0309122e013838f09162d2c59e86630ad22d1a331c7550bfa050433181b7031d198e013814112ee25e42f886010ef21db4b1c8c4b24b20cd40268017003603ac55f86631652122434b8b43094f17ac2b0448b871e0cd432b848b094b15a4497448b8b42195c2fe814101fa17c401386991e0230c435e97711cd6291452a87550bd61584253848b094a448452b91132a525c7a35ed1ab0a0616842f88027235e5704529967114ad1a660a0987b0bfa17c430080270ef21db4b1c8c4b24b2013400b801b004205e455f8b290912198c34b8a55148a17ac3aa856182ea) (ReplayFast.packedGroup 6 0x201c95a8891015614ec28e8a56856755ac26c84d50ba256d2095c75519d623bc3cc40ab8a5a48649f885be80a70d64159814b00a6050405582350716046c61894431cf602b40958a41148628ecb7791ab235e409428e8a3904861c1451e438b894e0e2c52043598566052c0298359015504ae11a914f0f1209240954359828203f4788811b0bea30c411a9443075a14bc19a910b07c65bbc1ac43e3846a35e43c4878d0882293c17b987f07c631121d6ce7b0bea357c6b08235031e46ac2d09659204a5764124823d229e421cbd08d772dc212e43ae9643165206dc1ba83fb0c220b2c87842b38566290401387b5146d0e9611a91ad0f1e61fc53c438780d63e7a193c49523fe634482842b380a603f40a5814101560c9c29782b3023624bc1c383ac856702ac029814102960c9c29782350bea0e94618944307fa11043b587752dde551cb7082b303720eae7b58e0504863cc2159c3ab0bea0504159817d07fe30dc1be4441846a2e64af6984f0eba61fa1fec0ab00a6052c193852f053e0ff42008ce6874b17d407e852f046a0e1c77483a51e161dd47ab96c927be37c41218ed0874b08d4122824704763b442208df0870f03f42008eba864f03f40a087b5064e046c4978387074a0eb67748451075a3c2a228c235048a091c11d8ed130c61106c6e8ede870f05041c343a582820c9c497811b01fa0e941d6c7750e363c3a1d2c141023603f411a8f0b074a4f7c0fd81f91e0a3c2476c87bb1b550e960a0811b01fa3c2c768823f1dbe0a0c1408f0d0dde63cc78343278f6a03f40a082352cb2122c19383ad08820e94af64441828206dc7cf949f1e610eb62d085310be218043b587752f4258e462580eb099a15a21d2c2350282596424595b7050608d4b2c95b704fe0a048cf965325da18741d282051fbd0c9e92c8775064d0e2e11a9659204a46ac6a5838b1cf6391c062438b815a09249968a3a86b30aa4aec43279da23c2c1248df0829702ac0a5807f09450b9e06f8b8a8297052c00380ab0b660d0402983351f290b8e1238e028297014c055852f0296195a155c3610645052e19a814b01fa050422882ab073612940db823507321684c3d818f08c21de497498050271052e11a8399066a12940be875d0776551409e85f129e6180407e81410a621d94594814b0e2a1c8ca9f82ad05c2211c42187f911b251620a5c5a102fa0eecaa294f32afa04e41c180f3abfe445205ed34d2a7d014e0298a41029602f4171892f0bea03ca171c1710e9103ce055838b046a0eb41c585a5015603cc0a580bd05c60d0c17383af0686642c30542e7800e16cc1738f4105b23e52171c34302e208d41c4875d07521d2449785a50bea0eb41938587018a0b8cb6e43278bee1d741c482350b4a0eb4a888587064e0b8c7024327817e025c04a837e85c739ec70d840105b257b43ba8e30817b0e2c09a80f30686052c0b88053017a02ac11a80a7294624cc49b85f708820b8c52788ef0eaa0e8c42791cd06ae0d649b483af055a085c4978327075a1cdc39e919919e51106a51817108820ea41c485f7026a0d0c11a83ad0eca5b741d483890bee24dc49980a7024a46646bc84012bd91846885900d0802090c853414b871603cc02980bd1266290449b8a1f0e62052cc2e85a514ca24bc34d85e91819182e15486631a75161e69b840f1cbd0eb62d293df1f1a36ba1c5c05313e90ace1d692aa81e714bc029c0bd015603cc34687b52b7a0acc3da95bd071624bc08d8053020a001c763438b8f6a46bcade85f1046a1684b2096592b82001c812838b1cf6090c4f6870513e10e2e2d095c485670e2c497811b020a0aca1c5c7b52b7a08d4b20995d018a001c73d42b3846a65740628df681e702f405582b301e60e2c308892f004e28dc34c8171020a182a1c5c02701ca28dc34c8235018a0e2c70284618b424c5434c8235018a59641cc87790efa37e47078ca305a60d8c700438b8d3208d406285a10be2009c1c58e7b0c3a39c452a86c30a26142473a8a5314ae5e84a3c86d10d6252a21c5c699046a0314b2c8171004e29543619785100621fc1c591ab1d1e140c3c0961509650e2e3bc877d24b23a3470f815705b2399a079c0f3004e113451b40f3804e28dc2d080e5004e03cc992941d23f6140c32940f38b42039423082352cb218042c38191004e16840728461046a59642f8813501e60c948d785030716294a079c1350e52168429886010c3a4f440798a530eea1b2c34d92592dfe055c8a3901d05b244122c3d37f081e161c3ac875d1c8e0b1c61640f3aa2208d4adb8cad1e46073424b91ff01e660c2230c2352cb216840c88601004e0e643ae840f0d7a168431887291246295c0a68a530b361a6c2868705127e10fc6b4887508c21de4b0a46bd8f021df4b1c84c3064918c62f895c10efa498a317d01f059643b21adc0ed2b390ace05e80ab004e03942d482b30be218bc310892f0a0618c435e8b31168604142c8871b015a0d6c36194068d7b02ac05e80e50c620acc317892f0bd2009c35e8c9d25ea1b645c48b8b170205d42ad46bd846a031434c86bd004e220473786d9171210645c34699804e1a62318c5f10b520acc31786210a0624bc0139325283a18c42d4941d004e17c43108503264a1b645c581a5170d1b66398888728111af611a92f507311a660568a548d2f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44dc24585152281122e229847109510d4e10e8a050c12280c288848a820f377c0f8821d018a08d4083845306a6450428a8a0486a7409485e860906a612a68a488072da1041e6ef821d0cae45040838a0283e3453c0f88e7b0a0e12a430586b103f24092358c21d0c12182c7bf914903e239ec8a782490cae114c36e8473100644da305c1f11cf6377c8a7866308a6182c7568a05005262343e787d90d8648f2305d14f0c16452410e86090fd1198e10e86578c1214aa305c60b03f612a2305c1f11cf6453c10e860b03e239ec8a784530e521d4489b45078d624502254c1f11cf6453c85e82470d6228144fd9141095e195c89b84712cd507c6283914f043a03141278663018a0984812824f210e08d43048ddf095245044ac8813105207c4062823504c240944ac88131052208c12790872aae4544c59904a8a0f141c43b821c8a0f42f48a78ddf10da57940239087043a1824060808501263ab402a9165140a20bc3f380cf09c2141c293914090db377c8a790bd204a09144ac881b0fa621b4016821d0c12031413a80970182012489b918122821bc48a895570a563ab422996048e67450437991508d5708d42e284532bd644dc28a89d0896b409485e803d0d82029c30485030d564f8c06190871b120214399915128f214acaed845309691aae30485030d82029c11a825d210e1ccc8a895570a563ab42298473011a12d689b9533248e274440985e129de20a4455822110fa1aac25a47339efe1cca443c6f722a1201e016881b0fa658144034353a04a19a4443823506a5221e0e391370cce18242958453005a5834409881b10461f4cb028ead2aae22068a88bdb209521de8a790bd0c1221dc43fc6fd228121de85e914f0a5611ecb3548738df24502435c6ff229107c60f88eac8953409425491371bbe00b44ac881b0fa621ac33686f9229121ae6ef946d08a61f12254d0251bbe116c25489d0909b00a491e94772c091f8e73d8ddf0ce6114c3f18847a04a08f46bb90868fc739ec35e8029015e1f8c3ed4729a04a09246ef8029043a1824394914108e24524b68881b0fba48f475687e9aaae1fa2394d025049219846ef8029095a1ca241fc83f100d211637a9150907f00d4418d23d0fb61f049ed904a904f580c84348038cbe087430487f30dda021c401468da2a21a34843480fa2de206c3ee923d100f1bd4401cead2aae45423fcc6a92c32075a3fbd5571d5a412c44f881303ad1fce01a93cd08391fc68a487e98dda45423f1c7d10f8b01b402b904a8f7f114c3df914f006a450425580b90fb61f5c9028829083a18a4b0195e9210d1efe01a8247095e20fc90380b88f5339ec01a90252bb2075c66b881b000a30023ccc6bd015e1d6e3ed88172c191d4e25596108ea34094257824913a11d2622c841c8e8f306c8a844619cf600d410e8609204a57640eb881b0fba122c23080b88e7f39ec01490252bb2199c394d5990171171628a85c48db7116436d471d85123ab236dc4ab0cb2584235ec089010e1c72305c6090a56450425685c58a2e297a284c67328d9041e22f845b2292041c89b4461895a12ac8a79965226d0d4e36886b31b11087650586db217a1ca4502823508c20d4c1a685c50c161af4843821d1cf6563c1378ead204a548c41688170a1211cc36c421d88c20d4c2e2860b0b4e1b6c10e92668c17281411a86db06a60d343059141044a421c10e8e7b2b1e00f41378ead29964094a91913724aa075a10ec225014e087413980352c1244da39cc2010e671bd48a444618db642f42308729818a39ec4fd8deb2bb2091caf4914e88c3377c3948e7b08c2114c11a86db217a0d4c1a68225210e17141379025005a1ccc7569591226e075c66b8813000a20a491d4733ac0a343ca9145c58be26382284c5a72282187c28485c51e66281c222953888c308d41a9834d08c213845028a03044a421c3998ead012656440609137008a10646b5892e8e670154a91808d316d1ca66ef83530052087611a834d044a421c044821d242202ba32bc0a7229e09f4257865689cb1cc4272471da6723ab236ec4ad095e450423991368db7282c1a982a5018a17c43ae878b1cf60f643c686711aee421c11e902503ee54f40fc910b1e22377c0a293c332b91b660eb91368d7b08941a946b1895a2812346c28f1d59198e8a790870d4e08d410381f9229209ec825958f0d0648b47564657a41e44da318cead113e412a308c23501850d4e1a98a0b285e0f148978fa50c2206cc5004611941a0e7c4ff460b8a26280a2dfcbb5176e144c5dd44518a2629b21a9c353130a114222bcb0315f6639c2de84568b0f29f45698ae10a5e0e7c3aa8337126114be34d8ad6894f075c81244a58d36285a251c23d1cf50d4e25284a3094e27e41fe8353225d136693685dc87fb203457c83a316150d4e4ff85a9262a27e4500835307b20a84bc58a0c86a704d46af8d61046a0ff4506834532065cec15689fd2b920d4c42496fe894f129476e44a3a85e12945808adf09462c22252c4a5076656f45808feb163d1296ade8ade89470e74967448b8a564502230d1ed0a4a4502228c1b71f4911061cf8a1287fb09fc1438285210e4544756904b183220aa1f1c6c31be50eb6b1c84c323f50e2e4b58d85046e38721acd06b11dd02ae0ba85e901fe06242f4875502ea17f401387fd1002) (q (ReplayFast.packedGroup 6 0xa3c7568087096a4f6a285cbfd096b5cf405840b7870a041c2658e7b098644dc01a84a1096a421c04480b70fb61f5c3e08829044218b43f7904a896b021400284a722a208048a48385020e132c73d84c3226e00d414788311d59129e00280850e7242f2002c385020e132c26191372bb212d40029151070a041c26595d91cf6130c89b8035094248f405b8ead01121402002c385020e132caec8e7b098644dc01a84a1094e204c40d88230fba02dc002962d20950e1685e914f070a59aa280c28f210d12ae12a828d08dd0e160428201070912a63789150870b453c85e887f229e40941c28e7b006642f412292391026206c41487dd1f8e48f4378868c870b041c262821da26e409401d914f217a091482592391026208c41486f122a208748438bc5000a58da10ec28f180e3ab20f8c029010e6234a3b80b0810b377c08390bd043a0e140f880852282122c73d802917ca128482580570dee45441478ead010e02c442987da810b08d433a81cb020e128426184cb226e39ec5f2802f0d6602148a8828f1d5a015404380b10fb61f5c90287e11b72452434480cf09c20a346474085820e132c73d84c3226e00bc26384a10dea4524825805717b6208441287d90fa602c403480852dc21d743c5953d1e2205140ff910a83e3041c1c28ddf095239ec01484a101721f6c3e087d7105207c484396030c5a309c82541f1870a041c10e8ddf03e212a473d80290942450405c87db0f821f5c25587e104ae0a3c7568055010e0f64518884d0a16033a255c8811bbd12a66ef81f12282041c245c4a109a244dc22d802f2096015c03687cd0f9e208c433841d0c4e07d20f8c1070942130c26591371cf600bc05c87db0fae1f04414904b00ae2f6c8a881f1210e580c31681f4870b377c85e914f070a39ec1238029020e128405c87d70fb61f044148fc7210e1bc48a881f1851e07c21c2d14f043a42f41c282352fe621fc04b8ddf020e128426291370de2454435c8233051a412c96191490cde07fc93c94e488c31bb48a44385a29e42f443f914f043a377c85e84612cd642f48a786f122a219bc0ff94e52096015c1c2908708de0a447568bc322c911be85e9285080a289a1c2c0970d7208cc1468385250a289a230d0bd2cd6087412a90870d4e041c85e8ddf0de245442629137005e08746ef90bd03fe0774825910b13fa015c23082911d5a587444f83310f21118685e9285080a28021a9c68923d108766ef90bd020e1284812802d043a0d4c73d95d90e7e44dc05c84c30fb61f5c8a088170f8220a4b0686270c521bdc8a88827051e3ab4b1d904a86a7409401684a1099613448a091370cce116c20e886f0faa1f1210ec21d229d07c6756805503e1087681290bd048a377c01692391026208cb19904a83e307b48254107820e11840fc846103e2107c73d86bd204a11bc8a083530952122c8a4821d047a421c1408ead0db644dc339947922a246d42718a06843b12a42379141043a1454574448b88de45041a98453204a11840f88107083e39ec35e86692bd635dc89b9087047a122a254c46f22820d4c229902503e2041c230841f1cf600cc35e8235015e1f6c40b848b226e57ac8a4865b2c15122e33384ab0fe511be81281f1020e118420f8e7b053e087430485030a56149c237848b140a27ec11e9087050235dc338934d125e53bc45788cb0e061b4c280448b820e0874304846103e214ac2399137083e39ec35e823504a2421c3fb87f922a1118685e84a92292118437f914088c312a48a4846103e219d485e8631020e1184b04913703e2122c73d84a9229242f410e8609046a20fa254c4610402041a230d0bd020e11848a084a91cf6576428891372bd621aa288d025006612ac05c84b58fb6205c25344a9a17a11848a0886b020e11848a09025043a1aac0624461a04a42f408381f1043a182425a8e7b2bb200cc230847b101e4522230c21d020e07c425a996508c244da131c15f0381041e0f88ddf020e12a420f8e7b04c64504288845303f61ac48a4426383e2041c254867504c61b44357860b2dee4c8c9ef460b820e12a410e86090cc607eca3d85ab0c151ac6653904a8c17041c10e86091f4a0aa40e045078de64502254c10703e2087481284a92282141c73d86bd0b8a114c3f191370cce1d4a283c107083e07c2254cddf204a00b408381f1083e39ec33184530fc644dc3338799047a211c84386710cd20a048a991491d5a62343e7881510ce62d438d933a883f09a40624107a17a107c8a0886b083e450485e81f10a0e377c08384a91cf6107c8a08511217a00a40f881cb046a095c30587bf210e1f5c89b808910521044b7b8c1b22a21a2468691968a23483c89b84ab08b62c3220fcddf217a041c2548e7b0052144420f914908a607c433a8631005207c410e8609046a095c305884d210e1f5c75680891052555c3a3441f88a6140c73d81f10d82087434a84712bd244dc8438deb011202bc3ed87d7240a20a4b018c1b0c52107ca778657915e232c38045119bbe12a473d80290a22041a318d4791089182e11a8257015e022484345119cf607c410e86092bd2148c8438deb011202bc3eb88291836454427786308a0f498444344a9820e07c4245c26f01890d4e10e83530a2e08721a9c5151619041e6ef90bd204a087430481072bb228141a984530f52) (ReplayFast.packedGroup 6 0x12d61238005004e12ae02d921b0545087685e914f2cd6025c85e914f0de21bf48a891410d7212d410e81ff095512d685e8235048a634425a902488c311d485e8005004e453c84397f30d4e118473d80892a25118623a90bd229e59ac23a850704ea42f41fd914f03fe101423086f11d5a0a448a8450788ea0fec2308ead0682112223ac2a907f7453c1fd9149182a11d473d83fb000a009c8a7865f0a0e421a32fd149229e1bb414191508a0f0904b93447587f60014013914f0a0e07e401e8475204a421c11f97268a0f452432f82610dda454428380c48cbf377c8a4904b204a1bb437c915122820a0c2839557210e1c0c7564461a17a0014013914f210e5fcc353961c87f70014013914f07f642f432f8e7b048e118441b82a288c3001401383fb217a412c8a7865f1cf6091c513827d0402377c37891510d12015c0ff846123d5197e1fd90bd000a009c825914f0de21bf48a891410d12071c89b865f043a08040ff8ddf23d6015c01784530e0200bc32f96050f9e1f4c4338839083a1b0c151421d838e08721fdc005004e453c0fd902507f639ec1249726894f145c52d43fba096129c99c904b229e07ec8128661040e377c11f83fa894f07ec81282071bbe00b48a786611d5a1c0c8438283049e129c8a84703847e1c0a399c89f24491ca604b8255290d1c76250852a8e07227c40989588e033ab4277852709421074b1a88648dbb08d405f46db8b92495a36cc05731151ac62e4949a8d5f04c40d646ab837a52aa346d06d220e08fc806445988b244cc22f8dd688b3116422d8dda8cc7198c8a146878d0e3fec1668ed08d0f0b2c16b8ef28c5318a489d4681a0f2405c11f912a8cc7407411f907e8c5341f411f901a82c30a343af415382c2054c2c444b583fe10121c2d2f3035902e6043850a816b011c02784dc80c702d400180b880c3038403080628087010c5fb406180c203820cfc19f037d041e6ad8d490a7a311a05bc829316502c679882451f3d02163408685208d001600280b7010a07ec8a481f91bbe041c25084b51cf61af4014904b00ae0e14261914108be02c4a3b806c870b041c2508005010a07e41c28dde896b07e46ef84a109a20e160fd9137229236e4825995f10c9021681280b7010a001408384a10cc6377c25a90870c5239ec019823d070a1f6c40b91870cb6081c8a44629a09640941448ead040e45243418629310a47e2331d025016e041c250904b0cc6450425a90870d0e39ec11e83850fb61f04b19468780ae00b425084d1226e199c22d96068cc7409405b81070942130c26591371cf6199c25a9087047a1d6c1c240b7820e0014042914f016e45242838e7b20961a0c82582891d5a0a0c84386318d4e090491645078a0e409431881f91bbd18c6825887309421314288d2c3226d141e82586830506421c11f86a7245a1c7205bc005010a02dc82544b5800a0a0c042446188a61f44c4540b7a29e07ec8128283210e08fc1448ead113e204c4ac80b687f7583440988232c65021600281070942454404283fb03f2377c23091492096141c73d86bd005212d45ed450b8052142a230c00503f60fee0429151000a041c812846107f645243188ead05021442318d02507f64524825808522a2001408384a117fa20843ec88670c5239ec35e8033016118a632d84a1099613448a0913700761d22288d087047a39ec283c4cb0a0d0fee2309025010a454400281070942412c1fd9087047a39ec26584d1228244dc05b86670076015c22d98872c590fee0838005010a4094825866922a212841408ead07f639ec35e80330a150fee08385f7000a02141408ead039a45446af8d610996130492e914109f213f4b2192eb06e61d74271912f249e0dd458c8adb07423e9458383fb064511be02a80ce88c3409423791490a221184843460b870a5524b054461810a45443548005020e128423084cb0e651446812846f2292196c0429151000a041c1408ead20962ff4410881503ae582c89b84d11cf511be8128085000a041c237851088c339ec35e84608a23421c8a882071bbe412c6598bdb1cf6208426888150db111be0028207204a00141408ead22a2377c016846f1cf648f43ed87c117fa412a237c005010a0a047568055020e132c2689141226e116c66b4461ad520e12042d151000a453c042846f08c2421c11f902503f61fc48a74461a29e144410084608a23453c8128249317e39ea237d151229e001423781fb08c111be6ef9151229e4094825846122a2453c042823f210e092473d802d0cc208d4002846f1d5a129e6608097040a442c16b94431e2111be1408004810b45448a7808508c10e160199240810b00140fd8005229e021405bc2071bbd0216812866122a22b9c8254005a17a00148a0886b016e080404240b7800a450485e886b204a0e1405b86ad020e357c6b086690d1211bcaec8d89051e1304269925d039a0dcc3ae8c8f0f1646ec8ce446fa17a041c1c280b7094211bc84384a71cf600cc05c87db0fae205c41491870c52552a253c6890942134489b89d108a65c62237c0b7070a021408384a108de39ec01980b90fb6205c3e0828f1d5a1a1c825446f9abe358426084d324ba09741b9820908dd02de0029141110e42f2002c385010a42f408384a10986132c89b8e7b006a001405b8be50402452482584a722a2))) (q (ReplayFast.packedGroup 6 0x2f42d4851103620d14a4045118f5e009c288838d072e0f643e18ae10b0e2b4a3e1c38d004e1ebc1cb879987b228343a4c2a1004e5e2c4ff45118a22122c3d78027141a0e3c1ec877d017a0a841d0813906660f4c42b92b5320e479437986ed068a445a288c7af083f04e419984a68273009c4fe40bd883e1d249578139083e11243bc877f0f5e1d241c783d905420e3419b80270c360f6c42d80bd0a22496407a95250d36280a05ec2a1066e0f6c42e88cb10b622642cf80270c0202f450686c30e62593c3a586952546281a05ec33707b6216c44c817d2b4e167c0138a6f12ca2bcca71871b125e0efc09e87650a6255f405e47518e6239fa3a4c4490f5e140220fc1390ef21ebc3838733071a0e3c1ec82a1066e009c1ed885b10ba4bf420f88cb24b203d4c0e952515b22b8434a852f0d86593c9518ada8e0f1ebc3be8027151629f454383a10e922a0c1c6838f0e0e0f6430e86c307723eaa3a4c0272c9623dc43097df233629fc1cb8a8088eb0e7c941441fa5fa226419b8027083e11d4568913d15b91cce19b8027100a5f4c5704707804e2a2c5408a7d0e620cccb9d83a12d362a0c1ea92a70aba215c2de92a1274a0ee48ab41398f5e04e41c6839707b2140431346bd878a514a316c58328a5189e0138a8b1506161e1508ebe82731ebc22b84490efa404c3bc851124b2601428083bb0271148e589933d15f5144619b80270a020e3c1ec82a107b6216c44c84c3083d140619b84a6898727f489e892e883f4bf444c802715ee107c58e44a7804e283499e89fe88af009c1e681b7264a112419b8457071e0f64150848b11d62832245c02713f111d601388eb2f52607222bc027079a161c1fe935708ad112601389e0883f1c6c0809926838b06c40e2426981ea464210ec3a3148905860b08da0838b16a472682fb290105866e98dc881ef167c19b81270fe9034628a8a54800b03dc8258161228203448a88005204a07ec3799148800b377c82580d122a22f6c41287d302c2450402b8985000a009c01684a700d90346068828901ed05866ef805701ee08740688281210e261400287e11cf61af40b091490512454465392973142130c34c4161800a009c4c28a5b0bca08743f08e7b053e377c360869503f61c1c8128a53047a11c466b913681a3412c068914901ee377c0b0914108be087465387d1083e39ea0b0cead0fd203da068cddf1d5a015407b898503f6409401681c5228205848a884e317fa20943e987e700d203440a08fa5032206ea0b0cead01ee2f440e291411bbe03dc0fd9025005a08743348055130a00140b08e7b04d251e4268913708b61f6c03641c581ee07ec812821d130a377c00287e10fc639ec8a88bd102c3009c11e972681ef058407b914110d642f20b0c21d0cd203dc8a08161217a26146ef8005004e412c37b91510916289c2808057000a009c10e82a30fae20dc41986270c5a205c414960f2a9640941378e7a81ef058485e8ddf043a412c02b80f72292083c34181c50a2257a20e2c005004e1f5c11a8e9717c903de6ef904b00ae071410e88d302c242f44c28005004e148c8a8868517b61f5c41282350fa61124359809d0da208cc26584c3098e1d7473d95d9226e11d43c580a9081a1f0c034953d01ee3c42224c2351b122f940ff84488a471ab434484ef0dd6248c3cc416182c2452485e8ddf1d5a01540028027043a412c46986ff0d061bd48a087d722a208d4288947882c3058485e8ead22a208743348ddf00aa261400280271ac2357c8258bfd0dee1a1441291410fae1f4c3f382350e92148c35986d10bee132c25c8e7b0536021c113839b06e6033c066881131d21b5c3ab8bb08a4708748438733011a132c2914161a0961a2410e86ad0cd242f46ef8ead00aa1f542098751039a1fc432892611e8646748dd81610dd51d46344821d0d5a42f40028027210e1ccc3f982351b12072c3a847f38fae18b4b0e47d5a17a1a2410e86691bbe1f5435047f1800a009c10e823504ba095c3eb82a31cf640943139837106d1fa610e87e11cf61af46ef8057043a07cc653882508a662843f384c30a47033c27085228fc708743f08e7b0d7a015c5ed88250fa61f9cc4680cf08a6138429447e18996107a3edc21d0f9a1f3c411886703ea189c20e84a128f235dc11a889f210d1f5e91381f48fab114c0028027043a11c43a491370f9a1f3c3e9802f1046219c41c963b0546189c11a841d094249823e8c4a108be015c10e81f32586209489b87d309a2622c73d448ba17a087411a828f28f2122c5f247c581be06e2288c4a1098614423a4c45308e2581401791368e670014013908717ca1cca22cc4590e911efe752823d1d451d1e3a38da28f5300bc99d47518cea54bc3a88650882b10544b647998dd20a4464747918d2212120b0c6e902e607340b0475ba6fe060a3a9d07b1dbe14f48424751ae863d0a3a4d1391bb211748984713a7621c4c8cb45bf976616fa3a3cdcb047a370a20ac0271375104e209841528a1090e64f8d0b04862fda021c0431a151cfe6f88e6f0a7a39e239ccdf1059a395a380c02b197a2fda32fd5dd23320312283d01d1ce608f483f44b5a02e41e411e8e6c895365847024475805e00a47374461837a3e7a1fdc00b002a02fa10ed04b07f611d4230821d229e42f473d84b51d5a453c85e828f0951) (q (ReplayFast.packedGroup 6 0x283439888fd01ca2814480805f0c0217c42a789e10b3e54ac49785310b42129c0be875d071e47cc28884e50e2a0efcabe9434886b0e4c21a838d072e0f644fc8a0d0e92280221ac43f072610d221fc05f0a9d10d61c68a010a022782182c15531b50bee2d49190822b46acbdd87272b4a0454b1c8e931cd64fb431940e5860a0bec304814b05f6017c8d785ef01ca3edc2d495c1004e187c28182ef14ae29742cd869b127e1c1443a829f271604d419f806719f10d660bb8af885f70bec02f80e51f6e280217dd42f05f6017c07285a92b8246bc1ac9931083d0d6628883139406281c3828a0c85f70bec182c05f27390bee1cb838d00be03947db85ef17aa1e6424542e186660e84ba7913c856710d41704269878e1d7a0afc68902b9051e38a88da826704f435e40e5826603942f7805f0a3a001c312413381ca0ecc09980e50c120e4c0a5413393c2039402f89c9000e063c49783b3140e2834055c3350dae02aa072c5ef00be039428e95c10c4a50fc2b8861881cb04cc01389eb0266009c02f80e5036e063c49785ef235e051c514968b073619dcaaa8b40828f009c304815f028e295a0afc02714a5039609980e50266009c02f91af0c120bbc52b9475028f143421f85fb0d3616740138a5d0e6224fc44c887500a61d2cc40838d0ad6209c2da965a826728044f0805f028e06dc0c785ef235e122c1778a07125e049c19b869b02663f243988a291419051e4f0814700be46bc1778a07066e185c3a88a0c828f27842f7805f235e051c1778a070d360cdc28691711452129a0a3c05f25b615cc8d7945d32620bbc5038a0d0a221c1207bc0270a4502f609a97528157167c39896ad0e3634d202fc7af00be057c1c783d9054202ac3bc8027017a019c07b833707b6216c44c92fd028e03d492c84c32f51057e02f850101ef017c0af844881570e5c1ec838d00be009c0558a0d066e009c23a89fe81570e5c1ec838d00be057c313405f8fc2182415980ab2f760becafe944700bd02ae07b892f01fe1ed41cb8a27071a1ebc3bf877d00be297452280ab14aa031434c83c50d8609a202fc05f0f6a285207bc15f0f6a27aa02fc7af00be064405e8067060a03dc39982a12b5d0c160af805f0322115c3834199804e281a02fc7b514021ebc3da860900a60e5c513877f0eda1df43bc81710322057c05e80670c0206dc4f58127033224bc2d092fb2f7657f48fd8ef108e60bec182880f00bd06662c9938d01fe3d2a0afc313017a1ed40af87af03320d6497a848a86b3009c506802713fa0ccc398802713fe0d64b2541998f5e1dfc3b6877d0ef20c4c013815f0b5202f4300883f071e0f6428889fd141a0ccc1d083d310b6226426184f524b2042c0ac910f033120fe3da87af0626009c0af80bd02720ccc50689ff0e625acc1acc08111e25614177431382be1ed430487af029628020d2c5030349057e0af838d072e531c28887af004e28344ff978b13f1057e3da8a012cc61ed405e87790efe0e341cb94c7144e057c3f98a5514ba209c1ac941e82bf20fc30e815f02aa2974989892f0a5a17a42fe87f3104e2854a0f875502ea571cc8188ef0ffa0ab443d818b062612240538ec3192120fe2d48621283a4c94281865314b920e61569902906f135413884d6906326c40138964904f29143f1c02713fd122e2458a1487c72d040138ad685df294c0138a0284d30bbc6f9405fa38a14c4041820d00be300a095c1770255071641389ea817b02f43f140c9850e514a05ec2690192182405e91c3029502f613487b5017a07141c689eb148a1df43bf87af072e297451383c505de5eec49780ab01fe031452a869907c50bb61cd957684d31ed405e8a0104d20bb2413c335146d09a605e87b514021ed405e8269142a1ebc1c681272e41203e65187c384fe0c8a134c7b5017a1f0c30d81b7142a60843d7838d02e217a452e82691489201e0b88b3c8f871ed405e87c313d520162d4948090070cbc10547f9b1963e0c16e8f2c8fef18dcab947f58eaa589a3f9c21d14b91fc6497871b146d087610e8a148fd32ad41d18a928fc702f43f0c7b514011f6ec379466819302f43da8a0101920bb630482b38f5e052a064c0bd07260324500419998d63e3c79795b50492380a064c33d019105ae14795688277166c51541338bf621e2064c393017a04cc06485ed0b4214c41c980bd0c020d340b5861d0ef21df43b6839726262224bdd8ef1144e06dc182811519da07348ff837b165232b431b819b033a066466a813b11a905ae1a680c90bda16841c980bd0c02353c3be876d072e61ecbdd8ef1144e0c14086811519da07348ff8b290142060c1e28486819303241c980bd02670e3452240c9925e17a41c980bd02ea032430e861b0c2a1df43d78397026606dc4f580ff0312200498f8695078a0c8c1768210826718040e28a15144e05d42f48591232203d40998189018a1a643fe8e672b8e1b0c53741338bd203d41598189082e2004448854081930d344978393017a1df43b6877f0f5e0e5c51380c913d629740558a55018a1a6482b40c98c0216a4c06816302d6043c182857b026656d467691ff0192317a3ebc13d2dfd121eab0848684d3571c3fe826903111f561508a7e8fa304d4bc847c38b521d122c3c2fb19a5144601382a113f50bbe17d82ef064511061d08440817b) (ReplayFast.packedGroup 6 0xcd439894592a4a24bc988860f0e2a1a5429885f5148e019c1a0812525ca168c9a6947b276255ec215878f002e006c0bc864d232e15a2291c32b0ae6642c2fa8ce123b6194414a82290a450f4617c92a911524ad41348a4307a2290c1d88a35012214ec8cf80df14790f4697695ff01960c4451e42f985f205f41e89271255e229497643d193ee0be497688a107a222a217ccc1304d227dc45088a907620f4417c485b96f624ba42cc1051a410f9e90783e684d363dc13445b78b924c0a134c60904d21edc0628fa504d218240e045018576427a220c1e3062d0ed62db8a7084d363dc134439381ea0c5a0b5c92d02d66422134c39304d207241da83470a010c162d28304843b110410e475b812a1d6a193c497064d163e2c793888d7b091c35e485780be5a62429c05f2d2521362099578829703140a54847805248f2422c0c52b9120160d88804907f4c4c54f480f818a4d22406c0c525891fee0629322862b031418a4317818a0c5a187c0c5061d0c36062830c873303141cc450989a214223f0c0c518c11f5602f98748fa303146294799818a2f1a3b3c3451e251d4628d90ea8e9f62446b34749b2162ee231ac0c52e5510c631a84308e67612c9d5470785922f32382c29f1c290d4600d83508daf03147e8412f8a6e04ba178c2f11b1d1af682a8e128c9b193455f467799865bda319c4af10d1189e02b8cf08c3f017c85a4501add6356407681cf018a04f4b439453007e15cc2c3935b035a2224a144269a55222ac3ff83b50a020d1c49c94e9027a04941348a508a0353a42804455a55222b497e8875113222ac8e688a90b3217e428b869b2622620422a4501a55222b444c88ab10fa22a495a8599076a0d1c1548731018a04f4c8581251942187c36987950e9e1d5448f8a250a023f2cadc90531491187e19182b9027a0494c85829b052a47042c386371291161e06f8173291d140628a850f01ee292c5508a4889ff1d9ca69442faa8e5b84af643d18196037c18889f087270ed406283932b950e5e14d93e105250e4e1da94e913ee27a43aa83930802228445492b528565154369950913e10e4e06282a919a109a60ba85e5018a24ec5199027031209a453780f50e4e0f449d88fca81ef145c52340c581ee03141c6c05f14150c2606f94708213124c28d91bb26ce4f4a07bc0270726031402f8a5a818b03dc98980c5004e0e5c1c6810915ca2bfc15085970bc2463ca5988af0736232c09a83090eae1cec27585870da660649da8afa86130e34062802726262bfc2cb85e1296625744068500821303dc19f81352eda042203ec5ab00f9042607b9313018a0e5c08483090cee009c150993715d50c2607b9313018a009c1eb885f25c2463c36b8b1c821303dc0628027073e189c4b9810881ef03140138397071a03dc5418ae50b320a8419b842f07b617d442f9779061103de06280f710ae47dc27f802725ae278207bc0f7018a0e5c1eb83d5066e187a07bc0f7018a0e7431986bd07b613fe42f92e101ee1d5c06280272e521ba427f8adb0a1e588a35ec39731ee009c1508ace8c670cdc01398f714f903de0628027072e0e3407b8a8315ca2c0c2cc82a1066e1cc421783db261e217c184cafb25c20c24ac98afc81ef03141cb86bd0c6603dc1cf8ac88daf03141cf910881ef463c0628027071a2a2c58e85990b2a564c19b80f7061229ba319c6330c3e638c33b46bd915222d495a88610c66592c33bc02705422bb2319c02707ae0f6c1cf83371515189e013839f073a2b8230fc0270fa910be0138a8315fe0cdc45840c5818a0e4c50040c587260e3441381750bca0e4c1cb8a270c3e1a640c587ff11560314217805f037a38448c792a90ef21dfc497935913d5187e217839309164e8c52e87d1072610bc24593a314ba1d5c493892302ea17944f592a929f222ac49787ff0312243c07a83d12edd186629e9288885f10bc1c98617924e0422217c393071a185c21784ff174110be30b85e507260e5c513805f02ea07044f592a911561ffc813818b0312248c4938a5d14aa09a405380f52a822d948e785f70e4e1fec3be85292b1a10bca2780508c2f0e4c1c688270726017c4f592a911524ad429d98ab14ad17ee2b985750d79115629680ff2432225c22a81488b7b25bc01389bc8b6b2b840138b4a8b3b35a494f95aa8ad72fd460b915a8a9f390c1248fe68a4747fcc3f947d0655144e5a4802715bd14460988349035e3f62280c10915a5139606f8a06898707047bc44b183763eba253ceeb218e14f486d4269894e24ba072c26901ca05ca253c17512f5115e07a8113278a0486090892e887f4a24523443580d63f3a1e8c5f32ef90bee73590af048e4482170c71b125d06361ce83d0822b1a6c289974723dd0396374929a80fb0cfc09a810f00fa05a202fd42f05c2009c30480530726297430482e100a61cc41cb83d9071a0e4c01380e500be295441380c50d3217ac0ba8755086a0bbc08a892f0832063474289eb18c6505c17d411581ca017c08a418d8832063221ac5f12a5235bc52b418d81fe063490c42e185c2039402f80071392063c49795bd140a2834b7a89e085c310d4072805f087e28144fc8a0d140227f41d08731066617c4192850305c2129c95383d5125e1d742de85b10b722164b9a887d0e2a58e42588786887f10d450089fd0666)))) (q (q (ReplayFast.packedGroup 6 0x1d9c22a422da31e22ac8e685e10e365a9450480f5185d08ae8c788ad113222ac8e6859704561d9c57b422b8bc204d438d96a501ea488c589832b0e5a4a220a4c9f913fe22dc50640e78a2206e4116814901ce05fc0b785c9068204d41d783950eba08ac8088225299e0a9c19d85a505ce25f48d695432ee21c5468a96bd05261cb436980cb014e169409a8341075e0494c8582a7076629ec49b98d901ba01d4c128a7300b247ac07a86953202140cc4b88d70ffa1d0c0c3855912950cee07385c906820ebc1ca9403044a0a9c87489370e91052607385c9075e0e5465f82a702910b9e09a82e6829300242d281350a22165c4508149115a1044b3f88991b5e1544396871528fe0c1a116ca0b068214440dc8135054e0ebc1ca940301ce17240bf83b3045a2832173c7490eea10446d7422d844a642c48087492d3e43a4aa18293019603740f48a0731de588a0a4c0092aea16942fa8341075204d491f83950eba08acbd294f10c2e0b9c28187750e46183c0a48fad0c7e08b42ff827504f25e5c19d854d3049185e00495750b4a17d41a083a9026a48fc1ca875d04565e94a7882e70eea1c8c30781491f5a18fc11685ff04f2029cc1280f502de2312307d58b2ae209f2173d5750bea04d491f875d04560b9c8d6934d2f961b247d6460d93c627d406c89e08bf3039c81a87b52afd159606c8a0c8a230d0482f4501b216077419197ab2c51135e1d79452832703f42cf8335032512ce76890190a7a408a252c0792d8d119e03a908c88cb01d41054457862e03b4187445595de5acc5684443a28a1eb2220c6ff1f3910fe004805287cf005c02943498c12014a19dc5d90b92135c13784d485cf1d7469f85f51b5e154c8d68509057b01341f34193a706469c0c942b1a5fe3662115c01f002a003400d814883d3143c5034149af4a08aa073c75d2a3d01ee03d943281b709f413c81e924d102b6b7596af24464672004c92f01ce05244c3892f0012039c0a480db026a0d0c1d4918f115621f448c891507121d742c68125057a22cca5a871513b6059c51d80ad05620a9c51142bd875204d41a181250766290c2f280f505ce0aa415e42e79412488c51c42bd923224541c4875d0e2a14f44ed81671476145415884b30d821b0c9d7951f14450ac648c8915014e02b4511919712f9059e2fb97cc81b7039c00483b314861cc44898917125e05241a680db13cd052600b8b7b1421040e062992481f7031415e40f7808200fc18b40e7811600261d9800881530b647584009925e00240548b7b1469036e5bd845501b502a600480a914a1036e8c788ad25fa22ac8e687ff115247dc0b8858d01fe26cc09381933242036c90c40a9801202a407380f702e2059a07bc349125e463c398858d115a21d445591cd0bca182448f891b148e10fc07b83af026a1a6c092850101f652d42a09405014e105c52485f728dd03ee09a83af148e0d2407a853d08ce019c0b4857328a5039e06280170c120cec1d78ed681b71c5c0a49929010e623401a87cd0f961ee415880e68153002400b8a12801324bc00480a92746216452140a9802e036a004c92f05ce0024054810301f504862fb87508207463c4568899018a16341d782a70ecd03ee49782e700124e8c8c7890f026a24e449d88ab0ffe0d2406281750bca1824519978508ae062c53780a70bee0ebc09291993032299cc17869b241647d473e40a9a746463c456887511561ffc1a4858d0bca115c9e28163251e019c2d58a670d36145c23284670aca1862004c01714420b9c00b8349018a24bc2c68009141e0ebcb6c82a7231e22b444c8766801304d400b8907120624144848755069205d4497858d0a5a179430485f9075e0494280918f024222a445588ad020603ec95a88550ffe21d429d942b03165e1450d86d30daa029c0548a190f8e00242fb9815233260bc50b84a5082e145c22142e7925e0b9c9d194f913ed0ce6425833885cf05d4497801729fa278a06dc859142103460878440802f036c00b82e701a2036401385f52f96265caba892326550c161dd97a485cf034400b936301a21d740be80d9002e181c2f2802701b62ca42448a5314ae57d445488833086646a06dc60f01b2009c4978a370fe24ac2068c0d901a2209a06ac0fb2f69034606d859701b2005c2f2802705ce24bc068860d11561ffcb4b922281a3034493b951102160352173c0db02ea005c29c81678a22488a06dc5e50b2e009c06c98350c1a22b443a8899115647343ff860f002e04c41a2816726d224bc173869b2d2e17d406d42e7804e03645294167868a22a495a834d0262598c1e28b8f2df214ec173919e81b716940b38169294a0c1206ac9230a1e034406a8a5701b646ea06ac5030a1e03443d98a57004a03548dd460f81b2005c01386168ad3037c291451181ea0482215c1cf03960c3a090c5e5024206221e8d69d239d0ed666683b485bf56a47c242698dda433a06cc01705be144400bc2690c12005c01381c101b22f649578a4484d3009c00b89ea81b3005c0138269146d005e609801707620e240be875d06fa0b0c160837f07a20ec41a0813d024a5e94976817d2bfe0aa42c380d909fe05cc3288fc503ce47ac60f942705f34674526401785f20f442f2826901fa2f6495488ad11561ffc41d92fd113204f41d886070c12247c48d8a511aa2) (q (ReplayFast.packedGroup 6 0x1841dc817a80c3018409a931300c60d0c116810b075e3cd2116c343026a4cfc1f4812480c714c42d2813500c64f5c2e680610c7e17d4612822d04d21e2c133842884d308b429885a5026a018c9eb8c250f0214c42d281351ac24f5a116c5310b4a04d403193d7184a173403085f50f1a17046c886010c0e114c1cc823504ca09346058d030d4e18cc6b8854d09cd05ee09a812480c7018439e8641026a4c4c1a281250652018c1f48a3f267d018e03082a5068a1cf409a8329024a018432080d90b4a4c4c2fa8531107e3454b3c82872dce0b1c2a985512e8a554c078820728c615f4031805f07b24dfcadb876f0999018e3209313068a1cf409a83291a2a5b9c03181248293125c65640bd8e7a1904195832906be5b9a030c34500c21cf409a832b0c824c4c194835f2dce4cfc1ef805f00c5018609a85a50a62018441f8345017a1a2c10640bd8e7a04d429885a506520cacaa686010c0a02f4106869d18ea14a46be83af0f6d02f66648bd318220db492e40618e7a190409a93130bea052403091ad0aa65b9cc134061829202442fa80610b9a0f92031c3c509cd018629885a5026a1a2c03083450419018629885a5026a1cf42c486912a9a0d14092806304aa0a5c04983c500c1018e2d281350a621a2c1a2873d065204942c4869127ae0524048867f01b217d413c836d05ee0f1405e95530942139c031861d02f608b486590d30dde4352116c22d0df21bcc86c422d84d243320bdc17b22da1bdc37e917a82f71bec37a86ff22e5018e0488235287e140c30f80630fde626c82640639042208c3ec883302f60a8c013806282f73a3c74586ed1d2105262d28531026a553439e867f01b217d436781492bd209bc1a2822d06521dd40bd93d70d16554c18385250f5505ee04882350c0e18046058d0319be0224c49834d05ee139a0a4c6cf0122036409a85a50bea14c40a4825d057a36bc0bd931c857b052436780d9026a16942fa85310eea1dbc6b0918927ae4614aa941498d9e09cc0a4822d8d9e024409a85a50bea14c42a98daf057a05ee9eb85cd184a1e2a0a4c0d90bea1dd43b78d610b4a14c409a954d222a1cf4322864327ae16242ee9553089e02849a240d98bea04d41a28450815302a475c407b86820524004817b01b201ec30483af035a06e4003822d130905260bd80d90c1205240dc81ad875e0aa42048402829303641d9807b012204d40a483af055204942ef85e1035a24ba0bdc091076628cc04880d900f627ec00482a9075e0c8c0bd8a24835b20fc291417b8bca1d5445b88a111524ad429d942b164e1b4c301829b052a035c8ff987f17de2ca206cc3b1027a01ec06c81ad02f60244154839681b30be406c80cb09ca165c2878311258d10262d9840885f30ecc2b242c18d720a6a0cac2d31e5d02c61ff80b080f70ea4a7f82a900f60d041d483890eba14bc30484032afe06e41be813d032a0b0409282f925da5e94aff84ff0b0e05cc0f3865085f318241c483410752100c0dc957f13fa1d741c483a906fa0b041a083a9027a04940ca84032f4a57fc1058c1f09fe05cc887869f05f101ee1d4852f07120d042b48091107e24bc4fe918f115a226445591cd0eba0c8cb4f82c11a2a1cb42c696a50e3603d43a192232e8a6094af1807a8ad30aa41d483890a5e02444fd8341026a0494048820b1356307c04097192bd9157625786e28a5f0d041d48389002e18242978ed68ab30b647ea452f80120aa41a181350bea024441f83a9024a148e2d283430416307c04095f288a3169422840b181620ed2288c24120c11406af6926514f1135e53c95ed012e08ccc3f86df2e5111567a08fcf04923842228c1112e9510460298af4872b1ec4029433b8be636ba173c5e519090a9e28b9832845717142288a64835f06bc06d82e6835f17dc36796b505cd039e2e985cd0d164ec206dc01d0022030425b40ad80a62782055ca05002e29b2048c39506823fbc28880ad035e17e41ca8341299e0a9c11583b132160c8c04896af057202ac00981732e02161cb46884c81570c8c15c968703ba04f41958737024a642c3a480e70b760cec06d9301275e4e12048c13d06820ec419587370af20c8c09282a70c0e0ecc04896e70036008c0bc919f01be148c497841100a62c7c57a80ab162d10460298a8885cf4ec4ac042c585720c8a115c0ad07620d0409e81250a2206bc2fc8395299e0a9c06c990b03221834480822b121e1d2406d832309ae0774b5780e7057215cc19d85bb23ea4becbce422b81b224041d8813d024a181c1d989fd2ff624bc29883230122006c07682c502f215a48cf40e7921e642c28086c90c6902b628881b901ce08ac173813506820ebc09283b3015a014a19dc5bb062d02b605681552d0d0b9e1a083af072a533c11680088457039c1d78395054e14440dc83b304562b7c5808b1f27ba157419d82e715e90cee9ee855d2b8e235c3b342e7ade21a5434d805901022c42115c3af072a0d04a67822b125e08b62d293130bea04d4092990b06465be4195802301da0b14078857f0aa633842a892230ed219445948495001e5002115c3af054e0d041d98511072a08ac1168731231e22b444c88a9256a17842cb88b705ce463c4568899115647342cb871b2d4a1d0c07a92230a5d08b68c788ad113222a495a8597075e0a9c1ca822d05cf) (ReplayFast.packedGroup 6 0x21b600498d882cf00240b3412180120482243c009090d1c4e00487128cbf002432f438580120e122b1c0090ac50bf600482fc90d70024a0a4869801258c242ec0091ebd0536004814c8b5f00242d74431801210c242cc0092f11076e00481da90a30024771484b8012336241dc00929211d7e004875e90670024922474980121d22406c00929911fd600497428fdf002497947ed801250ca3e5c0092edd1b5e00486d68f8f00247c84635801218d23dcc0092dc91ece0048fc48f5700248d247678012516a3a8c00924611a7e004869e8dbf00249d846d580124ca2368c0091f591af600491d88d7700248cc46518012465a327c0090ca1009600480248a9f619cc16823f0a9d192ead8834f059e3bda324c1170236013497d4225844a0ec2322c2c900a5190e5a1802715b118f65d28ba70a1a2eb2115c22b223118ee0dd95f8815302a431d82d7166918ee7c982dd1e5d02a60548ec48c6718cc8ba8cb48c670b2c16c8d2c8c3f351465d82cb1a6515667ca85591e81186630c8e6905a6395230cc2cb05b2396a30bc5790afe493a307c07b15e9136668893c91881128e21984d887d70fac83a82cb20d10fae16c82d320c50f761f583dd01220ec430784a32049183e1ee990e8c1b31542ef823b04823392171c2e31ed117fe16a8f928bf317e469180c70a7a349a2fcc23b04824d4a2e3c5c70bbe0b3435e8eda8bbf2dcc71945c79a1208ec12082cd1c8917166d382471ba117062e28c548b7731542e082cd0b7516362c685c721ca0b5488f45cd818a31622e3c58d05b60b3487c45c58b820b3c86d8e8d047242522e0d0a11cb208e483345bd812216cc1d845bb9a123b822c6cf1f1dea0b3c77e407f812201fc1d8456985b656c22a8c0910aa20ec22b2c5651d9113e627c8fe48acb3b4c1208de68aa3159456544f9a062090471044b7992632c411d8c96882b32a465585dc87ef3254a428be6876f0fdc68f4381a00240ac167900e86f3031464099152d8906b61a08091000e06b41d843058d763572134d66704d2143c5364269acce29a20bdc05f25a905ce81b82471c49031e82c8e3a80c705cc0638063132205ec4a2833512be005caae897682f705cc063806302f6031c0b9897700c626444af8b7b114226dc45587ff060a1c54b318268860b5e7c2a94269818e05cc0318609137e09a44af88a1115a22642cb94e3065e0ee4c8542f98b320cc4af741af9eca3d0411e8e10831b3d047c282d31fa9036e3be8d1e818f009c47e4063896e008400881af004e05cc0318305127a0cc402f811701b61d5c3d7947527de4f1c4a9895b07360be4b60818d12d20a7c0634305acc6036a17cc1cd039e05bc0bb838112b506be0b9892281b705cc1bc83b7035e12dc06d8027060a254c17c92a512790be6013895302e6018c14f805f0396073c19991e30e2a0be20c6c33103190a9615283b0860b05cc031802700be0a7c182895b06664eca1dbc173076d06be0b981af076f26fc0138970835f12dc0b981af06f3014c4af41af839a073c02f839b06f2009c1cf895a835326640d440db835e05cc32781cd039618f40e78063082a017c13a80db21de1dd439580c780be0f84008801d1c8e031a06dc05f07c2072c0e682750c9618f4724885123f6132c06d86d0835f12dc02f83e10396073413a8601039e17c427c83b714b21dbc2a888510b4206bc20745518396073c34344f982e6018c02f81cb039a34641d885f1039e06bc52c44b782e61052063c0db018d06be00481cb039a09d432786450c7a1dd40d743e1839a072c25b9547076109d613a8a7907610ede03181738012192c0108173076e0fcc008801d0c7a193c1f08fac876f0024325802102e60edc1f78011003a18f432783dd1f590ede04895dd039602441d881cd0ad505ce0e680910762072c154954701225772061c5c72ad502fe00481cd2a0d01ce857907704764482011cb8d004e2bd2004c56900f6002200fd31300a500262b48009126d00660de8ca28027132c254400992a2004c01380bf0b1a154400485bd12f227044dc93a316f6269cb9789928013004c05f8009126d004e05f858d0aa2004c011801f003225cc039895512de17842cb88b7231e2574456807b113225841f283b6817f05cc05f851d0ad224ac3da80c288273ecc30e9168817f13e4209828f051215a402f8013003e02441d887b5017e37aa200d8e514f21004a55458d8ad216342dd8017126d16ee03d896e8b1b15a404883b102e6004c3248023003e18ec00c85f10f6a06cc3f6862518be147436884348afb161c8d945518eae5d5c0b940c38be2017c25080130c92007c31d80910da2030c3c68d7930fe0aa42a845699202009c493456587ea328a2a8c0910762004c31d8279159603140f54279973209e41d8452f9fd23fd416a8eca84bb09749f1452589964b6a231c06b1f3e3d6c2318f6a84f709ecadb83b08a47125490e84d4858b0cf4162445187722032214cf7d0ef21026c528f4087cb1cc499843df8772049495643d9867a04f41e2949103c603dc10843c38df644721d8c3d913f6009c513807b14610e5e1d187f5283d0d0e3ab939f27690c460e081aa860f08bcb0b416b878605aa17ccc292a410af65d48027162909a64df89bb12be269400b93a312ed08b62fa970c82f7005c4af40639322009c4ab4061868a))) (q (ReplayFast.packedGroup 6 0x9641f586a70cc21284001917684bb0b2c16c832f0c665b5c3878b950f0a338c122823721f241a412e915924ba0dac9274785adae0b2c16c878507ea3e0a3c2c2d905965b5c1978ecd0e1e18cc16483990eba1c4ca39823f0e6e41a43bf836924120a0c2ee84bb21fa1bbc87a47378f0e4d942fa89148e270cbc366470f85960b64b6b832f0a32092406d90f88c33186416c82cb1a5d186665b82cf1935146630c85188d9b036c52c422180b6522a001c8bf118220a440b918700060882328c1710bca4a3401142df85be3e52297c02300be009c4a28adf14fa4acc49745199c2e0b3c71044c782aa070220cc92f14a6106452a447b8f3a008a23cc52f08f23b941698eec88f30b4464c41a78636273418c81a6888f1fe46b68ec4832b3e4c0ca8f7a863f1c3cb7342719f7e3e2c16c8f3684db131c8ea40d38d9e034a133c05f1949096e28c8eee8353102401141a182ae0632072c1a92016068487f40d381a6039413680c500c6008c02f87810d9a1df48bc87b90e26096c373852684b7008c13680d30f021df406280630d9a1ee438980e522f2017c12d8693088e14aa12dc02304da039406987810efa45e468f80c500c61b3412d827104ce024418f86510e6e1c4a18fc05f2fce0a5c18f852b179611ec23c8c8d27ae00ac66e8d93181232e46598bdc81a7034c072825b04da099c01187810efa156418c8293052a1df402f86c9aaae3f02069c0d30c87017c04881bc882b37fc7a041a3a05a3c6416890f683430b7477c40d38c0e039412d826d04ce0314031805f071e1b343be86c910d2190c06f80d30a4e127c20a81a302f206843c282c70c8259323c2c7b90659190e12d8267078a0a4a20ac7850ee61e0401180c5282210cc2ee84151a4a0b4c6bd42bd8daa52ba072c09101ca256c15e838f0d9e28140138017173a2eac9d18642857b256c02f80910d9e0af24adc0e50a2a052c1c640e58efa03924abca5b0a1e295a4aac023130e24ba072c6cd018a018c072463d80be18f44a2805f12ae25542868b5092af145c2878b4e92ab017c5ab89451759254e62d8c3505a231a24a5c2a91295254602f8a1f128a296a4a5c26500d609941cc836305061ca4011805f2e921edc2044949a0e2446c1208e64928b042c011894530aa11224a2c10b00465cec013893dacc628323f1d84d0651042e085966302160d140c883cd0046017c3db8333037a3e52085c7e30216017c42fc0271415042e011844906625f440138a0d071e009c01182a128be217c97096230e765b6c0f4407f82160092011c93d00be031403f8022927b031449e807b146d250e02f9318927b009c06289fc92772e7c0138b00927305f43c0893787760dfa499d5e10c2517e669190db04823942253c5f9094d1d9e31f84950ecd228e349864e909b23a426a45879cba37dc16a8e92890f3bbc85282d521c1094609e85ed0a620f14243883b0b0e21642ed85b7275e187442682510d5a51ac375425185360a7447d8250846b08d44514931846a2b8a2e6c2350b990de611a837889af08d454b43b1846a135a116c22d076110be11a842e832f08d40cb4501846a1402496c2351ec121b643683b0812302441d84109846a042241bc8370761053e11a814e8e271c4c1d8492b846a57721fdc23507f5197e11a865e8eb708d43ad4327846a0c9a41fc235107d249e11a9442881f08d4207491f846a5962018c0310761212642483b0923b550c1d8491ba6d60ec248cd1250761245e11a9412922b08d459b4913846a422a488c23514d5243611a95b4921708d48444909846a3c5a483c235290d241611a8eb2920734e41d844f5846a13d2480c23526fd0d4611a835086f708d41bd48fb846a63a247cc235135523d611a96e091e708d44ec47498e920ec2476c235329123ae11a9478843308d410c42af846a0aba474c23527bd239e11a94e491cb63841d848df846a634246ec23530fd236e11a8e1891ab08d4a9d47c78f8e0ec2469c2351ee92346b4383b08c6b18d41d848cfad5e0ec2466c2352d89232611a96ee918f08d49f147b98f720ec2462c2352d01230e11a95b2917b08d4a5848b9846a54f2459c23524d522c611a91fe914f08d446146518ca20ec2364c6c9076109b613683b084df09bc1d841df83be0ec20f5c23503d5099e13383b084bf097c1d8427184e20ec2135c26b07610e3e1c783b084ab09541d8425984b20ec2130c2610761099613283b084b7096c1d8425784ae0ec2129c2530761092e12583b084a309441d8424f849e0ec2114c2290761093612683b083bb07741d84233846a08ca13ec27d076109de13b83b08d9b1b341d841e183c20ec2139c27307610e6611a8398914b34fc1d846cf8d9e0ec2451d4430fc2439c2f99188912f0bd4179873e912b36041d84891a38e1eda2aac0910762155443d488b8056342c11b8c9e874b0e9404b8274911317c43c74505a1661d4c11d85052269221e5e48af491030adc187487fa20e1d048a1473f987a42cc39f82391dbe14f483d487b90ee24ba2d9c00701220ec42d98f5490f301ac79d43eb87d63f6c7f282cf1fb902de41180b690ef42cc39f82471e1644d429e914c90eb024443983b0872f05dc1cb48739f3e3cc41228f6a90df0fe451643df8d72193a004c00907bd0f6600483d8860f002418340e78012039a06ec00901b9) (q (ReplayFast.packedGroup 6 0x22fc040807903fa00ac05f82b50d2609bc4a9c5d50af60a34ae8840292a303140fd88bf00561a7415a48eb818a1d0423e84cb12a207ec47545339aa614cc685495188fa132c06287410aee15b424181f911d71ca42e348df805622fe5fb82391a15225e2988c77190e654c61a47418ba2170c3a086cf09b91d060e585370aee15ec2b6886d0e8201dc241889703fe474a44bc5310a6e0774ace474184d6024423e86598a4210760e08c6e84df070463b84a1039614c429b80410402046463c8c350cb200e420e886510521d0444b826f0e520984aad8c7b005631948b28c0e912f17442e184dd01a631ba3a0c5d10b860fa426e8c6f018a233223ec5770ada11fc100847c87f314c4c1143e987f20fa4a9780c518dd0fe662d8c6f00461f841cc8953186a0d8c16e806b190e1e0463d43e98e5201ac63d4295818a225c1394129812206b409488df117e0a541f683e91bd50a56154809102520fe4475829487f319d409488df117e0244154827307f215aa094c8df000e04a2359ccb919761772094c8df0d6622fc04895e9319a19a433882a9012238c485b87412bb20ffc09449159ff2326c00148df8122237caf481ad117e0aa41d548ed875602421a3c091068e07aa39fc27301225634027804b0e7e24ba46fc09105524e4245fd95101212226475829690df0bacb73486b8e7a4f94349484d919a213241ac75b249d200e4018775055202442de888b04e6304440187b9055209cc3bd80450965206e3bd921d319a1d4e3b5924e896709ccb648273012224bc21d90b30ea608dc25948038552024443782748ff3441c1208e5e8fbf11746dc802f32e514f617996e68a1f31dc61a853d190d1436287850d0a2e2e5a287cb930a1e2e420f4c1e914151efe3df8de28f73654436e84d30ed646223d2c13915e113fe35984fe8e671ccc6c44785899665423b3c13900a62bc2399d7f32a5e37aa389c07b08211c3e6c488e71bd51c1633888688ddf46a497641f58f4a07d2366c6370ecd182e11e860a817b031405e4307839a0c1a361c2c918990ed61da98648aa3154413d437986f2034a193c327012110c631c843084bb073412e46bd80be22222e6c5cd04a503461a580d08c7f2b2c13b44ff91be0242139d54704e510ae215806285870ee4bd286bd06fa13fc161864e822b114c08a45af8b4e16ba1a8c53706a10bf63ab82fc88630044218427dabda09f2319c4d500921b722e3c02b1a1608ec6a945c582320c522dfc1cd0c7e191c35987328b770bcc464456fa312241a28cc05f149a296408d80ed2b05142e0158d53047e327a12bc8f504ad126602b927317b50bee28582fb065e0314484802311721e0424c85190b7512663c187790ee21e0428582fb065e23b4062805f117219e40e5870d114e27341af91f10a6213d4b98856f0aea5334092864f10d612642df96b88a17142c17d851991da00348b1832f06460d841d783988a171b0417d832f018a242401188b90cf2171c453835f09be13d48f841f383e620943e9805708ba01b2255cdcf218e40fc6fa90d285f71de43c080c5121223b402082fb03fe142c86e8519018a242447680410f020bec0ff87790a1623a486b84ab21911466062890911da01043c082fb03fe1de46e8850b8a1617146f0450b818a23a42858e8f209e45f46fa916a8a17091c7458e85048e14263dd8e2e898f1eec5f544b9977e2f042ee44ad90ce1ea2255c7bb20810fae721823b1d1d0bee3bc80c512121e0417d43df97e6341c69e4173854202ca063c23b02e6031c71e87bb1b390ede0de8cfc860b05f41cc425d8d120f7a06dc23532a102ce52d80171401000e1978ecd059202cc06d80032dae097418280032dae0cbc7668f2d0703017c263430580060edc182825d2dad0c161db832f00060c141c080b31d9a5b5c16483990eba0fac3898235200a568c14186ef200d0fae19799510a321a641998a00876f0cbc0598ecd0592036e06d892732a2439c618809725ca0cec2848ef681b70cbc05980032dae036c703430580060cbc1648ecd016612b428c8305076e1c4c80282a90d321b0c50243b787d60cbc70386b32dd26332182c2c9065e3b3405984ad0956000c18284a11b823a841978519010e5b5c02f85f7076e1b341cc95a306d60d841b482831bde258c7eb900730e6122c4a889550a150edeb6b832f076d0c16164832f2dae18cc76680b3095a000c1828e0722b212e4a08465d86d62372256c92732a2439c61884c5067512ae059832f09560cbc32e8ce3016612b404e96d70e0a0aac47a465d81660a04256c32f07d612ae5ca88bc87d70cbc36695a284bb0fd479640b380065b5c02f832f1d9a02cc28c82651006024412e40b3800640240598741200509762638f2c81670cbc00196d701a64014255825d07d6022405382770cba02cc01484ac8cbb0cbc00196d701a64014255825d07d61a9c804865d0fbe1f2436244ad840e3702255cecd094212bc2568fff237e0e0212ec32f2dae0934671800301a640143789007051e3a841468ffd1fae0f3c2554003adae0cbc16c82cb04ba034ca39866100061464019870f20d2093467186f12c1643f440d8815051e1f7441a8ea9247a009c151470f865e1464b6b80d3143a51ca001c2d905965b5c1978003172a18cc87f876d0efe46240604003adae09740699473065e) (ReplayFast.packedGroup 6 0x248c40792a911561ffc48787c70f965e143658a54821728043c980170216126e3228a3682172804059849b094a181c2fa85310216131c413817d0eba48744698894898f496408689232c720134303810b0f260d3412844a5a5ca29542f5892324b258e402685f5021646b43c78a450bae05d425c855b021a15f452b449b81662804252849b09731e4c1f3449b821617d48d6892324b258e402686070f26126a252c92324b258e402680170c0e14c40858793299612f4b218645146e126e0868250890b4abc522853b237a295a241c77504f911f635d878c88931ebcb61443baace0e44990832c81bb037424d421d843a30ac3f9442f8f1a1d7446e441d92b610ca205c1bf0951101e0de84a887cb0cfc18742bd839a08c415e43df86c60e621bdc4a306f50eee87d82d51e410e8e0858a5c86bf017c0de4161821629740138a0c80ef33b44a48c5500ee07e40b0407786be01dc7148241207101de1af87bb18aa33b41d1824120de01dc83643a398aa33b47318e3500ee1fe21afcc5519da399c88381f900ee0584888845d194e410a1a3c1b7070d0c2e8a192c322690ba6217888b10690b9e3439704856b18143ab855e82771ae43568274815b0ad405683b313ed02b64f0802713d602b43da813a815b278401389eb015a04ee03d89f4815b1cc405689e90eba0b9c4f0802713d617c431286232a2a05ec6bc858b13da1c54094869b0a3a1d0c44289f0815b0b9c4f0802713d602b44f1810b0eaa4e8c1d189f50be254544f6813b065e102a173c9e1004e27ac05689e3021606e43da85610f26278401389eb015a06e430486450116279a056c79305ce27d422489eb03661ed420380ac85cf005c4f042b5889227aa0c5c05d0049042e15a82e7021601ec02f81c1255e122c4a289eb0ca22802085c2e7056a042c00b85e5018a018c011805f00f6122c0de8171130e0e3c4978061107e1d9445088ab0ffe4f140c580f5014e1a642a986bb0ef21152085c10b056a01ec500410b85ce0d3408583cd0916009c97684e5056a0b9c1a6810b079a122c97680cb077604c40be80c500c62a8c49780d92aea20ea173c2e905ce209a17fd66507c90b9e17482e70046017cb9d80b285cf0ba4011821d05ce5cec50a42e78eaa0ad44a282e714010ba603d82b580be1e4c0a58a0a851705dc3aa889b2d6507860f088ff00f6009c492426f827a0c420f0c1e1124a009c47f41e1926a1ed402f8984835b01d4012411d823a14c4497411d8a6214dc08e81ad023a14c4021920b03c209bc17a810684df047421981e103ee14c4021920b039617542bd81070cf200220f0c11d03ee15e42bd80c506be0caa0d6c04b05e6047a08ec1f7154d01e62ea85d30ba2170c5fd84b9098e2ffa03bc0c511d2097a021c0790a6e14c402180c500ee013c474811f0a6a0e3c16396f704d6034c17480910046017c33d81cb0ba61cac48c87410f6e4514c9a40798a6e14c402180c500ee013c474811f0a6a0e3c163825f0046310468282d51a2e1de468d404383c2010c03c80770cf614d40d6407980ee14c433d853503ba1caa021c1e100ee14c4b7b81cb0ba214dc2b6804300f21b3c65684a510d901e62bb856d090a09bc03b804f0a625bdc33d81cb0ba214d429b85790b8607e403c8081023a02fc39485bf09b6193c3ba869325b6254c20e404383c201dc239826f0af60a2c18591d300ee14c4b7b84c50a42010c154841c851714c403b867b304509be29885352bad07860f081ff00ee013c33d81e1068e14c4b7b85770ada09bc474834b03fa196424241e18ba6170c3c781e10a6201dc2bb85790ada19dc137811d056a1a8c349426f80ee14c4b7b85d311490786553853100ee14d429b85770ada078429e82c704de19dc21d804284df14dc553853503c20b1c03b804f0af215ec174826f04aa135cc2b828b28a509be0fd85c70a6e2a9c29a81e103ba0b1a0f0c0770a625bdc2e982b711d222920d6c69d03f6047415a825d0a650476298802b0b8e10ec45f407780ee047417f82f3154d04760f081ad023a654413041e1835a07840238077018a047413785c7122e19d4444426f83ba01da0f0c11d2bc906b603b80430ada15dc23e807703f2010e062804280ef14c40f0826f19f606b4020807711aa23340fe80a5004621ea052c3df12a223ac5f082db180901de0e581e1035a01042418253155a017c0488cfb0baa174429b857b12ba01dc01280a5112e2f2c42c81bc92bb02440e08896890714d4298953712b906b667d81ad112e15b42bb84830cde0fe24aeccfb12b906b62b68577090619bc29a85310e5633ec0d6895d8a62041c497495b8baa174c49b47e3ae521eda0d6c56d0aee120c23f8cfb03c2017c0d687e286bf0d7c21947e3812215ec0ff91d3038106b633785790af607ac76a81ad0fc60e624a8c3df18a20b6c6c548eb8d82091c1ef8c4105b6345a3a0cc511b160b54694426f8aee15b4137447d83f6120a137c1fb03f2120a0f0d52f023a14d4298995104d6078439585d30b861e3a08ec1cb0a6214dc2bb856d0e8209bc23e80472a5e2424473866f09065b540fc8081004a047404b802b125e2db411d84d888fb09bc3a081cb0ba214d42bb85c30ada1374466804109061b1c34f426f8e8211f429084530ba214dc2bb85790b8615b406288eb09ba2544241804103f2))))) (q (q (q (ReplayFast.packedGroup 6 0x339411d8d650bbd031e0638e5b059a39a2063c2db05aa395201cc0c511d20bec0118147018e342411d8e831d1a00e416d8c5503fa369471681f303fe3a22063c2fb028e031447480231c7e348c6f482db18aa07f40ff80c6828f008c11c8247028d05ce226802282cf008c02f8b4910b62b520a3c2c9212a059c770890b21225a0c4748147211d059e16488e9211e0b6c839814783fa373401a81ff212207cc81e41439c8208fc746401987321d74062805f0c0a059c0fb81430032036c0b981bd1296051c7e6417387320f0402f90c305121cec8e3401982ce07dc02f8019060a05c61a2817082871de40a141678732059c3bc927082cf18141cc875d00be059c0b981bd145a0fa4488890682e70e643ae816732a217dc30280c501b6008c02f90c3060a024c45e8171120e01246d795b1071605cc16e99531fe1059e02f83b7060a059c0b8c05f03824e5a0b3c39900be0edc062863f11d220fc9e0815702e6129c497414780d6008c062887919460b7406d8ec082870d1402f81c10869027604e80930c7d04b63008bf082431eacbac40a18142479a08ac297241a0a4a030c7230e3e0184327402180420d041cc87790f02017c1818063054a048412982292cba14c439185490e3e0d1408a803f041e097434f98c7194a181c3eb4121860659740108341073215243c082a50f0624741a281158e3e1524391853100420d041cc82a50f061de43c0805f0606018c618986f0f564c641338f79191a3f3c37d86f11f923f4cb7f86b50d3d0086181811521ce00840ab838f1172249c090412b9b2234741228cba82431de43c08455071d045618180630ef21c8c38f802102ae0e3c3c080610c9e08c421a4021871e22e43bc87810f0635e402f830300c6046c29887230e3e0ee4010924b022a0c1498c411584ce1152010c0eb01d203b41968d830afe2172008c1cf002200842e240dd8542019a06cd0a7059e427206ac1cb039a09d2047d7390bb901f68d887a70d5a1b52033c067125e007c52d8a5d0746248c50080b3037a179450a88b7148a050cacb85970b4a22b444c81350bea1d7406c8c330e2a1c8ca71832f08ce1d44004406780ce28dc00f8a5b231e22ac8e693691401019e0a1801f14b6178452e9341148a22dc0598a14803f019c00f892e80cf050c500860900ce01f424d40678a72023c4878066811f0d24500407d8b4e248c09a808f14ae048400f808f14ae111428f807d0b4e0204a22408f8166285452e8a01003e24bc2f485910a5a0cfc2fe89231242078408a8a550bde14840478851148a0a2c9ee95c709121234247812d111a135420b84250a7e150438a87170e321af406a867f0dbd023e2f8808f0e4e1dd40a1892f17aa54a48d78a1514ae045452a408f811e050c52a9821262602cc50a807d2fee045406e8a56822b2974095968f148903760409732811f02cc50a81430b4e18048d786c70ed6297449181350dae4f5c021888107ca20e4522406782860cfc50080b3142a05c449785e900ce16442968a5d0bfa0e8c491892103c2294c34d80dd148a298c14593dd2c4a571c38a87170e3212240478567025a21c43fe858f14aa04540a386cf0d7619fc0c48397043603520a3c5f10f121874a2541158be21b2c3c4861d0862524c26a80a724160e4c0c340dd8286280452e8731022a0cfc15b884514ba050c09a8a010e62045415b8d832cee1d7403385f10746248c0a384390d420374209861d08fa106206ec6a101b9051e09a85a919b5045649785e9146e1fc4082854281bb1d74529869b125e164452e87310746248c32780dd0e861c548d681670d82295420c8114803f050c304801f1401037652e8923113224fc52b86e101b9050e05984c7015a28540a1892f0c1229743988a0126a229140a3817f2e5e02cc50a8a01015a28dc0e288412b05051e1dc92c10935050e52e873126a213945224067828e29742d485f12ec2140c0a18a5503b628dc3a2928f00ce03d4447818e83b760440c7d37b05dd051e3048a013042014a0a1c5a9283a4c9432940b38166050c1588a5d140212e449181da8287051c52282b1028602ca0a3c2b11402005ca74849a8217042c1588a5c8217280408584b88287050c50080ad14ba0bb4b5f8a150972042c49784d70909050e50080ad14ba17c40a39515031e24bc07f96bf142a12e41848ec72b9a509c19e8dbf02863e520a3ca5d015a06dc0e08a0109720e8c49185f10612042c091892f099e23bca0f839b067a049416281470f1616dc1ec95050dbd0bb60db8533038202b430e8a5d140212e43aa8731021624bc26788ef283e0bb43ca4533815a295c52e8a01097214ec47784cf021624ba272ca5d0e62049ca16972f146d131e05684a514b628040598a1510220e6cc2f9495146d0726056892f039228dc9ca8a15056350bc05941c9815a24bc07f85e9285e296c05984a50392285440882b107360cbc9c34309869a129405684c714ba5afc50a810b061224ba26bc4cf11dd042e393810a86130d3425284c714ba02b407f85e90a5a5afc50a87310eaa17f40ba859f099e062447787eb0ffa515442a8a5709120c22263c0ad0f5e1d5c3ea87fb0e2a2dba252c0ad1402296c0598a15094a53e449744a59402291452d80ad0166285409384c70bca22dc2528a5c898f02b451b81c52ab112963ab85f502ea) (q (ReplayFast.packedGroup 6 0x1fc08d80c70a7215342a481710d16114c8ce407f8046010c077838f02220bdc05e82650fc2187c3c1877123120314031812f08ca01fa097c0ef017a1f840218023071e044417b861f0f061dc48c482650cd60314395959d0c821c2c075820b2a2e056c0408b25025d02f605e824d0086008c077838f02220bdc30f87710f06034c0628063041600fcc4880a10fde05b40128075022d05b606282f70ee21e0c03180eb02da0ca205ec0c5071e03bc08882f7017a04fea3283e6817b034c13b8043004603bc1c7811105ee187c3c18091017a405489090771cd6198430584a10d6e59ea05ec20705ee19ac06280630046031c09e8ded017a0ca4191966d233a1c2c4198285033a04fc39586b5093a01fa088c38f01de034c04880430046031402f8d1f063e5b9c38887870bea046ca1c811082e705cc0ba880682e70d6456a416d8cd615e40b68832822306f42ac407f822201fa0b8d015248e444a0afc1bb05bd03be02180231e4a02440af89cd0cd6031406980430f062394386872b08660b1c07781710046017c31d80d302be010c33580c50f062394386809100be27343958433058e03bc98c81718f060314031805f00c255442d281692bd61b3430384e682bf010c23d414389f2050c11e8249212902a65858af9072e2b52021c18f015216f402f87b70eae010c18c84ea81d3008c080892e8087010c2de877d00be1dfc06287b70eae063c12f838f086630940548173040a028434486a108a61e843bc86e902e2176407881832cc60c6c0af80e908d620dc0e082691d7a3ec479b8fbd2e123efa0b8c5bd00be097c1c7877d008602a40b982050ef2063c3db87a10dd21dfc062875708663094050879f0d121a8497281710c7e0a3cb31831b27b203a4236846b046105c6062805f071e10cc3db87570efe30942ee835b22be12fc0b8823180be06f410d892f046263147d8425f8b7a017c3db877d031e02a41cc83630031065697282b481d3046c0ca825f0a624bec074846a826f008c02f82b281531de42de8043031e017c15e87b7015204dcbb642ed92762c7cb9d8b088143462405041498c0e052215ec5bd02e6017c350868929821eda054c0c5032a16ac054425f832a1d82050c0a104ed057e30387b72486057ca3041dfa9c20af20cac5ab0b46046a0aec195069d04de07780c5026e04d432440a98046017c0e080a88293008c02f81bd1912317416c8c6c826f04f409a8308822b04dc09887608087017c2de80430f6d031e1998335150901a6375860309e21772021d4c10f461e8406280c703be07fc0c7826b01a608041a987790efe010c19580630aea16143d5813508fe55f40a496f6808705cc062806329821a2430280c70b7a017c3bf835300861e8c3d0875703be097c129815d0f5601a42ee809b022901a604f8292805300a403442c58736110a159cb0b125e5f24584427180be1eda0c7c5bd00be1edc3bc80c500c61db40b987350f95031e0b98023018a07fc0fd890b03d6239c17d877d001a06248b1858d018e091c0c78e3883130bec0118c55007206220cac5690715031e063896682e716f40ca82c50cda19ac13880271eae05cc0b3427185660b1406294d507cd065616282b304e219ac334866f0c72008c02f82e1060606ec1768003832a071479f82cb0c32000a176c0c505da5b9a181c0c5027a0f9ca32873b06050b161708023058a0ccc4a282b304e219b433586690cde18e4062805f0f6e490c3bf832d02364bec9a68575060651941f185132ef229f2196c66b0cde5354184c02300be06ec054430795a65cec5704303818a5b9c92694a70c7d0b1601182e1150a0cd402f8b090efe0b14582851727f65de449742b3868a0c0c19780230d2a4ccc02f83f324861edc19780230e365d6c46c88e110864b84a60920d231e2c2429c8023018a017c8c7852f110e04f4159430387e609c4336866b0cd219bc31c805f0f6e0b843bf83c7125e03142ab92e3072221bc176c363249a18fa170c05f13950ac627b831084e309c4154805f0f6e081482e427185620f1413842b1840a09c4154805f232a0aa431c80c500be490cb674271855219b433586690cde18e401180c500be06ec16282050152046c13882e1032a03b4b73924d06c643141a68ced05da0ac2170c0c500be0aa4011866b0cde06ec10280a9023619b433482e106060e6403592fb06c20a0c2b988908607031402f82a9004619ac33781bb040a02a408d866d0cd618e406292fb071e5b9cb1e42edb0e614ac27684e885c33f3416c8f3a84e30aa416280230cde19ac02f81bb040a09c431e835d0f6d0b1631c8637018a018c34f42b185623cbc7ac8e9b1f1e3d1c3818db485630ac416c8f631d3a36f47e687031ea10ac674a8f271a9a3ca212ec29f1ad20a2c1f58e8f1cf6031401182fb11d23a4c12e8e8503d618e433798791d1639741678e6b03fa14246d3428b853e091c11c914f212e008c17d91830516012c6c683ba8517091c8a780c511d245ac14f82fb2306008c11c909703d618e4337987922fa43ec167912103fa37846fa904e84bb008c0258d8d0b0d08c60de8ebc81f703140be83bf01f60c1c1bf421b83d2009c4ab41db8542255a0e2c2d9059e24520c7c18f05b60b34851418f9dda0b3c77241898bf20b6c6848eda830f0b84011417f8be6065a0a3cc550b82) (ReplayFast.packedGroup 6 0xebc201807b01460c5c25186150821028e0488079812e249a03bcc310676439a01ac03500ee3b141668f8280ef0b3c16d8eb680874fdc46040398aee14d44514019aa9a193a001c003054a00e405180190b7a04fa00cc5bd04e200642de876d00be598c09e83c928c20a3c1884039800600641c785bd0efa1dfc3bc8043018a00e41f3966300be009c00b8023127605d47d08baf018a0f9c1e481c110c65584147957b0aea06aa01cc0030b7a017c01c838f004e129201cd6630ef2008c07a80c500a61794001838f004e16f40b99334803300e400c807700f2029c074966300060e3c2de8173018a485402940f581ea04142a9892e81d30314b3183e680f316f400c8a0080ef006401c80a700060e3c2de877f0ef204dc0518077002e17940b990c080ef029c011805f158203f419a9851030a2ebc40095250d362e9c2d1819480572b0c5d08bd91615006601c8019005501ae4a28027060e008a015c003128a09ac2de804300be0704107803d0056122a01cc137003202b43bc877f0efa16f4001807704ee01ac0978079007203a409fc945091503a6ac680c500c630c43d5805f079203a203cc079004504be3be87790086008c0628019025e14e438d811b1e3504be013805f1512251456f83c9027a16f43bf8779018a2c6cac6803901d3070445d4077803201dc051c5bd140101e6bfd892e80ef000c1c785bd00be01dc49d8ab5002e194459e407780d61df4001827703a216f4011805f00ee2f640a5833505ca2ebc03c877f0ef2563402f85bd018a018c0e091ce80f301ac03b805f0b7a008c5ec814b0efa010c0dd851310c6064c3d196ca80ef16f402f80ef152653dc560406b8efa000c13b801900d6000c1c785bd00be1292035c0ad01ea03a401cc7790efe5ffc9728027071a16f401183310efe5de4177402b818a018c02f91cf0f6d00662de82e080071de43bf876d0efa16f403b80a30086000c015803900d600640b0406bab6218fc011815d0c960d3c105816d05b212dc15740398b7a0e64051807700061df43b6877f0ef2010c01180c511d200e4097804b031e01ac09f814302ae01e20a1c399190603b4b37413f8046031402f8267037601e641f97ef00f21702035c0c5007204bc4934039818a23a402187790efe1df42de800300ee028c015876d00be3d5c01c81bd0c0e15ba01cc0c511d200e40c481fd00d6367c1209059206e416c76d8dc7095e015c07487de80d712ac727402b818a00ac0e88cfb027e00e40358d12827f0e6402f8047117a4bb40de402b8056008c31f95b10fc20e2c16e8caf04763252051c5bd0006028c1cc836106c61de4090c11d02ae0c8a08ec0c500be06ec21681f325e1028e2de8399023a097c0e880770efa1de40218023027e028c03587408147031408e877904be0da41b0876d0efe018c09b86050bba028c0ef81e7024104de2de8160814b008c02f80a5026e251428985b52f9224ba09fc729023b01dc2de877d0eda1dfc3bc80c500c6010c011839906c60da423c819d048a091c61c8c3b04920abc33e81df01b901de02187790efa16f4001813f028e059c3bf876d023a01dc0fc83050732017c0e0883f077e04c406283832fde137c0b4407780ee008c062814305b2071416d856501da443c10841f38aea192208ec6070732008c062805f01b604748b38963120a084208ec11d0add059e2de8147060a0e643b6805f06c20a0414194ed0f6d04fe09f8147800616f41af413f8b7a1df402f813f0732646c3db8281003104fe00185bd0223017c0e040a58046009c322895502cd01e63068077028e0b3c12385f880d714c401180c507ee23a467d80a503fa01e412384d9125d00d67bd85ff1d71000e09f87790046000c01a806b012e249c4838446806b000c118813f0eda1dfc062806b04be0d8c92f8c5d1162128a001c13f006a0444001415b85560e62088c06b04be07dc3e14003806a08c409f876d0efe1de4021802300d63ce462d8c5d1e7e195408880031e5a080c3848f271b5a1a0c02b82831e7a1a940f081f48223031408840358efa253c01a80430ef204fc01180c511d207cc12f8e0b1c1e380470482cf05c607f46cd815b1bf507ce035813e806b010c3bc813f04d201ac06288e9048e008c12f8f671eee3dc47b782cf006a0b8c0fe8db303e63d12134c77d129d097e1b185cc8493008c0628e2117d20fdc53b8de705aa044470b42318b7a04fc122823f004607443be876d0ef2017c1188b671e560a0c3f1423187320d8c5b3420b86ca0e620cec19d041643e41688f1e84170b741698ef4833b40c476982d52009063e062817d30de36bc67b413f827e16f43be876d0efe1de401180c51f9a31f463d8f3b05ba0b4c7608f81031e328c8c4835b02da22cc1cc85472491063e2de83de82db03141ad8daf249904fe3be876d0efe1de40218023018a23a47e18fcd18fa31ec7da816d1f1e07f46dd8f4d027e011ca18817189424b0a09fcdbb027e38320b6cfcd018a23a401182db059e3b047c0804b01da3a620adc02f03e504fe22e86d90e3612b43e7412f986220fc873411186c622c41bd40ef950a005c56040bd8046187c6c88cbb06c6616203fc05f00860244077811100fe06f4011838f05ee0b7a03fc043004603bc1c7811105ee187c3b8878301220314031813f017a01143f091890fde))) (q (ReplayFast.packedGroup 6 0x17c0298d51263204f41e28aff01df04dc0bc80a9957603fa029c02b018a0f9c0358023006a0244063805f073e11a4029406b806a0244015838f0046017c54197ad01dd014e01a838f01a6096401182f92f7e178c2818cad2de500ae01a838f04a6034c0488003018a00ac08d85f500a600843c3875910de0472029c035018a00ac02f809104a60934001802300fe085486280ed02bd00ae02f8035012206ec1298003004657e4088805f006a02440dd838f042e000c01180c506320c749cd806b01523b1c258805301fa1fa40154111806a024402f81bb04a60592072c18522fe45f437890d6806b0484072812106c20d8c01a8111050204ac0ad802300be258c0de842882b70084191412b806a07dc090811106c6056a090c39902230aa401ac0350f0200d417d812102b900d60888034824304440908035806a0e62090c079024204441cc412185f60d8c0ba800305f61e04095878306d2025c32e85dd32a24d1c25d811106c6000c011805f04b6076c0d14111868216ca05ac8b111d202d426e8097118903961c4803586d6000c0728121006a32049b240358312048408880c501ca094c474836b06d20d8c1b0806300064d947ab867500fa00d41978943014906260908111018a039412988e906d60d840318003067649ec9b2867506f201f419780a482430394af48120806b00d4011412182420d8c155412182420394129811103ee000c1458f788297000c938412181ca57940018e1102230d8c1b08121022206240a580c501ca094c474836906c60d8400180232bd23d5c145848703f20a0414186af27ea02941978cfe83130314072836b06c2018c001805f26ca19d43af81c1037a094c1b4836306c2000c01186af01ba0a04243414b81ca0dac1b18003004603140a593652a5e161a0a5c0e506c6000c01195e50b0d0476001802300be06ec0c640e58006008c1b180e506c2052c08e818c8297000c1b18023029603920c2d89b21ba1bb437d90de82eb000c0118d3119720b4462b4173898a01244634115ac8606da086c5012ae209f202cc0590122017c3da810d022a0aa4387411580b202441a081eb001a017c08a84ff29a1045602f85f1085d0166048805f021a247c33a8679022a0aa4017861d0c2a06d4497811b00b1045602f810d0cf219d43c4410d8682017c4c283af003b028c1914019836e17b429886012c721af40b98b29243a13340ba963924b2013435e8673086e63342f686010b4214c400e80630e9e045400c401d912a58e492c804d00be18040868251027a0f1400e90a9093d05d6b1c9259009a243c6218c310c9905ceb1c9259009a61bc19e925901d610acb1c804d00be18040db986f01f609420b4c25d2179059e7e486fb1ef1059600181a882bb000c2ce414b8342347a0a3c0030046017c0de841482873a3c37d8e8a827f125405a41378b92587a097c2b10b11048e01d98b4820f21fc8a64103a176091c73c40ff8e3e1c8c32740f5a172450c37a914a80db0c54031402f81ea00bc154800300da000c04880f5005e025c154890710e501b66338946805f03d4154809100060e1c09484d109963dac6cb8f311f363e640178db704021102017c0031f3600bc22d8f4900ae5c2c03640f58552024400180f5000602441548c6f18e202c407f81290012000c193877b06e65b7a07fc0910552000c05883ab04ae003446683af020503d6cac8f6a81633e7c7b582471c0901664748877008e241cca880991099002602c80f10146002402381cf012a00941fd809080b3002404880a302521dd42dd84d32d921344a97867500061f444978107103500260948091014604dc4748003039e19d43b580b101ea04bc3ba85bb1eae0d044978c49027e324424988cd0082003c3d887b513b601ec00487b300b2048c09a835301fe191454494eb163d03fe2868af5172e2e6c55880ff130504fe136857b001104de045812f8ef6024405180b1075e04a43b581cf068223d400688cd0d8e1b5c09287d10af623ea058c091075e000c15480a302521dd44a383ff11be2f8c363876b0ef619d439f88cd0162133407882bb0da2026c14940b1812202c414a892e816317cc4a040a38552000c051848301461dd405841058df21bfc85c40b18552000c43a82a901220ffc1f688f8814702c40518803020a024407a81290be614c4154800309a212f4664876b0bb9041605880a3025217cc971810507fe0fb426f4105814604a40588105055202440018137025e5ac209bc4d1075504be2f9855701da0bac92583aa8163028c094812f09a2130426980b1125e04140488003100649741bb80f518e20d442ee979d0a1d04be05882a90122000c1d540b1820a1ed4051809107fe200c09780b1062d04be001811b149a01ec1ca8af4820b028c3bd80a30ed6000c0518129020a04bc15480911992090c3da84cd067623b41ff8137135a0c5a09bc92f00060aa40488e3100f61c6c520412f8146041409484c1025e497404b8377299a04fc9278581026d04fe2bd81378122053c493816507fe05a2097c129020a0aa404880031822222c3a941058122200c07ac5db0b9e17542e4837511f502c6ae782b711e9028e00180910162028a074c2dd1dd1028e00182a904ea028c1b68003055224b404840a38552000c13a827d012e02445e988b11262237432386c30762) (q (ReplayFast.packedGroup 6 0x17c4bb0880d23361e9204cc1b1004e28342d485ef283a4c94bb08a07034a0bba04ac21b1f3501fe00095d880ef0004608888b121901ce0008097012a3044445924e80d7000464f8d491842355c6ba8cc680c300046af405f80024502021c1bd0085014e02388bc808700046f24035800206f4439402b88be0bba011c3ff005d008600094aa800f0004002400382d2000600080070041000601580031eca00047088023018a00840488435035e08e43c088c9076a3f5416d8ec6804305843ab805280030004015800300be010c035806100420e6413280d31eca36fc7a08f791f9e2564409881d10521f248b291771d3e1bc437e84a10d923f4a010c035008601ac03080210002000c0118c8b191a01cca50816326ea102419781a7063616240a585a5014901ce1c78003191a00ac0398434806b0d34021806b00c200ac001807701a63d947a08fcf043e00d203bc04300d601840108003018a2404ca883e90eba4d9426084d12c860cecace814680d7000c062826b121254bc1cc99510eba4d92030c04300be06f4001939902c2010e00380911202008400080c5008656742d2922e8043031401080911202492c02180070041010e048802b0006008c06284352a5e57e41f78060804300ac00180c500be0704010804304d654bc21a40438002000c6df802b00463d0420a8f5300ae07b44108815006a1e0421a40358002000c6df80d312b23f3a010c05f0382000c01180c51862046c9268927230a14e413584a11e820634371854d1f71000603b8035004201fc035800100860e040698265000602a2021c04300d6008400180da8087000c011803500423c9403b80d30056026483b8d43202a448435387710085026603b80d3006a000c011809920660b5c7904099800600d4010800100ee099404c8ff700fe1bec81740998006000403b826500460b5c7778035004201fc37d8f1c808719840018023006a00843ce8f2500ee034c0008265007a0e3c3c182f10142030425084bf0d8a3c540214077806a000403580210006008c06280a700ee0e640a79951017a06043ae8099122217dc11a86b305ae315a03bc035000201ac010807700e61e040a44077806a008400180770045036e3038c230259029e01a8001004200ac00180231a8a41dc80a823f224201cc03bc7811e4901ce062877301b500d600080210056000c062826b03f254bc039800104d60314a9781f91212029c100802b0006008c16d8077006a1bec11d9092806b0314000952f03f209ac48480210006008c7778035118501de011800104d60314a9781f91212029c16d82cf00063c8487d803581da653439b40018002000c03b81f900820804729803501a6050a03bc0010042000c7358023018a388c16b82cb1bee3974076910f1c2101ae01080010056000c011806b1cd601dc711855105b21e04749407780d602440fc8041006901ae04880c5007a01ac48481f92a5e23a4053890732a201dc46d8186814f00ac0019099230608ec870406b814e00ac001809100d60fd421a40a7804204a426984d10f02000c0118f2502da347a010c1fd004202441f783f100c101ae0158003153201ac54d40618056000c7b280e51e8100860fe80210056000c0538f651d8e3d0401b820304123de47a98fc9046e0182072c2371ef102be01e80930315029e02f826280c31a0c5eb93fc804301840ac80c5249a029c0fe8381015e008408e40af82b200fc3ed40a7865e00ac001809107e207f47b296b7076901860158003040607f42b580e4800300ac05380af01a6000413b8203015e02440008003004601843ce838105bd018606280ef015e0e3c901800f08661e0c048805f01fa07041c086430c0e2734053800100c6020407f949728021b3403040ff81a6000c011805f12064ef411540fd81de02bc06980010006031407e803f01da48cc08f85391f723f3c2ae8f4081fb000cafc802281df00ac05380af01a6000413b8203015e0244000800300463c941c08558815f000c000802b014e153c2b58023040603bc3c080af1e4a08f41c08f4081df000c0538001005615ac2a78203004603141ee83f507121e047928d1f01da268c86240e581a609da057c02b00063f9c011909905b2080c83b40a982ce3f3a000c0a703f2010401a80d3040200ac00180012126425c37d9060800307e40538041000200d606288cd006900060fc80030002410410090d70d06017c04880d321ba039431886f91d4e434427785290102130a000c1f9014e07f40548201000608e406980ef01ca0004057868317da0a8a057c23901a60224001917d0d4e544a000c23901a602240018027128a0f3c07e917d1f8e20b441787c10fba07b400080ae81fb1bec341916106ce0a4475740ef8472034c1008003209a1bec82740a98056000c85790770472034c13b912104020f0a035c02b00062a6460e8ee6806b00ac001825d21ba1444729402b805600d4129824d068a01fc106405380064b22015c02b00064e6401a809100560e3c01180c500be0f9c176802b018a0f9c0358035045202441c780d300c6000c011805f00a62c2c98c813d078a1cc409b817929ea02a44974053805603141f3806b004600d40488229071e034c031800300be014cbfd8b1d263204f41e280ee80a700ac06283e700d600d41148091071e034c03180030046) (ReplayFast.packedGroup 6 0xa0413d80ef007e20943e990810d521a140009135081a219c40a8057005a070c10291430cb662d4185845d0f52179c44e806f0e5e5ab201fc4c50092245a01bc001010e000401d8203220e02bc019901f006e0a04824827b03de024c01e86111042131440a8123226900de000901f0cb600ec1019107015e075440980010502412405b90808067000402a8ddd0066080c00080ce8067000401d80551bba441c057901f00663c2c01b8097007e62e406981d9229a199c89a95f70a961514103810c807f000406d90488067000488380551bba03948a180ff102603f400080551bba00fc01d80af00ba02fc82480e301da43b49158821006620f431540ff8002407c41181ef209103f6103827481cb0004379913a8067000480f81d503b200cc4828e74815f000402e901f059218bc16b80631e1600fc07680bf015e09ea069c001220e407c0eb93fd03a644d48a1963f05ae11dc07e40558002407c01680d3012e015482491070d0a28bc3338665226a453407281d3059218bc16b92351e15039600080db874e407a02ac00100aa081485c40d38002015485c803b012e0a04000901f00764124016827b0126034c0828205220d025e00090e280eb01d488340558002039201dc001007642e4072800101b6377480f802d00aa0504069904880eb0b5c081405580023aac01d80db1bba407c016805500ea09d404b80ad01fe05cc89a8667209258b424c8cc11042114c4338927000244d47858101125e10846a5871c820b00040a28103924e3c2a07fc0010a0602447cf80f990ae0702077c0012da2075c8a181c72269036e000803b2172036c072c6f72275036e0008075007a00ec13a80971d56407c824805b2c5a208440a80db03ae124489a40db8002140401dc00100ea3aac01d824f210220ac41687c100020392043c207228500ee00086d3010e377401d82071fbd00ee00080871bba01d4755901f32a2086410184a1226a441c01d866720922ff4660882105920b5c31788671e160d6c29c8420810f000403a8eab203e00b415480db1202654425080ef010e08648a191351b7203e44324087800241245fe8821102a219c0e38087226a3c2c3338421008a076429c8cc481df000475586d3227613f4271819914ad036e000824f21020234415882d105e205c3f396d12286075c89a81c72276138c2374087800208140e39107209244d416b8d6280eb00047558e7504fa03bc03a8ddd0552000402a808720922ff441287d30fce089c0668141032206dc7cf4075800209f4103800101b644d48a18e7500ea377422e8103311901d600080db226a103480f91430cb639d4019808704f609f40e186d32092016c5fe8cc110420b243de80e30406441cb1f82d70c5e3c2c901803f06ea0ddc1b6886b05861fb403a872327a9036e000914304fa03fc06d82031bb9036e00080db02071f3407cc82301c9036e0008e7503c2407c02a865b044e036c78590490066021c0e18bfd1982208407c87bc81b7000480f8e75044e050402a803303c2196c04381c3009a41245fe8cc110420b2406d87bc81ff000480f91430cb639d401980ff1bba4124000901f220e196c01986271982329c785963f08a60d5207fc001220e407c239904919820b5cb1f80fd86aa3c2a077c0011d5639d404380012276000475594bd209103965fe904881b7038c08b40d380ae332a067d13b017b1bdc85c40b180023e7a054c00108a6117421b9134814f00040298a010166029c230405381521ec4029809132a202c2029c0530163000405482a904f239d4058802f1aa6355405e828f0d723aac824808700b6301c41287d30fce033c06684e103221bac0dc868f0d2205040a982271bb902f600082a904fa39d407a82011bba000405482a92172452c37b913b016200bc1f690490536015c5ed88250fa61b64014845302821f1429440538002024405482a9217200bc1f68023220e0f3405e914b0dee44ec262913500a61ca404b88f30146407c31789271bba371433381d91e1620640a2833880a7000413a8053053102f600080a9055242e401783ed017a450c37f913b098a034c27780db0e520a4a06dc0a9003b00bc1f680230039034e00080a9055242e404880b1005e0fb48a186ff227614a406280a30a0200f421d40c58e52031205ec001015200bc1f682a901221a2405e86eb02761ae4062c047018322f414940bd80021a241548091017a132428d919d06a60e9205ec6890bee024424980c509a902c600080a9055242e401780911aa6355430a81b30c3a214c37b81052296450c34480b1017a03049df80c5821247d2060c00107f603548ed86eb0eb61d4409f813a817b49fc35891da8163000405482a9005e214c082914321721bdc8a5809132a239d413c827d051e0d4c1008eab2092114c6ee8c07103e1b62054c001229d029e000829f0be211243d780a724ce1e141f093170eae05ec33888692371029e01385a10b520722052c00102064532050ca0b00f602b40e080011402282c050848b2e921b4c1de85990ec61814bab8a0703d2184c45488b523ee220c430918d014a029c14f828308a2517c3d240a780025ebcbb98225052502960008c731f4e4ee4293816f04da0dfc8af8225050602c2050c00102d502660138a0d25ea209c04c964b004e4bd4413839f036216a447e88f710c2)))) (q (q (ReplayFast.packedGroup 6 0x2bea015c45923922c3a005c05900861edc005805900b600d4102820300521dac3ba86cb0d8e01cc00b804300c617dc30492590c8a00ac00085072ba61bcc34b8287051212d40289493087202ec2ec837f070a11641fe83e280a355b42d387910dd500ae00080350016016402d82050a0e01ccae9820300a2109c01587468017000402c805b006a081428380732ba601bc10180290ed61dd402186f30d2e0a1c14484b50016021c075919f06fe0872005c5f70016013464884810b9617642498b7523b6086c347963902a2046a043c117023e055c1d687b680b70004014876b0eea005c01a85f7149a2964076807500b608448879304810b58e43db4075800201dc139405b80b601640148775002e010c03a85190f6d01d601486cb0d8e018c4198d1480b7081c00080290eea01cc00b913f008601643db8001006a00a43ba8017149a296407682c70c820c7c219876b0d961b1c02180630bee128430486010a32191448680750b52053440281352df6114c4058069050a016c34b40298002005c01a85f704ea00a43318205010a1e3c8d687590d850216000803504ea01640148663040e0814346850b04f6005c02185f70ed21edc61286090c8a243406385a92e89020630391890c6500a6000803500e600a43144073800200d4039861d2956000401a807300271874009407580021b0c9b6821080e70164039406f80021c0200bc05900de005c039c0430f6d005e02c801700df016402186090ecd005e00080171db90166000806f010a1dbc03980750086016401a85f72b7e017404085312312053c0024085800201cc01a95bf000201cc814807500de010c01a84cb00be134426580590bee0204b6492e525f601142868571117a13ea040c059087e183a039c00100de00d42fb877505521dac1398073124e12ca03ac00100de01c43ba802300122962038c001130901be0008401006901b6a55803480bb00046b040438766010a02bcd890069010e02e8057000209cc01a82750eae01cc30282e927de010a02ec00100ae09d401a87570bee51d493787750002005c1398077149a01741a281c080bb0004231405b80021efc3a381f109c638dc715808d0441015e00087570c0a018c01a83c72f8250bc96497292cc61b94137840b037e52ac3ba86bb0a6a276c41a4055839e01b2027c0011f0d00a637c8028807f05f449b403b8daa471a01bd1fb2ec25e7200bc7a50272005c5c6403580021b3c1528274806759dc0d6402d800217c422440298002014c0168029229600cc89580010be2112400f8027141a0e841cf848b104e05f43ae86ee80670004029802d00520e6c2f88449003e009c506990711ee21841eb8001073600a4029802d003e009c506990711e22264398914b053e0374148828d1d5641248408275113e00cc0ee87cd02720ccc883931103fa01c46ee4033866e167c3989907257223c41b388990d061d2a016c05300023e7c000802d006642e401a80a700cd00d6000802d00660a8485c4033929a0004014914b05123aac1419081011a412402d80cd0fca1f04603402d837a00b40e08131015602cc0138a0b0a2a00048a78d53227614ac29385ab24864f3a016c033005a07040de80b3004e0004505814108a612840408ddd256e01c489a87cf0846205449796d1231e407c45581dd239a27f438d981a80670004016914f0052452c6a98d55228607040de81310b561edc3d093cf08da086c89d402d805200b417781bd0166009c50585170cae1652016c69b05dd00a60008029227602f40008029227600b40fd919280530004029802900ce00d46ee80332172412405394be8053000401b91070162014c01a8ddd006642e4281802d0da6009c1e7885722560a848248bdb00ae208441287d90fa600a473a825517960a5a014c001108e00a47558141033d00de0008033005a1b4c0ff80f4806b000401680330da6080407a4033800200b401981f91bb900ce0008f9f000200b40199049049607ec8a18035226a05cc027867b1cea00dc0548ca6806f00040168033049600d489a81731cea19ec02782a903f6450c824805709420a046538bdb1d56114c41280b908721f4c01480270282042c0db4035800200b40fd9143209205c4000802d00660aa40fd81f70a06072c369887f229e215c8a695e70a4e1edc33c828104fe1114c4e86d52d5500ce0008503005a420405882a903ee07e40fd91071bba450c824805700662f6c41287d3006a00dc89a845d083621fc78588b9229900de000802d009e19ec47491fd0152106c785811301f100d6000802d210207e46ee904917b620943e98821242600cc0fd808503ee0aa435484a1061623a42628e750112088c01a82851d560d9c113819102820d1a01ac001005a5a1417a8106806700040168261252e022473a402d800200cc01d901f006e09d413e90490d0a00b46ee88f3321a44d45eb81d6805b000482480b1007600dc04e827d04ea00cc80f8d531aaa00b45ed8055104200fc4938815226a3c2cc5c8667229a076416482d121da0fec01a819b32a224048af8377240500d6000827d2c56014c01a851d32a10156000803704fa00cc80f8bdb24a603ba01bc001203e00dc6ee802d006600ec140904904f62f6c0498821102a03bc01f91350cce076403a8001203e00dc6ee803b20922f6c41088150066) (q (ReplayFast.packedGroup 6 0x120a022c0010891010e000891a807f0004452403b80020f8201cc001045900d60009050805f00046f5402b80025ec2014c00104f10096000827c804700043c5401f800244a200dc0010f1d00660008274802f0004858401580020dfa009c001220100360008404801300041a08091002623340068009080a13fc399400986820024009c001001e09e41a0801306ea0dc419140138002003c3ae809111d20ea41be80152fde004a00ad69f09e9004e0008091125e47c443b401180021cca007c011002a024403887b100160aa403d800f03c6006c00a80710f6201ec00781e300160aa404880170025003e00784108027000400880150122004c45393af00e2002c0178023055207940f182f30572006400084df0aaa577c9738ec30371006e00080c104f1006600080d51095005e45e82c11261004e0098070802b01c4011800f0022028c00a830d07661c4a00ac001055209d4048807904f9003e0008011130a000404882a90046003c13a827d014601e4173400f8002008c154805305920244474800f03d6235431c80152dce0b1c489801b04f260ac308850511b624ba00ac0010592003c0f5863711aa0054498982b01b208ec83682cf20c900560008d87014a036416782471cad003e00082c9001a003c023804b04f2361c1198647058e2fe412387388023004403840138016008c191401180460026004832300170fb40174005800a00d4008800b0f6e004cc7b8001080d004e008800b0f6e005c3b587750d961b1c00287d1006a132c00981bd12560fa42b18834802700043db83cb315e1f4449580290a6a1ee406881c10129002e000800b00223b72005c0170026132c0088005006a017c00a87590015005600085f70f161c84005c4cb0cbe086c06f800a80270004adf80348023000401a80112b7e004c008801709960c92009c011000a004c2fd9266802700040088017005600d2008c001002e00d400980010bee005c3b580150f5e1dd4002801f04e60094008820301ee0c3c22b803b0c4206c400c81188023009400f80170ed600543d78775000a00442ec81791922013401c811900320eb201cc34b1009004600a83c50f5e005c3ba8035003e01bc00287d10ed6133404280150d8e274c008833d027a049436b4037800200fa012c0170eea015c002401f806a17dc00b876b002a1dd400287d11202007c02b4021804e283423a8826803f243401b81b12a0100560008021002e1dac3ba86cb0d8e00143e882c9006a0054268801f1036185c4458025008a22f40354025862e01541028038803f005c00a8021003e1dac3ba80050fa200d42fb85d5121a0c543ad836f07f658ac14e4015800200d4010806f003e005c3b587750d8e00143e885f7067a10ac18b830f08ae1b5c0128015001a125c2ee809b053a0c8401d868b27ae08440418155095100ee2d485a126b50096000873d04e6010c1428321004a113c032820728c500960008025021e00ea021c29d242e0382010c001004200d400f87af04e60a1c00b86c70dd61a3c0028001067a5bec01dc1b70951008600087af003e005c36386eb0d1e001401a80210af603244454021806a00143e8801709821dac48085f70bba46242288182803f007c00080170ed61dd436586c7000a00d42fb86e70042240401d91dd0512035c4458077164a01543278d7f030500ee3e8876b12021ebc3ba86c70bee15c42c285830aee01a48c4890d062a060c15f865e8043000428e8493000a0084139401f8002147400b876b0d9600143e880350bee63e4c0a96512752186c2c28577089613ccb7f80d7003e574c34b86f30a0d007e3e88901121a060c6bf865e802f0004002803504f6007c24980170a3a4efc024803b117a63e201dc00104ea0086144828709f616143164017806a005c00f87b70dd200ec49485832a05007e0008017000a00d42fb801f0f6e1d5c3c787250e42008401dc0010d55008600087d10a1609ec8c487b7079600843404029a28a00ea010c92b0dba451416298532b35007e010802d003d00860008029005a009c00b8275053e00d4285827b000a1f442fb892b008616a41a580210c3a01443b49189121a053c36e9489009211fc189405180020d2c2fb878f062e04d40aa80c3042219b40734043800206dca554029800200b400b827b000a1f4401a80290c3a186c0d8892b1202010c4078727132a1d741284043800200d413d89011256005c28580050fa25e74021805100af0cf418b40518bee1c843b49189010212542d74043800200d413d89011256142c00287d10bee010c06186db0a461e3c3fa873d0265010e000804929324ebc4254029800201b200bc00131ca00d2005c4932a69001600080510016010c2fb878b26ba00a400b8059006a001449c8edc800b0004adf805d000a357c101890d249e1e74078870680a3000400580432baa17dc3c5935d002e016401a860107f256fc26584c10a4a243431289010b52628c08a92028087000401a800b002e1d743ac98e52b7e1dbca988901058d00ae26595be8053000402b800b802e016402180350bee00a43ba876b001601d406e80011fda03a4713400b8002016402d8043002e01cc0148775053e080c102800b09a213043db83450c121914042811b21de0144000848100550146000848100b2010c0db841d2c8611640338b131d7e) (ReplayFast.packedGroup 5 0x283439880150eba282c018800d251605f449785310bea1694594804332360efc9b180370046027c207804905020002003c015000e53a40064007800a001a00bd2af005900560028035083e00bc0028035004e282c00a892f0bc250345064015800a00d49898014800b00140169663015a049c00b8027141602842cc802f25ae0e74c2a91f7101204e445496a1231e1d5c502892f0e4e5f7c01f4017acc600ca002d6630072008400e80ad004e282c00294c10da6013c00b85a3125e5fec19e8138802f00749cb85d5079200ec065813d0e7600e40138a0b015a16640028605002e16240f48a07087a2a343094003804e23f42f68003005e010405681b102620f4401e4015808202b2001c0150eba4bd40be85a10bda181c0258043006e103c35f957d25da05fc1408002802b0efc0be85ed0c0e14c43ae85dd01e60052022c01f262d010619b802711fa05040208045003a4d5c2fa802d000a168c02392e329be4b9a023c02711fa0bf2022c04126ae00b401388fd00550106013933d141900860568337006500260048020807b002404c403b801209ba01cc009016500d6004806680670024263403180125882016c0090915007e00481b6803700243db40178e7604f49e7400f921e04f41e2833d119e234409982a50e9204942b9800f0c6a57cc8ce8030800b002405983cb0012001400b86052cc616b498c813d0e7653042ea812e802f009401983cb002e006c1a185170b3624ca00dc5170bea1d5c1e78595261e22b4457872d1e9e1d3446587ad0a921b4c00d86c1054d005e01683cb0eae007cb8187f7002e0a8401c86d527d61a8200bd221002d00ce002885e805b1a6c0124005801202cc3ea802d0ce21c543d78757004a21a4004802700c6001441887fb112625a2017c009104d00ae3ea85f10f5e1c14022402987821ebc01687d50ce20132012c00905dd007600481c0802300248ca400f807a0104012400d801206f2005c009032206f4003c009005500060008003808e01fa000c001001600043bb80090002003439381e3060219e401d87750f6e158c45884dd09b610e4238847304250006004800d03c61e6401780030bee1dbc003806111f6002401d80fb045e00cc000400d801219e401d88d50082003400785f3032e15cc00387750f6e1c7ca8780b4801f2354020800711d200342fb86790eea137405a872b00121c343db83c100690036008800b8eea00a2002c0090396073400240098012007403840098012002c038400980120aa41a0800c8013024415480c50f6a0024045800e809b1d8c03e400985520022000c001179d012e00098ea8093000404740478002))) (q (ReplayFast.packedGroup 3 0x9c47e9663015a5c1c015802c800b001c01380050e622832003c02711fa000400380291419001e006800700020044001892f265e002a008c3b9005a4a941d080ad068a004a003c007001b0ccc005d72f0271001e4718861004e0004003892f0b42000c016800b27022832005c0012cc60112003c8e310c2009c00383d507b6002c016801f074224f2005c2a11129001e0138005141a001c1d08016800f238c43088d910fa235c95a802700021e5c1e993e90f3616c42dc8a070da61bc437b8c9d2ca200949868a04800b009c47e802900030054002800b005a004400092f7002900060028035000e04e4199801b004e) (q (ReplayFast.packedGroup 2 0x5c1c0564007800a00bc0138007141a0e7c001802d02ee1d54b2588ef109e0d5c1568009027223dc4308397042e60a439e8ebf2fbe0a7c0ee8849119e5c6400c4009800a00bc01380072e762832001c001000624bc003803d015a164c002802f004e283447e82ff066e04e400485f1001d001e0008005005e) (ReplayFast.packedGroup 0 0x3006a50bc0004003800a00bc001802d000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40460 : (runProg 6 (evenMask 217) (s40460,get4 s40460 0) p40460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6283 := (m.poolC false [15, 54] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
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
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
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
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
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
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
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
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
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
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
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
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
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
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h30 h56 h60 h64 h72 h78 h84 h87 h91 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u83 := (R u91 (R u87 (R u84 Z967 84) 87) 91)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s40460 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3454,Z7438,(R u1 Z3 1)⟩,⟨(R u84 Z1031 84),(R (R (R Z4758 u8 8) u72 72) u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1671,Z6084,Z1671,Z1671⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6921 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3677,(R Z7601 u30 30),(R u84 Z187 84)⟩,⟨(R u87 Z1177 87),(R Z4908 u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1886,(R Z6282 u16 16),Z1886,Z1886⟩,⟨(R u49 Z2576 49),(R Z7015 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z475,(R (R (R Z3980 u8 8) u72 72) u78 78),(R Z7733 u30 30),Z475⟩,⟨Z1348,(R Z5143 u78 78),Z1348,Z1348⟩,⟨Z2048,(R Z6446 u64 64),Z2048,Z2048⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7256 u64 64),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u109 Z664 109),Z4236,(R Z7850 u64 64),(R u109 Z664 109)⟩,⟨Z1517,Z5598,Z1517,Z1517⟩,⟨(R u107 Z2237 107),Z6676,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 Z3202 126),(R Z7349 u16 16),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3500,(R Z7458 u30 30),(R u65 Z31 65)⟩,⟨(R Z1065 u23 23),(R (R Z4783 u8 8) u72 72),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1756,(R Z6134 u30 30),Z1756,Z1756⟩,⟨Z2483,Z6944,Z2483,Z2483⟩⟩,⟨⟨(R u65 Z237 65),Z3735,Z7639,(R u65 Z237 65)⟩,⟨(R u56 Z1216 56),Z4955,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1943,(R Z6316 u30 30),Z1943,Z1943⟩,⟨(R (R Z2675 u120 120) u124 124),Z7071,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4009 u8 8) u72 72),(R Z7765 u64 64),(R Z511 u78 78)⟩,⟨(R u91 Z1398 91),Z5209,(R u91 Z1398 91),(R u91 Z1398 91)⟩,⟨Z2086,(R Z6498 u30 30),Z2086,Z2086⟩,⟨(R u126 Z2979 126),(R Z7289 u64 64),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z761,Z4452,Z761,Z761⟩,⟨Z1582,Z5716,Z1582,Z1582⟩,⟨(R u107 Z2269 107),Z6721,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3242,(R (R Z7367 u16 16) u30 30),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3560,(R (R Z7511 u64 64) u83 83),(R u65 Z64 65)⟩,⟨Z1105,(R (R Z4833 u8 8) u72 72),Z1105,Z1105⟩,⟨(R u43 Z1792 43),Z6186,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2512 113),Z6969,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3813,Z7663,(R (R Z295 u72 72) u78 78)⟩,⟨(R u91 Z1292 91),Z5016,(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z1979,(R Z6356 u83 83),Z1979,Z1979⟩,⟨Z2734,(R Z7184 u16 16),Z2734,Z2734⟩⟩,⟨⟨Z565,Z4072,(R (R Z7786 u30 30) u64 64),Z565⟩,⟨(R u91 (R u84 Z1444 84) 91),Z5268,(R u91 (R u84 Z1444 84) 91),(R u91 (R u84 Z1444 84) 91)⟩,⟨Z2177,Z6562,Z2177,Z2177⟩,⟨(R u60 Z3067 60),(R (R Z7306 u16 16) u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4588,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R u87 Z1613 87),Z5956,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2313 109),Z6782,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3322,(R (R Z7387 u16 16) u64 64),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3619,(R Z7577 u64 64),(R u65 Z125 65)⟩,⟨Z1133,(R (R Z4869 u8 8) u72 72),Z1133,Z1133⟩,⟨Z1858,(R Z6242 u16 16),Z1858,Z1858⟩,⟨(R u49 Z2529 49),Z6993,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z348 u72 72),Z3863,(R Z7687 u64 64),(R Z348 u72 72)⟩,⟨(R Z1330 u30 30),(R Z5072 u78 78),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z1996,Z6402,Z1996,Z1996⟩,⟨(R u87 Z2829 87),Z7223,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z609,(R Z4152 u78 78),(R Z7814 u64 64),Z609⟩,⟨Z1494,Z5438,Z1494,Z1494⟩,⟨(R u43 Z2218 43),(R (R Z6600 u30 30) u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u109 Z3145 109),(R Z7328 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u84 Z922 84),(R (R (R Z4733 u8 8) u72 72) u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1655,Z6034,Z1655,Z1655⟩,⟨(R u45 Z2330 45),(R Z6880 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3382,Z7415,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3460,Z7442,(R u1 Z18 1)⟩,⟨(R u84 Z1035 84),(R (R (R Z4762 u8 8) u72 72) u78 78),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1676,(R Z6098 u64 64),Z1676,Z1676⟩,⟨Z2435,(R Z6925 u16 16),Z2435,Z2435⟩⟩,⟨⟨(R u1 Z200 1),Z3684,Z7607,(R u1 Z200 1)⟩,⟨(R u87 Z1184 87),(R Z4916 u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1890,(R Z6288 u16 16),Z1890,Z1890⟩,⟨(R u113 Z2602 113),Z7027,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z488,(R (R Z3984 u8 8) u72 72),(R Z7739 u30 30),Z488⟩,⟨Z1352,(R Z5152 u78 78),Z1352,Z1352⟩,⟨(R u56 Z2052 56),Z6456,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u49 Z2902 49),(R Z7260 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4366,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u126 Z1549 126),Z5609,(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u107 Z2241 107),Z6690,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3206 126),(R Z7355 u16 16),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3517,(R Z7467 u64 64),(R u1 Z36 1)⟩,⟨(R u87 Z1072 87),(R (R Z4804 u8 8) u72 72),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1771,Z6154,Z1771,Z1771⟩,⟨(R u49 Z2491 49),(R Z6949 u83 83),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z255,Z3758,Z7644,Z255⟩,⟨(R u87 (R u84 Z1232 84) 87),Z4961,(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,⟨Z1955,Z6326,Z1955,Z1955⟩,⟨(R u49 Z2694 49),Z7126,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4016 u8 8) u72 72),(R Z7771 u30 30),(R u43 Z521 43)⟩,⟨(R u91 (R Z1410 u83 83) 91),Z5216,(R u91 (R Z1410 u83 83) 91),(R u91 (R Z1410 u83 83) 91)⟩,⟨(R (R Z2100 u72 72) u120 120),Z6518,(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨Z2992,(R Z7294 u16 16),Z2992,Z2992⟩⟩,⟨⟨Z774,Z4526,Z774,Z774⟩,⟨(R u91 Z1599 91),Z5763,(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u107 Z2275 107),(R Z6732 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3261,(R Z7372 u16 16),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3570,(R (R Z7535 u30 30) u83 83),(R u65 Z68 65)⟩,⟨Z1114,(R (R Z4851 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u107 Z1819 107),(R Z6200 u30 30),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2516 113),(R Z6973 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3828,(R Z7672 u64 64),(R (R Z299 u72 72) u78 78)⟩,⟨Z1307,Z5042,Z1307,Z1307⟩,⟨Z1984,(R (R Z6368 u30 30) u83 83),Z1984,Z1984⟩,⟨(R u126 Z2769 126),Z7189,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R Z587 u16 16),Z4088,(R (R Z7790 u30 30) u64 64),(R Z587 u16 16)⟩,⟨Z1451,Z5272,Z1451,Z1451⟩,⟨Z2197,(R Z6574 u30 30),Z2197,Z2197⟩,⟨(R u60 Z3076 60),(R (R (R Z7311 u16 16) u30 30) u83 83),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4604,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u91 Z1617 91),(R Z5974 u83 83),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u109 Z2317 109),Z6808,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3328,(R (R Z7391 u16 16) u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3635,Z7586,(R (R Z162 u8 8) u20 20)⟩,⟨Z1137,(R (R Z4876 u8 8) u72 72),Z1137,Z1137⟩,⟨Z1864,(R Z6250 u16 16),Z1864,Z1864⟩,⟨(R u113 Z2549 113),Z6999,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3875,(R Z7696 u64 64),(R u65 Z434 65)⟩,⟨Z1335,(R Z5094 u78 78),Z1335,Z1335⟩,⟨Z2020,(R Z6414 u30 30),Z2020,Z2020⟩,⟨(R u87 Z2833 87),(R Z7229 u30 30),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z615,(R Z4166 u78 78),(R Z7826 u64 64),Z615⟩,⟨Z1500,Z5459,Z1500,Z1500⟩,⟨(R u43 Z2224 43),Z6638,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 Z3185 126),(R Z7333 u16 16),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨Z927,(R (R Z4740 u8 8) u72 72),Z927,Z927⟩,⟨Z1659,Z6044,Z1659,Z1659⟩,⟨(R u45 Z2336 45),Z6904,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3390,Z7423,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3467,Z7449,(R u65 Z22 65)⟩,⟨(R u84 (R Z1039 u83 83) 84),(R (R Z4771 u8 8) u72 72),(R u84 (R Z1039 u83 83) 84),(R u84 (R Z1039 u83 83) 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6108 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6931 u16 16) u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z213 1),Z3710,Z7623,(R u1 Z213 1)⟩,⟨(R u87 Z1194 87),Z4926,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1913,Z6298,Z1913,Z1913⟩,⟨(R u113 Z2613 113),(R Z7035 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z500,(R (R Z3992 u8 8) u72 72),Z7750,Z500⟩,⟨Z1356,(R Z5160 u78 78),Z1356,Z1356⟩,⟨Z2060,Z6466,Z2060,Z2060⟩,⟨(R u113 Z2937 113),(R (R Z7264 u30 30) u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z724,Z4430,Z724,Z724⟩,⟨Z1556,Z5618,Z1556,Z1556⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z6700 u64 64),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u126 Z3210 126),(R Z7359 u16 16),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3525,Z7484,(R u1 Z40 1)⟩,⟨(R u87 Z1083 87),(R (R Z4808 u8 8) u72 72),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1776,(R Z6166 u64 64),Z1776,Z1776⟩,⟨(R u49 Z2499 49),Z6959,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3762,(R Z7652 u30 30),(R Z269 u8 8)⟩,⟨(R Z1276 u27 27),Z4986,(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z1964,Z6336,Z1964,Z1964⟩,⟨(R u113 Z2713 113),(R Z7173 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4028 u8 8) u72 72),(R Z7776 u30 30),(R u107 Z545 107)⟩,⟨Z1425,Z5237,Z1425,Z1425⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6530 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R (R Z7298 u16 16) u30 30),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨Z810,Z4558,Z810,Z810⟩,⟨(R u91 Z1604 91),Z5782,(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u45 Z2300 45),(R Z6766 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u126 Z3294 126),(R Z7377 u16 16),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨Z87,Z3595,Z7567,Z87⟩,⟨Z1125,(R (R Z4858 u8 8) u72 72),Z1125,Z1125⟩,⟨Z1833,Z6218,Z1833,Z1833⟩,⟨(R u113 Z2521 113),Z6980,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z3847,(R Z7677 u64 64),(R (R Z325 u8 8) u23 23)⟩,⟨Z1315,(R Z5060 u78 78),Z1315,Z1315⟩,⟨Z1988,(R Z6380 u83 83),Z1988,Z1988⟩,⟨(R Z2783 u120 120),(R Z7193 u30 30),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z594,Z4120,(R (R Z7795 u30 30) u64 64),Z594⟩,⟨Z1481,Z5280,Z1481,Z1481⟩,⟨Z2203,(R Z6584 u30 30),Z2203,Z2203⟩,⟨(R u45 Z3117 45),(R (R Z7318 u16 16) u83 83),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z883,Z4648,Z883,Z883⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z5994 u30 30),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u109 Z2322 109),(R Z6828 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3353,(R Z7395 u16 16),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3652,Z7592,(R (R Z166 u8 8) u20 20)⟩,⟨Z1141,(R (R Z4883 u8 8) u72 72),Z1141,Z1141⟩,⟨Z1875,(R (R Z6260 u16 16) u30 30),Z1875,Z1875⟩,⟨(R u113 Z2553 113),(R Z7003 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3883,(R (R Z7704 u30 30) u64 64),(R u65 Z449 65)⟩,⟨Z1340,(R Z5117 u78 78),Z1340,Z1340⟩,⟨Z2034,Z6428,Z2034,Z2034⟩,⟨(R u56 Z2844 56),Z7238,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4186 u78 78),(R Z7836 u64 64),(R u45 Z622 45)⟩,⟨Z1506,Z5476,Z1506,Z1506⟩,⟨(R u107 Z2228 107),(R Z6652 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3191 126),(R Z7338 u16 16),(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R (R Z4744 u8 8) u72 72),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1663,Z6052,Z1663,Z1663⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6908 u30 30),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3432,Z7427,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3493,(R Z7454 u30 30),(R u65 Z27 65)⟩,⟨Z1050,(R (R Z4776 u8 8) u72 72),Z1050,Z1050⟩,⟨Z1742,Z6120,Z1742,Z1742⟩,⟨Z2479,Z6936,Z2479,Z2479⟩⟩,⟨⟨(R u65 Z227 65),Z3718,(R Z7632 u64 64),(R u65 Z227 65)⟩,⟨(R u87 Z1198 87),Z4931,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u109 Z1930 109),Z6306,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u60 (R u56 Z2639 56) 60),(R Z7056 u16 16),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4000 u8 8) u72 72),(R Z7758 u64 64),(R Z507 u78 78)⟩,⟨(R u91 Z1387 91),(R Z5177 u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2071 u8 8),Z6488,(R Z2071 u8 8),(R Z2071 u8 8)⟩,⟨(R u60 Z2960 60),(R Z7282 u64 64),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z751,Z4448,Z751,Z751⟩,⟨(R Z1566 u78 78),Z5642,(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u43 Z2249 43),(R Z6712 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3235 u64 64),(R (R Z7363 u16 16) u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3550,(R Z7491 u83 83),(R u1 Z44 1)⟩,⟨Z1098,(R (R Z4829 u8 8) u72 72),Z1098,Z1098⟩,⟨Z1781,Z6174,Z1781,Z1781⟩,⟨(R u113 Z2508 113),Z6963,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3769,(R Z7656 u30 30),(R Z273 u8 8)⟩,⟨(R u91 Z1283 91),Z5005,(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨Z1972,(R Z6346 u64 64),Z1972,Z1972⟩,⟨(R u113 Z2720 113),(R Z7178 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R (R Z4046 u8 8) u72 72),(R Z7782 u30 30),(R u107 (R u91 Z554 91) 107)⟩,⟨(R (R Z1434 u20 20) u27 27),Z5242,(R (R Z1434 u20 20) u27 27),(R (R Z1434 u20 20) u27 27)⟩,⟨Z2155,Z6546,Z2155,Z2155⟩,⟨(R u107 Z3042 107),(R Z7302 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4568,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨(R u91 (R u87 Z1609 87) 91),Z5802,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u45 Z2309 45),(R Z6774 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3317,(R (R Z7382 u16 16) u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,Z7571,(R u1 Z92 1)⟩,⟨Z1129,(R (R Z4862 u8 8) u72 72),Z1129,Z1129⟩,⟨Z1849,(R Z6232 u64 64),Z1849,Z1849⟩,⟨(R u49 Z2525 49),Z6988,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u87 Z343 87),Z3859,Z7682,(R u87 Z343 87)⟩,⟨Z1322,(R Z5065 u78 78),Z1322,Z1322⟩,⟨Z1992,(R Z6390 u83 83),Z1992,Z1992⟩,⟨Z2801,(R (R Z7206 u30 30) u83 83),Z2801,Z2801⟩⟩,⟨⟨Z605,(R Z4140 u78 78),Z7805,Z605⟩,⟨(R Z1490 u30 30),Z5298,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u43 Z2212 43),(R Z6592 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7322 u16 16),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R Z907 u20 20),Z4676,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6018,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2326 109),(R Z6850 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3373,Z7411,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3665,(R Z7597 u30 30),(R u84 Z177 84)⟩,⟨Z1145,(R (R Z4893 u8 8) u72 72),Z1145,Z1145⟩,⟨Z1880,(R Z6274 u16 16),Z1880,Z1880⟩,⟨(R u113 Z2557 113),(R Z7007 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z462,(R (R Z3974 u8 8) u72 72),Z7728,Z462⟩,⟨Z1344,(R Z5138 u78 78),Z1344,Z1344⟩,⟨Z2043,Z6436,Z2043,Z2043⟩,⟨(R u56 Z2852 56),(R Z7247 u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u109 Z657 109),Z4216,(R Z7842 u64 64),(R u109 Z657 109)⟩,⟨Z1513,Z5489,Z1513,Z1513⟩,⟨(R u107 Z2233 107),Z6662,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3197 126),(R (R Z7342 u16 16) u64 64),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u84 Z1027 84),(R (R (R Z4751 u8 8) u72 72) u78 78),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1667,(R Z6068 u30 30),Z1667,Z1667⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6917 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3437,Z7434,Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3455,Z7439,(R u1 Z4 1)⟩,⟨(R u84 Z1032 84),(R (R (R Z4759 u8 8) u72 72) u78 78),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1672,Z6092,Z1672,Z1672⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6922 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3680,(R Z7602 u30 30),(R Z189 u72 72)⟩,⟨(R u87 Z1178 87),(R Z4910 u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1887,(R Z6283 u16 16),Z1887,Z1887⟩,⟨(R u49 Z2579 49),Z7018,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z477,(R (R Z3981 u8 8) u72 72),(R Z7735 u30 30),Z477⟩,⟨Z1349,(R Z5147 u78 78),Z1349,Z1349⟩,⟨Z2049,(R Z6448 u64 64),Z2049,Z2049⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7257 u30 30),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R Z665 u78 78),Z4252,(R Z7851 u64 64),(R Z665 u78 78)⟩,⟨Z1518,Z5603,Z1518,Z1518⟩,⟨(R u107 Z2238 107),Z6677,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3203 126),(R Z7351 u16 16),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3501,(R Z7459 u30 30),(R u65 Z32 65)⟩,⟨(R Z1068 u23 23),(R (R Z4800 u8 8) u72 72),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1768,(R Z6136 u30 30),Z1768,Z1768⟩,⟨Z2484,(R Z6945 u64 64),Z2484,Z2484⟩⟩,⟨⟨(R u65 Z239 65),Z3739,Z7641,(R u65 Z239 65)⟩,⟨(R (R (R Z1222 u8 8) u20 20) u23 23),Z4957,(R (R (R Z1222 u8 8) u20 20) u23 23),(R (R (R Z1222 u8 8) u20 20) u23 23)⟩,⟨Z1947,Z6318,Z1947,Z1947⟩,⟨Z2681,(R Z7073 u30 30),Z2681,Z2681⟩⟩,⟨⟨Z512,(R (R Z4010 u8 8) u72 72),(R Z7767 u64 64),Z512⟩,⟨(R u91 (R Z1407 u83 83) 91),Z5211,(R u91 (R Z1407 u83 83) 91),(R u91 (R Z1407 u83 83) 91)⟩,⟨(R Z2096 u120 120),Z6506,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u126 Z2989 126),(R Z7291 u64 64),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z764,Z4468,Z764,Z764⟩,⟨Z1588,Z5746,Z1588,Z1588⟩,⟨(R u107 Z2270 107),(R Z6722 u30 30),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3246,(R (R Z7368 u16 16) u30 30),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3564,(R Z7527 u83 83),(R u65 Z65 65)⟩,⟨Z1107,(R (R Z4837 u8 8) u72 72),Z1107,Z1107⟩,⟨(R u43 Z1793 43),Z6190,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2513 113),(R Z6970 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3817,Z7665,(R Z296 u72 72)⟩,⟨(R u91 Z1293 91),Z5020,(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨Z1981,(R Z6358 u83 83),Z1981,Z1981⟩,⟨(R u56 Z2750 56),(R Z7185 u16 16),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z573,Z4078,(R Z7787 u30 30),Z573⟩,⟨(R u91 Z1445 91),Z5269,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨Z2178,(R Z6566 u64 64),Z2178,Z2178⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7307 u16 16) u83 83),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4592,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1614,Z5962,Z1614,Z1614⟩,⟨(R u109 Z2314 109),(R Z6784 u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3325,(R Z7388 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,Z7578,(R u65 Z127 65)⟩,⟨Z1134,(R (R Z4870 u8 8) u72 72),Z1134,Z1134⟩,⟨Z1861,(R Z6244 u16 16),Z1861,Z1861⟩,⟨(R u49 Z2530 49),Z6994,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z406,Z3864,(R Z7688 u30 30),Z406⟩,⟨(R Z1332 u30 30),(R Z5089 u78 78),(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨Z2006,Z6406,Z2006,Z2006⟩,⟨Z2830,Z7225,Z2830,Z2830⟩⟩,⟨⟨Z612,(R Z4156 u78 78),(R Z7816 u64 64),Z612⟩,⟨Z1497,Z5442,Z1497,Z1497⟩,⟨(R u43 Z2221 43),Z6614,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u109 Z3147 109),(R Z7330 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4734 u8 8) u72 72),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1656,Z6036,Z1656,Z1656⟩,⟨(R u45 Z2331 45),(R Z6892 u30 30),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3384,Z7419,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3462,(R Z7443 u64 64),(R u65 Z19 65)⟩,⟨(R u84 (R Z1036 u83 83) 84),(R (R (R Z4763 u8 8) u72 72) u78 78),(R u84 (R Z1036 u83 83) 84),(R u84 (R Z1036 u83 83) 84)⟩,⟨Z1677,(R Z6100 u64 64),Z1677,Z1677⟩,⟨(R Z2456 u64 64),(R Z6927 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u1 Z201 1),Z3696,Z7608,(R u1 Z201 1)⟩,⟨(R u87 Z1188 87),(R Z4920 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u45 Z1892 45),(R (R Z6290 u16 16) u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2603 113),(R Z7030 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z489,(R (R Z3989 u8 8) u72 72),(R (R Z7740 u30 30) u64 64),Z489⟩,⟨Z1353,(R Z5156 u78 78),Z1353,Z1353⟩,⟨Z2054,(R Z6458 u30 30),Z2054,Z2054⟩,⟨(R u113 Z2921 113),(R Z7261 u30 30),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4368,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1550,Z5610,Z1550,Z1550⟩,⟨Z2242,Z6694,Z2242,Z2242⟩,⟨(R u126 Z3207 126),(R Z7356 u16 16),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3519,Z7477,(R u1 Z37 1)⟩,⟨Z1076,(R (R Z4805 u8 8) u72 72),Z1076,Z1076⟩,⟨Z1772,Z6156,Z1772,Z1772⟩,⟨(R u49 Z2492 49),(R (R Z6950 u30 30) u83 83),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z264,Z3759,Z7648,Z264⟩,⟨(R u84 Z1238 84),Z4965,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1956,Z6328,Z1956,Z1956⟩,⟨(R u49 Z2700 49),(R Z7141 u30 30),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4020 u8 8) u72 72),(R Z7772 u30 30),(R u43 Z525 43)⟩,⟨(R u91 (R Z1411 u83 83) 91),Z5217,(R u91 (R Z1411 u83 83) 91),(R u91 (R Z1411 u83 83) 91)⟩,⟨(R (R Z2101 u72 72) u120 120),Z6522,(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨(R Z2996 u124 124),(R Z7295 u16 16),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z775,Z4534,Z775,Z775⟩,⟨(R u87 Z1600 87),Z5767,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u107 Z2277 107),(R Z6755 u30 30),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3262,(R Z7373 u16 16),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3585,(R (R (R Z7538 u30 30) u64 64) u83 83),(R u65 Z69 65)⟩,⟨Z1122,(R (R Z4852 u8 8) u72 72),Z1122,Z1122⟩,⟨(R u107 Z1827 107),Z6210,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2517 113),Z6975,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z300,Z3829,Z7673,Z300⟩,⟨Z1309,Z5046,Z1309,Z1309⟩,⟨Z1985,(R Z6370 u83 83),Z1985,Z1985⟩,⟨(R u126 Z2777 126),Z7190,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R Z588 u16 16),Z4092,(R Z7791 u30 30),(R Z588 u16 16)⟩,⟨(R u84 Z1453 84),Z5276,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2198,(R Z6576 u30 30),Z2198,Z2198⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7315 u16 16) u83 83),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4620,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u87 Z1618 87),Z5978,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2319 109),(R Z6809 u30 30),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3339,(R Z7392 u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3637,(R Z7587 u64 64),(R Z163 u8 8)⟩,⟨Z1138,(R (R Z4877 u8 8) u72 72),Z1138,Z1138⟩,⟨Z1866,(R Z6254 u16 16),Z1866,Z1866⟩,⟨(R u113 Z2550 113),(R Z7000 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3880,(R Z7697 u30 30),(R u65 Z437 65)⟩,⟨Z1336,(R Z5096 u78 78),Z1336,Z1336⟩,⟨Z2021,(R Z6416 u30 30),Z2021,Z2021⟩,⟨(R Z2834 u120 120),Z7234,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z616,(R Z4168 u78 78),(R Z7829 u64 64),Z616⟩,⟨Z1501,Z5463,Z1501,Z1501⟩,⟨(R u43 Z2225 43),Z6640,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 Z3186 126),(R (R Z7334 u16 16) u30 30),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨Z934,(R (R Z4741 u8 8) u72 72),Z934,Z934⟩,⟨Z1660,(R Z6046 u83 83),Z1660,Z1660⟩,⟨(R u45 Z2338 45),Z6905,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3403,Z7424,Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,Z7451,(R u65 Z23 65)⟩,⟨(R u84 (R Z1040 u83 83) 84),(R (R Z4773 u8 8) u72 72),(R u84 (R Z1040 u83 83) 84),(R u84 (R Z1040 u83 83) 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6110,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6933,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3712,(R Z7626 u64 64),(R u65 Z221 65)⟩,⟨(R u87 (R Z1195 u83 83) 87),Z4927,(R u87 (R Z1195 u83 83) 87),(R u87 (R Z1195 u83 83) 87)⟩,⟨(R u109 Z1918 109),Z6300,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2626 u83 83),(R Z7036 u64 64),(R Z2626 u83 83),(R Z2626 u83 83)⟩⟩,⟨⟨Z501,(R (R Z3997 u8 8) u72 72),(R Z7753 u64 64),Z501⟩,⟨Z1357,(R Z5164 u78 78),Z1357,Z1357⟩,⟨(R u56 Z2061 56),Z6478,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2942,(R Z7271 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R Z746 u16 16),Z4432,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u126 Z1558 126),Z5620,(R u126 Z1558 126),(R u126 Z1558 126)⟩,⟨(R u43 Z2246 43),(R Z6706 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3211,(R Z7360 u16 16),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3545,(R Z7485 u64 64),(R u1 Z41 1)⟩,⟨Z1093,(R (R Z4812 u8 8) u72 72),Z1093,Z1093⟩,⟨Z1778,(R Z6168 u64 64),Z1778,Z1778⟩,⟨(R u49 Z2505 49),Z6960,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3763,(R Z7653 u30 30),(R Z270 u8 8)⟩,⟨(R Z1278 u27 27),Z4990,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z1966,Z6338,Z1966,Z1966⟩,⟨(R u113 Z2714 113),(R Z7175 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4030 u8 8) u72 72),(R Z7777 u30 30),(R u107 Z547 107)⟩,⟨(R u60 Z1426 60),Z5238,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6532 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u60 (R u43 Z3007 43) 60),(R Z7299 u16 16),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨Z813,Z4560,Z813,Z813⟩,⟨(R u91 Z1605 91),Z5789,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u45 Z2301 45),(R Z6767 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3300,(R Z7378 u16 16),Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z88,Z3606,Z7568,Z88⟩,⟨Z1126,(R (R Z4859 u8 8) u72 72),Z1126,Z1126⟩,⟨Z1837,Z6220,Z1837,Z1837⟩,⟨Z2522,(R Z6981 u64 64),Z2522,Z2522⟩⟩,⟨⟨(R u87 Z340 87),Z3848,Z7678,(R u87 Z340 87)⟩,⟨Z1316,(R Z5062 u78 78),Z1316,Z1316⟩,⟨Z1989,(R Z6384 u83 83),Z1989,Z1989⟩,⟨Z2787,Z7198,Z2787,Z2787⟩⟩,⟨⟨Z596,(R Z4122 u78 78),(R (R Z7796 u30 30) u64 64),Z596⟩,⟨(R Z1487 u30 30),Z5284,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨Z2204,(R Z6586 u30 30),Z2204,Z2204⟩,⟨(R u45 Z3119 45),(R (R (R Z7319 u16 16) u64 64) u83 83),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z904 u20 20),Z4656,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z5996 u30 30),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u109 Z2323 109),Z6844,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3357,(R (R Z7396 u16 16) u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3653,Z7593,(R (R Z167 u8 8) u20 20)⟩,⟨Z1142,(R (R Z4884 u8 8) u72 72),Z1142,Z1142⟩,⟨Z1876,(R Z6262 u16 16),Z1876,Z1876⟩,⟨(R u113 Z2554 113),(R Z7004 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z455,Z3884,Z7708,Z455⟩,⟨Z1341,(R Z5119 u78 78),Z1341,Z1341⟩,⟨Z2035,Z6430,Z2035,Z2035⟩,⟨(R u56 Z2846 56),(R Z7239 u30 30),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u45 Z627 45),(R Z4188 u78 78),Z7837,(R u45 Z627 45)⟩,⟨Z1507,Z5480,Z1507,Z1507⟩,⟨(R u107 Z2229 107),Z6654,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u126 Z3193 126),(R Z7339 u16 16),(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R (R Z4745 u8 8) u72 72),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1664,Z6062,Z1664,Z1664⟩,⟨(R u109 Z2360 109),Z6913,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3433,Z7430,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3495,(R Z7455 u30 30),(R u65 Z28 65)⟩,⟨Z1051,(R (R Z4777 u8 8) u72 72),Z1051,Z1051⟩,⟨Z1752,Z6124,Z1752,Z1752⟩,⟨Z2480,(R Z6937 u30 30),Z2480,Z2480⟩⟩,⟨⟨(R u65 Z231 65),Z3719,Z7633,(R u65 Z231 65)⟩,⟨(R u87 (R Z1199 u83 83) 87),Z4932,(R u87 (R Z1199 u83 83) 87),(R u87 (R Z1199 u83 83) 87)⟩,⟨(R u109 Z1931 109),Z6308,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z7058 u16 16),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4006 u8 8) u72 72),Z7759,(R Z508 u78 78)⟩,⟨(R u91 Z1389 91),(R Z5178 u78 78),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2076,(R Z6490 u64 64),Z2076,Z2076⟩,⟨(R u60 Z2962 60),Z7285,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z752,Z4449,Z752,Z752⟩,⟨Z1572,Z5646,Z1572,Z1572⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6715 u16 16),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R Z3236 u64 64),(R (R Z7364 u16 16) u30 30),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3553,(R (R Z7492 u30 30) u83 83),(R u1 Z45 1)⟩,⟨Z1099,(R (R Z4830 u8 8) u72 72),Z1099,Z1099⟩,⟨Z1782,Z6176,Z1782,Z1782⟩,⟨(R u113 Z2509 113),Z6964,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z283,Z3773,(R Z7658 u30 30),Z283⟩,⟨(R u91 Z1284 91),Z5006,(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨Z1973,(R Z6348 u64 64),Z1973,Z1973⟩,⟨(R u113 Z2725 113),(R (R Z7179 u16 16) u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4048 u8 8) u72 72),(R Z7783 u30 30),(R u107 Z556 107)⟩,⟨(R u91 Z1440 91),Z5246,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨Z2173,Z6550,Z2173,Z2173⟩,⟨(R u107 (R u91 Z3044 91) 107),(R Z7303 u16 16),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨(R Z826 u78 78),Z4570,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u91 Z1610 91),Z5818,(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u45 Z2310 45),(R Z6775 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3318,(R Z7383 u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3616,Z7573,(R u1 Z100 1)⟩,⟨Z1130,(R (R Z4863 u8 8) u72 72),Z1130,Z1130⟩,⟨Z1850,(R Z6234 u16 16),Z1850,Z1850⟩,⟨(R u49 Z2526 49),Z6990,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z344,Z3860,Z7683,Z344⟩,⟨Z1323,(R Z5066 u78 78),Z1323,Z1323⟩,⟨Z1993,(R Z6394 u83 83),Z1993,Z1993⟩,⟨Z2804,Z7215,Z2804,Z2804⟩⟩,⟨⟨Z606,(R Z4146 u78 78),Z7808,Z606⟩,⟨(R Z1491 u30 30),Z5306,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u43 Z2213 43),(R Z6594 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R Z7323 u16 16) u30 30),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z908,Z4692,Z908,Z908⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z6024,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2327 109),(R Z6851 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3375,Z7412,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3670,(R Z7598 u30 30),(R u84 Z181 84)⟩,⟨Z1146,(R (R Z4897 u8 8) u72 72),Z1146,Z1146⟩,⟨Z1882,(R Z6278 u16 16),Z1882,Z1882⟩,⟨(R u113 Z2558 113),(R (R Z7008 u30 30) u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z466,(R (R Z3976 u8 8) u72 72),(R Z7729 u64 64),Z466⟩,⟨Z1345,(R Z5139 u78 78),Z1345,Z1345⟩,⟨Z2044,Z6438,Z2044,Z2044⟩,⟨(R u56 Z2853 56),(R Z7248 u30 30),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u109 Z659 109),Z4224,Z7843,(R u109 Z659 109)⟩,⟨Z1514,Z5494,Z1514,Z1514⟩,⟨(R u107 Z2234 107),Z6666,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3198 126),(R Z7343 u16 16),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u84 Z1028 84),(R (R (R Z4753 u8 8) u72 72) u78 78),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1668,Z6074,Z1668,Z1668⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6918 u16 16) u83 83),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3439,(R Z7435 u30 30),Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3456,Z7440,(R u1 Z8 1)⟩,⟨(R u84 Z1033 84),(R (R (R Z4760 u8 8) u72 72) u78 78),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1673,Z6094,Z1673,Z1673⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6923 u16 16) u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z194,Z3682,(R Z7603 u30 30),Z194⟩,⟨(R u87 Z1182 87),(R Z4911 u78 78),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1888,(R Z6284 u16 16),Z1888,Z1888⟩,⟨(R u49 Z2588 49),(R Z7021 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z478,(R (R Z3982 u8 8) u72 72),(R Z7736 u30 30),Z478⟩,⟨Z1350,(R Z5148 u78 78),Z1350,Z1350⟩,⟨Z2050,Z6450,Z2050,Z2050⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7258 u30 30),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4317,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1546,Z5607,Z1546,Z1546⟩,⟨(R u107 Z2239 107),Z6678,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 Z3204 126),(R (R Z7352 u16 16) u64 64),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3505,(R (R Z7460 u30 30) u64 64),(R u65 Z34 65)⟩,⟨(R u87 Z1070 87),(R (R Z4802 u8 8) u72 72),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1769,Z6148,Z1769,Z1769⟩,⟨Z2485,(R Z6946 u83 83),Z2485,Z2485⟩⟩,⟨⟨Z244,Z3741,(R Z7642 u64 64),Z244⟩,⟨(R u87 (R u84 Z1228 84) 87),Z4959,(R u87 (R u84 Z1228 84) 87),(R u87 (R u84 Z1228 84) 87)⟩,⟨Z1950,Z6320,Z1950,Z1950⟩,⟨(R u49 Z2682 49),(R Z7098 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4011 u8 8) u72 72),(R Z7768 u64 64),(R u43 Z516 43)⟩,⟨(R u91 (R Z1408 u83 83) 91),Z5213,(R u91 (R Z1408 u83 83) 91),(R u91 (R Z1408 u83 83) 91)⟩,⟨(R (R Z2098 u72 72) u120 120),Z6510,(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨(R u126 Z2990 126),(R Z7292 u64 64),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z772,Z4514,Z772,Z772⟩,⟨(R (R Z1593 u23 23) u27 27),Z5754,(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u107 Z2272 107),Z6727,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3258,(R (R (R Z7369 u16 16) u30 30) u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3566,(R (R Z7530 u64 64) u83 83),(R u65 Z66 65)⟩,⟨Z1108,(R (R Z4849 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u107 Z1815 107),Z6194,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2514 113),Z6971,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3823,(R Z7666 u64 64),(R (R Z297 u72 72) u78 78)⟩,⟨(R u91 Z1296 91),Z5028,(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨Z1982,(R Z6362 u83 83),Z1982,Z1982⟩,⟨(R Z2759 u62 62),(R Z7186 u16 16),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z579,Z4082,(R Z7788 u30 30),Z579⟩,⟨(R u91 (R u84 Z1447 84) 91),Z5270,(R u91 (R u84 Z1447 84) 91),(R u91 (R u84 Z1447 84) 91)⟩,⟨Z2195,(R Z6568 u64 64),Z2195,Z2195⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7308 u16 16) u83 83),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4601,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u91 (R u87 Z1615 87) 91),Z5964,(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u109 Z2315 109),Z6789,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3326,(R Z7389 u16 16),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),Z3632,(R Z7579 u30 30),(R Z139 u83 83)⟩,⟨Z1135,(R (R Z4871 u8 8) u72 72),Z1135,Z1135⟩,⟨Z1862,(R Z6246 u16 16),Z1862,Z1862⟩,⟨(R u49 Z2531 49),Z6996,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3866,Z7693,(R u1 Z414 1)⟩,⟨(R Z1333 u30 30),(R Z5091 u78 78),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2017,Z6410,Z2017,Z2017⟩,⟨(R u87 Z2831 87),Z7227,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z613,(R Z4158 u78 78),Z7818,Z613⟩,⟨Z1498,Z5455,Z1498,Z1498⟩,⟨(R u43 Z2222 43),Z6618,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u109 Z3150 109),(R (R Z7331 u16 16) u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4736 u8 8) u72 72),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1657,(R Z6040 u16 16),Z1657,Z1657⟩,⟨(R u45 Z2333 45),(R Z6901 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3385,Z7421,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3463,(R Z7444 u30 30),(R u65 Z20 65)⟩,⟨(R u84 (R Z1037 u83 83) 84),(R (R (R Z4767 u8 8) u72 72) u78 78),(R u84 (R Z1037 u83 83) 84),(R u84 (R Z1037 u83 83) 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6102,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2457 u16 16),(R Z6928 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u1 Z206 1),Z3707,(R Z7611 u64 64),(R u1 Z206 1)⟩,⟨(R u87 Z1189 87),Z4922,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u45 Z1904 45),(R (R Z6292 u16 16) u64 64),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2604 113),Z7032,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z495,(R (R Z3990 u8 8) u72 72),Z7744,Z495⟩,⟨Z1354,(R Z5157 u78 78),Z1354,Z1354⟩,⟨(R u56 Z2055 56),(R Z6460 u30 30),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u113 Z2928 113),(R Z7262 u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z696 u30 30),Z4425,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u126 Z1552 126),Z5612,(R u126 Z1552 126),(R u126 Z1552 126)⟩,⟨(R u43 Z2243 43),Z6696,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 Z3208 126),(R Z7357 u16 16),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3521,(R Z7478 u64 64),(R u1 Z38 1)⟩,⟨Z1077,(R (R Z4806 u8 8) u72 72),Z1077,Z1077⟩,⟨Z1774,Z6158,Z1774,Z1774⟩,⟨(R u49 Z2495 49),(R Z6955 u83 83),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z267,Z3760,Z7650,Z267⟩,⟨Z1254,Z4982,Z1254,Z1254⟩,⟨Z1959,Z6330,Z1959,Z1959⟩,⟨(R u113 Z2708 113),(R (R Z7144 u30 30) u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4024 u8 8) u72 72),(R Z7774 u30 30),(R u43 Z530 43)⟩,⟨(R u91 (R Z1412 u83 83) 91),Z5221,(R u91 (R Z1412 u83 83) 91),(R u91 (R Z1412 u83 83) 91)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6526,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2999,(R Z7296 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z776,Z4536,Z776,Z776⟩,⟨Z1601,Z5769,Z1601,Z1601⟩,⟨(R Z2294 u124 124),(R Z6764 u16 16),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3263,(R Z7374 u16 16),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3589,(R (R Z7560 u64 64) u83 83),(R u65 Z70 65)⟩,⟨Z1123,(R (R Z4853 u8 8) u72 72),Z1123,Z1123⟩,⟨(R u107 Z1828 107),Z6214,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2518 113),Z6977,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3830,Z7674,(R (R Z321 u8 8) u23 23)⟩,⟨Z1310,Z5050,Z1310,Z1310⟩,⟨Z1986,(R Z6374 u83 83),Z1986,Z1986⟩,⟨(R u126 Z2778 126),Z7191,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R Z590 u16 16),Z4100,(R Z7792 u30 30),(R Z590 u16 16)⟩,⟨Z1466,Z5277,Z1466,Z1466⟩,⟨Z2201,(R Z6578 u30 30),Z2201,Z2201⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7316 u16 16) u83 83),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4628,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1625,Z5986,Z1625,Z1625⟩,⟨(R u109 Z2320 109),Z6814,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3351,(R Z7393 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3639,(R Z7588 u30 30),(R (R Z164 u8 8) u20 20)⟩,⟨Z1139,(R (R Z4878 u8 8) u72 72),Z1139,Z1139⟩,⟨Z1869,(R Z6256 u16 16),Z1869,Z1869⟩,⟨(R u113 Z2551 113),(R Z7001 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3881,(R Z7701 u30 30),(R u65 Z440 65)⟩,⟨Z1338,(R Z5101 u78 78),Z1338,Z1338⟩,⟨Z2026,Z6422,Z2026,Z2026⟩,⟨(R u56 Z2841 56),Z7236,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z617,(R Z4170 u78 78),Z7833,Z617⟩,⟨Z1503,Z5473,Z1503,Z1503⟩,⟨(R u107 Z2226 107),Z6648,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3188 126),(R Z7335 u16 16),(R u126 Z3188 126),(R u126 Z3188 126)⟩⟩,⟨⟨(R (R (R Z957 u20 20) u23 23) u27 27),(R (R Z4742 u8 8) u72 72),(R (R (R Z957 u20 20) u23 23) u27 27),(R (R (R Z957 u20 20) u23 23) u27 27)⟩,⟨Z1661,(R Z6048 u83 83),Z1661,Z1661⟩,⟨(R u109 Z2356 109),Z6906,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3412,(R Z7425 u30 30),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3489,(R Z7452 u64 64),(R u65 Z24 65)⟩,⟨(R u84 Z1041 84),(R (R Z4774 u8 8) u72 72),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6114 u83 83),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2477,Z6934,Z2477,Z2477⟩⟩,⟨⟨(R u65 Z225 65),Z3715,Z7628,(R u65 Z225 65)⟩,⟨(R u87 (R Z1196 u83 83) 87),Z4928,(R u87 (R Z1196 u83 83) 87),(R u87 (R Z1196 u83 83) 87)⟩,⟨(R u109 Z1924 109),Z6302,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2628,(R Z7053 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z505,(R (R Z3998 u8 8) u72 72),Z7754,Z505⟩,⟨Z1358,(R Z5167 u78 78),Z1358,Z1358⟩,⟨(R u56 Z2063 56),Z6484,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z2946,(R Z7277 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z747 u16 16),Z4436,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u126 Z1560 126),Z5631,(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u43 Z2247 43),(R Z6708 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3232 u64 64),(R (R Z7361 u16 16) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3546,(R Z7488 u64 64),(R u1 Z42 1)⟩,⟨Z1095,(R (R Z4827 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1779,(R Z6170 u16 16),Z1779,Z1779⟩,⟨(R u113 Z2506 113),Z6961,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z271 u8 8),Z3764,(R Z7654 u30 30),(R Z271 u8 8)⟩,⟨Z1279,Z5002,Z1279,Z1279⟩,⟨Z1967,Z6342,Z1967,Z1967⟩,⟨(R u113 Z2718 113),(R Z7176 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R (R Z4031 u8 8) u72 72),(R Z7778 u30 30),(R u107 (R u91 Z548 91) 107)⟩,⟨(R u60 Z1429 60),Z5239,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6534 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3037 107),(R Z7300 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z822,Z4562,Z822,Z822⟩,⟨(R u87 Z1606 87),Z5791,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2306 45),(R Z6769 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u126 Z3306 126),(R Z7379 u16 16),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3613,(R Z7569 u30 30),(R u1 Z89 1)⟩,⟨Z1127,(R (R Z4860 u8 8) u72 72),Z1127,Z1127⟩,⟨Z1841,Z6222,Z1841,Z1841⟩,⟨(R u49 Z2523 49),Z6982,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z341,Z3854,Z7679,Z341⟩,⟨Z1317,(R Z5063 u78 78),Z1317,Z1317⟩,⟨Z1990,(R Z6386 u83 83),Z1990,Z1990⟩,⟨(R u56 Z2789 56),Z7200,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z602,(R Z4124 u78 78),Z7803,Z602⟩,⟨(R Z1488 u30 30),Z5287,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨Z2205,(R Z6588 u30 30),Z2205,Z2205⟩,⟨(R u45 Z3121 45),(R Z7320 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z905 u20 20),Z4673,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6014,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2324 109),(R Z6847 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3359,(R (R Z7397 u16 16) u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3654,Z7595,(R u84 Z175 84)⟩,⟨Z1143,(R (R Z4888 u8 8) u72 72),Z1143,Z1143⟩,⟨Z1877,(R Z6264 u16 16),Z1877,Z1877⟩,⟨(R u113 Z2555 113),(R Z7005 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z459,Z3885,Z7721,Z459⟩,⟨Z1342,(R Z5122 u78 78),Z1342,Z1342⟩,⟨Z2038,Z6432,Z2038,Z2038⟩,⟨(R u56 Z2847 56),Z7244,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u45 Z628 45),Z4194,(R Z7839 u64 64),(R u45 Z628 45)⟩,⟨Z1509,Z5482,Z1509,Z1509⟩,⟨(R u107 Z2230 107),Z6658,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3195 126),(R Z7340 u16 16),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z962 u23 23) u27 27),(R (R Z4746 u8 8) u72 72),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1665,Z6064,Z1665,Z1665⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6915,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3434,Z7432,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3496,(R Z7456 u30 30),(R u65 Z29 65)⟩,⟨(R Z1063 u23 23),(R (R Z4778 u8 8) u72 72),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1754,Z6126,Z1754,Z1754⟩,⟨Z2481,Z6938,Z2481,Z2481⟩⟩,⟨⟨(R u65 Z232 65),Z3722,(R Z7634 u30 30),(R u65 Z232 65)⟩,⟨(R u87 (R Z1200 u83 83) 87),Z4936,(R u87 (R Z1200 u83 83) 87),(R u87 (R Z1200 u83 83) 87)⟩,⟨(R u109 Z1936 109),Z6310,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u84 Z2664 84),(R Z7066 u16 16),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z509,(R (R Z4007 u8 8) u72 72),(R Z7762 u64 64),Z509⟩,⟨(R u91 Z1390 91),(R Z5182 u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2077,(R Z6492 u64 64),Z2077,Z2077⟩,⟨(R Z2971 u62 62),(R Z7286 u64 64),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z753,Z4450,Z753,Z753⟩,⟨Z1575,Z5709,Z1575,Z1575⟩,⟨(R u43 Z2251 43),Z6718,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3237,(R (R Z7365 u16 16) u30 30),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3555,(R Z7497 u83 83),(R u65 Z62 65)⟩,⟨Z1101,(R (R Z4831 u8 8) u72 72),Z1101,Z1101⟩,⟨Z1784,(R Z6178 u83 83),Z1784,Z1784⟩,⟨(R u113 Z2510 113),Z6966,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z292,Z3774,(R (R Z7659 u30 30) u64 64),Z292⟩,⟨Z1286,Z5007,Z1286,Z1286⟩,⟨Z1975,(R Z6350 u83 83),Z1975,Z1975⟩,⟨(R u113 Z2726 113),(R Z7182 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z4050 u78 78),(R Z7784 u30 30),(R u107 (R u91 Z557 91) 107)⟩,⟨(R u91 (R u84 Z1441 84) 91),Z5258,(R u91 (R u84 Z1441 84) 91),(R u91 (R u84 Z1441 84) 91)⟩,⟨Z2175,Z6554,Z2175,Z2175⟩,⟨(R u107 (R u91 Z3045 91) 107),(R Z7304 u16 16),(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4572,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R u91 Z1611 91),Z5831,(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u45 Z2311 45),(R Z6777 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3319,(R Z7384 u16 16),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3617,Z7574,(R u65 Z115 65)⟩,⟨Z1131,(R (R Z4867 u8 8) u72 72),Z1131,Z1131⟩,⟨Z1853,(R Z6236 u16 16),Z1853,Z1853⟩,⟨(R u49 Z2527 49),(R Z6991 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u87 Z345 87),Z3861,(R Z7684 u64 64),(R u87 Z345 87)⟩,⟨Z1327,(R Z5067 u78 78),Z1327,Z1327⟩,⟨Z1994,(R (R Z6398 u64 64) u83 83),Z1994,Z1994⟩,⟨Z2827,Z7217,Z2827,Z2827⟩⟩,⟨⟨Z607,(R Z4148 u78 78),(R Z7811 u64 64),Z607⟩,⟨Z1492,Z5432,Z1492,Z1492⟩,⟨(R u43 Z2214 43),(R Z6596 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7325 u16 16),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R u84 Z920 84),Z4706,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1653,(R Z6026 u64 64),Z1653,Z1653⟩,⟨(R u109 Z2328 109),(R Z6852 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3378,Z7413,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z182,Z3672,(R Z7599 u30 30),Z182⟩,⟨Z1147,(R Z4904 u78 78),Z1147,Z1147⟩,⟨Z1884,(R Z6280 u16 16),Z1884,Z1884⟩,⟨Z2574,Z7012,Z2574,Z2574⟩⟩,⟨⟨Z471,(R (R (R Z3978 u8 8) u72 72) u78 78),Z7730,Z471⟩,⟨Z1346,(R Z5140 u78 78),Z1346,Z1346⟩,⟨Z2046,Z6442,Z2046,Z2046⟩,⟨(R u56 Z2856 56),Z7253,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u109 Z660 109),Z4232,(R Z7845 u64 64),(R u109 Z660 109)⟩,⟨Z1515,Z5498,Z1515,Z1515⟩,⟨(R u107 Z2235 107),(R Z6672 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 Z3199 126),(R (R Z7344 u16 16) u30 30),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u84 Z1029 84),(R (R (R Z4755 u8 8) u72 72) u78 78),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1669,Z6076,Z1669,Z1669⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6919 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3451,Z7436,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3458,Z7441,(R u1 Z12 1)⟩,⟨(R u84 Z1034 84),(R (R (R Z4761 u8 8) u72 72) u78 78),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1674,Z6096,Z1674,Z1674⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6924 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3683,(R (R Z7604 u30 30) u64 64),(R u1 Z195 1)⟩,⟨(R u87 Z1183 87),(R Z4913 u78 78),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1889,(R Z6286 u16 16),Z1889,Z1889⟩,⟨(R u49 Z2591 49),(R Z7026 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z483,(R (R Z3983 u8 8) u72 72),(R Z7737 u30 30),Z483⟩,⟨Z1351,(R Z5150 u78 78),Z1351,Z1351⟩,⟨Z2051,Z6454,Z2051,Z2051⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7259 u30 30),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4325,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1547,Z5608,Z1547,Z1547⟩,⟨(R u107 Z2240 107),Z6684,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 Z3205 126),(R (R Z7353 u16 16) u30 30),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨Z35,Z3506,Z7464,Z35⟩,⟨(R u87 Z1071 87),(R (R Z4803 u8 8) u72 72),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1770,Z6152,Z1770,Z1770⟩,⟨(R u49 Z2490 49),(R Z6947 u83 83),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z247,Z3756,(R Z7643 u30 30),Z247⟩,⟨(R u87 Z1229 87),Z4960,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z1953,Z6322,Z1953,Z1953⟩,⟨(R u49 Z2688 49),(R Z7117 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4012 u8 8) u72 72),(R Z7770 u30 30),(R u43 Z519 43)⟩,⟨(R u91 Z1409 91),Z5215,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R (R Z2099 u72 72) u120 120),Z6514,(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨(R u126 Z2991 126),(R (R Z7293 u16 16) u83 83),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z773,Z4516,Z773,Z773⟩,⟨(R (R Z1597 u23 23) u27 27),Z5756,(R (R Z1597 u23 23) u27 27),(R (R Z1597 u23 23) u27 27)⟩,⟨(R u107 Z2273 107),(R Z6730 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3260,(R Z7371 u16 16),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3569,(R (R Z7534 u30 30) u83 83),(R u65 Z67 65)⟩,⟨Z1111,(R (R Z4850 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u107 Z1818 107),(R Z6198 u30 30),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2515 113),Z6972,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3826,Z7669,(R Z298 u78 78)⟩,⟨Z1305,Z5031,Z1305,Z1305⟩,⟨Z1983,(R (R Z6366 u30 30) u83 83),Z1983,Z1983⟩,⟨(R u126 Z2768 126),(R (R Z7187 u16 16) u64 64),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R Z586 u16 16),Z4084,(R Z7789 u30 30),(R Z586 u16 16)⟩,⟨(R u84 Z1450 84),Z5271,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2196,(R Z6572 u30 30),Z2196,Z2196⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7310 u16 16) u83 83),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4603,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u91 (R u87 Z1616 87) 91),(R Z5968 u16 16),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u109 Z2316 109),Z6806,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3327,(R Z7390 u16 16),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z141,Z3633,Z7584,Z141⟩,⟨Z1136,(R (R Z4875 u8 8) u72 72),Z1136,Z1136⟩,⟨Z1863,(R Z6248 u16 16),Z1863,Z1863⟩,⟨(R u49 Z2532 49),Z6997,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z429,Z3868,Z7695,Z429⟩,⟨Z1334,(R Z5093 u78 78),Z1334,Z1334⟩,⟨Z2018,Z6412,Z2018,Z2018⟩,⟨(R u87 Z2832 87),Z7228,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z614,(R Z4160 u78 78),(R Z7822 u64 64),Z614⟩,⟨Z1499,Z5458,Z1499,Z1499⟩,⟨(R u43 Z2223 43),Z6634,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3151 109),(R Z7332 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u84 Z925 84),(R (R Z4738 u8 8) u72 72),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1658,Z6042,Z1658,Z1658⟩,⟨(R u45 Z2334 45),Z6902,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3388,(R Z7422 u64 64),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3465,Z7447,(R u65 Z21 65)⟩,⟨(R u84 (R Z1038 u83 83) 84),(R (R Z4769 u8 8) u72 72),(R u84 (R Z1038 u83 83) 84),(R u84 (R Z1038 u83 83) 84)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6106 u16 16),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6930 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z207 1),Z3708,Z7614,(R u1 Z207 1)⟩,⟨(R u87 Z1190 87),Z4924,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u45 Z1905 45),(R Z6294 u83 83),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2612 113),(R Z7033 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z499,(R (R Z3991 u8 8) u72 72),(R Z7747 u64 64),Z499⟩,⟨Z1355,(R Z5159 u78 78),Z1355,Z1355⟩,⟨(R u56 Z2057 56),Z6464,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u113 Z2934 113),(R Z7263 u30 30),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4427,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u126 Z1554 126),Z5616,(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u43 Z2244 43),(R Z6698 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 Z3209 126),(R Z7358 u16 16),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3524,(R Z7482 u64 64),(R u1 Z39 1)⟩,⟨(R u87 Z1082 87),(R (R Z4807 u8 8) u72 72),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1775,Z6162,Z1775,Z1775⟩,⟨(R u49 Z2496 49),(R (R Z6958 u64 64) u83 83),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3761,(R Z7651 u64 64),(R Z268 u8 8)⟩,⟨(R Z1275 u27 27),Z4985,(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z1962,Z6334,Z1962,Z1962⟩,⟨(R u113 Z2712 113),(R Z7169 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4026 u8 8) u72 72),(R (R Z7775 u30 30) u64 64),(R u107 Z542 107)⟩,⟨Z1413,Z5236,Z1413,Z1413⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6528,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u60 (R u43 Z3002 43) 60),(R Z7297 u16 16),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨Z809,Z4552,Z809,Z809⟩,⟨(R u91 (R u87 Z1603 87) 91),Z5774,(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u45 Z2299 45),(R (R Z6765 u16 16) u83 83),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u126 Z3293 126),(R (R Z7376 u16 16) u64 64),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3591,(R (R Z7563 u64 64) u83 83),(R u65 Z71 65)⟩,⟨Z1124,(R (R Z4854 u8 8) u72 72),Z1124,Z1124⟩,⟨(R u107 Z1830 107),Z6216,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2519 113),Z6978,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3842,Z7675,(R (R Z323 u8 8) u23 23)⟩,⟨Z1311,(R Z5058 u78 78),Z1311,Z1311⟩,⟨Z1987,(R Z6378 u83 83),Z1987,Z1987⟩,⟨(R u126 Z2780 126),Z7192,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R Z591 u16 16),Z4104,(R (R Z7793 u30 30) u64 64),(R Z591 u16 16)⟩,⟨Z1477,Z5278,Z1477,Z1477⟩,⟨Z2202,(R Z6582 u30 30),Z2202,Z2202⟩,⟨Z3105,(R (R Z7317 u16 16) u83 83),Z3105,Z3105⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4632,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1630,Z5990,Z1630,Z1630⟩,⟨(R u109 Z2321 109),Z6825,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3352,(R (R Z7394 u16 16) u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3641,Z7590,(R Z165 u20 20)⟩,⟨Z1140,(R (R Z4882 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1870,(R (R Z6258 u16 16) u30 30),Z1870,Z1870⟩,⟨(R u113 Z2552 113),(R Z7002 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3882,(R Z7703 u30 30),(R u65 Z446 65)⟩,⟨Z1339,(R Z5116 u78 78),Z1339,Z1339⟩,⟨Z2032,Z6426,Z2032,Z2032⟩,⟨(R u56 Z2843 56),(R Z7237 u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z618,(R Z4172 u78 78),Z7834,Z618⟩,⟨Z1504,Z5475,Z1504,Z1504⟩,⟨(R u107 Z2227 107),(R Z6650 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u126 Z3189 126),(R Z7336 u16 16),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R (R (R Z958 u20 20) u23 23) u27 27),(R (R Z4743 u8 8) u72 72),(R (R (R Z958 u20 20) u23 23) u27 27),(R (R (R Z958 u20 20) u23 23) u27 27)⟩,⟨Z1662,Z6050,Z1662,Z1662⟩,⟨(R u109 Z2357 109),Z6907,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3418,Z7426,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,(R Z7453 u30 30),(R u65 Z25 65)⟩,⟨Z1042,(R (R Z4775 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1731,Z6118,Z1731,Z1731⟩,⟨Z2478,Z6935,Z2478,Z2478⟩⟩,⟨⟨(R u65 Z226 65),Z3716,(R Z7629 u64 64),(R u65 Z226 65)⟩,⟨(R u87 (R Z1197 u83 83) 87),Z4929,(R u87 (R Z1197 u83 83) 87),(R u87 (R Z1197 u83 83) 87)⟩,⟨(R u109 Z1925 109),Z6304,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z7055 u16 16),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z3999 u8 8) u72 72),Z7755,(R Z506 u78 78)⟩,⟨Z1359,(R Z5173 u78 78),Z1359,Z1359⟩,⟨(R u56 Z2066 56),Z6486,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u60 Z2949 60),Z7280,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R Z748 u16 16),Z4440,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u126 Z1563 126),Z5633,(R u126 Z1563 126),(R u126 Z1563 126)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z6710 u64 64),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R Z3234 u64 64),(R (R Z7362 u16 16) u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3547,(R Z7489 u83 83),(R u1 Z43 1)⟩,⟨Z1096,(R (R Z4828 u8 8) u72 72),Z1096,Z1096⟩,⟨Z1780,(R Z6172 u16 16),Z1780,Z1780⟩,⟨(R u113 Z2507 113),(R Z6962 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z272,Z3767,(R Z7655 u30 30),Z272⟩,⟨(R u91 Z1281 91),Z5003,(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨Z1969,Z6344,Z1969,Z1969⟩,⟨(R u113 Z2719 113),(R Z7177 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4032 u8 8) u72 72),(R (R Z7781 u30 30) u64 64),(R u107 Z551 107)⟩,⟨(R u60 Z1432 60),Z5241,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6536 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 (R u91 Z3041 91) 107),(R Z7301 u16 16),(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4566,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1608,Z5797,Z1608,Z1608⟩,⟨(R u45 Z2307 45),(R (R Z6770 u16 16) u30 30),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R Z3315 u120 120) u124 124),(R Z7381 u16 16),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,Z7570,(R u1 Z91 1)⟩,⟨Z1128,(R (R Z4861 u8 8) u72 72),Z1128,Z1128⟩,⟨Z1847,(R Z6230 u64 64),Z1847,Z1847⟩,⟨(R u49 Z2524 49),(R Z6983 u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u87 Z342 87),Z3858,(R Z7681 u64 64),(R u87 Z342 87)⟩,⟨Z1321,(R Z5064 u78 78),Z1321,Z1321⟩,⟨Z1991,(R Z6388 u83 83),Z1991,Z1991⟩,⟨(R u56 Z2795 56),(R Z7201 u64 64),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z603,(R Z4138 u78 78),Z7804,Z603⟩,⟨(R Z1489 u30 30),Z5293,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨Z2206,(R Z6590 u30 30),Z2206,Z2206⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z7321 u16 16),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R Z906 u20 20),Z4675,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6016,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2325 109),(R Z6849 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3372,(R Z7400 u83 83),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z176,Z3656,(R Z7596 u64 64),Z176⟩,⟨Z1144,(R (R Z4889 u8 8) u72 72),Z1144,Z1144⟩,⟨Z1879,(R Z6266 u16 16),Z1879,Z1879⟩,⟨(R u113 Z2556 113),(R Z7006 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z460,Z3886,(R Z7722 u64 64),Z460⟩,⟨Z1343,(R Z5126 u78 78),Z1343,Z1343⟩,⟨Z2041,Z6434,Z2041,Z2041⟩,⟨(R u56 Z2850 56),Z7246,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u45 Z634 45),Z4214,(R Z7841 u64 64),(R u45 Z634 45)⟩,⟨Z1510,Z5483,Z1510,Z1510⟩,⟨(R u107 Z2232 107),Z6660,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3196 126),(R Z7341 u16 16),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩,⟨⟨(R u84 Z1026 84),(R (R Z4750 u8 8) u72 72),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1666,(R Z6066 u30 30),Z1666,Z1666⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6916 u64 64),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3436,(R Z7433 u64 64),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3498,(R Z7457 u30 30),(R u65 Z30 65)⟩,⟨(R Z1064 u23 23),(R (R Z4779 u8 8) u72 72),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1755,Z6130,Z1755,Z1755⟩,⟨Z2482,Z6942,Z2482,Z2482⟩⟩,⟨⟨(R u65 Z233 65),Z3733,Z7635,(R u65 Z233 65)⟩,⟨Z1201,Z4953,Z1201,Z1201⟩,⟨Z1939,(R Z6314 u30 30),Z1939,Z1939⟩,⟨(R u84 Z2670 84),(R (R Z7067 u16 16) u64 64),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4008 u8 8) u72 72),Z7764,(R Z510 u78 78)⟩,⟨(R u91 Z1392 91),(R Z5186 u78 78),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2080,Z6494,Z2080,Z2080⟩,⟨(R u126 Z2978 126),Z7288,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z758,Z4451,Z758,Z758⟩,⟨Z1576,Z5712,Z1576,Z1576⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6719,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3239,(R (R Z7366 u16 16) u30 30),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3557,(R Z7508 u83 83),(R u65 Z63 65)⟩,⟨Z1102,(R (R Z4832 u8 8) u72 72),Z1102,Z1102⟩,⟨(R u43 Z1789 43),Z6182,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2511 113),Z6967,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3810,Z7662,(R (R Z294 u72 72) u78 78)⟩,⟨Z1287,Z5011,Z1287,Z1287⟩,⟨Z1976,(R Z6352 u83 83),Z1976,Z1976⟩,⟨Z2731,(R Z7183 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R Z4052 u78 78),(R Z7785 u30 30),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u91 Z1442 91),Z5263,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨Z2176,Z6558,Z2176,Z2176⟩,⟨(R u60 Z3056 60),(R Z7305 u16 16),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z828 u72 72),Z4586,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u87 Z1612 87),Z5954,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2312 45),(R (R Z6778 u16 16) u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3321,(R Z7386 u16 16),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3618,Z7576,(R u65 Z116 65)⟩,⟨Z1132,(R (R Z4868 u8 8) u72 72),Z1132,Z1132⟩,⟨Z1856,(R (R Z6240 u16 16) u83 83),Z1856,Z1856⟩,⟨(R u49 Z2528 49),(R Z6992 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u87 Z346 87),Z3862,(R Z7686 u64 64),(R u87 Z346 87)⟩,⟨(R Z1328 u30 30),(R Z5068 u78 78),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z1995,(R (R Z6400 u64 64) u83 83),Z1995,Z1995⟩,⟨(R u87 Z2828 87),(R Z7218 u30 30),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z608,(R Z4150 u78 78),Z7813,Z608⟩,⟨Z1493,Z5434,Z1493,Z1493⟩,⟨(R u43 Z2216 43),(R (R Z6598 u30 30) u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u109 Z3143 109),(R Z7327 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u84 Z921 84),Z4708,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1654,Z6032,Z1654,Z1654⟩,⟨Z2329,(R (R Z6855 u30 30) u64 64),Z2329,Z2329⟩,⟨Z3380,(R Z7414 u30 30),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3675,(R Z7600 u30 30),(R u84 Z183 84)⟩,⟨(R u87 Z1176 87),(R Z4906 u78 78),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1885,(R Z6281 u16 16),Z1885,Z1885⟩,⟨Z2575,Z7014,Z2575,Z2575⟩⟩,⟨⟨Z472,(R (R (R Z3979 u8 8) u72 72) u78 78),(R Z7732 u64 64),Z472⟩,⟨Z1347,(R Z5142 u78 78),Z1347,Z1347⟩,⟨Z2047,Z6444,Z2047,Z2047⟩,⟨(R u56 Z2859 56),Z7255,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u109 Z663 109),Z4234,(R Z7847 u64 64),(R u109 Z663 109)⟩,⟨Z1516,Z5502,Z1516,Z1516⟩,⟨(R u107 Z2236 107),Z6674,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 Z3200 126),(R Z7348 u16 16),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u84 Z1030 84),(R (R (R Z4757 u8 8) u72 72) u78 78),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1670,Z6082,Z1670,Z1670⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6920 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3452,Z7437,Z3452,Z3452⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40460 ok40460)
