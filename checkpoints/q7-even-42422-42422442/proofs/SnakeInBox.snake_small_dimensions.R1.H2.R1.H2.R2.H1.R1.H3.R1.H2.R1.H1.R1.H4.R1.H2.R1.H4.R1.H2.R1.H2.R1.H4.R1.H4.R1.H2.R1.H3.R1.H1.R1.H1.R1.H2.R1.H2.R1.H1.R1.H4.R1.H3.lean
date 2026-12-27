import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s37466 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244301) (lf 9002776810074652622884) (lf 57349)) (node (lf 99517413499013) (lf 1135014321366990912) (lf 99517413499013) (lf 99517413499013)) (node (lf 46734412161093) (lf 1144037459110920220) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517712) (lf 9371873843126332932172) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 92918464454791) (lf 3350935) (lf 1062942977796014122) (lf 92918464454791)) (node (lf 1053944578863022218) (lf 139647641436176) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13893197963) (lf 113260972589096) (lf 13893197963) (lf 13893197963)) (node (lf 1908841) (lf 122606687027238) (lf 1908841) (lf 1908841))) (node (node (lf 113810124955787) (lf 3285391) (lf 1062953972912341048) (lf 113810124955787)) (node (lf 103915996995749) (lf 13422362648) (lf 103915996995749) (lf 103915996995749)) (node (lf 5436448785) (lf 123157382692916) (lf 5436448785) (lf 5436448785)) (node (lf 7449944113) (lf 1062972120760156228) (lf 7449944113) (lf 7449944113))) (node (node (lf 1261056275853262856) (lf 864780749256523806) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 9224227824150620029082) (lf 900812289282998300) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5973385289) (lf 7600923349557583544374) (lf 5973385289) (lf 5973385289)) (node (lf 8523833403) (lf 6272631652368769122316) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1597579) (lf 3391773) (lf 9002812838871671652388) (lf 1597579)) (node (lf 819747502366670982) (lf 79166716444688) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5302198343) (lf 7379472335485979164702) (lf 5302198343) (lf 5302198343)) (node (lf 1876163) (lf 1004407179635572744) (lf 1876163) (lf 1876163))) (node (node (lf 9597722763) (lf 3375433) (lf 114354578456624) (lf 9597722763)) (node (lf 130304812884139) (lf 7600977371862391160848) (lf 130304812884139) (lf 130304812884139)) (node (lf 112713566560397) (lf 9297996775047603634216) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040960235) (lf 1004417077522071594) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361882121) (lf 3416479) (lf 936856487249707076) (lf 44531361882121)) (node (lf 34638307680295) (lf 1008906378532012056) (lf 34638307680295) (lf 34638307680295)) (node (lf 1008921229322190992) (lf 116560715481146) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 9224480056519836713138) (lf 7674485120582419595272) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 837756402512576650) (lf 13087703092) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1135011022429913260) (lf 14227767324) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 679963) (lf 9371900852629469298742) (lf 679963) (lf 679963)) (node (lf 14020088513050675347548) (lf 76969572433932) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 11074117765) (lf 3326245) (lf 8560145024297365651492) (lf 11074117765)) (node (lf 31339370061861) (lf 927820693310242832) (lf 31339370061861) (lf 31339370061861)) (node (lf 57729796874249) (lf 6863008537417445982238) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852630117) (lf 122605076348942) (lf 7852630117) (lf 7852630117))) (node (node (lf 42334217707533) (lf 3375445) (lf 1044942872669356080) (lf 42334217707533)) (node (lf 4362477609) (lf 112155286536216) (lf 4362477609) (lf 4362477609)) (node (lf 8707854109071898083468) (lf 9372080988917983051816) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792233005) (lf 130856044576816) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 936828446616682632) (lf 878301992559493136) (lf 8781587032269226901566) (lf 936828446616682632)) (node (lf 35737953558569) (lf 1135012667535654936) (lf 35737953558569) (lf 35737953558569)) (node (lf 134705007206597) (lf 113263388508236) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443547861) (lf 103363220209672) (lf 16443547861) (lf 16443547861))) (node (node (lf 12819095703) (lf 15033172003) (lf 12819095703) (lf 12819095703)) (node (lf 106115691405495) (lf 927841584031383580) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056395) (lf 9298086856935755857978) (lf 2056395) (lf 2056395)) (node (lf 14093884494345342271550) (lf 936852085981970444) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 13355835527) (lf 3227955) (lf 855775192826708006) (lf 13355835527)) (node (lf 1044928033423917192) (lf 9297915697060171284496) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107668906121) (lf 9298023791147809767454) (lf 128107668906121) (lf 128107668906121)) (node (lf 1892455) (lf 1004400584444756004) (lf 1892455) (lf 1892455))) (node (node (lf 918828891648401546) (lf 3375457) (lf 1098981675117740082) (lf 918828891648401546)) (node (lf 102816619585683) (lf 864783491727163416) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092016033906830) (lf 9371765739143089799212) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523735147) (lf 122608298721342) (lf 8523735147) (lf 8523735147))) (node (node (lf 1237015) (lf 548892) (lf 1237015) (lf 1237015)) (node (lf 105016045559979) (lf 756691601501437980) (lf 105016045559979) (lf 105016045559979)) (node (lf 1827033) (lf 9371765743541136310324) (lf 1827033) (lf 1827033)) (node (lf 17114783987) (lf 1062952875280138248) (lf 17114783987) (lf 17114783987))) (node (node (lf 417827) (lf 864793393975787578) (lf 417827) (lf 417827)) (node (lf 1441187619047669808) (lf 1144019866924613660) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15101305037) (lf 9371864829330008408128) (lf 15101305037) (lf 15101305037)) (node (lf 3187075) (lf 936852086116188174) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 155659) (lf 3293455) (lf 936838887815643172) (lf 155659)) (node (lf 8412490009117514285188) (lf 1144024264971190307) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111747322053) (lf 6862945487022662680606) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843421) (lf 9372081009808703979598) (lf 1843421) (lf 1843421))) (node (node (lf 110512261177481) (lf 3473729) (lf 936852087995236394) (lf 110512261177481)) (node (lf 59926672416811) (lf 8264961079325340647440) (lf 59926672416811) (lf 59926672416811)) (node (lf 42336231399437) (lf 139649252048936) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257833) (lf 1004410480183771174) (lf 15638257833) (lf 15638257833))) (node (node (lf 927820697673220230) (lf 3482023) (lf 1044949469739221048) (lf 927820697673220230)) (node (lf 134702322573477) (lf 15033171992) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510223377) (lf 105565330604086) (lf 6510223377) (lf 6510223377)) (node (lf 7315529777) (lf 1062977070374420584) (lf 7315529777) (lf 7315529777))) (node (node (lf 1269787) (lf 1008913529518686238) (lf 1269787) (lf 1269787)) (node (lf 106115557187765) (lf 1134999473395925020) (lf 106115557187765) (lf 106115557187765)) (node (lf 5973286937) (lf 9371810780636921724982) (lf 5973286937) (lf 5973286937)) (node (lf 16980598971) (lf 846766899294666764) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1089541) (lf 3522845) (lf 936838887815708708) (lf 1089541)) (node (lf 1035927981061849222) (lf 837748699420622864) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15503794375) (lf 98966650126366) (lf 15503794375) (lf 15503794375)) (node (lf 1892547) (lf 1062972116733624328) (lf 1892547) (lf 1892547))) (node (node (lf 10403045515) (lf 3539273) (lf 134148203675696) (lf 10403045515)) (node (lf 130303739076749) (lf 9298167898639304491024) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 8265006128515753967656) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846282987) (lf 1071972721200316458) (lf 16846282987) (lf 16846282987))) (node (node (lf 10035389090457605750792) (lf 3539325) (lf 1044949475376562256) (lf 10035389090457605750792)) (node (lf 135802505322675) (lf 900822184887795736) (lf 135802505322675) (lf 135802505322675)) (node (lf 696403) (lf 109964048269376) (lf 696403) (lf 696403)) (node (lf 68727329300565) (lf 6567779555349635563528) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1279072873654468620) (lf 13087719478) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 35738356244511) (lf 819754091852234780) (lf 35738356244511) (lf 35738356244511)) (node (lf 104576584825608356753915930) (lf 7379562422871689527354) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980549869) (lf 1062926485121531916) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 13221798021) (lf 3260711) (lf 9002947946860493013028) (lf 13221798021)) (node (lf 57728185999397) (lf 6198817656675055681552) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912455614661) (lf 7084387480700872769566) (lf 114912455614661) (lf 114912455614661)) (node (lf 6778560549) (lf 1004407180038225934) (lf 6778560549) (lf 6778560549))) (node (node (lf 81000834017446539126980612) (lf 3490133) (lf 1062977062656868400) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 138546786828312) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465358) (lf 105564659515436) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 130307900154029) (lf 122608164421682) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1269907) (lf 286744) (lf 8707800059272789360708) (lf 1269907)) (node (lf 35737953542169) (lf 1008916274136809496) (lf 35737953542169) (lf 35737953542169)) (node (lf 9003002018649834406084) (lf 139651667968076) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664461493) (lf 1044909887320358920) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12953313425) (lf 16912769148) (lf 12953313425) (lf 12953313425)) (node (lf 140200686117047) (lf 864793387331960860) (lf 140200686117047) (lf 140200686117047)) (node (lf 1810525) (lf 9371900854828492554298) (lf 1810525) (lf 1810525)) (node (lf 17114783983) (lf 1098981672567603212) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1122313) (lf 3408183) (lf 855787294433984550) (lf 1122313)) (node (lf 1400875) (lf 6862963493724590800912) (lf 1400875) (lf 1400875)) (node (lf 8560262138234951729288) (lf 9371864810638310735902) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449927719) (lf 122608164306980) (lf 7449927719) (lf 7449927719))) (node (node (lf 43432789811215) (lf 3490145) (lf 9003056040948131495986) (lf 43432789811215)) (node (lf 6863008549520194945170) (lf 1008898681950502936) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5436465229) (lf 9298059827641410191404) (lf 5436465229) (lf 5436465229)) (node (lf 140203773485263) (lf 122609506680912) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3691192343) (lf 107215269134364) (lf 3691192343) (lf 3691192343)) (node (lf 138001394393267) (lf 837756396002066460) (lf 138001394393267) (lf 138001394393267)) (node (lf 1728711) (lf 9371846808334429126708) (lf 1728711) (lf 1728711)) (node (lf 16577781943) (lf 8560145008904202862600) (lf 16577781943) (lf 16577781943))) (node (node (lf 1466531) (lf 1144016568389681187) (lf 1466531) (lf 1466531)) (node (lf 175926222979120) (lf 1135017065582231580) (lf 175926222979120) (lf 175926222979120)) (node (lf 16980353229) (lf 9371873836529263165504) (lf 16980353229) (lf 16980353229)) (node (lf 3293443) (lf 8781587005880947834894) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3522833) (lf 801730897383931940) (lf 1204357)) (node (lf 10846928731713944436742) (lf 1144026468625399884) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 125908377247941) (lf 7600815249972386922526) (lf 125908377247941) (lf 125908377247941)) (node (lf 876645) (lf 1004380791356112904) (lf 876645) (lf 876645))) (node (node (lf 900812294115631238) (lf 3195205) (lf 1098981674580869162) (lf 900812294115631238)) (node (lf 26941055082509) (lf 7527109330774125920272) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947140) (lf 7527091329569755938856) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638012073) (lf 950357389318963242) (lf 15638012073) (lf 15638012073))) (node (node (lf 1187857) (lf 3195253) (lf 1099005860212703288) (lf 1187857)) (node (lf 16443154597) (lf 900818886352863256) (lf 16443154597) (lf 16443154597)) (node (lf 123709085573321) (lf 116560447045686) (lf 123709085573321) (lf 123709085573321)) (node (lf 1657385143260282928) (lf 5239505895649074839560) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 3959660571) (lf 13087604776) (lf 3959660571) (lf 3959660571)) (node (lf 139100906021045) (lf 1144008871808172060) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101272265) (lf 9371846809433940754486) (lf 15101272265) (lf 15101272265)) (node (lf 16846315707) (lf 846767998806310924) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2483134469) (lf 3473695) (lf 1098968476816965668) (lf 2483134469)) (node (lf 22542605918217) (lf 756683904920027152) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503777927) (lf 109961766567966) (lf 15503777927) (lf 15503777927)) (node (lf 1925283) (lf 950352989259120652) (lf 1925283) (lf 1925283))) (node (node (lf 13624500363) (lf 3391821) (lf 127555966140464) (lf 13624500363)) (node (lf 1062944631225090188) (lf 92361661317144) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306960629957) (lf 9371846801737359360040) (lf 130306960629957) (lf 130306960629957)) (node (lf 15772246187) (lf 14161510448) (lf 15772246187) (lf 15772246187))) (node (node (lf 114908697059469) (lf 3441023) (lf 1062977068025610344) (lf 114908697059469)) (node (lf 1107989974220161190) (lf 1008908577555300376) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1728707) (lf 123158187999296) (lf 1728707) (lf 1728707)) (node (lf 13724904574675183108148) (lf 8560027915313891016712) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10551960965571011592206) (lf 12886237248) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823350956063) (lf 918833285130780700) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056413) (lf 8265006138411358617658) (lf 2056413) (lf 2056413)) (node (lf 16980353213) (lf 8707664920497642422284) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 4764803079) (lf 3244331) (lf 103365233475622) (lf 4764803079)) (node (lf 57727649128457) (lf 9297870661063897497616) (lf 57727649128457) (lf 57727649128457)) (node (lf 128106595147913) (lf 7822257243650597011486) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241445) (lf 1062972117136277518) (lf 15638241445) (lf 15638241445))) (node (node (lf 112709673787531) (lf 3490135) (lf 103366038847538) (lf 112709673787531)) (node (lf 92487031319406406334308386) (lf 819741997224149016) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 114912858267791) (lf 116559775957036) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127393965) (lf 14161510456) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14295670931) (lf 107214597963800) (lf 8781713142954398154832) (lf 14295670931)) (node (lf 11511025036863824265240) (lf 1144026463994478616) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 729111) (lf 123159530176596) (lf 729111) (lf 729111)) (node (lf 2023543) (lf 855758700152291336) (lf 2023543) (lf 2023543))) (node (node (lf 12886196368) (lf 1144013272338382900) (lf 12886196368) (lf 12886196368)) (node (lf 140200551833759) (lf 1008908577555300380) (lf 140200551833759) (lf 140200551833759)) (node (lf 6510321693) (lf 7600959383852160712768) (lf 6510321693) (lf 6510321693)) (node (lf 17114833089) (lf 6567779558648170446862) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 22541666230281) (lf 3178809) (lf 93462246850602) (lf 22541666230281)) (node (lf 10994736881380117200906) (lf 98965710602256) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5302231115) (lf 9372080983420424912926) (lf 5302231115) (lf 5302231115)) (node (lf 16577798375) (lf 1044957720103157796) (lf 16577798375) (lf 16577798375))) (node (node (lf 9961593089371192508422) (lf 3195235) (lf 107764756545592) (lf 9961593089371192508422)) (node (lf 8929061901273685835922) (lf 927836086473162776) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510223439) (lf 8265096202707324796972) (lf 6510223439) (lf 6510223439)) (node (lf 131407344877774) (lf 129757338894444) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 12282159251) (lf 123156241842204) (lf 12282159251) (lf 12282159251)) (node (lf 105015911276699) (lf 954849988058529820) (lf 105015911276699) (lf 105015911276699)) (node (lf 2023647) (lf 9371900851529957670964) (lf 2023647) (lf 2023647)) (node (lf 2007257) (lf 8707800026287440527368) (lf 2007257) (lf 2007257))) (node (node (lf 88255274414894044227608610) (lf 918841539252813888) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1597507) (lf 1135019264605519900) (lf 1597507) (lf 1597507)) (node (lf 1040479) (lf 9372081002112122585152) (lf 1040479) (lf 1040479)) (node (lf 3547567) (lf 747687701855387684) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3424537) (lf 7674647265562168016932) (lf 1204359)) (node (lf 100616656707719) (lf 1135030264486920288) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412634141899923931268) (lf 94568603549726) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 106994141370981130044981282) (lf 122604673695752) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1812045835) (lf 3162439) (lf 1062947375842476080) (lf 1812045835)) (node (lf 103915460059301) (lf 7527136352371890192400) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724082885) (lf 9371765736944066543656) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742763) (lf 950363986388828202) (lf 7315742763) (lf 7315742763))) (node (node (lf 26939175854089) (lf 3187075) (lf 1044939579771912254) (lf 26939175854089)) (node (lf 31339772796967) (lf 864791188308672536) (lf 31339772796967) (lf 31339772796967)) (node (lf 114912724066449) (lf 105565599039546) (lf 114912724066449) (lf 114912724066449)) (node (lf 7852679219) (lf 8707493781512778776584) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671579275) (lf 837764092583575587) (lf 10671579275) (lf 10671579275)) (node (lf 139100905971885) (lf 12885426204) (lf 139100905971885) (lf 139100905971885)) (node (lf 1007709) (lf 8265069186607118663734) (lf 1007709) (lf 1007709)) (node (lf 14020088513050675347548) (lf 765688906225369100) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1122437) (lf 3195173) (lf 1044938478649671716) (lf 1122437)) (node (lf 57727649128487) (lf 819734300642738192) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729796874309) (lf 123155906297886) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876069) (lf 1004407179904008204) (lf 1876069) (lf 1876069))) (node (node (lf 42334217674763) (lf 3359055) (lf 1044939574134423600) (lf 42334217674763)) (node (lf 3288703017) (lf 100059182235672) (lf 3288703017) (lf 3288703017)) (node (lf 8117504253868195217548) (lf 8265069178910537269288) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389501029) (lf 116012436029488) (lf 8389501029) (lf 8389501029))) (node (node (lf 9731940489) (lf 107212987195422) (lf 7674728344649111994430) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 918839882200645656) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327672045637) (lf 116561655005256) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104664576181) (lf 8560036922513145774088) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 86441664369572064459407374) (lf 13691543628) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823216672799) (lf 1144013269854748700) (lf 69823216672799) (lf 69823216672799)) (node (lf 1826971) (lf 9298059835337991585850) (lf 1826971) (lf 1826971)) (node (lf 69826975227967) (lf 1062926485121597452) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 11208302727) (lf 3211569) (lf 1062940778772693030) (lf 11208302727)) (node (lf 128104447402121) (lf 7527028265980833103888) (lf 128104447402121) (lf 128104447402121)) (node (lf 119310502109321) (lf 7379562407478526738462) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443547845) (lf 1004396186398179364) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552868493) (lf 3440987) (lf 1071954575231483954) (lf 112711552868493)) (node (lf 133602945179827) (lf 918821190502694936) (lf 133602945179827) (lf 133602945179827)) (node (lf 8781650092566125297862) (lf 7084369473998944649260) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1135037413930401964) (lf 116012436029496) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 14228553874) (lf 138551552344088) (lf 14228553874) (lf 14228553874)) (node (lf 11585104751532957843482) (lf 1135023662652096536) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 581655) (lf 139653010145376) (lf 581655) (lf 581655)) (node (lf 2023667) (lf 1098953083654176776) (lf 2023667) (lf 2023667))) (node (node (lf 15033958544) (lf 1135014320695902262) (lf 15033958544) (lf 15033958544)) (node (lf 1144019871287656606) (lf 927847081589604380) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 8389369933) (lf 9371846814931498893376) (lf 8389369933) (lf 8389369933)) (node (lf 2072769) (lf 1062927584633159694) (lf 2072769) (lf 2072769)))) (node (node (node (lf 79790579942186610048679940) (lf 3391803) (lf 801734195918815274) (lf 79790579942186610048679940)) (node (lf 837764100167843978) (lf 112159850332176) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13893214411) (lf 102265856147496) (lf 13893214411) (lf 13893214411)) (node (lf 16040911015) (lf 1098994318561935396) (lf 16040911015) (lf 16040911015))) (node (node (lf 113809185431691) (lf 3359079) (lf 130854501072952) (lf 113809185431691)) (node (lf 64324987412517) (lf 12080021528) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436448841) (lf 105565196386356) (lf 5436448841) (lf 5436448841)) (node (lf 7449976937) (lf 1062972120357503038) (lf 7449976937) (lf 7449976937))) (node (node (lf 819742003734659206) (lf 139651063988252) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 102816351084699) (lf 11274616860) (lf 102816351084699) (lf 102816351084699)) (node (lf 2023575) (lf 9297996782744185028662) (lf 2023575) (lf 2023575)) (node (lf 8523849851) (lf 639588116121894924) (lf 8523849851) (lf 8523849851))) (node (node (lf 95119098552453) (lf 954870336271843392) (lf 95119098552453) (lf 95119098552453)) (node (lf 1614019) (lf 1144027563506122780) (lf 1614019) (lf 1614019)) (node (lf 2089183) (lf 8265069196502723313736) (lf 2089183) (lf 2089183)) (node (lf 3293449) (lf 6567806592340562624548) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 90117) (lf 3293453) (lf 801730896981262372) (lf 90117)) (node (lf 125906229502117) (lf 1144019869408149568) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 1144052852273938460) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457348696) (lf 9298167931624653324364) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 110510650499207) (lf 3375425) (lf 1098971775351849002) (lf 110510650499207)) (node (lf 1417261) (lf 9371756716550672252944) (lf 1417261) (lf 1417261)) (node (lf 15772246155) (lf 116559507521576) (lf 15772246155) (lf 15772246155)) (node (lf 7047028777) (lf 116011094556710) (lf 7047028777) (lf 7047028777))) (node (node (lf 113810124955783) (lf 3375473) (lf 1071961172301299768) (lf 113810124955783)) (node (lf 12685058227) (lf 13690830872) (lf 12685058227) (lf 12685058227)) (node (lf 6510223433) (lf 138550545711156) (lf 6510223433) (lf 6510223433)) (node (lf 7449747505) (lf 1062963868517163088) (lf 7449747505) (lf 7449747505))) (node (node (lf 1261056277933662230) (lf 878307491057238046) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 9224227824150619963546) (lf 918826688060915740) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 5973385241) (lf 7822284278442500816950) (lf 5973385241) (lf 5973385241)) (node (lf 17114833147) (lf 738667307924226060) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1335443) (lf 3440925) (lf 103365099323428) (lf 1335443)) (node (lf 1035927981128999074) (lf 9663873040) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 4899528711) (lf 7527046288075924013086) (lf 4899528711) (lf 4899528711)) (node (lf 1876131) (lf 950373879711924232) (lf 1876131) (lf 1876131))) (node (node (lf 10403029131) (lf 3408201) (lf 127550328602672) (lf 10403029131)) (node (lf 130303739125901) (lf 8265060158517142978576) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871693) (lf 9371783751342576058408) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846266603) (lf 1044951123436044330) (lf 16846266603) (lf 16846266603))) (node (node (lf 44533509398541) (lf 3441021) (lf 1044942878306795588) (lf 44533509398541)) (node (lf 93696104730989123407855638) (lf 1135007169977434136) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008921229322158224) (lf 123157785346106) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007157) (lf 8781289765007005958152) (lf 2007157) (lf 2007157))) (node (node (lf 156132597514252) (lf 12214255651) (lf 156132597514252) (lf 156132597514252)) (node (lf 1135012671898681516) (lf 15033171996) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1007691) (lf 9298167919530025418806) (lf 1007691) (lf 1007691)) (node (lf 1711436585663037532) (lf 103363488645132) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 13221601413) (lf 3162407) (lf 8707718976887310499876) (lf 13221601413)) (node (lf 26940786647049) (lf 1008885487810871312) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135754527527676485877828) (lf 7084369466302363254814) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693605) (lf 122605076414478) (lf 7315693605) (lf 7315693605))) (node (node (lf 42334217805837) (lf 3391829) (lf 1044949469739221040) (lf 42334217805837)) (node (lf 3288670225) (lf 113254932381720) (lf 3288670225) (lf 3288670225)) (node (lf 1695823) (lf 98967589650476) (lf 1695823) (lf 1695823)) (node (lf 110016824868412175078228012) (lf 130856849883184) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1204243) (lf 13086457880) (lf 8781695118660283990078) (lf 1204243)) (node (lf 35737953558553) (lf 1144019866924613656) (lf 35737953558553) (lf 35737953558553)) (node (lf 14832804037) (lf 116561923440716) (lf 14832804037) (lf 14832804037)) (node (lf 16443547829) (lf 855758700152225800) (lf 16443547829) (lf 16443547829))) (node (node (lf 12819095695) (lf 15033172035) (lf 12819095695) (lf 12819095695)) (node (lf 106115691405471) (lf 1008906378532012060) (lf 106115691405471) (lf 106115691405471)) (node (lf 1663131) (lf 9371873833230728282170) (lf 1663131) (lf 1663131)) (node (lf 17114816759) (lf 1044938477039058956) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 11208417415) (lf 3375413) (lf 1044926379994841126) (lf 11208417415)) (node (lf 1044928033423917192) (lf 9371702673355143708688) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8560262142083443769540) (lf 9371810767442782191646) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449944167) (lf 116009483042852) (lf 7449944167) (lf 7449944167))) (node (node (lf 918828891447050372) (lf 3408225) (lf 8707718984583891894322) (lf 918828891447050372)) (node (lf 133603213631667) (lf 900812289282998296) (lf 133603213631667) (lf 133603213631667)) (node (lf 1712209) (lf 7379535393577343860780) (lf 1712209) (lf 1712209)) (node (lf 8523735143) (lf 116011631607876) (lf 8523735143) (lf 8523735143))) (node (node (lf 1677910035) (lf 1597468) (lf 1677910035) (lf 1677910035)) (node (lf 105016045559963) (lf 10603446300) (lf 105016045559963) (lf 105016045559963)) (node (lf 1777863) (lf 8264979113515059462196) (lf 1777863) (lf 1777863)) (node (lf 16577880247) (lf 1071960074534895624) (lf 16577880247) (lf 16577880247))) (node (node (lf 1351843) (lf 864793387533336634) (lf 1351843) (lf 1351843)) (node (lf 175926223028280) (lf 918844280247222300) (lf 175926223028280) (lf 175926223028280)) (node (lf 16980386013) (lf 7822347334334842257472) (lf 16980386013) (lf 16980386013)) (node (lf 3219847) (lf 1044938477173276686) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326223) (lf 1044925280483147812) (lf 77978150488493595035746308)) (node (lf 8412526037914533249156) (lf 1144024267454660680) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907840344261) (lf 7084306415907579953182) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843417) (lf 9298167936022699835476) (lf 1843417) (lf 1843417))) (node (node (lf 756683911430455428) (lf 3506497) (lf 1044938479052324906) (lf 756683911430455428)) (node (lf 24741897609229) (lf 9297978747454954586128) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 6715425583125804515368) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108608430249) (lf 1004417077253636134) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 927828394321764490) (lf 3506545) (lf 1062963868517138488) (lf 927828394321764490)) (node (lf 16443154611) (lf 16912449560) (lf 16443154611) (lf 16443154611)) (node (lf 114912858317001) (lf 109963377180726) (lf 114912858317001) (lf 114912858317001)) (node (lf 7047094321) (lf 1099005867393450088) (lf 7047094321) (lf 7047094321))) (node (node (lf 2080612379) (lf 1134996726899245086) (lf 2080612379) (lf 2080612379)) (node (lf 106115557187757) (lf 11543085084) (lf 106115557187757) (lf 106115557187757)) (node (lf 15101272277) (lf 7527172402059630149686) (lf 15101272277) (lf 15101272277)) (node (lf 17114816755) (lf 7674584201973245181964) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 872488965) (lf 3359007) (lf 1044925280483213348) (lf 872488965)) (node (lf 1384489) (lf 864770297587499024) (lf 1384489) (lf 1384489)) (node (lf 13490512007) (lf 100066161770526) (lf 13490512007) (lf 13490512007)) (node (lf 1892515) (lf 1099000913752653832) (lf 1892515) (lf 1892515))) (node (node (lf 11476787339) (lf 3244363) (lf 104466221613104) (lf 11476787339)) (node (lf 130304812884109) (lf 9371954874934276915216) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960662733) (lf 9298023796645367906344) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040943819) (lf 1098994318964588586) (lf 16040943819) (lf 16040943819))) (node (node (lf 10035389090457605734408) (lf 3359103) (lf 1062963873886077008) (lf 10035389090457605734408)) (node (lf 105015642742935) (lf 918836583665713176) (lf 105015642742935) (lf 105015642742935)) (node (lf 680003) (lf 112163071557696) (lf 680003) (lf 680003)) (node (lf 68727329300533) (lf 738665109437841416) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1279072873654468620) (lf 12482723875) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 69823350956091) (lf 837768490630152220) (lf 69823350956091) (lf 69823350956091)) (node (lf 1827037) (lf 7527136375461634375738) (lf 1827037) (lf 1827037)) (node (lf 16980549821) (lf 1098955282677366796) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1105927) (lf 3309863) (lf 9003074047650059616292) (lf 1105927)) (node (lf 57727112224777) (lf 86871082516496) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147973) (lf 7379535385880762466334) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906709733) (lf 1004410478573158414) (lf 15906709733) (lf 15906709733))) (node (node (lf 81000834017453136398098442) (lf 3539285) (lf 1071984262045827120) (lf 81000834017453136398098442)) (node (lf 32439284441139) (lf 139646432673816) (lf 32439284441139) (lf 32439284441139)) (node (lf 100949364644900102929432590) (lf 109962706092076) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127590605) (lf 950363986925699122) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1466515) (lf 1335320) (lf 8781587035567761784900) (lf 1466515)) (node (lf 31339638497305) (lf 1144024264971190296) (lf 31339638497305) (lf 31339638497305)) (node (lf 729171) (lf 116562057658446) (lf 729171) (lf 729171)) (node (lf 139104664330421) (lf 1071931485487235080) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 15100797073) (lf 16913031292) (lf 15100797073) (lf 15100797073)) (node (lf 105015911309471) (lf 900822184887795740) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321749) (lf 9371954898024021098554) (lf 6510321749) (lf 6510321749)) (node (lf 17114718399) (lf 8707800028486463782924) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 13745036271623) (lf 3424567) (lf 1044938478783889446) (lf 13745036271623)) (node (lf 10994520700901422022666) (lf 7379472327789397770256) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8560262142083443769480) (lf 8265069173412979130398) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 6912794663) (lf 950363985986175012) (lf 6912794663) (lf 6912794663))) (node (node (lf 43432789794827) (lf 3514795) (lf 9003074055346641010738) (lf 43432789794827)) (node (lf 8929061901273753084066) (lf 1134999473395925016) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53331750412361) (lf 9371846803936382615596) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773452495) (lf 127557510332520) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2080563219) (lf 113260637044764) (lf 2080563219) (lf 2080563219)) (node (lf 103916399583387) (lf 900806791724777500) (lf 103916399583387) (lf 103916399583387)) (node (lf 2023635) (lf 9371864822732938641460) (lf 2023635) (lf 2023635)) (node (lf 2023669) (lf 8707718961494147710984) (lf 2023669) (lf 2023669))) (node (node (lf 1351717) (lf 1144016568389754938) (lf 1351717) (lf 1351717)) (node (lf 12953575613) (lf 1144024264971190300) (lf 12953575613) (lf 12953575613)) (node (lf 1135030266232471756) (lf 9298113881832055013440) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3326211) (lf 8781695092272004923406) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335429) (lf 3391763) (lf 846774597486788644) (lf 1335429)) (node (lf 10847144912192706764834) (lf 1008922877850550356) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 117111747289221) (lf 8264898036627138740254) (lf 117111747289221) (lf 117111747289221)) (node (lf 876647) (lf 1004392885984198664) (lf 876647) (lf 876647))) (node (node (lf 900812294115631236) (lf 3227973) (lf 9003074050948594499626) (lf 900812294115631236)) (node (lf 59926672416805) (lf 9297996761853464100880) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344237589254090412032012) (lf 7600878305864728363048) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1049465172316979368) (lf 116009885696042) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9346855575561) (lf 3277173) (lf 1099008059235991608) (lf 9346855575561)) (node (lf 1098981675319574692) (lf 954862082686615576) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 114912858284177) (lf 123157516910646) (lf 114912858284177) (lf 114912858284177)) (node (lf 1657385142991847472) (lf 630578717843881992) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 2080595987) (lf 878307491728326696) (lf 2080595987) (lf 2080595987)) (node (lf 139100906021037) (lf 12080021532) (lf 139100906021037) (lf 139100906021037)) (node (lf 1843417) (lf 8265060179407863906358) (lf 1843417) (lf 1843417)) (node (lf 16846250171) (lf 8707610877302113878028) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4630618117) (lf 3490079) (lf 855787294299766820) (lf 4630618117)) (node (lf 57727112241189) (lf 774698303697944592) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486430125394151096454) (lf 112160789856286) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990851) (lf 116007872364556) (lf 1990851) (lf 1990851))) (node (node (lf 7453250302387237781643) (lf 3440973) (lf 129754989428784) (lf 7453250302387237781643)) (node (lf 1062952877763674252) (lf 94560953008152) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130305886822541) (lf 8265060171711282511912) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023324234301610) (lf 14966816816) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731956873) (lf 3473791) (lf 1071984267280367720) (lf 9731956873)) (node (lf 1107989974220161174) (lf 1135009369000722456) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1990867) (lf 138551351017536) (lf 1990867) (lf 1990867)) (node (lf 16980549875) (lf 747672308155727880) (lf 16980549875) (lf 16980549875))) (node (node (lf 10551960982613777399830) (lf 12885450816) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 34638576148511) (lf 927840484519739420) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810587) (lf 9298023806540972556346) (lf 1810587) (lf 1810587)) (node (lf 139104664527037) (lf 9002812825677532119052) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 2617368583) (lf 3309867) (lf 855775192826642470) (lf 2617368583)) (node (lf 57728185999369) (lf 92368640737296) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035269) (lf 8264979101420431556638) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443613413) (lf 1071979316391034894) (lf 16443613413) (lf 16443613413))) (node (node (lf 112711552835723) (lf 3539287) (lf 855781789896474674) (lf 112711552835723)) (node (lf 92487031301390908245950482) (lf 837756396002066456) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 131405666967695) (lf 123156845821996) (lf 131405666967695) (lf 131405666967695)) (node (lf 1135037413930598604) (lf 14966816824) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 14295670917) (lf 107215269134360) (lf 9003074071839315427408) (lf 14295670917)) (node (lf 1531963) (lf 954876376337989656) (lf 1531963) (lf 1531963)) (node (lf 680007) (lf 138552693194836) (lf 680007) (lf 680007)) (node (lf 8523800691) (lf 936823494652919816) (lf 8523800691) (lf 8523800691))) (node (node (lf 15033680016) (lf 878307492667850806) (lf 15033680016) (lf 15033680016)) (node (lf 1144019871287689398) (lf 1144016568389681180) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 6241820749) (lf 7822320312737077985344) (lf 6241820749) (lf 6241820749)) (node (lf 2089185) (lf 846770197963816974) (lf 2089185) (lf 2089185)))) (node (node (node (lf 40133852274697) (lf 3211577) (lf 103365501911082) (lf 40133852274697)) (node (lf 102815948431499) (lf 100065222246416) (lf 102815948431499) (lf 102815948431499)) (node (lf 7181279307) (lf 94569274638376) (lf 7181279307) (lf 7181279307)) (node (lf 15638257863) (lf 1062965521542905892) (lf 15638257863) (lf 15638257863))) (node (node (lf 9961593097067841052682) (lf 3228003) (lf 114361826410552) (lf 9961593097067841052682)) (node (lf 1482805) (lf 954857684640038936) (lf 1482805) (lf 1482805)) (node (lf 53331750412305) (lf 9372080991117006307372) (lf 53331750412305) (lf 53331750412305)) (node (lf 139654017663182) (lf 130856045215854) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 10671546503) (lf 123158389325852) (lf 10671546503) (lf 10671546503)) (node (lf 138001528610995) (lf 1008893184392282140) (lf 138001528610995) (lf 138001528610995)) (node (lf 1826967) (lf 9372080995515052818484) (lf 1826967) (lf 1826967)) (node (lf 1908953) (lf 8781587002582412951560) (lf 1908953) (lf 1908953))) (node (node (lf 88255274378863047984037892) (lf 927847081589604387) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 565315) (lf 1144026463994478620) (lf 565315) (lf 565315)) (node (lf 778271) (lf 7600977402648716738632) (lf 778271) (lf 778271)) (node (lf 3178761) (lf 8560036937906308562980) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597575) (lf 3490073) (lf 8560090981101837107236) (lf 1597575)) (node (lf 127005875314855) (lf 1144037463741677664) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670170696942895236) (lf 6641602572536254922782) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892581) (lf 122604673761288) (lf 1892581) (lf 1892581))) (node (node (lf 2885787659) (lf 3211591) (lf 1098976173398310960) (lf 2885787659)) (node (lf 95119232770189) (lf 7600923328666862616592) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323595) (lf 7084387486198430908456) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449960523) (lf 950367284923760682) (lf 7449960523) (lf 7449960523))) (node (node (lf 44531361898505) (lf 3219847) (lf 1062953978281427006) (lf 44531361898505)) (node (lf 65424767508531) (lf 900819985864507416) (lf 65424767508531) (lf 65424767508531)) (node (lf 123709085556881) (lf 109963645616186) (lf 123709085556881) (lf 123709085556881)) (node (lf 16443662515) (lf 6124958618387998687240) (lf 16443662515) (lf 16443662515))) (node (node (lf 12550660251) (lf 878307491996762156) (lf 12550660251) (lf 12550660251)) (node (lf 864795044787683500) (lf 13422362652) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 761883) (lf 9371873831031705026614) (lf 761883) (lf 761883)) (node (lf 1711436586065756268) (lf 846770197829599244) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 11074084997) (lf 3227941) (lf 1062952877159186468) (lf 11074084997)) (node (lf 31338833174537) (lf 837748699420655632) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120437257) (lf 138549069316126) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852597349) (lf 1004392886386851854) (lf 7852597349) (lf 7852597349))) (node (node (lf 15944059559941) (lf 3408207) (lf 1062953972912341040) (lf 15944059559941)) (node (lf 35737416605713) (lf 102258473926680) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707800064226900869260) (lf 9371873823335123632168) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389501005) (lf 127557509644336) (lf 8389501005) (lf 8389501005))) (node (node (lf 114908697043081) (lf 1597475) (lf 8560172060188781084734) (lf 114908697043081)) (node (lf 35737953558581) (lf 927847081589604376) (lf 35737953558581) (lf 35737953558581)) (node (lf 102762974726248130400632900) (lf 123158724870216) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 134706483601589) (lf 846770197561163784) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10671579279) (lf 13691805772) (lf 10671579279) (lf 10671579279)) (node (lf 11732417495893935570974) (lf 837769590141796380) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1728715) (lf 9371846811632964010042) (lf 1728715) (lf 1728715)) (node (lf 14093884496544902529118) (lf 1098955282677432332) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13355786375) (lf 3244337) (lf 1071947978161651750) (lf 13355786375)) (node (lf 128104447385737) (lf 7600815242275805528080) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595131529) (lf 7527136360068471586846) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547813) (lf 116009482977316) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552835717) (lf 3490139) (lf 855787295239290930) (lf 112711552835717)) (node (lf 102816485367955) (lf 1134993975837704216) (lf 102816485367955) (lf 102816485367955)) (node (lf 8191291231262545068174) (lf 7379517379178834346028) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298226494919463764140) (lf 127558314950712) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 116560313335940) (lf 139651063988248) (lf 116560313335940) (lf 116560313335940)) (node (lf 11585104749883086422042) (lf 1144030862041055256) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 974871) (lf 139654889193596) (lf 974871) (lf 974871)) (node (lf 2089207) (lf 882808890184990728) (lf 2089207) (lf 2089207))) (node (node (lf 303139) (lf 1144014371850010678) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 954868679756480540) (lf 1581121) (lf 1581121)) (node (lf 6241755165) (lf 7600977398250670227520) (lf 6241755165) (lf 6241755165)) (node (lf 1843393) (lf 9002812826777043746830) (lf 1843393) (lf 1843393)))) (node (node (node (lf 79791760605864921497911300) (lf 3506491) (lf 8707664936990316838954) (lf 79791760605864921497911300)) (node (lf 1053944578930204834) (lf 116557896908816) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 15772262603) (lf 105564391079976) (lf 15772262603) (lf 15772262603)) (node (lf 16577781927) (lf 1099000915631702052) (lf 16577781927) (lf 16577781927))) (node (node (lf 87420906365063) (lf 3342697) (lf 134153036005432) (lf 87420906365063)) (node (lf 64325255864357) (lf 12214255640) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535388905489) (lf 112162266251316) (lf 44535388905489) (lf 44535388905489)) (node (lf 7449976913) (lf 1071979319612260414) (lf 7449976913) (lf 7449976913))) (node (node (lf 31337759301641) (lf 10940039198) (lf 31337759301641) (lf 31337759301641)) (node (lf 138001260109995) (lf 819747494782369820) (lf 138001260109995) (lf 138001260109995)) (node (lf 9076798002143725928598) (lf 9371783759039157452854) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8389615675) (lf 846754804666581004) (lf 8389615675) (lf 8389615675))) (node (node (lf 125905692598437) (lf 1008911880586788928) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630403) (lf 1135023662652096540) (lf 1630403) (lf 1630403)) (node (lf 1826975) (lf 9298167929425630068808) (lf 1826975) (lf 1826975)) (node (lf 3326217) (lf 765702100364902436) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 90119) (lf 3162383) (lf 90163711967268) (lf 90119)) (node (lf 6641602578041397330052) (lf 1144021520621748288) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115941660810297348) (lf 92369580261406) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457348688) (lf 9371954907919625748556) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 92918464454789) (lf 3408193) (lf 855787294702420010) (lf 92918464454789)) (node (lf 26941055131685) (lf 6863008529720864587792) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634004080183119200394) (lf 123156577386536) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13282128667113555558440) (lf 122608164323366) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 711647915559436422) (lf 3408241) (lf 1098982770468175928) (lf 711647915559436422)) (node (lf 134702859460787) (lf 13825064984) (lf 134702859460787) (lf 134702859460787)) (node (lf 53331750363153) (lf 139650057355316) (lf 53331750363153) (lf 53331750363153)) (node (lf 7315726417) (lf 1062972121565462608) (lf 7315726417) (lf 7315726417))) (node (node (lf 10330573028832560988168) (lf 918841536971112478) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9224218816401005428890) (lf 954855485616750620) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510288969) (lf 8265006136212335362102) (lf 6510288969) (lf 6510288969)) (node (lf 16980599027) (lf 6567779557548658819084) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1597587) (lf 3473693) (lf 855774093315080228) (lf 1597587)) (node (lf 1035920284480454790) (lf 810727101253746704) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98531217785703672605851654) (lf 9297933719155262193694) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925351) (lf 1004417075240370184) (lf 1925351) (lf 1925351))) (node (node (lf 11476770955) (lf 3424585) (lf 129749620293680) (lf 11476770955)) (node (lf 103915460010125) (lf 9371864802941729341456) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301381) (lf 7379562412976084877352) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726091) (lf 1044957720505810986) (lf 15906726091) (lf 15906726091))) (node (node (lf 44533509398537) (lf 3473789) (lf 1062957276816310340) (lf 44533509398537)) (node (lf 93696104730989123407757334) (lf 1144014369366392856) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1008921229187940496) (lf 138550948364346) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 68727329415253) (lf 6125057697579801018376) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1279072873654468620) (lf 12215148598) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1564735) (lf 16912449564) (lf 1564735) (lf 1564735)) (node (lf 614427) (lf 9371954895824997842998) (lf 614427) (lf 614427)) (node (lf 16980599021) (lf 882782497342357516) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 1351813) (lf 3211559) (lf 8781505953182282924068) (lf 1351813)) (node (lf 57727649128485) (lf 1134986279256293392) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135164195684672269221896) (lf 8264961087021922041886) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564549) (lf 116011094360078) (lf 7852564549) (lf 7852564549))) (node (node (lf 80999653353768227677749252) (lf 3424597) (lf 1062963868517138480) (lf 80999653353768227677749252)) (node (lf 4362477585) (lf 116553869918232) (lf 4362477585) (lf 4362477585)) (node (lf 100949364644900102929465414) (lf 100067101294636) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127639757) (lf 116010422566962) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10109185075051814371347) (lf 107212987154456) (lf 9003056047545201262654) (lf 10109185075051814371347)) (node (lf 31339772715033) (lf 927851479636181016) (lf 31339772715033) (lf 31339772715033)) (node (lf 16443482325) (lf 123158993305676) (lf 16443482325) (lf 16443482325)) (node (lf 16443416757) (lf 882780298319101960) (lf 16443416757) (lf 16443416757))) (node (node (lf 105014031999119) (lf 15033983072) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200686117051) (lf 1135007169977434140) (lf 140200686117051) (lf 140200686117051)) (node (lf 2056347) (lf 8265096210403906191418) (lf 2056347) (lf 2056347)) (node (lf 17114816751) (lf 1062952875548573708) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 13356032135) (lf 3424565) (lf 1062940778772758566) (lf 13356032135)) (node (lf 127554691580040) (lf 94567664025616) (lf 127554691580040) (lf 127554691580040)) (node (lf 7969930299079227113608) (lf 9371846796239801221150) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047274535) (lf 122606552809508) (lf 7047274535) (lf 7047274535))) (node (node (lf 918828891648401540) (lf 3440993) (lf 9002893911361545863218) (lf 918828891648401540)) (node (lf 133602945163411) (lf 927833887449874456) (lf 133602945163411) (lf 133602945163411)) (node (lf 44535523156041) (lf 7600896322462261133356) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523735119) (lf 122608701374532) (lf 8523735119) (lf 8523735119))) (node (node (lf 2080579607) (lf 100066497314844) (lf 2080579607) (lf 2080579607)) (node (lf 103916399648939) (lf 810734797835190300) (lf 103916399648939) (lf 103916399648939)) (node (lf 2023641) (lf 9371783757939645825076) (lf 2023641) (lf 2023641)) (node (lf 17114783975) (lf 7231979435594699227144) (lf 17114783975) (lf 17114783975))) (node (node (lf 1368227) (lf 1008908582051905594) (lf 1368227) (lf 1368227)) (node (lf 175926223028272) (lf 927851479636181020) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832804045) (lf 8265069192104676802624) (lf 14832804045) (lf 14832804045)) (node (lf 3227907) (lf 1062952875682791438) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1106053) (lf 3408145) (lf 1062939679261065252) (lf 1106053)) (node (lf 8412526040113556504708) (lf 1144024264971190339) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713432342661) (lf 7379454321087469649950) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843409) (lf 9371954912317672259668) (lf 1843409) (lf 1843409))) (node (node (lf 900799099506311300) (lf 3522881) (lf 1062952877561839658) (lf 900799099506311300)) (node (lf 59926403964965) (lf 9371765723749927010320) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162573) (lf 8264952085320225423400) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638241481) (lf 1062972118746890278) (lf 15638241481) (lf 15638241481))) (node (node (lf 927828394321764486) (lf 3539313) (lf 1071971067906097208) (lf 927828394321764486)) (node (lf 12685058213) (lf 17046683672) (lf 12685058213) (lf 12685058213)) (node (lf 123709085573325) (lf 112162400469046) (lf 123709085573325) (lf 123709085573325)) (node (lf 1657385143260479568) (lf 1071986468652433516) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1946378259) (lf 1135014319085289502) (lf 1946378259) (lf 1946378259)) (node (lf 139101174472891) (lf 819749693805658140) (lf 139101174472891) (lf 139101174472891)) (node (lf 14564368585) (lf 8265042165009354391606) (lf 14564368585) (lf 14564368585)) (node (lf 17114816747) (lf 8707601870102859120652) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 2483101701) (lf 3408159) (lf 1062939679261130788) (lf 2483101701)) (node (lf 26940786663461) (lf 1134986279256260624) (lf 26940786663461) (lf 26940786663461)) (node (lf 15503843527) (lf 102265185058846) (lf 15503843527) (lf 15503843527)) (node (lf 1990891) (lf 950349690724188172) (lf 1990891) (lf 1990891))) (node (node (lf 13624270987) (lf 3342667) (lf 107764756545584) (lf 13624270987)) (node (lf 846771849111306380) (lf 9372080975723843518480) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121510062301325) (lf 9371810772940340330536) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943787) (lf 1099000916034355242) (lf 16040943787) (lf 16040943787))) (node (node (lf 79724190736521) (lf 3383707) (lf 1071971073140834384) (lf 79724190736521)) (node (lf 135802505322663) (lf 927843783054671896) (lf 135802505322663) (lf 135802505322663)) (node (lf 679955) (lf 113262583201856) (lf 679955) (lf 679955)) (node (lf 68727329169461) (lf 846766899026231304) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 156136825397260) (lf 13087752250) (lf 156136825397260) (lf 156136825397260)) (node (lf 35738356211743) (lf 864790088797028380) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810643) (lf 7600923351756606799930) (lf 1810643) (lf 1810643)) (node (lf 16980484317) (lf 801717703244398604) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1006706695) (lf 3162411) (lf 9003083054849314373668) (lf 1006706695)) (node (lf 31339370061833) (lf 6862900443329807499280) (lf 31339370061833) (lf 31339370061833)) (node (lf 110514274869385) (lf 7527109338470707314718) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443580645) (lf 1004417075643023374) (lf 16443580645) (lf 16443580645))) (node (node (lf 81000834017453136398098436) (lf 3359063) (lf 1071986461069115440) (lf 81000834017453136398098436)) (node (lf 30240126951443) (lf 774706000279355416) (lf 30240126951443) (lf 30240126951443)) (node (lf 131405666967755) (lf 112161729380396) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104127590573) (lf 1098994319501459506) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12013723795) (lf 548888) (lf 8707908152260916215888) (lf 12013723795)) (node (lf 35737953443865) (lf 1008918473160097816) (lf 35737953443865) (lf 35737953443865)) (node (lf 729159) (lf 123159127523406) (lf 729159) (lf 729159)) (node (lf 134705544077493) (lf 7674647250169005228040) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 15101075615) (lf 17046986878) (lf 15101075615) (lf 15101075615)) (node (lf 140200551866551) (lf 918836583665713180) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510321741) (lf 9372080998813587701818) (lf 6510321741) (lf 6510321741)) (node (lf 9408965512754617893054) (lf 8781587004781436207116) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 40133852209159) (lf 3506487) (lf 1062952877293404198) (lf 40133852209159)) (node (lf 10994736881380184383522) (lf 9297933711458680799248) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8560262142083443753096) (lf 9298086841542593069086) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108203214782563847118569510) (lf 1004407181514620964) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 43432789794823) (lf 3539297) (lf 9003083062545895768114) (lf 43432789794823)) (node (lf 8929043885775664726162) (lf 1144006672784883736) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436465225) (lf 8265060173910305767468) (lf 5436465225) (lf 5436465225)) (node (lf 1144045712696983758) (lf 127558315638888) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 3691241495) (lf 116559171977244) (lf 3691241495) (lf 3691241495)) (node (lf 138001394393259) (lf 918821190502694940) (lf 138001394393259) (lf 138001394393259)) (node (lf 1728663) (lf 8265096207105371308084) (lf 1728663) (lf 1728663)) (node (lf 2023657) (lf 7674728314962298044424) (lf 2023657) (lf 2023657))) (node (node (lf 29140078370853) (lf 900827140743299136) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581247) (lf 927853678659469340) (lf 1581247) (lf 1581247)) (node (lf 794719) (lf 9371900858127027437632) (lf 794719) (lf 794719)) (node (lf 3350935) (lf 747687701318516772) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3375385) (lf 7010564478907416199204) (lf 1597573)) (node (lf 10847144904496058220550) (lf 1144030866671910996) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 125907840311429) (lf 9297915704756752678942) (lf 125907840311429) (lf 125907840311429)) (node (lf 942183) (lf 950352988990685192) (lf 942183) (lf 942183))) (node (node (lf 1138699) (lf 3293509) (lf 97860293378096) (lf 1138699)) (node (lf 59926672416781) (lf 9371783738148436525072) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939109294114947084) (lf 8264961092519480180776) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1925227) (lf 116011094589482) (lf 1925227) (lf 1925227))) (node (node (lf 26939175854093) (lf 3252619) (lf 1099009158747635768) (lf 26939175854093)) (node (lf 1499191) (lf 1144013269854748696) (lf 1499191) (lf 1499191)) (node (lf 123709085573265) (lf 138550679928886) (lf 123709085573265) (lf 123709085573265)) (node (lf 1657384043480219696) (lf 846753704886501384) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 3959676955) (lf 13087637548) (lf 3959676955) (lf 3959676955)) (node (lf 106115557138605) (lf 12214255644) (lf 106115557138605) (lf 106115557138605)) (node (lf 1777865) (lf 9298077847537477845046) (lf 1777865) (lf 1777865)) (node (lf 9372081034555501134010) (lf 765688905688498188) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 4630814725) (lf 3522847) (lf 882808892064038948) (lf 4630814725)) (node (lf 31339370061863) (lf 9663905808) (lf 31339370061863) (lf 31339370061863)) (node (lf 1646665) (lf 113260301500446) (lf 1646665) (lf 1646665)) (node (lf 1990819) (lf 116011094343692) (lf 1990819) (lf 1990819))) (node (node (lf 1155085) (lf 3457357) (lf 130854501072944) (lf 1155085)) (node (lf 1062952877763625100) (lf 229400) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130306960629901) (lf 9298077839840896450600) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941613) (lf 122608297689136) (lf 1941613) (lf 1941613))) (node (node (lf 114908697059465) (lf 3506559) (lf 1071986466303623276) (lf 114908697059465)) (node (lf 1107986125593821334) (lf 1144016568389681176) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1728659) (lf 139650862661696) (lf 1728659) (lf 1728659)) (node (lf 16443662549) (lf 747672308692598792) (lf 16443662549) (lf 16443662549))) (node (node (lf 10551960982613777399822) (lf 13087801408) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823216705591) (lf 1008905279020367900) (lf 69823216705591) (lf 69823216705591)) (node (lf 1827019) (lf 9371810782835944980538) (lf 1827019) (lf 1827019)) (node (lf 9335178535360133824700) (lf 103363488710668) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 9597689991) (lf 3326251) (lf 936839987327270950) (lf 9597689991)) (node (lf 92919941079177) (lf 6715371526736136437776) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455598217) (lf 9297996769550045495326) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676933) (lf 1004393987374891044) (lf 15906676933) (lf 15906676933))) (node (node (lf 95117487743109) (lf 3359067) (lf 882803388063350834) (lf 95117487743109)) (node (lf 102816619602099) (lf 864777994168942616) (lf 102816619602099) (lf 102816619602099)) (node (lf 113813078204559) (lf 138550008840236) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135037413930598572) (lf 122608297689144) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12080791684) (lf 112163272884248) (lf 8781713156148537688168) (lf 12080791684)) (node (lf 34638576115755) (lf 1135020364117164056) (lf 34638576115755) (lf 34638576115755)) (node (lf 778263) (lf 139652204838996) (lf 778263) (lf 778263)) (node (lf 8523800679) (lf 1044909887320424456) (lf 8523800679) (lf 8523800679))) (node (node (lf 15033958558) (lf 954870335600754742) (lf 15033958558) (lf 15033958558)) (node (lf 9371810785588751548574) (lf 900825483422728220) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 8389369941) (lf 8265042170506912530496) (lf 8389369941) (lf 8389369941)) (node (lf 2089153) (lf 103363622862862) (lf 2089153) (lf 2089153)))) (node (node (node (lf 40134926016521) (lf 3277113) (lf 1062942977795948586) (lf 40134926016521)) (node (lf 129205167038635) (lf 102264245534736) (lf 129205167038635) (lf 129205167038635)) (node (lf 7181295691) (lf 98967321215016) (lf 7181295691) (lf 7181295691)) (node (lf 15638257831) (lf 1062972118612672548) (lf 15638257831) (lf 15638257831))) (node (node (lf 9961593097067841052678) (lf 3309923) (lf 127555966140472) (lf 9961593097067841052678)) (node (lf 31339638579237) (lf 1008900880973791256) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436465169) (lf 100067638165556) (lf 5436465169) (lf 5436465169)) (node (lf 139654017630414) (lf 130856850522222) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 12282224791) (lf 138551552344092) (lf 12282224791) (lf 12282224791)) (node (lf 105015911211163) (lf 1134993975837704220) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023623) (lf 7084387493895012302902) (lf 2023623) (lf 2023623)) (node (lf 135256306680024) (lf 9002947931467330224136) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 88255274414891845003001860) (lf 927847087293972544) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 581699) (lf 1008919572671741980) (lf 581699) (lf 581699)) (node (lf 1843423) (lf 8265060189303468556360) (lf 1843423) (lf 1843423)) (node (lf 3211529) (lf 9002758795676143108132) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204363) (lf 3522841) (lf 8707664933691781955620) (lf 1204363)) (node (lf 127004935774343) (lf 1144052854756982908) (lf 127004935774343) (lf 127004935774343)) (node (lf 8412670172895966150788) (lf 6715389548831227346974) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925349) (lf 116011094310920) (lf 1925349) (lf 1925349))) (node (node (lf 5033271307) (lf 3293511) (lf 12616925232) (lf 5033271307)) (node (lf 130303739125925) (lf 9298023783451228373008) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724082829) (lf 7600896320263237877800) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449960491) (lf 1004410480452206634) (lf 7449960491) (lf 7449960491))) (node (node (lf 44533509398543) (lf 3375485) (lf 1071961177536184382) (lf 44533509398543)) (node (lf 34638441930791) (lf 918834384642424856) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709085524113) (lf 112162668904506) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577880243) (lf 639585917098639368) (lf 16577880243) (lf 16577880243))) (node (node (lf 12550627475) (lf 900814488306286627) (lf 12550627475) (lf 12550627475)) (node (lf 1135012671898730676) (lf 13690830876) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 778315) (lf 8265096208204882935862) (lf 778315) (lf 778315)) (node (lf 1711436586065756252) (lf 8707628891700623392780) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 13221568645) (lf 3260709) (lf 1071960076413943844) (lf 13221568645)) (node (lf 57728185999399) (lf 864770297587531792) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933166948361) (lf 139648580960286) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047258181) (lf 1004393985898496014) (lf 7047258181) (lf 7047258181))) (node (node (lf 24740957921293) (lf 3457359) (lf 1071961172301299760) (lf 24740957921293)) (node (lf 4362477613) (lf 105557411463192) (lf 4362477613) (lf 4362477613)) (node (lf 8707854109071898132620) (lf 9298167911833444024360) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389500973) (lf 127558314950704) (lf 8389500973) (lf 8389500973))) (node (node (lf 14026940557) (lf 878288798419763216) (lf 8707746012778725933118) (lf 14026940557)) (node (lf 31339772813353) (lf 954868679756480536) (lf 31339772813353) (lf 31339772813353)) (node (lf 12544200349672429731908) (lf 138551887888456) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16980549845) (lf 7674611221371986198536) (lf 16980549845) (lf 16980549845))) (node (node (lf 12819095707) (lf 13826023502) (lf 12819095707) (lf 12819095707)) (node (lf 11732696719620923932726) (lf 864791188308672540) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 2056403) (lf 9298077849736501100602) (lf 2056403) (lf 2056403)) (node (lf 14093884496544902398014) (lf 855787292689154060) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 10134610055) (lf 3309873) (lf 801731996895559718) (lf 10134610055)) (node (lf 92919873962120) (lf 7822176171160722800656) (lf 92919873962120) (lf 92919873962120)) (node (lf 128107668971721) (lf 7600923336363444011038) (lf 128107668971721) (lf 128107668971721)) (node (lf 15369543845) (lf 122606552743972) (lf 15369543845) (lf 15369543845))) (node (node (lf 774698310208405636) (lf 3539291) (lf 1062952878098710578) (lf 774698310208405636)) (node (lf 133603213615283) (lf 1144001175226662936) (lf 133603213615283) (lf 133603213615283)) (node (lf 8781650092566125297806) (lf 7527091331768779194412) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1135037413527748780) (lf 134154579509304) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 116560313335940) (lf 107212987154460) (lf 116560313335940) (lf 116560313335940)) (node (lf 94905178124557991190806554) (lf 1144037459110920216) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 103367511432038938879508502) (lf 7084369478396991160372) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2023655) (lf 936852085713534984) (lf 2023655) (lf 2023655))) (node (node (lf 319523) (lf 1144021519950659638) (lf 319523) (lf 319523)) (node (lf 35738356228145) (lf 1008911876090232860) (lf 35738356228145) (lf 35738356228145)) (node (lf 8389369885) (lf 8265060184905422045248) (lf 8389369885) (lf 8389369885)) (node (lf 139654889996480) (lf 103363622928398) (lf 139654889996480) (lf 139654889996480)))) (node (node (node (lf 79791760605869320014209030) (lf 3162431) (lf 9002812842170206535722) (lf 79791760605869320014209030)) (node (lf 1053936882281627786) (lf 123154966773776) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13758980235) (lf 109962437656616) (lf 13758980235) (lf 13758980235)) (node (lf 15503777959) (lf 950352991003951142) (lf 15503777959) (lf 15503777959))) (node (node (lf 113809185431687) (lf 3178861) (lf 936853181466918968) (lf 113809185431687)) (node (lf 1387139475112869924) (lf 12482723864) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 6510223437) (lf 113261777895476) (lf 6510223437) (lf 6510223437)) (node (lf 7449976881) (lf 1098994320306765886) (lf 7449976881) (lf 7449976881))) (node (node (lf 48932092846089) (lf 13087522846) (lf 48932092846089) (lf 48932092846089)) (node (lf 7010609527555859234970) (lf 837761893560287260) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1777753) (lf 7379562420672666271798) (lf 1777753) (lf 1777753)) (node (lf 8523833459) (lf 7674485122781442850828) (lf 8523833459) (lf 8523833459))) (node (node (lf 99517145063557) (lf 1008913531800387648) (lf 99517145063557) (lf 99517145063557)) (node (lf 1663171) (lf 1144030862041055260) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 9372081006510169096264) (lf 1843297) (lf 1843297)) (node (lf 3178765) (lf 846770199440212004) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 155655) (lf 3244303) (lf 103365099257892) (lf 155655)) (node (lf 8412526040113757855906) (lf 1135017070347386952) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681115943859833552900) (lf 6715371534432717832222) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401457315920) (lf 9372081008709192351820) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 110510650499205) (lf 3440961) (lf 882808892466692138) (lf 110510650499205)) (node (lf 26941055131661) (lf 7084369458605781860368) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 138549740404776) (lf 1679437) (lf 1679437)) (node (lf 15638257865) (lf 1004407181648838694) (lf 15638257865) (lf 15638257865))) (node (node (lf 7600770206283894702214) (lf 3457393) (lf 1098986069003108408) (lf 7600770206283894702214)) (node (lf 12148170917) (lf 14227767320) (lf 12148170917) (lf 12148170917)) (node (lf 5436416017) (lf 102266795671606) (lf 5436416017) (lf 5436416017)) (node (lf 7315726385) (lf 1071972723750453328) (lf 7315726385) (lf 7315726385))) (node (node (lf 1261056277933662216) (lf 954870333990141982) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 9224227823600260169882) (lf 1008898681950502940) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510288921) (lf 9298023804341949300790) (lf 6510288921) (lf 6510288921)) (node (lf 16980599019) (lf 738667308461096972) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 7158066364012550996100) (lf 3490077) (lf 882795691481956388) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 819734300642705424) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893181639) (lf 9371720695450234617886) (lf 13893181639) (lf 13893181639)) (node (lf 1990887) (lf 1044957718224109576) (lf 1990887) (lf 1990887))) (node (node (lf 13624254603) (lf 3490121) (lf 130849266139184) (lf 13624254603)) (node (lf 130304812884133) (lf 8265069165716397735952) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323589) (lf 7527136365566029725736) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726059) (lf 1062965521945559082) (lf 15906726059) (lf 15906726059))) (node (node (lf 10035389090457605750796) (lf 3506557) (lf 1071964476071067716) (lf 10035389090457605750796)) (node (lf 105015642841255) (lf 864793387331960856) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728595) (lf 139650460008506) (lf 1728595) (lf 1728595)) (node (lf 68727329415221) (lf 738665108900970504) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 156136825397274) (lf 12214362166) (lf 156136825397274) (lf 156136825397274)) (node (lf 35738356244535) (lf 17046683676) (lf 35738356244535) (lf 35738356244535)) (node (lf 1007643) (lf 9372080996614564446262) (lf 1007643) (lf 1007643)) (node (lf 16980598973) (lf 936825693676109836) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 1613957) (lf 3227943) (lf 9002866882067200196644) (lf 1613957)) (node (lf 31338833158153) (lf 1143993478645252112) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135754527527676485877768) (lf 9371765731446508404766) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852564517) (lf 122608164126734) (lf 7852564517) (lf 7852564517))) (node (node (lf 81000833945388945089052676) (lf 3473749) (lf 1071971067906097200) (lf 81000833945388945089052676)) (node (lf 11215908654132547092496) (lf 123151744991256) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 100948774286038799349235726) (lf 102266124582956) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127639725) (lf 122607492333618) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1237139) (lf 107213926793240) (lf 9003074061943710777406) (lf 1237139)) (node (lf 35737953542185) (lf 954873077803057176) (lf 35737953542185) (lf 35737953542185)) (node (lf 16443416773) (lf 138552156323916) (lf 16443416773) (lf 16443416773)) (node (lf 139104664461525) (lf 936823494652854280) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8191210140077751713934) (lf 16912449571) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691372703) (lf 1144014369366392860) (lf 106115691372703) (lf 106115691372703)) (node (lf 9224371956932425629850) (lf 9298113878533520130106) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114816703) (lf 1071960074803331084) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 7305658333200028598407) (lf 3359031) (lf 1098969576328593446) (lf 7305658333200028598407)) (node (lf 127554691563656) (lf 6715389541134645952528) (lf 127554691563656) (lf 127554691563656)) (node (lf 8560226109437932765320) (lf 8265060166213724373022) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449927751) (lf 116011094540324) (lf 7449927751) (lf 7449927751))) (node (node (lf 1171471) (lf 3473761) (lf 9002947954557074407474) (lf 1171471)) (node (lf 133603213598867) (lf 954855485616750616) (lf 133603213598867) (lf 133603213598867)) (node (lf 53331750412365) (lf 9371783753541599313964) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438291535) (lf 116012436914256) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1677910023) (lf 107214597963804) (lf 1677910023) (lf 1677910023)) (node (lf 103916399648923) (lf 819741997224149020) (lf 103916399648923) (lf 103916399648923)) (node (lf 1777815) (lf 9298023803242437673012) (lf 1777815) (lf 1777815)) (node (lf 17114783927) (lf 7674701293364533772296) (lf 17114783927) (lf 17114783927))) (node (node (lf 1400995) (lf 1135014320964337722) (lf 1400995) (lf 1400995)) (node (lf 1441187619047669808) (lf 1008916274136809500) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16980353237) (lf 9298086860234290741312) (lf 16980353237) (lf 16980353237)) (node (lf 3252619) (lf 8781532962685419290638) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138821) (lf 3457297) (lf 1098968476816900132) (lf 1138821)) (node (lf 1368103) (lf 1144026466477916236) (lf 1368103) (lf 1368103)) (node (lf 125908377215173) (lf 7527028273677414498334) (lf 125908377215173) (lf 125908377215173)) (node (lf 843877) (lf 116009886015530) (lf 843877) (lf 843877))) (node (node (lf 900812293645844612) (lf 3547567) (lf 1071960076816597034) (lf 900812293645844612)) (node (lf 59926403964941) (lf 7084387473004291375120) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551661581) (lf 7084369471799921393704) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638241449) (lf 116009885630506) (lf 15638241449) (lf 15638241449))) (node (node (lf 927828394254614662) (lf 3178869) (lf 1062977062656868408) (lf 927828394254614662)) (node (lf 16443220149) (lf 837768490630152216) (lf 16443220149) (lf 16443220149)) (node (lf 114912858316945) (lf 113261912113206) (lf 114912858316945) (lf 114912858316945)) (node (lf 1657385143260479536) (lf 1099008066416705644) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1946378251) (lf 1144021518340046878) (lf 1946378251) (lf 1946378251)) (node (lf 103916399665325) (lf 918828887084204060) (lf 103916399665325) (lf 103916399665325)) (node (lf 1777877) (lf 9298059833138968330294) (lf 1777877) (lf 1777877)) (node (lf 17114816699) (lf 9002749775282748817420) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 4630585349) (lf 3440927) (lf 1071946878650089508) (lf 4630585349)) (node (lf 31338833174565) (lf 711647907975233552) (lf 31338833174565) (lf 31338833174565)) (node (lf 13893165191) (lf 105563719991326) (lf 13893165191) (lf 13893165191)) (node (lf 1925315) (lf 1004392886252634124) (lf 1925315) (lf 1925315))) (node (node (lf 11476885643) (lf 3375437) (lf 114361826410544) (lf 11476885643)) (node (lf 1062952877763674276) (lf 86863432089624) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306155323533) (lf 8265042157312772997160) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846250155) (lf 14965735472) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956877) (lf 3408255) (lf 1098992670905106512) (lf 9731956877)) (node (lf 855784546461073558) (lf 954865381221548056) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1745107) (lf 116561118134336) (lf 1745107) (lf 1745107)) (node (lf 13724936101522781798452) (lf 7674584199774221926408) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1302559) (lf 12885426211) (lf 1302559) (lf 1302559)) (node (lf 69823350956087) (lf 900818886352863260) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810635) (lf 7822284280641524072506) (lf 1810635) (lf 1810635)) (node (lf 16980484285) (lf 846774595876175884) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 2617319431) (lf 3195179) (lf 91263223595046) (lf 2617319431)) (node (lf 57728186064937) (lf 7084261372214724771856) (lf 57728186064937) (lf 57728186064937)) (node (lf 128107132035271) (lf 7600896314765679738910) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241477) (lf 1044957718626762766) (lf 15638241477) (lf 15638241477))) (node (node (lf 95117487743115) (lf 3408215) (lf 1099008059235991600) (lf 95117487743115)) (node (lf 63225878470707) (lf 10603446296) (lf 63225878470707) (lf 63225878470707)) (node (lf 131405666967751) (lf 113261241024556) (lf 131405666967751) (lf 131405666967751)) (node (lf 130307497500845) (lf 1099000916571226162) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013756563) (lf 1597464) (lf 8781695128555888640080) (lf 12013756563)) (node (lf 11511056563710617616424) (lf 1135019264605519896) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 974937) (lf 138552290541646) (lf 974937) (lf 974937)) (node (lf 9298262528114529304756) (lf 103363220275208) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 15101075601) (lf 17047249022) (lf 15101075601) (lf 15101075601)) (node (lf 140200551866527) (lf 954865381221548060) (lf 140200551866527) (lf 140200551866527)) (node (lf 8389402717) (lf 7527172407557188288576) (lf 8389402717) (lf 8389402717)) (node (lf 2089213) (lf 9003074034455920082956) (lf 2089213) (lf 2089213)))) (node (node (node (lf 13745036271621) (lf 3522871) (lf 801734195516145706) (lf 13745036271621)) (node (lf 10994736873683535806474) (lf 9371720687753653223440) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1663051) (lf 9371954882630858309662) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 1004417077119418404) (lf 16040927463) (lf 16040927463))) (node (node (lf 9961376916589078724614) (lf 3162467) (lf 104466221613112) (lf 9961376916589078724614)) (node (lf 8929061900174174208146) (lf 11543085080) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 44535523123217) (lf 9371864818334892130348) (lf 44535523123217) (lf 44535523123217)) (node (lf 139654017663206) (lf 129756533588076) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 10671546515) (lf 116561319460892) (lf 10671546515) (lf 10671546515)) (node (lf 105015911276715) (lf 927828389891653660) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827015) (lf 9298113875234985246772) (lf 1827015) (lf 1827015)) (node (lf 2007273) (lf 8560226073697495678984) (lf 2007273) (lf 2007273))) (node (node (lf 88253503491431971867082756) (lf 918839888039215168) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1581245) (lf 1008918473160097820) (lf 1581245) (lf 1581245)) (node (lf 778319) (lf 9298167925027583557696) (lf 778319) (lf 778319)) (node (lf 3514795) (lf 6567788577942053109796) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3408153) (lf 7231925407792333471780) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 1135030262339436640) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7822338331541218279556) (lf 9371702681051725103134) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 843843) (lf 116007603929096) (lf 843843) (lf 843843))) (node (node (lf 1006739467) (lf 3342661) (lf 103366038798384) (lf 1006739467)) (node (lf 59926403915789) (lf 7379562399781945344016) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939107644646129676) (lf 9297978760649094119464) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449976939) (lf 122608164356138) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361898509) (lf 3449251) (lf 936853188714823742) (lf 44531361898509)) (node (lf 34638441930803) (lf 837769590141796376) (lf 34638441930803) (lf 34638441930803)) (node (lf 123709085556937) (lf 139650191573046) (lf 123709085556937) (lf 123709085556937)) (node (lf 8255348851) (lf 7674476113383164837896) (lf 8255348851) (lf 8255348851))) (node (node (lf 10671579283) (lf 819749693805658147) (lf 10671579283) (lf 10671579283)) (node (lf 139101174472885) (lf 12482723868) (lf 139101174472885) (lf 139101174472885)) (node (lf 761931) (lf 9371864823832450269238) (lf 761931) (lf 761931)) (node (lf 2072701) (lf 6567806579146423091212) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9463472261) (lf 3178789) (lf 936852087592583204) (lf 9463472261)) (node (lf 26940786663433) (lf 810727101253779472) (lf 26940786663433) (lf 26940786663433)) (node (lf 40136939708425) (lf 116558836432926) (lf 40136939708425) (lf 40136939708425)) (node (lf 8929278100447367282850) (lf 122608164110348) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 15944059559947) (lf 3490125) (lf 134153036005424) (lf 15944059559947)) (node (lf 26941055115281) (lf 98959536390168) (lf 26941055115281) (lf 26941055115281)) (node (lf 8707854109071898132676) (lf 9371864816135868874792) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389501035) (lf 116011630624816) (lf 8389501035) (lf 8389501035))) (node (node (lf 14026940559) (lf 3539327) (lf 1099008064067895404) (lf 14026940559)) (node (lf 1107989974220062870) (lf 900825483422728216) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1744981) (lf 112163608428616) (lf 1744981) (lf 1744981)) (node (lf 16443662517) (lf 7674593206973476683784) (lf 16443662517) (lf 16443662517))) (node (node (lf 10551960982613777367054) (lf 13423370312) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823216705567) (lf 1135006070465789980) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056415) (lf 8265042167208377647162) (lf 2056415) (lf 2056415)) (node (lf 2089087) (lf 855760899175546892) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10134560903) (lf 3178801) (lf 1044926379994775590) (lf 10134560903)) (node (lf 128104447402149) (lf 6862945479326081286160) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906181) (lf 9371783745845017919518) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676901) (lf 950352990869733412) (lf 15906676901) (lf 15906676901))) (node (node (lf 112709673787525) (lf 3391835) (lf 1062947375842525234) (lf 112709673787525)) (node (lf 100617462112403) (lf 900806791724777496) (lf 100617462112403) (lf 100617462112403)) (node (lf 131405532684431) (lf 139649520484396) (lf 131405532684431) (lf 131405532684431)) (node (lf 1067481769849749676) (lf 114354779979832) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14228275332) (lf 138549404860440) (lf 14228275332) (lf 14228275332)) (node (lf 11585104751532957909018) (lf 1008922871206674456) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 974919) (lf 138553498501216) (lf 974919) (lf 974919)) (node (lf 8523800631) (lf 1062924286098341896) (lf 8523800631) (lf 8523800631))) (node (node (lf 123158188507280) (lf 1008913531129298998) (lf 123158188507280) (lf 123158188507280)) (node (lf 1144019871287689374) (lf 918839882200645660) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 6241820701) (lf 9298059838636526469184) (lf 6241820701) (lf 6241820701)) (node (lf 2072801) (lf 936826793187737614) (lf 2072801) (lf 2072801)))) (node (node (node (lf 40134926082057) (lf 3359035) (lf 1098971775351783466) (lf 40134926082057)) (node (lf 129204227498123) (lf 105562780467216) (lf 129204227498123) (lf 129204227498123)) (node (lf 99740291179273090748661770) (lf 100066832859176) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911047) (lf 1071979317867429924) (lf 16040911047) (lf 16040911047))) (node (node (lf 87420906365067) (lf 3342691) (lf 129754989428792) (lf 87420906365067)) (node (lf 64325255864371) (lf 1144008871808172056) (lf 64325255864371) (lf 64325255864371)) (node (lf 53331750395977) (lf 102266661453876) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144045712696983758) (lf 1004417078864248894) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12282159239) (lf 139648916504604) (lf 12282159239) (lf 12282159239)) (node (lf 138001528610987) (lf 1144001175226662940) (lf 138001528610987) (lf 138001528610987)) (node (lf 1630359) (lf 8264979114614571089974) (lf 1630359) (lf 1630359)) (node (lf 2056315) (lf 6124958620587021942796) (lf 2056315) (lf 2056315))) (node (node (lf 99517413531813) (lf 927847081589628992) (lf 99517413531813) (lf 99517413531813)) (node (lf 614467) (lf 1135020364117164060) (lf 614467) (lf 614467)) (node (lf 1827023) (lf 9371864833728054919240) (lf 1827023) (lf 1827023)) (node (lf 3227913) (lf 765702099828031524) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335435) (lf 3375389) (lf 8781451909986754379812) (lf 1335435)) (node (lf 127005875298439) (lf 1144052856904466556) (lf 127005875298439) (lf 127005875298439)) (node (lf 1630279) (lf 6862963501421172195358) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 122608164077576) (lf 1990885) (lf 1990885))) (node (node (lf 2885804043) (lf 3342663) (lf 104457765847088) (lf 2885804043)) (node (lf 103915460059277) (lf 9371810759746200797200) (lf 103915460059277) (lf 103915460059277)) (node (lf 130305886871749) (lf 8264979106917989695528) (lf 130305886871749) (lf 130305886871749)) (node (lf 7181262891) (lf 950373881993625642) (lf 7181262891) (lf 7181262891))) (node (node (lf 26939175837705) (lf 3391869) (lf 1098982775300456510) (lf 26939175837705)) (node (lf 65425170178103) (lf 954863182198259736) (lf 65425170178103) (lf 65425170178103)) (node (lf 1008921229322191048) (lf 113262180548666) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16846315699) (lf 846754804398145544) (lf 16846315699) (lf 16846315699))) (node (node (lf 12550627467) (lf 12080930868) (lf 12550627467) (lf 12550627467)) (node (lf 1135012671898730668) (lf 13825064988) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 680011) (lf 9298113876334496874550) (lf 680011) (lf 680011)) (node (lf 1711436586065690716) (lf 801717702841729036) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 1155205) (lf 3309861) (lf 1098981674178215972) (lf 1155205)) (node (lf 57727112241161) (lf 918813493921284112) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 6862999530218191224862) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258149) (lf 950352989393338382) (lf 7047258149) (lf 7047258149))) (node (node (lf 42333143965709) (lf 3490127) (lf 936856480001851440) (lf 42333143965709)) (node (lf 3288702993) (lf 109955994845208) (lf 3288702993) (lf 3288702993)) (node (lf 8707854107422429315212) (lf 9371954888128416448552) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315497005) (lf 129756532932656) (lf 7315497005) (lf 7315497005))) (node (node (lf 14026940553) (lf 13087408144) (lf 8560226103384309628990) (lf 14026940553)) (node (lf 31339772813337) (lf 1008911876090232856) (lf 31339772813337) (lf 31339772813337)) (node (lf 12544308438262711230546) (lf 139651399532616) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16980549813) (lf 74770549178376) (lf 16980549813) (lf 16980549813))) (node (node (lf 10671546511) (lf 14228676692) (lf 10671546511) (lf 10671546511)) (node (lf 11732696719070832541726) (lf 918834384642424860) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 1728667) (lf 9371864826031473524794) (lf 1728667) (lf 1728667)) (node (lf 14093884496544365527102) (lf 882808890453426188) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 11208351879) (lf 3162419) (lf 103365233541158) (lf 11208351879)) (node (lf 127554691580068) (lf 8264898028930557345808) (lf 127554691580068) (lf 127554691580068)) (node (lf 128107132035209) (lf 7822284265248361283614) (lf 128107132035209) (lf 128107132035209)) (node (lf 9003074085041038983332) (lf 950357388916310052) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 918813498284261508) (lf 3318163) (lf 1071960077353467954) (lf 918813498284261508)) (node (lf 133602810945683) (lf 11274616856) (lf 133602810945683) (lf 133602810945683)) (node (lf 8781650092566125265038) (lf 9297978762848117375020) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1957999) (lf 134155384815672) (lf 1957999) (lf 1957999))) (node (node (lf 14228553860) (lf 1335324) (lf 14228553860) (lf 14228553860)) (node (lf 105016045559987) (lf 1144052852273938456) (lf 105016045559987) (lf 105016045559987)) (node (lf 1777875) (lf 8264961099116549947444) (lf 1777875) (lf 1777875)) (node (lf 2023607) (lf 1044938476770623496) (lf 2023607) (lf 2023607))) (node (node (lf 352291) (lf 864793387331960867) (lf 352291) (lf 352291)) (node (lf 1441187619047669808) (lf 1135012667535654940) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15101305045) (lf 9298077853035035983936) (lf 15101305045) (lf 15101305045)) (node (lf 3162371) (lf 882808890587643918) (lf 3162371) (lf 3162371)))) (node (node (node (lf 79791760605869320014209028) (lf 3211583) (lf 103365501976618) (lf 79791760605869320014209028)) (node (lf 8633913990596238000266) (lf 138548129792016) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15772278987) (lf 112161460944936) (lf 15772278987) (lf 15772278987)) (node (lf 9076870068535266164902) (lf 122606686961702) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113810124972175) (lf 3244397) (lf 1044939574134423608) (lf 113810124972175)) (node (lf 1387172460663054372) (lf 12885426200) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 53331750395921) (lf 116560312827956) (lf 53331750395921) (lf 53331750395921)) (node (lf 7449944145) (lf 1099000917376532542) (lf 7449944145) (lf 7449944145))) (node (node (lf 1261038683667218440) (lf 878304192522305566) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 9224227824150620029098) (lf 864783491727163420) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510288981) (lf 7527136373262611120182) (lf 6510288981) (lf 6510288981)) (node (lf 8523833451) (lf 8781289767206029213708) (lf 8523833451) (lf 8523833451))) (node (node (lf 125906229469349) (lf 1135012670153392192) (lf 125906229469349) (lf 125906229469349)) (node (lf 1613893) (lf 1135030259721961500) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 8265069198701746569292) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195149) (lf 8707628904894762926116) (lf 3195149) (lf 3195149)))))))
set_option maxRecDepth 524288 in
private def p37466 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7dc0fc8f370cd23dcc309838d1e7a077c8ee822b0fce09bc7a6884d109e1f843f18857108a084402580531e4248b48ed8f66a45b48b48ee91ed045623dc7a381e3134233d401382e113360b1c67c8111078e04128edc38d1e7a077c8f6822b23ba184c137884d0fc221c47a988f71e8e0f741a74cd9a3da09943288cd890c318b491b47e7871a3cdc79e81df23ba47b411588f70c261854137884f10a21f8c3f38f53108a218418c91db0421484e1c68f3d03be47741378699242535768f681f71e6e23dc7a381e305d20e2c1af8f671ea60f7418e8d5ca45b3d4c8f691b3012a0e3479b8f3d03be477411588f7245a3d3418c8f5d054e3dc434c826f109e21443f187e7108a218410982110c2a476a916d1b3245a3d748f681f7012a00741c68f371e7a077c8ee822b03c60a9c7b8869904de213c3f1884504260c5418e82e906be3d9a916d1ed236607dc79b88f71e8e19a47b98f5d054a48c4916838b06be33e41ee8f66a45b3d1c91683dd13363d9a916c8f723e70fbc67c51cb8c5a1bba8d9d1ed23ba23dc66181ff19b348a47ae47df8fbe002a4cdc3db03861f2c1eb438d9ea63d1c1c683dd1ece3d741b091f303c609ec353923a871b47cc8ee8f4719b20e349168f36871b0e347b391f31ea6078c4cd83191e9a0dbc13c838d1ece3d4c4cd83191e9a0dbc18a91f303c600748d982f0933747cc8ee8f4719b20e347b391f323ba078c13c8cc9078233121c6d1f31ea647b411581e3071a1f84421899b1e6e077418e8213042219a402991ca933748b405280ab133548b68f682571ede47cc7a381e30e0e479c7b8499b9e2e47cc8ee899b1e8d336605280ab1e2e266e0a08f21022a29921c6c857247a47b491681ff23e647747a381e3071a266c91f8f7122c61c1c3568f6f04fe19bc31b82dd04ae0e947a98f37063a48d466c523fa3da48b40ff91f303c61a9c13f86d507223d7291ed1dd23da08ac7a380a501563c5c790922f822a0b1a1c6c38d245e48ee3569162a45f47cc917438da3da48b40ff91f303c61a9c13f86d5071a3d72916d1f3245948e60ce8380a46f19bc90152358ec60cc2168c1dd06320b42919c6570da948c678b88f71e8e3c840a0811514e148b68ee88f7198547767a381e3050648b430e86571ee20a541448f1723ba3cf2916d22d1eb948be0f1827ca45b0a0c914522b8d5e171a20ec3f909661072914c1e3008a0c3410652278962127c2e35225808a08228f6d1ed1eb9217e48c885e8fe31fc440e52238b8212f2910c861122a214290fc3f908394876032857aa43719bc34949139202244a8f6c30d23d948360f1920ca433017c11252179236216290ac2210446005c3128280a3db078c906865723d947360f191cc8dbb078c36e5213a3e23dc2908c4d70af5483e48c8842a41b011410551ed9ee23d1c32891eca4173c5c1528f5ca3f7078c024865d041523de8fd8f4d1ea60bdc9058f5d1eea0a9c7b88f470e0e1dbc7b748478fce211a3f6c6190fda23da905c2f303c60bdc7ba80450cb60832904c3fb00c2135c33b8432a40f1c1c7b851cfa39e3cf2902c69904d9480e3e586eea4031b4c8ffc6a30d4a171a8f7c28323de3d1a8fec6a10ddd47ee179814b23f301140aa51f78c6e009c10f8637004e1da48fac177066d47ce14c8f5ca3e30a9c7ae51ef84d609b478b869905523dc28f6c7071edd09ae04d828704d547ae42291e99236213a8ecc1e323d2082430d861d23b147a6006800f044a189413e51e78d4e09f28f2c85f123221c28f1c3f90092197420c51e187f2012432e841aa3bf246442651dd814a09f28edc00705a5476611284c1802e09f225dc4c10b5e12ea401c8df1005475e4008893922a224a8eac71b05dd474e0f180490cba082241dc9151075474635880b104fd473e1b28f5ca39b196c38d82ef00220832479c7e711e618628e5cf211ee6472605591c78d5a09f236ec2e905d6004430f820c8db31b6430e86dca38b077c0298214821b24b4415410b8216005c08651c3809e199410a51c18162171a8dfc0ad0b8d46f605586a7050146ee35086f6a37317d4297858b0af546de2fa850d08f2136a22bc457089615ea8dac6ad0de146ce316827aa3631abc13e510fa3621c2c384910ea363428c38290a4a35f469437651ad870a46ae3c987910c6d46a68bb81c708db0664013446788da158c23351a787f2151c32c841ca34b1aac35485c6a347238c8d0c9211185467e0cc80b2a33b175c29e81a52337231448b8822a33317440d28601232f20848cac92111c5464e35d8da2a323120427048bf8bf215ec3e185c68fdf1fbc45f45558ab615543de518f8bee109c23c850b09b5463621385f50a22136a8c5c7890f6946263c7871f05dd461e7998f3f047a3d228c2c6ad05011bd6313862d0e3e1bc43e646f38dea18943795183905624b440a51818be606543c081b522ff1ef48bec83311d624d28bdc19106ad45e635885c686ff0dac057827e86fb0dfc2e2837ca2ef05bc0cb81c6a2eb1b143658636a2e717cc0c5916aa2e31b1c3668636a2df0cec1d382cb064545b61f9850309fa100a8b5c3ad22c945a637f86fb2261459e2f6857f0b96180a8b2c16d0365458e7b98f710dfa3d1a8b0c5ed0a12161c303515f8b0e17fa8aec0a3014e171a8adc6310c3a0114106515982960bb28abc1db03e5) (ReplayFast.packedGroup 6 0x246048800d01254a8e36f8712a5431cdc3a18636a48714a4921529f85aa0df294ec77b0f394a6e16590daa5330b541c05297867e0c8a949c5f125254a5649688e0a4a717c492952938c0623844969253905624ac92952598bba4962930c5830a524982437c88f10dd4a461f1928f91d24a36475888aa5171de48b3927d25132384943c92d12554a163af817525070b5419952818be21d5c1d787bca4ff23848b3527d8be21d5c1dc87bca4b30ec492c527b8b0e180a93cc7bd24ef24ac496888307c549d6213846aa4e7248448f52718be60ea40ca81b2a4df248c462853ea4db238c8b3526b919223ac493879c9187230c451c921114549a63ce9267a32a459a462c9171189468e294857f0a7e468c8b352658be21de47b687bd24c7247c490892ea4c314fc0c1925f9186248440b52598be21de47b6891f124220b449792538366156c3de52438a7e231448b8823034d46568ca891ea47f0b541d152178a5e1d048d28636a40723ac41951f1a32e069a8f7c921104147b61d6917323b70f8c8e7c82b1eeb24b44414f6f8ece0cca7b6c7790f393cf60c591731e6f069c790c82b1e2f24b440f44838906171a0f9c03503e5389605291c699b301ec421c84312321fca4cdc6ad0ddd19f60f2867d19b123de3ae88f6829f18b4318814f05dd2186318862500b20892427c1e706fe470413e484d807e038a40dc8eb10350c9e32586d681cb0e34193825d01ca494c8ed8f531e5e3d1c120884d1ece0f748e78f5c909b0c9c79b91db01ca494c92c883712323d4c1c68f2f1e8e09044278f3d10c23dcc12e8c73109a3c8442181db1336473c15786a11c4a085433092029c4b21347908f53071a3cbc7a38241064e09748ed884f18e603949298f3724b220dc48c8f3d10c23dcc4cd91cf055a028441c891b10b20b1c088804b247d213e4268f6d1e4121361938f3701ca494c8ed9259106e24644218f53071a3cbc7a3824103b6213c0298f3d042a3dd433486651ece3dcc7b786f58d5a48da193c0e524a6476c92c8837123221340f4838d1e5e076c37a8f67064e47c48f78e2505023c8479e92511ee619e4111923704cd1bd6072925323b6496441c891b10b23d4c1c68f2f1e8e09040f483dd23da0c5416386f51e2e04547908e2580be09ac13382208deb3d4c1c68f2f1e8e090407291ed062a0f748ed925324b220e448d8859058e04441d28837123221340f481db1c4a3dd48f891ef1e7a3d748e782670cea09ac1148f21001a006492882f11ee61bbc37a80dea3b7476c7a352058d4e0294151827ea3db3d4c7a383dd01ca494c1c68f2f04823dd479e828524b220e448d8873069d473e6398c75072a31ea7bacf531e8e0f740729253071a3cbc1208f6d1e423dd40528f170522045492c91639c460b1a7bac0e503d2461414086a722c53db607281e9015646f48c291629c47485c41c40e581ca473a1e4c31d0cd2490a135c675079103967ae80e51ece3d1c1c68f2f050a3d4c1ee83530482076c7118e2506d20d9c7b69259106e20e448c891b109a21641359205058e3c5c7b8811124620aac0704f6d9e8e0e3479782851ea609040ed8e231c4a0bcc17d8f7523da3db40f9883712322134135920504da3c5c7b8869524620aac3d986530db53db61c68f2f1c4638947b652599eba3d4c1c68f2f1e8e09041819258a4bb19e4377525b815e171a072c35f1eb90386070800f01c91bd60f486270e3a1bd4114847900be019426d51a78b2a15ea7b6c6490c863db47b88047244e469a92cc38d1e5e076c0f881ef0c8e47b47ba44c18cf21ab42608228a4af1a9c13d52558eb61dd2929cf53071a3cbc17d8f75249707a492552518d3a4922427c05303b6213c10a860f0c2607c491d9248909f076c42188451232246c41b884f03e21844924524f80ba15ea926c66f0ddd492e0a5830b23a9492604f826ea48f1d7c922c5950d221dd2921c1db045e084a920c0ab04f948fe0e18104a47b171c8ae84a101c548ee8ef8836912b237c44a5235a41e20da918c4a3096a171a916c42908d5484e0a5920b807e0552361c6990d85481e2158026a3e307a4312862d0452006417851ef83d2005c00e82290c4e0bc28f6c38d1e5e00a401a8f6d0a8e052c0ae48618cd21a7443051dd812e045406251db83d20e34797828305220a1478b8f5d1e7a02941b28278a36716342bd4d5d808e151c0ae4cd980ca089a47bc67d0af51f9e02391a6871b3d748f691b3071a095c7b78f47054e481a3f1c6a10da91f860cf819d004d0f2602f8228871b0e3479b8f3d03be47b41158f5304ca19443f383c91e9a0c6410988450fc6213c7ae9229071a3cf48ed921287931f9c7a9838d1e6e3cf40ef91dd23da08ac1e48f67063a084c42287e3109e1f847ae82a5054e3c5c7b8809b0d3209ba1e4c3c90fc3477447b87e11eb921860ef8843109a0854002826e8fc30c0466143c9879247c48b143c9a3da07dc3f38265071a3cdc79e81df23ba08ac3378861062a084c42188450fc21f8c42b884f23de0d4c1e48f21013e09bc34c8f71055248c21e4c31523da07dc0fc88f703c648b44cd8cf900320f248e582ee8fff246c3ff4861a3da09947ae91ed03ee078c1af88608fcf3d4c79b8cd90fce0c5418c8f4d1eba052c6ae486190c20baa3f3ccd9071a3cf43f391db8136482a3f3d1ed19b2)) (q (ReplayFast.packedGroup 6 0x7d60ed81f483df076c0f748cf91d6233a44fc8eb113d209e4758826914f23ac45347e5922a1f923fbc9150fed234e48d88d2916b246c48848919236224241cc91b107122c648488b4901f24244074865922e2192455c921115505164908144915b2484458466d925a19b244cc92d115921de49688769103220444c47eb91021faa46bc88111f5225e44088969137237c44d480991be20223fcc8df0ff121d648088748c33246430c4425923210923efc9190fbd21f648c887c900b2464402466d91f219b230cc8ef0c31235647a861891a723c430c45a991ba16a2468c8d90b51233e46d85a8915b23542d448ab91ae16a22aec8d30ab9227e468855c913b233c2ae4477915611da44cc8ad08ed109644c8424913722742124813913610923f5c89f08490516409814480171fac00547e58fca002a981c781032a4c0a9bac665042f077410b45ff8bda17fa9b9c16d036717cc0d953718b0e18062f68600a57716342f292ba8f8317c43e0516b8be645aa2a4c5e70a9109ae0f2826aa4a3077c928524183ce490290cc1e5243138960f38e24a37b079c8de51d583d247528e6c30923994dbe33c91b4a363079c8d851918bee46428c4c1e9231146160f39184841b078c106420b83c6082a20dc3f908351c86299872086ff079c1bf420783c6081a104c1e3041108160f18204844f0794113422983ca08a213cc1e704f108960f2822484470794111422183ca0882242c3fd0909105e1fc841688330fe420c44db8bee136a219c3fb08650a060f3828084f7079c13d427f83ce09fa13ec1e704f913762fb84dc89b317dc26c44df8bee137a270c5f709c11f362fc87cc9e5f0e347974f4d81ca3d32177c1e905dd0bc60f482f085db07a417642e983d20ba2175c1e905d545660f49158a5ff0f2c97f528d8ec24a32902c1e7240947460f391d0a2ef17ec8bb41c78bf6071a9b6c4290af54b26213851308d5457e0b485870bda0614964915ea6d711e425e5369806e022a2a4c52f0e8e15229b3c5f7084e15ea9b2c87910594d8e228857aa6c30f2c0ba8332a4df1cb4937530f8bda0d14987535f8bba4aba9aac72d26a94d760c591daa6b7249c45bc8eb116d49be29485dd24dd4d6646489269147228c45853578ca21a4a937d26f0f39230e4618442a4f717b493d53558bba490a301c5ed0c054d4e956817ea6a311e42f0850d096d4d3e2f9816503654d362eb92aea4a7078c929534ba58e061240cc8870ab6153c48b881903050f867ba83e0a67f15fc99f53498f0e1e1431b53478b6617143da48a5922e229229ec529255e466c29e5345a59205fa9a1c3df26834c440c2488f9032245c44383e2903b2074222888f115120a64478828925724b42f8892b0f794cfe2e885ed0c064cf6471882192422084957533b925a24ac99cc7810be20ed43ab87bca66f17443c08191076e4a4e94985510a9e45fa99ac781076a4b6a236c19708d94cce09e84b6a57b17ec213851325794cc606b8026a65f14a429e5313a6260fa2978c5f325e14cb68f78884a657220c1f253298842111a97cc5db25f14c261a09308a64f078c1895325808a055a912d22506251fa600588df0fd14c8e2e8818b259b17cc9665321833e471e0f391c6a63f05940c1531d833e11f42e351658be60ee48b2453f8a5214fa98dc0b5034920368f7880c919323ac4644811911e204245cc92d11714c6627a8501199e11e466653178f120e4494c51e7806e03720c3c1e723cd05fe0c3855102fd4c562d38599034d4c4e0c19311a58e221a95dc52f2575241e4848906a61f05a49654549881e15228e4c76723924afa986c75f066d4c2e2c18182a6130b041f35187a0ae094c8c3491f8be6247a8e7c3a902ca0f8c8e79270a60f49cc44253058bba069c9558182a3931e3c1e6819b23924bfa981c3b722ff17c48bf52798be249e2980c15302a2009a97fc5fb02ea066c0e352fd8aee15d419952fb8bce1ed297cc0bf03494b7e23c85c6866317b42e7877925bd0cbe197857906614bde41388eb124d4bd60b29260a2ff45fc0d952f38b6216cc1c052f18366473c1f352ef9eea0f92976c3cd25054bae3bd926a90d321a443cc92110f114ee29484010a75219e4968866919b24b4466855ca5d31d843b28636a5cf169c93e488d911e2232972c933117b242445e52e38d7602fc24a52e180e606128edc5f30772476a96fc7bd2512180a8e4d1c907054b761d383e2a5b70b2c8bd45ff8b0a140c2ff52d981fe463a96bc5330b8d4b5633a8692a5a71de493e52d18ab20602967c0730301494e32882069e2f062c3bc83b7034e3c5c92951db8ef2476c8b2527b8ba249ea966d27b02ca23b40d98835911e20d2435c91710d54b2e2e8858724f6060c964c8e5258f245c40c52c58eba1d6431b51dba2fa49f248fd1db036523a6490891f0f3d20ae441888b125a23ac41588e90366166c3015277875e49dc9404f759eea24aa958c5f10ba24ac294ad29510554b0e3c6878b0c6d4b0601f8155003a038a946c5330f161c82419c833251a0f9295fc5f90f1e0f3c3e652bd81fe136a95dc4090a914ae6287847909714ade32586d4a56b14bc2a452b391d623a2193c6a1064d4ac62c392910c054abe0c881a6a55b069c955d1ef102d4aa60c581651e6e06ca8c1d18303054a9e0b29270a54b05cc049c42b0af5) (q (ReplayFast.packedGroup 6 0x175c8d0853f0e4647bc612935f281e307c60d899d87820e24a5047eba94e2bd45c58cd30bae332493d88e311ca4684963853f0e4630743f58cdf14da05a4987818118e601cca158ce88fd733243ea85d724f6238c8f787eb034d265e37088d48fd7175c93d88e3234214fc39291ef26be4cbc32283f311c24a1c2d387eb132e299c670899d10ff156c19887bb0dc61b84469887f077526762eb927b11c6468429f872311ca4b1c0c0807100e631cca158cda8fd7063c0c685a70bae49ec47191a1265e0fcc29f872311ca4b1c47092870bda14a40b4930f030231cc017942b14d601cc0358ceb133a002c3ab87bb119a1b8c37287ea94d729bca548a6a983b175c93d88e3234214fc391932f11ca4b1c47085ed0a5204440e48cf1183a06049878c730faa50ac6138c2129531d5c21b88cca6430b543c7947b0ece0df499087cca4671a9c91954a799a22e2ca538aee99e733cc9af8ce6a94f334ca52c5d72947062c8f8d1f124f552863af92e705aa1dd41978313293f01143288257041152769af949ba32e49eaa4cc33f24c1525e19f8182a92b4f8c470549387fa171aa48c1610665523e1ff84b8a91b23b44088128a917172c3005489a52a459aa43d17d0f815216396929ca9071ac4058827ca5cf159c2b283c1250521b6436886b240624c4973531783364c5a992c2d5262e0c4c0a49324a90306541db8781252551fe020820ca8fb1a8431b547b85aa51e63c78380a8ef169424a542b80d250ac9d9541f832a507a5c7c6bb171d33c60b4816514ce072460e4af595ea2bcc2c38cf095eb160c2bf8af4a2bf01c48af4841912e2102375c6eb0dd218daa3ac655083145960c59164a8e7207c0d35471831606caa37c4330af54e8e0b693a2a8db0154084546b8d6a0ffc25f5469a8b2519e8cb8602a8cb4acc301546381420372a30c78f0f99517e21384d8a8bb238c9dbd1ef24e64edaa2dc5a3092951660c581a6a8af1384a2ac13709b1514e4939451a5661812a27c471113151363ac8720a897170c25e544981d206d2a23c421270d51162e5857f09ee10049de544381fa009aa20c41b0caa12f2a1fc05f045150f6a0487b4a8771e241c887b4a8730b8c39054378eae4ee2a1ac881001550ce3478636a863197490f542f917a239aa16c4270a4150ae1ff932ea8531a8436b5427a3de06929f8c0bf27e150962e087b4a84719bc37854218dbe1eeaa0fc3b7269d50760218418a83710c48dc54198e3e4562a0bd3590f3150562f881690eae227c49a87baa5cb131497287baa82700e4133525fa4be14faa08c8a5088d4b469688446a81f1754396853ea81b05d43b3940b87a20ccaa04c5c1097d103e2c68741081e4ad2a03c76707a21f32a02c495280722c441254018d221a3c20c53a3832a4e8a9ffc05501194ff604693fb80320552049c05d012549f63bc927ca7f34d242e353f78e4614fa9fac7790f754fce01e803709754fc62ed91ef115a06942d28492a7df00fc06e53ed88f618da9f5c6f322194fa63b182d90e414f9e2d187baa7cb169c3de53e3821a4a1c973d2e722c94f860cd82d525fe0e041be879324814f7e1bd85c6a7bb066c0e353db807202329ecc01d02a94f5e20f88cca78f02ac8e3527d87724f1c93e44458ab211129eac42709b54f4e0b4833f03094f4623e84b8a79f00f420b53cd8ca61dd29e5c6530da94f2623d85c6a30305dc8c053c7926a480c0db53c582ca062c0d853c38ba2180c0c588e1021a06c2964c08925914f069448602a593165434892c8a77f100499784911162231a9ded32f2342238c30048c38ba61004461932e8fdf131438687ef1215228e22188a309214eee0b78026a7731de43de53b7a62a1e729dac6bb0e214ece2ca869126fb4df423453b192461e729d7c06903014eb634087748cb3196420c53ab9e9a0bd479753a98dbe4e9e23c84d8a74b108426553a38f020ecc8bf53a188e2131a9cfc5a5098d4e7633c8228a737469437853998fd223529cbc0e5071a0c4a9cac64f08314e4e2ee929ca4bf497c0c053918266021448451f5843247d29c7c0a501c54e3635d870ca7134e240c2538b809219741065389a58e2394303538788e213129c2d1ef11e94e0e2e89370a7030b54197537f8d2211ac9bec5750ee94dee95a815308314de63ba83ff0d02110a9bbd2b5008e1062965d24901914aa623c84daa54b1ad425e52698936171a92bc69108cd49263f28800a4871d7c3ba5217884e118a90ac05500b6136a8afc34522bd470e01c808ea35305dc8d1c05b0af5467620892b4a333109c232518182e2009a78bc4e90d7624b624884c5117222ba490c735242d246e2e792689233177478b49178bda4b2a415c5ed105524562f992a89223175c92149098bf646a2480c529233923ee2f6919891f3172c8d148f58bba069a478c3b7230107ce32481f291df17747b648eb8bf64a9246fc1e7242923760f3925691b7077492444c183ce130246cc23f238506d62f981b48423077410846078bda181a169c1e105a508560ee821484270774109426f83be09ba136c1df04d909c60ef827088070fcc201440587e61012203c3f3080d07c60ed81f0898f17bc26346058bda18123dec5f10f7906e62f981b8836317cc0d841b78be606da3dfc5f10f7d1eee2f887ba899717bc26544c58bde1312264c5ef0991) (ReplayFast.packedGroup 6 0x13cc3034ce98bee567464e84f32b3e32842e7877919d21812acfc5b70b561cfc3da559d8b7216dc945c30707093c362fd81f718093a36acc809f05520a0c2fb85f92b360f6c52e811123d20b1c34a86130d321a7442d8f0d108e471474686790ded29762fa85fb03a529565248a6314be295452e928b14c1566e2fa85fb03a956661528e9694b717dc2fa8a5f14b6139c52c55978bf217d42fd9596a3d347a4163559799123014642933716f156562fb85f90de5564e33c9218ab230e64ac6558f806207baac6c5f90bea1f72ac5c5f70bf65626055958780be043aac2d5851db63abc1228e64ab0b561475e82491cb95616120824f1ce1451682082fb2289560e122824b1e7d56062a38312818f00cc20191d7018d55fe0189156a3d347a41374869867e21a2abec34b122d55ee38d82ecaa3f00dc096951e9be713f46f94df589d213b46fa4df389e2140c6f955798d421b4aabbc057238555d62c785e70e7a4ad2ab9c101233d4fe62f493f8aae3116c327803d08354df62ca937caadf16142758600aadb05240548026aad71614a8b55698b0a181aab3c05f2a3151ee1c7947aaacb15342ac8601252a06caab1c4f10dca55843dd854f0aae1804a1784c4aac324cc49a88bd256613142a68600aabf1744aaed2910c0552c62c285032961556e7d19007052e42caaacc27b0502029415a55578d1e1dd2168c71905a1442e01e864f08b61062884d10b21421c1c88455558d4e195c14e86d6aaa70a6c02080e29e630a041564231846240ac7f9823b1e6108c6118822f048e3ce2118cf550462418aaa8c90711cd54c62f385e9243d3cce7998245047209447924f33aa62092c1198f32aa6354c4793554fa11640e414290b0aa9b40e47e182912161552e0a582f0aa93003c00e8156aa8f003400c8156aa8b12bc29055438cae0822aa0c81111d9081e32d8206aa7f40dc7e08291215d54f60208204aa77205ca9cd1ef034554de8cb81a8aa6b40048258289201d54ce356827aaa6308fc7f6552fa9364aba837d06f2a5e4264142901caa5f0a241469002a0f700740ae506fa0f641bc1498ff8aa5b45749f7552baa563e141428f9eaa570a2c14390029f2f3e5c83782911ff154a632b8206a87f00fc0ae41ab8bb6030c0d541ad8cf250fa0d1c1a30b3606b2a93c5970c0154862bb816f02e6548426d55258b9a1802a91c1032a430404013551f8142037aa8ec6290c5e1bc2a8dc61d0de1546611487650cf21f32a4ad4950c0552d6a5a88e2aa2f173c3005427a84e20b2a8ac82d017e176ca1355138b461312a88c58b0bbe5426a8492b4aa1f4aac9af550d8336074aa85d2b5029654260238154a90f16c42d98382a2cb0ee4a439164aa0f23dc1145505a2ee540c0e389090b8610bc26d55038aee05cc26d8481004d50661c1941906f952be0428081004d235602094ae91370284084487f8a0221fa239c59f08e211cc46688d500a2226aa80c5870c0553fe27894b0a9fb1e04a5854fb8b8212daa7cc3c303360e02a7bc5670aee11a2a44d48926e553d621780fd09b548d631f9157246a0852a79c75706614d969b28356a9e31cb447c48419082100a005c0bb001553be471927aa9db065c2e354eb82d2245aa74c03701bd539e27394e588e21322a71c6e50f81538638f82eca77705cc9dd51838b06062c8c15335a66a21e44979338a4c3175c0b49260a9bf1ad43cf54dd83164d3aa6dc6bb0ef61e7aa6cc06908c9535e24285c6a5eb175497a48cf919e249a8c1c16d23064dca935d26b0a7d53563c687cca9a709e4a6454d190762002975c5830baa1cb4975940ea99f1b043cf51bd855a46f415a54c9a9925344a679072a9a30a141488f9aa99f0a2c7d154c9a00e53247fe54cd850a0a4c84654cb851a42caa64c2871f11531e0a38178a98b011432d820ca987530c61583b71a0d530e1da83b9185953060b29183269d52fe023921ea97b24c499c54bb8b32180aa5cc7c12512180222ec45d089e15eaa5bc6730ce215ea5a4c57f0b0616045a454b5915a1252a59c757296333a430054af8cae0aa410654ad82d2060aa55c401265d4d669ac8f6ca9534acc30054a7870246c41be54a1801e09f266dc5d519b552661518186a8b309d431b486f90de24da431d339250e218a434c16905960ed43ab933510d20c8a8f4d1e910b150d60c885dd035150ae2848604a7c31744a2c482b875a05b441583e2a77f0cfc98252ada3be09ba936d2c7261533ce956818099e30ee46624ce992562382671c82710f5057e8f7926c82b3057c008815899c301a41334cdf89fe02fc47d4cdb82d21cb4a4c4c258cea08a2610d27310593076493882711e9306e007808c8fd71fac3ed8cc895eb226440f49978b024efa3f4c7e9132d002e05f80b70806225c0054a6f80820372535c3f3250e175c29481910f02069444c87bb006602742448a6a94db02ac013447791e611da535c6e50dc250d23f5ccc90fb21faa534c7ed00d6002a533c3c707124f823f5ccd10fd62bba43fc6bb09291faea538af517161fac43f8cd293331de4937487f999249ec4718a6703923354664927b11c6299c2eb91a10a7e4cbc32283f30e46239496391ef11c24a1c18a935f281e1c94535899914d21f54679877914da21fc0c04a6d80e201cc639924719c529ae3af83c702ea0ccc16a8cc294cf)))) (q (q (ReplayFast.packedGroup 6 0x3c1605282789e03194477ac04104113b863d787dc9db719d41114ed39c6e3b4c7344e4d9c9a3b82769c2911d653b263fb88509d8706549a74eaf8ca2096c7504ea58ae215843ba4ea180760822708c2591c21388e16a83d89c37388c70d8e649d0f0f6cacd4e1b9c36092c76d4e8580f63a063fc883e9cff189436b4e778cf2089a70cc4710ef2558a709ce771c2639741238e189c2709341208e129cef3abc73282431c3539362fc85fb1c9a39dc7158a5d94ba318a73bce4d0bf217ec6218d891ce30edc6ba4e55a4420b4a708c675181f01641134a318d3209ba098c5fb0bf228c41ca838f07ae04c472a8c0f0ae215cc3088e1106020cca72ac5f90bea17ec5cc8d311a6a30bc99b8d189ca7356c6a7c6e51a9d393e33c82229c931b945cf4e4380be0882720c3b107723422607c5f90bf6303c69383b11859303e2fc85fb07520eac61e4a31826228c47598c0f1da538461158eb51daa08d4126824f1c223a1a71ecb63174e52045cb4e278b7216dc94c4e239c46094c1238e709c47389c1248e128c2356143088e3d1d5e08bc1238e228c2356141158e5d1cca08d41268e550c22384a71ec22b045a09041218e810c22386a711c22b2b0a39fc3088e189c4301641124e118446088433a80591c4d320602c8220981f08d47424a3184563acc769824d049e387c776861180b20f2633a8224854b1b94640413182620fb4acd4131ab360f6c3088131016a0a0c1798a3103ee0ab4aca82a5181e0f247344c0f9c463b0a1e4c6112b3628c4141813107b607dc05a82ad2b2a0a94179958f107221646078837241e0f249178eb2854b02ac15243c99c86390472783c9058e38f408f82591c21303e7368eb52b1e20e47108859015648bc7244a318c2216e42db8c0f07020b5477085fb146230141dc8c769c4317dc2fd8e6d2b1e20e442c922f058e3924088811f020e01547104e239cee394cac78e23245d3a763ab93a2854b17dc2fd958b054a0972746c5f50bf63a2e08881d29c9f390472787011ca53a269b782609cdf458cac74e4d8bf63934728c3b1075e0eac6204e4d8bf217ec61e83ad1a2d392ea6880c49c8f16e42db85710bf215cc2fd8381066a0f6271dc225003618da10fc21f066938ae1dc83b5189138a668c8ce9985e0edc69a4a6387ae0cca530c04f14c129761d98db4949301643f3c679044918e62fc85fb07ad04c6098861187320e54ac641318262565477a410b8222042a152c055021d04c65248eb31c6e0a9415181311c3e18e409d86108c733acc5248e37054a04c470f8eb31c6e0a9415185f70bea1bf438086110a46117c7844131854604c4308c7030dfa3c12098c2f3050600b40f7883f0ff20a8c30884350c721f9c088813100f61bf40268e508fcf17dc2fa85208c73036452e46118bee17d471580d90a450a961798a491d6638dc30882a505060abc31c8837107e483c8ef88950ff2298c3f38649006a33a47148e3b0876391c2578e2a9c8f17dc2fd8ea10d3a49441378e4d012a001453095871d1538ee2fb85fb0806121c7158e3b022204640928e4d0142041c025805f14c23a2a71dc07b0e0600147508e2f8d3a09ba715c5f70bea147a714c0690bee15bc2fa856108ca12bc09e852099d30a0c2fb8e970d3a494413780951c8e387c096946c8fcf1f9c34e8e9c94c718e43808a628c730bcc0f7863903e1298e32a804309661064531869d0bea17ec41b91df04de025406f8111058e32ee1ed81d494c73a9422987031d41216e08880de8fcf17dc2fd8e9d24a209bc7258095000a2984ac38e888c73191c31f8649005a3b9425987e71e16442c715461183b60a0c42d88571076477c0f981ef03e2000c01686390c2218fc323864314c60a8c1378e9d1d5a12cc2a394be94c7298c7844cb980a62982649c2192601304602c802694c738a47878f010a8e55c210ac053042929261528e2f1492298cac88e68981f565c63c4a6387b60e5472c82830bee17d42fd8e5d055e565473b869d14c6042c71d809f23d20474aa28e6e94c71a7414185f70bf6044406791e9058e001404f885b1c76211c087805f1caa2986334821494b71b2431b4a49854a29247174a5780a6199410a4a49853e39a237bc5f70bf21ab433786f6946317e464448f181564612152c2a505360a6471b4355831617440d242a5861a38dc1528eb31d1a0d5447881f70552298c52482a50b7216dc2fa85fb14b603640eb8a310fb2062c2e88a610ef252049498a57074a0e0a52dc5f70bea303c52d85210bee17ec0858e4c981f04f40978e510e123932531c5f70bf232ec531813d01b204bc6498cb6949317dc2fd8c11149204f406c812f181e324e2738e4c91e30d5474681f70bee17d465c8a5f027a03640978cb309d239321aace8d2b320a940fb85f70bea3c34649819506aa0edc3c081b5106a24dc4788cb919471b943df48f1832a0edc0da810d11c223c42a78aed8a12181a1aac1950bee17e42fa8cbf197613cc57688e1021a06d41aa83071d912bb62fc85f5197e181c2c38aec993b15fca454c93854a07dc2dc85b70bf2324c9458ca299270a9415481f70b7216dc2fa85ab1926327c1c282d5061232543da816d24fa32f2649c2a5055207dc2dc85b719260e941c18c78992717dc2dc85b719d2156c3ab81b7021a2384ace8c9d19260b541c2559d8a9e) (q (ReplayFast.packedGroup 6 0x20ce41981b2acd31aec2ee80bf0a0206a4ae4c825105222c449495c8accf220413e8386a88f1394a23566588e2500c249566381b212eab30c4090b1a481c0418464a54b11e428792a50f35597e3bd95cf0f3959761d48cf688231044acd565b8b9e180ab2cc2bd1d19133e267857aacaf17643cf85a30921595697b81a8aca70b145115651a41215eab27c4e917ed593616083e8a80b02fca0292f8a743139c9d04e71877239c2b25c76926d959263b383cd28c1591e2ec94ceac8b0af4a9a5637a3c658dc20c564387622c32242c6b10909590616283e8ac7f0b54a19563d84d20d6224bd35b092d58eeb168496ac731644213851108c9481e1fd9206ac6f195415756358ffe1fd2b19c4011b8d58c644383e6ac5f1454a7a562d87fe1c8cacd562b8ef21dec6da560f83ee583ab14c8d9009e3362b13c2bd19a558961608c84ac470f8c48f88e9910a169c4744e23870a388c1c156218eca1f323a3c7470d9a1ed2b0fc67904c957f630d95fcac3b09741358266ab3318a411251458c520fec31783fd2b3143fe8a290fea8630124a18435d83be07841ae561b808a57b2aa5d54b062558660a582eeac2f0884111806311ed585611280630665584e35f82bf01823ea2b08c0b10501583e040821904b958360f181e70559582e1dc8d12ac1307a417091f69b4b58241db83b31b4958266e583b91aed15962b285670669569ead38924ac0f0b241ad560583ee0ad29cac4532729580e0a58380ac03195435286d2abff1a9c36955fd8c4a1b4aafdc5650ace0ccaafcc055011557de15486d8abeb0cbc19b817105dd575612f95d504cd57ce15f8a88abe315842e355ef8c3e18b43695561aac21f02af6c6570419510e07c9442abd709cc1c155e98d6a0acaaf3c21b04c9579632d820aabc735641db8d22a36717dc21391b2abc3465494e55df84020ad2a16c469285a119aaeec4272769576e32995d9aaf2535436955d78bf21e3c8e08382abab016411455d3857a2bbaae8c165260539461d683a91af525be728896f18ad573e98383e4ab9b16442889274ab970aec1f455c98f3e516e2cc945aab8f1aec3cd55c58c1a42baae1c60d2255428630690a0ab83183487955bf83ee0972adec27f0c3a0832addc3fb0a6215eaa9ac6bf0e21424e06780d5004d41dea9a907705260a148495077a19e0a3483b55b983d2079419a55b18ad614cc1778334954f10ac033496f875256c24b6c50109fa13a455349678a52174c455496592da25bc013407f92ce2594013407d80fa000403f498b9316263401355b78a264f52adac47108421fbaad9c3ab074e2f1aa55c5d3295556c61d383ab188d38ee0f28e3aab071744a4a5109a21e4422a6dc5d929b5525e0b4949691871604461491b8e5a246a715c3af1c5537d62788df4a99700e4045547b8492560a168c2f705a122061e6947a8a5b0a14a6541458a5a0512212c3f711010fd61fa842490270fd4409525983164962ad7c7792501531e02b94c6aae71204ab95553814a554aa07c0ab04f14c5e1e5931683e7160ca0741db83b607caad6c71d0c5a189c378871f0f994ef62bf85cb277956ae18894c48a9316342a4559785ba4a32a89c2c906b609a415983010561480e37295130f7d21ee1ab887b10f2480c4979596ab5317fc28188e72b4f241c38a54bf85aa07fc0fe94bea36714bc8d955a589d6108426252ed8ece4bb2496c47112593c5e23885d91e2d4d569aa85a724dd568e0cd85fb0f1217a42e355a18b9615fca34559f8eb615eaaced11707ba43ca935c72d24d552a6a548926a9631d5ca58559b8b16177c95a514f87fa18bc1fd86290a2a566a8a6d14d21861bf48a7559b8dde1362accc6ef09c13cce37289ce84633ccc1185597832a56461db87bd2b1f156c0d9437586ea171aac5d58721020a4c8385587850a0a348525585aab20abaa24c3b72891551699e9382aa8705d419b54d183ee099a86fc5d71e7940f686f90f905ea40f2a5fc32f0432086c3f091ab070150ce1c7941783ee0c4a9dac0f91df3120426d4ef78baa505c29f4eb58a024ed2752c00d02a9244634494328f47160c48846a98cde1aa431b479b8f3616643d14e8d8d7a1c42737d27b25124ce271cc69104cd33c67468ef71d4a184477c8cf11d0e0bcc75a8e6d1cde38e294ac605252a06d277bc63907da3bdaa4cc5990b4e4b328f4d2890f7d3bee41a89370f7d3be61f686389def3a9477d8cf10bea17ec75a8ef903a604f43848ef69df718e43ec81311d4a1b64257959519e23ad477d87031ded3a967348ed3014a52647864e699d6647a474b4e1b9db6386a20ec0430caa107231cceb30c7239a40988e87199218e476982851e1a4a2c74b4e478c5e09f231cc3071c8e18e2726c4a723c518e62dc85b70ae215cc1c286391c99391e18881311c8e2374a684e478ae216dc18383110e423a940ff81e30b7217e42fd838129a21a9ca5f80210c6e391c10d83d8a9a316dc2d587b52b1952fe09881869c9b0ccc7264ea582623a9402282089d4b196c3288ea4a9170034007810ea8db27244e5863699e304c42fc85fb1832335c67883b71c4e331a9d1c3070701098e1148262a53307a40f38384a5170294a4c48d983ba236293ec05901154886312827ca3d30a1473451638026038a786cef11d660a4c7344f0b8082550a784c61d0411) (ReplayFast.packedGroup 6 0x18dabcbc50d2de15e56159830d05614a0e3af9282af271e0493b579180ca0892bc7c5cf0b0e5b0cbbe53e58a9e4f9293bc34324ed4a3e1a48587251e0f8aa27c4e72a4a513c470578dad521e3c3b3838323ea1f82bc5c67524315cfeb9f87ccaf13193c20d46d785061b5abc3c675044f19f411380630af55e1600b800f01153a0638c82d290a700bc740807a813f027c92880f11012214a0fac63f03e95e0e11781f4af0318348a0577f82ea5d2c2e281c6aefb0d0c96e577b87622452a56c34329594b862c492e0aef3015444d467b85aa4e04199867b243159962ed959b07fe59940d146c3851a1b0aa16d779285a1492bbcc5950b261492bbbc47f09c15dd600c801d021106860a481a0aee7078c0f2825c9d033a040ed57718bb6177470143558ba20d54bb7d1ef11c6181270dce1b2c2d4a560c59294a96b11c427386bb296a1812aa0c903024f5504093576da32e4d7abb5c03b2ed3194410557678a6a14bc0ae471b8e360baa906c31124192366026802b022601ea448c63d11b2100c4488844aab702ac1404f89aab63e22bb2c5510ab2111aab3c19b0f1e4afc9e38382a7470c349d15519aa32559c0b981c6a97f16242ac817b088d43ee1e094bea1c31abc13f503fa1c240fc17a90fa92571de41d8818b10660f942ad892aa7cf22e494393e6a2fb0ec43bc87bf22fa4d3abb1c5d512295d868f7935eaebf207c9af575d8d4e1a8c1c1575ba38e005c1125759812e0322babc05904aa023abaad005205608e47f8555baeaa556c1488fc4aeab0a5c1498fa29f1340ec7c4955aaea723dca3757518eae0c92ba7c6af04f5485e28592169207173427f86048b2f240c48588b92566181430385970a9a1312a27c5ef0b9a513aba6c14902a91d3e29785330e9d5d2e3b387cca7cf132c264855727cd5d261d792ef2b5d49ae0c58832a4cb1cb4935854f24c95d1e1d8834907c55d163539240ae8717443015615865e189c3b19614ae8305dc19941b7876206dab9fc68d0d0e4b0a0dbd287021a06dab08c5cf0c0958064719273239f173cb74519d8e82163c8ce4e518692473a4b7ce5112dd50e63b19438aacb127cb0054ab8b0252aa535c6b12c2116762f88a6a88e7167423952d18b124b42a5fc1e3297d540e297952ca8b705bca8153bf82d24efa92fc58324bd5126a2d84b890630edc0ca80e909e65124ab28830ae7b11ec35955e18b9e5784b2d573b8e7a4aeab9cc69108d15cde18497358e361d3aa10c2c30d0604a422380e7083e155ca1084e0ae67173cb755591832a4a1c08687812b215cc61d886e52b1d5cbe33c899aae0705b4b81572d87623552b95c3ad076236820dbc1b5036e169c2aa57299c8234d2b93c6872e4b10a423153aba7563d4a93ac5950d2249d2b91c4f12cb15c862788604925724ac441558f821a4a1c3df87c10b4e563aa5dd4bb0aa95c7e3bc833b24ed56a634195a89f130a547c4571d8e5a59b2b8dc04504195c6635386d4ae2f194c3a757158f221e4c48891ab0eba1dd2b04c2e32c115c4e3bc879e9faf10b49d34f7d9efa047c7eb57118a6a14cc176570f8bf21e3ca4984bd0972195496b52d584ae4b5230cc6190e5d480e3e0855724055c3639188f890570d0c415570b80d24ecab84c42d09b55c1e40a8184adc3140cb7057059222099ab7cc6bd2df15bfe03896fea93314248af517f8b0e05941dc8757292a52642cd917eae071d5c8bf57018b9e4b4c2849451a8a224d2b7fc34503094e7e2ac939eadfb161cb2d528fa51e181aaeec5132bb95bee23e80b2adf313c438854938a62524ab7bc5cf0f3d5bd633b86f09edb173c7b656f38a1e5bc623c84dcaddf1b443da5425897612f42a39424addb1dec2e7965b2dd746543cf56af87525abab74c77b2dcf1af43cf52df8bee4b7a9c4c50500e64e22b72c1f905695b8e16180751e91549e23c850b28bd20c6418810d117a2384a9384c6a5af18dc8d592d6a8d31744a3454678ba2519c1aa56e189e23742b6fc42d0af55b760238464adb71a0438656d98026008c0aa532587224c92b6bc0c31a555b568ae80e2ada71bac28f49678912259ab68d2c7263d5b3e32a921ead9b49e4b58d6b107c55b2e022815cad930af41f256c58a065b12b63c5030c0d5b164709568ad87519444556c187520ec45e956bf8bd20364368967aad7b4fa48ba87b4ad770ec45d356b982da0eb40db56b7a51e459ab5ad16717415ace0f481e506715ac644291ef26295abe1d68d069ca30ec472856adaaa21c4ab55c23714c15aa60f481e706f94bee3a592faad4f238c8f793e0ad4b1d9c1e6946106724dbc1c356a38caa194c95a56a1807e055ab4fd2ab263d516e32a86d4a8075a740d5940328b55a762ee86c103565a6e97b879ea553143c95456998c4a1b521bfc6a706fd5a5e31886d4ad2b175493556938a32102425c524f80c2493ab48d2b30bfd5a3e39d93e8a59b173c966568d80aa009ab45c6bd0e295a261f2932d03515a1e0b2816d16455a1605f840112015a0e01681f4ac6736e4b198dbcad031c8ca195441a88212e2b3fc2c514fd4bc61d6816d25e159f61608c868c3318644874f098082029414d8f0904f959ee23c850f09792e161608b84acf30b141f2567784e60e12b3ac195289159ce98883e8ace302f40d4566f857a0fa2b36c6bd0f3559ae248962d0f31))) (q (ReplayFast.packedGroup 6 0x284e1fc83a92c9a1f4cc2b8965264625d650c9575142525961fc8015004a008400d89652aea25d2c2bd2a7021a2384bfc9856ac9b1f4c966c19507524b34953882d23de4d7c4b95515aa2a1f4cc2c964d269a47bc47191670f9e2862c2cc7d32a2a160c4b1934d23de238cb2d89c4b0af459c4b9564d8f9e25d2956c731255a243aa8ad515137d54be1a6964caa2b1f4c3ad858f2a2a17e4add81612a5d615616583a721a554be2c783f92aea005401281550e8a4ad42e4807f0686615450c891712e901fe00a80250042006c4eb952f00fd6156bc7834312e64abc99692dcb0a725ccbc7807eb0a30fe400a80252b36613e3a28154b08b1d7cc2254938f12524ac26c5832d29612e2c7875f2b7561263ad951d257d524e2fd819b2925611e1ca9604b08b17d42c995baaed7096cbb5533ba676207ac21c75f2a2b17ec0ba95ba9f33062ca8a94708c033e1c7cc828d1f71049e0938600b0831744aa2583f8bce4ad2c1ec13d01c160ee8ff92b6ad070becb41545da8ba49eab9bc65b2e6d60e628497fa9f433e847c382851f31124e458849298fb60e456f807318f960e60388075160121a668988691ab160de3ab833115694c9e3ed87d91aad48969939224b06b5db430147ed83ba19a43f64869961234044348ba2b06752dc3ba4c2584ba309413356cd875e1d5c1a196ccb06317a496f582f875e1d5c19d96cca9774c5494041838b0e0f8c441888711164a1c96392b32976060a437c3b50eae21bc99c582d82d201cc2c4834326855fbe11790a28e731ce4bf7582bafce186699786450c3160a63c092eea3934bfc0cd96490f1e4722c11c5c3096d21be437929782d20b2c94b5321b046240a93fc0bf1206465e8cb81a2a4935ff493f43c587120f14990486d82da21b4ba85203a50e22e437284f5240548fe92480c4a39347249e3923f070d609e27486bb0ef25c4c37293871239233e46794da916f1aec28088b6a5df4bbc3df52cf8b124b3aba9c5fd19a5487690e9752a4c30d0c9304f2183161e8a0d9c18b27c23c840d954ed8a6a53b2c12c75f0af5608e8cb92f8a2f345e41c3505da0ce3fc417c905cb0434aac0c04f2b9e7e3cd41168f2aa2df219c8b753fd80724ff2c0fd34d303b4aac985581ba0c6091482758198a3212f2c0bc587292d60562c396ff82d25bfac09c5dd122960460389352a60b062c982580f8bae245294dc3a7253553060c58165260950760c594c0a47b010c91e52298c9e507246bc2830ca248a2342c8d70d09603600b80dcb01700f4a3a580986ce053ac03c2830db1601614180e0b00710d40464e018e46542a263c4c71c0160061a48916afff5d8444257fd8762563a8a5cf73087e452abfdc5d1032254de05e95370c0929a6497882d0f021554938406f80de29a2a23d4472955460e1d6834323055fe62eb83a912295fde9dd857aa6570ec4ac8932aafeb1e043df54fd8afe172c3ab94fcafe7062c41983e50ab6220c442928723de5fc698a87bcafdf1e149f454cf8bba533a3f2c7e5100e03babf6c04d02ce0602a23c8c11172511a9add35b0f3d58ee4128829116224a43cf879b0b4658eabf5c1ab0b4e591abf4d49b27c14f7e1bc93deafcf175c29f53b1918a169c9d857e586925f940d1882323de4b1c442817f024a0fa2bf2c12302425f8e1f497e1a62205fa1ddc87d07755f7e01b808d002e037abeec3ff27e15f6e2eb81a4afb31d6c9224af58be2175c2948191269a1e0457a57d78bce171abead2f711dd5f4e40f91ef250e238c3de854f0c055f4639f97aaaf9f1ad4b4d57cda96e1a4abe5c1270c095f263918f6cac634b1cb1856938b2a4d9ab30d7c70b8616cc28c969302925d34068966126015f1e2e185b30a32103406b84b8a87b17a4368943caf8b1654235520d8cb64832b10c1e903ca0cba8e2c19b0f1e0f3c1c14613a41e477c8e2861311b53fae7f58fe7087e3c8a727c2231c9e5882be1c64b0da55f062f28409096d479617b91e4a68b4d1430157bfa3a21a9c92d827ea5234a4493d57bd8a424aec29152f183164bc2bddc2f521d55ee60f481e7070d5ede29982eeaf6b02b408457b1ad5e30ac1d38c2c9fef0a3c7fb56998c365a62b41c6472d055bd668c8c2f0766342298cc57b234a5bd2669caef19a65ed466187d319ae1f6c66487d719aa18345c5979b0bba331498c977b18314c6666481cb250a29941cf97b1058a42bc85584f50a0e4c640e18ccf231a332abdac7d319ae1f6c66487d719aa182c30685f505e65c7c662875f17160e8c2ee977b1832072c0ba8a65058a3ac4857857b09ea141c667842719955ece2c494aca50b0f2c942455d90521572bd8c3ab198d533633894b708ae469e2c7841aa2d31a4c3af91a69ffb3ff48b491290df244aa7fed12d22661c1489a452d9ffa533429690729ffb401c81d82891ff9404ebd882f705f6404abd8d02305f24342af5c0270fc257aabd7c33b23d95eb62eb81a6af5717a4368943aa8ef18dc8d5873705ba51328f2c35123ca3a0245bc5dd017e5c4c4938827116e51dc0d4538791724a1c9c397a98aae1eeabd3c75f06650cc62c38330af4b1774b7357a389fa1812931d26329b554968ca952490f71e040ca83b710f545ee3bd917aaf430cec1f1579fad860f92a32c54f28c95e760fb891104bd5a0616a9680af371de493b5799a792) (q (ReplayFast.packedGroup 6 0x101e01a8406a30f0964710516b89fe55022d1c5db22d616942d1969b25f145ae2ed80bf092a501445885a7124a1e7a831c16d0365415e01b9462a09f1e44a1c4ff3852e0a2c83a48418c9221040ed4f55b0124692795c237046a3caa79cd0d70642440279acf551e6a461c127824d1e713cd67aa8f35209e09448314f559fe6415c11b82391ea9415e7f98f3f047e428a7f9c235047a08ec7a44fed9fda45acbaa8235047a402a7f6cfed3036090412490569fdb3fc47f6824f1fe545ae11682332fdd2c7658e8ac116564cd45a84f8b9f4e3e2c1498fcaa0d3455c30782149fd3014c06280ef1f9b20143fe4f33886a10ca70cc5d1252927e60fb8c2481db025c07692ca8b2f13c42cb972293e315d4be249bd8afe49ba4c7c5d128b9263618892b4930b179ca4943f1879a1e3c16a862f0042599a0dac18b036901fe03f83f1138925460608fca81d703ac1f4493b858a160c279c3432ce652b21f8c015004a61440ab41938bb2609a075d26d110d01fe03f80eb13f261244e740eb93f2274c279807f137626f427385cd08e2064c07587570dca5582075c0eb1351064e07589a9075e07244da40eb802a0094942815480ff274c4dd807f135a13cc4c2897d02221f3c3ea875b137a5474b249461074a272c35d84e70b9a11c41f88605296a238447188ed021a22b44468951092226d449d89a900665b24b5c916b01da03ac0c9923e930b26f44be898509ce173430288e1136a5cc44e74985939e18cc310862f0c5226f450387d928d9255612782491e4d13ce4e9895509e617f40eb49598bfa1f72279c5fd0a42006c0108107137a24fc31786290fb21f5437684f301d226144c78a07131913ce2798f331fd125564e9895513e21f644ac49f18bfa07624aac9f90bfa14842e789bd127e13cc00a862f004218a44f887d50dda037c70c895514224dc437288e127ce3f3408a90c69c33173c50394b5017e25e24f8ce19137a27c45039849140938662fe8a1f87b60762509c59508d1281e2e68e1893fb1b943ab87ba93f301fc4d649ed874a51c24ecc6832651274e00a80251306055a4c4c1690686245a4c1c3f9002a00942c785e5309e4ad24a8c18b26464dcc4a847518ea21eea4b4c5d1034d2576391894292b318bc31986290c4251b24a9c4b70972036436a49418bce0fe400a80251281251e9969640928b526c9a649438bba4d7c4148929253925064a092b483070eac0c149418e960552467c77b0bde11c4467493dab56566a418c0e708eb0f44bbf407f80fe26d43ea893d106211d43ec895888eb26f450984751282262427985870c0e238494393392b2224f441889430fb2044400a801b13b2610c1e381750b2a5e9c04689fd0a4603924a1c7d9131924f64de8475131213cc50989410b9e52044a18945127a25724a1c9890b9e26f45098475128220c4279895b0f02254c4a181912ff65c8450a894711c2238c4a8887723de49cc1e3817503521e7cbd380b50d6a544a4a9c989137a11d427989630b9e24f6bb69370906326f423a898909e601fc509894112a620c450085cf2902285449e89829063262403f89530b0e11d44de84f3142625041fc957513f2172c64e883111c2260c9439339127b274cc21859513da24f44b449fd92b201cc5034989942626f423a894113fa262250dc745257527f65098a1b13fa610c4eb4a1b802a00942c7815693fb284c23a807f13fa26f44a083530c66009418a83b505e20fb41f783150c52006c86d90ef063208a48344989942611d44de89892cea25d641a8937207d256e00a802502a925064ad8a1b09e661044bc4475942626f423a894112ea256c50d897909e24e0c47191ef26be1f6450f49758faa250623a807f140a01fc4a98a1313fa25a493d88e323de4d7c3e78a00927b0fe42758941270655d44719761140111d6509807f137a1e0449e89fd12a6161c23a898312ea4cf44e949758bf627f40ba9843309616544f684eb12d225064fc85cb2a8911d603f893d08ea254a49ec975259a00540129451128224f40ba85fb3096055aa28c1c912f925d64a78975142626f43c08587267b1d5c1da897329fd4b364a78475876e06549a78835126e11d44de503f876e11d2651d013207d2856a28933892eb284c4e24973927225cc2ee85d712e924e62e78938942701fc3ed89b493ab5d8441649658dfa1e7a49cc5d10b96259203fc94f142626f403f83a9254e20d449b89392ff2275423a898a93ab5fe4966891930a2285249cc07f254e20d449b83a912f211d63c08ca280ff258c49c807f08ea262c3c089d512ea277693d85d12679262e1fc8a152aea287a4bac3f912e911d61f88583269a208c8f792c711c652b493d898b0f0211d24c5ca1b13ba05d4c2244758bde4d3440f85d70a52064444c847523de221441188c5250e21dc2c183ab0f7e0d743de83e30dce1d4ca8a493980fe0fe41f88015004a008400d893912ba263c4c581910f020eacaba89870b06175c3d1934d15ea207c41191ef08ea21dc94388c5110a0d5c3df83e30e321b9ca8ac349305501fea8a807f12ba5d844c388e330a249ec4c4407f8ef617ec4ea807f02ea612c4df407f802a0094010801b30a6177403f979b2f1e286a4eac59330a2610c50a927713a9545600a80250a6e055a509d515142625743e7898d2ec2238c93d87d31311) (ReplayFast.packedGroup 6 0x24e629a97b692271aecad394da9123487419b48758dfa50e242fc78107560f8c93c9465111520f60e1813703ad1ece2b5856d06651d3e64483b91809185e14a8eee8a63079c29985310d4e195c31b42158472295a0eec05303ba483c3ef8617042919a61a788751091183e35086530f521b522aec2551c41149e0e181d4842708d418c866904250c3621a869280033a540008e570a5e14d4022830d02b9105e11a8319191d0c6e29785352d950b4e32d877484d700f4b67422f886a024204ec66f013900060008e9283df10fc448400180023a5204ec5330a62192ca3e40998d421bc2000c9ad00010026026811900f50006747824105a608bc0008e7d0a5e38c4018829103de20dc41f885f0ff2105c3078e15023e09ac21a80091d36011cbc44009806208bc0f7883f0ff2200c41e8913106e217c16986490876383c293809d061e0c0c7558e910e321cc421b843d0a72100406480050012026403c8e81034e05ec18d855c84d7047c46c807b1c7e001c18783031d563a44740831504d5183e33a8e8f1c620a440f5852f04b255c46398e9b0562192c349843508be21042458e9e882f0b4c2b5855f061e1dd21a8c87506a10fae2b5855f0ee90b4e2978158845f0bcc17d82f51d2a3aac748876f1d4609241858e310a6a35741178e9b05a63852185c03f2ecd0b4e01a8ea70ede3a8c21f8297127100d63d9874e8003083c000803505e60bd44dd926f1d2a0d7c7484035842e00d2168c039120508be297853500720c2c0ae42178a5e14d401c8156806b00d441b885f241e0004117820f0a5e15ac2b68e15009e3a541f58159061e0c0c75583351d220c64168821706a619a41e987cb1d51027674f852f018a033404b809d091e265c71f813714f507d62dd852f0b5a510420b403583ea00d2000c00103eb191c31f8eab0ede3a8a000c001108a20e42b5856d041e0cdc4dd8035af0600a44da40018ad615b4107833713763a6418e822f0a5e0b4c42f883700024dd410b8ea30c1e5e0c01a802d1d3655c470a4001845e14bc000804f2f0607d470a86491d4655c474d49bf80a608424ddc2f305ea5c4474842d39d320c7411782131d2a3a6418e822f0c2a26ec74882d3000e08424ddc56b0ada083c19b85330a6a0c0c17649b7806e14c429a80a12d1926d6297853502ad26b629785352d4126a62af95f0934342cc7d1828f20e526564ca8291052a0a1c7ff4995932a3e341428f9c932b0a241498f8093230a4414a8e7292fb0becbdd474f8ca61d3a4b9c61b0c3a1bba29dc5810a7513562fb856909aa171a4b1c5bb09b1254e1f38f750f7d253e21a94749273123c420469d8d3a24e249fc75f0eb60f6249cca6123d609ba1bac37706e9240e0a581568c435ccc303450b9f42142c80282871ff5142e148828b20e10fc60cd9478836f0fc43e981b687e301fc0db83fb07fa18bc31486ef0c1a13620dbc07f07fa18bc1fd8629138a142c48189b507e21bbc8a289cf09b2039c07f851312fa26dc0db96c487e31f3c4e58903136a142c310862f138a01fc1fe83fb07e225f407f92bd09c2136c4db86df09c6143ca4085852ad626ec36988e311ca239c4569273258e241ca6d870d0e2226b40cd83cf1322071c4a78f6b087e05841ee818487e3240c4da850b138a01fc1fe83fb127226dc281893f1376143c1f884db12c626b407383a91c3124fe310862f138a272c2858903136a24e44db85032ad6239c48388e324e622b4470810d00fe0ff41fd848729b61aec36989ad127e254c27086df0e1a1c444c8843f027e25ca4c8c6bb2cad25ce1fd807f07fa13844da87cb1ed60f747ab495380fe039c26996b92c9226a249fc07f07f20ff41fd84db09b2452436f81330e1a10fc7b8493980fe0ff4adb80e7129e161c0b293c312c5240e28586290c5e01fc1fe83fb0faa1bbca2a91448fa31aecb89450b80fe0ff431783fb0c52076428589d31376149426c87d10ddd142e0ec807f07fa0fec010801b0a1604142709145231e1f444dd450b927e2714284850b12711f463e889cb0d7644f2285c93f0a160b0c4c882bf132a27141fc83fb0c52239496385950d22610c234894f13525754034858703ee4f4c4d0450b938a24fc284807f07f20fec2ca890301ce258c4b9946d2f9623b405f8811137604a428594d89207271449f81d900fe45148c789bb1206239c48387d1139601fc1fe83fb09c2463c36f8eb5137524e649c860487e301fc1fe83fb09b603fc4be86290c4218bc4e284d90dde039c1fc89cb12a6258c2d985e5137e15fc9aa93c3134205b41f889a8a90301fc28786bb137544f636f893f138a14242e7946d11ce241c38887d5227951b630289c4a27b26d4162893e9ed70fe489e83fd00fe0fec26d95b7136e10fc09f8f6aa8bb5ec4b7a5451879e559a448c02f11214e262c49388908300d442054398bba5c4aa12c583265d1b0e32186c2a4df14d493744078c92101a919c29d246550161239682a7071a8495b53738b065f9a9b8c03b2ead453e2e89770a28b451403f4f0ba29e01fa1bfc2a106fd12161548f0a816302c4242519d8bca4672920d2190c4a4902239c3f708e54cf62f496bca3ef58848fb400b87e6002a966c5e728494b2e3c796a4a52b067caeb526f8ada56c24cbc5d3132d49b62ea9484a47f1614b634e71876239c28fcc30d23f1))))) (q (q (q (ReplayFast.packedGroup 6 0x26368f1898ca70f0114a09459fa5ca167ca0a48af8dca1de42ec86bb08e24e1c457891d2cd527662c4807713b151ee2f092de89ab01842b485c709aa5ed2a32d0f528f6408a840c0412ed11806a7a847929010a3e2c3934485170a3c8408601051640b2a24d465206d400e7c29003052a40727cbd52b1f2d142e2858ea305ea0bdca245481801a005c071547d8f120e12a3cc287211551b621f823ea8cb422414290aea8ab0fec1fe84d900fd369684e8fb5052a43da629c2db247131166d28c4518a60ed463754538f125d3a2e9d4a1041114ee2e9853a8027004c0118156a883062c0b2981d2fb5458e00f9162a44b578c61c50918ed248940fe821b02ae3e6e0b883349d2f42dc7e48287212138de7598e97050e38da4d0c9a11f3651041438fc4a88342347cdc29505123e6a926c52f2fad0b9631a8763004e0b943905147998e2e2c57789dd19a541c6a209070a1c70064006815ca0e341c480241ed83da0ae48024f71a0f606824cac9951ee13fdea6292b49f2b438c88082f7228d3e0e350924c9ee33dc47c182971fed3e0e7c1828d1f295106ac59440a8933e3c1439000a8833fec144902ca6cb1e040ca83b726ca507a9fdc8f7296e3fb29ecc01d0022037283dc00f20f54f4e052884c9cbf0bdc72f53b7807205529c6d74d0b8d494e12b9252a6eb435c17c9112a0e3561c838535ba5fa13824cbc471132d4b6e09281191ef94af674f88e2a5371424a469160a27b4e04b2482d50cf244f294bc77b0c414a5623c9214a4df04048c851cb8c4e472a931c37d29c20e0a8f5c789233717a4b775189816a452649388270345296628484fd14b144f611182250ece5d0288fc0452c32187c105511d98ee31e41da8c888e9f1d3c63b511985ba1c82851c5e50b1e4ad2815c5190da212ea805d02b048e0934805502ba146090c81550f1a4c64ce286dc15f26bd42562e794db09fa514a83ac3a725b626b4bd0507390f245ea79ec5dd1e79403e0b683b30365402668a87cf1a2d3ffe28086bb1cad3ff600681fd18493fce27e938c9fbb4c543cf4fa181124eca7cec5cf2dcd3e2e2c792429f031c8c74f4f75875e52ca7b8c995201a41d41458fa89edf177428080bf0d76395c97c4f6b867661527abc15912060c4a13dc27d290609ec0cf85c69d5726547c58ff320110a3e300828f052e3fea754d15d10993a9e13d929504f93a8e7518ea721360bd48074ea785f60bdc8014ea3a152401417c90949d3f17749db4e9baf5a466ca5543f1879e0fc2184c3092bc93a6631f824b22ad3a4e27e8ac69cff186c73f423f847e3a4a399c7330e413a562f484bc9d2700acb1442df85be1c82748c5e525bd3a3e2c7857a9d0317949b54e7d8b2a1192739c5d12ede068a72bc5a50b4e4d6c24a4e3f832259a2718d50902b138660c885dd2caa4e4a707c58b2a11226ea31800d1135358e00693fa9abb0d2cc084ce381b212f20f0c7d503c1271627e952529b5256e2c295e09237086c19b41e18fa627144ad891b03c234c4a4e8afe979f4e14a774bab82be25a2587d6a30da5274e00793d8939723dc19c49c583c21f543c78d1892b71f544ad4965a99a1a4a4adc1e11731246e3c181e10faa34ca3c6c64f0c9a4ad20f0c78303c21e3468147c3a4e625923c6c78d03c233d40f087c306862be23e1c78f03c21f4c3e1891b12b62adc0c892dd270a22124adc78f03c21f4c3e1891b2f1e340248dcbab161e358c45fc34325211f0e1d38cf68f1b1f0c1d2962112b607843c7878d2cba30a23c6c767074a1e2c3c795f50fa61f143c183db073a1e342e285c10b7a16c42fc8175038e0764199955b01fe04dc09781332312004445f858f0b2a1dcca208ffd0db2480432b82ac917f1e2c3c685bd0bf223dc90e863724325f6432d97048fcb42c43e3d0af0dfe42d23e1c7d30f8e1f143c1878f07b60e7488e81d503b211d409b90ab0e06445a0f0c78f0f1658643c1878f07b60e740f087c50f8e274c88e90db05ee447c3b791190e0242aa2bed35f19c645ea175c677086507860f082cd87b6272a0f0c3a5138a0b343c1878f07b60e743c582eb074a078494d8d1103c21ddc3f287830f1e0f6c1ce878b05d60e9494d87d31236344a166c75b0f061e3c1ed839d0f160bac1d281e125361e342d8858f059a4ad41fc89a50eea328c48891fa859b1e0c3c783db073a1f943c582eb03c20e9494d872312862e520f0cbcf0afa383c6ae83a51c321f0c2d891772a121e3c3c582eb0f060f6c1ce833b21a207842a382cd07e643c23e1ce0f06761e3c3c582eb0f060f6c1ce87c3041e38c23e1ce0f067615f45e78e19037e1e0c3c783db073a1e2c3c685c50b8216f42d885f90f8622fcadd905f03ca23dc33e8e150c6d38c6868832120bd38663c797b09c2b1d04aab4bcf8fca1e3c3bb87d3179e246c6914bcf8f1e34822bec78f0fca163c3bb860b0afa2f4448d8bce8afb15f49aa8d209c1f1e3c6834d5d8f1e5aba52bc0452ed11f963f2878f0f060f6c1ce878318761e3c69283a90f8e43bc1a48b0a93a71f1c87749cb8fa607523f2c9cb0fc9273ea2486d893970f444e2c1750f161e3cb0c8f6e9377525c2a792968fcb1e3c3c187e506761e2c17583db073a349416590d08fcb1e0c68a42cd86763f7486882cd02aa00a401f80391f6a3d3c04b8113009a1f924d6c8771105) (ReplayFast.packedGroup 6 0x37046dc94471b790b3631686f080db0b3403683bf0afe175c30188e323de45b4ad2d2af15f94d1658583cf0f1e066ca8c8afb0eb64afc36f83cf0f1e066cbdc8af9268a0e3c1f891c505ba09d4ad283e507d257d618e9050ab4b06dc160979d15bd4d16ae98aef07d25c8c7468341160a140c56f92c9160145b63ad92bf0dbe1f3c58588f90afe175c30188e323424cbc32283ff24e647bc47088b902224c540d181a72f4a1e7c05a80330b4a063c35a86bb0192200444984032b4a2c0ca928b048c4303fcb7943bf859a2c24036c6210b0601b41df927b11c623948f792c7269a1f7ea568d06877f344c0b48343303e348a036c5830c421edc9a2927b11ca4b1ca56900911f2175c93d88e323425094322858311ca4b1ca5688ed111a229493991ef06a606bc08887b7262a25a40d197a50f3e06340c780330d76032440087fd112621f4201916d00da4b4438383bf07c901b61f9806d13461f7a9a2c7cf1aae18849a28d12a55303fc95453458b064d541a194ad169a205c96386b50d7a47bc44381a307d202d46808cd32c4a0e3cb0252718b06175ca568b4d102e1ad48d084bb07fe50925a6c5830bae52b440b89e7a3de49cc7ee46218f9e279c9388621169a4d143e78b0b0afe175c30188e324e646848f783d102ea069c9979315034606241ff95f50f3d2d362eb8b4d169e2cac2bf98348c4349c44f393450f9e13f42bf85d70c06238c8d091ef255e4cbc3108b32a68b279c58452718a6e52d24f3c53713ce52d493887cf268a49ec47191ef269a34942eb927b11c64684a1283ff24e647bc1e88175262a25a40d1879f031257d605a95138d6a071c9dec13709754d161e887cf02ea1d6c2eb8d23269a064440f88290f4621dc4948d572bea1decb74879f19a60ccc35a80d92a254a8e0fe970493b313b44ec52719a8a49ec47191ef269a3472650c679066d279e29b94b5090e160c1e887cf0eb605d4b5985d70a6e49c493d88f909fa238c4738723277a47bc48383ff269a18844f39633248e3284160834d268a01a49be868125465cfa938c7cf1a464d34414892929b6355a8f2c57f2e86238c8f7935f15f905ae1d4818b034e250c2be881f23de0434442927107c60f940b582c123c957d6680872d1aad223e1a1888f295957c69a68c2c8c434c540d1848f0c4157a635d93150c414e4e03984ef02514c1e0b48343075e4d0a96ec0fb00cd4ab693d88e11172539c6a550758bba06443bd83a7260e4b7483a8883110a21dc8f7927322f60d64a1a93930f3e0b3c34c809b0d724ab27b7d641265a3dbaaf2c5dd29b136766ce979b1c19578e0e58d50abbf13542bd55d7857a0a0c36c90a484b30ccc19b80e504b2430aaddc7d11a5d4c1e2ee96e9260e59baad8c4ed1bc5569e39193aca6071afc66a5073a0e624ba8b5cd550dca352a3e8c7db0fa22e8266fc0bf22d520ae96396fe8fa31f643e845a38d7614042d144958d7612542d28cde88e7199c23947d1a60620ac3e881c914f649fc6a147d1a60620ac6a181c914f602fc2ed8e0b034620a449487d50fa23832415c82b160d562e2e085c3070120ae4158d50ab0f49cc8f797eaaacf06440d5531ba6360aca981c7db260520360d1880d025555861f690aaaabf1774bd292f72ce1551697b97a4aa8309a4af45303890e35443e08ba095db56444708aed0aa2153c98149ad935a0d5aa9bc5d1285554ae2d885c10971549628784baaa3b08048c047c18f82277458354ff81b6577aa77c39323d54e7e688971f1aa50b4e32882d2a64b0ec4b6450918a1254da579c68129a11f063e08ba0930f1e242f482d507221cfca1d97ab267a0c4c36590908f8334845798b070f8217f44c3932525fe4a140ec80e701fe49ec47088e3117247bc6978cff1aa6352c1a488f509e24e7c48b532595e617f40ea49879a86261c98b8158930f17a40ac82d50e720e4439f8013287647ac99283130d960e948489323130e45d29f3c4f127cd2bce5798d20a9c3238cba14af38f822bcca5ad28502b12bce58387d9105730dc93d88e323de062c47a8d528f83350c3e094b5160e2bcc4158d20a6631d6c3e6482b9a2220ac5d048bf81a24cc2415cd5324f623b444688e5258e2384943882b033605a42c394e1117e34bc1a1818507d201a46aa878f2a3259bc1608cd12b7e320aa71c0690d0209441328c82917f0e941e788bf1bd95386ad78d2e9057161ca708bdb10562dc2a70d27b11c2043461b91731a5d2bce6888af3174134e62708b1f8aee4f72579cb07163e34e457954d9ace2169cbd254c58d6e01baa50c4a9056934e693d88e5258e238494381690eae354c3bc87bb0dbe27f46a595271a7207249678a7a963f2c1ca508af38faa35523e0cd430fb252d45d087c11a2249ec47292c70b0e52b469747c1963e2cbc3e087cf16b51f0659e8757075e1f04b6497d115e51f06441888b250e4acc3e094e3247e1b7c5a3952716a552d6a598ba0a91b0ebc2c383e3291a49daa59cb071a2249ec47292c7302e33faa50d17f186d526e05e81a2a91b1664b615485ac82221c963807302fd45be19d83a72abe4b742a8854f22de220aa40c3b10ef25d1c1a4888724f24b1c2a7931e87c34a041a183e0a6970f9493c88870ab6153c9a54cb58d7e32d2a0ac24b1e9d504e15a82ad2d4657fa196cf051f110cae195832d2439)) (q (ReplayFast.packedGroup 6 0x175c8b388e3234250941ff91ef269a23b44469315034e068ca9785a5016a31e4ab192471a3e346c29f94451a3911de05b879708ed208639f80130e722cc4b0781f705ae240c849808525461b1c15a44779a46270c4e084768eff01b49968315016e1e5c036832310411df650f80b7262e1df457d806d016e4c5c3be8f750efd47ae0428c249eeb1cfc2eb8d1322ce238c47691ef2342223498a81a703465094a9785a5016a0ffc63b95631f42343c685853f288a34323bfd3171a2d1df605b879700da175c9968323075e0e4439f877d161215fcbcf84fd2ba647ac581477d875e1d5c179879712922534584857f1eea52e429ec77f0efa1b8c29e4323868605a448b89c313820c8a996cb0d068605a448b8d58964319dc8d749ad83221e041d589ac95eb2c848b388e323de2bd49a694a518ad2c865908b5ca5731e243ac82dd0e65312e625840118992c8663797f91b9520862eb882122ce238c8f78b21255e2c5a598c399282d2c868b388e323de238494394bb15eb459c47191ef0bae4abc59a482196622d74590866ba6722084497453f8bd24ae223bc191269a2bd41d587810f46207c41191ef10ee4a1c462888506b254541ab435d86865232075d761125d02de29f80eb016e59fc0368d251ab60eac99683e4816f14fcb52866b2cee02dc57e82c52e9202dc683875f125630b40ba85930bea160c8f2893b18f21c8c3ba92470d02346c03982598a0e183475c82590af60e9420f941107c902de45b82c50ef217c42eb852903220eacc14965f2d120f9437086e30dca1c9439480b7110621dc44c835d07ee11dab3bc66b0a7e03acb458a74a6b31de440f88292ced19ae29f96a500da19ac9ac96c3161a479464456c38b26175c69396af8ebe4abc4a18b0d104647bc39188a5258e221492387752c8234fcb46c68122d958c652d84bb097a102c9f653b1a7ee50ca940c50d274d49862bd88f72f2119ae075806d150114fe075866b0a7d24ee2eb93b08cd714dc0ac83db250a0742191c5f10a5205a42c187572d5e205446683af0686219cba8866b24c20c8c38c881723424a1c2eb982f2d1a4a0229fc53f161603ac29f806d1ab624ec16296311a295a169628774ac630ebcb5783432c6147961a6807115175f84b20493b945a2a2c1d796848a7f5a9407585d70a6e24ec3bc9695058a5d2457d8583309a45248f2853f19ea331463b8723071e07dc7ab8039008e4ecc68580730a0e5ae63068f5ca29302f48a497a4ad2b29ccb31d79b2ca65d2249dc0eb00da345c49d8a80a7631e8c9d89372a6b3345c49dc93b161947961a680712fc5437e1d58d248c330eac691453da2ce238c8d0857f0c3223e2075c53d23ca03ac86f9359166606440e58adb2b22207cbd6535981d6479429e90df26b206449a683ab0f022bd43d1881f104647bc1fb8877250e2314442835906ae0d74a8ac69f0e32160c2eb87bd07c61d54a8a535981d6479429e90df0bae072cbbd8c54a1bf4d6457e90df0bae4d740b55359ad16175cbbd81cb185914f68f280eb00da14f46e68b5f2ff2072c638453d81d647940368b0d0bae160c69397f90ef64d3429e882907fe24a4b7494db0f3e1ad40e58c2718d2146cb3151e581d64d648f28d5722ce238c8f7934d1a494796b4a91e516125a563bc85d72d16348c8b388e323de4684939896903465094a1c85a5016a0ffc35a86bb2ac63474a928d1ead171de49a683ab103e20a4b149677a50e24a443a87bea6b301b40758f219ab22c344a28d26969b1a4c7f640eb81d601b46ad8f21169949c60bb91810fc259da790c3b1301e2c2a5a6d6a5039630ec075cb4d00da5a9478580eb1e4114fe9ac853e81d703ac1d8925912565d8c391872d0582574c56f963f15f103ae3bc81cb159e160cb4a8c2924e25954602834d07d203ac44181610ab64a1c94183a5277149c63bc81cb0b065a54614897b0bae49c461986bb304e5c4c61a892725922324a558c30a4e3164c2fe85e10a3649c435a86bd19a60e3c0fb80d905693c865a6806d2d4a164cb618f21161a062c2eb8583034e5ae46444f2180da2c340c5875f0bae160cc078f2102ca069c9aa87231046209468292470eea4b1c462890705aa34fc340931f03025094a1983dd08765a2c66b56c3839630f2b5ec21b04bd49c62c1875f0bae1e7c77b89270e46209c464904f0eea068ca128911016a0ffc93856b990460d34b68527188f612e28c1c3b12fe52d360368b4d1ab63454b5281cb24e2460c58556af8b0652b2938c3af2d0a2b6a5a6d6a507b62d34938818b1c82476cc078afaa4e349c40e58c2aa4e35e6c86fc1cb159d2d360368b4d21be345a5a6c1cb188e2b745a686bb0d7a31a4613851b01b249c2b52c06d2d370f6c3ee568d8efe60aab42c583111d26b64d683e4ad07130c078567581ce06d22c0c5812d095046a08888694b71b3c52d48c38842139446155e5a3de49ccaf256738bc24dae286936aa5db05d49765671a2ee0bb2996d32d2699550e3b383d12a8559ae1c791c4accf0f3c0cd8386893b127425685c6acbb38947c442cd8c4e0b32b2ac2c118095936b868774991b0d0419d8c8cabeb4274afa90aaac67141c09455a78f36569c3875629affe0f92036c7d300d94c461a194ad26225902b02c3e5074e2bf2036c06d143d45b69678507297d01b63e9806c877f) (q (ReplayFast.packedGroup 6 0x9cc1b296e52775285eab98a169c1b1aec07380ff1a9a11c427484c913ce22ea6c5c78f079e45dc17683f12cce0a846454cdd89b601fa645cf3920c92ba695f83a3238a1ab44e9827c942f0ac40fc93ba93cb453c17992ed13ca285c58184fd0c0a23b4473888d120e4d1250bc58f079e1d6c95f86df25da1d143c7819b2a32285c574927b11da223447191ef0b0e54bc6438b0189fa57a2574ca1724f6239c483875b2aae1dd4aec8681160213f47f9964519a9285e50b927b11da2234a978c7e942f1d6cbec95572bb22c045748a171b292c061c781f704ba04e415a4ae9a4f6239c4838a171b1633742819658942f49ec476888d068659bc66649e58e8a163c6ab8b090eb60f3c95f92ed0f1e066c6a297b9142e589497689e507d22224483888524e61d6c95f86df0d76569a50bd5970dbe1d6cbec95570eea57643408a1713ae464c6c686eb09f256d46cc4a1786861aec87b95d7071e334a4f2c343069a32520c2c30500da06146a189e5142e49ec47192731aa6536c6904a1796b2425459749e580da35420c2cd430eb64afc36f8d51030a4bfc07380ff255a2c1a0c2cd5129661d6c95f86df0f1e0f3c0cd8d4325da3544a8c8d53160e344493d88e7120e23b444688e5258e161c1a1816907d20614a718ff2860b072c182495d92ba4aea4c4d1d52a151f7e4c48b0c860b121c03683050fbe285c645973b0f9e2d744f28b34942f1f3c6ac853d8ba249ec47191ef0a791f7e2f484870bf61f3c0cd878929263834297873d2aea5cec2c7919d2b464b7c913847b28765424b6c8019028e4b142bd983308650c1618287df2d35256e8f792af1d3e37323efc4870bf61d6c574852f0b1e260c8ce87df16122c040f0895b02ea0f44b59974b0af6285c39a8db70dd62b9250bc5e525765424904917692b7285c39187351b6e41d45918b1712b62c6a83acafd22de2be26dbc5e5233a260c2c7852f08122c7cb6c86372cc24f22580c745142f4aec57e89e58ba24abc8f788e30c06161458047df890e2ba44c189e5142e174493d88e323de1f7c575c189034d1f7e0f085e50a5e1d6c2fd92df0b8e11ec6db87de942f121c574898313ca17942c7875b142e06640cb950923aa2bac0ba940a95d7170c1ed839d0bca5d342a38d13007e5f1c0228aeb097e589c6fdc6c91e61285e2438ae9130627940f085e50a5e1d6c2fd92df0b8e11ec50b8db782ea0f44ba58ca10de1285e2fd848715d21794297898313ca07842e3847b08fa29ac1ed839d233a163c3ad96d91a260d0c50b87350a8e18dc58f8aeb2c4a589c48880d905660ab424d81f9277615ec33b90f321ea1bfc87c4b1f8a325c9a50bc5e50a5e171c53590a32576489c2508aeb0566589a4f2c5e5233a163c297875b0e8a428c95d8a170312066458f89e50ba247c24f2c15102a6163c29785fb1a260d0c57589e52c4a589c9dd930103ee52bc2bd806504b92c7e29785fb02ea0f44b599543260208649304a178eb617ec58f8a170fbf17442c3927b11c623948f792c7255e1f7a50bc75b1a260d0c57596252c4e03643ba868913ca4b0c2e3922714d65e524f2c06d142e41d44f24b1f8bf605d41e89543038e03fc90e4aeb89e616246db88811bf52ba6036916495cb4874aa1488180da0d0c83a4305860a5a6a209d1ff0da90c160cd84870bf601b41ed875b079e1e3c95f97b9163e01fc4408c8b0a5e163c2f28305234a34ec37886270cde19e433b857b277600e42098045256a11a439197051e6a2ba45758ae315ca173c95e956e99171f045ab4881879e2c7c243806d249222042c791649103322c1e78b1f00fe066c3c797b90eb64afc2fd888102ea4b2c17094b50bca542465089209917322c69dc0d901ee11f4139919e99174a8c1e78b1f00fe066c3c797b90eb64afc2fd932d0a5e179464591a50b0e1bc433786770af64eec01c841308d234ea996c48722c94a8e3c7819b090e17ec2c491650a5e17942e3847d19171d6c2fd852f257e0f3c58f819b0bca469437886770af605cc0b0866f0c4e1e3ca8c807f2f724eec01c804526025c1411892a3122e0d0c1a48c8aa5472bd4b129312963f03fc58f92a8a4930f6c243806d060a45963e08d50860b1d6c95f878f033617ec29785e50b8e4694a4186f1238a599c33783a3060a3dd62c787749c1b1f047064e3b87fe38ea790c56727b938ee23784b69aef4fdc1894d1f85aa4a7c19795fb0f6609d447b8e3a843f09d41398637004e1da410f4c8da4c20cda598d35d15f52bd66468c95068e357a4e0c3af1a25261e1d783ab1aed25360618aa292931ab415840b7836e009a036c0b70fae01b23bfd5df25fd1df6a4a8d068a7f0f6c1d78e41185514f69578d2688ef1d5c8b2406d80da1df2191c34907d101b623b80b70a7e0c8c0368b0d05e61e5c2eb8acf129225340c59643252614f4924447796120c8e29f832308ee459ca5288e323de57c223bc06d0a7e0c8c23b8af4864702dc29f879700da1dfc19183910e7e3a1c2eb8537036e27048b394a511c625ec61591a10ebe261c16a942518660c4c20080451862055c2ca92470a6a05c44e1d261066927062eb977b18711dfe6ac94a5187914fe29f877d8a6e056229fc77d0efe14fc50f447788ee1dfe2eb8b0922ce238c8f795a48a7f01b405b877d0efe3c8423b916711c647bc9a68d070e7e) (ReplayFast.packedGroup 6 0x29ca4d1ce9f102d2246bcd971f14491f7e9429694898f0c142638b59296a1f7c6cf44c794f60c140ac82c52e92268a182c7d3161a0c144f289a730a2066c3e985fb098e28746b982c506920fa4bf1888500e647bc6fe81a3138202fc70344c783361f4c2fd84c71122285c1a489d10bba0b148f2848d07d232dc6cb88851f02491a4e8c5dd058a1234bf180731bed22462fd87d30336131c2ef98510b262824297919d11224674297819b0bf60b148f283e92fc622140398e9f1b22282c658872302ea0f2c27b85549123066c2fd83491ac227443af81750cc30f2c27b8890898f198450b8a0d2fca0d0c2ee82c507d24794988848d2fc6220c442854d196e01a445c91ef0c321a440d195cd0226131a50bc5dd091a35aa506c5dd262212342c48df68cc361443308a09adb22702330c3430cc21c8c74f88852c8119868ce85df30a214bc2c98e0f2db200640a181470e7215ec27b84330cc20d0c2ee82c507d24c4444288870b1247bc9398e9f258e35a45048a0d11ea4c543cf872b0e4e05fc0c794c493cb4a144d3985103361f4c2fd89e50fa62c324f2c7450bbe14bc2c989e51b4e276c2ee91e5091a32646cb8a15a33a1ce43ba97150d1244644c249e59ab60d0c50a85dd091a5904442888723de579496381a313ca33ba50ac74525760d0cb209311110a221c2c491ef2bca4b1c0d18ceb13cb05fc1c781212b8127062c9851708124aec39a876f2e4a26124d3c7d31501217e1a4885e8eff066c2fd877e93474a14688498b93ba2d7a4c3c2c52c511dfe3af877e930b14bc8ce85e5128346acbcc484f8bb62a242468da28e731d7496291ab27911b9e27389e529cd1a5e0b38a1e8c3316949c244f7a5be1e4c8d592c52dbd123605f8fff2cd1059e0e58166830b1d149bd878d2485059e0c2806d091a059c584861909ee2bf230cc3ab0ba21e04be992ae89ef2704410819b0bf6213c1e58af9305e2bea0b3c06d030a059c246858f09ee174493d88e323de27042f3873d12824abc30c81750dce542cbd383a525620d2467b4619a4f6238c8f785d1255e0d7468344f7891a270434b861909ee217a34bc58f12821a5c373d5750e7a179c2c7852f0bf61d7c0ba8739248652dcadc864f08ae4d2431b869326f64cf423d830327f20cd40cc8c928d2f261c42f83431a2513de1a48d0082cf01b40c284f7033612342fd835d130a059c42783a507964ac41a48cf482cf261493d88e323de2384943848d0bf6059c0ba83cb25fe03fc34b8d033002156c98a8d4f0f751a5e3af858f0a5e49ec47192731eda1c8c64685558ebe163c29792471121059e4c2835d1a2a0d7493d88e5258e238c93991ef11c24a1c3bc94391eda19044c59801069223d439381610ab6059c0b18555034605fc0c787bb074a00ac34b93dd134e268c9cc80ff0dce343a4c5c35d19e9261624689c1104326141c8882089ef01b40c284f7033612342fd898b07962704427c58f0a5e1e242f3873d0b8e542cac5838722f20e4c42749c18f6e5a6a4c5d6cd1abe0d244e0885fad621c3a27bc4f7030920863a2819b0a5e17ec3c48a170bce55d4913918a89ef4a14b668d12891b2c1c2468d5124f613dc476888d10320f8c1a48cfe89ef354493d88ed111a238c93991ef0f82123427b8d1110320f8c1a68d212ace536c66881b71aa6320c1cc882090330eac690471386921c3e93c881907c513de246870f0e261f042e88b2f142a217c27b84e70682262a389cb570e1f0ebc1a19291091a5e4c6e2448d960e1c3c246932d1432350a387cb07091a0d0c1d792b10e251236246870f262e3442387d6cd160d12369968d43091a1c3c5838a199a224bfc07380ff2bc649ec47088b919fe352cc00855927411c3e24683150e1e28649cf8d6e94335c7c589470f875e0d0cbcd92b11c1512369428d110fbe2d641d7932d1a86176c3db87790e1e56bcbe9892f126a49cc959879f091a18124c5cb5315ce4b245a347dfaf36354a389d82f1ad91c3e9428d9d16ad06160e581848a7b14bcb519200860b1f4c6aa4185860a01b40c2870f0f2e262c6ac8d550e2614f458647138e7a179c2c78a172a1628643ef87131649285e3c4819b07224a6450b4a198ebe4d8250bc5fb0bce066c2979575008e1cf42c792b9287651d48ff96a3258a18dc343877493cb50bc3024713a4f6161c47292c71a0a525c68b470fad3606163e78305229e06143878713142e49ec47191ef0b0e2c044ee8d248e272c0c6a3949d1a391c3e6a28d571a46064460e94da830b0614182914f07b62794389870f16122c0c50bc4fd0c0a238c8f7927316161aec7ee47138f1e066c1e797b90eb64afc2c7852f0bf605d497f91c9194215ec07b80ff025e1bc48da920925961a8415882e1240e07e493095428e1f1c3c389927b11c647bc2c38b01201249ec47292c7302e340a389cd0d24f62394963981719f51c3e3ad92bf0dbe163c6a28a172c4a2bd41f48885111247bc93989070e1e1a043ba87232b8e355a387c7130e1e123624681a2942f453c6a2878f079e066ca8c875b257e1b7cbdc8a172bb61cd43a0876f04ca0224689834315d2442450c96d295d31aec1a18e0d191645dcabd4a179aae344c6a286bb07b61d6c574878f079e066ca8c92bf0dbe5ee48a783431c1a4f748bb8d8b02e6189c3168633251a57bc3789093142e)))) (q (q (ReplayFast.packedGroup 6 0x413c182817704320cd20bfc17f03490bfe8d591790c6d05fe3e983e1105e1c8c3b78e9f110a205c61e88ef159e30a4491952f0692219460282ff02fe07ac670482f87c2177c2c98e0f2a16051cbd38c3d10be30a2412c5df1c1e542c7cd43e192f60f6c0e888250b26177c3a2924302a6566c2ee98510ebe14bc2fa85fd187a1de44178c2d159e0f840c293951866115c225982723024ed461a43e1890e102461883e110ea30121f0c74524861774b1f868919a60f84bd2886da5ee2baa417c3ab2c51120e3f08482904b1d142fe8c3d104a0af466996552c7e30b2412c3ab11011f0e0b08180860b1f844c241a58fae30ea0b5c3df00da059c3e1816b0fae1f4c4dd818b034a0c14412872324b2256c6cb482587b6566c1ff882503a10c160d2818b30a217d4182872324b235844ea89db0692251c0b28e51260a2a346bd85891b220fe6b3089c0860b06942ee818b2576069c4958d6113aa22dc6c841a5a6ba0c144ea416b80da0f7c0b387d70fa61f0c1fc896f034a05ac6d389a5164505ae2ee891502d62c5a0d2c74502a6566c0c591731e7a20b4417810d23de4b1c44193092d925d4c45884352576255cb818e9d0b322ccc6de81a5017e21b24abd173105e4b1c79e816d12ae2862458ca1b1d3a2cccbd98db887f31d14acd83ff0fae0f6c3e9860d03a20fe44c688251b4e2c8c6ca85db2ef520960c585dd034e20948f78829125622c44428929164a365ca9786bb1932595c27484f9141926361fc874525762634b438da71646363c1d8858928e25074417810d069a4b1c4418c9703025b24034975301b207dcb0e8140931b062c2ee81a71256345a1fcc1110e8a054cacd818b0bbe164c1d691731e7a20b4417810d23de4b1c44193092d925d4c1fc89572e0616640d280b5131a10d4585886da2e620b48f7818b075a5c0c2cc81a508ee20bc963834325e221b40bf804f2d5600ac66c49579982286ca00808929a10fe61d69173105e4b1c79e874503164aec50d970308ee1ddc3728a1d12ae0fe45aa4a1da2e620bc9638f3d295a162469e4a1b96be5ecc6fe492b87624d64495498d871e2634a094a19955a3e6470349a78112495a3e1c16707be1f4c61e87c3185521d61a680772fc51f0eb668ace80db0f7c3eb806d07be28640b38c370bfa1f4cb968d5314361f0c43a8b2f16b65d84534487583164d3c4169273134e21d48be49a7aec237223e1ca1b134e1f0a50dc92b24d605945ad49a785820af46aa8c8319a65a0492c47c38bba1f0c495891516b51f0e2ee818b0f86269c5ad47c394124d3c6b8882d0ef21f0c8be4a1987be059c0368c370fa65cac0c58a191b3e36842ee89a71255286679e8d52942f441481282f921a5285622b896490bf0e9442f8ace941b36449648d9a87c31d1482783e0928f0d244a388f48d671accb9e85af26ed282e03f85f7309528260b28349123d274649392b313a1275658a97af1649274693d8ace892f1b04061969d299e169424b49bb9a2a5ebc68149adad4e48fa1fcc52f0bca143c23c90a325be53d41fc87e0934f4d640d349878b0a2b5a4adcc1d2b8d22de1a485892981219e2c788198bca1a5ea848551aa16051cbd344c7aeda48fa1f0c97b130a30ca1efc167197506ce9f081b323de1544a7043a98bba05ac1d489d51d850c161a191ec82cf1a5c3eb816684b30ebc1f0416780da059c34b8305098e09643e983df2cfe1f7cc288b0b21be349440c885f1a0520663af81752372177c29785930bf61d14acd92432b72054c0a8878d089652dc4d69829030a1a4c16486df066a086490e802702025e5a3efc7d31ab50f7e53f8b0b134a37345af8da703220b141a18169074e0f7c4418885110e219c8f792c713764be49708d731c0e286c6fe42598d2e131c03681670fa60c1445b87df12b6206445b8afd07b609641ce8cf706925f94ae042598ebe05d48dc85df0a5e164c2fd87452b36490c340878d089652dc34982c502ea17ec68d80730b1209624adc7d312b617742c99761110a2c34a9796af1911256e3e98d268fbf1f7c40c82c52e92341a3efc7df12b6594c59297ff2c09256e9af91ef110a5df468b47df8fbe2cd245bc7d3150229d41d59761110a0f94440d35926bd20661d5898686470b1419147df8bba35ec3ef8343058a1c8c1f4895b11091f7e6bd83431ede36fca4292bb1b75131e0368d5300da059c53d8697060a131c3e988191aaa1f7c36f88b7058a350c6909797250226b40e182c925f920668b58a7b1aaa1f7e3bc82c510324bba263c06d02ce1a5c18284c72cc63442263c06d0fa637245ad88811b410c1626383050fbe2744c2885df0a5e164c2fd89a7134a2c2a4f2d851141127469428b0b2cfe1d14acd8a7f13a234541d7834307c20f9c2d3888523de4be46a349d1881234541d7982d1a792696b668d1491235dd48bb47df860a131cc2885df0a5e164c2fd8891134a269c3ef82c513a1269618284c7112261442ef852f0b2617ec4d289a78ebe05d41e596b3134d2696182979b098e22443ef9851033617ec45b8cf51a1a26941a489c1290a342a448d2851122594c4e8d74915f522463a292850fbe61442ef852f0336164c2fd979b116e479468689a5142a31da3efc7df11221d7c0ba83cb2d6661442ef852f0b2617ec4d3c77f2f4e542c3a091ab11ee0cda448c7df1122) (q (ReplayFast.packedGroup 6 0x3904c0949c987da43ba4ddc18b13464f8c40f931493470ee4b8148eb80da34b2457c0a3034121a62468daa909f249c41381a6906b246468c4825835e04440e8416b88fa05ac41a8026817702ec3ec8b1301751fa654f807119591e763728d2c82d710449f640bb81761f6c0b58d008e5746ac4dd416b81761f6c6ab8ae701761f6c0b58c388a9b02d4aa0416b99a605ac2a6462b801a07e48f5454d839229f20b5cd590ef261343e8816b0c560f1c1f7875f02ea0cdc29785fb0b1e15ec03283332c42610c2a6834b0e56274c92596190296009ca8595570c5a07e42f286d32b091cae2ee8c9f128612343918cb30cc31794a85454d82961532315cd5902d621a4691416b82221de4c2687d10b1e14bc1c583c302d605d43af984325fe1d8c19b833305c218ac8d9879c8c5717ec930805f2d52066c90e8101004e07e49db803f10be5d7415a454da13a05549db803f1e9e047c7da416b87160f0c0cd96a902221de4c2687d10b1e14bc2fd854d067e167c4eb884f1b2646742f2873902d6363447586910812274c9c392171122009a0b5c9d702d6366496f84f72e2a058439189a3259d1536b54819b022217ec6b1941904ea153431593fd276e00940b7814b11224bccac591b3081e1d7496b462ba13a3d3c612811f05363ed22a6c111299615347a7459f86960cfc64a454d80e23212222c445259d02ee57380bb15d1135627684d4817729a405d8af489ab16243ab859e817702ec0ac416b884205aa05dc0bb01cb01b469940bb951202ec07284d180da18aa072c1750ebe46e42ee98510bbe14bc2c985f500da3324088854d091a0394207964b2366376c2688dab03225d7c4a18d5d24061c8c65383a50aa9134603689ef03364bfc8d584d481cb1774246811102ea1d7c8dc841f00da4ff46e780730a0e05ac6ed80e5073a5ae2072c17525fe0f2c26880e52f4d15360ba98510a5e164c2fa919d0a9a592c28b92bb0e6a5b6452d863708f65f022a6c06d1a5204440ba875f2372107c29785930bea01b403985070cc20e742a6816b0a1a36b490e89430e4620920b5c5070dca1cac2ad92cf102a205c45c91ef02d61312395c77925ca1eec2d29385125d19863af817530a20f2cb598660817701b405d862b839629da30cc4e9115d16862fa806d03962a1c99a8a8f0336279454b85890b41167e37284210b3d16863bc85dd0bbe01b4a4b8815102e4a1c939953913fa1e7c05a89c9153502ee2ee806d0176123469540bb9512164c03680bb073a16844ae8517257610246ba876f08c60cfcae0842709ea36b22d0c06d0b4235f499a8da88b43044403985070c1a15369fe8f5c81774674c2885df0a5e17d40cd89e5017651ec3c8854d2db226122a6c59308f214340cd85f50c5610b427b81bf09b502ee3bc806d017635f46e8875713fa1b9427a892f1262186496392e50a9a525a05dc7790be201b42c48b531b0227cc4fb81690eae525c9df8815102e16840c6818f250e233474f95390f76199c21187270e5602ec3f44b538a0e01cc08886e50c1a1bcc9fe8f72968f14349d44b2f8b064d52330d19d0ebe05d42ef852f0b2617d40cd8660964b205c96747638ec60b8c9b04b15904624c4bf84b138fae2ba2583c06d1b66359c99a8d8695eb01b467c4ae795ce2c22574c06d1a612b9e3ed8a24951301b469a4a6980da30ba512c06d15fd246e3b4891a943f0af49894a1da30246ca50dd1850565069623c850f29ea069250cc2d5276128360fd82b494133d040898fd4929b02f44a649ed81c21794a8149db8ef25e924eac6e527cd27368fa81752722099a4e5c5d70bb6350a138d23b04e1272635a936a937751641c147438e86555a4d2c3ef2ac1263606c902a92f704bca31495b8f1e599a4abc29f27a5251e183911e925700b474c49238f224462399c7590e6522de09690569163175ca1248a18fa22f6a440c3cb239121d630d94cc90cb0f34bc6485faee65c12360c5d92b910e261c490fa8cf70f0433d430f861e4aea0bfc6c102fd20d63b4941a905f1e44b4747df804e0404484478d8bbe162c2fa852f2a16383c8278411033a05c43c6479d93a6224475281088f1b0bfc3b489ca8907067c23e92d687bf4e2c49e43a98e9a1042182c3790b8d03ae0759338834b22fc0a0417f8bba030cb1d81aa82d7169447a4167ac5a571a036c16707be01b40b5817f03160ea40d287450e7a0c141d88b0b1412340a182c73d0fbd06961d4806d07be61440b3816b0ebe177c29785930bea0f6c3e981a51c1e542cb6c8019028e5e9c1eb89c3209e566c023875f0b2617d41828774834b1f4c0bf87d71ab6120c3eb8d5b034a164c92186812b360ffc92383b123062c2c69e8d2529ba16243c095d12b2220d42ab88a1126e110c38187be834b1f5cc2881a5090759f48c141a58b26490c3eb959b008e17d44e481a48753059c1ef806d02d605fc2fa83a90e461d1439a87d324b217740c581a7105224a43ce95c70eee2c340c58d491a0a0d24a6089470b122a046db8d3e860b1a2418294008753177403683df30a2059c0b5817f03160c542ef85930bea566c3e98047034e207c495810d0752273469383e11c1e542c0a397a7074a4d3c58643e1a09e1d7c29792430f1a06941f08693235618dc22b8177090646021f0d4b70cea05844f69380834b5004344875f05aa) (ReplayFast.packedGroup 6 0x15a49d34ea580da2e724a8c5010d7e254274ed47b021d16a62ee818b034e208c41488c51252537c2d44e99904620a446285a89d1f1de49324e8580da2d8a740c06d174d394608e81231e2139260908f789c773184ae88db29c1f01b45d24e0d87622d8a705c06d1569381e0368b789c0701b45cd4df988823a144954df7835e07526f9c4c30a3d35866b08df294271a8492e49719426147a1fec3fd12e137d609697789be744a47ae843f2241377e9a4872122e130866f98c2099bb37d46ef8df693f70a1c7e043fd80da27ea1fdc3fb07fa33726facdf51ef537de7ea8117215d37163538dc511b937d67d1811d1f81306e00b8c1a83eb116c01e869303ea55dc43a4ddf824604547f04dc99cce3ac41488e349b8b1e2413d4dbd846a08e487a4d6b84ae19441e4c3c91db535460318c2499c33384858909d04a63d0265eccbd1aa23d021e4c675079201946b54db78cf25d6a6d6c00d301933ae141827c941333ac5044da79fca0a247e94da3827253a26d0c0a5053629ba6a8cd51215d134e33784d29b3f29dc6cec06d1469366e02b91a281bb0a0c06e4d9980b634826c9c5b33045363e0278cec9acf520c379899b278e359a6c6c58f0b2a47826c5c5b1244536162d894089ae316cca254d6f9a6235b60368ba29ad7018c8b44d698ca2486a355c66f0de61bbc4b986ab27aa486a6b3c67709b535866b0912308823d6a6b0c43908763d7a6afcd5f20723cb412990229abf357c12382491ebd357ea0a90f48447088c110861b001a08226aec2210446005c9104d558a5e3a3a6a9c6ad284528265048fa29aa3046c7ea4d4f8d5a46d4aee82809a9719bc4cd4d47802e003c0474d3fa3c63a048f04d218bf65fda688d3bb038d32f665e8f5d023a3c7a680c25f0cf2575267fc03b24f903368c083348197032c00180cc99db00ac03d4ceb99d63c5408a8f1e99d7046408f8f7a99c333847af824d21e93386128824f1e9d33461499130998310d420c4cbf886a10ec9149124997b049408c8fe0820b04440824cbb8cde461a65bc29b1c4932c60168e4b1255327e22991e29933001403d40c7812e045c0634a4984aa292264bc66f04b64d5a063c439091618f406340c5812e044c0624c958cea4d5a269c4d32369324eb128d30991b00dcafc43af991a56cc5e983af177532365e48be1076a2ef2645cb99172e0e9c5ca4c83973231465cb83ab174d312e5cc82c5146930de7248ba6986b1abcaad4c219bea37e427c8dfe96af2d5c6ac4c1d98963142609c6a714d6496c140414f829e171a5edd6c117312e3ea6d8c21254d2d4e2ec971296270edc1d88db2960f2c1cba986bf17e12c1e35e8b8e95cf29ac9154a8995124c0c7014a898d7a1aec67649f38c3e18b436a49e58d5e1e52469c06d0bb617746ef44c588e2131245dd59b08120ffc6eb850708890c7e1ff8069068a0c7c656889d24ae10dc6ec44c589d21312409c06d1a8643c46c1444580e6162445292c7088916a629488b11c7616a23c6c5290bba207c411882911322314494846f116251ac3cf406b8eae05a42f888c111964a1c46687f113fa1eec3338181259e1b84469806b102516860b496ff03024b3c6568069276637622cfd339076a41ca262c5f1115622ec49797a9098913460aa974d2c050f7e03680bb0fae1f6469840bb81762b9c57483df1a02134457480bb15ce0f7c60989d30b1e134457480bb05060fb42cf86d9258216847c489a10c3e1d04169938b008a56f43af92b522b24bca2cfc78d09a207241f68ae72db2358c05d8ae907be0a0c4c1919d2e36168409c88bf028e052cbd38ca320261dbc1338bdb0b3e51923c6c15915ce02ec57483df0506274c9f785a10e82467436c894d1b4a3e247e4804505ee05540a58fae8b430a0cb8d8f892e325322268cae701762ba43ee83df8fb601b467c81590fb60a0c03683df13de1b6496096d71f890f7e2d084d103a2614414185df0bea01b48ce851b0f1a0f7c4f28d3287bf162c14183df0bbe542c65149e58e4627948c488ee8f1b01b45018df118c6177435e818b302623d41d2882912525ba43cd8db50e461e32268ca890396274c141806d27de134454e82bf017a3e8a268c779229213424f2c52f0e46151c5a98b13097516860ac87db1512279460e8b070ef245242d081cb13e52796544806d185e062c4f288f50ef2551260ec1cb03360a0c1ef85df0a5e17d44f9919d0826274c9f78f8898271f445978d5697b732f46098cbf03162d4a5adc54523fd2d662ee87790316069c41489292dcd2ba61f78ae896af1b946a64b53afaa23d2574c0bb15d20a0c3eb83a2969f18449304b138312104a54dc6bd0d7e2d3a54bcf8d05f23ec24f9c28300da27ca534c14b287d27deac88a8e93e703844eb86d91f8a27be35e86bf1bbd275e03680bd01862a622a8c5e50a5e17dc287847929ea3a043f084128177154405d89bb8fb6340205dc0bb264e154240ccf37278902ee05d8ae70aa226ec3ed818b0bba1de4597981311ea1f44414892911de1e7c391858f074a582c35d88191a8926ee2a887db1ab1154605d8ae7151226ec574806d19f215444eb87d701c9275e0368b2f1a5d154603687d71a66177c2c9818b302623d41d28829125223bc39185511c1d26ee05d8ae700da2a244eb89bb1b09275e4eb89e580da26ec3eb8d8693af))) (q (ReplayFast.packedGroup 6 0x1624b4f48db82ca17cc2d4930b25564c520b5c51b0bba05ac1c78cc913b62474493810d104e2ebc0c593c50352039c05a814082d7243c78588db0ef217c40e5851b0bba17843cb839f01b224cc2d48bb10d6a12f46c5846f08fa25d44fb87451232054c0a893e913c246040b549f7ab62374a4bac18b0ef217c42ee8ed7113251ca499cc5918ba1b9427693ea921f3c2c28d8479121e0e3c16a8cc913b624740868baf278a537407383a525fa136a487c4792c5e072c28d85dd0bc21e5c1cf80d92cf6050435a80f917622604980878c91b71de42f881cb0a361784187886b071e33244ed891d124e4a1c40d8753117a16a469748bd98ba317c372930b0ab64fd23a9c479231a04bc3a9486b8ef217c428d85e10f2e0e7c06c87530f1a16a46d78de30fd325d4a0f478d8ef217c462481b918bd1d4e2f0967b084e4a047c195cc859f0b3c32047319c56310a320c17b15fd0b3e0e887d314f6027c3cb817b0c1a0b3c1cf8a77250a332415f80bd1eda167c6c48dd902d20c3c3a98dec8b3f1de48a442cf8c1a1f4c53d809f02f60e3c3c682cf153e2a3c0758a86859f0e3c30687d302f60b3c6da8d8902d2167c6f689f7061e37622cfd50f26150b3e0bd87d3071e58ac30682cf13ee36a4192c0eb1af90b3e1c782830bba1784179830f0fd236bc6c181910eae05a499c859f076a24bc4988933059e47bc43c927310d622f40d4835911de5c4c19280b50c821cc435a86b726d612f44878de308de477c37284f511b613223f4c5f10a52160c49d81b90e4a1ca44ef89e31aea01ac3ab816911624c2c1ff881527ae39f23c6c38f2c5617743af878d1b6a2a7c0c889f71bb20c3c6f6893b26a61c8c92287e88f1b367c4fb878d1a5106e60c885dd03711e362f8875f071e0c3c69785dd0bc224ec391924517d606440dcd35f03720aac3c64beb99362a6616180711e7d29ee0bd8b9893ef141c0398f528ea754ec98541b99d32069a04fca9902f61f6c3e98beb16722fac5cc8b4303161de45a9891d021a21dc94389f7013e5a74664409f82220bcc141838f164e001e969877903160edc81f917b27721efc1ac855b0ea606e404f9251000e39524fbcb53123a177453d838f091a27da5f5cbeb1a55312e6f089191b552fae2ec86bb1732062c5d8838f1992030cb4e817f28821de46f64bb1831658ac427879e953305ec3ed8a99175f072c6174b8d98b62d4c5b8c927104e4d7a54cc7db02f628cc4744a7b8f2e332436c80e10d7a275c7dc4a3f81d635fa51cca9f15322a3c8788a86946734ac2ee848d1b3d23a63ed8b98911301b415e8b8a90670eb40b6883283270c0c199417b923e1f4c0bd8193111201b43e98ba690671af415e96c911d220ca444c88900da28cc55a4a378dca2b0a519c1cb0f712226444877912a128be3bc806d24ee2d9c5dd8f6f178125460368ab524ee2e52444c1cb101e0e3c29dc06d17162ad429d8b63057a1af41d881652e26166c419480f80da0f6c1eb8b97156a2d8c9b28195059245f497e86df0dca4a045cf41938fa6064c740477f833601b44bc89770bc2164c2fa817525fe2b2c073834907d2221444491a1101e07cc5fe852f233a270427b8beb27262fe20c9cf73123e064c0bd889f00da2ad42c987790bc20da61ed8797073a0f2c0ba806d172661345d0852f2f4e0da43bf41938fa6064c74048e98b3623a2492c06d057a0b145194193923e1f4c0bd8f7303264a1444fc06d07b6312c03697491729064e03683db19062ad403683db18961de451a967925de222436f86e5101e2e7ca9397971e722e6a0bdc7d3123e01b40bd81930396227c5d34167a4e6059c6a1489f80da2ad43dcc06d16c652045c9419383963a047528e0b16a6064c1c7853b925222340368b63264a2e2a0c9c06d16c62e3c5cb417b9c160f6c0e887d31d0205ec3e9891f0f2e01b43bc81930a760e3c36c80e1113e28cc51f8a390f72591a44fc06d058a5d245df8b8d0c1a254229dc06d07b60ebc29d8a3b147e28e4a6d87b9a4e62d9229dc06d058a59e4ba488851e7a2efa0c9c06d146a4a140368b9d058a01b45a98929111a31441f2417d82ea1d7c2c985f50a5e06143a28303248a270a0bdce0b123e1f4c0368ea50d7605ec6a18927124a24a44648907111a183429d964102fa0d240c98bb88a7729ec51b417d80da0b1428096410e2a3d1c1a4868100e62eccae68bae82f7247c3e983db0f2e0e7429d8ea50336164c03685f50bbe14f47ad8885120a2d9451781750ebe18346aa841f02f62ee41918a4682f701b451a8b53124e17c435d82c50a025904b3c8eb51e8e3c0c0be817b0f72227a5b2c92f110a01b41a195af2c82291a517c06d14720c8c5d4453b80da3e045d886bb1a86249c49289291192241c4468f7b16ee2d945178b7103260b14280872d16de1c5429d86812b9a2daa6a1c06d16a6571c5dc872d17f92ec60368bf316da2ec46a183b11d1d3e060368ea516c63d6c4428f7b80da0f6c7bd8c4b07c93dee03696ba9eb701b4939816716a6140452341678d7649cc0b38f5a9ee70f6c0e84ec38bea11e49b589cf0d423b0c8ff4f6f832a1b948be4f6d8a0e01cc7a34f5b915a49ccb2b4a7b83e629ea5a9c6bb16a53cf635d927316a53ce607380732c653a3e2ea8e8e9e6f01b4628491f8fae383a387c3b102ca247c2d3870e9d87) (q (ReplayFast.packedGroup 6 0x1f6c0358069153e36d46c4819102d20c7c0d38dec864b160c0c040eb8be217843ed879701d606e45438d83034f1d1419241959892310c0758c6282ff01b45cb40078fa6001c0bf81a707c2069c003817f00da06545d343e18fae01b45db8c0306921c3a0cac1af0f7105fe003806d0fb601ac0bf81a707f206541f0816500da01a45ed85a10ef216a45e686bb0bb22d4cb11891d124e24a41a692872ffa229c4468b7d0f7a0f94044854f0aae1c0c3808447179516a60368b8f173916860368bd3171e2fca1fcc91f000d0656003806d032a0f861c78ba7035e14ea0cac00700da2e9c003806b026606bc407877924ee01b40d78a2f17765e5c0ca86df22f9069e705800682ff06bc53d40078fae16843ed8b99000e1f4c3ed838f199201ac034882514ee069c699818b07c22d0c6f0816502fe0c7c6f643e193de062c1f041a78fb6069c699431f8b066084bd641a78fb6164c28d85e11e16062c1c781af00d601a42fa85dd034e2d0c501893302ca0c7c6f683f91bb206d62c48cf2834f17740c588351991001e3ed8b990fb620943e987db073a01ac03480071be22d0c6da85dd02ca204ca6d8bb1189637b41878dd90b122c4a003c7db034e0e7c141839d05e616a40da8b4116722c9c5a9891d021a21dc9438006836b234c0d781b51896204c5a945a98fb60e7c1ce81af00d601a406c85a9168236cc0b28e3b2b22153c40a81808b53164c28d85e11e1617cc3ed806b0bea17743a9962b26ba204c2d488ef0f3e1c8c35a84bd097616ec23d847d0ea20ea448c89e11aea4c0496291a88ea3360cab89242834f069c54e8919153d059e28081668d832d4c5ce464180da2e4a2d0c7db173215462fe87d307bd125e0368ba088231f6c3e98e811a6906ae03685dd10d1069e547806d147505ee62c806d16d501ae0bd87db17321f5c035409f917e12ea035c7d300d6072c304860b0c1a16843ed809f02f617f41ef8641071e33240d38d3302f627bc46981ab18c6316c3bc83e10186125c72b83ff09f213a462c963918b906ae0bd89ef03160f846f080c302fe06ac6f686c10b063a6c48084e91bb20ffcb1c8de887c3234c4279712834f34cc2fe83df071e332478585f50bba0f844c08c6313b61de448e8927250e209c45388c9034e317c297874507f210440a98aeb18b21ce40d18775124602d44a085510d1231744ec8c0a834f17d445881a703460ffc0c480b51d8612e425d8c5d0b7627dc372875087c317742fe83df071e332478585f503162d64501831f1bda1d140a9959b122a069c40f810d07c25ca218fca0302ca062c2f985290b06603c0d383a5104647bc96388c5030222c41ff831f1b121d7c16a92830f6605c40bb88bf097212ec2e189f6906b213c4ed46418fb601ac0e5817b0c81204e0c5884e8c8334cc61788351a6906d648789148363318c6308b8d189103860c581b503620e94a48406b91b61f6c6cf85fd0fa60f7c3eb87db02f601ac1c78cc9017a190407086d913de3c643068fcb024a3ea2320c5e10b4205ec3ed85fd0fa60f7c035838f199229ec0cd92850fae027c2fa82bf0c8228044ff8d87068a32ac3068f6d1bae1a44be284670aea15a4214840b248a1cdc4a0464182f61f6c2fe87d307be01ac1c78cc9057e168453d9285013e167c6c48345195a18347b68dd90d225f1418785751bda4914391893a8b4305ec222c7db15fd01ae3ed817b1a321f6c3e9817b1a6a1f6c3eb817b00d634ca219d48f116101ae3ed8a7b0fae0e7c035864102f628cc3c085f10bfa1f4c1ef817b0bc218340dc84330e8a34ba219c781032205d43af95b90b26610c2fa9243088a14bc181975f1aaa0c3c0a994b702a2064c19a887700ca009c21983a5037a070c24080d32c7a02ca222c7810bc217c40dc8d2e80d705ec57f85fd0fa60f7c3eb809f02f601ac3a2959b07fe18341928db31b6a35d42ee848d0eae36ac1878da900e6141c7a6844510250c960c889df2b360ffc2fe83df061e0c946f88dd926be141c2d0432590d6141c1928dd693bf234c0d3881f250e350c6f888bb891a3782435d59b07fe21ac6c388bb297921ae9af83250b431114411406b8fa61f5c04f817b0c1a18242d08db313be278c6da8d751b5e58ac49d8169068a1d5c29485830e4a1ca464d806b11620ffc92b8da900e6141c9678f4d258e204e18b8b148b4316844098df11b1237b4b158169068a06e45d88cad0bde01cc6f492751bb1204e4098deb01d6360a409c7810be206442eb81b910d6361a2d0c5a11bda204c6f545a191a606442c187a3034e1c8c40f8823250e4b1c46288b107fe16846a1d3391b0e38fc6bf45a18b4236225f5cb2726722c625d8c583162760849af4a7b8fb6074252eceb91c2e0484719479d8f3a34d250ec5bf249d1cc63988a5d1b11243e4878df093ef60ec9e6841292eb0edc617490f96263182398ce710e610fe62fa83f8813f027c46dc17b11d1027e04f85fd117b1f4c574486ba676069a40dd5dd143905ae59c830f166d027e04f816a859f1f6c3eb8d3282d71f5c3ed817b1a65027e3ed8a7b013e05ec3e982cf02d62bfa3a9c919164d05ae0e5851b0bba1784499816b0ea62ebc0c5935d121e35f23a9c51b0bc20c3c3a9886b071e33244ed891d124e4a1c40d88bd26ba236c6c149338bba318c0c588db1bda0c3c6ec890f834e) (ReplayFast.packedGroup 6 0x1d0e99b8742918f4f0499c486b810a3ff2419c3ab12e91d0eac18d788cd717440c8933723e22b6a295c00707de1f721f4cb91293a2bda1cfc5cf17a6339c35e8b3524f6279c471416b87de05ac00387dc8603173c33542d9a4f646544ed416b85b21dfc0b542d982d601b45d2816b07b60fa41cf878f06a60b643ad830105aa0f34b2488132bf65884435874300da14ac3a9c587156914ae36f806d2cb6239c48381b70a561bacb918b9e86030d4c036830100da2abc3a9883315710fa60b5806d05b22e941c7806d172e382c03685872cb6238408692a716c50b660b583db05b20e7c97683e900da2b2466a8bc50b0e05a41a18a1e87d30d4c03683e9156922ee7498ac087d301b4180c5872cb623b44468b9500da0d0c1f482bd0a550b660b583db000e07641c7816b00da2e5c0b5806d174a05ac45d81752a861d6c2fc82d902da01b455a8b7917425adca9742d9a81a0c040ba83d11236583ca0682d905ae58843ad806d036e273484990950d1e24445ce92c30d922524a0348bb917605aa45ed78f156922ee0368e0b2f1e2e52453c1e903ce256c4f0482583ce29b4484416b8faa05aa2e5c5cb0d7a5bac8b34395a4ce473a0b5c0071a6205ac41283951a3221ae1e6913c8f7301dc281868325a105b6297858f24c105ae0038d31072a1ee44358b4116322af456a8ae1031605b42e7875b201e2c9c1c78cc90d7a0ae4ad48b37113e2ce40b587c10afe459ca4493c311ce0e94073890728c2463c36f96f91675227e35e80c309fa500a435c7b910d62f7cbf4831e90d72e641ca949d10d520d6bb6965a8f731d6c1ca889f0f7220d45938b41157a2b841c792bf19921b7c15c854f1456229c59e88bb09fa22ac59c48bb993a554474648ab8a0613c445d8b36914f1d6c4534835872a20d42c387b90eb60e5445e838f257e332436f88c7177a2dfcb2d82b911ca239c9638907302a3a3451e850309fa13c45ea88ab17ad231e1ca886a917b213c5e447b98f722bfa45dd2d916751ee644f875b114e1ee2455d2d917b1229e3a28f74913f2bfc1ca8835104a1d6c1ca886b177a2dfc5e48345071e4afc66493830d7a0ae4852486ba4f6238c8f79273109e0e3c6648869a62a5e92427cd75261e326a412c82515fd20d66558d87261e2f7a412c9dd173120660db8910902b1d147c547b98f722e62409c73727d10e563ea8394901f26a43ba4395800e34c43ea8394901b06dc96143959a660e5457f47bd8eb64afc3b78d00872b0e5466485870b9e596c47191ef24e61af43cf85a712d22e623c6c58f26f2428a1cac39517320e54699838f072a34643c68aff0f73064493d88e323de5eb4697478d872a0e3c68c87450eb649141ca976d24f6596c2c28b368eff001c6b6475395660e3c55d452b97160e3c5cb43f787ee14ac246475180da2ffa398c5290baa22aa387c4f1173d16a62e791cf09e252a20afd3e102be1f422a7c5dd0a9d16862ec88ce8b3f001c5d1454faa6e238c8f7927329b114eeb00927a89ab01b4684449783162062246c77b0919124e46385a5092512360c88898888b4bfcb3843f999560d146c343e187c22adc19d8ab887c30d0c1a48ba8877f01b4163436997ee01b46f3431f98c201b45ba42cf92de1cc20d8c77909a906ae1d5982882fb062c0b2831e82f705a40bd416780b646da075d5b918220332046cdc11b8e1b941df406b80ae016c8dc400780d603ac00381cb1d0901ae0be87d30fae03ac036806b00d206c40468a45176e0d24545408d80d61f6c00380eb073a06c4046806d1d0a059c5238bb9058a0d243bf964103562fca0b3c6090b2603ac3bc8368811b383c0368f73113e25e44bb8a4717722f1c66d8b6517fa059c0468bf28357059c442417d8fae1f4c075800700d606c4167817d071e0f849428e0f30a201b444f8977178e02345b28f5b17e505f63ed81b101d601b4035806903a205f41d781ab113e383a0d5c06d148e2f1cb3c83432fc105f62ef85930bea06ac0be830f18350b3e0d880eb00da001c0358069059e0e3c49283e1250a0fe46018bfb178a160c98343f980da227c5238bfd17222f1c2c1834302d24d04ae543e180da2dd429d8b76859f03ac70780eb036201ac740817f1b3a125c2c183ab00d259e44418887250e4b1c9dc855b030106e634092428363382c07541958a3612ea075c0eb059d05ee2c19821034502362ef8593007214bc0cd85f5233a270439c8c1b1b320232075c8e90bfa22f400387db175e1f6c075838f1992001c0bd87d3250a293c2cf8c6282f703ac22287d30fb60e3c66485dd02f6275c0d188291252276c45d8a9e82f71f6c1c78cc903a2066c03580690bea05ec54f8a031b120afc05e8169140a452440685a70a0e0c7c6ec89c11bd905ee3ed838f1992167c6cf40eb81d6111400381950fa61e5c00387db03621f6c3cb875f073e1774003806b00d217840e5851b1892318c3c6819106060c3c0bd858914c6058467941958fa606520d8c1cb036106563ed81cb032903ae22280eb0fa61f6c51987db1a321f6c69a87db0f2e0e7c2f085932c5601ac2fa85f103a218340dc83e112ba34ba1f0cc1b1a5e06ae3af81752b72610c29791a9260103ae22287d301d5069e6bf8345194d03ae3cb81a70fb617740758a390356123451f40eb8fb61e5c1cf81a72c5618340758d18834f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ac2e88b4115c2153c35e82b9145656a48598b370db2146445590ae901706dc9804163a3de21e493981628a9b0644a1a877b0f3e15341ad400b8faa002a246c5dd09191fae0b58f548f8705acaa547b9800e570a3b8c0072b810fee1fd945a8e730feca82473382d64e5a1f0c06d07c11b9e0b58ae8818b00ac06246b38b2a2c7a300c6011b5919ee0b595808c73095467f412d825a3232319c16b25f516760b5929e8ab705ac713431382d60c4a1d0c16b07410e8e0b583a2873705ac1cd439d82d60e7227bc7850e6500d60b58034861705ac185448382d633c2212c16b0c71087e0f3821e871f0e3c68f43e58bee13da076c56b0e7103a607480ec87771874359401f803e120a1ccc75d19410d660409390869f05ac99e433182d6388a180c16b1aed0b962cd8e5685b31e4c8bc42d18b9a1b9a0c2c58f0309088e31982e48327001cae2412b841e3caa094c92312221dd2093c4251015040652d82b480171f64093810119aa002c0e48b0b24f6239496388a5072e0fb453f81290a120b0c3af8c8723ea49140fb81931a7904060058127020207240958cd724f62394963858715020b0ca4e8c891a4e4a1468b84f302d24eba095c1c90202002c093812b05a249ec47292c711c649cc4709287072e161c0d785d100da0bcc111835305b20b0c18084f300d20604147855b02d20d3c19883bb10e10c061618c770eae4fd437e971285b349ec47292c70b0e29cc0b4930f0e3a294a168d27b11ca4b1c4528397078e4a14a4e875f14ea14241618c7903ee491c8fa8d1b03274f6c03992cf0602099a095c1c90202002c093806d05b2299c1e1819b0fd6163c0b5839705b25aa493d88e5258e161c0db8a65198a0b0c0b48c73025607fcb8a93a282574b3c0c08ccb00d238e2080cb0d024e002c0e48aef032604ac3bc85d102d60fb40db8a2312962bf457d85092a6e0b0c3ab88e111c62b7c94388ad24e607dc27989fd27ea2c1436f86fd07ca1e6469c872300aa0404189930105a1064e1e38175250a5e9c164819282c71de40b5819102c50cae3a287d086031a04bb24163ae260d6435a82692635040e0ba867b25fd002e093800b19aa040c0e48b0b072e04a693d88e5258e161c2e88d151ab60cac0b4871d0251040e2fd83c702ea4a140e48b0b24f6239496388a5072e1d7c19b8d251ab629fc081924703ee47d469e93db00e6099cb468f3e8207271c93d88e5258e238c8d091ef11c2161c643816d00e21f4494d88b103025fb42ad81630b39002e0e481270206002c1cc927b11ca4b1c2c385d10602335c68b8a8102d25264644871da75e13ca180d27b11ca4b1c470928711c60e5c2c387790e3a14243b881690eae27f49fa86df06020604967806909e6332c3dc93b32fba3332279c3c303ee13ca3dccccf2a4e332a180c16b06011dc6662877100d201c40398c771a161a44a684771878649ec47292c70b0e4a6c07387c327b91c761e1927b11ca4b1c2c38a6514e605a49878a5303ee060403484f3984a587418a4399872e088e2c382d9044604a441a8d26825305a493d88e5258e161c2e8816b025239bca4c8c7903ee0c4caa5871d259e491468d42238b0e20d4683412994ea231c5394103824e07240058223078617445778a2315f62c3428495370eae1de447088e311da4a1c456881113fa1eec58286df07ca34e4073810302520e6403489f887cb11bc23c92e316050e6666f81291606549c63e43919c86088418ac17327b90c061e1831484472bf4095cafb06022c32005c5fb078e05d4942822305b2527493d88e5258e22941cb85870ebe0cdc2e88a750a12002c8fa92471a364f6c039818129a20a3c34094be801714244d5927b11da204447292c7114a238c8d0858702da31e43e88071116223e494d812b0c8a06043dc97ed02c6002a16cc587106a331a111c3c702ea5e9c164928515de064e2e8816b14462bf4586953703221dec47088e310ee47bc939835b286a1534b894127824e0afc0e48a8114460b6453f41278392088c0c983c307222c2c2c3927b11da204453f80bd0a12049c09580e700e64f742bc8397248a34f21cbc7230e8a23e43e84391872249ec47191ef24e621a21c8c54f1445088e111830f14fe60e4692430fa4f6238c939853b0a9e276c54a4223944660e42a78b32824f174405e8509024d064e0e4816b061e064c1e1831504450cae53f9499190d0c562fd8eb12bea390c79096168447088c93d88e324e634542a789db1519088e591854f144d064e0e4830f050605ac0c983ed134a57d488e8c811db6088c6af419383262a142a78d78861f0a0c2fd806d062a0f1c0ba8a670ebe5e9c19b816b05e63ac484e92610b2a1dc43b98091216e33847a0834f10e620e4a028947200d064e57d853b1a2905ae003819302d60e5c6b743038afe161c562419383261f3c0b5419382d60e5c1cc88db11123a1c0368391000e31441f28303061e064c0ea430f80da0cac1878abb06ba2eea195c06d15962f1c2c384f2861f1e044a8419382d60e5c0038175141607640b585e70a5e1d7caba858f0326205422b81848607222c95996b4832705ac2f4875f2b7214bc2c7830f060605440c987af066a233c19548db82d6236c1cb8b9891d314a445888cd086e060246dc16b072e0e4468c85d1032247c457f48cf88f2143cb3d94f5117d) (ReplayFast.packedGroup 6 0x23949638587292e34540db83c307165aa4005816d02b1077e0d3827d14fd069e03f801524f6239496388e323de161c13e800b061e069c1fc9497131e2cbca4d927f0e461f441e181df1422365c507816d19dd0fe60d3800b1a090fde1399262834f0c3c03f83c3002a49ec47292c711c647bc2c3827d0016069ca4b898f165e526c93f87230fa2077c0db89b9199a05b468641a787ee1de41e1819b002a49ec47188ad11c24a1c2c3800b0bf617440db899f0a12153c661838b02da33d48af875713fa31d49fa8cfd0dbe069c3a087350ede1dac395842d1aaa49bc9c393ba834f142413e800b0ba2077c67d80bf092905b61c5858f0a5e0f0c0cd85fb02ea1d7c19b876302da23dc0d343f780160562187c07f0786005493d88e324e647bc13e800b0ba20c3c541898f165e4c543cf87230fa2077c35d8aa4861f01fc00a830f165e1f44005827d0786263c39181df24f6238c9398b5314f10c3e13e800b14e1069e70a872a80ff005493d88e5258e161c03f949713ba0fe400581a71af637341e38175131e2cbc2d187230fa20fdc6df41a7802a277469283ed00fe005459787d1131e1c8c93d88e324e62d4c47292c70b0e525c4ee800b0b1e341c68e81750cc25e9a03fc015001601fc0d383c7061d01fe2c3807f1ac90c3e0058d03001600540d381752f4e0b2493d88e324e647bc470887704fa1744187914707de153467b43f9802a49ec47292c711c649cc2c3827d001629c44ee9497152a2a4c542898f165e2d4c1e381750e461f4454883f7af4e163c330435b8a5e3a4200ac7d50fb22c2c26a854b29e200543e841df8b1e17940ef80232a110056a9b88e324e6168c2a78b0d002a0f0c13e800b11de1c8c577838b2d522c0c0efc58f0a5e066c2f2919d130654240b783e5112100563ea8014835305b419b401595fa1f641fc84d50322002c2a5932103522c740ef895d098e00520efcb5f266a2c8a0d4c4d50a960fe41e381750ebe5e9c19b82c903224c842c7800b0ba260e4a9b81a911c62d7c5a892730bca380494e41a98f02083c2fd8d55083e06442c785d12a6e2384471887723de49cc1ad81a901362c2c0ef85d10bda0fdcb8988ef0d721adc51887230e4e21443ba88f30d021d54371866c8a9709f451143f989aa1f442bf933f166a26643ec8b3284fb09f42a592ff01fe04bc2d0819b00160fe40f0940707a205d43b396b30f9e4b2c44082e107321bc48da86a1238a47e4158454b87f21d9c1e8800b03c205d42d085d100da1f3c1ce854b24f627744718db323de49cc98a88f503463e743cf8189016a332435a88788a970fe43e783d102ea1e142d0800b00da2d04593877b137a2cf42c7854b01fe071c8bb97a70b6626222a5c5fb02ea0fe43b385a100da1e143e78b410ef626f459e858f0a5e064459d854b1672257457247bd827e118a3c2c00b15ea16863ea83f88a9716842a589c48b9713c42818b4489ab002c57c43f987f209f613e927b11ca4b1c2c381c9001601b467c94971a1113262f492a90ad24b7a1fcc1c904fa256493d88e1117201b41fc92ff01ce04dc07f86f30f3a23ac27894e513aa13247838de108de568a1fcc1c90b9609f603681c915fd069e67a8e6f19ed01fe41a8d72802b2c445a58b1b266a2ca2005c0150f9e213c00a886900164c5c93d88e5258e238c8d088e10b0e17b4410873f09aa4c3c03687bd1a69005600585fd03b2213c13e816b10e2471413a83f105ba1e3c00592ed03360f3ca8c835300da229c43484d5034e00541fc8d32802b07dcbce825d002a01fc09f81330e710fe61a9806d114e1d6c95f86df261e163c3a2927b11ce241c4c98785194e4eb47f941a7801609f4427886910e20d4c03688a725da1e3c0cd83cf2a3205ac1f882dd238a09d43ad92bf09aa0fe4697816924f623949638587261e060403495bf0b0e49ec47292c7030201a448b88e3234222c41ff88f90e461b7c473890700da21cc0d38ff3288a1a049be8ca490e701b44c9927b11c6468445883ff01b221ccb26866f0de2296ca9248738ace21ca3dec7bd18f51e162c7852f033617ec69d919d0bca054c3c2930101da10c469048898c9e28521fcc06d1b0e05a493d88e5258e161c48b818107f201a40fb9547184921e60e387cd01ee286a080c0d9020106e62ca81b890e749ec4719273234247bc2c385d117564cbc98a818907fe544c3cf47858e8a14bc2f2919d01da248c4a045a78e7e1e143c387c3122207fcb42427d909e09f43e78821250a169c0058a2500da34d493d88e5258e238c8d088e10b0e1cfc2f687bd80da342469781690eae22c4474818107fe5c2c694427d909e169c005806d10e24a141a9816b079e0fc48e2875b28a24afc45393dd0d5a159c13e802102521d14b9b87bc90e3002c4ac45a7801601b463d886924f62394963884f0b4e2084005806d10e205a41a2930b1a5d21c6036800b109e169c98b8d0890d3002c512484f801628942e5c06d13ba34622d3c00b10d2169c2fe87dd079e0f442e545a7801601b4699800b10d201b42fe816b1992161cb2d88e30fba561c2d3884f0b9607643ad92bf28a2471435693dd1c4a09f42bb800f255246d430d969904123e22427ccc913de069c36c90f68b9701b44ee884e8b4f17ec0ba806d0ebe4a0c19b816d13ba36bc2e585a7175521a6036800b1992)) (q (ReplayFast.packedGroup 6 0x1e6c29dc7050e1242c2268c75f0b1e0f041c583970eea16c42f2948709a209d4022803f2f860ad20d4c75f0351123eb5495ea8913520c8e384e080cf019c05b439f873e1f54bf4846c84531db433a822900c601946aa446d96622c32211d145026e168200dc2d5065e108c00d95988847167413a827305aa20bc1c7831302a605443a691f6871f1674139855b02d65aa4100820323020e3a1f4c4b7251612e21cfc08d002606e61e082d5065e156c2978745102a35ac189408d8faa0232093c4fd1fe65544b08408d837234940dc808d03160fa409381b9011a062c1cf83f589fa584479e88e2873f2f3c59541b9873e4cdc0dc8d5a873f03a40dcc12703724cdc4ee909516a106e6093949d0016425456c41278372049cb5395368373002c616800b1876049cbb0854c824f1f540934145852a42ba093c127028a062c2478d5b00262574a4e8488828b002c62b8c71293a2b72093c39f266e34941cf93370316051409381b9179e28a20dcc01313064cdc0c585e501b206e4236840925761acc28c96d907e906e60c585d10b0a17fc471927308462f3c0dc44238ba2062c3bc9293074a004cbe483978b1e1a5a093c0130e8a4aec2e8839f266e121c68d85850bfe140ca3388e111ca2294093878d0ebe0e5a093d2870b0a1de40c585d10bda15642a985570842108c9e188990f76025c078869b024d0e7e0a2800b073e293462a80d9002617940058ad324f6238c93987790ba22f3cb8985a50d6a558cb3d8c4e89cf18445a793fb16990e7e0058c3b0026002c4ae839e898f102495d86b30a320fd639a9630873f20d42c2858715ad05160a283f503160e7c247cdcd07d32f3c59a439f828a0e7c1f48cd4873f05141fa8013073e25744c5439f891e0e7c5af85033081123e2e891cf293a249cb488b4a8913131c5a543f58016315c6388c270a762b720a2c3f5028911b65948bcf1b710fd699b97e915f90516005814518aa307c4ed8927256649ec56941458016306400581450a762b3a1dec07528410e7e99b8dfc872f1df469341b98ba24cdca4a8b16802717f40058e8b0025057ea1b8c2a81c34c3c61540138fa256843ec87d1002603a400594f11851032616a83010782167450c83890042391a028c16b18a5004e3e8801300a21f5454080c90ba215fc8b380e12b0629ca028c15f00a1038647191a1072e238408687d502d60b541e092e727021d7c1be80e106024a0c07382d302ee45141c482250c4a06e42e9439783d2078c1804051872e004c1cf87d505e61f440058acf185630f493d88e3234222c447292c70afe05a40c0802f261e23e432288e1250e14a42f6875711d22334028807b0fe61fd445a872f0c2a1c5c4fe83f4872f1f442bf85d100260e7c30188e5258e238c93991a123de23843ea800b159e0e5c98a83bd261e11b460b97a510d6309c48193b088db05a445883ff0afe002c2f694f30eae1d3c4748fa118610ef6009839f001630aa1cfc7d10afe174416a860311c6468418083c105aa1ecc2ad875f27024b9c6b5964c837309cca8e41458016277456d40e9801630ea009c7d5002503260058a4a8027032400987d12b42002c8b388e323422b4c61f81f30fb23152064d33f0fa102360058c2c80271f643e8862f1a4a1f44005808d0c5e459c47292c711c646848f788e1021a05142bf85290ba217b40098c57166a062c0b293c511625f6c0c080e7262a02d40348899028212242878dbe80271f440a2808d0c5e0e7c141916711ca4b1c47191a111c20434261857f0a5217442f6877915fa0e5c458801303164f14a3388992fda025c01984890191004e005916711c646840098afd11620ffc47292c70bee15fc4bf80e9090e30742ca84272bba3e842898e7d010e118c60480690106009c343868d261e060429a8c4102c245a2074c00b22ce238c8d08afd11620ffc3bc92730ba2313428780d929be12ea046c7d10afe002c1de916711c6239c8d0890708da03a424384e70b4631545998dcd03161d0c1cb88b10dca23ec046848f03721c322d1c00b22ce238c8f7857f0a52281c62b818b262a513a236c00b22ce238c8d0857f0bda11b45968dc3189e3704458818b0ef213f447d84890e610ef63e8857f0a52002c0c885a301d2459ca2788e30f021dec8f793e118e1051653a800b21b628b45288aad076e4c8a074c7d100161744317866b050603a4336866081d3002c8b388e3234247bc470810d00da315c59a89e913d6062c99193c502ca22c4bed8917006603a4bac81450ffa0c5c43e83bc8cdb1de42e895630b4a2eaa335c00b0ba20e7c330cc5529462cca1cfc39f0fa2459c471927313b6331a317c57f0016251441a866b16bd11b62bf800b22ce238447188e5021a4684963846d0506168c5968c4f11624f14a3380972fda00cc064c0c91f9a03c22d1d16711c2002c86d8c6d2b223822236d16711c649cc2368dc31b82276c672446d928a2d541ca8af086b70d6c217846c8b4318a431786ef28a9153e0b594fe8a9b238ca9b454b8a5e1cf4aba84570ee913560f481e3062512563b6936287f317fc28186832d590c3e37c90c683bf29ac2e341a78eba4db20b6c1b72ad9002e2fe827d03b21f543ec800a80ff01c4161929a802b163c1e1838b2d52610c0b6400b80fe069c005801503be340c93d88e323de526c66a801524f6) (q (ReplayFast.packedGroup 6 0x1cbc080882f0e622ed41f48bd118022dcc3e8887b076e1fa4ac885e513922fd448e82f7254904063ea80bb0e5e139a05dc54d0faa02ec2a687d50202005406c960d0026260c2f285ed0b0e49ec47292c70aae340ca4b8d1507820e5c39a828f14b6246c10d8161275e1d8a2abc0150faa153400985e50202155c2f6898301b217fc1e083970e461cd42d086b5051d17fe1cf85fe8bdb2c2c2adc39f159d155e2048519134d153600a81cf17461f54080854d156a2e942c385e51306005406c960d0b9e596c47192730aa60f041cb87230ede1cd49c3828f0d6a296c3cc891b0eee00848c0455396c620445d3454d8fa219ac8b34101802a1f540e781010e5e2e8c273c5571c79040630887d50ab646742f280151306163c29780d92c1a154c3af83c10a9a0e5c391920d056a040435a86b3017616845858d03190e139c0b0957c8b43174400a81cf073e21843bc8799124e4acc93d89872cb5154e30887d5017618443ea855b0b422c2c93d88e1021a154c3a794dd1829168630887d50ab600540e7839f0bda2b3c2c385a10aa7005406c960d07da154a2d0c74f0f65154e2c7852f0aa61dbc90685a11fd9154e8ce85e51306163c29790a32a12154c8fd81470b6e4fec8d546118faa156c2f2801501b2073c30883c1072e1c8c90682b50d6a2e945d185cf174e1de43cc892725661d4cb2d46b388121aca308c6111745156e00a81cf0faa156c3e8866b22ce2ed45c38ac717fe2dcc396834b25e919ae3e8866b174921a63a290a282bf4c3c60a40cd8ba20e7c415877902be21a2012c011004a052c06647bb9bf60ad22f6c39f0bda1eea0b1c1631a4521ae3ea80ba82bf057c93d486995ae52c45684861931e1eea0afd28902bd213e2eb87791a46058c416892f0f7e1b7c5ab850f2de259d461c47418fa22d74c078740906b14d40b882d7138520be1f483df0e622f449758bb4902345fc5ca47858d12579a3b1c68904c91d562de85b7296e4d2200ac7d900290ee61dc8a808e630f7c563472b808a00fc15a471d948e004c55546c18d765cca00ac7db002918a63c28ba4802b00540e98ba50016355a1dac3b529f90fa61ef8bfe87872b9c14040158fb6005218ad58b07d20df203fd1ab0fc2009c1c082e70e55005600a831500fe1f54397808d0bba0f0c6914315862a1d5494281d289e705a492f43c38ef61b04be7935e862b01fc00a8315011a0f0c3ea81f71a46168c29143c3802a1cc418ac07f0eaa07dc38e838b002a1d8c1e184f32d5218a401c93db27fe0c52314c0690bba165434895d50c4a18a43ae81291a262c240b487230e8a497c3e847638e3a1f543be80148eab1c743b180148e3b005400581d28bdb17b4614833f188d0ee61dc8a4a8d831dec0c881f702d6611c15780b504d23864a1a8723103e0c4c43b96068a4715f44a182c90e460c4a236c42d23210a3e506846c8207052c1894015974628d408187d5002a1b040ba83c70ebe01fc8fa97a70b9e2ad48b088e32342148c9258ab522c2239496388a50ebe49145cd93db00e60a3c579916c8a472ad42c38b970a4657844e287d10e46219c5ce46c1946a2e8c5b18ba715da2e5a00ac10303a64a1400a87d117461a6e8b3866b91c64684291cb9303e62ad2081cba3146a1f54081807f172a148c34d9837174d148e1c788e5258e238c93988e1250e2ad45d381690b0e1de43ab93f513fa1b7c5cf85230e3a2e4a291c169067e4e245cd95270d8113462688577085e2422268d19109c2170c688410396c61f545d38755146901fe03f8c870fb6040c03f85228207040c03f8c8509a23012291c10300163212081cb7900ff0fbc3ed81d3105e01fc005866b020629f42918071078e05d43af83372f4e17ec4088e171e7e49844a387731e4e09247a4410380161f5408141a78b2a069a417c07f03a6002c335800b14fa148c0388d1307da0d1479f8c812be9204602c88610c725e149b48f308e4f20bcaa145a39ab20ed4689452380162c22081c10307bd0ef63938d2280ff1f6c03f438f8a12584203fc5a3071e2e8c5d281d3078e17ec0ba8a3503521f443bc97a705921d7c19b830322ce238447288ed250e22944088ab500e201fc28480e7038e16fc2e192610b2a02445cd8f4d077a148a1c7c7d5174d006e1e0854d00360b541c783010fa1168e3ed85a3174520beb24959325fd20ae6ac839f18791eee5ae839f15b91ecea798c068f1b173c71e4785811a355a3becd131872062c8ed8d588ec71f541ef4495892a5f323aacba32e022e523a1c78f0fc20e0a1dcc3b914e51d06637801316ed1cc63ea872f811a0f7a393cd13076630e238bc00b07bd1ade35b93388dc70edc1da8b668d731a6c5ca46b7905624c234dcb97076a2e9a34bc5c30b6612e415484b68cdb136c26e842d133519ae1618a7c8cc3129ca5043f7833e0fda317cbf30d76300a1fbc01d07ed18566018b75159245fc5e2461196c62e9c5ca917f156917fe93d88e5258e30a4c0b8c2a8bdb2b74a758c468b472e942e78a35172a526455a45a19902386a2adc013017500860108017001e0074247455989e2142452045578b9e2e922a9d50b247254222a6c2e32c2913463ea839e88db5aa415982b504e609d40fc86372302246a1cfc18b073e2f3c236439f802602341cf838b09a21c8c3b793e11d3e20a447189292c22) (ReplayFast.packedGroup 6 0x5684605401b8c960fbc003801b0fba1d6caec401b8c961b4c34a816b0e5a45641f7839d06a60e8c15382a105560a0c00383630a5617e401a8ea30e6247fc2f585430036084c36c82f505f6090483e90e503b6026c13842138a6e084c80f8ff91f0a405c8108645006609b44288703108e224c1149019080a3fbc21a823514c232e42928f29026a3f42109c2f71f1e4004826809b1c5e2144423822904263fd200dc01b1ff640c47c39027202240bc04d871907e6191471788550fda08a47f8401b9d461b8c00d82f90d36436486a809b1c5e214441d822903b608b482e401b82d6420c88a9107013638bc428883b0452006c0ed47318e5e398c76e82f91d891cbe3978e5f1cf11cbe17a82fb1d9900d60b5803516b65c5a396c3ef073a001cb2487dc8dc71b647dd82f91f591b6617a82fb1f651b062b585712461053e49c814e8d671a6c84182f520f91a6e17d82f920f119ae35f86bd1b2918461448e5c8bff005478245ed9cb62644716429785220a5c86782f9213116862d08a9705f20a4c7cf45a19f9e0a4c7d5459fa032412417b90288b3700543ec86d88a17142c7cb457f92da15fc27884f5154515fe4b68aa10a1237fa2bec0392db90ce62c383492ab907a63b381e503d20f440ba83388acb01b44af452d83ce078cb0694c9078d0abe157852d078d156ea7783c68aaf221c9638883250e04349a793e5263d155630d951a877746941dd45538b6253ea2a7c1b703ce29b22a6caf51725148e066882c89cf1de477d44c788723da212cc77904b113164d082b385660f1a211c2a3271d0fd609780a127dd0e9e6168d27076234621abc3a705960f8c441888b10ee4acc1ab860287d31d7c8d443c799a62e2c0058c19171601b46648013198a2e2c0c5806d19921f6466a87d523b6335a1abc59b0b320d5a074c0e902010f0622684590af50e7e35f83979bba01b45f7439580da2fb21c7c4f109fa35021c5c5e70e8d0cbe0f39458865b002c5c9432b81a211f474a430f981601b45b043059c0e31ea172c00b1add0b5e0d490c321921bec86541a983521c1437f90cc83530c3c8624101a29a1c0c384915481d31c0438591508193086c2b240138fb2004c5d280c900260724585927b11c647bc9f08c3a81931f640648013174903263ec801500263354074818b0ba2424453f4013820206a417281c90faa032408080130f1903261e081010fa215fc2e7801522ce238c8d082d705aa16749c080c923b20c02172c3050202004c3e882e5072a2e5a172c2e502021f44009801514ce1a6a182c1010353004c0d442e58bfa074a16bc1010fa2004c8b388e324e65c745c942c98f7a11a2147c32d0a5906e69c58ff682c75974296415f8b0e161455f410182c6002c00a8b8b02c6002c080879703721c8cb3681c902bd06e61e3875f02ea0cdc2fd858f002a1dd41cb92530b6217940e489ed0db20fbc7c4415f924e4acc2e7815e82c71f5400a816303720a3c0c58bcf15dd0a3e08087d502c606e40c58797011a0f042e786bd113e2f3c164966d2e261c8c4338b50837304043ea81630f2e02341e087d5002a0a3c0dc872313a259b2164c927104e4f82147cc27159a263c1fa872310ce308a0dcc6bd0f2e02341e087d5072e17940dc8c69113e030c27e82e48373276c49392b324f60fd456c41a9802a2e2a0b1c01517161af45d385cf2e26249c95995011569057e1c79501144104062c7875f0a5e1d1426a81010bf60f1c0ba98432f4e0cdc2bd82d700ca06a42aa81530fbd04063cb81b902bd006e83390a9045a08dc11c90311eb25dac88840158fb200543ea801b0dce040400ac163039200520e7c0d90bca131a0b1c01b0716057e3ea808d09cd04c63718bc707662dda080c59f003503862c289c4803700540e4801a819b46848f797db12ce22c205dc18b284e537200dc0cd002a073c6ab80e1019a006c00a81cf01761f543978c39229e489458494dd105a49cc0b18e0529b6372a070c0cd002a073c6ab8015039e033461c80bb0316040400a81cf019a1f5400d914f02be1de40708d45037204c43e88b571a9a14a4262415f802a073c06687d51ab104c600a83c105aa16749c092fd2b165cbca2b4101817621ac066c0cd187602ec06697e91615033605d80cd0faa0e7c00d810124f6238c9398b531865040693d88e323de161c1cf8b0118d1033605d87d50ab502ee05d8015039e2e8a05dcba50faa006c55a8ba70ef2161cb2d86c11739006e00a81cf019a355c05d801b019a057c3ea8101002a073c9128131051e14bc40a83ed1a4615f429182c91ad60cba147d225002a1f44427874082bf033400a81cf1aae006c3ea80150176108c06c960d039e057c1e082d503724a0c2ce87d102ee05c413980270402153c18986b50e461dbc01c804729ee2d2477b87791055057e3ea80cd0036040600a81cf0ef903860c589a31a25033600d80bb002a036404680130faa14bc2c78745130617948ce81b92576428c07080cd1ab62c2c2c38d152b06057a070c1312c1a07dcc2394332e2a0ab4ab28304819b00541cf81cf019a1d3c0708ace803700540e78ba30faa139c5d285cf002a1f5405d80d92c1a108c55a85872cb6238c8d0801b03ee611c15686c904e604041898301065504060fb82dd05b652bcb82401b8b0e006c2a940bb802a03640e787d50176)))) (q (q (ReplayFast.packedGroup 6 0x37ba4f6c94b096d27ae8558fbd050e42124f4c00b1a61279e2fd94ed03c602dc417804909711b6eb5186da93c7163c29e49e1847641424efc59d04e61d824edc7590eba1d042b987b4869f46743a2858f0a5e05d440a81b7296e0d3a141c28328a51f8e14187e28a4b0a0c29243f585060fd21e3c2832a790e2e1c583c693b3338c1e349d78506534a395c72b078d18ae31583c6865f0cbc1e341cf839e0f1a3ddc7bb078d06e614181b882c70a0c0b1407f80fe0f1a34bc697078d27568de83c689130a0c24446618cc20f1a1fbc3f7078d008601083c6891f123c1e34015802a0f1a4e8c2832d31273e14191e6939b0a0c6b349c9850636da435c86b078d271e141949e938b0a0c6d649c1850637124dec2831d4126e61418ef493570a0c6ae432785060c9a4d2c2831511268e14189f293430a0cb8d499f85064fba4cec283160d266650c83c6843f087c1e349939a760f1a42ac855078d2646b1f83c690a321441e344138506104a0c3c283030d174e14185d2931f59ac1e3498d85065b524c5c28322c51806141860093130a0c73f498785063aa24c2c2832a5924f6141893c93070a0c537427b850609ea45bc283116d2606b5f83c692ff26341e3497b85064f624bcc2831d4d25de14197be92eb0a0c95b496f850625ea307c2830c1d25b614189ce91370a0c44d4969850649024b3c2833079257e141974492bb0a0ca14495985064e0a4a8c2832479252e141938a878b0a0c1e24949a87a0f1a103c283040d251e141947e8fc31f841e34945af2a0f1a4a0c28321c124ee141974e92670a0ca41493185064f2a492c283294d2486b1b83c6923f0a0caf649178506586a46ec28311b91d8e3b183c6922b0a0cade491185063aba487c2831e012426141953292030a0c9e348fb8506471a47cc28328c523de141952891eb0a0ca0748f3850656aa477c283133923ae14192c0909b0a0c42644c185061302474c2831c49236e14191d2919f0a0c8e848c78506473236ec2830db922fe14191b08ae715cc1e346c98d920f1a363c6c7078d22d6141915a854f0a9c1e342a985520f1a0fcc1f9078d080610083c6841b0a0c106439387260f1a14dc29b078d0a7e14f83c685470a8c1e340db81b60f1a14ec29d078d0a6614c83c684eb09d41e3427784ee0f1a069c0d3078d07de0fb83c684130a0c10442058506081213cc28304f11b6e14186da81c70a0c071427f850609fa15ac2b5078d0ac615883c68d9f1b3c1e346cd8d9a0f1a0fdc1fb078d080e10183c6855b0ab41e346d585061b521d0c28307410e8e14183a287370a0c1cd40cf819e0f1a06ac0d5078d09ce13983c69157466c1e346d18da20f1a453c1752c9510ce8d0843281b303641e3489f85120a1c142911b1f7a235481948939032224641587749117000475882851ccd221e5e882cb1785220616a831290fb158c2bb857513851ace3598ff920020bdc7fd45a38b46348a43dc23b14c116868959037052642ba14bc2970b4121e66b191c290ef1ab42a247558fb6072461c41b7836e1d52197c1b7065d073e0db81ce80ff06dc03f44d1836e13421adc1b706b521ce0db9522891f06dc2474825836e20922d3c1b70b4d04a60db812890e306dc46740eb836e03aa40dc1b7103521ae0db8dde90cf06dc6904865836e3442430c1b7139906960db81a490bf06dc4a0401f836e007a17fc1b705fd087e0db821e90ab06dc52d4851836e49c2076c1b701d9213e0db898487cb06dc1f2482f836e22fa1acc1b706b120ae0db92c4904f06dca574811836e510a3f6c1b727751f860db979c8fbf06dc43247c1836e51da1c4c1b707111ef60db97148f6706dc42f478d836e4b5a1a7c1b7069d1df60db96088ec706dc8494761836e4602354c1b70d511d4e0db93f88e8f06dc3f04743836e5482375c1b70dd51d060db93488e5b06dc9504719836e248236cc1b725d11a6e0db91aa8d2b06dc4844637836e46b22f5c1b722e915ce0db91708a8b06dc31b4543ac9e2fc2295d07720e20bdc83745258c465a5a266c1b70e85101681c8cd121610d8e85283632191027e0db809e87e71f2c4b94363847a4162147c015051e0f1a1a3c15502b2011cc1f433d800e3b8219dc7af00350aae3e684cd2b590a8617983de84e3361c35d8d7e84db316c0368b6c804f06dc2b9856d00ba1f848df802684535b846ea84ed1bc905763ad9460806b06dc2bd8d21037e467a00dc16b02b20fbc003801b0bf21f7200dc01b07de001c01a875b0fb900d60db858f07de0e8c150839d02d65b6400387750e6a15143ee803514b605741e78179800e07520aec16b03c214bc3e686790cee15ec0a3815d22b2256c0aa800d02f10576003954303a900d62fc95db06c614f200dc1b7003619bc350803502d65b6432591cb0c6d00d60db801b0cde05acb6c864b0d4218dcabc83ef073a46acaca809d07460a9c3b7904f251a0d9c0a58773244e428c871815d007200d2109c21316fe0cf45de4213868e0cec5bd4035ab2a489c337864b059a309496f86930956466200dc76f00360fbc1ce80070fba1e443b0928d06be1f3200dc1b707de0e8c15382a1073a05acb6c80070e5a456400d848714b619d4338876f1d461cc43ee85f903c2256c3e683630ee6489c34494b72146324ca63803502564174120824d1e4900d65bc806d0f82) (q (ReplayFast.packedGroup 6 0x13223cac71f0f29023e21a808e8ecb3e1417b8f8e8dbb20343e64607802a0e722f5c2f505f643a208dc01700ca219a08bc11d022e3c4a089c11b0225169e7be81251c910e9e1d38ce910660b7c61e44eb9c96455a267cb9909930b7c5b143f996c20b7c5bf43db8676088a1a7d00b069e092c80243c192721cc21dad44d0a890e562fb84ce86b312ac934434f84a2402a177c4fd09e20e541a74229845201b40d342eb869e0bac27482ee869f13f42788dda85df001c63582df1bc90bae0038c671bba0b7e1ed81af02f10b4e169820c85af1f3c70742a780da2f1a152c8bb2c2109f60368aca844705ac8f983db02d615320e7c0150609044e96d8f7d02263e9a0d2cdb100da2f420afc6570da9027e06487cb013e09f415382df039e081416b9177034a0a948e2815f0f921f1400582eb118e1b7417791f5059a088c28789f685d74714a068c8b065643ba16fc09f05be0e8a153c901121224cc9ee82eb0ada0fc4ad183a284fb03243e587c5013e09f43568ceb121206649d1427d82d603243e5809f02be0a9c0d2834f0d42081413e86f10cde587a1a7c1e301921f2c0b581a503fa057c3f691c50f92027c152800b05ae1a548fa8c8b2236421414490aa834b027c06487cb02be0a9c0f1833f05ae13148bb89b9034a155219fc6570567011410442a783c600ec3f683590272082432b84c4835b1fb496e80b682bf03dc4ff409f81921f2c04f81f9054a002c0f1815f173e143c07f873882bf027c0fc81f702be45dc0aa415f854a002c04f81f703c607e406481cf09860a9c195815f045603640888487026604dc0d68fb71ea243f483080cb09d658d46c742a7859a0364153415f854a057c278815f03c6027c0fc81f7054a002c06482b302ea1d9c48d833723ea095c34a80ff059a2f645618bb310aa0d24887415f83c60a94005809f03f203240af833f0567322c0cd89930566219219fc00b02ea1d9c8fa8695056703fc5cf415f839e027c0fc80d90192078c26182cd02be0a9e0ba8767123650348fa91b510aa1a5415980f7073a0b8405b415f83c60a94005809f03f2057c06481f703c2036436f85fb19160cac0cd8993054e54643f688650c0e0d64073813711c2099425d8ed911721f249d2845717350cae1f08abd175a0cfc5de409f813e073e3e780c8813f036406481e3039e066c1e7899306560a9c25d850f069e0a641f8809f05d60804432434f879e263c4ad813705d50a9e153829d23890cae1e7878f0336078c02491fb10ca01444c780fb0a9d073e152800b17320a940058ba5054a002c1ce80d9039e0acc356828116f2005c3f382a50b9e078c005839d01b20acc0af8a6b11e21b7c06485fb05820fe45cd85191a9e606425d81410eca19bc2d6965b08b20f0447688a7038222346459053217208f41f341cf8d6a0a940f181cf00162e5a0e7c00b02be5bb45d2415f839e057a175d2ff27ba45dc2bb82ed25520b3216fc7af01921f2c13e82cd0bd205ac0f085fb0736252c0cd82df22ee4bfc9ee82ed0ada256c16cc2d904f50b7e09793bc85af04bc26242a5839635ba04fc0d901ee03ec06487c903c617ec8e29233236a19dc04f80b70fda04dc29a857b1b1a12ea04fc0fb03c600440248137013d09f623c850f29ea03242f48783099206644f342058cae1f8a0e7c1cf060506de25d84b90cae11ec36a40c9839203220d3c1a717ea13b45f341a78a0613c45f241018e2a554430340c9808a040406485190b2a069c102873f036e236c044937e836f1464102873f036e3e8432b8208840b252c4d38204834f14642f481e30bf61b444bf898113b20cac32e85bb08f61fb441581a708ae1bb4074410183961f72064c1012aea0324368827c81930404aba80c904fb05640dbc5e902d61cfc3da8553027a3612064c101039655d40f18657067a1b143d487a50412082c13e84a308fa126c06480b7104e03ec0a040c983c6247c32b82090d8a20ac105827d08fa11e424d84a30b860b7c2f588191122032416d893328f903262e186570412078c4678903019206dc37982a500da08a43ce90c6854b0a941d781c313d50a961e9886484fb17a42fd95470b8e08860cc8197016d082e2af8533112506de15e81b7045234646b78d35076a34220dbc2bd1a5d04060f185fb23c214bc0e585e50fba1cf46c68101002e007423e81992b46171c3bb87a5065621c4271820b068e1bcc0fb834f1a8e08841e981b7054a0b5c649827d02be181c1d791e9174d0b5e7a590bd20b608ec88e42a58f3a01b45d38ab5069a0a920dbc3d30de606dc84f90a71e6e1e720dbc3d3192609f41d791030dfa4402080d1e1039636343ee865d03c617ec3f68101036e0b5c4a588db10420d3c18385a709ee18cc2f586c50862280216bcd8d0e7a179436880d905ae362c31991fa836f1cf46c685e50cba078c253820b05ae47ec0b5863313b606dc3ba42d7803207dca84420b8a5e1264ad184a71b1a078c2fd894b11b618cc1a785a68203078c3f691e103961f74297865d0bf6202c05b894b0416065c0a586d1130213dc5028a0110320bac503849901d30b5c07487070201281e0e587dd0e7a156c06c86d10bf649343d3828109892816312847b0ea5280e23d8a0190563552437cbbd17c22af45d6886f179127fe06889f983325bea4fbc041007605024f9c06d0016) (ReplayFast.packedGroup 6 0x601a345c255181d18e65eb84e917b1181e4f7806d13390da61b484ed112d15ce27a85071ba10e861d086068ad71e244a0455f80ea0e322aec8db097511a63618ca883df44c40f7912488bf3d044f0909c87d742b47a090b103de4142188c8fd04d31ab435082ae842f015405b415b800e0762075c71304450006000809b809226d2000c31b02d63ac418d816b1da20004127824d046a3bac74186750aba3872000c0eb0136000418d88f703ee00540ad82170d76329a10bc0eb02b60c6c47b81f70136000403686bb170503ae18d816b11ee07dc04d8ed1002a03ac655806d171103ae12682171c39026e2de831b02d623dc18885ad0f6a078c29985730d0e0faa000c31b11ee05ac04d869d0001026e18d816b1d623b4418d830702d609a42b5856d08be0cd447b81f7008a10d40f185690abe3bbc154809b08d2118c3458638813709a42b5856d066a16fc2dd8535013a19d490c80b301d6026a22fc31b11ee05ac48f800108be0aa4777491f863623dc0b5869d853a3bba22fc1e302b60c6c18888f703ee117c13489450ad2157c76d84692bfa303a04dcee31c6a38747798e450066026c1268e2f1d92002222fc56b0abe1dd41348945013a1a7422f816b1d623bcc3818ee68d3b05ac7588e351d063874779809b046e1a7230bc6171c6923de2b5855f06360c4447b87748c2f185c75848f786360c44022856b0ca2491410448a784ae243a345c5bf0b7614d40418135016602da2e9c2c1173114c65c288a082b714bc29a85310ba601040ad45d38a62281c2dd85690b5a157c25f891f11ee00ecb9c4531940e16ec2b485ad0abe229c25f8531140a11a2298c16b0cae282c00085310d4e1a2c2e948a782d6281c4a68519095e36844534a0d8002282e71a82871d61281e00a894d0a2e14640ec4a058a5e14d401d8156929b16ec2b485ad0abe12dc25c846508c6244415448dd91ba0052060c94d17de030452149ff9f861c047e343b9946a29f4009800b077127eeaa481868f8f1f1c3858701225927b68088e6101bd279e84489fb215d269e7748ee723fd265e51b8aca9327247c4f643b3988a530c28183b292ab189430d899284a7094c4aa460f932e0fbc4d3886b0f520054c0384af2892183c4f2c76f1372553a4eccca3130126ee4cd91ff08261b5c3d2923093731bfc38590b4934f0fbc435803f1eae1f6400a899707de21acc0384b32145266e3d684b5300d265e1f782ae93030c4c19645599302156427a8bf4932b14d40a492269327163c448498f94b232cc2808a5e93031564521497d8fb248ca033c56d0ad214d4033496fb00a037425a80a322ba255e3d28412927324cc1ba8278876736ec6c883b318c9249635e8cb484f324cc49d925b04f1246e08880dc8f7b12bcc02454d9342187c8ac45238316148ca6e432d8a9a26ec3de832d18511ef63ea8d0515f2004c8bf8cf48b9b1734bd1472d89aa1ef231ac6350e59082e26a820a90fb15bc43e489189aa2242012c01d004923fe43b8b9891fb556415745a782d6169a477c6892d7923b627289968037006c111471f91de0052285c71f0a150dfe0f3837e918f265415843c5878a0052435d4c90559135626a96d88ae31b3443540ed8ae203b215acf890569155e2ab83e68f2b1e5418948a780023ac41448eee8b4f169c467489797d201b46eb4893800e328c0ac814b2a21142e1bd89e4822f399c77782931d61044e089838d0a16045a396c72d1245045e08b8f1c90ef01b47068ba690e307e415a45a785aa562a089c1130b4d20867b08f4105263cb2397c0ab124a23d2371c6d109751b0e0058b7e8d67013c66c96aa8d331d1c1c2450b8a164b6c1c646459266171a321cebb1d7a171a285d2db1ca10f760cd839a86ff19bc43b433b8f9e1c5a06fc2f301be0f7419d813906fd134e49984bc87bb000c1ee859f1e52037c810872f19460bcc75184d30a1600fc321906f12ae19141d1839b0bd21e241b082d986d60b62322c3ef1945190e475824d090e12cc80b8645005e10ec20188970ff600244b78fd08a17142c80185eb92be0502269c0df05e60dfc19dc0df0006328c19d900287bb0bcc65180df07ba000c80183ef01be328c3d783a287bb04f41bfc9d3133d037e0018ca3000e0f6c80e80df0dc63a8c384859f002a04f40ec40df99460f6c05a80df056107d632781f481bf328c751800307b6407417996d90dfa1c1c80f901b01be08d41268fef19763ca206fc0150d5a19bc91b899b202a4a341ee881918f5000e65182fb05ea0db41ed897d0c86000c371803101be41f475182410e121bf4383957f21ce43b42f5883f1072134c40188591fb6477414fc06d245d037e65183db04d20ac2001cca306da0f6c4be82f505f6000c6518015073a3a8c14f80070e121f74873895b027a075a001c2fb05ea328c1ed897d1d46000c01f872f0e12439c3d387b122ba04f406f400399460db41ed897d053e1acc34c8ea30482190c00a848706fe0e743cb80030d850dfe6518007002a03640eb829f0726256c3ee436d85ea0bec3978ca3104200fc7518293050a43ac83e842306fe48141b6923090430bd417d882121351d963b282fb05ea3b3a3b2ce7b05ee3982371c6e30ec920ce76f82f91cc9208614886e2800723f447f91df1076455c001826e82cf01540b343878d360cbc1c344c980da))) (q (ReplayFast.packedGroup 6 0x2ae2113c06d04460b2c11382fd10c62b2a14bc47d24990a2e116820d07261f64003828b034a2c9c005828dafd23122145c28b000e1f644ee8d3085171f6400381b315aa2cfc99b87cf168508b63ec8b98844f161c1ab41ed80da001c0f68bd0841b089c3d787ab045a231c111820d0a5508b60b5894b0e4d089e3ec87af0f56088c0b5839b06ca089c185831b052e17b2113c7d90f4e1ec43d5816b044e0e6c1b28223045a0b62113c8b513a633aa106c16b2425058e106816b02c609a411381e705164a141f88d0105ba2062145d55b0515089e0b591c5055a04bc14541638f9e05ac1348163134627444ba85250f66026412f8081010a03fc113428b841a05ac3ad831105161f3c0b582692af25f0cafe862307e62184aea428b841a05ac13480d90a5a21ac3dd8017001e089c12f87e11aa61e2caa4835b255108360f181ff041a1bac3c58737060e5132113d39d07a205d434a420d83ee1f3c0e487d30dbe35bc0058b99174a165c5cf41ed97762f4c1ae8aba83672af40058b3e82f334c4095c00b1731037e0208651041902c620391fa80371b643e6401180220b9c1f780b1073a0d9400d816b044d02c600887730ede05ac0a583468023004434886890eda1dcc3b782e707de04ac0b596d904461cc4116817903661ebc3d887a70f9e13dc40c80b10736037c1b5835e81bf05acb6c80070b8e217c358847f1842147c4c38eaa816305ac0d98223072602c438b828b075e037c1e98a1681bf088c116894501be0bd41e981ec851705acb6c84f71032088c11687310d220cd490e847f068e05242e341ed86660ebc82340b1845a298c1ea80b083671a24003839d07461f741dd895b03a905e63b780110d121dcc1f7812b02d6001c0bc83550b621ec4a26839d07461f74197895a82f30fbc0bc40118ee61dbc0b581b307421ec400881471c6102c637382cf128a037c17a904680230b9c3b781b304260e843d387b107de0e6c3b687730256088c0b5800700220a2c11681ed092a15ec34984270896113c2a581d71ee225fc2e380b107b6088c0038ea3056202d4146858107f20bbc739428d84460b0417593ab0486167a145c01105ce1dbc0d9821307421f3c3d387b107de0f6c095816b0516088c1eb83a71cda3b5417d8efe8517586431386930c5a1db43b984950a96115c22e907b1ee229a417640118ede06cc09587730eda0e840b585fb0021084e111816b078107b6111816b0c4e52dcb0c873080230d1c0ac80110a6a55d42a5896483671dcc3b782e707de04ac00381b3067a1f743d887a703da56540b582130a6a38c2109c2130cde1fac3774213872651341bf835e83db0fbc00381b30fba0e4c3d387b1067a1db43b9876f05ce04ac0b596d9044607b42fd83dd0e2e0a34109828b061e1cc4a268355296e15ec34982ff10be109c22e8361130e0e7c1778eaa86ab05bc718428da5fe05d41e5978b066d07b61f7800703661f741c987a70f620cf43b782e7044607b41468355128a0db4826904b0dfa3a8a1aac393051a0d941b388c702d60c2c53489512ae90a36111876506ca0a3473a82fb1e1d0a3614686111cb10a3617d828d1d5907b61f782e70ede06cc19e80070fba0e4c145839303da0c3e1b2907083db0e4c11180071d4607b415e82950e1216045bf8355061d0d7e8388223128a41da0d9c76d07de0d7ca3092bf074a06ca1ddc32f06ca4a321c3c0ff236a04bc158435f8f9604ac3e7801b07de0e8c3b782e702d607840b5835f06ca484c158435f8cde05acb6c944d06fe0e1c158814924150b9e0b582e714ad0bb625d8e7d0ade109ca6b42e7877605ac1f7800705ce1dbc3b987dd0f62542c0ac42e7877605ac1f7812b06be19bc3e487730f9e1a441ce841705da0b9c8fc42edae2217e4b6c86eb05da00640a6946e882f0b848fc435f87760d7c20b43bb87de05ac022976907760e7446b8299000e1a443ee895b099e01b40038c2f1a5226b46b74537805601e21ddc16b008a5da446b83db05320fbcb6c87ab0f621e9c3b9944d0d2220640bc85fb2ece5d341dd815888d301b400389e8880f1a448f0422d8eca08b2095c3ef02561a3c328864b0c9a193c203846902f1101e30f853707f2088c20385d31d4514de0b580070a6e1f74393d57502b114de3e78727073911a60b587170e4e105e3e783a0880f05acb0c8365044f484c463412b87de088c326865102d6187c8ac8ea30c9e192c30d87730eda1a3c3468417025626749ba822702b20a4c0ed883f112a14dcaba84070d7659f4655422d90663b1a113c7311d4608b482e8e111c265e1a095c2231d46105c398816b1cca40b4113905d08d221e40954469844627b400385810e1211a40368b7b06424a3c5584469800e16045bf8c8f08d20c84831830e882f1cc44a2876501be084c11382f500da105c7fa499da20e0be486a46e787aa0b3c50b44c98dce2f720d9c007099234c45cc81b3185d21c606a8870869f1f4c379425384a60d3a4a6c5a1055e0ad4384870311d244d24a2c2fb05ee27b21afc35f02b9247e05580a1118d23f605791c08b0332a40368b868517088c0b5902d0f56444c17c90d706ca052c905828a85b30d841b282d8892702fc2ed85812956100424948f7855a304c15a4897800a214a031c06500c66094b0b4713a13a0bdc84b46c383c6079c157469d895e) (q (ReplayFast.packedGroup 6 0x10d46f9433980060ad4328801504ae0aca01fc00307da446c8598015090e00fc7e284c5056a0b4c0f7913504a61c0c328912b0a324b54001803f05a642cc00a83ed2236121c7e284c5056a07bc89a87032256143c3ed90f720da0c745ab80131a1e1b9468b41ef800642cc15c82bf21ee2404b9786ad1fca41b404b8053063a26fc425880901e2130c376866f22621c2c895813f1ec2099446d81ee85a7000c8598015057e1f6c1f68338807f000c3ed801521660afc1f6911b007e44d438182d2807f000c3ed801521660afc1f6911b007e44c438582d3a25604f41dc403f8de61a0436f803f09c604f425684a90e1a241448592732566000c89287db2166005415f87d90ee61dbc89b92b50fa21c7429c8c9d2e262aa201fc0030fb642cc00a82bf07da446c361912b0c020b4c2d885b30bca1db41dc8003007e11e40e4812f2b6e20bc481814707020ccc1d942d380060054300847907da1b0c25b80430676034409795b709b65e242b1857510160b4c4a6433b800611e425b80430d8623e439c81d286730ee488d428f80060a3c89b430f800654fa181c00311e60c0c0ef886a8617000c734888b13090c0e3d4800311e6194c94587e30d3a512400189e48373000c2f3924d135210940dc8e6885ff000c44f908485fb000c6d38fd485f7000c4ec42f980060ad417ac003055e02944cf42ef80060ad2176c0030c6e0df40cd83d885d7000c26242e9a44e5b3a173c5d316f1085e01b80a1042d0b7e01884ea85b3075406481d8859f00b46fc42b19026151213cc01d126609e445f819d0b8d0aae35386d4854b0a947b39139087e44fa152c2a51eca110489d42a58876131a14cc2db016d03d615c836281e703cc00280f4852f08cc82c428fa16e0a547e4428dab16233a145c53b22521c1c8574253a16644c43809134845b1e940b682971015089e7e194792161088e4ff82870e02423a06ec01500820724aa480dc8427010432b896e841b00544f58cdd077107b60f681f9860e001a0f6c007034b245c00a4007802a000c00381a510d60ad40efc6a70f5224c20d9c7050e1642ca0d2c015034a000c2cd82af014a038c021980512ce001c3b781ec834b001c00a8003034a0abc7868117014a077c1bd8379036633aa0f6c015000610142d080b50fb6072409c882104ce119c2208253170232bc5718c0d0b0e519a0d9c6ad0365077e00181a50bfe0aba0d9c49d0ede03a20d2c1a5240a183a0d2c015034a060c30741a5800e1ea41f6801500065d7449840078366001c30781a5002a060c2cd85e50a5e000c259849f1da6171c1bd88dc834b183c00a81a50366001c2cd85e5256a158400a860f0d4e14bc13d41b38366183c3ec8015000e27443ea859b0d4e060c285897503be128c360880e83bf166c00a80031b923b4caa692df235e0d643e341b3800e000c2cd84b5002a27ec43541a586f624ea0c1c5c50b7216fc2d9837912ed05ae05293d082b71e3c4a0400780060abc003837906f60ad40528015022e3c3401f884d1eae17943224007851e000e1f78007000607520a7c281230a535201ac4490a3d004609780cf01aa2192001c15b029e11a400380030fba1d6c0b596d900220e841d181e1079e4afc97f93dd22ee0cac0b98763030604fc01a8e771e6a0c1201ac3cf27ba15dc2b6856707b64bfc3ad85fb02d65b640d2895b056211140fc82ab006906961e7819b05325464130418387b60044884414f837e11a400380030fba1d6c2fd822302d60e841d1819b257e0f6c0ec8137026603fc0c1814f1ade383c181965b11c6468455a822303e62e820a7c6df01ce001c00187dd0eb60044297858f1aaa4c64075841f0b92179423383ff034a2ffc0a78bf4834b06940d985430c0906ceb7e82a4834b238445c8b9f09e2132a0c1c75b257e076407f8555025e1b7c07385fb2db206cc5ef8bdd17b2161c2e782d10c062f5c471809f23420ac41c381f304ea19dc50088a0829f3c5c1cb40eb8f925942001c7cf000607b410683930fb2088c14582df01d62da45578b770692060a001c1ed041a069414c83930fb21ebc3d387b10f560044111816b0f9e000c1d7814f21fe077c1748ea30e0e3e520a7c7d90f9e08341c983d3000708341c981a5000629ac2fd82990f4e1ec43d581bd0426171a001c7ab0f621e9c3d787d9041a0e4c0d2829903da1f3c0ba82270332004464191850006410482186f92089000e10687b10f4e0e4c0d2816b04461f3c3ec81ed19061eac14c85fb0f5e05d411385c303320a040a78003142d089e2fd822302d6071c48f8c8314d60a042e3814f1d963bf417c8e6a83bf17ec29a819703bd07b6116806d041a0e4c3ec816b0f9e0f7c113828d03d908b60b5833a834b1f3c0d287d9000e13240d2820d07261f6400381ed045a06cc55e828d964e4cdc56a422d841a06943ec8393045a089e0b5871713ba0a320f6cb431b6a27745f041a583da1f640ad40eb80da001c0d28c01158e1e041d580ea83db07b43e7820d07261ebc00880d900da088c09e80e91e6e1b7c3bf8227059e1efcbfa859906722aea167c06d04462b2c5f984fd251d089e0368223126a24dc959888d0b9a0f8c1a48ac083db1f640038d6f0f9e0a2c3d7820d05621f64106839303d607b43d5801102d63e2c0ac41ed80da05ac1f083af03da089c5e3878101d6) (ReplayFast.packedGroup 6 0xc78f42a1800642720d2c0031e9d04b600190ee807f000c7ea4013834a1f6401f8013065a084c5ff87d5054100fe01f854d002900fe0d28015007e0cb4479812c851f0a5400442538006057c91986a30d4a38dc50685c684a3000c83f8289213908fe2bf814481bb000c00486bf01ba1c1c1f541458012000c0a28fc0846b1af400442178006185a06ec0031f860a54858408d81ba1f6410b808d0426355a10bc0dd0fb22e94109c0150d7a00fa106c0450419083e0018015007e558414a8fbc841b274c48a412d80063694147871305ee0a547d740dd802a04b40f681310fb20372098c0030606328a096c7d90262037600a8303000607b432b8015055603741f689eb02be1a8c10281e3008a084c096808d042e0724107820d037e5e9c2d1420f8006005432b82ab07da279c0af86a3040a166c3e68575274e083a10bc003002a081432b82ab02be1a8c06e81e3008a084c096808d07da27ac9128003011a00541f689eb2e960ef2096c003002a07b41f689eb13ce166c09681c90ab24e9c2ba92fd0f9a1ae2109c003002a283471b83ed0b360d640a4812d039206ec0ab84d12f7904b6001801507da27ac3ea9225011a004c09640dd800600540af82050b361a7425a80dd07ea5bc410788af134d083e00a8629041e348c5d1877b2a8a4d7a107c08d0e1d04c60f680150606260206ec1c90bf6005406e852f042504b60988b96820704b439f8103000621ac03c84b32aea5a820f7c535032e26ea0eec0032251073e23c9708825b000c4358003055e000c0e780d7025a1b2c734888b2e9a26ea0e7c12d0bd201e43d28003061621aa0d9c00302ee12bc1574177800621aa0a1cf371c5104b600186d1055d04761728c8a818b1e3c61a407d8ec20cca015c3cf10c9002601f802b00fa00fc00481d88173000c02080db12020aba03ec07d000642cc89581231f8a04747f281251ec21b0c10b8037001225eca8f8487058606cc283913127fe04b422d825b224a210481d407d89c61ee203cc003055d014e02188f88057367c004c003001241b4029822b0055002600180532166002489a870304a644ac12b823e80a7000c0048253000642cc029906d046a00aa029c00321663bbc7788675044a0f247108d6b002e18747b0903b055e33ac12181ce805f000c0f7402b80060b4c7f280532166002489a8cb9109620243818003225604f400182d31fca04447e28097007e1ee46fb80ee8013000c7778ef1001241b40158d6b000600ac004906d21660b4c7f28111226200fc5248f61009a09441a38fc5028213149b785130a1e478c892843f19da34a415e807c8057000c859903b055e0ad4474802b2262091400182d31fca044409c813d1ec244ac02682ce8057000c004906d055e0ad447480d501b24dbcb978269207642cc36182d31fca04447778ef119763d840268243027a44ac1aa8853224a193c90f92290db20f248d9881b1aa100260018009017200bc09e84c5056a19441bf86ad0d8620ac47989a112462422004c003005e04f47e2813f1ec200ac859823705a63f9404b82b50172014c088807d001201e421a8d6903ee21c487b833b058e215c0ee814302a901f63fa87f90ffe21741df80c4805f000c05c866f0d860b4c0178141056a1314bb58c970ca21ab43e08d4e805f000c89580b905a63f94859820f0d86044409c8f61046e0c7406c80d5019e0d541ab903b0536194484686130fe6215c03e8009058e00bc03691251242487c87b8349068619040fb880b16f605dc5534357846e014c016807b0fe61fd4907883920d10d560018cbe863b000c18e88e9055d0c7600190b302723d8405c80df21ee0af400182f3046e0b4c7f28053060e437418c8669042102e6001913101723d84859813f063902e600190b305a63f9410a884b10121fe411c8053022201a41a38fc502820ad404b88d928da03bc21a9125035e478c28d80b8868f000c09e831d8e1644aa169c137000644ac0978fc5063a449424581331ec210ec25d82d3007e131405582b521661b0c6a28d371a5613c43818467057a0b046a091350ca231fc07e88f10cde1bd4438807e86770d2419642d3800604bc26281331ec20ad489590b31dde3bc40e5860b06760b4c69f833d0e0644d219ec0ab021e1bcc02e80ea85a7000c7e2912b224a12ec21d848b05a62f8a19dc0030c16072c0998f61025e3f1401584c52166044421a831d08ca58e42149589236a41b489a82370d650c76001812f098a02ac15a912b21661b0c024865d0e0606cc89a91310cde240435688f1236a48dc07e807e85a701b401f8dce846b08d487b423f827a0ad20f7c139056902e60ea803f8faa00fa04acd4d09d2351201fc003002a00fc19d80952e5e13141578967225606cc4539130812b000c19d803f002a42cc15c82bf07da446c87b906d063a02e4c028967025e04e48958fe51ec206cc02989bf2262211442588391012025481d94050ede44da04ac04101c60254b4186f28173000c87b83ed22360c7419d803f0fb6005485982b9057e3f1426282b505a6240435681ef1fca02e402989bf1096202407884c309d21bb4895866f027e147c8988f61086a08fa19dc003007e1f6c00a90b305720afc87b913504a61c0c89589671f8a0ad41698911026e3d847f28097009a0ce4836887b10961fe44048d8f01e2))))) (q (q (q (ReplayFast.packedGroup 6 0x73600189f317bd072600184f517b1069e0018d08830f000c6994131a146150a08bc1cf23fa5bc207ac003045103760018d6e818323cc048c17703be0bba046c00303a9005600181d6800f2e64001c3ed0fb6023400380c1052a0b943ec92330005004e37e86f906d5000e3ed80070182004c0018015011a0a54234854d012212fc46d865d303247843ea87451b1a1cb40c34091800e005408b88db0b361f6c04680c1052a15341728013000602441e2938125ce4bf44b4833913920b240989371034d02463ed808d0b3603041078007002a045c46d82950a9a0b9400187d5012204c409f813701ea069c33e80dc834f13844b840f581ea0054260828c8263166c3ed808d000e030414a82e5002a27340744091800e024400a41178faa045c2cd80c100061f6c0038013002a02341c4829505ca084c2608265027e273208bc7db000e03042cd8295011a0b943ea8d4b042503060038003018232dc945813d01d2001c00a80c1014a33ac30e894725163c2465b8003027a04bc3ec87db011a1f5449984dd0712072405a8691022e04c461b81a70c2a1af48a841318ba2465c93d85cb0c09045e3ed80030eaa35646ab8d1326ba2e8a060c0c10faa001c0018015027a045c06f894712e603a208bc3ed0fb602340fc82e481831f6c04681ed03fd001e3ed83ed000604c4177813d002a045c03c80c1014a02342418015000e11a42a6884d096e19ec13c96a082630054003830305f503d60e4800281830fb4046832d0006005400384690a9a04c429582ef02b2151c99988ea8007000c003801505f60c0c17c40038182005400180918ca20aca001c1fd01820c84048801511b625f41f687db052a02340018469097d0246048832103fa030400a80f51e6a272415b89690b3607f406081cd002a0fb43ed82950b4e4d6c11f42b7818200540fe809101ea26ac79a40f58b36024419080c1002a236c3ed942d131e0512048c32103fa03040e6801511b61f640f1803b137a186c32b865b0a960fb43ed87d5052a023400184690e3e12fc345950d2bf25e140488865081e03d452a82bf124a584c84c90bb062e324207ac0f5068a288c54d82b706c503d633580f4864307f40608f08851b3cd43a741fd81820fb43ed81cd03fa02320ffc3ed05c9073600a87db078e004a060c3ed01821f6c04640c1839a03046d081fd860e0b920e9c6f301d10736060801513a6260a060c7d50fb6074c00a81cd011a0a54a8682e50c52073404681870f220a541728013071207f40ff950d0fb2078c00a886527ba159c2bc828d0dbe1304354826518361dd410286f3139a1d14107918f09c61f44060800b22ce239c48383211d1a54d45f84321802a0afc1dc40c1934a03047c98fa91f620c84af9428d839a084c046829505ca004c0ff80150fb20aaa109c01303fe02340f181870d360a5417280150b8a18a43578ceb08da1f64109828c830f004c14a808d05ca07f43ec81e3002a174c1bd8051033e1d1c1e588fb030e0a34217826500be01942448212885f004c00a808d03c61f6414a82e506f6067c02881fd0e8e23ec0c3828d08d216fc2dc827b0eda1dcc109842f2eee009c2bd42138426394a1e5c82703a50a361e5828d002908fe290823e852b0c1c009428d877a0a541d7400380060a32358c0030fc91a960018d608517000c14542238006088a34cc0031419089e00182268d2b000c3614693800626e2334c00311ed0c460018310822f000c08b46618006279a1f5c00307d5117e001845e8c8b000c71b4269800609a2320c003197918de00188208c53000c397462780061a62311c0031115185e00189ea8b43000c2d046138006276a308c0031291183e00188aa880b000c20244cd80061332296c0030a590e2e001838a8c07000c4eb45ff80061caa2f6c0030f7501fe001807e8ba7000ca7c431580060c522e4c00313a9168e001866087ef000c1fb402180060082247c003091d167e0018dbc8b33000c66e4597800637222c0c00319c115fe0018d5e8adb000c504456180064d1a2acc00310a11536001958a8a97000c6d2454380063d5a29dc00312f10fc600183f08a73000ca24452b8006328a28fc0032389142e00187de89ef000c8c544eb80064b32268c0032d51133e00192988997000c76944c9800639a2263c00320791316001959c895f000caa644ad8006553a24ec0031d2d11a600192f288bb000c7c84457800638d2227c0031f8511260018eec882f000c7754407800641aa1fcc00320710fd6001912e87e7000c77243ef80063efa1f1c0031fbd0f86001908687bf000c85643dd8006448a1edc0031dc50f5600187b487a7000c7f043cb800644d21e4c003224d0f060018ef2877f000c89643bd800642d21ddc0031ec50ece0019132875f000c7e343a7800640d21d1c0031e590e860019022873f000c758439d80063aca1cdc00321550e4e0018ee6870f000c88b4385800643421c1c0031c390e060018e1e855b000c156437d80060e0a1bdc00307010de6001909686db000c7af436b800642c21b3c00321e90d96001905086c3000c803435f800642ba1aec0031f810d6e0018f1486af000c81b435580063d721a3c00320bd0cee00190f28667000c7d1431d80063d02185c0031fc50bde001838485cb000c1be42d380064222167c00321150ad60018f3a855f) (ReplayFast.packedGroup 6 0x245c26541218d4e25d43d2864b0dae17a41ce839f04f5047e146812105f2056c126811f0ada18344af864507421e9400a835887430a340ad81210c1a15b44af81770cae14b4102838713a2203427d933082b70a3417c856d02420bac055860d01820e841c384fb051a15b417589010156056c99843a18bd215ac1ea42f985f20a34b09811c85f30a342b682f9051a093408f83a1300d047e1cf811f08ad0e8614681210cae15b4aaa86450dae1eb41d091fe802b06ec00a43a18376183400a424d857e0c72123c7070011004e00983bd0e0e0eca121c31d0c360daa091c26511b50486091824306be04841994243824a047c1ae4123863a0d54091835a848324e429d4233a6620e1a0f5c665046648d20f2c1e50e121bec1de41e5848e0d7a0bfc2410272075c0f58243001204f40f2845f0e1205fa0f2c2410272075c2c087730eda325448780cf21021094020800103c9091e37e83be8483075c09c824084871214120c24304820c7412383608483093412083a2848706941d0824305410a4e2d0829308760e9a1a3c59f080d093e1e386bb078908f6127823d06c908e61b382a104720d1a0bfc33b02fe3cba30dc43f07bd0f261af836b08720f7a1ddc3bb079210fc1d9461582ee132c2cb89c08c0f0bbcaff81768c0b14d443345d5884e07fa13bc8f5029e09dcaad45d3ad2607fa2c8c59103fd174627184f901d50a7e13a82730ef9045608a81db0c9220e416f8859053d0e461c888de8b9f280420d43ed87da01b45b745cb958201b41e3442f97f201b4217411d9d4a0d8a001c00302390bb600182ec8287000c0a142d980060b620dcc003037116e6001860681cb000c0724573800615ca1b4c00306d116a600186388b4f000c437426d800609b2195c003065509c6001827087fb000c1fe439780060e5a2cdc00311fd0c7e001831e8af3000c5f5456780061e72293c0030a4d152e00188d28a8f000c645452b8006320a290c00328b913ee001883c89cf000c49f433180060cc2270c0032c5510960018424898b000cac644c18006390225fc0031365124e00189ae891f000c4fa4489800626c20e8c00303a1120e0018d8888eb000c6f0446d8006376a222c00318b5110e0018d7e885f000c6f4440f80062cea1f6c00318b90f660018d8087af000c6f243cb800637ba1e3c00316710f160018b408773000c58c43b780062d0a1cdc00317b90e560018bd68713000c5ef438780061f721bdc00307ad0d8e0018d2a8673000c698432180062bfa18bc00318850c460018c2e8613000c631430580062b52181c00307b10bfe0018d3485f70c741d182850569098627d8492846308c413081d685bb0b7431342f992be05da0a4c1492d410b9e474807885af1a54259852c856f0c7438183ba8567000c4a5809b084a489a156c75f05aa1d844e1429589960bbc2cb9226841316548d341e583ca585c3b0926083f7000c69641e991da511c37c88c283b30c2419a417f8476093482a41738d4a058e23381fe82571d9c0ba936681eb11e4075d45f03fd03867f681d6805305e40368029174900460088178803b007400187d31add027e001817f1a31007600880030255004600187d3003a03d400881d905ae01b40ff8b971ade2e7c070877b0b0a173ca8b84210b52036447088e3117249cc3cf86b501d61bf417793a5013e20c401440eb800601b45cb87d31ade173c3bd85852a2e238c939879f0d6a038406c80eb013e0c42075c00300da2e5c3e98d6f0b9e1dec2c2951711c649cc3cf86b511ca229407083bd0df2110c1ff8d85280e00a2070c00300da2e5c6b780e1173900760ec80ff00221f4c16b801d08ea00a6001806d172e2e5445e8d6e803b000c014801103b20b5c3cb806d0dd203ac645801d0f960e1a00ec003002201b416b879703b200a437480eb191607a48c2800f003a05cc164816302a907a628786e903d207ec09e817683d304f417540eb81fe05d40f483d1038e170c0cc828101d604f428782eb02ee07ee32b86d281d703fc8bb873929ea27dc29c876302ed00a60ec80ff00220b5c3cb84e3005205d40f483d108ea071c39c86e9033227dc140831102ee035cc0380d48053000c16b87d30022076403680290c4222ec5cb8b952f1e35ba014c00303b200440368c8b05ae138c3cb802902e603ac16441738f960e6a075c1632db203ac3e582ff073503ae37480ff01d603543e5873881d7000c15682eb03f6027c369402983b203fc3ad801103ce29ac8c284db001e158c2bb856901d50046159829503b20b5c0368029079e1d6ca30851f26de1e3c0088797079e1d6ca30851f0d5a0fc4ad691b50aaa33ac474844513a2003c0b1820905dd00a61e793dd0aee066c3c78797255254640089807046900469ee817322ee13440cd8111035e00442478029056e18ac164c00305cd0ade01f833306ca025c7f442b383b21f4c07f80f5079e04dc262835e852b0f3c3ad94610a3e07640ba92ff01fe0e648da428d8006367a0ecc0030fa6076213cc825001e053a075c5f90f9603ac1ca8738847f1aec004421f84520b541bb88130ab2087a114c9df2505084e2c185d5133107fe70181fe841f507c1db84e683ff000c69441fd83ee099a0fcc60d06a907b600181d883bf15a443e41a3903e068a0ebc003060907561af831d08760f7a0bcc00302f1)) (q (ReplayFast.packedGroup 6 0x56e3d6813d032905263d68145828a04fc0ad412f86060b541bd4129851a04bc1754125838606fc98641238bae537405d882d016a10ca072c0e51749046628881fe820f08e411e834706d5040e2a2869b05b901fe268807e81c7140427a8bec81c3099c2bf81d681bf19cc33784de81a32d9c0368316817301b455740a984be0382053c2ef00f2029c31b80a50272273a053c0690029028e152816281431a6c198401380260022033d0bf087e430a02fc17705de25dc46786a70f4a25b2029cb9f00da07ea025cc3700da159a020c5bd0b6e048a00ac04b00a6005402184b30caa10744c580e30846028c053980713121d040dc4015802a014c0258067133602840f1804111aa195c212813d02e602a445389bb0b8a028c4c680b903de06b4903805e8173019c04640a180960054050813d02e50286029804b25160282054c39f0726027438183c08143014c32580a90096005431184c9020626ec19385c3027a02a408180670a7202840ff945f012b0e3c04a40af87ae01b45fa40a9802a012c0bf80530d3a05cc92b868f03fe0aac0504067802a014c0258067015205cc32587d7055602840ff869102fd02a602980a90095019e029804b00ce02a63eb869c80cf012c0b988a7127a014c32b804103c617d400a812f025203440338149137502860ea82fb0a7202a421d8285074d0056025828d015e19040b980530c96028415f839d073e00544dd40a1809602bc0b989c500a6192c1468641014217d40bc81d5073e07fcb1c89bb0376041a057c0530f7a012a029c1870232012c05c80df114e090c0ff8053015e049428b81ec824b02bcc02804a8233014c057804b0952601206fc04b0172010402980af051a60146d088f9090e12a4092890f0d22002402580530952060c057828d05fa046405c8487024a037c128836508be01340ff807305e60c1c1bc831904220d444244187815e05e615f828c824b0afc1f540b9809602bc17a4053815e0a34025864100a6601447c80b92a4e226a08fc5b5084a264a029c04b015e0a3432080a103fe014c4c185a080a702bc029828d009619040508125130618da029c28d0c82012c02981d481af141c1af40af8012012c0ad81a103ca0a2c08f80d701a202bc327978902f2037c173417980120a2c0f2866f0d7a1a5440587450c0205e41b4835f057a061a057c1a1015d047e0d081ff02b60024025811f032a478c38481d48343056c004804b02fe1a4414541798e8205e20cac00906be1684144955305a5060e18e82890569047e0ff804b0c6e168408f8441245210120adc13d0095047e31b800905260752057c04b027a07fc00481d5015e1c241aa40af809607fc00481d5051202a447481e481530f8421d82d28097047c02580a900121af40ad8d85018205e40578751079502be02580090d7a02bc08f81ff0b0a383c1c481cd28d20c7a0bcc5e907a9056e02580090d7e047208fc0a90096002408f819502431f5c2dc40af8096047c090814105d602bc0044121823e012c00486bf0a320472054c04b00120bbc175811f11b602a4090851308a6004c9b782648243012c1758009023e0504057c90103c902a602582ef1296109410b82eb0012047c8f191e10bca59ec054851b0b16072c0a0833d03c902a602582ef23c6017e16c801d0119012e057817700960484726812103fe02bc05482270486056c21f805e82430484057804b023e1464c0387a9093a05dc32b895d086a02a4113811104460ccc18e803f077a0134331833f0c7608ac67686850ff504860258137023d02a605480af02ee1a440eb89c7024102a608f80af01521eb40c181770cae1a6432281cb003a0b6436b91ff02f2066c0de8f370c2d060e05481018fae0232056c51b011902a60ff804b0d02138c35a811f300e146c06e95690b0a238c08091ef24e60af40c38007262a5bda049d24f021d012e0578177023e14b40a0804b0126252c25880ad23c2060c12980a90376202c0d08307011a017403082e509ce46e20c1c6c5030605dc8f0894b00921914296822c830705dc02486570c8a14b402e80610b9d024e0578183012607fa025c04b300d060e33081d502b610ec02fc35b050e0ad2025c05f064e02bc330804b015a07fc0ea82b70876056e1f7828707c102b6057809382ee0cfc348805e8097017c19380af0cc2047c0a081770cae1a6432281110a5a236c024894b23c650c4a98822b04ae10d40a882b70dae20448ff816d0096024c15e8703023a16a406183ae81270ccc1b282a1077a33b4421887a80bf047c0a080af02ee195c34c86450a5a05cc024894b00be478ca1889f10b1a48b4049815b030605b440580ad0371060e02f980682b716c435187410db5017e0b980af02ee195c34c86450962017c091c5c512ad017e08f814102e602bc0bb82b3009214b4091805f02d9048e0bb812302e502be08f85eb015e047c0c184ab094e14640ff815b2466082c4e0844907e610fc1c0420b87060f6c21f841682b7047c0ad81830b2e082c1c386a70956132c120420b895618520c1d8072aaa1eb430a415b8a3604a63eb980682430ae422f40af823e257c0a081210d4e25d43d2864b0dae030424d852d0ee604a413f80af0572075c344820b0ea6109410684ca8253192c29686a710561b5c06089750bd20ae40eb88190d1204a4a2681830f1a) (q (ReplayFast.packedGroup 6 0x6842c8813100da14a43e9876f041a4dcc2c188c111961fc40d382ff02d21d5c2f88181119a01a41c7439d811607fa106c06d064106c6072800b00da0c840d380530fa601b40d882fe83f31f5c00541578fae0392098c00b0fa6105c0fc87d701ca4a1404f819100da138471f955f0ebe002c2c9806d06420d8c209924300720e74434813103ee08340ab41f980da07e40eb8321082e0b0c038831c882f061400541f98016005403681f70642099c0dc81850016141c03981f8882701b439187450f4656ea207c07503f10f5645292c722d90ce62d785c107a9002e036800b06711036206855d05dd103620581770d4e0c642058fed05f2303a205c65713790e062718507070213d402944098432550a202c505015d0fce1a985c887d7195c155829c804b1f143e48025143a0df21f0c4a719810f6e337830c87b3140c06e43d780f212cc0bb43cb84fa366c0ff40a5814a216a1e3cd9b011d0f1635383188783175415882d2877b0a3c1c141ef8a1a11e40f7967287730d243b843a785ba05cc0ff43a38dd613621d0c47905650e7601e9571050a04443b6806a8737162c2ef806900e6068415b92b50ede058a1cac31300110e4e2ea82b109bd07be35081ee871f107c0ff438b8dbe03d218fc01101b20c7a1c4c0f7016d080e10182930cbd0e0e13d82dc8703175426f437984d617540ff42b38baa136a088c1113005022e088808a82130444084422f822208ba0f6c11103d9074608881d0851b0acc14642b185620a32043c08705190226044828c8107020c14640d981b20a321b5c51b05190da6287828c852314541464137826e0a3209ec13d051904d609a828c827f04fc146413b82760a32042c08505190206040828c81f703ec14640fd81fa0a3207fc0ff051903de07b828c819f033c14640d581aa0a3209cc139051903e607c828c826704cc14641158522045214fc36f053d094e0088252867f15bc59041b7867e06da114c4d1045100ae0cd802a86cb17cc291435185e6224a08fc5ab023d01062d880408007000c29043478eb218d2012c4d10999008e011802483770ba4275400b801606ea0a2c5ad02890aae00882aa867f00443714205802208120afc01102bd0cf60088610864f00443f1431f85d23a5218cc01112e90c5e00886d4862b00442ad43138022601a182c0110c1d0bf6008852485f700441c542f98022274217ac01112b10ba600886d085cf10d420d41ff88d607fa16ec46303fd0b4e23281fe8577114c0ff42b988aa07fa15bc40903fd0ad620681fe856714640ff42b18a2607fa043c08703fd0a9e22681fe854b112c0ff4089811207fa149c40b03fd0a3e34381fe851711440ff428988c207fa143c68d03fd0a1622d81fe850711640ff4083810607fa13fc58d03fd09f621581fe84f710a40ff426b8b2a07fa12fd6d90a890946221806d177d09361dc806d157102e605c83048483103c0368ac2847b0f640368bc0847311d40368bf2845b09f41db4227854e120a112c48f00da25aa111c5650911085e25f806d12c108362128834841756549cd42078022104a0f7c01112d9075630185ec839b11a418a41cb8bea14347eb884e837717f4046418583960a32095c5df0376061200ec12b003906f62e0847f056106ee0ba875f2b72164c213851126ce14d42dd918d0afa21ca0dcc69103fd06b60ff851d0519018e03182248343145c0ff418785160022060d4310e7a061c02480c1280247ea060c0490cba54c40c391e303c6004418380c107aa184c34385708183478c0c3865d03c603020c3c1e30cba50c4024953123c616340c34113822605060a0828c830f004439e86130ee905ce017815902e6061c03c85e7005e1cf41ea84f70b6e179c297856102f3274c1e1402f830e05cc01e8011084a05e420c8659279e0e2c2b0852f0bce1e2401797df18360f0c463417982e600f40bc921f0e920656481831282f311640c3910b0a9218cc3c38178830f09acc05858d00221b34363910b02f105ce88580110cba50c48f1858d02e61b1c0bcc73d112105ce8f1803d0cba54c4a18910b0e7a16341ea87871121004600887d703d900064888569000226dc26d81ff02e60aec2b9839282e716fc2de8eb71d7210e432141458b76026c25b40c982fe05da056c0490e8e0ba2008c1790021019e23381ff015a03240338f46819310e42208f44815b119c0a281fe814f0fbc1d3829107bd004600880a70c2a02b2008c0ad0cae00440dc801480231f5c05686570a5a029c06486450d32005401d89bd01020044046822123fe1b5a008c7d700220232064c7d70191051686181451e91032606480ac828b10ec86040c9811a0074064955481831a1c3a040ad82f202b40a282ef02e606b2056c17905de02b40ff91e3034203040bf8194828b05e40c382ea818310e40a240ad82f20bbc05380c107aa1e0c6c580c9015906e604489bc8023004406441ad8e7e081a0c3c0a705060f520c1c4ed00a505ce044801482930e5427f839a81c713d428080e300da11b2053c7ad0bce17a405394310292060c0c3817303fe065421c81a187de0a3c1ef419586d60a3c22741738bd2052400a81730b5e178c09995b70129061e00a813902e5060e053817f92220052053c7ad014d05e609c801482b704fc0f641498bd205240ad9804829305240b9c5e303d9) (ReplayFast.packedGroup 6 0x195418b41318d62077438083be8247017408241218c0a02da086c5910b160b9a081c0910cde061a068c26b05b9033e27784048177002c05d40b58fae004405a81ed01b102fe19f80e8816b02d40dd8158816b02fc05a40c380961bcc26340bf8e7a056205ecf330af502d618285b70b7a0ba42b08315016a17a40bc40b5816a0562003c00b000d02ee1628006816b163c174873d307e12a4175402f81b20bba005c02f0aa2002a037c3a100a501b675c8ebf0df63b0202fc06b022100be017806f03a100be036805f005e0d8a048c1e5001100be2ed800b016a06b405d85df0b22017c05f806f032202f4372861901ca1d2cacd83ff005e030c35a84f70121030e2748471092224b4456841f120a5b6c0ff40bd80da0bfa05dc05f139602ec00580bf0bde01bc03687d30fae0394188832106c656ec17f818b08e25d8c29485830ef2130446883a502860b54462822904020c0205dc05f017902d602f80bf00de01b405a8011002a152c0348139027e02ec22285cb031605940da40bb818613941ae40b5816a1a0c05f80b500da0c84037831102ca017c1b184e500ee16240869328816b075c0fb80bf0842017c005806f00da0c44190836302ca16242ed847109ca0344add81030242048c17780790bfe02d406780bb0e9a599205dc06d06c6176c0378311044607dc0058cc12b36202c39d825d0176086410e832f0a41048e35a88a307fe1d14acd41218b1201a4223810d91521fc40c04103801601b40eb80d12b76177c2c5805f03ee040c09c82ef02ee1a9c3eb8b0e82071a0413340d1817e01b402f836309ca01bc210840111860344340806903f9017e00587d3001602fc02f84ed06d6130c379804b077d03460368311064205942c4881d0301017e05f806f0322017c048c09f00da0c4419087e905fd017e0c88091001617842c8805f01b20dac05f84c300de01b406883ff056a0adc188832100960bfcadd84771162069c460958f074a08a2068c2d32a5612e40b1827b0b8611ec14380cd899e1f02048c00b00be03641b5809109760a140c3409185d203942ee805f0d921b3c35a80d90a5a020c04381330016164405f806f0bea01b40489233019a1d1c08196fb04f602dc29a82db05ee0b943bb878f074a1e7c48e882b021a4a1c2bd816102e251c406889fd0611033617480e50bba1ad4066409185d203942ee86b500be0364296808300d205dc04880cd813e1dec5b8879e812301bc036827306220c840be880b2b75017e00585e106d602fc2fa8011002a039409c86bd00120334276808903ae102c2cb809100be220420640cd80220c3c9198660817f01b4190800b00de01b40c880bf0bbe014c09080cd062104860058291002a02f4099813903de5bc2066c00b0522033404f81530e8a1f5c072858b0a5e17d4036822305fe4d740d382d513220ab40ef80f91df1033600587d701ca01b448c82fe817f0644037800b00da0c4402995bb0522175c05f80e7092d02fe0058157001601b4037831103160bfc48c877923b6027c0d380bf074a0d941b185e108f2048a05fc2d50b3a1534336406f801601bc0c240bd801604841ca406f817a01b41b1819100de002c0bd8591017a17d40fc80e51c7e027c0cd84130bbe054c29e8151017e1704005806d04460bfc30c80530232175443984da817f002c2ef852f03361aec05f85010bea01b42e382ff0c32014c08c848110b63f2a037c0bd023a05ec098800b00da083410b8493034e05a40c882ff0eae055c2f88583017e175c29486bb0ef23bdc3928729019a16940c6818f034621fc94388cd11664fd433392c70dc201bc19240cd8ef217c42c185d70a525f6c066881f102e24bc44e8899064a11cc9fa41918fa6002a0bdc0bd02f601b4add826106c505ee0bd87230a0e02f4098800b2b360ffc0368321034e0d8c0b493f1164905ee0ca809f026202f40bd800b0fae002c2ef858b0bea03942a5877b032200243d0886d0a7906462a5819100da09c412781690b1201cc6794195817a002c0cd819503621e243a582fb2b36054c66041b180da0d8c00585df0b16141c2fa80e50a7a1aec00587450c1a454a0cac0bd026205ee4e581b0817b04c40fc80e50bba02f40ca8943013e05ec0d8c06d0642069cadd807309e506560058593017a141c0fc80e5026201b43918227032a027c9af8347104607dc3b887c30c3e18b4448868107aa0c820cac1f9017a1c8c1138507026205ec1a38507001601b40fb819500720c840d880730a1a1cca1a3c00b03ae08bc20742278016141c15f819282f7002c05e81f9026214bc0a983a90336002c2c985e1044606c428684790e860f9205ec00b071e105c0d0859103f20394098806d0fa6104c05e83ff056a0a4c0bd820d0b0622c446088cb250e1fc411181a705fe1d5cb7f943727ea075c1d2872d00a2159c101c873074105ee00587d300da05ec40f8823250e23144588579045905ee9a6809e817b04c40fc80e500161f4c1c78417082602f4294806d0406027c27081912f5a002c2f081a10bba207c41489290f3e1ad49a884b700a611bc2f7848c817b01b400a80bd00d245243bc83b702f6089a101c19b001606842c883bd0bc2080c36486cf068e088c2a242038aa612dc267847b0f820a1c1014417856e566a209c06d2b750e3e1c7806d0e8a56ea1c7c7230016)))) (q (q (ReplayFast.packedGroup 6 0x50c466081f703ae0304072830700b2016c0c287d3000e0b043b884e900c209041f6842f00c70ec42ab4061804e50c40fb81d700b2078c32e804919820304072830700b6001c1608185035a1f4c03081690a7e0f9c441815127c605f2030c5d5084a019202dc185035a1f4c212805b00c61864030832103f60d142ea81a700cb1d7c40a8d55051e1d840de80f909b5018621282c1069a0d0412080b9049a1754995875f102a027c6aa828f0d36156202cc027286207dc3e980c101ca075c16180590ee2016c030861900c70d8c1a685ca80c350c40eb82c300b21d1432e8049198209fc212809b00c20c840fd8071068a046439981a707d2022a030d431069a0d04120824d0256074202dc2ff069a08b202cc7d301820394a18850101c60d8c2e5823903a209640958250804f0194013809f03ee0164030818503ae1f5c3e980e500b60b04034834d01724cac116405b86420c4417f806300b501a616082a080c7083c2ea8b4680c3019402c81d103ee075c15b865d00920434013809f084a026c3e98061064256ec17f85830d6e069c3af817500d249840ec406183ee075c161817b069a0a8202cc0650cba0124086802703ee109404d8059061a19d4339866f0ce21f5c3e99281078e075c07280630c1a0182031c09f030a016c160845e80b70c841888567041e0bfa02cc65d00920b9c3a281f703ae1a0c02c822f2dc5016602d806503ee012406c836b03ae044c0478059020d016e03281f70cba012417381d7021a109404d805b1e6a25540314065809219740f181ed011a01dc173806501f603dc40540659b1a0b643ad804903ee01dc04681d703da0364013842501360f1c032847d033202cc0ef807502ea07041c8818b1e86427c11d905280eb026c930807480cb012404d81f7084a01dc1e3808d03ae078c3f68867015a0884032807580ea3cd2056c049013607dc2128077078e197417385e503da036401383c30402050203bc1f703da023416c875b015a078c024865d04120a3415b81d701b2009c212809b028255c404182a700ee0884433817508fa02cc46f8106815b012432e8209084a026c0df920d00d101de024809b0af60f1c15340758092026c44440698eea0a942bd40618a0e157a028c2eb0156044a013c051004e01a40fb84250092197404d81e300c201d40f685e1021a4c740e8819b25be171c23d84a102260424415924e80eb06840f6406183ae0b0c03a831c80a307dc013822f0572012404580550742005c0f181d705860744015804b0de60e048634027804e014202dc055011d0146034842501360144252849906d6171c0cd808c80a3036402d8140804f04dc06c8069084a012432e809b03c601442d9819b033a1d1c6b8802700c21b24046810d105615ea028c069084a012404d81e3244e01dc056805106fa189c16d8389025d0146139854f00a20b640e18e9c815b1094024865d0136078c07d805d01fa0cc413a81d310ea1f0203bc0d900d21094024865d0136078c03b80fb00ba018405682750db20234086857a815b109404d922705d501de212809b00d2489c06c804905d609cc2a782db00a20fc474e852680b704cc212809b00d201dc0fb80d9027e02b491381f50092078c02d80ed04e603a405b87cb00a103b631396fb0531016e212809b009219740f1808300ae016c17385e51406171a056c0d9009219740f1819b0e8e35c4041805700b61b2417386d92372023203bc13f00ee1094024865d03c602b43a3805700b603b2056c1f701b210940fa81e30136012403480770bca02b491381d281db03640f18d710d922802056c36925be11e490a874680ef036403484250092197404d81e305ce55c414680830e8e02b40e9967330620e1a034c1f7084a012432e809b03c616c43bb85c50f1e1a6c03b82b704f6071c06c828d1b160fac0fe8591030a075c076828f0af607fc1e5816100d204ccb7d91b7016e1d8416d82e5074a06ec0ca820d042e0d341a0824c842f254c11681710b064d0a106c2ff06220c8410695ba832b075c160819505fe0c44190820d834e160cac783452e0d06ee0dd856705820d349a1934b0b0605c20e3c1c70cba078c34d807704f617142d881f7084a012404d81fd0b2203b414783cb073907f63c4878f070d072e28484f5015d071e03b87890f1e06841c34077838e07dc2e2865d00920b9c0eb81e30f221e243c781fd0d520e1c0e5820d034a01d403b836b048206ec276910c841b078c3c8865d00920b9c0e381fd0d5217143c4878f0d360e1c0e5867503ee075c0ef804b1e9608ec82d41fd8f121e3c2e281e30b620e1c2c980ed0e8a1dd20e3c1f70b8a197402482e703ae026c3c781e30d361a0c21281fd04e60ddc0ef880b00ae01540e38875032242e20fec1f7045e07f2100c4a705d507f62e2865d03c61a6c3c9865d00920b9c0f180d9084a04ccb7d880b0862015c50041f98b2202320f7d24f020905260c090bd009617549d3811c8017002c0a441c9801607220f2c00b05bd077e00582c88377002c4cb41b58016169a0d8c00b110d068e005832a832b002c29841918016166a0c7c00b0c5d06360058cb0818f002c063418b8016151a0c0c00b0a55032e00580ca82fb002c5ca417b80162ad20bcc00b158d05c60058bfc82d3002c5d34165801630020a9c00b174105460058b628287) (q (ReplayFast.packedGroup 6 0x87cbb3403580d2061405880c100160f5c04580f500ea012c0c8803500ef42f48a081df0e1606e48a140758fa601a605880c100160f5c04580af00be1b3c364852d017e17e436c80750b7a0314406814100d209ec14282830af6023433f8175190101d605f85f9015e02c402f80c1093e12c400583d701161b3c364852d0036033c0ef80e300ea01da071c3751825033e05880c1001602240dc8266818303040dc80cf015e54ac04580b100be1b3c364852d017e006c05780cf0162017c05f85f90a5a030436486cf1056029c135876f214602340718087051612542a18867038a0a744fc40e383860502067c0c1015e029ca95808b01ea02c402f86cf0d9214b424385f50bc2164425c8185105611f404a810f028201a4043828b03be02dc2bd8761029a033c3e98302819f1f342a681488183008c045c0b1015e022c2f085910182029c25c85c308f2082c05283828183022c1a780af0162017c24f82b50016022c2c885e12b2a1b3c364852d0742175407e81330b9207fc3a3866f0f19022e04583a101fe0232045c0b1015e0294045808902c6002c74483d6811702bc05881d70182002c25d808b0131030605780b1014a05dc9b78fec817f0e1c18f80b505d21cfc19c40b984ea027a059c66f013102962aa82cd0cde0dfc04c80a5097502c605780b1004602bc05880b305f2026410286a1074205dc07c8cea816702bc25d82ef05d603a446d890100d102c600880e50d7a002432582ab019102be06c8139002902b615e8006814f16b42dd84b880d70d4401c832d0a8601ac405405f80be12ea052c00b118d026e18780a7087212ba04acd9b249e0502045c26b0779020604b811480fb09cc04f40779d723aec37f8ec080eb14cc3b7828f09aa1512039c39701ea02ba02bc057011501a6044814080cb1b6436e406382f60d0c0be40478fda048a021c00b01c1009e013800b05760ae40704027808e010c013804700c64e54021800b05de04ec07040638016168a013c00b0b46009a02fc00b05dd010e32a83e0806b0ddc1bd402785de01e402180a4803b0154084400b8cba0124005801d004e33041b58007058a00d202dc07302f500d62718192804f0074271800b004e016c0d08119035a50c43e980e5006a0b140c9403585fe0d8c30c81fa803b197400585f5004e016c8fd809b0c1200740e8806300be54440cb8065056e06e49008f8b00690196005802700c6017ca888019003a012432e8cc10222141c1c6839b02f5017e031801d001601243e9876f0ed60194283817b00e6017c1c6406580c6002c00e81d10c121974024810d0bea009c02d809b03c60adc1e58221240201942bd8175006901962ea80be80c7009c0ac403583464422011c1310d621c2c38183b2803b002c304865d0092043401391fb003a096c09c808919820b9c01180350c5a019201ac8910e6a097a011c00b003a04cc32e8049004e47ec0448cc1004646dc12a825b0fa61d74379867e80471974024802723f6002c00e808905ce3304040813904aa096c3e981850c1204342fa809b03c615dc2ba87750e6a018c42a842d0cee0644025802306060dec19a874706e6489a011c3370346440a00ec00b0fa6061401391fb003a095c058876d0ede544401181a303220c0c096401d801618243e98185004e47ec32e8049021a078c00e837919820b9c06c9673053a00d421692811426099201ac32d10aa1cd47c5950b06060bb404f81b51ed605f200ec02713a6002c3048185004e1974024810d0136078c01a81ff19820364089801d10561d64032c6c900c500d600581850cba0124086809b006a044c1548186806b15d400ec5f50125002e005802700b60e1a005c0490cba007401391fb03c61d6c01a876f001601a40d19109053a016628f808c806b012432e8209004e47ec3ad81e10bf200743ba9401016217940f695092a1603644ca928d00c5002e013805b0cba47ec00e800b03c61dbc04681e10bf200d438d973523aa550c10d94070a82065c38c4035813e0cb4a0681a3034a0cec1b3838508820b2c0d8837909e208f200ec1e30136009c8fd800b003a012432e8209006a1dbc046876b03460994032811b0bf602dca8381c107ee0162032c5fb003205bca834035811a012432e8209004e016c8fd809b0bf60e1c0f0875b0eea5004252849927190076013805b070e012432e802700b608243af800b23f6026c2fc808d02ea007403280350af501a62858273053e0f3403e406582ea17ec0f6828d06d20e1c3af82090f0a102405e400b82b6009c8fd825500b6002c046806503460cea032d543070d002e01391fb00160f64044400b80ca009c196806900160d240bc84ff0b9501a60248069019e4a540884069804e0adc0ac406583da197401391fb04b6016c02481e30112330417383870a0613b488782090eb61dd4057849f0e6a0e8c216885480c7040c25e847b04bd016e05a80c080b3062c0964027800e01640f68059011a009c060865d009250c4660805900b6327c1c3802728621d1432e8049198209fc92a405b83ee04740eb82c100b61edc1c3405b80b613f41af406187e2027a02dc42503c605943ad835f012a175407f83fb1aa9016601380c103ee03940eb865d00923304a1881e3060e1f4c02c818500b601841b185cb047209b4160806280c3078c32e8049004e) (ReplayFast.packedGroup 6 0x364c00583d6801b00ac0018021020a003400e9595003201dc28385090f9603742c8802480375654337801700361bbc7c18029234a051403c40298bc2037200dc0290f96006a00ec0770032000c28384f5002e03d41128381021600840e1801b050e0a3c01a4019802a000c03b850709ea142400b848700fa0184024801901ea0e04084801d001a09f4039859105a60adc3b785428093005c005829d0975006600180770cde00548da847901721bbc030807d03ce005c00c8021009217840f64019800602ec28385d5002e0e84082805d00aa005c0018a5d03f20062030c01500fa02e40f3800300ee141c00b80db054602ec036866f0dde46d437b83a10baa011c03087c9073e07e42bd4061800601dc283801700c2080a036c0030176141c27a8509002e121c07a806d070201cc08485f50b221db492740618296018200ac077002e02041e2801511d2024200ac081078a000c283801709760adcab8801481030324040817f00f1020600182f5002a22dc1c0407f802e0d7a03bc017000602ec1af40758b220b72009c7d7002501ae050809e804b009404f40698426027a032c07f013d017e1a98180803f007c04f40598a3e027a028d285013d0126b87809e808b134404f4041a5fe027a01dd2bf013d00d634d809e805f067404f402b833e027a014c78f013d00860cd809e80370df404f40198bf2567a00bc60d002707b4001400fa96e0c32001c00f00060dac14684e3027e0064013801700261a0c0eb81f7016a039400d86b507d6008406e8585252e016404f40218032005c001828d00261a0c0eb836b03ee02d41c3401b848e090a009c0170032000c013813d026e04fc0078369051a138c243824306da113c18583dd087a10dc0658097009a20043fe8803108e1fdc8ef880510ba004c17582cf0d6a4944078826f0d3e1fba009c805009a025c14e801326de101c11b8537058e084407783ad111d005e00c8003004e04dc09f813d001e0da4146823103664dbc00b82430afe113c18583f901020f7200cc003027e005200bc2430e020eea007c00306d2006435a868106d6138c14682e901ca02cc00b800f01ba55ac47389070e1a012c2fc88e324e6077c06c852d0d92192c24d84ab004e20ac34488190a660194406876f01c60d6439090a303660dc40a981f7013e49b4196400f801e039200cc01b004200a402297690636000c1b4828d0d121dcc3b684c502aa00640a380bc8053000c1b4801701b2006c01082eb1aa6194414681f7061a18943388003004e21a406c82eb06d60e1c01492bf011900a6aa482808043005c017401b8006005c01380d9067a1cfc05a40178d02000c146836b09c6004407280ad0d7a003e38a890b256655ac06e4003815e000c007801b0bc201d432a80170de60c9c5098f83022e002c0998230802f003c057801b0bc201d424f86550bea14b400b96f1274e03e40998569085a00840bb81d501c21a9c9ef869b0ede0ed2010c0150015005e011801b0bc202bc03b80030c1601d40c285f5001e14b401a876f0eda005c0a0803d2ae214bc1e3825b02ee0d4403586a7012609cc196879511f9005e32a85f50a5a522c173852f012a05b408782070156002c0bb400f800602fc0078003015e00d42f081850972064423c86f30096060cbc0400f800602bc00d8185060600d425d952b001e005c2fa80a70bc219a40bb80e30b8611e41b780210ed205ac305806911de025401c808e80431b3c36480cd01860cb200dc003017d005e00180bf015e028c25d83eb2a56000c0c2837b06060bdc19482e1015e178425c847d014654ac053947b030a17d4296860b00d2025401d80b6801f02bc25d8003006a024c0bb80a304a6178405f4003815e01dc045818500060f3c1e88028800702bc04580030bf214b401a800f0036026c02f86c90d9e002c25882e70db205dc2e481d50a5e45dc00b88fd04f207843c5817505e219ea00dc5f90f1e05740cd851f0036024c47d82950082014200dc05f0d9e489c29782e6801f02bc0018035001e00f4024841503aa0504177817705560272001c0af0a5a12ec01a800302ee024c367952b0d4e026436c808b0042003c0a780b102ee14b435386d9001e053c00d814125fe021472783db01510086057852d097600d4001817701261b3ca9586a70132006c36c808b004209dc39c80a526de02a2010c099015e00d425d800302ee024ca95808b0a5a008401580b18266027204cc0af006a12ec00181770126029ca95808b0bf201dc1e783d10cd217840144003815e12ec1f5800301160f4428f80af00ee06140144003815e028c25d83eb011614b4001803b02660262051c5b3036e1a5a04cd6fb10c9000e045851f015e54ac25d80770282005407f81bf030a08cc04c80a50732000c051409d8a5a017c36786c90db21e3ca30809d039a02c434b829d06f902c60bb80e107b60dfc171961c813b1e3c296805f0d9e1b2436c94610bf212c424f800b02ee038404e837f27be1dbca26409b802a010602084bb05de01d49f9865d0bca0b9a020c09302ee195c10280412661024e35383eb0632050c04d408b8fa6023203bc01105d2017a03ac2eb09a6017a034c0af0282182c0494035815e02c4296805f0d9e022c07a80c100160f5c15a84b1093e01a42fa8185006a1f4c025819100ee0dec07183030a6a))) (q (ReplayFast.packedGroup 6 0x21c1fd826b0ba61db4000401f803a005c15984810b76175400880d5006e0de4135876f0eda13544334017803203fc0a8400f89ba137c00b85f7003e003c3268338801f15dc2b1864b001d007e06f830c803b023400dc00902ad006600480e5035e040200bc56912c5002600686bb0012003400c84f90a02138c01a8797002e04cc00e80290726010c325801a803b003400c84e900a5005e006801d006a006428084f90b2213a400b8797003e002c1e08052803f00f432580e0803b003400c85010f2e13a409c802f003a03843258021005a014a00cc00d0d7600243cb801f00321a8401c86ee803300d400c86530caa192cacd81530046001c0068025052206b40f48052803300640c4800d000e00ac0a885d90d7605ec01c887702d24d3c41692732e2500e63e9803480330034003879700321a9c318801f006a00ac0a8817b07722e3c19687d300d500d6046802b800e00ac0128184805703743cb85fd070e003484a802b0eb6016401d86df001a1aec0938005001100ae003800d0eb613f42ec86bb058a50ac4739095120e00aa019c5cd001900ae015871080631edc02f97f4805b003427c850109c618b423f85d10566006c1bf812880571b7c01d4015804a001a002c02b007218fc0198245000a00b438082a3002a0ebc1ae802707de076c41b920f042a11749b782b1087e04fc1ad402d812e0792002c03f027e00ac01f8027026e0014016843f07c500b601f8137055d001601582a300661c0401c8245007e009c09b80450c7e0ac49b7802d1e223c6c01881e5000a07aa016c63f125600b441f87f9006a01ec0278f76808b1a047918fe71fd63dfc44b818c807f011400a813307a500e600a803907d60d5a01cc13f008900ce1f5836100560a8c01980151f4e00e409f8f12807300ac01982a3002a3e9c0138fa5087e092c429804d026e3de2019c01506be00cc31f83eb00561a04013857f063a090c1ef889703c900ce31f802b0066025c0f28249054100ce00a803f026a0d7a00ac70b002a00cc353804700720f7a023c033008b1a041f580e080671c1400440158e161c142718045002a06a44808fd9018e23a47d44015802a0114382870b0c7a10e40198fa90536403427181a90d020ffc0b180830112075c3f38296808b00ac151870b0c7a10e41998033802a122c019840323ae032a021c5d500e900e60218655003100d664c81e4805f08fc00640298caa559400d80ea804b05ec012841103d9009600a802503ae0d340224025858a012407280470d02009400680290bb21aec12c877903da164c0088039006a1c8c3cc8927119200ba01ad2430eea1d7401a4039902a05f201ac1f70a86551c01c8262805f05f403481528053536c1d595ce804b012407281ed065a0d24b208885234249cc0f9802516a60032012c0e50fa617d40148171004a00243cd85df29b600d4391802f2a21011e02480e5002a0b1402387150d760032023c17b121a223402383230659011e02a8015008e01440e8405583da0b1400a8063214101263eb81ec808f07b416287d701ca244c006404583da0b1485040118022005c072400180020e9a021c00102e500f60008606806f00046d140358002278a015c001062500a6000818e804b00046a4402180025f0a00fc0012bf9007600095f680370004abc401980021b4a00bc001062608d200ac5010019004e000894e801b000408e4003800e0d240bd4001800602ec000800d002e1ac2000c00303da0d3c2f080130002005c23c84b9001600541f98017002659cc3e98116802b17840099673002a059c00b8479097200f4000801909ae002c006801b0f96284c054401b8bc2005c009847909720004b3986cf007a04340b386c900060114415801d00fa55cc00d401d8242041200cc0010d921b3caca8017039e045c00f87cb00c9005600080170026178423c84b90016003400a86790461005600080132ce61b243e986ee802700040068017000602ec009804300cd004e00080130006005406d80190fa61bcc0b381108033004c2f080150002003400b85910032002c15481450d2e0e0c9a8820a8033004c2c880150002034c06d800d002e000c134801d1bea135c03a82d7052620ac00c401d802a09a4006801707421bc433c80a8803317dc02389b72421004e0018013017601fa009c013070e1d6c262800101a6036c00680170006141c28481cb0baa0e84135837907fa26dc00c401b83a2000a00cc86703dd000600b800d030e00649458019002e000c15f800d0966019c01b84b505f200041e484c90c4614e42568693003a17548dd87c500350076006801701a1000600c801700060afc00684b300ce00dc25184b505fa057c08f80010d46006e8ae891a8033003400b8187002e000c00a820502ee24042cc4015801a005c011400d802a005c001801903ae00341908071034a0d2c1a2832d0ede069c399850703920e8407a81d12b260492006c0030032075c1618015001a005c1af800303ae0074161801709ea141c00d822d04820e2c0d5401d869a2a6200dc0030fa607b200cc0150372000c283801700b60d5200ac0030176000c00c81b90006075c1618013098a0054117828b0eda0e7c2bd803900ad006600b80d6802b000c1178288801b000c03b850709ea005c0378003002a007400c80770a12005c00d800d1f06) (q (ReplayFast.packedGroup 3 0x9c0024007800e037401988e1250e002c025803102d1001e046804101ba002c00a80ff0096010402980e7000d0036158800080171f3c004c00901c9001e168800c800752b40034001800e009400480e50f9e002400e818500020394008800300160016aba800d01ba51140a940038006001407482ef00f204e4b978230800b0034000800309f200440ee835f0e0200140bb80d50272004c1188a132295000e0048001002e039400186ab001d000e006800109f2005c00c84c30ede08ac008833b07ea0f4c07988071076000c17981f706ae191c0f8400380060cb2000c009003a005c15985bb0baa039400f852d0282) (ReplayFast.packedGroup 1 0x3603740bd80010066161c47292c7000605f2000c011001200540038001001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37466 : (runProg 6 (evenMask 217) (s37466,get4 s37466 0) p37466).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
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
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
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
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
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
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h30 h56 h64 h74 h76 h78 h80 h87 h88 h92 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37466 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3375,Z7421,(R u1 Z3 1)⟩,⟨Z926,Z4584,Z926,Z926⟩,⟨Z1742,(R Z5186 u78 78),Z1742,Z1742⟩,⟨(R Z2457 u16 16),Z5822,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z173,Z3613,(R Z7593 u92 92),Z173⟩,⟨(R Z1094 u87 87),(R (R Z4825 u23 23) u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u109 Z1931 109),(R (R Z5333 u23 23) u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2628,(R Z6364 u92 92),Z2628,Z2628⟩⟩,⟨⟨Z341,Z3823,(R Z7744 u92 92),Z341⟩,⟨Z1338,(R (R (R Z4970 u23 23) u76 76) u87 87),Z1338,Z1338⟩,⟨(R u56 Z2065 56),(R (R Z5516 u23 23) u87 87),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u56 Z2847 56),Z6640,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R (R Z587 u10 10) u16 16),Z4214,(R (R Z587 u10 10) u16 16),(R (R Z587 u10 10) u16 16)⟩,⟨Z1515,(R Z5079 u78 78),Z1515,Z1515⟩,⟨(R u43 Z2244 43),Z5665,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u45 Z3121 45),Z6933,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3452,Z7442,(R u65 Z30 65)⟩,⟨(R Z983 u87 87),(R (R Z4733 u76 76) u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u43 Z1789 43),Z5213,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2509 113),Z6000,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3652,(R (R Z7646 u88 88) u92 92),(R u65 Z221 65)⟩,⟨Z1130,Z4876,Z1130,Z1130⟩,⟨Z1976,Z5371,Z1976,Z1976⟩,⟨(R u113 Z2708 113),Z6428,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z366,Z3875,(R Z7776 u30 30),Z366⟩,⟨Z1371,(R Z4997 u76 76),Z1371,Z1371⟩,⟨(R Z2099 u120 120),(R (R Z5536 u23 23) u87 87),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z2942,Z6742,Z2942,Z2942⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4372 u23 23) u87 87),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1570 u78 78),(R (R (R Z5109 u23 23) u78 78) u87 87),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u45 Z2308 45),Z5697,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3183 u30 30),(R (R Z6972 u88 88) u92 92),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3496,Z7463,(R u65 Z67 65)⟩,⟨Z1000,(R Z4761 u78 78),Z1000,Z1000⟩,⟨Z1856,Z5247,Z1856,Z1856⟩,⟨(R u49 Z2527 49),(R Z6124 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z263,Z3707,(R Z7668 u88 88),Z263⟩,⟨(R u56 Z1219 56),(R (R Z4913 u76 76) u78 78),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1995,Z5417,Z1995,Z1995⟩,⟨Z2754,(R Z6482 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R Z402 u88 88),Z4004,Z7805,(R Z402 u88 88)⟩,⟨Z1418,(R Z5019 u76 76),Z1418,Z1418⟩,⟨Z2198,(R (R Z5559 u23 23) u87 87),Z2198,Z2198⟩,⟨(R u124 Z2986 124),(R (R Z6820 u30 30) u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4401 u23 23) u87 87),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1599,(R Z5131 u78 78),Z1599,Z1599⟩,⟨(R u109 Z2325 109),Z5736,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3236 u64 64),(R Z7003 u30 30),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3557,(R Z7523 u92 92),(R u65 Z127 65)⟩,⟨(R Z1038 u88 88),Z4797,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1883,Z5275,Z1883,Z1883⟩,⟨Z2575,Z6308,Z2575,Z2575⟩⟩,⟨⟨(R Z297 u78 78),Z3758,(R Z7703 u30 30),(R Z297 u78 78)⟩,⟨Z1292,(R Z4942 u76 76),Z1292,Z1292⟩,⟨Z2048,Z5453,Z2048,Z2048⟩,⟨(R u56 Z2789 56),(R Z6572 u30 30),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z512,(R (R (R Z4135 u23 23) u78 78) u87 87),Z512,Z512⟩,⟨Z1494,(R Z5057 u78 78),Z1494,Z1494⟩,⟨(R u107 Z2227 107),Z5597,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3037 107),(R Z6852 u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4514,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z5156 u78 78),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u109 Z2357 109),Z5767,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3318,(R Z7139 u30 30),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3388,(R Z7428 u88 88),(R u1 Z12 1)⟩,⟨Z932,Z4617,Z932,Z932⟩,⟨Z1768,Z5197,Z1768,Z1768⟩,⟨(R u128 (R u80 Z2477 80) 128),Z5852,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨Z186,Z3617,(R Z7599 u30 30),Z186⟩,⟨Z1099,Z4844,Z1099,Z1099⟩,⟨Z1950,(R (R Z5339 u23 23) u87 87),Z1950,Z1950⟩,⟨(R u124 Z2663 124),Z6376,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z349 u87 87),Z3830,(R Z7754 u92 92),(R Z349 u87 87)⟩,⟨Z1342,(R (R (R Z4974 u23 23) u76 76) u87 87),Z1342,Z1342⟩,⟨(R u56 Z2069 56),(R (R Z5522 u23 23) u87 87),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u56 Z2856 56),Z6676,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z618,Z4236,Z618,Z618⟩,⟨Z1546,(R Z5086 u78 78),Z1546,Z1546⟩,⟨(R u43 Z2251 43),Z5671,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3141 109),(R Z6937 u30 30),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨Z35,Z3458,(R Z7447 u92 92),Z35⟩,⟨(R Z988 u87 87),(R Z4740 u76 76),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u107 Z1818 107),(R (R Z5222 u23 23) u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2513 113),Z6016,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3660,(R (R Z7650 u88 88) u92 92),(R u65 Z231 65)⟩,⟨Z1140,Z4896,Z1140,Z1140⟩,⟨Z1982,Z5377,Z1982,Z1982⟩,⟨(R u113 Z2718 113),Z6438,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3879,(R Z7782 u30 30),(R Z378 u16 16)⟩,⟨Z1399,(R Z5003 u76 76),Z1399,Z1399⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5542 u23 23) u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2963,Z6782,Z2963,Z2963⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4376 u23 23) u87 87),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1575,(R Z5115 u78 78),Z1575,Z1575⟩,⟨(R u45 Z2312 45),Z5708,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u128 Z3195 128),(R Z6978 u88 88),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3503,Z7477,(R u65 Z71 65)⟩,⟨Z1004,Z4768,Z1004,Z1004⟩,⟨Z1864,Z5258,Z1864,Z1864⟩,⟨(R u49 Z2532 49),Z6140,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z270,Z3713,(R Z7678 u88 88),Z270⟩,⟨Z1254,(R (R Z4919 u76 76) u78 78),Z1254,Z1254⟩,⟨Z2020,(R (R Z5421 u23 23) u87 87),Z2020,Z2020⟩,⟨Z2770,(R Z6500 u30 30),Z2770,Z2770⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R (R Z4065 u23 23) u76 76) u87 87),Z7819,(R u74 (R u65 Z437 65) 74)⟩,⟨Z1425,(R Z5024 u76 76),Z1425,Z1425⟩,⟨Z2202,(R (R Z5565 u23 23) u87 87),Z2202,Z2202⟩,⟨Z2990,(R Z6824 u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u80 Z811 80),(R (R Z4414 u23 23) u87 87),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1605,(R Z5138 u78 78),Z1605,Z1605⟩,⟨Z2329,Z5742,Z2329,Z2329⟩,⟨(R u128 Z3242 128),(R Z7007 u30 30),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨Z141,Z3574,(R Z7531 u30 30),Z141⟩,⟨Z1042,Z4802,Z1042,Z1042⟩,⟨Z1887,Z5291,Z1887,Z1887⟩,⟨(R u49 Z2588 49),(R Z6316 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z309,Z3762,Z7725,Z309⟩,⟨Z1301,(R Z4947 u76 76),Z1301,Z1301⟩,⟨(R u56 Z2052 56),Z5479,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z2827,(R Z6580 u30 30),Z2827,Z2827⟩⟩,⟨⟨(R u43 Z522 43),(R Z4152 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1499,(R Z5062 u78 78),Z1499,Z1499⟩,⟨(R u107 Z2232 107),Z5624,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3045 107),Z6858,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4549,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5163 u78 78),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2363 109),Z5773,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3325,Z7160,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3399,(R Z7434 u92 92),(R u65 Z21 65)⟩,⟨(R Z957 u23 23),Z4648,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1774,Z5201,Z1774,Z1774⟩,⟨(R u49 Z2491 49),Z5960,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z192 u76 76),Z3633,(R Z7603 u30 30),(R Z192 u76 76)⟩,⟨Z1107,Z4851,Z1107,Z1107⟩,⟨Z1964,Z5355,Z1964,Z1964⟩,⟨(R u124 Z2674 124),Z6406,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z353,Z3843,(R Z7761 u92 92),Z353⟩,⟨(R u74 Z1353 74),(R Z4982 u76 76),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2080,(R (R Z5526 u23 23) u87 87),Z2080,Z2080⟩,⟨(R (R u56 Z2864 56) u64 64),Z6713,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4260 u23 23) u87 87),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1552,(R Z5101 u78 78),Z1552,Z1552⟩,⟨(R u107 Z2273 107),Z5679,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3150 109),(R Z6950 u30 30),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3464,(R Z7451 u92 92),(R u1 Z41 1)⟩,⟨Z992,(R Z4752 u78 78),Z992,Z992⟩,⟨(R u107 Z1830 107),(R (R Z5226 u23 23) u87 87),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2517 113),Z6050,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3672,(R (R Z7655 u30 30) u88 88),(R u65 Z239 65)⟩,⟨(R Z1144 u88 88),(R (R Z4905 u76 76) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1986,Z5389,Z1986,Z1986⟩,⟨(R u113 Z2726 113),(R (R Z6458 u30 30) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z383,Z3883,(R Z7787 u30 30),Z383⟩,⟨(R Z1408 u92 92),(R Z5007 u76 76),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5546 u23 23) u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2970 u60 60),Z6788,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4382 u23 23) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1582,(R Z5119 u78 78),Z1582,Z1582⟩,⟨(R u109 Z2316 109),Z5712,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u128 Z3200 128),Z6988,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3521,(R (R Z7503 u30 30) u88 88),(R u1 Z92 1)⟩,⟨Z1008,Z4782,Z1008,Z1008⟩,⟨Z1873,Z5262,Z1873,Z1873⟩,⟨(R u113 Z2552 113),Z6156,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z277,Z3722,(R (R Z7688 u30 30) u92 92),Z277⟩,⟨Z1276,(R Z4925 u76 76),Z1276,Z1276⟩,⟨Z2029,(R (R Z5425 u23 23) u87 87),Z2029,Z2029⟩,⟨Z2780,(R (R Z6534 u30 30) u92 92),Z2780,Z2780⟩⟩,⟨⟨(R u74 Z495 74),(R Z4076 u76 76),Z7837,(R u74 Z495 74)⟩,⟨(R Z1437 u60 60),(R Z5035 u76 76),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u43 Z2214 43),(R (R Z5572 u23 23) u87 87),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2999,(R Z6840 u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),Z4466,(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,⟨Z1617,(R Z5143 u78 78),Z1617,Z1617⟩,⟨(R u45 Z2333 45),Z5754,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u128 Z3294 128),Z7071,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨Z158,Z3581,(R (R Z7568 u88 88) u92 92),Z158⟩,⟨(R Z1068 u23 23),(R (R Z4813 u23 23) u87 87),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u45 Z1892 45),Z5312,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2603 113),Z6332,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3767,(R (R Z7734 u30 30) u92 92),(R Z323 u23 23)⟩,⟨Z1306,(R Z4959 u76 76),Z1306,Z1306⟩,⟨(R u56 Z2057 56),Z5494,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z6588 u30 30),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4170 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1504,(R Z5067 u78 78),Z1504,Z1504⟩,⟨(R u107 Z2236 107),Z5642,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u128 (R u124 Z3090 124) 128),Z6870,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨Z905,Z4560,Z905,Z905⟩,⟨Z1678,(R Z5170 u78 78),Z1678,Z1678⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5788,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3339,(R Z7401 u92 92),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3434,Z7438,(R u65 Z25 65)⟩,⟨Z970,Z4704,Z970,Z970⟩,⟨Z1780,(R (R Z5208 u23 23) u87 87),Z1780,Z1780⟩,⟨(R u49 Z2505 49),(R Z5984 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3642,(R Z7639 u88 88),(R u1 Z199 1)⟩,⟨Z1126,Z4860,Z1126,Z1126⟩,⟨Z1970,Z5362,Z1970,Z1970⟩,⟨(R u49 Z2688 49),Z6418,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z359,Z3866,(R Z7771 u30 30),Z359⟩,⟨Z1362,(R Z4992 u76 76),Z1362,Z1362⟩,⟨Z2088,(R (R Z5532 u23 23) u87 87),Z2088,Z2088⟩,⟨(R u49 Z2902 49),Z6727,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 Z659 109),Z4325,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1563,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1563,Z1563⟩,⟨(R u45 Z2300 45),Z5688,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3179 u64 64),(R Z6961 u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3489,(R Z7456 u30 30),(R u74 (R u65 Z63 65) 74)⟩,⟨Z996,(R Z4756 u78 78),Z996,Z996⟩,⟨Z1849,(R (R Z5230 u23 23) u87 87),Z1849,Z1849⟩,⟨Z2522,Z6072,Z2522,Z2522⟩⟩,⟨⟨Z257,Z3680,(R Z7662 u88 88),Z257⟩,⟨(R u56 Z1214 56),(R (R Z4909 u76 76) u78 78),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1991,Z5398,Z1991,Z1991⟩,⟨(R u56 Z2745 56),(R Z6470 u88 88),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u80 Z390 80),Z3906,Z7797,(R u80 Z390 80)⟩,⟨Z1412,(R Z5013 u76 76),Z1412,Z1412⟩,⟨Z2172,(R (R Z5553 u23 23) u87 87),Z2172,Z2172⟩,⟨Z2979,Z6801,Z2979,Z2979⟩⟩,⟨⟨Z750,(R (R Z4390 u23 23) u87 87),Z750,Z750⟩,⟨Z1591,(R Z5126 u78 78),Z1591,Z1591⟩,⟨(R u109 Z2321 109),Z5723,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3229,(R Z6997 u92 92),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3546,(R Z7508 u88 88),(R u65 Z117 65)⟩,⟨Z1025,Z4791,Z1025,Z1025⟩,⟨Z1878,Z5268,Z1878,Z1878⟩,⟨(R u113 Z2556 113),Z6300,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z289,Z3737,(R Z7694 u92 92),Z289⟩,⟨Z1284,(R Z4929 u76 76),Z1284,Z1284⟩,⟨Z2043,Z5444,Z2043,Z2043⟩,⟨(R Z2784 u120 120),(R Z6546 u92 92),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R (R (R u74 Z508 74) u76 76) u78 78),(R Z4116 u76 76),(R (R (R u74 Z508 74) u76 76) u78 78),(R (R (R u74 Z508 74) u76 76) u78 78)⟩,⟨(R Z1490 u30 30),(R Z5045 u76 76),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u43 Z2223 43),(R (R Z5580 u23 23) u87 87),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z6846 u92 92),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u80 (R (R Z829 u76 76) u78 78) 80),Z4508,(R u80 (R (R Z829 u76 76) u78 78) 80),(R u80 (R (R Z829 u76 76) u78 78) 80)⟩,⟨(R Z1623 u87 87),(R Z5150 u78 78),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u45 Z2337 45),Z5760,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u128 (R u124 Z3303 124) 128),(R Z7114 u88 88),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩⟩,⟨⟨⟨Z162,Z3591,(R Z7578 u92 92),Z162⟩,⟨(R Z1089 u87 87),(R (R Z4818 u23 23) u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u109 Z1918 109),(R (R Z5329 u23 23) u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2614 113),Z6342,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z330,Z3784,(R (R Z7738 u30 30) u92 92),Z330⟩,⟨Z1316,(R (R (R Z4966 u23 23) u76 76) u87 87),Z1316,Z1316⟩,⟨(R u56 Z2061 56),(R (R Z5511 u23 23) u87 87),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2841 56),Z6616,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4188 u78 78),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1509,(R (R (R Z5074 u23 23) u78 78) u87 87),Z1509,Z1509⟩,⟨(R u107 Z2240 107),Z5661,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3108 45),(R Z6889 u88 88),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z921,Z4568,Z921,Z921⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5177 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5797,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3357,Z7412,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3378,(R Z7423 u88 88),(R u1 Z4 1)⟩,⟨Z927,Z4586,Z927,Z927⟩,⟨Z1754,(R Z5192 u78 78),Z1754,Z1754⟩,⟨(R (R Z2458 u16 16) u64 64),Z5830,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z174,Z3614,(R Z7595 u92 92),Z174⟩,⟨Z1095,Z4837,Z1095,Z1095⟩,⟨(R u109 Z1936 109),(R (R Z5334 u23 23) u87 87),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u56 Z2647 56),(R Z6366 u30 30),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z344,Z3826,(R Z7745 u92 92),Z344⟩,⟨(R u74 Z1339 74),(R (R (R Z4971 u23 23) u76 76) u87 87),(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u56 Z2066 56),(R (R Z5519 u23 23) u87 87),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u56 Z2850 56),Z6657,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R (R Z588 u10 10) u16 16),Z4216,(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,⟨Z1516,(R Z5080 u78 78),Z1516,Z1516⟩,⟨(R u43 Z2246 43),Z5666,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3134 109),(R Z6934 u88 88),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3454,(R (R Z7444 u30 30) u92 92),(R u65 Z31 65)⟩,⟨(R Z984 u87 87),(R (R (R Z4737 u23 23) u76 76) u87 87),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u43 Z1793 43),Z5214,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2510 113),Z6006,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3653,(R (R Z7647 u88 88) u92 92),(R u65 Z225 65)⟩,⟨Z1131,Z4878,Z1131,Z1131⟩,⟨Z1979,Z5372,Z1979,Z1979⟩,⟨(R u113 Z2712 113),Z6430,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z369,Z3876,(R Z7777 u30 30),Z369⟩,⟨Z1383,(R Z5000 u76 76),Z1383,Z1383⟩,⟨(R Z2100 u120 120),(R (R Z5537 u23 23) u87 87),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z2946,Z6745,Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z692 u10 10) u16 16) u30 30),(R (R Z4373 u23 23) u87 87),(R (R (R Z692 u10 10) u16 16) u30 30),(R (R (R Z692 u10 10) u16 16) u30 30)⟩,⟨(R Z1571 u78 78),(R (R (R Z5110 u23 23) u78 78) u87 87),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u45 Z2309 45),Z5700,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z6973 u30 30) u88 88),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3498,Z7464,(R u65 Z68 65)⟩,⟨Z1001,(R Z4763 u78 78),Z1001,Z1001⟩,⟨Z1858,Z5248,Z1858,Z1858⟩,⟨(R u49 Z2529 49),(R Z6132 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z267,Z3708,(R Z7673 u88 88),Z267⟩,⟨(R u56 Z1220 56),(R (R Z4914 u76 76) u78 78),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1996,(R (R Z5418 u23 23) u87 87),Z1996,Z1996⟩,⟨Z2759,(R Z6484 u88 88),Z2759,Z2759⟩⟩,⟨⟨Z406,(R (R Z4052 u76 76) u78 78),Z7809,Z406⟩,⟨Z1419,(R Z5020 u76 76),Z1419,Z1419⟩,⟨(R u74 Z2199 74),(R (R Z5560 u23 23) u87 87),(R u74 Z2199 74),(R u74 Z2199 74)⟩,⟨(R u124 Z2987 124),(R Z6821 u88 88),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4403 u23 23) u87 87),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1601,(R Z5133 u78 78),Z1601,Z1601⟩,⟨(R u109 Z2326 109),Z5737,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 Z3238 128),(R Z7004 u30 30),(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3563,(R Z7526 u92 92),(R u65 Z128 65)⟩,⟨(R Z1039 u92 92),Z4798,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1884,Z5276,Z1884,Z1884⟩,⟨(R u49 Z2576 49),(R Z6310 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3759,Z7708,(R Z298 u78 78)⟩,⟨Z1293,(R Z4943 u76 76),Z1293,Z1293⟩,⟨Z2049,Z5455,Z2049,Z2049⟩,⟨(R u56 Z2792 56),(R Z6574 u30 30),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u43 Z516 43),(R (R (R Z4136 u23 23) u78 78) u87 87),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1495,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1495,Z1495⟩,⟨(R u107 Z2228 107),Z5603,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3041 107),(R Z6853 u30 30),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4515,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5157 u78 78),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2358 109),Z5768,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3320,(R Z7140 u30 30),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3390,(R Z7429 u88 88),(R u1 Z18 1)⟩,⟨Z933,Z4618,Z933,Z933⟩,⟨Z1769,Z5198,Z1769,Z1769⟩,⟨(R u128 (R u80 Z2480 80) 128),Z5855,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨(R Z188 u76 76),Z3618,(R Z7600 u30 30),(R Z188 u76 76)⟩,⟨Z1101,Z4847,Z1101,Z1101⟩,⟨Z1956,Z5340,Z1956,Z1956⟩,⟨Z2664,Z6380,Z2664,Z2664⟩⟩,⟨⟨(R Z350 u87 87),Z3831,(R Z7755 u92 92),(R Z350 u87 87)⟩,⟨(R u74 Z1343 74),(R (R (R Z4977 u23 23) u76 76) u87 87),(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2076,(R (R Z5523 u23 23) u87 87),Z2076,Z2076⟩,⟨(R u56 Z2859 56),Z6684,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u45 Z622 45),Z4246,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1547,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1547,Z1547⟩,⟨(R u107 Z2269 107),Z5672,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3143 109),Z6940,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3460,(R Z7448 u92 92),(R u1 Z36 1)⟩,⟨Z989,(R Z4741 u76 76),Z989,Z989⟩,⟨(R u107 Z1819 107),(R (R Z5223 u23 23) u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2514 113),Z6024,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3665,(R (R Z7652 u30 30) u88 88),(R u65 Z232 65)⟩,⟨Z1141,Z4897,Z1141,Z1141⟩,⟨Z1983,Z5380,Z1983,Z1983⟩,⟨(R u113 Z2719 113),Z6442,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3880,(R Z7783 u30 30),(R Z379 u16 16)⟩,⟨Z1403,(R Z5004 u76 76),Z1403,Z1403⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z5543 u23 23) u87 87),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2964,(R Z6783 u92 92),Z2964,Z2964⟩⟩,⟨⟨(R (R Z696 u10 10) u30 30),(R (R Z4377 u23 23) u87 87),(R (R Z696 u10 10) u30 30),(R (R Z696 u10 10) u30 30)⟩,⟨Z1576,(R Z5116 u78 78),Z1576,Z1576⟩,⟨(R u109 Z2313 109),Z5709,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u128 Z3197 128),(R Z6980 u88 88),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨Z88,Z3505,Z7484,Z88⟩,⟨Z1005,(R (R Z4770 u23 23) u87 87),Z1005,Z1005⟩,⟨Z1866,Z5259,Z1866,Z1866⟩,⟨(R u113 Z2549 113),Z6144,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z271,Z3715,(R Z7679 u88 88),Z271⟩,⟨Z1255,(R (R Z4920 u76 76) u78 78),Z1255,Z1255⟩,⟨Z2021,(R (R Z5422 u23 23) u87 87),Z2021,Z2021⟩,⟨Z2777,Z6502,Z2777,Z2777⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R (R (R Z4066 u23 23) u76 76) u87 87),Z7820,(R u74 (R u65 Z440 65) 74)⟩,⟨Z1427,(R Z5028 u76 76),Z1427,Z1427⟩,⟨(R u43 Z2210 43),(R (R Z5566 u23 23) u87 87),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2991,(R Z6826 u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u80 Z812 80),(R (R Z4416 u23 23) u87 87),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1610,(R Z5139 u78 78),Z1610,Z1610⟩,⟨(R u45 Z2330 45),Z5746,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 Z3246 128),Z7023,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨Z146,Z3575,(R Z7534 u30 30),Z146⟩,⟨(R Z1063 u23 23),Z4804,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1888,Z5293,Z1888,Z1888⟩,⟨(R u49 Z2591 49),Z6318,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z315,Z3763,Z7728,Z315⟩,⟨Z1302,(R Z4950 u76 76),Z1302,Z1302⟩,⟨Z2054,Z5480,Z2054,Z2054⟩,⟨Z2830,(R Z6582 u30 30),Z2830,Z2830⟩⟩,⟨⟨(R u43 Z525 43),(R Z4162 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1500,(R Z5064 u78 78),Z1500,Z1500⟩,⟨(R u107 Z2233 107),Z5631,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z6859,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨Z883,Z4551,Z883,Z883⟩,⟨(R u80 Z1654 80),(R Z5164 u78 78),(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R Z2381 u78 78),Z5777,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3327,Z7164,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3403,(R Z7435 u30 30),(R u65 Z22 65)⟩,⟨(R Z958 u23 23),Z4676,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1775,Z5203,Z1775,Z1775⟩,⟨(R u49 Z2495 49),Z5972,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z193 u76 76),Z3635,Z7628,(R Z193 u76 76)⟩,⟨Z1108,Z4857,Z1108,Z1108⟩,⟨Z1965,Z5356,Z1965,Z1965⟩,⟨(R Z2677 u120 120),(R Z6410 u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z354,Z3847,(R Z7764 u92 92),Z354⟩,⟨(R Z1355 u92 92),(R Z4985 u76 76),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2082,(R (R Z5527 u23 23) u87 87),Z2082,Z2082⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z6719 u88 88),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u45 Z631 45),Z4276,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1554,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1554,Z1554⟩,⟨(R u124 (R u107 Z2274 107) 124),Z5682,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u109 Z3151 109),Z6955,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3465,(R Z7453 u30 30),(R u1 Z42 1)⟩,⟨Z993,(R Z4753 u78 78),Z993,Z993⟩,⟨Z1833,(R (R Z5227 u23 23) u87 87),Z1833,Z1833⟩,⟨(R u113 Z2518 113),(R Z6054 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z244,Z3674,(R (R Z7656 u30 30) u88 88),Z244⟩,⟨(R Z1145 u88 88),(R (R Z4906 u76 76) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1988,Z5392,Z1988,Z1988⟩,⟨Z2731,(R (R Z6460 u30 30) u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u80 Z384 80),Z3884,(R Z7788 u30 30),(R u80 Z384 80)⟩,⟨(R Z1409 u92 92),(R Z5010 u76 76),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5549 u23 23) u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 Z2973 124),(R Z6794 u88 88),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4383 u23 23) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1584,(R Z5120 u78 78),Z1584,Z1584⟩,⟨(R u109 Z2317 109),Z5715,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3202,Z6990,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3524,(R Z7504 u88 88),(R u1 Z100 1)⟩,⟨Z1009,(R (R Z4785 u23 23) u87 87),Z1009,Z1009⟩,⟨Z1875,Z5263,Z1875,Z1875⟩,⟨(R u113 Z2553 113),Z6160,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z283,Z3724,(R Z7689 u92 92),Z283⟩,⟨Z1278,(R Z4926 u76 76),Z1278,Z1278⟩,⟨Z2032,(R (R Z5426 u23 23) u87 87),Z2032,Z2032⟩,⟨(R Z2781 u120 120),(R (R Z6536 u30 30) u92 92),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u74 Z505 74),(R Z4084 u76 76),Z7838,(R u74 Z505 74)⟩,⟨Z1466,(R Z5036 u76 76),Z1466,Z1466⟩,⟨(R u43 Z2216 43),(R (R Z5575 u23 23) u87 87),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u43 Z3011 43),(R Z6842 u92 92),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u80 (R (R Z825 u76 76) u78 78) 80),Z4476,(R u80 (R (R Z825 u76 76) u78 78) 80),(R u80 (R (R Z825 u76 76) u78 78) 80)⟩,⟨(R Z1620 u87 87),(R Z5147 u78 78),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u45 Z2334 45),Z5755,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R Z7098 u30 30),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩⟩,⟨⟨⟨Z159,Z3582,(R (R Z7569 u30 30) u88 88),Z159⟩,⟨Z1076,(R (R Z4814 u23 23) u87 87),Z1076,Z1076⟩,⟨(R u45 Z1898 45),(R (R Z5313 u23 23) u87 87),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2604 113),Z6334,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z324 u23 23),Z3769,(R (R Z7735 u30 30) u92 92),(R Z324 u23 23)⟩,⟨Z1307,(R Z4960 u76 76),Z1307,Z1307⟩,⟨Z2058,Z5508,Z2058,Z2058⟩,⟨(R (R Z2837 u87 87) u120 120),(R Z6590 u30 30),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4172 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1505,(R Z5068 u78 78),Z1505,Z1505⟩,⟨(R u107 Z2237 107),Z5652,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u128 (R u124 Z3095 124) 128),Z6871,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z906,Z4561,Z906,Z906⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5171 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5789,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3351,Z7406,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3437,Z7439,(R u65 Z27 65)⟩,⟨Z971,Z4708,Z971,Z971⟩,⟨Z1781,Z5209,Z1781,Z1781⟩,⟨(R u113 Z2506 113),(R Z5992 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3644,(R Z7641 u88 88),(R u1 Z200 1)⟩,⟨Z1127,Z4861,Z1127,Z1127⟩,⟨Z1972,Z5363,Z1972,Z1972⟩,⟨(R u49 Z2693 49),Z6422,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z360,Z3868,(R Z7772 u30 30),Z360⟩,⟨Z1364,(R Z4993 u76 76),Z1364,Z1364⟩,⟨Z2090,(R (R Z5533 u23 23) u87 87),Z2090,Z2090⟩,⟨(R u113 Z2928 113),Z6734,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 Z660 109),Z4332,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1566 u78 78),(R (R (R Z5106 u23 23) u78 78) u87 87),(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u45 Z2301 45),Z5692,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z6962 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3491,(R Z7457 u30 30),(R u65 Z64 65)⟩,⟨Z997,(R Z4757 u78 78),Z997,Z997⟩,⟨Z1850,(R (R Z5233 u23 23) u87 87),Z1850,Z1850⟩,⟨(R u49 Z2524 49),Z6112,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z258,Z3682,(R Z7663 u88 88),Z258⟩,⟨Z1215,(R (R Z4910 u76 76) u78 78),Z1215,Z1215⟩,⟨Z1992,Z5402,Z1992,Z1992⟩,⟨(R u56 Z2748 56),(R Z6474 u88 88),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z392,(R (R Z3918 u23 23) u87 87),Z7798,Z392⟩,⟨Z1414,(R Z5014 u76 76),Z1414,Z1414⟩,⟨Z2176,(R (R Z5554 u23 23) u87 87),Z2176,Z2176⟩,⟨Z2982,(R Z6809 u30 30),Z2982,Z2982⟩⟩,⟨⟨(R u80 Z752 80),(R (R Z4392 u23 23) u87 87),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R Z1593 u23 23),(R Z5127 u78 78),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u109 Z2322 109),Z5724,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3232 u64 64),(R Z6999 u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3547,(R Z7509 u88 88),(R u65 Z118 65)⟩,⟨Z1031,Z4792,Z1031,Z1031⟩,⟨Z1879,Z5269,Z1879,Z1879⟩,⟨(R u113 Z2557 113),(R Z6302 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z292,Z3739,(R Z7697 u30 30),Z292⟩,⟨Z1286,(R Z4935 u76 76),Z1286,Z1286⟩,⟨Z2044,Z5445,Z2044,Z2044⟩,⟨Z2785,(R Z6552 u92 92),Z2785,Z2785⟩⟩,⟨⟨(R (R u74 Z509 74) u76 76),(R Z4120 u76 76),(R (R u74 Z509 74) u76 76),(R (R u74 Z509 74) u76 76)⟩,⟨(R Z1491 u30 30),(R Z5046 u76 76),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u43 Z2224 43),(R (R Z5586 u23 23) u87 87),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z6849 u30 30),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4510,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1625,(R Z5151 u78 78),Z1625,Z1625⟩,⟨(R u45 Z2338 45),Z5761,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u128 (R u124 Z3309 124) 128),Z7126,(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩⟩,⟨⟨⟨Z164,Z3595,Z7584,Z164⟩,⟨(R Z1090 u87 87),(R (R Z4820 u23 23) u87 87),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u109 Z1924 109),(R (R Z5330 u23 23) u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2616 113),Z6344,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z331,Z3800,(R (R Z7739 u30 30) u92 92),Z331⟩,⟨Z1322,(R (R (R Z4967 u23 23) u76 76) u87 87),Z1322,Z1322⟩,⟨Z2062,(R (R Z5513 u23 23) u87 87),Z2062,Z2062⟩,⟨(R u56 Z2843 56),Z6620,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z573,(R (R Z4198 u23 23) u87 87),Z573,Z573⟩,⟨Z1510,(R Z5076 u78 78),Z1510,Z1510⟩,⟨(R u107 Z2241 107),Z5662,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u45 Z3115 45),(R Z6892 u30 30),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z922,Z4570,Z922,Z922⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5181 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5809,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3359,(R Z7413 u92 92),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3382,(R (R Z7424 u88 88) u92 92),(R u1 Z8 1)⟩,⟨Z930,Z4588,Z930,Z930⟩,⟨Z1755,(R (R Z5194 u23 23) u87 87),Z1755,Z1755⟩,⟨(R (R Z2459 u16 16) u64 64),Z5831,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z179,Z3615,(R Z7597 u30 30),Z179⟩,⟨Z1096,Z4838,Z1096,Z1096⟩,⟨Z1939,(R (R Z5335 u23 23) u87 87),Z1939,Z1939⟩,⟨(R Z2652 u60 60),(R Z6368 u30 30),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z347 u87 87),Z3827,(R Z7746 u92 92),(R Z347 u87 87)⟩,⟨Z1340,(R (R (R Z4972 u23 23) u76 76) u87 87),Z1340,Z1340⟩,⟨Z2067,(R (R Z5520 u23 23) u87 87),Z2067,Z2067⟩,⟨(R u56 Z2852 56),Z6660,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z590 u16 16),Z4224,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1517,(R Z5082 u78 78),Z1517,Z1517⟩,⟨(R u43 Z2247 43),Z5667,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3137 109),Z6935,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3455,(R Z7445 u92 92),(R u65 Z32 65)⟩,⟨(R Z985 u87 87),(R Z4738 u76 76),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1807,Z5220,Z1807,Z1807⟩,⟨(R u113 Z2511 113),Z6008,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3654,(R (R Z7648 u88 88) u92 92),(R u65 Z226 65)⟩,⟨Z1138,Z4882,Z1138,Z1138⟩,⟨Z1980,Z5373,Z1980,Z1980⟩,⟨(R u113 Z2713 113),Z6432,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z372,Z3877,(R Z7778 u30 30),Z372⟩,⟨Z1385,(R Z5001 u76 76),Z1385,Z1385⟩,⟨(R Z2101 u120 120),(R (R Z5540 u23 23) u87 87),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z2952,Z6779,Z2952,Z2952⟩⟩,⟨⟨(R (R Z693 u10 10) u16 16),(R (R Z4374 u23 23) u87 87),(R (R Z693 u10 10) u16 16),(R (R Z693 u10 10) u16 16)⟩,⟨Z1572,(R (R (R Z5113 u23 23) u78 78) u87 87),Z1572,Z1572⟩,⟨(R u45 Z2310 45),Z5701,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u128 Z3186 128),(R Z6975 u88 88),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3500,Z7465,(R u74 (R u65 Z69 65) 74)⟩,⟨Z1002,(R Z4766 u78 78),Z1002,Z1002⟩,⟨Z1859,Z5253,Z1859,Z1859⟩,⟨(R u49 Z2530 49),(R Z6134 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z268,Z3710,(R Z7674 u88 88),Z268⟩,⟨(R u56 Z1221 56),(R (R Z4915 u76 76) u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2017,(R (R Z5419 u23 23) u87 87),Z2017,Z2017⟩,⟨Z2768,(R Z6494 u92 92),Z2768,Z2768⟩⟩,⟨⟨(R Z429 u10 10),(R Z4056 u76 76),Z7810,(R Z429 u10 10)⟩,⟨Z1421,(R Z5022 u76 76),Z1421,Z1421⟩,⟨(R u74 Z2200 74),(R (R Z5561 u23 23) u87 87),(R u74 Z2200 74),(R u74 Z2200 74)⟩,⟨(R u124 Z2988 124),(R Z6822 u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z767,(R (R Z4404 u23 23) u87 87),Z767,Z767⟩,⟨Z1602,(R Z5136 u78 78),Z1602,Z1602⟩,⟨(R u109 Z2327 109),Z5738,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u128 Z3239 128),(R Z7005 u30 30),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3566,(R Z7527 u92 92),(R u65 Z130 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z4799 u23 23) u87 87),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1885,Z5284,Z1885,Z1885⟩,⟨(R u49 Z2579 49),(R Z6312 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3760,Z7716,(R Z299 u78 78)⟩,⟨Z1296,(R Z4945 u76 76),Z1296,Z1296⟩,⟨Z2050,Z5457,Z2050,Z2050⟩,⟨(R u56 Z2795 56),(R Z6576 u30 30),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4142 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1497,(R Z5060 u78 78),Z1497,Z1497⟩,⟨(R u107 Z2229 107),Z5607,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3042 107),Z6856,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4534,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5158 u78 78),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2360 109),Z5769,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3321,(R Z7141 u30 30),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3393,(R Z7430 u88 88),(R u65 Z19 65)⟩,⟨Z934,Z4619,Z934,Z934⟩,⟨Z1770,Z5199,Z1770,Z1770⟩,⟨(R u128 (R u80 Z2481 80) 128),Z5856,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨(R Z189 u76 76),Z3619,(R Z7601 u30 30),(R Z189 u76 76)⟩,⟨Z1102,Z4848,Z1102,Z1102⟩,⟨Z1959,Z5347,Z1959,Z1959⟩,⟨(R u124 Z2668 124),Z6388,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z351 u87 87),Z3832,(R Z7756 u92 92),(R Z351 u87 87)⟩,⟨(R u74 Z1350 74),(R (R (R Z4978 u23 23) u76 76) u87 87),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2077,(R (R Z5524 u23 23) u87 87),Z2077,Z2077⟩,⟨(R (R u56 Z2861 56) u64 64),Z6692,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u45 Z625 45),Z4248,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1549,(R Z5090 u78 78),Z1549,Z1549⟩,⟨(R u107 Z2270 107),Z5675,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3145 109),Z6942,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3462,(R Z7449 u92 92),(R u1 Z38 1)⟩,⟨Z990,(R Z4749 u76 76),Z990,Z990⟩,⟨(R u107 Z1827 107),(R (R Z5224 u23 23) u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2515 113),Z6042,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3670,(R (R Z7653 u30 30) u88 88),(R u65 Z233 65)⟩,⟨(R Z1142 u88 88),Z4903,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1984,Z5381,Z1984,Z1984⟩,⟨(R u113 Z2720 113),Z6444,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z380,Z3881,(R Z7784 u30 30),Z380⟩,⟨Z1404,(R Z5005 u76 76),Z1404,Z1404⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5544 u23 23) u87 87),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2965,(R Z6784 u30 30),Z2965,Z2965⟩⟩,⟨⟨(R (R (R Z697 u10 10) u16 16) u30 30),(R (R Z4380 u23 23) u87 87),(R (R (R Z697 u10 10) u16 16) u30 30),(R (R (R Z697 u10 10) u16 16) u30 30)⟩,⟨Z1578,(R Z5117 u78 78),Z1578,Z1578⟩,⟨(R u109 Z2314 109),Z5710,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u128 Z3198 128),(R Z6982 u92 92),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3517,Z7486,(R u1 Z89 1)⟩,⟨Z1006,Z4773,Z1006,Z1006⟩,⟨Z1867,Z5260,Z1867,Z1867⟩,⟨(R u113 Z2550 113),Z6148,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z273,Z3716,(R Z7682 u88 88),Z273⟩,⟨Z1257,(R Z4922 u76 76),Z1257,Z1257⟩,⟨Z2025,(R (R Z5423 u23 23) u87 87),Z2025,Z2025⟩,⟨Z2778,Z6526,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4067 u23 23) u76 76) u87 87),Z7833,(R u65 Z446 65)⟩,⟨Z1430,(R Z5031 u76 76),Z1430,Z1430⟩,⟨(R u43 Z2212 43),(R (R Z5567 u23 23) u87 87),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2992,Z6833,Z2992,Z2992⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4418 u23 23) u87 87),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1611,(R Z5140 u78 78),Z1611,Z1611⟩,⟨(R u45 Z2331 45),Z5752,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3263,Z7024,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z150,Z3578,(R Z7535 u30 30),Z150⟩,⟨(R Z1064 u23 23),Z4811,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1889,Z5296,Z1889,Z1889⟩,⟨Z2600,Z6320,Z2600,Z2600⟩⟩,⟨⟨Z318,Z3764,Z7730,Z318⟩,⟨Z1304,(R Z4951 u76 76),Z1304,Z1304⟩,⟨(R u56 Z2055 56),Z5483,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R Z2834 u120 120),(R Z6584 u30 30),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4166 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1501,(R Z5065 u78 78),Z1501,Z1501⟩,⟨(R u107 Z2234 107),Z5638,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6863,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z894,Z4556,Z894,Z894⟩,⟨(R u128 (R u80 Z1661 80) 128),(R Z5165 u78 78),(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5778,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3328,(R Z7399 u88 88),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3432,Z7436,(R u65 Z23 65)⟩,⟨(R Z959 u23 23),Z4692,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1776,Z5206,Z1776,Z1776⟩,⟨(R u49 Z2496 49),Z5978,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z194,Z3639,(R (R Z7633 u88 88) u92 92),Z194⟩,⟨Z1111,Z4858,Z1111,Z1111⟩,⟨Z1967,Z5358,Z1967,Z1967⟩,⟨Z2681,(R Z6414 u30 30),Z2681,Z2681⟩⟩,⟨⟨Z356,Z3854,(R Z7766 u92 92),Z356⟩,⟨Z1360,(R Z4990 u76 76),Z1360,Z1360⟩,⟨Z2084,(R (R Z5530 u23 23) u87 87),Z2084,Z2084⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z6722 u30 30),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4316 u23 23) u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1556,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1556,Z1556⟩,⟨(R u124 (R u107 Z2276 107) 124),Z5685,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3153,(R Z6959 u88 88),Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3467,(R Z7454 u30 30),(R u1 Z45 1)⟩,⟨Z994,(R (R (R Z4754 u23 23) u78 78) u87 87),Z994,Z994⟩,⟨Z1837,(R (R Z5228 u23 23) u87 87),Z1837,Z1837⟩,⟨(R u113 Z2519 113),(R Z6066 u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z247,Z3675,(R (R Z7657 u30 30) u88 88),Z247⟩,⟨(R Z1147 u88 88),(R (R (R (R Z4907 u23 23) u76 76) u78 78) u87 87),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1989,Z5395,Z1989,Z1989⟩,⟨Z2734,(R Z6464 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z386,Z3885,(R Z7791 u30 30),Z386⟩,⟨(R Z1410 u92 92),(R Z5011 u76 76),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5550 u23 23) u87 87),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 Z2975 124),(R Z6796 u92 92),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4384 u23 23) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1585,(R Z5122 u78 78),Z1585,Z1585⟩,⟨(R u109 Z2319 109),Z5716,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3209,(R (R Z6992 u30 30) u92 92),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3525,(R Z7506 u88 88),(R u65 Z115 65)⟩,⟨Z1018,Z4787,Z1018,Z1018⟩,⟨Z1876,Z5266,Z1876,Z1876⟩,⟨(R u113 Z2554 113),Z6296,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z285,Z3733,(R Z7690 u92 92),Z285⟩,⟨Z1281,(R Z4927 u76 76),Z1281,Z1281⟩,⟨Z2035,(R (R Z5429 u23 23) u87 87),Z2035,Z2035⟩,⟨(R Z2782 u120 120),(R Z6540 u92 92),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R (R (R u74 Z506 74) u76 76) u78 78),(R Z4092 u76 76),Z7843,(R (R (R u74 Z506 74) u76 76) u78 78)⟩,⟨Z1477,(R Z5040 u76 76),Z1477,Z1477⟩,⟨(R u43 Z2221 43),(R (R Z5576 u23 23) u87 87),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u43 Z3016 43),(R Z6843 u92 92),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4492,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1621,(R Z5148 u78 78),Z1621,Z1621⟩,⟨(R u45 Z2335 45),Z5756,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 (R u124 Z3297 124) 128),(R (R Z7109 u30 30) u88 88),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩⟩,⟨⟨⟨Z160,Z3585,(R Z7574 u88 88),Z160⟩,⟨Z1077,(R (R Z4815 u23 23) u87 87),Z1077,Z1077⟩,⟨(R u45 Z1904 45),(R (R Z5327 u23 23) u87 87),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2605 113),Z6336,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z325 u23 23),Z3773,(R (R Z7736 u30 30) u92 92),(R Z325 u23 23)⟩,⟨Z1309,(R Z4961 u76 76),Z1309,Z1309⟩,⟨(R u56 Z2059 56),(R (R Z5509 u23 23) u87 87),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R (R Z2838 u87 87) u120 120),(R Z6592 u30 30),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4184 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1506,(R Z5071 u78 78),Z1506,Z1506⟩,⟨(R u107 Z2238 107),Z5653,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 (R Z3102 u92 92) 124),Z6872,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨Z907,Z4562,Z907,Z907⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5173 u78 78),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5791,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3352,Z7409,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3439,Z7440,(R u65 Z28 65)⟩,⟨Z972,Z4730,Z972,Z972⟩,⟨Z1782,Z5210,Z1782,Z1782⟩,⟨(R u113 Z2507 113),(R Z5994 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3649,(R (R (R Z7643 u30 30) u88 88) u92 92),(R u1 Z201 1)⟩,⟨Z1128,Z4866,Z1128,Z1128⟩,⟨Z1973,Z5366,Z1973,Z1973⟩,⟨(R u49 Z2694 49),Z6424,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z363,Z3873,(R Z7773 u30 30),Z363⟩,⟨Z1365,(R Z4994 u76 76),Z1365,Z1365⟩,⟨Z2093,(R (R Z5534 u23 23) u87 87),Z2093,Z2093⟩,⟨(R u113 Z2934 113),(R Z6736 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 Z663 109),Z4333,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1568 u78 78),(R (R (R Z5107 u23 23) u78 78) u87 87),(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u45 Z2303 45),Z5693,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z3181 u30 30) u64 64),Z6967,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3493,(R Z7458 u30 30),(R u65 Z65 65)⟩,⟨Z998,(R Z4758 u78 78),Z998,Z998⟩,⟨Z1852,(R (R Z5234 u23 23) u87 87),Z1852,Z1852⟩,⟨(R u49 Z2525 49),Z6116,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z261,Z3684,(R Z7664 u88 88),Z261⟩,⟨(R u56 Z1216 56),(R (R Z4911 u76 76) u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1993,Z5410,Z1993,Z1993⟩,⟨(R u56 Z2749 56),(R Z6476 u88 88),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u80 Z394 80),Z3984,Z7799,(R u80 Z394 80)⟩,⟨Z1415,(R Z5015 u76 76),Z1415,Z1415⟩,⟨(R Z2177 u10 10),(R (R Z5557 u23 23) u87 87),(R Z2177 u10 10),(R Z2177 u10 10)⟩,⟨(R u124 Z2984 124),Z6812,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u80 Z753 80),(R (R Z4396 u23 23) u87 87),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R Z1594 u23 23),(R Z5128 u78 78),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2323 109),Z5730,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3234 u64 64),(R Z7001 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3550,(R Z7512 u92 92),(R u65 Z125 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z4793,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1880,Z5270,Z1880,Z1880⟩,⟨(R u113 Z2558 113),(R Z6304 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3741,(R Z7701 u30 30),(R Z294 u78 78)⟩,⟨Z1287,(R Z4936 u76 76),Z1287,Z1287⟩,⟨Z2046,Z5446,Z2046,Z2046⟩,⟨(R Z2786 u120 120),(R Z6562 u92 92),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R (R u74 Z510 74) u78 78),(R Z4124 u78 78),(R (R u74 Z510 74) u78 78),(R (R u74 Z510 74) u78 78)⟩,⟨Z1492,(R Z5050 u76 76),Z1492,Z1492⟩,⟨(R u43 Z2225 43),Z5588,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z6850 u30 30),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4512,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1630,(R Z5152 u78 78),Z1630,Z1630⟩,⟨(R u45 Z2339 45),Z5763,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u128 (R Z3314 u120 120) 128),(R (R Z7128 u30 30) u92 92),(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩⟩,⟨⟨⟨Z166,Z3606,Z7586,Z166⟩,⟨(R Z1091 u87 87),(R (R Z4821 u23 23) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1925 109),(R (R Z5331 u23 23) u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2617 113),Z6350,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z333,Z3810,(R Z7742 u92 92),Z333⟩,⟨(R (R Z1328 u10 10) u30 30),(R (R (R Z4968 u23 23) u76 76) u87 87),(R (R Z1328 u10 10) u30 30),(R (R Z1328 u10 10) u30 30)⟩,⟨(R u56 Z2063 56),(R (R Z5514 u23 23) u87 87),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u56 Z2844 56),Z6622,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z585,(R (R Z4200 u23 23) u87 87),Z585,Z585⟩,⟨Z1513,(R Z5077 u78 78),Z1513,Z1513⟩,⟨Z2242,Z5663,Z2242,Z2242⟩,⟨(R u45 Z3117 45),Z6895,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z923,Z4572,Z923,Z923⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5182 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2435,Z5816,Z2435,Z2435⟩,⟨Z3372,(R Z7414 u30 30),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3385,(R (R Z7425 u30 30) u88 88),(R u1 Z9 1)⟩,⟨Z931,Z4616,Z931,Z931⟩,⟨Z1756,Z5196,Z1756,Z1756⟩,⟨(R (R Z2460 u16 16) u64 64),Z5837,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z180,Z3616,(R Z7598 u30 30),Z180⟩,⟨Z1098,Z4839,Z1098,Z1098⟩,⟨Z1943,(R (R Z5338 u23 23) u87 87),Z1943,Z1943⟩,⟨(R u124 Z2662 124),Z6372,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z348,Z3829,(R Z7752 u92 92),Z348⟩,⟨(R u74 Z1341 74),(R (R (R Z4973 u23 23) u76 76) u87 87),(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u56 Z2068 56),(R (R Z5521 u23 23) u87 87),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u56 Z2853 56),Z6662,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R (R Z591 u10 10) u16 16),Z4232,(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,⟨Z1518,(R Z5083 u78 78),Z1518,Z1518⟩,⟨(R u43 Z2249 43),Z5670,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3139 109),(R Z6936 u92 92),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3456,(R Z7446 u92 92),(R u65 Z34 65)⟩,⟨Z986,(R Z4739 u76 76),Z986,Z986⟩,⟨(R u107 Z1815 107),Z5221,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2512 113),Z6012,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3658,(R (R Z7649 u88 88) u92 92),(R u65 Z227 65)⟩,⟨Z1139,Z4884,Z1139,Z1139⟩,⟨Z1981,Z5374,Z1981,Z1981⟩,⟨(R u113 Z2714 113),Z6434,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3878,(R Z7779 u30 30),(R Z377 u16 16)⟩,⟨Z1397,(R Z5002 u76 76),Z1397,Z1397⟩,⟨Z2102,(R (R Z5541 u23 23) u87 87),Z2102,Z2102⟩,⟨Z2953,(R Z6781 u88 88),Z2953,Z2953⟩⟩,⟨⟨(R (R (R Z694 u10 10) u16 16) u30 30),(R (R Z4375 u23 23) u87 87),(R (R (R Z694 u10 10) u16 16) u30 30),(R (R (R Z694 u10 10) u16 16) u30 30)⟩,⟨Z1573,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1573,Z1573⟩,⟨(R u45 Z2311 45),Z5707,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u128 Z3188 128),(R Z6976 u88 88),(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3501,Z7466,(R u74 (R u65 Z70 65) 74)⟩,⟨Z1003,(R Z4767 u78 78),Z1003,Z1003⟩,⟨Z1862,Z5257,Z1862,Z1862⟩,⟨(R u49 Z2531 49),(R Z6136 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z269,Z3712,(R Z7675 u88 88),Z269⟩,⟨(R Z1222 u23 23),(R (R Z4916 u76 76) u78 78),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2018,(R (R Z5420 u23 23) u87 87),Z2018,Z2018⟩,⟨Z2769,(R Z6496 u92 92),Z2769,Z2769⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4064 u76 76),Z7813,(R u74 (R u65 Z434 65) 74)⟩,⟨Z1424,(R Z5023 u76 76),Z1424,Z1424⟩,⟨(R u74 Z2201 74),(R (R Z5564 u23 23) u87 87),(R u74 Z2201 74),(R u74 Z2201 74)⟩,⟨Z2989,(R Z6823 u88 88),Z2989,Z2989⟩⟩,⟨⟨Z776,(R (R Z4413 u23 23) u87 87),Z776,Z776⟩,⟨Z1604,(R Z5137 u78 78),Z1604,Z1604⟩,⟨(R u109 Z2328 109),Z5741,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 Z3241 128),(R Z7006 u30 30),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨Z139,Z3572,(R Z7529 u92 92),Z139⟩,⟨(R (R Z1041 u88 88) u92 92),Z4801,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1886,Z5287,Z1886,Z1886⟩,⟨(R u49 Z2587 49),(R Z6314 u30 30),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z300,Z3761,Z7721,Z300⟩,⟨Z1299,(R Z4946 u76 76),Z1299,Z1299⟩,⟨Z2051,Z5463,Z2051,Z2051⟩,⟨Z2804,(R Z6578 u30 30),Z2804,Z2804⟩⟩,⟨⟨(R u43 Z521 43),(R Z4144 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1498,(R Z5061 u78 78),Z1498,Z1498⟩,⟨(R u107 Z2230 107),Z5615,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3044 107),Z6857,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4548,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5160 u78 78),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2361 109),Z5772,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3322,Z7155,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3395,(R Z7432 u88 88),(R u65 Z20 65)⟩,⟨Z936,Z4646,Z936,Z936⟩,⟨Z1771,Z5200,Z1771,Z1771⟩,⟨(R u49 Z2490 49),Z5903,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3620,(R Z7602 u30 30),(R Z191 u76 76)⟩,⟨Z1105,Z4849,Z1105,Z1105⟩,⟨Z1962,Z5353,Z1962,Z1962⟩,⟨(R u124 Z2669 124),(R Z6402 u88 88),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z352 u87 87),Z3842,(R Z7759 u92 92),(R Z352 u87 87)⟩,⟨(R u74 Z1352 74),(R Z4980 u76 76),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2079,(R (R Z5525 u23 23) u87 87),Z2079,Z2079⟩,⟨(R (R u56 Z2862 56) u64 64),Z6696,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u45 Z627 45),Z4252,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1550,(R Z5094 u78 78),Z1550,Z1550⟩,⟨(R u124 (R u107 Z2271 107) 124),Z5678,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u109 Z3147 109),Z6944,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3463,(R Z7450 u92 92),(R u1 Z39 1)⟩,⟨Z991,(R Z4751 u78 78),Z991,Z991⟩,⟨(R u107 Z1828 107),(R (R Z5225 u23 23) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2516 113),Z6044,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3671,(R (R Z7654 u30 30) u88 88),(R u65 Z237 65)⟩,⟨(R Z1143 u88 88),(R (R Z4904 u76 76) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1985,Z5385,Z1985,Z1985⟩,⟨(R u113 Z2725 113),(R (R Z6456 u88 88) u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u80 Z381 80),Z3882,(R Z7785 u30 30),(R u80 Z381 80)⟩,⟨(R Z1407 u92 92),(R Z5006 u76 76),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5545 u23 23) u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2968 u60 60),Z6787,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z724,(R (R Z4381 u23 23) u87 87),Z724,Z724⟩,⟨Z1579,(R Z5118 u78 78),Z1579,Z1579⟩,⟨(R u109 Z2315 109),Z5711,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 Z3199 128),(R Z6983 u30 30),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3519,(R (R Z7502 u88 88) u92 92),(R u1 Z91 1)⟩,⟨Z1007,Z4774,Z1007,Z1007⟩,⟨Z1869,Z5261,Z1869,Z1869⟩,⟨(R u113 Z2551 113),Z6152,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z276,Z3718,(R Z7683 u88 88),Z276⟩,⟨Z1267,(R (R (R Z4923 u23 23) u76 76) u87 87),Z1267,Z1267⟩,⟨Z2028,(R (R Z5424 u23 23) u87 87),Z2028,Z2028⟩,⟨Z2779,Z6528,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4068 u23 23) u76 76) u87 87),Z7834,(R u65 Z449 65)⟩,⟨(R Z1435 u60 60),(R Z5034 u76 76),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u43 Z2213 43),(R (R Z5570 u23 23) u87 87),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2997,(R (R Z6839 u30 30) u92 92),Z2997,Z2997⟩⟩,⟨⟨(R u80 Z823 80),(R (R Z4420 u23 23) u87 87),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1614,(R Z5142 u78 78),Z1614,Z1614⟩,⟨(R u45 Z2332 45),Z5753,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 (R u124 Z3291 124) 128),Z7032,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩⟩,⟨⟨⟨Z152,Z3579,(R Z7567 u88 88),Z152⟩,⟨(R Z1065 u23 23),Z4812,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1890,Z5306,Z1890,Z1890⟩,⟨(R u113 Z2602 113),Z6328,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3765,(R (R Z7733 u30 30) u92 92),(R Z321 u23 23)⟩,⟨Z1305,(R (R (R Z4952 u23 23) u76 76) u87 87),Z1305,Z1305⟩,⟨Z2056,Z5487,Z2056,Z2056⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z6586 u30 30),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4168 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1503,(R Z5066 u78 78),Z1503,Z1503⟩,⟨(R u107 Z2235 107),Z5641,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z6869,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z904,Z4558,Z904,Z904⟩,⟨(R u128 (R u80 Z1667 80) 128),(R Z5167 u78 78),(R u128 (R u80 Z1667 80) 128),(R u128 (R u80 Z1667 80) 128)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5781,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3337,Z7400,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3433,Z7437,(R u65 Z24 65)⟩,⟨Z960,Z4702,Z960,Z960⟩,⟨Z1779,Z5207,Z1779,Z1779⟩,⟨(R u49 Z2497 49),(R Z5982 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3641,(R (R Z7634 u30 30) u88 88),(R u1 Z195 1)⟩,⟨Z1114,Z4859,Z1114,Z1114⟩,⟨Z1968,Z5361,Z1968,Z1968⟩,⟨(R u49 Z2682 49),(R Z6416 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z357,Z3861,(R Z7770 u30 30),Z357⟩,⟨Z1361,(R Z4991 u76 76),Z1361,Z1361⟩,⟨Z2086,(R (R Z5531 u23 23) u87 87),Z2086,Z2086⟩,⟨(R u49 Z2898 49),Z6725,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u109 Z657 109),Z4321,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1558,(R (R (R Z5104 u23 23) u78 78) u87 87),Z1558,Z1558⟩,⟨(R u45 Z2299 45),Z5686,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3158,Z6960,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3488,(R Z7455 u30 30),(R u65 Z62 65)⟩,⟨Z995,(R Z4755 u78 78),Z995,Z995⟩,⟨Z1841,(R (R Z5229 u23 23) u87 87),Z1841,Z1841⟩,⟨(R u113 Z2521 113),(R Z6068 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z249,Z3677,(R (R Z7658 u30 30) u88 88),Z249⟩,⟨Z1213,(R (R Z4908 u76 76) u78 78),Z1213,Z1213⟩,⟨Z1990,Z5396,Z1990,Z1990⟩,⟨(R u56 Z2736 56),(R Z6466 u88 88),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u80 Z388 80),Z3886,(R Z7792 u30 30),(R u80 Z388 80)⟩,⟨(R Z1411 u92 92),(R Z5012 u76 76),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2155,(R (R Z5551 u23 23) u87 87),Z2155,Z2155⟩,⟨(R u124 Z2976 124),Z6800,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4388 u23 23) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1588,(R Z5125 u78 78),Z1588,Z1588⟩,⟨(R u109 Z2320 109),Z5720,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3211,(R Z6993 u92 92),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3545,(R Z7507 u88 88),(R u65 Z116 65)⟩,⟨Z1019,Z4788,Z1019,Z1019⟩,⟨Z1877,Z5267,Z1877,Z1877⟩,⟨(R u113 Z2555 113),Z6298,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z286,Z3735,(R Z7693 u92 92),Z286⟩,⟨Z1283,(R Z4928 u76 76),Z1283,Z1283⟩,⟨Z2041,(R (R Z5430 u23 23) u87 87),Z2041,Z2041⟩,⟨(R Z2783 u120 120),(R Z6545 u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R (R u74 Z507 74) u76 76) u78 78),(R Z4114 u76 76),(R (R (R u74 Z507 74) u76 76) u78 78),(R (R (R u74 Z507 74) u76 76) u78 78)⟩,⟨(R Z1489 u30 30),(R Z5042 u76 76),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u43 Z2222 43),(R (R Z5579 u23 23) u87 87),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3018 43),(R Z6844 u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4496,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R Z1622 u87 87),(R Z5149 u78 78),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u45 Z2336 45),Z5759,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u128 (R u124 Z3302 124) 128),(R Z7112 u88 88),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩,⟨⟨⟨Z161,Z3589,(R Z7576 u88 88),Z161⟩,⟨Z1078,(R (R Z4816 u23 23) u87 87),Z1078,Z1078⟩,⟨Z1913,(R (R Z5328 u23 23) u87 87),Z1913,Z1913⟩,⟨(R u113 Z2613 113),Z6340,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z328,Z3774,(R (R Z7737 u30 30) u92 92),Z328⟩,⟨Z1311,(R Z4965 u76 76),Z1311,Z1311⟩,⟨Z2060,(R (R Z5510 u23 23) u87 87),Z2060,Z2060⟩,⟨(R Z2839 u87 87),Z6608,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4186 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1507,(R Z5072 u78 78),Z1507,Z1507⟩,⟨(R u107 Z2239 107),Z5658,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3105,Z6887,Z3105,Z3105⟩⟩,⟨⟨Z920,Z4563,Z920,Z920⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5176 u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5795,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3353,(R Z7411 u88 88),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3451,Z7441,(R u65 Z29 65)⟩,⟨Z982,Z4732,Z982,Z982⟩,⟨Z1784,Z5211,Z1784,Z1784⟩,⟨(R u113 Z2508 113),(R Z5996 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3651,(R (R Z7644 u88 88) u92 92),(R u1 Z206 1)⟩,⟨Z1129,Z4867,Z1129,Z1129⟩,⟨Z1975,Z5368,Z1975,Z1975⟩,⟨(R u49 Z2700 49),Z6426,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z365,Z3874,(R Z7774 u30 30),Z365⟩,⟨Z1367,(R Z4996 u76 76),Z1367,Z1367⟩,⟨(R Z2096 u120 120),(R (R Z5535 u23 23) u87 87),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u113 Z2937 113),(R Z6739 u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4370 u23 23) u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1569 u78 78),(R (R (R Z5108 u23 23) u78 78) u87 87),(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u45 Z2306 45),Z5696,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z6971 u88 88),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3495,(R Z7459 u30 30),(R u74 (R u65 Z66 65) 74)⟩,⟨Z999,(R Z4760 u78 78),Z999,Z999⟩,⟨Z1853,Z5236,Z1853,Z1853⟩,⟨(R u49 Z2526 49),Z6118,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z262,Z3686,(R Z7667 u88 88),Z262⟩,⟨(R u56 Z1217 56),(R (R Z4912 u76 76) u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1994,Z5411,Z1994,Z1994⟩,⟨(R u56 Z2750 56),(R Z6478 u88 88),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u80 Z397 80),(R (R Z3996 u23 23) u87 87),Z7803,(R u80 Z397 80)⟩,⟨Z1416,(R Z5016 u76 76),Z1416,Z1416⟩,⟨(R Z2178 u10 10),(R (R Z5558 u23 23) u87 87),(R Z2178 u10 10),(R Z2178 u10 10)⟩,⟨(R u124 Z2985 124),(R (R Z6819 u88 88) u92 92),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4400 u23 23) u87 87),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1598 u23 23),(R Z5130 u78 78),(R Z1598 u23 23),(R Z1598 u23 23)⟩,⟨(R u109 Z2324 109),Z5731,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3235 u64 64),(R Z7002 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3553,(R (R Z7522 u30 30) u92 92),(R u65 Z126 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z4794,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1882,Z5271,Z1882,Z1882⟩,⟨Z2574,Z6306,Z2574,Z2574⟩⟩,⟨⟨(R Z295 u78 78),Z3756,(R Z7702 u30 30),(R Z295 u78 78)⟩,⟨Z1290,(R (R (R Z4938 u23 23) u76 76) u87 87),Z1290,Z1290⟩,⟨Z2047,Z5452,Z2047,Z2047⟩,⟨Z2787,(R Z6564 u92 92),Z2787,Z2787⟩⟩,⟨⟨(R (R (R u74 Z511 74) u76 76) u78 78),(R (R (R Z4134 u23 23) u78 78) u87 87),(R (R (R u74 Z511 74) u76 76) u78 78),(R (R (R u74 Z511 74) u76 76) u78 78)⟩,⟨Z1493,(R Z5056 u76 76),Z1493,Z1493⟩,⟨(R u107 Z2226 107),Z5593,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z6851 u30 30),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4513,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z5155 u78 78),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u109 Z2356 109),Z5766,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3317,(R Z7138 u30 30),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z167,Z3608,(R (R Z7588 u30 30) u92 92),Z167⟩,⟨Z1093,(R (R Z4824 u23 23) u87 87),Z1093,Z1093⟩,⟨(R u109 Z1930 109),(R (R Z5332 u23 23) u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2626,(R Z6356 u88 88),Z2626,Z2626⟩⟩,⟨⟨Z335,Z3813,(R Z7743 u92 92),Z335⟩,⟨(R (R Z1333 u10 10) u30 30),(R (R (R Z4969 u23 23) u76 76) u87 87),(R (R Z1333 u10 10) u30 30),(R (R Z1333 u10 10) u30 30)⟩,⟨Z2064,(R (R Z5515 u23 23) u87 87),Z2064,Z2064⟩,⟨(R u56 Z2846 56),Z6624,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R (R Z586 u10 10) u16 16),Z4212,(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨Z1514,(R Z5078 u78 78),Z1514,Z1514⟩,⟨(R u43 Z2243 43),Z5664,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u45 Z3119 45),Z6898,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z924,Z4582,Z924,Z924⟩,⟨Z1731,(R Z5185 u78 78),Z1731,Z1731⟩,⟨(R Z2456 u64 64),Z5818,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3373,Z7419,Z3373,Z3373⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37466 ok37466)
