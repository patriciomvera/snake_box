import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s29450 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162419) (lf 57349) (lf 57349)) (node (lf 128104447402149) (lf 8855392005370522796062) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259970569) (lf 116011228725310) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274567) (lf 846777895753318456) (lf 7047274567) (lf 7047274567))) (node (node (lf 1006739467) (lf 3309923) (lf 1006739467) (lf 1006739467)) (node (lf 16040419471) (lf 9371783753541599313964) (lf 16040419471) (lf 16040419471)) (node (lf 114912858267791) (lf 7010402333927667777544) (lf 114912858267791) (lf 114912858267791)) (node (lf 1080994218401956012) (lf 8707908128071660404772) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1237139) (lf 12215148598) (lf 1237139) (lf 1237139)) (node (lf 12953526455) (lf 13825409102) (lf 12953526455) (lf 12953526455)) (node (lf 680007) (lf 140747017928716) (lf 680007) (lf 680007)) (node (lf 16443662515) (lf 1099008059235991600) (lf 16443662515) (lf 16443662515))) (node (node (lf 12953329823) (lf 1008918479804039244) (lf 12953329823) (lf 12953329823)) (node (lf 140200551833759) (lf 9371846814931498893376) (lf 140200551833759) (lf 140200551833759)) (node (lf 1827023) (lf 1099005860212703244) (lf 1827023) (lf 1827023)) (lf 141304358887615))) (node (node (node (lf 1597575) (lf 3244351) (lf 1597575) (lf 1597575)) (node (lf 10994736881380184383522) (lf 11275272232) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 119310502109321) (lf 1044957720237375526) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642281) (lf 1071961175657136190) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1171471) (lf 3441009) (lf 1171471) (lf 1171471)) (node (lf 7583703081) (lf 9371900847131911159852) (lf 7583703081) (lf 7583703081)) (node (lf 62128917192783) (lf 1062937482117349384) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192058063) (lf 1044928579018031146) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12416360585) (lf 15033172035) (lf 12416360585) (lf 12416360585)) (node (lf 105015911211163) (lf 9371783759039157452854) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023623) (lf 130852622024716) (lf 2023623) (lf 2023623)) (node (lf 8523817079) (lf 9003056044246666379320) (lf 8523817079) (lf 8523817079))) (node (node (lf 1351717) (lf 7084306415907579953182) (lf 1351717) (lf 1351717)) (node (lf 141300197744801) (lf 1144019866925072448) (lf 141300197744801) (lf 141300197744801)) (node (lf 1153045214564843680) (lf 936826793187737614) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 1157564758318907584))) (node (node (node (lf 10000343173) (lf 3424585) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416811) (lf 7822320299542938452008) (lf 59926672416811) (lf 59926672416811)) (node (lf 15772278987) (lf 140752455024682) (lf 15772278987) (lf 15772278987)) (node (lf 1049465172316979368) (lf 1099008062188847212) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5435940873) (lf 3416479) (lf 5435940873) (lf 5435940873)) (node (lf 34638441930803) (lf 109963645616186) (lf 34638441930803) (lf 34638441930803)) (node (lf 123709085573321) (lf 7674611221371986198536) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856946225) (lf 1062947375842476080) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1269907) (lf 1080963977066709046) (lf 1269907) (lf 1269907)) (node (lf 12953559227) (lf 7379562422871689527354) (lf 12953559227) (lf 12953559227)) (node (lf 1777865) (lf 855777391849848844) (lf 1777865) (lf 1777865)) (node (lf 13872496543862660726840) (lf 8781695117560772362300) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10847144904496058220550) (lf 100066161770526) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1613893) (lf 9372026966613175435342) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 90170691289124) (lf 1892547) (lf 1892547)) (lf 3375377))) (node (node (node (lf 10134610055) (lf 3359063) (lf 10134610055) (lf 10134610055)) (node (lf 59927477723149) (lf 116559775957036) (lf 59927477723149) (lf 59927477723149)) (node (lf 130305886871749) (lf 140752455172156) (lf 130305886871749) (lf 130305886871749)) (node (lf 15772246187) (lf 828752495148138532) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013723795) (lf 864777994370547742) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 112163608428616) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728659) (lf 8560226073697495678984) (lf 1728659) (lf 1728659)) (node (lf 132507192074449) (lf 140750105313328) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12617728148) (lf 954870336271843392) (lf 12617728148) (lf 12617728148)) (node (lf 12953575611) (lf 927843785873408058) (lf 12953575611) (lf 12953575611)) (node (lf 1728667) (lf 17180262412) (lf 1728667) (lf 1728667)) (node (lf 1711434936395595836) (lf 1153055658179723332) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 31339370061863) (lf 837756400163045406) (lf 31339370061863) (lf 31339370061863)) (node (lf 8412670170696942895236) (lf 140752454746120) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693605) (lf 936842191719497770) (lf 7315693605) (lf 7315693605)) (lf 3227941)))) (node (node (node (node (lf 548871) (lf 3359031) (lf 548871) (lf 548871)) (node (lf 101716168319113) (lf 9372026940224896368670) (lf 101716168319113) (lf 101716168319113)) (node (lf 99135754491495030974873608) (lf 134151156957267) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16040927463) (lf 1062950677867495480) (lf 16040927463) (lf 16040927463))) (node (node (lf 2885804043) (lf 3228009) (lf 2885804043) (lf 2885804043)) (node (lf 16040583311) (lf 8855337969871575646252) (lf 16040583311) (lf 16040583311)) (node (lf 8781650092566125297862) (lf 7674512142180183867400) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826572574827) (lf 1044926379994775590) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10671546515) (lf 12886237248) (lf 10671546515) (lf 10671546515)) (node (lf 1531963) (lf 14228062292) (lf 1531963) (lf 1531963)) (node (lf 581655) (lf 1062930883167813644) (lf 581655) (lf 581655)) (node (lf 9224480056519836713138) (lf 1153024870645727282) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1581217) (lf 1008922877850550356) (lf 1581217) (lf 1581217)) (node (lf 35738356260921) (lf 918839885153534016) (lf 35738356260921) (lf 35738356260921)) (node (lf 12986944728738600517712) (lf 1099009158747635724) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9445881521099733975230))) (node (node (node (lf 1335443) (lf 3408193) (lf 1335443) (lf 1335443)) (node (lf 12550774955) (lf 8264961092519480180776) (lf 12550774955) (lf 12550774955)) (node (lf 8560262142083443769540) (lf 950357389318963242) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751488355205487820840) (lf 1062957274937262148) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 10671480971) (lf 3252619) (lf 10671480971) (lf 10671480971)) (node (lf 11289668611578869858322) (lf 1144008871808794668) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 62127843418185) (lf 6125057697579801018376) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194319) (lf 8707664936990316838954) (lf 16175194319) (lf 16175194319))) (node (node (lf 828750302433935496) (lf 983075) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9224227824150620029098) (lf 7822284278442500816950) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1777753) (lf 90163174998028) (lf 1777753) (lf 1777753)) (node (lf 8523800631) (lf 7674701321951836094524) (lf 8523800631) (lf 8523800631))) (node (node (lf 10773348921001831055364) (lf 756691606870229022) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 141300197695649) (lf 8265096218100487585864) (lf 141300197695649) (lf 141300197695649)) (node (lf 876647) (lf 1153024868229808142) (lf 876647) (lf 876647)) (lf 3219847))) (node (node (node (lf 13221666949) (lf 3490125) (lf 13221666949) (lf 13221666949)) (node (lf 33538124898317) (lf 918826691014000680) (lf 33538124898317) (lf 33538124898317)) (node (lf 1679437) (lf 116012436029488) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 6789149506826970382372) (lf 7449976939) (lf 7449976939))) (node (node (lf 5436219405) (lf 3359103) (lf 5436219405) (lf 5436219405)) (node (lf 34638307680295) (lf 123157785346106) (lf 34638307680295) (lf 34638307680295)) (node (lf 132505178579145) (lf 1062924286098276360) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129722695761) (lf 855785088431358000) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671579275) (lf 100063611740214) (lf 10671579275) (lf 10671579275)) (node (lf 1564735) (lf 8265006138411358617658) (lf 1564735) (lf 1564735)) (node (lf 680011) (lf 1062942977795899404) (lf 680011) (lf 680011)) (node (lf 1007731) (lf 9003074060844199149628) (lf 1007731) (lf 1007731))) (node (node (lf 11342766215) (lf 112160789856286) (lf 11342766215) (lf 11342766215)) (node (lf 97926681079912863791333380) (lf 1080987063925211232) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 936838893184614436) (lf 1925283) (lf 1925283)) (lf 3178773))) (node (node (node (lf 13356032135) (lf 3359067) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884133) (lf 139649520484396) (lf 130304812884133) (lf 130304812884133)) (node (lf 129756332400842) (lf 140753864745076) (lf 129756332400842) (lf 129756332400842)) (node (lf 7584194605) (lf 1044925280483147812) (lf 7584194605) (lf 7584194605))) (node (node (lf 151734014066692) (lf 1008913529518686238) (lf 151734014066692) (lf 151734014066692)) (node (lf 7010591510958326464662) (lf 131954818023496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762089264516544363790356) (lf 1153035862943596552) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419347153) (lf 140750239547440) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10551960965571011592206) (lf 107215269593152) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115691372703) (lf 954865383637680186) (lf 106115691372703) (lf 106115691372703)) (node (lf 1126021966727823514) (lf 1062950674377408524) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 2089087) (lf 8781713142954398154832) (lf 2089087) (lf 2089087))) (node (node (lf 57728185999399) (lf 7822284265248361283614) (lf 57728185999399) (lf 57728185999399)) (node (lf 6912811079) (lf 14965669900) (lf 6912811079) (lf 6912811079)) (node (lf 15906709733) (lf 101165807632432) (lf 15906709733) (lf 15906709733)) (lf 3162407)))) (node (node (node (node (lf 1106053) (lf 3211577) (lf 1106053) (lf 1106053)) (node (lf 828755251310133384) (lf 102265856147496) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128106595147973) (lf 1004393987374891044) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 936852087324147772) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624270987) (lf 3309933) (lf 13624270987) (lf 13624270987)) (node (lf 130854635782286) (lf 8265060173910305767468) (lf 130854635782286) (lf 130854635782286)) (node (lf 8781650092016033906830) (lf 87970057420808) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13503521126143666995278) (lf 1153024869840420902) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10805764245) (lf 13691543628) (lf 10805764245) (lf 10805764245)) (node (lf 34638576115755) (lf 139653010145376) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827033) (lf 10737811468) (lf 1827033) (lf 1827033)) (node (lf 8121131109) (lf 1153024871048380472) (lf 8121131109) (lf 8121131109))) (node (node (lf 303139) (lf 1144030866671910996) (lf 303139) (lf 303139)) (node (lf 1441187619047702584) (lf 927847084408291392) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457315920) (lf 936836692953399310) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 141304358904033))) (node (node (node (lf 872488965) (lf 3547567) (lf 872488965) (lf 872488965)) (node (lf 129205167038635) (lf 837761897721184296) (lf 129205167038635) (lf 129205167038635)) (node (lf 8560262142083443753096) (lf 950363986388828202) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108608430249) (lf 1062963872007028816) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 113810124955783) (lf 3449251) (lf 113810124955783) (lf 113810124955783)) (node (lf 133603213631667) (lf 112162400469046) (lf 133603213631667) (lf 133603213631667)) (node (lf 7583965261) (lf 8560027915313891016712) (lf 7583965261) (lf 7583965261)) (node (lf 140203773452495) (lf 8560136020396645777450) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 972878685320429704) (lf 17046986878) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 9224227823600260169882) (lf 900819989085880374) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510288969) (lf 1062939679260966924) (lf 6510288969) (lf 6510288969)) (node (lf 17114783927) (lf 8707746011679214305340) (lf 17114783927) (lf 17114783927))) (node (node (lf 774711505958748292) (lf 6862963501421172195358) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1153027620231151776) (lf 8265069198701746569292) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 106994141370981130044981282) (lf 1153035863346249742) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293443))) (node (node (node (lf 2617319431) (lf 3457359) (lf 2617319431) (lf 2617319431)) (node (lf 26941055082509) (lf 8855392010868080934952) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 17181597744) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960491) (lf 6567806592340562624548) (lf 7449960491) (lf 7449960491))) (node (node (lf 1225023082331209736) (lf 3473791) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 93696104730989123407757334) (lf 109964048269376) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1080978823360118984) (lf 1153019370268934152) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 13577312605488510992464) (lf 1098979471933243440) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805797013) (lf 1008908582051905594) (lf 10805797013) (lf 10805797013)) (node (lf 35738356211743) (lf 7600959380553625829434) (lf 35738356211743) (lf 35738356211743)) (node (lf 614427) (lf 103358119936012) (lf 614427) (lf 614427)) (node (lf 17114816755) (lf 8707746012778725933118) (lf 17114816755) (lf 17114816755))) (node (node (lf 15503515783) (lf 10604183582) (lf 15503515783) (lf 15503515783)) (node (lf 125907840344261) (lf 1004393985495842824) (lf 125907840344261) (lf 125907840344261)) (node (lf 8929278100447367282850) (lf 91270202916902) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359007))) (node (node (node (lf 4899282953) (lf 3408225) (lf 4899282953) (lf 4899282953)) (node (lf 129754989961386) (lf 8264961094718503436332) (lf 129754989961386) (lf 129754989961386)) (node (lf 61028331806735) (lf 74770012012552) (lf 61028331806735) (lf 61028331806735)) (node (lf 110016382146554406048989228) (lf 8560118002699601379364) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14295408787) (lf 1008913530189774888) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651826838) (lf 116561923440716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098997070630109380) (lf 1153052355618258952) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1153054011731837136) (lf 1062963868517138480) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 86441664369572064459407374) (lf 954873085252239432) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140200686117023) (lf 9371954898024021098554) (lf 140200686117023) (lf 140200686117023)) (node (lf 6241820749) (lf 1071960072789655564) (lf 6241820749) (lf 6241820749)) (node (lf 14093884496544365527102) (lf 8781713156148537688168) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 57727649128485) (lf 7600959365160463040542) (lf 57727649128485) (lf 57727649128485)) (node (lf 13490512007) (lf 17181696012) (lf 13490512007) (lf 13490512007)) (node (lf 16443613413) (lf 114359947362352) (lf 16443613413) (lf 16443613413)) (lf 3162411)))) (node (node (node (node (lf 1597573) (lf 3178813) (lf 1597573) (lf 1597573)) (node (lf 1044936279962468488) (lf 113260972589096) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128106595147913) (lf 1044951123033391140) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266164902) (lf 882809991307231294) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5167489035) (lf 3244399) (lf 5167489035) (lf 5167489035)) (node (lf 62126769446957) (lf 927836089292013612) (lf 62126769446957) (lf 62126769446957)) (node (lf 5436465229) (lf 855771899257929736) (lf 5436465229) (lf 5436465229)) (node (lf 140203907735787) (lf 846770192460939306) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12416376969) (lf 14228414548) (lf 12416376969) (lf 12416376969)) (node (lf 105016045559979) (lf 7084387493895012302902) (lf 105016045559979) (lf 105016045559979)) (node (lf 1728711) (lf 107762877497356) (lf 1728711) (lf 1728711)) (node (lf 16443654356) (lf 8560172056890246201400) (lf 16443654356) (lf 16443654356))) (node (node (lf 1351843) (lf 131954482544752) (lf 1351843) (lf 1351843)) (node (lf 106115691421881) (lf 9371900858127027437632) (lf 106115691421881) (lf 106115691421881)) (node (lf 141302345375905) (lf 738668407435853838) (lf 141302345375905) (lf 141302345375905)) (lf 141304291786976))) (node (node (node (lf 4630618117) (lf 3293509) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 8265006128515753967656) (lf 1417261) (lf 1417261)) (node (lf 5167996939) (lf 1062965521945559082) (lf 5167996939) (lf 5167996939)) (node (lf 132506789159081) (lf 1062977066146562152) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1006739465) (lf 3187075) (lf 1006739465) (lf 1006739465)) (node (lf 1089971177395601554) (lf 131953610063926) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 7584096337) (lf 8560036922513145774088) (lf 7584096337) (lf 7584096337)) (node (lf 9372026984762366017742) (lf 1153025969620500522) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 2080595979) (lf 864791188510081078) (lf 2080595979) (lf 2080595979)) (node (lf 4094124077) (lf 1008906380142968886) (lf 4094124077) (lf 4094124077)) (node (lf 14564368585) (lf 1062940778772611084) (lf 14564368585) (lf 14564368585)) (node (lf 66528306077753) (lf 8707800054874742849596) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1026915284114751620) (lf 7822194193255813709854) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 581699) (lf 1080976068808933452) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 140747420860436) (lf 1876163) (lf 1876163)) (lf 3244301))) (node (node (node (lf 9597689991) (lf 3391829) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416781) (lf 105564659515436) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344237589254090412032012) (lf 140751649833016) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726059) (lf 7674611236765148987428) (lf 15906726059) (lf 15906726059))) (node (node (lf 1812127763) (lf 13087522846) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669491) (lf 123158187999296) (lf 135802102669491) (lf 135802102669491)) (node (lf 696403) (lf 1153024867827154952) (lf 696403) (lf 696403)) (node (lf 132507192107241) (lf 1044938474622779440) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 103364831690900) (lf 900827140743299136) (lf 103364831690900) (lf 103364831690900)) (node (lf 69823216705591) (lf 9371846811632964010042) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056415) (lf 127550328537100) (lf 2056415) (lf 2056415)) (node (lf 16846250171) (lf 1153035866970128452) (lf 16846250171) (lf 16846250171))) (node (node (lf 26940786663461) (lf 9371765731446508404766) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111747289221) (lf 950373879711924232) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258181) (lf 93469226172458) (lf 7047258181) (lf 7047258181)) (lf 3490079))) (node (node (node (lf 13490004101) (lf 3514795) (lf 13490004101) (lf 13490004101)) (node (lf 11476983951) (lf 7527109346167288709164) (lf 11476983951) (lf 11476983951)) (node (lf 100949364644900102929432590) (lf 1062924286097981448) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057627309) (lf 1153024869706203172) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1237015) (lf 918841537910636588) (lf 1237015) (lf 1237015)) (node (lf 66524279136297) (lf 139651667968076) (lf 66524279136297) (lf 66524279136297)) (node (lf 729171) (lf 78068546912268) (lf 729171) (lf 729171)) (node (lf 7986913395) (lf 1062977062656868400) (lf 7986913395) (lf 7986913395))) (node (node (lf 8191210140627843104910) (lf 1080973874818842696) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325087) (lf 7600959383852160712768) (lf 12819325087) (lf 12819325087)) (node (lf 778319) (lf 1062957271447273484) (lf 778319) (lf 778319)) (node (lf 141304358985967) (lf 1153055660595642472) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 57728186064937) (lf 8265060166213724373022) (lf 57728186064937) (lf 57728186064937)) (node (lf 8486430125394151096454) (lf 116009886548010) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547813) (lf 134151156957232) (lf 16443547813) (lf 16443547813)) (lf 3326251))))) (node (node (node (node (node (lf 155653) (lf 3195187) (lf 155653) (lf 155653)) (node (lf 101716168335497) (lf 954849990474891294) (lf 101716168335497) (lf 101716168335497)) (node (lf 57730333745161) (lf 116011631378500) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274535) (lf 855785095008075832) (lf 7047274535) (lf 7047274535))) (node (node (lf 1812045835) (lf 3342691) (lf 1812045835) (lf 1812045835)) (node (lf 12819161231) (lf 7527172396562072010796) (lf 12819161231) (lf 12819161231)) (node (lf 131405666967695) (lf 7674485120582419595272) (lf 131405666967695) (lf 131405666967695)) (node (lf 1067481769849749676) (lf 9003074047650059616292) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1302679) (lf 13087719478) (lf 1302679) (lf 1302679)) (node (lf 12416639145) (lf 139651802185806) (lf 12416639145) (lf 12416639145)) (node (lf 679959) (lf 87970862497804) (lf 679959) (lf 679959)) (node (lf 16846348531) (lf 140753326932016) (lf 16846348531) (lf 16846348531))) (node (node (lf 15100813471) (lf 1080976073842098252) (lf 15100813471) (lf 15100813471)) (node (lf 17114325151) (lf 7822338327135587500096) (lf 17114325151) (lf 17114325151)) (node (lf 2089183) (lf 140753058463756) (lf 2089183) (lf 2089183)) (lf 140204578889919))) (node (node (node (lf 1204363) (lf 3277119) (lf 1204363) (lf 1204363)) (node (lf 10994736873683535806474) (lf 139649252048936) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 128106595131529) (lf 140751649685542) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129453998121) (lf 1098982773421408318) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 2080497675) (lf 3457393) (lf 2080497675) (lf 2080497675)) (node (lf 7583834161) (lf 8855446056262632734764) (lf 7583834161) (lf 7583834161)) (node (lf 6510223439) (lf 1071944681372106760) (lf 6510223439) (lf 6510223439)) (node (lf 16175194343) (lf 1062942977795948586) (lf 16175194343) (lf 16175194343))) (node (node (lf 14564139157) (lf 15033983072) (lf 14564139157) (lf 14564139157)) (node (lf 138001528610987) (lf 7379562420672666271798) (lf 138001528610987) (lf 138001528610987)) (node (lf 1630359) (lf 134151156957196) (lf 1630359) (lf 1630359)) (node (lf 8121147447) (lf 9003074058645175894072) (lf 8121147447) (lf 8121147447))) (node (node (lf 10773096719422698307588) (lf 7379454321087469649950) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 106115557171361) (lf 918844283200045128) (lf 106115557171361) (lf 106115557171361)) (node (lf 843877) (lf 1062927584633159694) (lf 843877) (lf 843877)) (lf 141303352131776))) (node (node (node (lf 11074084997) (lf 3457353) (lf 11074084997) (lf 11074084997)) (node (lf 33538124898341) (lf 8265042157312772997160) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893197963) (lf 122607894986800) (lf 13893197963) (lf 13893197963)) (node (lf 1080992019110232232) (lf 140753327358060) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 5436219407) (lf 3441021) (lf 5436219407) (lf 5436219407)) (node (lf 31339772796967) (lf 112162668904506) (lf 31339772796967) (lf 31339772796967)) (node (lf 132505178595529) (lf 846751500763267080) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856913489) (lf 1098976173398310960) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1269899) (lf 1080971125167358006) (lf 1269899) (lf 1269899)) (node (lf 12685107373) (lf 7527136375461634375738) (lf 12685107373) (lf 12685107373)) (node (lf 761931) (lf 882798990016725004) (lf 761931) (lf 761931)) (node (lf 13872496542763149099064) (lf 9003056046445689634876) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 88859811120682653817520134) (lf 102265185058846) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 46734412161093) (lf 1144027563506466894) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892515) (lf 828752502127525924) (lf 1892515) (lf 1892515)) (lf 3440913))) (node (node (node (lf 11208351879) (lf 3408215) (lf 11208351879) (lf 11208351879)) (node (lf 103915460059301) (lf 123156845821996) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306155323589) (lf 140753059438696) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023324234301610) (lf 846766893926055972) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013756563) (lf 900827138461597726) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322675) (lf 113263120072776) (lf 135802505322675) (lf 135802505322675)) (node (lf 1744981) (lf 8707800026287440527368) (lf 1744981) (lf 1744981)) (node (lf 141303419363537) (lf 1044939574134423600) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12617777300) (lf 1008913531800387648) (lf 12617777300) (lf 12617777300)) (node (lf 106115691405471) (lf 9371873833230728282170) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056395) (lf 140749434142732) (lf 2056395) (lf 2056395)) (node (lf 1711434936395464764) (lf 8707908152260916215888) (lf 1711434936395464764) (lf 1711434936395464764))) (node (node (lf 26940786663433) (lf 9371783745845017919518) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670172895966150788) (lf 116009885581324) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564549) (lf 1062942981286101034) (lf 7852564549) (lf 7852564549)) (lf 3260709)))) (node (node (node (node (lf 155659) (lf 3424567) (lf 155659) (lf 155659)) (node (lf 128105521160357) (lf 1144001175227400222) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135754527527676485877768) (lf 134154579869812) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577798375) (lf 1098979474886524984) (lf 16577798375) (lf 16577798375))) (node (node (lf 5033517067) (lf 3342697) (lf 5033517067) (lf 5033517067)) (node (lf 104465014505614) (lf 900814491527741484) (lf 104465014505614) (lf 104465014505614)) (node (lf 8191291231262545068174) (lf 738678308946083848) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826572574823) (lf 140748628820006) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10671546503) (lf 13087801408) (lf 10671546503) (lf 10671546503)) (node (lf 34638710399027) (lf 139652204838996) (lf 34638710399027) (lf 34638710399027)) (node (lf 974871) (lf 90170691190796) (lf 974871) (lf 974871)) (node (lf 2007157) (lf 1153025970157371442) (lf 2007157) (lf 2007157))) (node (node (lf 1843361) (lf 1080980471888609364) (lf 1843361) (lf 1843361)) (node (lf 35738356260913) (lf 9371864829330008408128) (lf 35738356260913) (lf 35738356260913)) (node (lf 12986944728738600517712) (lf 140753461166092) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9445881521099197104318))) (node (node (node (lf 1597587) (lf 3440961) (lf 1597587) (lf 1597587)) (node (lf 11611234443) (lf 7084387486198430908456) (lf 11611234443) (lf 11611234443)) (node (lf 8560226109437932765320) (lf 950360687853895722) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807456308923179341512744) (lf 1098986071956291652) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 113810124955787) (lf 3375481) (lf 113810124955787) (lf 113810124955787)) (node (lf 11289920815357227327522) (lf 102266795671606) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 5436448841) (lf 738665108900970504) (lf 5436448841) (lf 5436448841)) (node (lf 140203773485263) (lf 1153019372550635562) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 972865490509791368) (lf 1335416) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 9224227824150620029082) (lf 864791192066850870) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510288981) (lf 846766893925957644) (lf 6510288981) (lf 6510288981)) (node (lf 17114783987) (lf 8707718990081450033212) (lf 17114783987) (lf 17114783987))) (node (node (lf 10773348923200854310916) (lf 9371702681051725103134) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 869299194305118368) (lf 8855392028460266979400) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 942183) (lf 7674701296663068655630) (lf 942183) (lf 942183)) (lf 3252619))) (node (node (node (lf 13221798021) (lf 3359055) (lf 13221798021) (lf 13221798021)) (node (lf 59927477723179) (lf 8265069178910537269288) (lf 59927477723179) (lf 59927477723179)) (node (lf 59928551710789) (lf 122609505796144) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742795) (lf 8560036937906308562980) (lf 7315742795) (lf 7315742795))) (node (node (lf 5436219401) (lf 3383707) (lf 5436219401) (lf 5436219401)) (node (lf 30239992635415) (lf 131953878499386) (lf 30239992635415) (lf 30239992635415)) (node (lf 132506252353741) (lf 1071931485487235080) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129722695729) (lf 936849882931986480) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12550660251) (lf 900827140340645946) (lf 12550660251) (lf 12550660251)) (node (lf 35738356244535) (lf 8855301948771138011194) (lf 35738356244535) (lf 35738356244535)) (node (lf 1007699) (lf 1071950177184858124) (lf 1007699) (lf 1007699)) (node (lf 1007723) (lf 1153051259596275772) (lf 1007723) (lf 1007723))) (node (node (lf 15503532199) (lf 116558836432926) (lf 15503532199) (lf 15503532199)) (node (lf 97926681115941660810297348) (lf 1144037459111116896) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 1044925284241702948) (lf 1990851) (lf 1990851)) (lf 3195157))) (node (node (node (lf 7305658333200028598407) (lf 3391835) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103365704237220) (lf 6863008545114027376684) (lf 103365704237220) (lf 103365704237220)) (node (lf 129756131049668) (lf 639585914816921608) (lf 129756131049668) (lf 129756131049668)) (node (lf 62129722466349) (lf 1062939679261065252) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1243039678052057092) (lf 1080971123556745246) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 9076653869361651925158) (lf 13422755912) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726248130400632852) (lf 1153049057083326472) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419314385) (lf 1062957271447273520) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10551960982613777399830) (lf 1144019866924613667) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140200686117047) (lf 9371900854828492554298) (lf 140200686117047) (lf 140200686117047)) (node (lf 6510321749) (lf 936852081955274764) (lf 6510321749) (lf 6510321749)) (node (lf 69827243663423) (lf 1153051260938453072) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 57727112241161) (lf 8265006123018195828766) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217785703672605851654) (lf 116011093688332) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443580645) (lf 103364830920752) (lf 16443580645) (lf 16443580645)) (lf 3211559)))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 1138821) (lf 1138821)) (node (lf 1044936279962468516) (lf 105564391079976) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 110514274869385) (lf 950352990869733412) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 1062952876890751036) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476885643) (lf 3342701) (lf 11476885643) (lf 11476885643)) (node (lf 130854635749518) (lf 8855355984270085161004) (lf 130854635749518) (lf 130854635749518)) (node (lf 1712209) (lf 801728703729385480) (lf 1712209) (lf 1712209)) (node (lf 13503584177088541573198) (lf 8707908129171172032550) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 10134659209) (lf 13691805772) (lf 10134659209) (lf 10134659209)) (node (lf 94905178124558541550665754) (lf 16107110512) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777863) (lf 101165807632396) (lf 1777863) (lf 1777863)) (node (lf 8121131093) (lf 7231979461982978293816) (lf 8121131093) (lf 8121131093))) (node (node (lf 319523) (lf 1080987068958376032) (lf 319523) (lf 319523)) (node (lf 1441187619047702576) (lf 9371873836529263165504) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 141302345441489) (lf 1044923084010487822) (lf 141302345441489) (lf 141302345441489)) (lf 141304358904001))) (node (node (node (lf 1409359877) (lf 3178821) (lf 1409359877) (lf 1409359877)) (node (lf 12550758539) (lf 9371783751342576058408) (lf 12550758539) (lf 12550758539)) (node (lf 1663051) (lf 950367284923760682) (lf 1663051) (lf 1663051)) (node (lf 132506789388489) (lf 1071971071261786192) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13892706439) (lf 3473785) (lf 13892706439) (lf 13892706439)) (node (lf 133603213598867) (lf 113261912113206) (lf 133603213598867) (lf 133603213598867)) (node (lf 62128917192777) (lf 1153011673687425032) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718439) (lf 8707709972986590625834) (lf 17114718439) (lf 17114718439))) (node (node (lf 972878685320413320) (lf 17046683715) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1548349) (lf 8265060179407863906358) (lf 1548349) (lf 1548349)) (node (lf 8120967257) (lf 140748494503948) (lf 8120967257) (lf 8120967257)) (node (lf 16577781943) (lf 9002893916859104002108) (lf 16577781943) (lf 16577781943))) (node (node (lf 1026915284316102818) (lf 7379472335485979164702) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1153027620231119008) (lf 8855446073854818779212) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1892581) (lf 1153055654555844622) (lf 1892581) (lf 1892581)) (lf 3350935))) (node (node (node (lf 2617368583) (lf 3490127) (lf 2617368583) (lf 2617368583)) (node (lf 59926672416805) (lf 1008898683561574440) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162573) (lf 17181696048) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960235) (lf 6789167521225479897124) (lf 16040960235) (lf 16040960235))) (node (node (lf 1204243) (lf 3506559) (lf 1204243) (lf 1204243)) (node (lf 105015777091763) (lf 112163071557696) (lf 105015777091763) (lf 105015777091763)) (node (lf 1080987069898670284) (lf 7674674271766769500168) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 13577312605488510795824) (lf 140749836845104) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12684894363) (lf 1080971125435793466) (lf 12684894363) (lf 12684894363)) (node (lf 69823350956087) (lf 8265042167208377647162) (lf 69823350956087) (lf 69823350956087)) (node (lf 1007643) (lf 104457765781516) (lf 1007643) (lf 1007643)) (node (lf 17114816747) (lf 1153035866567475262) (lf 17114816747) (lf 17114816747))) (node (node (lf 127005875298439) (lf 139648580960286) (lf 127005875298439) (lf 127005875298439)) (node (lf 125908377215173) (lf 950352988990685192) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 882796797167697958) (lf 1876069) (lf 1876069)) (lf 3408159))) (node (node (node (lf 11342520455) (lf 3440993) (lf 11342520455) (lf 11342520455)) (node (lf 1062952877763674276) (lf 8855256905078282829868) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100949364644900102929465414) (lf 846751500762972168) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057873101) (lf 8707691955289546227748) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1220741) (lf 11544059948) (lf 1220741) (lf 1220741)) (node (lf 9076653868811560468630) (lf 123158993305676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 972894631594852500) (lf 1153055654153191432) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1153054011731804368) (lf 1071971067906097200) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 105014166282383) (lf 1008916274136809507) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819325111) (lf 1080966173204283450) (lf 12819325111) (lf 12819325111)) (node (lf 761941) (lf 140750105313292) (lf 761941) (lf 761941)) (node (lf 14093884494345342271550) (lf 9003074085033454960744) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 31338833158153) (lf 8855337962174994251806) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503843527) (lf 950352989393338382) (lf 15503843527) (lf 15503843527)) (node (lf 15906676933) (lf 127554087092272) (lf 15906676933) (lf 15906676933)) (lf 3195179)))) (node (node (node (node (lf 1138823) (lf 3244349) (lf 1138823) (lf 1138823)) (node (lf 1044936279962452104) (lf 116559507521576) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128107132035269) (lf 1044957720103157796) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 936853186835775550) (lf 1908841) (lf 1908841))) (node (node (lf 5167489029) (lf 3285391) (lf 5167489029) (lf 5167489029)) (node (lf 7583703085) (lf 8265096202707324796972) (lf 7583703085) (lf 7583703085)) (node (lf 53331750412361) (lf 882793497022201864) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192090831) (lf 855777391849898026) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10805747849) (lf 14228676692) (lf 10805747849) (lf 10805747849)) (node (lf 103916399648939) (lf 7822257256844736544822) (lf 103916399648939) (lf 103916399648939)) (node (lf 2023635) (lf 114359947362316) (lf 2023635) (lf 2023635)) (node (lf 134706416615636) (lf 8707800052675719594040) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1368227) (lf 1144046259834699888) (lf 1368227) (lf 1368227)) (node (lf 106115691421857) (lf 1008911877701107776) (lf 106115691421857) (lf 106115691421857)) (node (lf 1153045214564909264) (lf 8707601871202370748430) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 141304291786944))) (node (node (node (lf 2483200005) (lf 3342661) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131685) (lf 8855301938875533361192) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893214411) (lf 1071972721200316458) (lf 13893214411) (lf 13893214411)) (node (lf 1080992019110461640) (lf 1071984265401319528) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3288457229) (lf 3219847) (lf 3288457229) (lf 3288457229)) (node (lf 1089973376418857106) (lf 12214796342) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 114912858317001) (lf 1153012773199069192) (lf 114912858317001) (lf 114912858317001)) (node (lf 1974385) (lf 8707746001783609655338) (lf 1974385) (lf 1974385))) (node (node (lf 3959676955) (lf 900827140072210486) (lf 3959676955) (lf 3959676955)) (node (lf 4362575917) (lf 9371954895824997842998) (lf 4362575917) (lf 4362575917)) (node (lf 1777877) (lf 140748628738060) (lf 1777877) (lf 1777877)) (node (lf 13872496543863466164312) (lf 8781587031169715273788) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1368103) (lf 8855211861385427648542) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 8265096221399022469198) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 1153024868632461332) (lf 1876131) (lf 1876131)) (lf 3260685))) (node (node (node (lf 10134560903) (lf 3424597) (lf 10134560903) (lf 10134560903)) (node (lf 33538124849165) (lf 109962706092076) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114947084) (lf 140750105501756) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846282987) (lf 8707628904894762926116) (lf 16846282987) (lf 16846282987))) (node (node (lf 10134659219) (lf 819744752982736926) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 131954281152576) (lf 105015777091751) (lf 105015777091751)) (node (lf 1745107) (lf 7674701293364533772296) (lf 1745107) (lf 1745107)) (node (lf 141303419363565) (lf 1062952873400696880) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10738679956) (lf 918841539252813888) (lf 10738679956) (lf 10738679956)) (node (lf 69823216705567) (lf 8265060181606887161914) (lf 69823216705567) (lf 69823216705567)) (node (lf 1826971) (lf 129749620228108) (lf 1826971) (lf 1826971)) (node (lf 1144052310303654074) (lf 8707908145663846449220) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 31338833174565) (lf 7084387480700872769566) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670172896167502018) (lf 936823495659749384) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258149) (lf 801734202898137130) (lf 7047258149) (lf 7047258149)) (lf 3522847))) (node (node (node (lf 13490266249) (lf 3539297) (lf 13490266249) (lf 13490266249)) (node (lf 16040419495) (lf 7600896322462261133356) (lf 16040419495) (lf 16040419495)) (node (lf 100949364644899552838074382) (lf 140746615259144) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 130307497500845) (lf 8707718976887310499876) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 2080563219) (lf 1080971124496269356) (lf 2080563219) (lf 2080563219)) (node (lf 66524816023593) (lf 116562057658446) (lf 66524816023593) (lf 66524816023593)) (node (lf 729159) (lf 855761998686830604) (lf 729159) (lf 729159)) (node (lf 7852679219) (lf 1071984262045827120) (lf 7852679219) (lf 7852679219))) (node (node (lf 8191210140627843072142) (lf 109964249989192) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325179) (lf 7822320312737077985344) (lf 17114325179) (lf 17114325179)) (node (lf 1040479) (lf 140750642249740) (lf 1040479) (lf 1040479)) (node (lf 141304358985919) (lf 1153052362329145452) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 57727649128457) (lf 918821193455861790) (lf 57727649128457) (lf 57727649128457)) (node (lf 1646665) (lf 122606956314666) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 17181179952) (lf 15369543845) (lf 15369543845)) (lf 3178801))))) (node (node (node (node (node (lf 90119) (lf 3227955) (lf 90119) (lf 90119)) (node (lf 128105521160359) (lf 9371900839435329765406) (lf 128105521160359) (lf 128105521160359)) (node (lf 99135754527527676485877828) (lf 127557510103144) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449927719) (lf 936849888300892216) (lf 7449927719) (lf 7449927719))) (node (node (lf 2885787659) (lf 3178857) (lf 2885787659) (lf 2885787659)) (node (lf 16040583335) (lf 7600959372857044434988) (lf 16040583335) (lf 16040583335)) (node (lf 131405532717199) (lf 8707502788712033533960) (lf 131405532717199) (lf 131405532717199)) (node (lf 1080994217999302828) (lf 765703199339659302) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1237127) (lf 12483584058) (lf 1237127) (lf 1237127)) (node (lf 12953526441) (lf 123159530176596) (lf 12953526441) (lf 12953526441)) (node (lf 778263) (lf 765693303332175884) (lf 778263) (lf 778263)) (node (lf 16577880243) (lf 140753461166128) (lf 16577880243) (lf 16577880243))) (node (node (lf 12953329823) (lf 112163273244748) (lf 12953329823) (lf 12953329823)) (node (lf 9371810785588751548574) (lf 8265060184905422045248) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1826975) (lf 1099008059235991564) (lf 1826975) (lf 1826975)) (lf 140204310388927))) (node (node (node (lf 1335435) (lf 3350935) (lf 1335435) (lf 1335435)) (node (lf 90068884532266470469812234) (lf 6863008542915004121128) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128107668971721) (lf 116009885630506) (lf 128107668971721) (lf 128107668971721)) (node (lf 66527500509225) (lf 140750240350270) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 2080497671) (lf 3482023) (lf 2080497671) (lf 2080497671)) (node (lf 11216124835161333661736) (lf 1080958476622889004) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 7583965263) (lf 1098966279136378888) (lf 7583965263) (lf 7583965263)) (node (lf 140203907735759) (lf 1071950177184907306) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12416458889) (lf 16107462768) (lf 12416458889) (lf 12416458889)) (node (lf 102816351084699) (lf 7527136373262611120182) (lf 102816351084699) (lf 102816351084699)) (node (lf 2023575) (lf 17181179916) (lf 2023575) (lf 2023575)) (node (lf 8523800691) (lf 1153051259327840312) (lf 8523800691) (lf 8523800691))) (node (node (lf 10773348923201055662114) (lf 8264898036627138740254) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 141300197728441) (lf 927851482454802504) (lf 141300197728441) (lf 141300197728441)) (node (lf 876645) (lf 140747018207246) (lf 876645) (lf 876645)) (lf 3162371))) (node (node (node (lf 13221568645) (lf 3391821) (lf 13221568645) (lf 13221568645)) (node (lf 24741897609229) (lf 9371846801737359360040) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772246155) (lf 116011093688368) (lf 15772246155) (lf 15772246155)) (node (lf 1080992018976014504) (lf 140753864228980) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 3288440841) (lf 3473789) (lf 3288440841) (lf 3288440841)) (node (lf 34638441930791) (lf 113262180548666) (lf 34638441930791) (lf 34638441930791)) (node (lf 132506252353743) (lf 936823494652854280) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856913457) (lf 140749434142768) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1532059) (lf 100063611633699) (lf 1532059) (lf 1532059)) (node (lf 12953559213) (lf 7600923351756606799930) (lf 12953559213) (lf 12953559213)) (node (lf 1007709) (lf 936842186350477324) (lf 1007709) (lf 1007709)) (node (lf 2056315) (lf 1153049060572987452) (lf 2056315) (lf 2056315))) (node (node (lf 10847144912192639614982) (lf 105563719991326) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 55531042086981) (lf 8855446078252865290324) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990891) (lf 846766900637040676) (lf 1990891) (lf 1990891)) (lf 3457297))) (node (node (node (lf 13355835527) (lf 3424599) (lf 13355835527) (lf 13355835527)) (node (lf 130303739125925) (lf 131952938975276) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062963875027697860) (lf 140753462091886) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1941613) (lf 855774093315014692) (lf 1941613) (lf 1941613))) (node (node (lf 7748434236364146507923) (lf 918841536971112478) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 116561655005256) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327135043605) (lf 8781587002582412951560) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419347177) (lf 1062953972912341040) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1302559) (lf 1080971125838446656) (lf 1302559) (lf 1302559)) (node (lf 140200686117051) (lf 8265096210403906191418) (lf 140200686117051) (lf 140200686117051)) (node (lf 1663131) (lf 846777889042399244) (lf 1663131) (lf 1663131)) (node (lf 1711434935858593852) (lf 8781695128555888640080) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 57727649128487) (lf 7379562407478526738462) (lf 57727649128487) (lf 57727649128487)) (node (lf 1630279) (lf 122606955347980) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 140748898172970) (lf 7852564517) (lf 7852564517)) (lf 3309861)))) (node (node (node (node (lf 548875) (lf 3506487) (lf 548875) (lf 548875)) (node (lf 128104447385737) (lf 94569274638376) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527527676485861384) (lf 134155385176180) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257863) (lf 140749837697080) (lf 15638257863) (lf 15638257863))) (node (node (lf 10403045515) (lf 3178861) (lf 10403045515) (lf 10403045515)) (node (lf 130854635782310) (lf 9371846803936382615596) (lf 130854635782310) (lf 130854635782310)) (node (lf 8781650092566125297806) (lf 747685508200841224) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826572574799) (lf 8560118003799113007142) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12282224791) (lf 13423108168) (lf 12282224791) (lf 12282224791)) (node (lf 34638710399019) (lf 131956428636256) (lf 34638710399019) (lf 34638710399019)) (node (lf 103367511432038938879508502) (lf 91270202834956) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8121131123) (lf 1153035865762168882) (lf 8121131123) (lf 8121131123))) (node (node (lf 15101075617) (lf 116559172272212) (lf 15101075617) (lf 15101075617)) (node (lf 35738356228145) (lf 7822347334334842257472) (lf 35738356228145) (lf 35738356228145)) (node (lf 1585320401457348696) (lf 140753863868428) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 9445881518900173848766))) (node (node (node (lf 7158066364012550996100) (lf 3506497) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772000427) (lf 7379535391378320605224) (lf 15772000427) (lf 15772000427)) (node (lf 8560262138234951729288) (lf 950362886877184042) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751456828358694338600) (lf 140750643003460) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13892706443) (lf 3408249) (lf 13892706443) (lf 13892706443)) (node (lf 11289920813158002606098) (lf 105565330604086) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 62128917192781) (lf 6936714436824497684488) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718443) (lf 8707691958588081111082) (lf 17114718443) (lf 17114718443))) (node (node (lf 972878685320429716) (lf 1597560) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 9224227824150619963546) (lf 9371810780636921724982) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 5973385289) (lf 855774093314916364) (lf 5973385289) (lf 5973385289)) (node (lf 16577880247) (lf 9002866895261339729980) (lf 16577880247) (lf 16577880247))) (node (node (lf 95119098552453) (lf 94568603549726) (lf 95119098552453) (lf 95119098552453)) (node (lf 1153027620231151800) (lf 954873080219074632) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 942187) (lf 1153025967741452302) (lf 942187) (lf 942187)) (lf 3260675))) (node (node (node (lf 882795696851320965) (lf 3408207) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 59926403964941) (lf 927833890268758056) (lf 59926403964941) (lf 59926403964941)) (node (lf 42336231399437) (lf 127557509644336) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742763) (lf 1153012775078117412) (lf 7315742763) (lf 7315742763))) (node (node (lf 1225023082331226124) (lf 3408255) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 65424633258023) (lf 12483231802) (lf 65424633258023) (lf 65424633258023)) (node (lf 132506252353737) (lf 140746615554056) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722499121) (lf 1044936275599491120) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12550627475) (lf 918841538850160698) (lf 12550627475) (lf 12550627475)) (node (lf 35738356244511) (lf 864793391090106426) (lf 35738356244511) (lf 35738356244511)) (node (lf 679963) (lf 140748897206284) (lf 679963) (lf 679963)) (node (lf 1007675) (lf 1153052359107919932) (lf 1007675) (lf 1007675))) (node (node (lf 12282290311) (lf 123155906297886) (lf 12282290311) (lf 12282290311)) (node (lf 97926681115943859833552900) (lf 1144046255204139120) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 1098968479770247204) (lf 1990819) (lf 1990819)) (lf 3277077))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (node (lf 1062952877763674276) (lf 7379517379178834346028) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 129756332400836) (lf 87970057125896) (lf 129756332400836) (lf 129756332400836)) (node (lf 7315693645) (lf 140748494602276) (lf 7315693645) (lf 7315693645))) (node (node (lf 1243039678052057092) (lf 107212987891742) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 9076653869361651925142) (lf 139651399532616) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704738771093) (lf 9003074032256896827400) (lf 134704738771093) (lf 134704738771093)) (node (lf 1153054011731837160) (lf 140750642249776) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10551960982613777399822) (lf 1144021520621748288) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575583) (lf 8855446063959214129210) (lf 12953575583) (lf 12953575583)) (node (lf 6510321741) (lf 1044938474622779404) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544902529118) (lf 1153052360450097232) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 31339370061861) (lf 864777997927317534) (lf 31339370061861) (lf 31339370061861)) (node (lf 13893181639) (lf 122608163454988) (lf 13893181639) (lf 13893181639)) (node (lf 15638241477) (lf 104464342564912) (lf 15638241477) (lf 15638241477)) (lf 3227943)))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 1204357) (lf 1204357)) (node (lf 1044928033423917192) (lf 109962437656616) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107132035271) (lf 122606552743972) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781927) (lf 1098981673909780540) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624500363) (lf 3162479) (lf 13624500363) (lf 13624500363)) (node (lf 3288703017) (lf 918828890037256236) (lf 3288703017) (lf 3288703017)) (node (lf 44535523156041) (lf 828750301493657608) (lf 44535523156041) (lf 44535523156041)) (node (lf 13503584177088541540430) (lf 801734195516145706) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 12416376981) (lf 13825761358) (lf 12416376981) (lf 12416376981)) (node (lf 94905178124558541550600218) (lf 139654083887216) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023641) (lf 103364830920716) (lf 2023641) (lf 2023641)) (node (lf 134706416615636) (lf 9002866893062316474424) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 352291) (lf 123158389522528) (lf 352291) (lf 352291)) (node (lf 1441187619047669808) (lf 8855392024062220468288) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 123709622460577) (lf 1098966279539032078) (lf 123709622460577) (lf 123709622460577)) (lf 141304358772929))) (node (node (node (lf 2483101701) (lf 3195205) (lf 2483101701) (lf 2483101701)) (node (lf 15772115115) (lf 7379562412976084877352) (lf 15772115115) (lf 15772115115)) (node (lf 5302231115) (lf 950373881993625642) (lf 5302231115) (lf 5302231115)) (node (lf 132506789388457) (lf 1098992669026058320) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13892837519) (lf 3506553) (lf 13892837519) (lf 13892837519)) (node (lf 837769598262853778) (lf 116560447045686) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6510223433) (lf 747672308155727880) (lf 6510223433) (lf 6510223433)) (node (lf 16040911055) (lf 1153024870108856362) (lf 16040911055) (lf 16040911055))) (node (node (lf 1269787) (lf 17047249022) (lf 1269787) (lf 1269787)) (node (lf 35738222026797) (lf 927841586850152502) (lf 35738222026797) (lf 35738222026797)) (node (lf 8120901705) (lf 765703198936973324) (lf 8120901705) (lf 8120901705)) (node (lf 1144050111280365750) (lf 1153029269363392572) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 8412490009117514285188) (lf 7527046288075924013086) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1153027620096901280) (lf 1008918474770874444) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 1925349) (lf 87970862727188) (lf 1925349) (lf 1925349)) (lf 3514795))) (node (node (node (lf 2617434119) (lf 3539279) (lf 2617434119) (lf 2617434119)) (node (lf 33538393350157) (lf 100067101294636) (lf 33538393350157) (lf 33538393350157)) (node (lf 59928551661581) (lf 1044951124375568440) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846266603) (lf 6936741473815424745508) (lf 16846266603) (lf 16846266603))) (node (node (lf 1543675923) (lf 3539327) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957927) (lf 113262583201856) (lf 101717107957927) (lf 101717107957927)) (node (lf 1080987069898670280) (lf 7674692286165279014920) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 13577312605488242360368) (lf 855787287454646320) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12684845205) (lf 107214866939962) (lf 12684845205) (lf 12684845205)) (node (lf 69823350956063) (lf 8855337977568157040698) (lf 69823350956063) (lf 69823350956063)) (node (lf 104576584825608356753915930) (lf 107756703318028) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114816699) (lf 9003074061943710777406) (lf 17114816699) (lf 17114816699))) (node (node (lf 8486322021408760414342) (lf 6863008537417445982238) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117111478853765) (lf 122604673695752) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315726437) (lf 936839992696242214) (lf 7315726437) (lf 7315726437)) (lf 3440927))) (node (node (node (lf 13490004103) (lf 3473761) (lf 13490004103) (lf 13490004103)) (node (lf 129754989961380) (lf 819749698234925100) (lf 129754989961380) (lf 129754989961380)) (node (lf 100948774286038799349235726) (lf 855758700151930888) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307900154029) (lf 7674692301558441803812) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1745045) (lf 11543273516) (lf 1745045) (lf 1745045)) (node (lf 1515577) (lf 131955086458956) (lf 1515577) (lf 1515577)) (node (lf 1098997070630109332) (lf 87970459795468) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1153054011597586640) (lf 1098992666072973360) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 8191075032088930599054) (lf 1008916274136809539) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 105015911309471) (lf 9372026955618059157562) (lf 105015911309471) (lf 105015911309471)) (node (lf 761933) (lf 936853181466918924) (lf 761933) (lf 761933)) (node (lf 115457101795695841518534718) (lf 1153051262549065832) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 57728185999397) (lf 900806794946347038) (lf 57728185999397) (lf 57728185999397)) (node (lf 13893165191) (lf 140751649488910) (lf 13893165191) (lf 13893165191)) (node (lf 15906676901) (lf 129753110380592) (lf 15906676901) (lf 15906676901)) (lf 3244331)))) (node (node (node (node (lf 1204359) (lf 3277117) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 123156577386536) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 950352991003951142) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642343) (lf 1044939577892864062) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5167751181) (lf 3342703) (lf 5167751181) (lf 5167751181)) (node (lf 4362477609) (lf 8855392013067104190508) (lf 4362477609) (lf 4362477609)) (node (lf 62127843434569) (lf 936836692550746120) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194347) (lf 882798990016774186) (lf 16175194347) (lf 16175194347))) (node (node (lf 12416458901) (lf 15033172003) (lf 12416458901) (lf 12416458901)) (node (lf 103916399583387) (lf 8264979114614571089974) (lf 103916399583387) (lf 103916399583387)) (node (lf 1728663) (lf 127554087092236) (lf 1728663) (lf 1728663)) (node (lf 16443539668) (lf 9002947957855609290808) (lf 16443539668) (lf 16443539668))) (node (node (lf 1400995) (lf 139651063988344) (lf 1400995) (lf 1400995)) (node (lf 141300197744829) (lf 9371954901322555981888) (lf 141300197744829) (lf 141300197744829)) (node (lf 1013431976446263456) (lf 1153011674090078222) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 141304291655872))) (node (node (node (lf 4630683653) (lf 3211591) (lf 4630683653) (lf 4630683653)) (node (lf 33538393350187) (lf 864783495485456424) (lf 33538393350187) (lf 33538393350187)) (node (lf 15772262603) (lf 1098994318964588586) (lf 15772262603) (lf 15772262603)) (node (lf 1080992019110461608) (lf 1099005863165591656) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5435940877) (lf 3375485) (lf 5435940877) (lf 5435940877)) (node (lf 8929061901273685835922) (lf 139650191573046) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709085573325) (lf 765686706665242632) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856946281) (lf 8707800044979138199594) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10404224882845061103626) (lf 954870335600754742) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1423172670715281452) (lf 9372026953419035902006) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 15101272265) (lf 93461709930508) (lf 15101272265) (lf 15101272265)) (node (lf 13872496543863466164280) (lf 1153035866433257532) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10846928731713944436742) (lf 774706005379743774) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1630403) (lf 954876378753957966) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 8707908119275567382548) (lf 1925351) (lf 1925351)) (lf 3293453))) (node (node (node (lf 11208302727) (lf 3473749) (lf 11208302727) (lf 11208302727)) (node (lf 59927477723173) (lf 112161729380396) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912724082885) (lf 140751649865788) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943819) (lf 1153014974101405732) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403094675) (lf 878301993499017246) (lf 10403094675) (lf 10403094675)) (node (lf 135802505339063) (lf 12885884992) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728707) (lf 1153025967338799112) (lf 1728707) (lf 1728707)) (node (lf 132507192107217) (lf 1071960072789655600) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 103364831690900) (lf 927847087293972544) (lf 103364831690900) (lf 103364831690900)) (node (lf 69823216672799) (lf 918836586618650682) (lf 69823216672799) (lf 69823216672799)) (node (lf 1728715) (lf 130849266073612) (lf 1728715) (lf 1728715)) (node (lf 7852630077) (lf 1153049061109858372) (lf 7852630077) (lf 7852630077))) (node (node (lf 22542605918217) (lf 7527109338470707314718) (lf 22542605918217) (lf 22542605918217)) (node (lf 7822338331541218279556) (lf 1004417075240370184) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852630117) (lf 846770199171924010) (lf 7852630117) (lf 7852630117)) (lf 3178789))) (node (node (node (lf 900812293645844612) (lf 3162467) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12819193999) (lf 8855274919476792344620) (lf 12819193999) (lf 12819193999)) (node (lf 114912858300559) (lf 720654014831771656) (lf 114912858300559) (lf 114912858300559)) (node (lf 1080994218402152652) (lf 8707800041680603316260) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 2080563207) (lf 107213927415852) (lf 2080563207) (lf 2080563207)) (node (lf 1405158271937331240) (lf 123159127523406) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 974937) (lf 936826793187459084) (lf 974937) (lf 974937)) (node (lf 16577896691) (lf 140753058463792) (lf 16577896691) (lf 16577896691))) (node (node (lf 8191210140077751713934) (lf 1144024267454660680) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292319) (lf 8855337980866691924032) (lf 12819292319) (lf 12819292319)) (node (lf 778271) (lf 1062963868517138444) (lf 778271) (lf 778271)) (node (lf 141304358953199) (lf 1153055660864077932) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 101716168335525) (lf 9371864810638310735902) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259987013) (lf 14161281072) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 846774597218435122) (lf 1892455) (lf 1892455)) (lf 3211569))))) (node (node (node (node (node (lf 155655) (lf 3277107) (lf 155655) (lf 155655)) (node (lf 128104447402121) (lf 1080950780041494558) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135164195684672269221896) (lf 129756533358700) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 6912794663) (lf 1044936279357980728) (lf 6912794663) (lf 6912794663))) (node (node (lf 5033271307) (lf 3211625) (lf 5033271307) (lf 5033271307)) (node (lf 16040386703) (lf 7822320301741961707564) (lf 16040386703) (lf 16040386703)) (node (lf 131405532684431) (lf 1152999579059339272) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 828753594659766310) (lf 1957999) (lf 1957999))) (node (node (lf 1499287) (lf 13087752250) (lf 1499287) (lf 1499287)) (node (lf 105565532897448) (lf 131955623329876) (lf 105565532897448) (lf 105565532897448)) (node (lf 974919) (lf 81367081844748) (lf 974919) (lf 974919)) (node (lf 16846315699) (lf 140753863868464) (lf 16846315699) (lf 16846315699))) (node (node (lf 15100813471) (lf 1144026468625399884) (lf 15100813471) (lf 15100813471)) (node (lf 1581121) (lf 8855355995265201438784) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 140753326931980) (lf 1843297) (lf 1843297)) (lf 9445881521099734106334))) (node (node (node (lf 1597579) (lf 3375425) (lf 1597579) (lf 1597579)) (node (lf 10994736881380117200906) (lf 7084369471799921393704) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 128107132035209) (lf 122606955397162) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807751488355205487820872) (lf 1044942876427747396) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 5301854223) (lf 3506545) (lf 5301854223) (lf 5301854223)) (node (lf 1466419) (lf 9372026947921477763116) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 140748226887688) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114734831) (lf 140748897255466) (lf 17114734831) (lf 17114734831))) (node (node (lf 14563942537) (lf 16107724912) (lf 14563942537) (lf 14563942537)) (node (lf 7010609527555859234970) (lf 7600923349557583544374) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9076798002143725928598) (lf 765702099425329164) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523800679) (lf 1153055657374416952) (lf 8523800679) (lf 8523800679))) (node (node (lf 88255274378863047984037892) (lf 8855193846986918133790) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197728417) (lf 9371873840927309676616) (lf 141300197728417) (lf 141300197728417)) (node (lf 942181) (lf 8707709957593427836942) (lf 942181) (lf 942181)) (lf 3187075))) (node (node (node (lf 11074183301) (lf 3457357) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964965) (lf 8265060171711282511912) (lf 59926403964965) (lf 59926403964965)) (node (lf 8634004080183119200394) (lf 122608163455024) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925227) (lf 747687701318516772) (lf 1925227) (lf 1925227))) (node (node (lf 5435924489) (lf 3506557) (lf 5435924489) (lf 5435924489)) (node (lf 65424767508519) (lf 116560715481146) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709085556937) (lf 1044909887320358920) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856716849) (lf 846777889042399280) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10671579283) (lf 100066497855542) (lf 10671579283) (lf 10671579283)) (node (lf 105565801365676) (lf 7822284280641524072506) (lf 105565801365676) (lf 105565801365676)) (node (lf 761883) (lf 1044928579017981964) (lf 761883) (lf 761883)) (node (lf 1040507) (lf 8781713131959281877052) (lf 1040507) (lf 1040507))) (node (node (lf 12282306727) (lf 109961766567966) (lf 12282306727) (lf 12282306727)) (node (lf 46734412128261) (lf 9372026969911710318676) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925315) (lf 855774099891798052) (lf 1925315) (lf 1925315)) (lf 3522833))) (node (node (node (lf 11208417415) (lf 3490135) (lf 11208417415) (lf 11208417415)) (node (lf 130304812884139) (lf 11543707692) (lf 130304812884139) (lf 130304812884139)) (node (lf 114362968260804) (lf 140753864646772) (lf 114362968260804) (lf 114362968260804)) (node (lf 7584194637) (lf 936838887815643172) (lf 7584194637) (lf 7584194637))) (node (node (lf 1220629) (lf 954870333990141982) (lf 1220629) (lf 1220629)) (node (lf 135802505322663) (lf 123158724870216) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974726248130400632900) (lf 9002947931467330224136) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057856721) (lf 1098982770468175920) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 34636696870927) (lf 105564055994432) (lf 34636696870927) (lf 34636696870927)) (node (lf 12953575607) (lf 8855392020763685584954) (lf 12953575607) (lf 12953575607)) (node (lf 2056347) (lf 1044936275599491084) (lf 2056347) (lf 2056347)) (node (lf 1711431637323710524) (lf 1153049061915164752) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 31338833174537) (lf 7527136360068471586846) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302198343) (lf 14160363532) (lf 5302198343) (lf 5302198343)) (node (lf 6778560549) (lf 97867272699952) (lf 6778560549) (lf 6778560549)) (lf 3326245)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178809) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128105521160329) (lf 100066832859176) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912455614661) (lf 17181179987) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257831) (lf 855787294031331388) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476787339) (lf 3244397) (lf 11476787339) (lf 11476787339)) (node (lf 130853293572238) (lf 7600977387255553949740) (lf 130853293572238) (lf 130853293572238)) (node (lf 8781650092566125265038) (lf 765699906710355976) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13503584177088541573222) (lf 8707709970787567370278) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 12282159239) (lf 13423370312) (lf 12282159239) (lf 12282159239)) (node (lf 33539064487979) (lf 15033368672) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777875) (lf 93469226123276) (lf 1777875) (lf 1777875)) (node (lf 66528306159701) (lf 8707709980683172020280) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 15101075617) (lf 116561319755860) (lf 15101075617) (lf 15101075617)) (node (lf 35738222010417) (lf 8855365002464456196160) (lf 35738222010417) (lf 35738222010417)) (node (lf 1585320401457348688) (lf 87970460073998) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 9408965512754617893054))) (node (node (node (lf 1089541) (lf 3522881) (lf 1089541) (lf 1089541)) (node (lf 102815948431499) (lf 8264979106917989695528) (lf 102815948431499) (lf 102815948431499)) (node (lf 8560262142083443769480) (lf 1004406082405629994) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789404873) (lf 1044949473497514064) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10671480967) (lf 3424633) (lf 10671480967) (lf 10671480967)) (node (lf 11289920815357025861650) (lf 109963377180726) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 6510223437) (lf 7674584199774221926408) (lf 6510223437) (lf 6510223437)) (node (lf 16040943823) (lf 7674692304856976687146) (lf 16040943823) (lf 16040943823))) (node (node (lf 972878684649324680) (lf 17046683683) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 9224218816401005428890) (lf 8265042165009354391606) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8120901717) (lf 936838887815544844) (lf 8120901717) (lf 8120901717)) (node (lf 17114783975) (lf 1153025970828460092) (lf 17114783975) (lf 17114783975))) (node (node (lf 125905692598437) (lf 6715389548831227346974) (lf 125905692598437) (lf 125905692598437)) (node (lf 9445602264933595545760) (lf 9371900862525073948744) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 876611) (lf 1153029266276384782) (lf 876611) (lf 876611)) (lf 3285391))) (node (node (node (lf 1105927) (lf 3440975) (lf 1105927) (lf 1105927)) (node (lf 33538393350181) (lf 8265096200508301541416) (lf 33538393350181) (lf 33538393350181)) (node (lf 59928820162629) (lf 127558314950704) (lf 59928820162629) (lf 59928820162629)) (node (lf 8255299691) (lf 765702099828031524) (lf 8255299691) (lf 8255299691))) (node (node (lf 1225023082331226120) (lf 3441023) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 93696104730989123407855638) (lf 139650460008506) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008921229322191048) (lf 7674647250169005228040) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129454063665) (lf 1062950674377408560) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12550627467) (lf 954870335869190202) (lf 12550627467) (lf 12550627467)) (node (lf 69823350956091) (lf 9371810782835944980538) (lf 69823350956091) (lf 69823350956091)) (node (lf 1007691) (lf 101158828245004) (lf 1007691) (lf 1007691)) (node (lf 8523833403) (lf 1153055657642852412) (lf 8523833403) (lf 8523833403))) (node (node (lf 15503646887) (lf 131951999451166) (lf 15503646887) (lf 15503646887)) (node (lf 117111747322053) (lf 1004392885984198664) (lf 117111747322053) (lf 117111747322053)) (node (lf 1597603) (lf 140748495519780) (lf 1597603) (lf 1597603)) (lf 3244315))) (node (node (node (lf 4899020807) (lf 3375457) (lf 4899020807) (lf 4899020807)) (node (lf 129753983303844) (lf 7600878308063751618604) (lf 129753983303844) (lf 129753983303844)) (node (lf 1695823) (lf 765686706262343688) (lf 1695823) (lf 1695823)) (node (lf 7315497005) (lf 8707664933691781955620) (lf 7315497005) (lf 7315497005))) (node (node (lf 1220755) (lf 1144021518340046878) (lf 1220755) (lf 1220755)) (node (lf 9076626847213796245654) (lf 113263388508236) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470204565) (lf 1153051256106614792) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085498367919587536) (lf 1044949469739221040) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10551960982613777367054) (lf 918844288233209928) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 17114341567) (lf 1008908579166224442) (lf 17114341567) (lf 17114341567)) (node (lf 794717) (lf 1062952873400696844) (lf 794717) (lf 794717)) (node (lf 14093884496544902398014) (lf 1153055658985029712) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 26940786647049) (lf 9371810767442782191646) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503794375) (lf 17181597708) (lf 15503794375) (lf 15503794375)) (node (lf 15638241445) (lf 107762877497392) (lf 15638241445) (lf 15638241445)) (lf 3326247)))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 1335429) (lf 1335429)) (node (lf 8560118005452542083208) (lf 112161460944936) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912455614601) (lf 1004403882979688484) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 140750106132540) (lf 15503777959) (lf 15503777959))) (node (node (lf 909820593553129611) (lf 3211631) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 4362477613) (lf 9371864818334892130348) (lf 4362477613) (lf 4362477613)) (node (lf 53331750412365) (lf 846764700003172360) (lf 53331750412365) (lf 53331750412365)) (node (lf 13503584176538450182222) (lf 828755793683021866) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10805764233) (lf 13826023502) (lf 10805764233) (lf 10805764233)) (node (lf 105016045559987) (lf 17046683768) (lf 105016045559987) (lf 105016045559987)) (node (lf 1777815) (lf 104464342564876) (lf 1777815) (lf 1777815)) (node (lf 16443654372) (lf 1153025970560024632) (lf 16443654372) (lf 16443654372))) (node (node (lf 417827) (lf 1144037463741677664) (lf 417827) (lf 417827)) (node (lf 1441187618913452080) (lf 954868682172563520) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 141302345441441) (lf 140748226936846) (lf 141302345441441) (lf 141302345441441)) (lf 141303419248833))) (node (node (node (lf 2483134469) (lf 3227973) (lf 2483134469) (lf 2483134469)) (node (lf 8633913990596238000266) (lf 7600923341861002149928) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7181279307) (lf 1044951123436044330) (lf 7181279307) (lf 7181279307)) (node (lf 128108474212521) (lf 140751448309840) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 927828394254614662) (lf 3539321) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1089973376620322978) (lf 123157516910646) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 7583965257) (lf 7674593206973476683784) (lf 7583965257) (lf 7583965257)) (node (lf 17114718415) (lf 8707718980185845383210) (lf 17114718415) (lf 17114718415))) (node (node (lf 2080595987) (lf 864791188308672547) (lf 2080595987) (lf 2080595987)) (node (lf 4362575931) (lf 8265096208204882935862) (lf 4362575931) (lf 4362575931)) (node (lf 15101272277) (lf 91262686642188) (lf 15101272277) (lf 15101272277)) (node (lf 66528440295481) (lf 8560226102284798001212) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1026913085091496068) (lf 7600833264370896437278) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 565315) (lf 9371954907919625748556) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 765693303735009300) (lf 1990885) (lf 1990885)) (lf 3178765))) (node (node (node (lf 4765048839) (lf 3375445) (lf 4765048839) (lf 4765048839)) (node (lf 59927477755949) (lf 102266124582956) (lf 59927477755949) (lf 59927477755949)) (node (lf 100344827939109294114947140) (lf 1044957721445335096) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726091) (lf 7010528450110397169700) (lf 15906726091) (lf 15906726091))) (node (node (lf 3422724115) (lf 10940039198) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957911) (lf 116561118134336) (lf 101717107957911) (lf 101717107957911)) (node (lf 1080987069898653896) (lf 8707709954294892953608) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 13577312604388730732592) (lf 936852081955274800) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12684894357) (lf 900825489529700416) (lf 12684894357) (lf 12684894357)) (node (lf 34638576148511) (lf 900822188109135930) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827019) (lf 114354578391052) (lf 1827019) (lf 1827019)) (node (lf 16846315707) (lf 1153055657777070142) (lf 16846315707) (lf 16846315707))) (node (node (lf 1384489) (lf 7084369466302363254814) (lf 1384489) (lf 1384489)) (node (lf 125908377247941) (lf 936823494854443016) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852597349) (lf 1098969579281874982) (lf 7852597349) (lf 7852597349)) (lf 3473695))) (node (node (node (lf 11342520453) (lf 3490145) (lf 11342520453) (lf 11342520453)) (node (lf 12819194023) (lf 7379535393577343860780) (lf 12819194023) (lf 12819194023)) (node (lf 100949364644900102929465358) (lf 936823494652559368) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057823949) (lf 8707709969688055742500) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14295408773) (lf 878301994438541356) (lf 14295408773) (lf 14295408773)) (node (lf 66524816023607) (lf 13691191372) (lf 66524816023607) (lf 66524816023607)) (node (lf 1098995421161226388) (lf 738668406630367244) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1990771) (lf 140751447654448) (lf 1990771) (lf 1990771))) (node (node (lf 8191210140627843104918) (lf 1008916280780783688) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200551866551) (lf 1144016568390189114) (lf 140200551866551) (lf 140200551866551)) (node (lf 794719) (lf 140750239547404) (lf 794719) (lf 794719)) (node (lf 141304358985975) (lf 1153052362060709992) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 57727112224777) (lf 9371846796239801221150) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503777927) (lf 950352989795991572) (lf 15503777927) (lf 15503777927)) (node (lf 16443547845) (lf 130852622024752) (lf 16443547845) (lf 16443547845)) (lf 3260715)))) (node (node (node (node (lf 1335431) (lf 3211583) (lf 1335431) (lf 1335431)) (node (lf 10994520700901422022666) (lf 131952670539816) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 128107668906181) (lf 122606686961702) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642313) (lf 1062953976402378814) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9887797121270128132100) (lf 3375473) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 62126769446953) (lf 954857687056285740) (lf 62126769446953) (lf 62126769446953)) (node (lf 5436465225) (lf 1044923083607834632) (lf 5436465225) (lf 5436465225)) (node (lf 140203907735783) (lf 936842186350526506) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14563942549) (lf 15033720928) (lf 14563942549) (lf 14563942549)) (node (lf 105015911276715) (lf 8855274924974350483510) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023647) (lf 129753110380556) (lf 2023647) (lf 2023647)) (node (lf 2023543) (lf 8707908139066776682552) (lf 2023543) (lf 2023543))) (node (node (lf 1466531) (lf 92369580261406) (lf 1466531) (lf 1466531)) (node (lf 141300197744825) (lf 9372026958916594040896) (lf 141300197744825) (lf 141300197744825)) (node (lf 1153045214564909216) (lf 1153012773601722382) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 1157564758318907584))) (node (node (node (lf 4630814725) (lf 3408201) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 9371810772940340330536) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980235) (lf 140751649718314) (lf 13758980235) (lf 13758980235)) (node (lf 8855486620552901755048) (lf 1071986464424575084) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3288457225) (lf 3391869) (lf 3288457225) (lf 3288457225)) (node (lf 1499191) (lf 105565599039546) (lf 1499191) (lf 1499191)) (node (lf 132505178595533) (lf 6936741458422261956616) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856946257) (lf 1153055656434892842) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1302683) (lf 1008913531129298998) (lf 1302683) (lf 1302683)) (node (lf 106115557187757) (lf 1144014369366933558) (lf 106115557187757) (lf 106115557187757)) (node (lf 1843417) (lf 846770192460890124) (lf 1843417) (lf 1843417)) (node (lf 13872496543863466033208) (lf 8707908141265799938108) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10847144912192706764834) (lf 9371720695450234617886) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1663171) (lf 8855446074954330406990) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 765702107344224292) (lf 1990887) (lf 1990887)) (lf 3326221))) (node (node (node (lf 13355786375) (lf 3490133) (lf 13355786375) (lf 13355786375)) (node (lf 59926403915789) (lf 113261241024556) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323595) (lf 140750105600060) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846250155) (lf 801730896981262372) (lf 16846250155) (lf 16846250155))) (node (node (lf 12013707411) (lf 864777994168983582) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 139650862661696) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990867) (lf 7674728314962298044424) (lf 1990867) (lf 1990867)) (node (lf 141303419363561) (lf 1098981670956531760) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12617777306) (lf 927848738507571264) (lf 12617777306) (lf 12617777306)) (node (lf 11732696719620923932726) (lf 8265069188806141919290) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 2056403) (lf 134148203610124) (lf 2056403) (lf 2056403)) (node (lf 1711434936395595868) (lf 1153052359644790852) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 57727112241189) (lf 8264979101420431556638) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412634141899923931268) (lf 140751649439752) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693637) (lf 855777398426681386) (lf 7315693637) (lf 7315693637)) (lf 3195173))) (node (node (node (lf 1138699) (lf 3228003) (lf 1138699) (lf 1138699)) (node (lf 16040583339) (lf 837764096744439852) (lf 16040583339) (lf 16040583339)) (node (lf 131405666967751) (lf 639585917098639368) (lf 131405666967751) (lf 131405666967751)) (node (lf 1080994218402152620) (lf 1153035864822644772) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 3691241495) (lf 1144021519279570988) (lf 3691241495) (lf 3691241495)) (node (lf 106115288719529) (lf 131955220676686) (lf 106115288719529) (lf 106115288719529)) (node (lf 729111) (lf 1062927584632881164) (lf 729111) (lf 729111)) (node (lf 16846332147) (lf 1071986461069115440) (lf 16846332147) (lf 16846332147))) (node (node (lf 1319071) (lf 1144024269602144328) (lf 1319071) (lf 1319071)) (node (lf 17114325175) (lf 900825486644019264) (lf 17114325175) (lf 17114325175)) (node (lf 1843423) (lf 140751447654412) (lf 1843423) (lf 1843423)) (node (lf 141304358953151) (lf 1153055660998295662) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 92919941079177) (lf 927828392710619166) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120437257) (lf 122608164274236) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944167) (lf 855781796473192498) (lf 7449944167) (lf 7449944167)) (lf 3326257))))))
set_option maxRecDepth 524288 in
private def p29450 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22343658fbea09306cc0eb81fd196e082c670860310061ea43f59037832606fc0e082c900a6336c13e8c829033331481b8cc51032335412a8c76a077181482f503983260b140df81bd0c0a014c672828119053f7e36286289f0f19fc67486bb0db61b946728ce10e723f7a40cccc510323e1c63b50178dca33a2806c3b70bc613941e64f8784721ebc64481b303ae33140cc823f198219640dc9039201a08dc66783090632065c06b8cdb0176320c140827919ca32dc30282c9202d1ebe0cc8f8688c311842b441b383321ebc11c81b30f5e40dc662481999c6096463b47afa076339c8248cd50eba338c2fa904919aa40ec673881920ba00540178c7719d21d746718cd3198a066483186f70df641846678cdb05760e2c0d9830904ca0cf43d78cc0a0c7412466a903b19ce41740178c770096337c0238c8919d21d7467184e5198a06640d98265198206543d7906519b6418c66780d7061e03b415787c920cf22e4400506587160c3419e5063903233a4669839f05a60c1a830c1990dee1bec66782d30571417e13f8ce4a0a3201445487f4836f06642f781b69033414481d8ce7198a33a482f8ce10dca2f64662903b19ce41740238c890096337c272905f19c241442fa906103c2206465b5061808e012c27b8a1aa0bf07e439c8a20a0bb414482dc5f520b306640db50578506320a40cc60f0c791eee03285268f5f02140ca8819103a1e9c3d787f10f76088c04f86470ca2112467286db0cf941561dd83e2a0a701a42935051a092335481d8ce7209f1d74671504d850a336a824d03b19ce331481e8cdf0bc641242f785f519c2338c3658c7708da115452e82631982411e3268195208d412681d8ce7207a337c2f183b7033206cc0db826304d200bc0238cc118ee338c6448195010a193422a84e504460f343f888b9106540ee0cc85f92076412466a82630365412681d904904ca41341148c7719c640f466f846d08aa2b0a826d03b18ee17e46628199061206dc00a8ff72097333c1858cdb04fa3f6a824c5f9208b06640d9503b8bf206640d98cc12092338c32685f92076065481e8c7719be021422a85df2089412666085f9033209a466a904906120c3c6678ff7002a06da824cc7704d233546608195198a40748248387071e0e2c5088cd319b60dcc183504998ee09a466a8195198a0a7480e5047810a11548224fe983323fa27f0c1991fc14116338888d0f4e1fc4111504399ca41061448c82912733040eb81fd041632dc6708603037e409411147b38f66224a81fc8b90fd140f60cc804b0bf606da81dcce3198a1aec3658f8919c2182431e47ed8f561fb2441d0350c9a1fe42d887b3110540e611c8cc50332004c0dc903798ee17d412c8ce29f7f19c422484551f7e337a243c3bd00ca121c30883f89fd73fac66050358c9a0882819c67d2063195432b8568a05340a4662502f854a40b63f488b90ff5074e2e8802d03a617440168733021e0bc2806cc77002633140cc825504b23354671831b201940ae0cc85f90e0206e400a82b8a05331dc813c085047e087a812c7eb204722ec3f9502181ae0aa280fc145065540760428249067a087c8038818a037115452e5019833206e280bc2a910061ea43f581bea02b401c3db4fe383323f8a809c3bb009617ec1ef50118b8a19fa807c3bb009617ec1f0500d8cb208da805c193037d40260cc85ef0365401e45c87f0a00b338c2fa81b8a0071fac45d8802a003001c1564fff8a8210ba7fecfbb02c11ef643687bc9ff714e427a4ff98f7220de45488369fef1c0415d41b1833206c27fac199009617ec0da4ff3911e3fc645487e09fdf178401d81aa9fdb198404a82369fd70c6c66a4fe98bf21c0415d801503713f9e3d5887f0b613f9613e8fdc9fc70c5c7f0c2b5056e00542db81b89fbf17fc3144fdd98ee3f6e05d8c828d0b14dc2ce46818d0216d43424fd9832a014c0e04fd7814e2e427eac7c11fa7232c3e84fd18e021c6a7e7c19f0282051415d4fcd843208442f7863a9f9702442b449f38e421d044d3c395115e22c441545958afe165c2ca87870ac612224d1c9a7134627d431089f29087229442149a9938e274430f89ce934f3f2c4d4861f134d3f2e3118625140d191637586438c8a16cc3214fc98afe136c29b8526996307940ec8cb09f8f04fc0ba4fc58b023eba7e1c41f0822149a7e0c65b0d711d6629385690e0617443a9873488631d643ab85d082930524016442b8862144c2154fbf877613bc2fb83e28cbb06642fd81b88cb7197432d85689f7b15040974fbb8282050c0164fb98a8204c27dbc8711f6b230442c4fb3918221c2429c4430921085e0cc819b042d1dde2c185270eee15a23c1c5830a4e1e0c2b447b58f6a214a282c50b0a0a1dba7d8c22905213ebe1f6848e9f5b0fb42bf84c109153eae3aa878a9f5310ec2324c93992a32341618c929f4f1d5438382ba9f4b15f409d874f02da3e8e3b78fa18fb221e446941338e661742094c1330a2e04a2194c31d012608da193c3290ace0c9a7cfc5ff0ca21a420a3c109028e05f27cec5eb0c753e6e0a581769f33148428a8f9780f610b27cac92d125617427c9c17f1f193e461a88f8a9f1f15dc295856b0b193e3609f81769f1703fc0b54f8999ca338c3608cc49f0f011c0dc4f85832a0c341104f8381be0ae27c0c191034d) (ReplayFast.packedGroup 6 0x75c66782c70fe61ea43f581bf1fb20b246418cdb0b4e333c65b81b303ae056466081950372082c6708603058e1fcc3d487eb037e0b2466d8fd9190607040278897059633141448ce50d8a1a442378fe5016d0b1e65b81b30372082c670860302b233040ca881903ae0b1c1888cdb17ae0564660865110fd169e144902c858f0654110821f0b5a001400581c120060aba0dcc159196e33040ca81b303ae334c10c85ef0b4e06e466782c3037e1fac3d487f310060b1c0ac8cc1032a20643d78c8901ae0ab42d68bd6858f056466087ab0bf906e62d38cd302b232dc6608195103206cc0eb82c719b60b140df87eb0f521fcc0dc9029061a33541348c7719c602143268222837306cc0eb8cd3196e0b1c66d82c5198a0e340ac8cc1032a169c0df87e90f4e20643fd82a50d761fac3d487f3106608642f7819911ea06e4146802f0096011c3048c7719be32247e68085204e0fec11183090b4a3fa41e584e519cd0c9640c880f14b10b1e1638cd310321a5c1928a589f1306543f487f103822f6e0028222901f0d9c1b08fe08d2f33141c3838f19aa0c5c1a342c78b4e334c0ac8cb71982065440c81b303ae33144078ce50ca22f6c0df81c11fb20afc1638005009e320c11187f10fe61e9c3d487fb112e1a5c1c3838f19aa3274134831702e63e241c287690d1d1a5e64181591982339432881b306920b2c0ca881903ae33141528f8904d233a466a8c77193a05cc1d080b7138a11bc34b8fa520392f6e0ac8cc119ca19440ca88190fd61ea43f98bd78f56088a441c38f0549169e6698cb70b4e0b1466d860510ff3394407ccc505123f722d3c1591982169c3d5c08518ed17761448cda8b4f06cc65b860519ca16a40ac8cc1032a20640eb82230fe61ea43f581bd00a6320c1448cdb02b233040ca81b303ae20642d482230fe21e9c4078cd311063312166d04119b50b2e2ee85a7059a333c16580230026056465b8cc1032a06cc0eb8199041633840dc86030b6e06fc15f82b88bbb0b2c00981b3033208642f781b88b4f0b2c03f801302b233040ca88190332169a166c2cb00fe004c0ac8cc1032a20640cc82cd0b4f1fac3d487f30446193480242cd80fe0b34165801302b232dc6608195103206cc0eb8cc5033206fc0e08fd9057e0b0c16480071906334c66d80a904160a246708ce50d8a194411187f10fe61fd43d387a90f561fec44b8805054a1a3c1c38769070a0c2415786fb037217e467342cd82b232dc6608195103206cc0eb85a90b56180c1118ce10fe61fd410587a90f56334c3f5880505990b2e03f8159196e33040ca81b303ae177466785fd0fe61fd43d487ab0fd6201416585ab0c0633841058cd3059b0b0c80081bc8597056403f85dd199e17f43fa87ab100a1fcc3d488970fd61fc43d388850ff632dc6608195103206cc0eb8cc517b62f5c0df81c11fb20afc16182c9059a0b2c00380571906334c66d80a904160a246708ce50d8a194434782a50ed20e1c1c28309055e169c37d862b0c5214d4286873f10c2232c45545fd82b233040ca88192052088c187864d19aa09a467145dd82b2177413885fd0bba33540d981af00fe008c0ac8cb71982065440c81d703322f645ee8c77103e06fc0e08fd9057e002464182b5057202341848757065a171437b8701043e0a2467387f519ca1eac328887f0b62175c2f18ce119be118480986390cf9207e0ac8cc1032a206466287eb0f521fcc8148223061a194466d8ce505123f6a2fec5dd19aa01fc0ac8cb71982065440c81b303ae33142d485fd0c0a180c1118ce519c21fc43f9820b0f4e1ea466987fb103e0e3c15286bb2076338c3298c770176320c05682890d72336c3b4830d058a0d7a81dc1590bba199413845dd836601fc0118159196e33040ca881903ae33141348ce30c9a088c3f887f30f4e1ea440787eb0bba0afc44981bf037a334c302805319ca320c1448cdb11070e3417e45dd84d2338c0d98159196e330440c81d7198a066415a82b906120cfc18b86f70e02336c67385dd1106180c670820b19a60e341628aac910706540e08009110540b63288ce49f7f32741d38ce8864b3efc64e42638f4a003a0acc263205a17bc824828104fa336c0ac86bb1f12196433f4159836640b41008cb702b2334c40c81d7198a0e34192502d84c6056466988190366338410c8277038e336c52a82c1199e40ac673873914cd3efe1d08ce884c733140ac8cd304c633541c78265103206cc0eb9049050209e413e8f89196e336c192c2a5205a40e217fd03900a6336c81d81c082b333140ac8c7705023f6a0acc1b3041633846628ce50d8a0564184881903320bfc53286ef0bea19640dc8013046d0bfe0d9820b198a33940ac826304ca335467186ef18ee412c0d9820b19c233143628309066e06cc0cc8adb05fe1d7415b870119cd05660d9905f2092082c6708cc519ca1b1413e8cdb02b2099411486ef159505660d9820b19c2331482f8ce50d8a3efc66788190332295c532831b064a1bbc3798cd50bea0e2c0dc8a59008e0ea40ac505f8502412282ec5f50cfd41266418cc5017631da7f2c17319393efe0d981fd196e3efc1648cdb1fca33127dfd0490366082c67081fd196e180c0c9881903ae33140cc82ab20420aa42d385ad0df632240038ce7008e070c2fc81b90fd209943d38ce318ee)) (q (ReplayFast.packedGroup 6 0x1f743f981a50b4a206240fc0610a4d165628985150b29207644d881c9033022411147a5a00e1f72309c19f0e0e0ae22d7c86d1071169e81f87dc864b06440d540ed8be21c5a071cc8902ae3272070c24518ed034e30585d080cf0fc40164015876e13941e5400d998a0564657800d03b232dc0eb82d5033e07c4670860f03aa019c034801d17b22f7415c85b70e0a149c2a08640801b33140cf8159195e064400a82d501a60c2440c8cc10476038407181d5040a169c67080ed0dee16bc3ee88b90fe221f42ee800d01120c9467245af82b232bc163c191034903b60ac8caf0476067c0c88f8301da3224672803b050e069c64187dd011222e43f8821e81c7056465785bf0c26183c6728ce10bb603b2070c30900c6038c641870101c2339a076c19f02b232bc0c8823b0ca208843fa88a90fc2069c01d8f831911038e16a819f003a0ae2070c159195e17940c8823b0112087c3fa88a90fc20692069c01505aa067c07082c701a5038600a82d5033e16fc15b40d3998a005416a819f02b232bc0c88bdd03aa081467085db1032330411d80ed19aa0adc15a86f701a6038c07080df191200ec0d187dd11721e943f8887d001a3394142828719b605f46418089044617742d7800f07c6029467483a513890f8e1a6834b1381003632885ff001903b60ac8caf04760f8c3ee88b90fe203b40448c83050e0a0c6728cdb0ca23e1240cc01504f24122076c159195e093c0c882230bba1944186904d19c900566628159195e064400a88b90fba203c2d380ed034d169e0ac8caf0bca339c38085a6901f056465787ab84a231da2d3c5d30e2d0f8e0ac8caf049e0c7e0ac8caf0322068c0ac8caf01db00dc63b4015996e3314076801486373394169c6050ca23e22076c7f10fd205646578191057e0b4c0de85a90c0a00140298ce519060c6c11180ec86370564657823b01db0a046604015996e33140cf8159195e005415a82b90b6e17143808ce7101e056465785e506121fc40c883e319820c7c18d8cdb19aa0e2c0d287df11761ff415280ed0d76338c114867e87c71fc43f48221043e16a400281c081db0c240ac8caf032240d4660831b0eba335200ac7f1198a067c0ac8caf0322008c00a802b01a6038c07080df191200ec2d387ab056e16dc2e287070e0a1c0467385e503521f843f188a91136223c3e68819103e08dc43f8cd504ce338c0768159195e17945ec8bdd09c6139466f83e107c63f0c2248ce10d9619c243fd04f02b232bc01d8bd917ba03b427184e519be11841f1481f82b232bc0c887f117ae330240cc159195e08e411d823719811eae0ac8caf0f56203e127823b1fd51eae1848159195e322401d81910442330418f831b19b633541c587a90345169e0ac8caf01be322401d87f10fd232dc66281910b4a16a40df81c1000a014c64185a706121774660831f0636336c66a824f071606a43d4c7e10f4f22a42fec81b067917760c8823b043d169e06f8c8901c2038c0118cc5033e0adc2db87070e0a169c6718159195e00ec0c885a503521f8445487b90fbe22ec3fe864717ba177466086510476339410f828919b60c341a5835706b233542fe83a507461e240bb89d28bfb3e4c4e245dd82b232bc01d827d046e336c11c826718ee33541c5809f054a112435d867c8b4f19343248cc105023392169c159195e064415f82d5196e07640df42c7803a0ad20dcc5390a4d06ce03481d482b333140d981d7103205646608195037207f41008cd319c20b1c66a838f05a6336c18690290fe21e9c3fd82a50d8a339463b80bb064b0a1c64142c783660b1c0dc820119c207f466981591982065440c81d7198a09a46718c770c9a1b2c04282230fe21e9c3fd82a5071a02ec82b8cda858f06e40ac8cc1058e1944672828720910b1e0d981b903fa334c66282d319b60e341638cd510323efc52c42d383720a0c824400d844600342d842cd91522222165c6530cfd05360a7814d00590b1e66281b3037207f4669838f06660564660881914b20b1c667830f14ae0d8419342c7998a06cc0dc81fd19a60e3c1008ce102b233040ca881903ae0c9466d830d0442071c3f8902b0f4e339c3fd88850bae0a9436286cb19ca338c2fa86531f0d06e61638cd5198a0b3464e838b19b606cc0eb881902b2330465b81b90416338430185fd0596065463b808504461fcc3d487eb112e07047ec804f190605cc1698ce50d8a1a4423780b685a732dc0d981b90416338430181d702b233040ca88190bfa31dc04282230fe61ea43f58fd9190633141638cd5059a0e2c2ee42cd858e33540d981d7103205646608cb70372082c67086030bfa3e243d387fb198a0a943628ce518ee02ec2d382cc858f20640dc82d3058e1a5c52c42d38366075c40c8159198232dc0dc820b19c2180c2fe8f890f4e22344428cc504d2338c63b86cb0baa411c315867119be0fec2249012858f0b1c0dc87ab05a63f8a3d5c1b902b220642fe8cc1032a06cc6628cdb051a203c3d58892901f0d4c53486a7054629922fec1591982191c326865119c633942fa85fd19d2200e36d867e8d2f0e9467445fd82b233043288ce50c9a338c65b81b30372082c670860303ae09a466a8c77010a169c66d82891906207c7ec45a782b233040ca8cc5061a0e2c80e42c7996e06cc0dc820b19c2180c0ac8cc1032a) (ReplayFast.packedGroup 6 0x3f3439d4fa39f4605aa81dc0f5020e14ec096503989b21c4c2755037866e0e42816c37701c10b260b582c9072940ae155839290b313ac42c885f118221e445688cd118e1cec3b686bd0ebd40a67dd815aa0433ed445646418aee14cc2b786409ff7136c7fd501786de0eaa40ac8c11029401626c83c309cd20264658808a00304fc2c281030a7e3e342cf839d02bd1ab63568fea9fdf224c4554861919621842864feb8e561cbc2e8483f86a220fc6724fe98aa621fa41fc7d1066e20fa417c831105d3f964688851914a21427cdc57d06ba3e6a7f1c76f115216327f0c61f0cce3cfa7eec5350c3e1d021b4c13f06d1162629884b30b113f6e26f85689fb33eec0af4fcd8a0e102a7d0c74710fd0d8e2c283629f371d1c7d08f8a996f14c425a858a86c70d8c7cd4877904e20b446588790fa221dc65b816a8fb720c43ed4fc3859e202e458880a9f7f199c7be4fb387221d3c09d88270f4b232c3d24fa19f4221fa17ec2fd02d522fe46088bf0ec93e4e413882d119621e43e8887702d6151c2c642ab855623227c3c5851f0d3e262c2810306f23e4a7c3c3791f353e162c2820586f20812673c6a5091131de63b87d097af1d4c3a885d08fb31f645eb839289eb136c27a44f1879e13c2672c0ff100d338e2f4867e99c3380c1c78dec99bf10cc2354cd389b613c2667c87910ed331606f82b499830fc42934cb789fe1632657c6ad0d661742644c74d066e1d8a641c6990d3e17425eec57b17b931de465886e8f4b15ec3d243698b0a0da4086817697bb163443788cb0f4b1f4446487a497b7062c0ae4bd990ee2f5e43c882c8f4f1e9c42c48f58e8e3e3c43f88a990de224e46588c8911f15ec39483530edd222607a815c90ff15ec394835d0edd216e3b788c9107f232c413839090730d542be856f04421eac45f84fd118221c42c6482381e603bc016481987da10ba408c5dd0ec5203e46088be900f15f41a6813b02d520162068859118220fa400c5dd1f1d1fc6458885a8fd3136429584eb1f6e3e3a3d5c57b0e8e08843b787a9917e1e9e46088cc8f4b05ac285876e8d2f0dec3c44685820604b2320c7630b1a17767d988be8b5b21e43ec431f90ee21e445a42fd87220b263e882ab9196209a154c1070e620bb2110c7470ec508160818f9a837f15fc34241a7807e069a0d9c53909e506ae1e784f281c7185c30a852681c31d54006c7310f11002e0cd86170365000e0ac8caf198a1eac0df8cc5001a333c0ac8caf03220aa465b800319c207c418f87dd11721fc440080e1055e002c2ee80e281c333140ac8caf000633840f8831f0fba22e43f882a9196e06fc0c885ad0441000e0ac8caf03220b2400185d30bda06ac01f8cde80070b240df82051912038400142218442038e3d28cc0800700346678159195e064407182af000606ac2f385e519be206467340e3801a333c37b86fb0e2e339a070ccc501c2336c0718cd5071606fc3d38804840b0b241548cb70556334c102860f02b232bc0c88fef19c6405c31e42c981c2336c66280e319aa0e2c0df87a88557038466d8cc501c633541c5800d199e056465782c103da0c7c3ef88bb10220bf2071c1bf198a038466d800d199e056465781910556334c16081ed063e1f7445c88012042038a155c00d199e0b2467386fb02b232bc2f282a9196e08140df87e9040a183c0068ccf02b232bc0c88bd917ba0afc16f82e1055619044038cdf113600fc41142c9855232dc102860f037e00346678159195e2f645ee8697060e0b7c170864119be00fc41c80d7059232223f4c697060d0b260708bdd19d2183c1d2880e855333140ac8caf03b2003466780e119b60b240df8191063e1f7445c87e9100206f400382a89073183c0068ccf02b232bc0c88bd917ba0afc16f82e1055219044038cdf1136179c411c7e3035520662fb84ef0e39203e10285eb060e18f438e871705c2047436f86850dfe1e3c3ce47e18bd218f2320c5ed1f8619020dfccc501c2336c0068ccf062233040df87a584f23f720dfc0e119b600346678311198233140ac8caf032232dc16481d90f4a320c1408ce50c0a06fc3f488b90fba31dc0ac8caf03b2094418f47a5998a05646578cb703b2003466780e119b60b240c88053037a1fa445c87dd101e0c7a2d2c2390cfd0c6e0c88311048e40d217fc5bf0e2d0b4e2e28716835306440d440e181c2075c0ac8caf198a07b40ec8cd3196e0b6c674839f060d03860ac8caf0322038465b8277050a0a0c6628cc119ca320c11d85a50fea22a43f0831e81c303841698cc102b232bc18f81a50fba320c45c8289063503861698cc102b2038465742d3801a333c0ac8caf04fe33146728605206e1fa445c87dd0f560c7a006c159195e06440068cd3198a07b441188190fba22e43f487a5196e20e466d82d3198209f417f8c8285a720e466d87a5196e208c40c87dd117200346698159195e33140f682d3034a410a41cc7a5196e208c40c87dd11721fc43f4800d19a605646578cc503da06441629039037e06f466085a917b51e9641188190fba22e43f88159195e33140c88c770176320c143827919ca330432887a49047203c6624819801a334c0ac8caf198a07b418f47f39046226c3fb47a5810a088a2d2c6511031069602981910b4a07042d185a9034a1e9440c45a583221fa43f588b91176))) (q (q (ReplayFast.packedGroup 6 0x43f6394906ca16b210443490b4a1f717ec82a50f98a4a04c287bc50908e943d61ab813b213143ce0829092a1e31a34877c47908ee1424876c55102d143ae449884b21d31d1c346876d0a0e11e2873c38102ed20161e18571100a13a2872c0a71101438e82184eaa1c31c1c7c150dfa0fe1d7a86ec4731fca1db286dc4cd0a7a167286cc13f021a0df40bb50d79082101a86ac54f0ebd434e39883810f1d40d609d9034a1971c8486550d1814e2292867c8510fad33060308cc0a19b142c39f50cb8d1a1db2864c54f0ed93fa62a9876e846708cc1964f8b9fa6224c34dcfe91f151106220869b0911431e3a390c58e421db2857c7d5109e229245cc8b90ad121fe1ae90af10fd430e3a790c18e421dba242c65b090a111a85fc3c3215542f621f8466a1771c8442c50b987ce11d285bc04507b942d6389861f1f9942ce2f8867ea16310f42b450af91a616b40b750ad8d521232855c56b0e263e3c7dbcfb709cd42a6454858ca14f3ed4438858ca14b115c423885ca14713a47da88710b15229e23986d10f6b1ed445350a18bd60bfc7ce509f821200b2844c72120db1d1c3b7506b8cce1b4a834c5f707bd408681084e68e3b10ec24447198e3a16dc38c50358e9e0d5c7d150278aa211d280ec56b0e2640062c58fb709d51ec63d888629f4b17b41ef4f93838e0a4a65bc1c705e1232e465873a9963098c3e4465d80961972465c507080923067e9886f055922ee21a847288bf117c2b448b9887e00b2458c041008a13ca087c10f115f017c29345798af241b2452c57921111f0e24f87c28aef15dc7c948778aee21da44ec1952039226e09d906a912b14b483447e98ad61fa2445c189200122061ad8fa490bf130c42f487d8aee32da0d3c5e7034d21e60f18cb090d706548134591832a40d20b6c57d02d906f60c981bc855b15dc2c84197832e0ab2157c197055d07060c981c0838b064c0e24223832a088a10fc195043d08960ca8224844f065411343c9876e0f221e5c3b707950f361db83cc88eb15e423a44eb89b213aa273c4d909cd163e2bb858e8edf15ec3b741718afa05c20b4c57d02d105be2be816e8ee315ec3b8476d8af61db23bac57b0ee911ee2bc847a88f315e423c44738af211ca23bc57908ed068e0c881a28f9f21e43e74835917620d23e5c8bb0f951f7e45d87de908f229442347c5914a1f12286c8b10a1921a645888ae907b230441e4845918221122aac8cb0aa9204e4658812904b209444e4867904a222a41dc82510751f3644d87cc8b6322e42d842639172098a432c8b9112916c643e85b090c722042d8455590d2155241ec86b0aa91436432850c8f9f219c28647ad90c614321f5c83d07d504f63e7813c801f1eb4007509d8e42411e3a7813b208d426e30181c38326070a2c4c5770b11426607f816b8afa05aa2c5c5770b15425e01182ba89e314e42785095827e05fc08181768ee715ec3b94f918afa3e427d7c4c31f5d33160cf8cc48367136c0d9500d807a40327e3c5851f8d3f462fc8fd09fef067c7fb4fab8b063eaa429c58110a53e9e0cf8fa687b70eec1ed43e187760f82384c4df0e110ca60ce832881cb138407241b5833206d20eac19b03a916862bf85a08b3f15fc2cf459d8afe16722cdc57f0b3513de26d84f689e7136c2794447877e111a1eec3bb07b90f7e1dd83de8917160424543f9877a0fe211bc19d046d12362c0848c89131604244448f8b02123a248c58109211e3e2c1878e8f0f160c3c3478b8b061e2a15dc19f05750af60cf82bc8573067c15c42b5833e0ad215bc19f056d3e0e0cf8f8282f716140bd4f8d8b0a3e320bac58502e905de2c2817682f316140bc47898b061e223c6c5830f19420e29e908282970dd40a5436983020da27f6c19d1fd9051e2c28146a12700b44118101025541a62559068a1230114233417d8b0a05f2847c3ef0a4d4236073815aa11712b43338f6aa11305a42a884749fdf3fbc39f50878b7e18f2842c58107da149a841c57f098e1672840c8c7109321e4424507f9062231a83ec5ef0c7d1a5e2c187550d2d16362bb858ca0f70be4391873ea0f312f42325077915a1cea155c2ab07291f4627f87d0a0eb209c1c94841916221027d7c6a91f5d41ce3a088ab1193232c2bd88c90edd41c618f8740a0df1d3c2bd83590e521dba5eecbdd09fe13f47d1506d8da211cc66fc66519bd1f0e03887c2a0d714cc3a7835b17b941a6312807107861032006c585070200327d7c585016a3eba274c4d909d1034603880d0859315f416447d18afa0e54413882b119622c43e888af02d6142c3a047c3a0be033c42088b10f8541961f3840aa0c71b5c45788b1114121b61508efc8f63003c43687b09f1715f41ae8f8aa05b160c8164ce7825204ac083830690bf0fb4673483190f2217a3e3c8310f8d212e465884aa0c3182435c42058afe061c10244f189b613c20d5c4db0355417e312853500e20f9c24f840aa0af20bc1cb48a3914a228a827ce250716385a826c8270729412e2618fc485fb15f417e5049901e20a2823c35b1f4715ec7d15043a0421cfa42dc57b10b5052e2c2810d029605f2176c5230a420bb2070c7310b060382820c43b0ad103861bb80e10eaa1e3c7f1c6a70f4521662bb856f0e8e3f8a175c57310b10ba6174852505d521663a3872109b214bc38988589f9b) (ReplayFast.packedGroup 6 0xd644ed525780a2491a92ac357169d494e162900aa4a301440e1524f8ca2088a926c6c50bfe18aa925c053248d49261aa8a32a48f18140e052458d7648b2921c6750ba14906029923d8c0607028aac52b22a9315e43387ee988700dc0d14c17a47a315c62181f1182d48fe29f859ea47b48f462781f5182948f60f681f9183548ee01a8f809fe7178491c8ff30ce148e601b8f80a46f168c2d48670a46b021411152338312058a460c0a7094623040b6523187ce126c23a522f8a7e063c096414b816a052a916c6530cf91a8635083f3091148ae21d84bf0cee0f5c2325229884617b402283e0a44f062c86d52258a62126c2c540dd81ba023401651158a620ab273ac5350c3e4452731c0f502b538fe6a88e6304be3b6a71dc0450bda108c1ef4cb59c7e37dc3658e3a89e703d42794ca987f618ea0fdca1f0c3e28520f5c1eb03e207940fd8ca883d707ac0fb81df196932ae73a92251dc107ae0f58caaa44b39b412d8d609ceb39d473c82511ae539d612782551a65090e1218e75048a35aa121c249048634ba72cceaf1a8a096c72c4e55a44a395469f82471a5539561268e54a44b35bc73b82451d65488e911824904b6396a911cd49048634c24bbc9950c3e25da910c01f00423faa90fc1df03ca399275cc30f1d7140062959000a2eb43d4838c52b22e93b0655d8a0f0c422ae272fc2f91cbd3aa673a8d6b04a23b5a72ac25f1ca93a56566835713a139be75c8ee9047e35da0f5c1eb1c8d397e299862120e21632728ce511cbe3b0411d8e6e9cbf09041238e5e9ca33aa474a82531ca106960ef81a4a43b17d4822521b8a6e167a90cc60b0e6946e60c091b8a42f150c2c552158f161e343978bd6a42715b42c546f58dea120c37652118336066410a520f93a21c8c4e0520d808e012c279520b869248263438faa9f4703fc391853306ba3e8c8b0d1610b19481e2b7858ca27319a489c52058fae21443ea857d014e0f9c286854908e9480e2a78472a403420c55751ff878210320bdc17b0aca148c24851fd8e2e17dc27951fb888600b20d5c539035547e632b8446a1c303dc0b14149865a4384193410b821205ec0bc810b029147de7f5878ca3eb1d343b151f3853637d2356c7890d5a1e2a8f8c13f02b547be3af809d222d47b677b80c51afd47ae6fd80c51a4947a63a79176a3cf145c291842ca2a3454484c51e584a6395a8f1c5db1f02169c0e051e18e522162853c56b214d04260848f8ca3bf120c26951dd886a11da84fc10b213d1f3e3e78740a0871c4c82151db8d4e1bb28eccb150c3e2bb28ebc8690e814756333874d0ec9474e05a8178a3a30f0c821d04309cd473e2b3815aa39b05040ae51cb828a0d040ae51c986de0ec28e3c7232315471611b82810ea61e3a8e1c66f0ec947063898b04a36f47048db8abca38346fc567835713a546fe1ac835d138546de8db8aaaa37b46f48e091bf1d32096c69e51c1847609441278d3ea37f090c1228d50a37b46f47318d290492393a8ded1bd1a4e095472a51bd847e08f469551bb8bf240628dcc13f02bd46de1ad89c0a36b012482a51b38a8a16328d8c57109d5109621284150a4d46be306860b0a4d46b62b3815ea3571ae414751a7a34e122a8d4c56b09d5469e1448488a34b17e438d51a38976119a8d0c72922ef45dc2c5519f868246760a2815ea3371c848c544e9878613a28ccd07f04413d4633783c31ea13fbe3a38fef0edd465e39f831f0b15465638990e2a32737e405d8d22a323029c8c0518f8e0a3e0a2d0c4c50b413e8e2a385451f454636114832c846308c42e8518b8a5e1c4c2b990e2a3131c8c55e5187878638aa8c2c71315753f0e3948fc3119d408e81187fca3071d8c199815ca30333d463e80c51b1d45fe1a880ff0aee0e428bec07b0606041c7dc517b828a45020d9c3d501ee06ca8aed15d085145e63d98670a2ef2324437517598ee45528b9c7130e7d45c61e8867708c945be40787d2a2db203c3b1516b90ae13a28b4c08f0059459e2f187b0a2cb02d4248505d8cb241728b1c4bf0de145867c5886ea2bf12fc246515d808a41528adc3bf0ad14566353878ca2af1a9c7d551558ad6162a8a9c6a50911454663b8f8e9037206c19e514f97ae1e1a8a6c3570276452e4378fd321311a6e467869aa29304ec1ad874f17b9451e390873ea28b18c431b85d0a2870dbc3c4486390c616bc1e451418eaa0caa89fc7470e421d7c39d86bd0ed943b605390ed08ed44f60538168a27710f423351398cce2972358ceed09ca36e2355c6b10d56174289bc3f90a4d40d607f9034a26b22f43af50b9814e42e2899c74d0aa9448643488410a1a1d0420580f905ea44823e7c7cf116944c61e0846aa1ef43dc0b4481b9fce206a897c43f08d544b63ed88b6a25722d4894cccf0b19449e37f8716a24b21a439f51238eaa1e3a890c06d0261447e0838130a23b0fb4244511b80e60414095511989ea13cc38583c11195445e2a7845aa22b21a442088caa1ab199c86a8456a227231c667858ea2231454292812aa21f1494096510d8aca11a2885c5f707c14426053816ca20f0f9c45d51058ad614ac25383c32145429e85384ea815f0f842f98468815302a4057802ca15b12fc21d90aca2070f9c8684fa9897e3ea27e6c0710c4a3f32880c479017e1b52158c2b10e1143fe2898523025d)) (q (ReplayFast.packedGroup 6 0xd947d5405789b246c4273886101ae0f1c02b860701d21f2c1dc532f88962334844532d8e262b1a995c0a12577130c95d4c8399064562994c71315694c8e3a693228f5342243a387a926454c9e1ad90c2a64b0d9c1d553238672470a990c71323dd1d9e3378766a3931e4c8e4531f8cde027422d52cb89864b2a98ec74f263712bc8bb4b3d8e422cf24a1c369157125064a0894300593ede7db8adaa63312bc71a53158be646d2968c0f524653ede58685331f6e4c544638ccf25a13ede29985752466039c07a8fb725a312bc9094fb790e23ed481c8b068897203c7da85750a5e1c4c273844b25a1129e25383c31f6e162a98bc5f90e2d4c561998341068a2b2c2ba874d0eca19bc53253138e262c1a225c44b0ebd47be40788450aea19bc8f75311a02613da987c70b261b14ec95f530b8ace0582984c0f51d3a22c40955307828a4c161a1815ea6071c4c96249d986a20d3459049d593aa27644f15301a0921d8297fc575066e4a7c97ed0490725206629e84c1103127ce1aa88c909fe27ca3e8c13b069a1f4497852fb853a0a5c50652f9886a029c0b490cf08e9418e8318740a5ef4bbc7814ecb9d9637a297ac33723aa41241cb52f386aa0bf42a9885a9deb3c1c6fc85991de94bc609d834d05914bbe6fa85991de13c6e78d8e08a22f151488b40f781e203dc01648c98e420d541ca82c9104e154c46442ab869e0aac95352ed9bd63b842cc8ed69d973b2c2cc8ed29e373c942cc8f1a8f8303343e092eb9fa6224c0b6855321814ba60ce9028a5cf1a9c1bf8292a5cb0dec3aa918ca5c71c8c3908b2ca5c31c4c56b518d828a0d0c8c651ab8b8606742e491aaa423050c0af50f3846e16d480c5021877a13742934eeb8b76170c31d92109d7714bc8104e9d89e614ec83492be8a2f145c87941018202096411f8eba82033bac1268e9c81cb0404072510f8a2a443a91ad23503a94b7e2dd85c3236a18f48f352dd8ac23eec29385c307f1025e0a18443012d4b6e0cf819b05dd27661a689d8a5b30a5c52b52d786f61a5c7f19122a5ab1504095812d00f60c1a969c54109e603d420e812aa5a313642b8883ca59f47743da86d48e7b1cf427e8742a59b12a430f8804a5971aa488e52c98e424b1e34687731fca4772962c5710a5e187c1e19021a0421d0a899c13b22653d8e2978f62a5870dfc3988107060632da46ec0ad10a5236e46d88dd00594b06082807502554afe07a84f4a56f0d3c19b92b6a57b1c841aa87aa8ecf15d4299858b10e2203c389901d01ce1d9a95dc6a91f894ae6398872b05714ade39085710e261eaa95ac53d09821672959c5750786410a958c5750e260f0c644907f09cd4abe289859ca4c315c427449d986960d3c4ec4ff384be3fca72fc7231cbd47562ba91d4a38b023c8e250bf8a6242fa43fc0ff10fd20162968804a46b066c93049db86a6276a855c23f246940062b5900087d714ac85543b987720faa277c5f709dd4ab63a3888ea1cf0434873485f8b06217a0d3c191034d4aae2bd82eaa14714ac2b590a2830b040c0c252a9831648fa953c74f069e4302946c301020e48ba8fdc68d24061dc240bc74706aa2f722c4c313102e20542d688cd2519123e3ec816c891b123c24683f523f50d8e2c484b310ea228c36b4185830a0d8a641c72f0e562f5c641878a8373136c0dc52a59fa615f43a688070276140c2aa448581221212342c17f0d094a8e02f841307f1437e1dd85cb0b72437a950c43524614a7e19b91d499c333841c4838b1bd14a7675e8ef1047a3ce294dc71312351d9e2ba876711f70ccc0b148f991f2199c33788fa91f3260c33488f8a2830d040a2836522813dce31d88791ee54a66466880f0ebd41e61dd83bf20f14a5e29b8cd2a52b1c4c7bc4d79878619bc6bc529386de0eca948c3bb0b9616e429d90df8e2e334a7cac75b0ad13d962968535131d3d8e38990de998f0eec1df846a99733d8c77786c11ec925de2dc85cb0b8e17047ca487992ee264a0f5c1eb198e21e472581ef19714a3e1dd83bd0a8210b272cd1e71f71090e1218e58a51b04ec945c35b25131dbc943c50b02d54a160d08e5504ba488a190c3210ad13ab69418ead04a63a5a941c23b048e3b3a7cbc54107760ef431c8f96a503160c26e83bd24ff1cc493f510986b64422279c53b09e5331e0f58cc71cd207747445175897245d293fc1070a4d41c6838816aa4fb256c1e18960a4f7261c4bf83c31321437e2b990df09d541ae258906aa4f3186c37644ef89de0f8293bc29b24e91d863b085450ecd49d633486d2a03b14cc80e4a3f915241ba513c35d06b629aa351ca3f13420d74513469d8d461a742e85273838e0bba938c19f033a0cba937c19d046e171c016526d83e209445064c4198a62fc411f8c40a4d717bc1069269808606d2608c2071821499e2ad85592319496e116822b24c2496c0ea52658dca1f82931c42700f949862e081d10059307e02e8059051d305692a89ee96330d6c58c4c118c1e2f5602e81d497a319341114bcf979e307c5ea81dd18292f3e5e881d903c62f3a5e8cbd103de3042627c6490ce13086020807c9837313c60d8c1103e2308260dc1e503b2306a627cc15189e077c60f47f78fee207419e50358e5240d292fc6c5054949762b7914893ab0d541a9834f13a9496e01085d0a4b30d6c51f49db86ba) (ReplayFast.packedGroup 6 0x18dc0c4853f1eaa29042bf81130c861c6422483ab1e32308402f805d0aea199c60c905b26ba3c7c17c93289833306462a8c4d0a4d31567408f1f03b63a4a626d3431eb61cd260ccc55189a07b460c4f5b8b664d5a7aac0f501ce4e624a0d2a90f2a1e5c108821701ea03cc31b8643148a03bc07381890a7e04c408292111282359c2be92351ea307ac78c4d67833241642dc9092928303cc07a80ef01ce2504988835d162918de22483dd0c86039c2be834526da06c43d48a411e3244e46b34217842229140c4853f0b3a124c954812d025203e40828217256a1074213807909e618dc9194dbda5d23eec2dd819904db172433e826c8c6f1e5c3ca857d08920d141ce936d0c6e1ea478c91390c4236f231bc719089218dc89c87091eb638243108ec10e723d545084637924a427210bd23325521e5c108864308924e4429f8189025a04140948795068a0e749b6807d008a085c224913926a238e210bcb0715962c545328ae906b63d42108ca450a7e4aa43cb87950afe4e7c108821700f6044c142807301e606248ca8fd8850b17042e587352041085e108939f01e611249c78719031214fc2ce92a90f2e1e540b28131020a0a1495a82170c6e106c90880b7180e424c2e3929b0cfa38ac72084551a45301e0cd91aa9637172c2e383bf1f29085e08280f3042e4a3c7ec4285831214fc098810501e64aa43cb8285088a3f642dd85c30c7511162dc85c10c750a160c4853f0262041429180f325521e5c2ce82172422424c1d58219077e13441418285092108469cf80e708924e3c95487970f2a062429f859d0afe15f41a2936d02aa0844089807b00e613448ca87a9088644e49cd8e39088a301c2b44443877e110c41144458abe4d2a108d39f02aa11249548797073a0d145228cc501e603bc073938f0e32062429f859d09261e542bf816502621474292810527424ad49c591e70c6e18c480c8fc10422066c3d493a3088a1d1489c8f630e132c2c57d8b1b2591111601385690e1211148a253a3816e49bc14853a181e613448ca93a12032084410d860f0c754e86082851d0b724dec41184430ad14e7e224938f2552062429f8129223601dc03d92330e321e5c224834526da4654814929b11f239027adce3d09ca3d6a84ed02912a642744cd4a458312467c522534d8f523c6489c934ca73b1c4c5855311960e2c542ba9310a5b7050c2b0810725b640840878822a7332c1c50f939915d1291629f92a9031216743ca8797251a29141809324a69746bc9bd863a948b03cc07780e70602062481d8107026215f42248345073a4db499e81c703621ea4522841d084e44e478c86211acf4d2c6b34f1994360bac5114d679e3e359c22a8f18948b039c3d4857d0892190c52091391c71290630f862114820bac522539b8c3e47641758ae4a73301c4255862510094cd62d991b4a32b16ec2e1819b033218ec10951438312450c38c9195269d122e24886e309154b062a78458a32b450c99a830105ea15d4960923301ce2c1455b852f0e4646529cbc10705e14da62be813b0e9a112a99ad2c103124cd49b48387266a3edc333914325822c14564874d1ec6039c9194f5586ae3d5299ad2c1266a0d849ca53358f26450c2be939706922c44582933515914c46844852f26214e5e960939583120eaa960d2c122861c640c4934fa382391265bccb701de071c99ec2f105d21cb415d4cb7820e443c65b52c1a2861c640c48387089247049608fb726da4d3a960c34506824cf28fec3a525a1450e22492c123fa13cc29d92bf0bee1c5c89386fd228547f60c480f523964b441a291fca583062407a853b272206cc96084f30a764afc2fb818901ea4a449c9c7170b9a40a29c8c0f509e6062474e92d1008a0e94094538f81ea13cc0c48305025201ec9c6c0451d394e2e20e841b043643ee02590faa7130f740248162a70f0f741ed9013008a17b410d53858e421d3c1ad9072a70716d42de863ca70319ac36b537f884e190a9bec04726714dee2da85b70eb54de606f82baa6ef449c2b452c9814e4b229bac41d11620f7a9b9c29b013a356a9b8c659046d4dbe0cc819d04d54db61a28680a66f4cdc5644b1b86b60d7458d536b8c4229029b4c3b507560d943cc53518d764d427d2c41b1f494d9e0e682f2a6cb3e9c2b453638a5e40e29b0c305075549962f4935724c94d7e0a2875506594d761a492991e020a84511535b8d6e448a9acc6590cf94d5e2de867c978f0d148ce4aa78f2e0ed23d4c575154e1c4c54e8b670f522f1a997c75d1ee92a9e2ba857d268a4d5c3378aa714fa04ec9975357a68a3d8c5e38b6706b64a6237fc6ff0eb50b4e2da82d2a6ab029c23a5353a68603b29a8c62103f54a663a39298a69f199c720532f86b62a9c9978a9ca69b188471c4b3d8e462cf29a5ce8103da3be29a4c6b709a54d1e14d8f00a68b1d343a38b74a26b1d348999134a5334a6484445118a2215a227bc5f10be613da9a1c5b70b8a19f29a0d1cf0f1d44ce2be9132a67f14bc29a8ba8a67b1e4c8fe52938f264a4a99dc49724254ce62fa9018a66f0d6c588533582761d3499753118f4e40e23eacffb26211a6e3ea869aa6670fd4248533196a6189451751fd8aea2b245888a630f530d6c3d44fab84520a3275dd1fd09e91f2e312857107863aea303c08f05250ee6059802c81af)))) (q (q (q (ReplayFast.packedGroup 6 0x2efa007cb11124203a486b83c7001e1c2c986933f014612ac22c82f70e722c7459b83c30809116686b80e91242116400740a396a640d4597400f878e1c8410889210e1203a486b8449001e028c17a82f70ede2c7407c90468147435c0748921078e1a6c8fe81351f362c72007d33f108e40d400780a3166d211e99f8b5301462d921e3c0e90892041c46482f50ede2c1442384ab11921124074810705ea1dbc1e38739267e435c49083c31592101639092a7208e233c2848404908f03a4573476f81ea4b7a1e3d0d7124203a474040a389561c842b883c309ce215c42e88471fa6224c975884301721dbc20385530a1205aa007d33f0e4225cc5a9897517524a9c44090470ae2233405280a301f63ed427391b1078e003a740d33f15922c1457392a70ae20f0c8a148c9924203a486b88c908b31c2c986933f0e422b245828ae7254e220482382ab078612ac22c48c98e420844490870901d2435c22491fd11922d4c14e8535145e1cfc94788ad16ca3ed474049219622435c49092ff1f25211e42b885d1126211c960876e9f2724840a280e90d362d26385930d23811a6e86b83550e4243941999303267e1cfc45588ad10d2224c7da869b0ede2cdc59785452009248686b80e90892248417d8a1d16924a3c8e04f139ac2333405c8da49693435c1aa872108922874573928f0a6a2c141e1857109ce215c44992eb0ee6028434389f386e63e4a490d0d706aa03a42248ae712420dcc50e928f06064e1c58283c31e25248614e862513e52476978850b1079232639088c909fe20f2074c54101d21c2c95f91c081d32c4486b80e916922adc2ba92990e8e1f24333887f15fa4cac58640e98a82247438592bf01d22c4248ecb1121ae423c17d80e901ea3ef450e40e9a1ae4c44582891d124203a2847cb1121ae0d548478b0501ea3ef498892e6a11f1c842978fee8e671ccc8475157814e10d48ab53118a5e13fc5828b1101ea3ef450e829d05f62322981c0f502c14c0607f80a702dd4bfe17b8ab694530bec17b8a28a5e7029c57e52e7962228743908355053a0bec41e50638e460a8431082f920c54b7e29d8e9d116204ba964c34302c147fe45984f3108647fa371c79d0dc64b1e398837722454a3e29d80f51d3a22c489247d1853e188417d87d0a38717cc1ed48cb8a6a232a892c107060604ba799c3c31e6543961aa872125e60e4427f912510553ef6083807b06063ef286bc21115b121362ba833b238513a62ba8c8888b3233c28480bf21ad03f639090e4813715c429784d9093210d42be83e707864274426884f108a3ed4286845909d203ec07e809b0132003a91ac4b1014e4b1a8fec721254e411c46784ff2249455e0b790cf2171232e273885d1f6a210c45688caa093188439e49a78e460d4441ec9a70e7d1f26053843506aa140c46888d310a216b485c850902dd1f0619b834d191241241c846618cc2111a131c4310ad103a638985750afa1c841aa874722ae4af428188cd119e3ed4225886926c6139c09b81390e7e00f40748455089e0e3c3e487c1014a098a281c3552111101642084048a03029c21a85750afa04ec1a6874d02da14043e98503107946ae1a692fea2bb0e240b6515786aa4a628a1c7a709cd42e624c8474a13b12ac21a90b89f831c844404f95a6261c6478e42d785ae149a7b1c7911eab0dec8ab4f51a6020e5a033c3bd00cd3c8e790833b0cde4c02790c29706760e5a78fc6650ec13c767058f1d0b323c9a78cc79120593a4e39092f29d0315c4802481989820fb429e915d1031229e21a88a69c131cc41bf878e9acf1cc41bf91588f8b1f1406745a18f2245622cac7910d4a13142d085950b3533b60e392e68a0315f421a80a709324be40b48501107a1f4a62ac6390ddd2d065a38b4b26062d02626c339157d1f363a3874d169d003e00787cd01d1306617b918a980f1c8c17b873e97570bdc07f82fc973b15d49914b4986aa0d4459d4637869a18da59ec7130ec522fe2ba833b0cde0e4417e88290aa622fa590c0e726c529162b281608f131e247f1878e94834b9452c4941828615a2453c6d1114e228428391d68f53214442e47098e122d241aa8b708e130d341ad8b9c8c6f0d4458e42ff8b660bfa175c5b90b961c5a108d1432552062410883a5233a4aa410891fd060a0bd452281890a7e167424987970f2a15f44a080e70c6e4ad43d487090cce462c7b182eb0e461d3459047a9967a462c58346378afa18dc52087a926060bac5764941a55208441d292328f532c2c5728ac70a6a4e1231bcb3d15d214d49598b06842306248cf8210842f3c843128baa842329140c4853f0b3a4aa43cb87950afe084410b80ef01ea03cc31b92b50f52044c03a842712820a140b29211005a02dc603494181ce15f4224834526da4d323d4c1890a7e04c40828637256a085c07980f5042229142ce849325521e5c3ca87a9128248446b34941a5521e543cb8a450422085c07380f5031214fc2ce849301e618dc95a8131020a1ea41d583492622112496f857d1282499478c82750e32112489c8c1902be4a6c7dd4941820a03d44a047a98e32039c2be8449068a4db40d887a91e3244e43848c19230a0be47044c1999da3a0c0f98f229283039c2be844923ce46d42d981d51ea118de2be92a90f2a085c07a80e704221e5c522894101e6) (ReplayFast.packedGroup 6 0xcc407482f70f922aca074c331001e14fc0c5859d098a133402b844901d203d498480f902c60ccc7494331863a003c954853f03161674266879100ae112458584f31d3a03d47319309008a04d40a280f902c604a44ec833305ea0bf218ec00f255214fc0c5859d098a13343c880570892041c9848b0b01d31f2457d409b86ba2c6202bc0e9001e4aa4108879b0422015c074833125c6138c007853f0316167426684c525c20c7422388cd1f4224dc49c8b2701362c8a223c211001e14fc0c5859d00ae138c9708493088e4da455f43318662003c07492a904221e6a198c00f0316041c29f833105ea04c4036812d01ce015c07485710a5e138c2ce84930422133426292e109d6215c42e87f11096210c461831d095601cc39b83c3080e0f9c4ae895f0d351cde2b8852f01ce13ac3f888c312ae256434dc22110460ccc90844ab95a2427444a8a36866312ac390805701d2003c29f818b0b3a4aa4108879b0a5e138c26692e10e7e22b47da83310cb70f0c56844ab80ae03a41088ade863b13342628b8117260f0c84e87a90661015e007818b00ae14fc2ce80e905f60bdc18e84ab0ae2138c38c8713257a18de1c78df889570bd4249853f157a2bb44978933020e04b409880e700da4b344028b150e6e131404d8b02863b003c0c590db256a0c743908355095645f455c9235156512ae50c9235143d0c76511917d1579015e389831d01d2015a202c3c30661015e29780570e420d547f7405780ae2af218ec0e9001e4aa4108879b0e26138c00792a90e3214fc0c5859d0dd2133407485710a5e124c2248f1d1bf20c0c14b829d141a1f0450a83c3256638ac39083dd20264e2451980f304de0c740ad40e989c6084407492e101d2003c95487910ae2136429f818b0b3a124c1088adb0cce12142028abf15a244d495a843515a91016007853f03161674249821125521e44074840515b6121433385710a5e13642be8447115a2ab439180ff20c61cec56887ad1426186c95a83e500f610b456a83c1086a429419844858ae20f0c30f88ca880b03a400792a90f2215c429784e30a7e062c2bf8211020e1cc4970840505ea04b409880e725b613ac3f888c315b6199c3b0833302bd111e0a2852f1f6a4c848d88a5901ce0d0c0ae44058422138c00792a901d24b8438c8731020e1e44297853f03161674249857f0892302c78e852706060f94051840502764da4456873d0e7e142c97c8447258a188451a92b5146d111e51d8b8f0f9613045be440598162d045158b4b084a188471e40e9801e03a417b8405230a003c074840505ee4aa43c884e30316112438c8ab9054646ac3338aab1c8205149828680880b0bd4271853f031616742bf8107025a04c438c87130e62041c6058527021e105c9618c2081d31c4c074857100ae10143e08aaa880b015c0748f23078f4b9452a40e98e26138c00792a90e321cc408387910ae214fc0c5859d092615fc2248f1d18160c0c29380a301d2191471e83c70c4a07ea1e3c7c1145a18845aa40e987ca15c4297853f0b3a124c95a84170256039c27590e310ae142c7e9884b100e434456240a398161cc40a2875506ee15a4891848523263652007cb490146435c007872305ee0d4402b8ae70a6a1cfc45588b7160a3f4c4179099072204d4199930280af0d4417b87230a5e15c48e88056801f2adc074800f0d36435a074c0e9020e028c0078449078e10149618a4f088e1dba202c0e9078e003c05190d70a5e4b0c51792b114850f1e05190d703ae0a740dc8b53266212ac29a87cb00e21d0c8ff8b6481d3003c398800f04224b5a051d0d701d24bfc05143318a5e15c427340a3a1ae03a40518ab7107e2b2202bc0ff0e4615f429785710e7e22ac4568fd310123ed40b782d1059e029c02b40a39692028a164c2a722f5028e051800f01d2435c10892e5078e0b2414b8a9b09e603d47fd92d707a61cac38b42c981fe0d44391837b072a0b2441388290a8e154c404880f059e0a9c8bd83330ec5028e2b8852f014603a400790d704224b941988297054629c45068aa30e4618e496b8f990782410a198c52f01d2435c4d38ab6814703a400790d7053a0cc431b8395104e3f4c051870b261a1c4c5b290f5166d028e14e8637072a20ac43488271fa606e4051873d163a188407f8b6d02de0284053904b16bd0cc686b80e9001e08441bd81d7156e0c1c1a88330878f3c8c5384331853a3b22074c00f21ae1a6c5a4800f08b2435c14e80e903730f1c27f92f081d3435c14e84050662003c39885412502041c2c1895116ca136c27981b9210a0f4c1f283ef16be2f5c0538499086a11d442a882f072a0d24074878e880b003c2028458888f0c0c50e4405a1ae0cc4297829d15920f1e1a6891c81d30a7434380a301d20d3435386b716da0f1c5af4331801e1cc408385410b06435c22481450eaa0ddc891869b080a136c27980f51ff642142b4865b07a6111c04a87170e020cc234dc2fb08b1101600783770e62448c86b84050d364b0c527469b8d0e0a7407486a70d6e2f145dd83c78c42029c96740a3853a0e541e3882b09fe13ec0514405801e0ddc39891230a5e101422cd2c314391016343800f01d21a9c97286b7161a298c57e86210cd6229a1e3c29d072a20f4415850b0a0e028e43491570e7a188405140e9893212c4051c6a70d6e)) (q (ReplayFast.packedGroup 6 0x1d546058569087e0efc398853f020e043c4118527024201948c8480d86921d543989123028a3c64239858309b606fc2b4845d09e5083e1078e2e88e71a1c57a86b70c3e2bbc24e83e708e61cf436ac2fb0cc511ce45588ad1166212c40788a308e61b542a7854307161d8a2c6c35100ae16349008ab08b1b015c2c682fb0cc6420c9618a148cc74b0c50b458d86923c643aa858d21062ba48c68a5b067619a414c8f508b1b0d2478c875500ae2bd4570853d231a167489c868109260a8c97b42cf8e4603fc16742358ce610f411a8662859f0b3c4068ccf0b5a1632465cc07115622d47e98ccf0b1b3e442a3858c91930d1c45fc67908d1229e2999196912b1a9c70447b58daa1ed423c485d814e14d4391835101fe48140b7485ba0ae22da42bc73126cd0cc627f90cc842311fc29340a38d6e382202bc0a30662015c1088847066e1d3421c800e908f2b2456788058a661c8421bc35510b1028e2ba80a30a66163443788711fa6204c40784370aea084405185330b1a21ec417886f1fa60cc402b88050666210c42382f505ee40ec5554847872a0a7450892c315563e4409a888890870ccc1c3834909561cc43c48567111120161988575014614cc2c6887b105e015c27c8aab108620141c848438662084405184f915561cc402b82170e8a10e69878640886f04ec1a683370e9a4a9440390f519122e741898315086e10e407d870d032e20f68288222900b0bd481d47f18a16475a10bc387042d0cc62ba80570662028c299858d10de21c44498845101e140c0a284af0d3629a43d6c34311111a6e337809d222e2132198c33106664672198c5750422028c299858d10e221143aa858300ae136c27c84a9095e05142b48433263e0f1a108c5870145015e10880570aea028c299858d10de21ec7e98893105e140c5638b0b21ea1f2434d8ab480af15c429782110146163443890bf26d2015c560421786921e22108c0a30a6615b42c6886f1126085c10885030dc62ad41988b0a842f028c2b685330b1a21cc43488711f6a161c38c83870e264d8c85f82171c8a039c3ce8c07155e4b5429292d689530e1c070448589521212087cc0d1816041c1bb87310256448c293810f0c221adc1fc47678e420d543a3885a8dc70bdc55a42118ada14cc2c6886f1126140c38c83870b0e0844070939c842f161c3898e450f461b8c3d64211870e161c1088e4480af1c64007856d0a661634438880f070e161c10b80570f4639149898713253e2b1a02bc2170e32003c2b685330b1a21c4407886f1fa61d9c02b8ac721ea4ca46444057801e15b4299858d10e23ed41c3871307d64d8c9b48e450782039c96a80570dd61fc48f38333023201ec27c8e0b05f628923b3c2170e32003c2b685330b1a21ec417917d0ece0c7456387c9869a40da3b3c1070a82003c2b685330b1a21c47da83870b0e1c4c9b18e45181a302c073879d02561cc4293841726311cde17d84c3853a0e5210bc719001e15b4299858d10de224c1c385870892085c3d18e452626199c2818e43273a4b943404217801e15b4299858d10de3f4c10b84c30f921cdc3b387f1801e15b4299858d10e23ed49b187cb81ce058a3e4c7190ada14cc2c6886f11260e1c2c386e3205a3914322c5032739085e38c800f042e191400780578ada14cc2c688711f6a4d8c07388fb00ad1eb62c3871307d638d4722844f0f3a390439883770db6448a3b3cab515f60d449804737801e0ccc1a184f9156a124c3b38a548c8b15b4299858d10de224c2818ab516160d44257837b1c35015e2b685330b1a21c4407805689f314cc17b917e842f003c1c38587095e38dc108c0e10f3903a635292c680af1c4c3b083eb089e38d2007c00f0a7e015c07a818b089213cc2ce84f50bee4dd4095810702520bd438583c10146124c954821101d2398c0b18135028a0ccc10b8adb157e2b4473a88c323a9085e2be8791098a4b8c2ba87cd0ec622f446188690e7e13e429a8555086a2de2074c53f01ea062c22484f30b3a13d42fb9375077606cc29f818b025604149c940578146015c1088ad68147015c007853f0316167422480a301d20bd417b8ab509e603d439b876e81d3028c007853f0316112410b80e901ea398c9848163026a051407c833305fa12ae1a683511555085e10b800f0a7e062c07481b309e603d427a929107a6446c9c940e98146015c0748ab5107e2b1a074c0570422003c95480e90f36028c55a833186a203fc45f92e514c1085e05180e900ae003c29f818b0b3a4aa41088449060e0cc4322876f042e12ac70342178e32294498982168edf13cc74e80f5008a04a2198c21101460c1c007853f0316167419884f301ea1cde20e8128866308440518307001e03a402b853f031616742498f9514360a7c76540a38892003c29f818b020e028c98480e900ae4aa4108879b06621a6e961831c8957187c9b544479f4e0aa2198c449001e14fc0c5810701464c24074805706622c1c15192f5158d0cc6224800f0a7e062c2ce80a301d2134410892a90f361cc41bb935a863b0bec50d40a3801e14fc0c5859d020e4b4c95a805701462bec2808ac68147084400792a901d21e6c398853f0316167408392d30e324ad402b84930afe11241bb91230d0e2bec05391dd1096227c0519313054641aa074c00f0a7e062c2ce84c5063a) (ReplayFast.packedGroup 6 0x19fa3e0c3390ec91ed61a4833307551eb6032881e8edf14bc8b944858e2612123b3c57521a902be05784668e8702840b742cf9faa033a157c5730e26322214fc0890a66481c43d882f10e621a443788091fa61c8c17b835101fe0b3c4658f9105a21d041ca816f0e1a04dc029860303ca0abc80181c081130a7c04446d58b7200b2331c73106fe1e22044c533240e21ec4178871101e21bc4098fd30ade04ec1a683370111192e3aa8894853315bc334829906c502263a68c89254a201c18a816d07260c4c3b2870d0c9603ec0448197048220f22fcc4cb0b39168609d91088b1b0cec2bcc297072512561ec88b1241a0132247c7d902d50c7624a9106821f071c398837f05e1015e0878387063a140c4698ccf00ae1e7421c848f0e324d3a247c50311a6333c21c848f05ea0bdc81d8ab6891f140c46a882f0ece1f241998847028a222221cc533240d015e18e810f00ae0e1c29f84390a7e140c4668fb5091e0bd417d82f7142e2ac48be8107025a039c3b783c715e1123e28188d5105e23347da87670f920ccc56181451112057457880e7078f15cc9b1431d821e0e1c18e879d091e0f1c17a82f720762af21e3c10f070e0c743ce848f162214cc903887b105e1f247908acf14d205143d6431d821e015c57c838721060c745768719273a123c3cd84cb1c6a127c1e38b02891f1c649ce8e4488e70f3c2794439a47e0ac42ce43c78d52117218ec1bf24360ac6265879a846b14642b442178ae632220dcc37b22f5043e08781b9042e08d415883370e9a0a7c55b93290c810ac65648ac7155614cc38988ca846b08d419b874d053e10e455b423595922aac299920709f221bc1998fd31f2204d40af4217837208d438c8217069a04ec2478713238215bc43b92c3063a1f2210bc2350e32043c0dc873115922b1c299856f240e1c4c4388fb5101e13ac07382b1042e123a158c7450ace460a11ac473046a0d3402b810f03720ac41c387310ed20dfc3c486a70ea238841e3930c88e708d41a681b90af108d608781b908e62b2429992070af221cc4208905120e015c15887310ed20e1c1bf87890d4e158c3a88e21078e13c411a8ac08af30e1c3d1837f1c4911ce08781b9159214cc9038875114621cc420886f10962414483805705621cc41c38349042e1d142b187511086190438584f1158211cc11ac235158a48ac25f86a117ad08d682f823488e724144838ac90f462b2c3c6861f09661a1c35b8caf158a0f5c1f3857885632bcc561856f02760d3443b86d50f9106e60878057056206e4239858d0e3216843899329158e1b8c41f45a1a10639147118c090f221e0422e85a10afa2b2c5608ac51556187c29a83e70e460bdc07f87ce8b1b420c0df921b09261e4425e858d0b4304ec19b829f15720b24559458d95822b1442e8aaa88e72b0c558829f85ee20fa0dcc057021e0ac40dc829f210616343898ae5247e1e44239837f2586190c70e458d80ae043c15881b90e32123e1bf8e2288bb12f4957871c853f2b0c57885730e261b543e041b9a61e486c3c88057021e0ac40dc9083053d0b2615180a7091d0a7e1bf8e2305fe3e7470e847315d24b0c9a841b995862bd436a81b9053e198a158c349069a12ac5618731210616845608acb056206fc38c8ac7096e1c4c71a42b1897a2b1415180a70f8608d69618a10821f015c087823505921da41c3837b25ae3894398872b0efa1e8c71083c71c461c4c98691c126521b8c29982b0878f1aec38c871709c6174c33b83d70bf217ac70f8e191b8e3874324803f0bfe1a3c1e68835112d0b265798533070e0dec96b873115620bdc158c4f9059e0ccc1644235878e420c11a87130562043c3aa85831ec60dec22e931326522b9437187231fba22dc41784a985460e5222ecc010e1611721e3c2350e261c2c02b8af10a6e4afa1bbc4bd0b3908d6158810f1ec60dec711871905fe06fc2498235210612f47ce8e1d0952187c55c885d15fd08d61bd810f04690ac61e3837705610f1e08783771c460bfc78c83c721063e7470e84a908e7187c312847289532ba41518dec878f0ddc0878e231e3208d602b8af526a6387c9729138821f1d5402b838706920d4408783c70e16038455893291206240496b85150e561cbc66983d70d5a32bc2e882350f450f1e0878351070e0f1c55b85330ade481c96b887110e61c7c7da88690e7e0bd488783d381ce4d8c07a8ab4878f12a4087c3510eaa160c02b810f0e160f1c55887b526510f1e1a4810f05631d5438587310562448c78c87130b06015c35986b7078e420c3a1858d0c3e14fc08392c32502190c602852707f2121c00f8d93195e0f4c0538afa8f6b136c22ec1bf252e11740a285688b1b1c2c49389250b1a4c4a3a1c90d121e2b942c6ccaf07a70f5c94b43c78e62448c35b87550e160ac478c87131222244c5788caf037e4a5c1e984d0821f0d441a480570b1a14d40878ab11ec62ae430f83c705ea0e3429f859d092612f455983e7014e1ed434391230a4a1c7c098873b00da1f1445943c79ec62ae43a188b3114614fc2ce849305461b5c33483c6821f16341a4810f05ea1cc41fd853f020e4b0c406c131025a0bc40e68c2088e74b0c50f410f86921cc489186b700ae163478c847307f6203438c810f0c3e38f49618642821f382c78c83fb15fe3c644928583028a))) (q (q (ReplayFast.packedGroup 6 0xf0440285f709b621bc4398fd310960bbc2598bc10112160421d8b75028a4dda259c4b31ce90cc6239880515d90bbe42088690a76041c299849b07ce101c036812f05ea0cc486841338a66481c03480f508e64c3438584f3077606ac40282ef07b214ec26d857909b225f42c0843b097e11a433986ff0ad2050c0a08ebb0b9a00b41fa813289b321cc42084f307824c3438580f50a7614cc24d83e709b228b420383330c4a01b40b09125026a2494460497d81122d8a2bcc06901ea4c3438584f30776201429d814502c23aec19985cd04c62c0c26cc86f16aa1902177c53312fa481c044886f16b205141318ba716aa1904199816082d7039c3e040698a6601a490340e588d611b421d84d480d315e4439886910de212c7e981ab03122d0426c87310b06041c26d930d0a7613cc07a929107ae0f6438582ff1d76149c89385cd0e02039409a8fbb00d205ac17740e587ca1cc42c181070ad20394219843f087600b452392a300d204ec87f816b85e60bd41a4833102d52d1639e8f27080204946794b41831215e45a2471b8b72172c38d4579835606242c380e1028a15e4439886910e2203c7da886f112606242998b41096a2de49708b7b01ce46a456d8b990ade44fa5bcc533261a03d4516870b02c2187c1998b47173d2d060c4814510e2203c7da886f16824b845bc818925c214cc07391a915ad2dee0a28b7982c20ccc56f8b478ade08825a0c145261a14ec07a92910e163aec0b085cd0666098c5a04b4590de224c4434b3789be1c6a523cb45014e128c23a488795be4c9c55f4579831206ac52385870af21e8c443902d09b32b5c26c8abe910f0624438880f148e4b842b78fb5110e1f343af86410cca0ccc56b936307d6039c1e08b36910f06244378871101e291c38c92e10b0e15e43d18c6718d215bc7da8145168e10ec2b487450ebe1904332833308d2058424984bb110d2d1e6c6856f10963f4c0c4853316820ccc0b080e7023640e46798b99172a2e340638b48910f221c5bd4579831221c45238578968315bc110864116aa2e4a2bccad10af22b5a516c84110d214ec88c48b38e161c4c9868b4689b31d342b78871101e21bc26c871307d644cc3af83c119bd15e6264856b101e3ed4299871307d628b41e083331e3e11b20d5c579053e22cc29981ab163f12e415641ab831222cc2bc81ab10de3f4c87a887511463e8c2c38adf157e1d5425c92e506f629643d18a738f161a1c93b48b38356062456d47c1828a4b22371c74d0ade481c2ee87648af315e40c481ab0b0e1e8c5bc87c10dc622cc0b046e38dc612e455c47c18a660ccc1a187c1054612e4156887b105e12ac1c94579831206ac2c387a316f22ae425c86e30af222ce0a285248dc7039c07a811d0e324ca479390010dc515e62c387a30af20d1c0b045798a6615e455c84b9055a21d4451887b105e0584199839306920d5452a8abd241249d2273c56b09cd1f060448b1e8f131d3433487c08af30a8c14b8a7287a70cd42bc41ab83560a7c0d583d30a4b022455543d38a66481c4388fb50ade0f4c299920710de224c0d58503157a1d542c1814510f620bc425858703120584199834314aa0a5c790839305ea0bec1a48a0f0f121454292851b0a4204bc2b48a3500f610cc5598b41116506ae299920710de3f4c0c48b7d03561c8c5564b7d955a43d455f41ab8a66481c437884b1fa6062435d84490afa05145bc80ff0c022b5c94880f5035624245688263096a440c56a4b7983122ab25b6c58725ad1a8621d915e84c7136c2c0843b097e1a8413146018a66481c439886910e23ed443787130c012d7e2c0904096ab128c053884b1fa6154c2a790f68c0341ec300873a96a710ec9654b4ba0722c2a5a4c0a721e11d9e1e08766877302b41dc4b3782c21594235488781ce44c4851462b96462cda300c56f0a66136481c83eb10c200f42ec860107fa18ac1e48835110d2d060539230966f128c8764b2f814e43ba593c29b27012c8e2848478963319a414d86d6953719ec13a85fb08d51f263e4816094e310ec25d911c94b747141464a51880a2e62527c7d71fa62144437921708e9291e2398ad084c748ac1314441897e10ec350858107da1104522867707a23ea2522c5d108623f6a521c5470b1528ee0538fd3109605bc90590ec946f10d405390f6946b10ec25f9152945f1324217485f8876217a516c4e709d60f040738a25948a119a50ac90912163eea099c1070a760f5c293872d02650d8e30f836293b325cc46649a781ea04a24bac51521f108ce0a68233005925ce40a831492bf17cc82a495d9f6e2e1a4abc14524e1254604d9255165924de49b8e0c89df0124277493990ee0e4a49bcdfb071e385a499c8250fdd24be0838384924b0d349244921801e291a48ec3731f611fc63f88390922340f413a490da25220b23f8c2fd0fe220aa3a0c721121a1d042a2912a921b1c8483948fb808e06c2465c0ff06a205ba45bc19f03360bca45ac00f15e522ce17b8aae915b0d544ec48ab83c6495a44bc389071a37aa42ecfd3100d21566708e0e908f067c0ce83269087018c0ea483f8be617c4669483d8f3a383240fc8550fb605a2404c5f30cfd1f660078ad28b7b16f433f47cf8f9e22d2194c65906510f1e84487a7078d1f3e66784388f9315948488fba8f8b15940af47c38b92) (ReplayFast.packedGroup 6 0x205a40fc49f2409206e8708fd8901315d494f48059012119a3d2c6f308c61bb23c5c531096a029c40247498276224c7e9874f25151cbe034826315991bfe2398ba48d2f029c2518749055a151c2a184fb02da433c9aa43d789fe0f5a319cb9708e62dfa315c5470b1d0f5e053881f08ed0f4635b859084c70f5c034818904c60f42300c0a709461d242c7834910de1e3c7e9884b0d0e18aa1e8c5870f461d540a283d116022d7c28d869687a315bc2c387a30eaa029c25187490b1e0d24437878b109628ec3438b2284c715bc1e883d70eaa062403488950ade05143aa86450c0218cc59a826306a221ec417858d25ca2a62322c6a502cd18ce3aa814509b62d7c5804601828a160c3aa82ef0b0e1d2405384a306a2163c4a3886f10f64b9496b884b0f8e29d428a851b0a420a5c2b480cf086610f403692311fd62cc43198a2e87a30f5c3aa818900d20f4444a8b2a87a301a40c48967028a0f5c2c1875505de161c07f92d70c8a146c395872f172215a4300843d16fe1744264867707a211b21ebc06903120f5c58b44379f162ab21ebc7a515ba0f5c58083550e8e2c242958f8f0a4a10dc437892d125616342858fd31126299c0b787710f8208a40508687012e0cc441143d7a61a03d41eb870b0f821bfc41c43d7828a136c98684f316be0f5c893444b9f16112a402c3e7149d1fde33c846a8f4b15bc56e83550e91098e7c79207131e26345de853104c51dce1aa87a48ecf128c11a475782da05bc2a985048e9712d488a47498946163c11a886e8dff0cec52f46b58cf2132423446738cf208a41a182708c8b1aa40b3461d8d6a1242300c4a3014e14c443e83e710de293c42588a48b230dec89142fd85fa0e442a9916d105115e67e988930ee21dcc2a992868a4b0d54413882d0aee224c66791b30a091366138905b04d512ce12c8d2a889721bc2c744478e8e1d92220ccfd018a36821f5c4e109be0ae21e2c7730a0e47ea1b1cccf240d0cc621d9332853f01a456e42638882098c5d6423590963f4c053816f02da142481341ab8ade163a0b3c581087612fc11a871c819b01ec06640e58ad62bc2066c54123ce04ba034c069019a0a7c2b7853301ce481c4388fb5207221bc44981890b0e03d455a84470a062c2a066c18900d215bc29980e7240e21c47da903901ea2b5a044c70b261a4b82034c18900d206ac07285330b0e15f42b79207011221c443d880f105e1f1c19892c30e62198c96b87450ea20d8c5088ac3158e0bec14e84af07d61c4c22583950ebe059c22a80cc866314cc9038871101e211414f8ab10a4a12bc972869b14a906ae07285870f3a14cc903886f1126140c0448acf035614cc903886f1126140c438880f108a0dcc57c833109b229a2198c343231a1d5c1b187190c8a3d3c783838b1ead06ae299920710de224c281829f157903960728533240e21bc449887103560c247e9858716fa198c569875126d20d8c56b41ab8612221a072c533240e21d4451858706621e8c4ae80e503560f1455f40e58b0e0cc44ae87a30a66481c439886910e2203c43788930ade039456984ad0b222d3c459913e86630cc435d84b3112a1d5455f44b38a66481c438886f1fa6161c5be92d725ca1c7c3958a5906c612cc97084af23dd0cc6299920710e22b4c2c3879d0af22ab4198856d095e1642198c533240e21cc4348871101e21bc44983308b23203c1b986010e324b848f78a59068608a48c68f4f1d7e1d143af87f70b21180698683630e161d5c8f7918d14b115e67d18ade878b161c3aa92e506f61a043c59349211506ae5a184b90eaa4b941bd8a7314b10396299920710e621a4438880f108a21bc44992e301ca12b41e281ab261a13cc3858766878b199c256856d0a660fac38983b7078a1d7c39d913f0ec2153c3a587490c3a25ac98f881a89cf0bdc1a8839489b312bc34d44b38afa2c945c180ff0c010cc62c3879d0a6622cc5a7856f0f9a1c843b6875f0e761a1c332927883572ca47d18b9881cb2e2c7d18b2480d301a40448533240e06ac07281890b0e0cc43d1902d10ea228c083873100d20dfc331878d116e158c3a886b7120e32bc259867b08d211ac1e884d48967161c3d1873106fe1e34343902d1596295c3348acb25b212e436943318356161c0c480e50662111e077811d06fe111c33143318b0e06240d580e50e624b5c3318d670ac61d4419888c90dd211ac1e083eb158e0d8e29d8eba8663161c985866285df13748ad429984923a9a099c0a7143103960998069035614cc1988805240e21bc438887311263ed4434856f0112191414c8b7516d62c8407242998ade2c2c58a82ef26c6476457680e705321f0453442ef96162c549b184d901ce3ef451140e58a66161c2b7808909662dac27382a30782136417783fb06c6199407244d985f64122198c13300d220149ce83310a6604cc034858703121e74402920710e621a44388fb510de1c6425a8f6f097e212c7e9853316162c0c27380a716aa2d1491886410aa24572198c533026601a44029207273a0cc2259c0890e262daa198c1ab00d204cc2c381890f3a2014438887310d21c647da81070a662bb42a084c90ade0cc47de80e716950cc67b78c670a660cc438f908509462c0a198c73f05f6288a177cb591f7a28ca099c1ab00d204cc2998331240e03d4986870b09e6)) (q (ReplayFast.packedGroup 6 0x694260807900ea105c954879126fe1e542b08143027e050463486d517760b3c96a83070266235c46c8bdc859f160c93f41338eea04ca0d2cc2101ce062c0ad813f026a473c5c692a90f224dfc03684930f2a37cc4d181a51b1e016463484831c120b3c3c78307221d0b3e1a482cf02d906960c58c2101ce056c0a2816325521e543c883f90f02062c5c6937f1be630041a38719047237e45e086bd196237d4183826704d20b6c6ec8dc1034a37421fcc18b2552308407391cf171a1e449bf8c0902b6158429f85830f1e300438c8df9178232c408c86b70d660fe2604c0a1181130866108c771803062c5c6853f01ea4c3475d88b11d3a0bfc37e84bd180131de0c58db503164aa438c8c770f222f046108b8d26fe0484658cdf31bd21ce4510862315d531de0c58df89843062c5c692a90f2a14fc20b841d09e61c646108df90ac2160c6028db5022604840aa8cb0984314fc0c58b8d082e3084954815b022631da658c8550efe149a63bc58317fa1ddc293856318131dfc398877d181130860c58b8d255214fc02c8c21082e1304634815b022631dc05b809117fa1dda63bc11307063e32610c059184236d2634c08d027e02da606cc0d1b81319e1268e4e8b7b16cc2de4c0d9bb2091468843f987f2149a604c78f052618545ea4c05a5c22b721fcc41700be0fe25eec18b17b930060c5853f09e6437c75d88b1254617347e48bdd820a40a25e2c33715992f0e38989ca97834c4c5894bbb8316363a221c0ef01e6048403d8073232a00b4221843f09a12eb69978f7897533d3c39c8f44974f00d492885a71f01141e34684a50e8e41ac44f884b112622ec283876c953b19bc3338a9c86c70d8c46343b186da0ec25cfc5dd242516263a7813b06b616225ccc533217524364868392972b062c02b4b93a16217422cfc1830b3d2e3e1c19094971b14fc2ce447788ee21ba5c3c06900ad2e0e29990a9254d1496413852510ee224c27e8fe886eb0dd484a4b3786fa2cda5bec36d21292dee08280751f71225e97e880890c70edc431485590aa338444b8e0087ff113c1ff83c896f32ddc707830b062237725bbc30b061e377a5b5c0bd1a212d8e5b18e549477283451d928516c7488c130824b1a4d2d663608c4e96ab1bec0cb41a98bb606a25a7c1db03512d363f787f908f707040028222821b043423d856702f92d2e1a291b8968b0db48e94b41916e1ea423a4b37821a02d4598c13f02f9063e0c7923e837f4c3427985f701ea14ec0c5812926ea06fa0f7c0f50312472a0eec1dd03de3a2a597ccd908023cd2595c6c50d963dea592c0131649287e5108a1f14464aac50d4b29885a40f40f5400b83aa4cd400547e19eb61f82005c00b03aa183c2164b25811e136243ed03d20b217bc21647758eea21f210fc21f204a402a591d05b04e206c2590c52f0a662c1253ac721231129ce481890101511b560cc86d520b107ee9a881fb0c4a2ba2538cefd0e723c1a527ca4f1dfa1b0c77b4a4f8d8e1b147b34a4da11a22da3c0cdf70f0237ea523c13b01fe0d5c0b848bf887612fc45f4a4381421aa41484a3d895e12d45704a3b9caa09cc50644b3906a1faa12ec25d0965181e303823694670784929465f8cbe08da517c585027e0bba516c0f3246522a64c688a9254d263629982ac88ef212c449847692fb0624180903a92d7010c0db496783e248e24aece611ce20794724487d9b82370c0fc8dca82f304fc0bc425d84ba21f412782511add21f612e8d5b04b638fa12ec25d04be094c6a844b390fa12cc69482611c7d12ce12b84b290fb39ac69882551ced1dd63ba81f103da381a3bacdf303ea37a2315c0e3226d0b4639482d081d732c407545538ada12bc2c7450b89b62cda284c34102bd11ee398878e88ef11e423b85072191101e0c190da87af128c203886f0c560f5a0b7c16f02da142428585510aa611ec7f287748cc721bc3314773831a167a3abc0310baa115420083c88e67099499c472f80c2019409185268dff0d4c81592ac8d430d2c81b4697a1ea31dc21c463382760d340b643e586aa1a5a038c06900e206243a58f8f0c6501c60c4887b0f8e21cc420886f1fa6033c21d826300d2161c5a690f516561bfc39886b725860dfc538878d147a2dfc25a85310f461a8451a80a107ca01c237fc26300d22d343a48ba08d2f224c7e987568cc705bc0b684ff1485101e4258fd3165d0f5e2c782ad0a860f5a067c069019e128c58040cf8e5e04ec34b818900d2033c5c8834d0ade0cdc43b858f072621bc14e8fd3149a43d49618b34819f26343978697031201a42c3834d0ade033c8aa887d0c65033e1a683571656198c2b1855f258628f4398810712ce25a41a480a70b0621bc439887b1fa6212c42087c712ba13fc28484790d0e1e343d1807116fe150439984c922e22f5a038c071019e101c14a83c10fee296234bc18904c601a451686ff09461a5a37fc0690312098c516896b02762e445e1874f17ba1dcc2b5886f177a1d2c37f469780d206244b5897d0d2d28b65bb8b4d16c228661aa89d58946263611a869790de1a5a4b5c35b12d525f67e985a1046a25ae1a68ba092bb04ec0b488071fad251e2b78788915b22b44ea48c98a5646a2460c533267d22de2969260916714d489048a58336496a443c4a5220120e629a8fcc905314b485a48178ade) (ReplayFast.packedGroup 6 0x2bec572843508ea05fc1fc89ca88eb0f9c02b8bc3212a040c7e38349014211d4425885110de234491290892382002c9ce452396122c0457583e7086a2d0228bc4e9042e2bc2278c713214d124625e8466852b126451b40d1852a0342243c043025111f6954800b0f350136026930c88f7145c09844438f8a11aa20cc527083204c2174c19f03360ba2212c6050ca211ea20bc17f1f8d103e0e08c570c51100e6788f7708023d7a1fcc069001d0f662f4867c82fb0e0c05a878f0ac6159c248852302f90e4e3a3833b20564302176c1c719da1a9c52d42eb89a613c426a404d83162e34263853f0e320bac07a804d0b9a3aea145c337138507ce07f92f08367271c1e189ca8323137c15d4175801e273a0b8c13f21cd01360c5853f00990376083880c809b13cc07a8c0107b22f74095400ba5521e5402680dd1212002a06ec04d03164aa43ca858721062e3c56e80ab81622b4a005c04d0016062c5c692a90f2a1e4405584bd171e2b6c4e28add01ba4b0c1508a1281bb037414d8a4081bb2ab45688ad5157e1c8c07f83570a6a029c09d881f02e102ae02692a90f2a1e4429f818b171a13440558add255201343ca8ad30b0e4aa43ca804d0163003c4e240ab8b0604fc84a810302ea02ac3bf80b12042208c0ad404d80160a8c5c792a90f22062c5898057139d007e07981628017002c0c5801f009a1c641c9800b003e062c02687191bf2062c5c692a90f22037400f800b088603bc03d8121232a01dc0398fbb022614fc026819117fa160c2b487770ef63e9c17641918b0606441f593648323160c0c8877b17fa15a20c8cde91bda379c16093291575037629f818b25521e44005801f009a01ec03b80730f2a2e342c1815b02c605141a380dd20524ba42dd819b033217248ca826f023219f425e8c6925ba1dfc14540dd828a04fc38c807700e6160c94081fb01ba3b4408c90210efe3b9c50a84ab11b10376481892d05ee2852026c07b1801007e00592a90f2a1e4429f818b03e6007c86f80f5261a3aec88d815b02c64d4c2e681451f760d1c90681b304de428410a827704f6013200fc18b003e0642026d1112681007e0c587191bf2062c5c6801f03e64aa43c884d10806105c2f685ef0166062c005853f25521e440f9801f171a134424183f917fa120423e8eeb009a03cc06e840f0eed01360269028882f062c005853f25521e440f9801f171a134424183f917fa1204775858307b618ec8d78105081e04a4814820b0099103e08288dd1045100e0c5801f03e62e34954879109a2120c005853f1bee2f041fc84811dd637cc35e8df50d02470c20181ad04d2058c0af80b301b9100e10a806311ba208c026909287f31c641c9cdf903f74a6c496401f971e062c5c684c102662eec00f8021004e02da00fc18b00162e3c5c684c102662eec5fe81f3003e04142c180b718d207ec012815b0ea61d4408a91452716396200fc18b0a7e002c8be8b8d09822e3c38c81f309264aa43ca87910256039c07981331776007c3bd87551bf230141fc84ab1bd9007e5fe858303f6006c00f8cc107e20724395877f0efa0a343308777028a05541c99221228a181c0d782148727039c38c85b5045a19648da901904ba10b452c861b1bf20e4c5e041fb816e31a47e541f38316002c95487910a7e2e342c184c71dd607cc09f9095020605d40ad877f0ef604c407980ef20422ff439788b883e7062c5c684c725521e440fd81f321424c320f9c18b03e61c646fc41f383162e3425e800b0a7e07cc0fd861b03162e3425e800b09264aa43ca879101ce2f0460292c307270e4c1fcc9c1241e274460c89ca8727015c55d8b0106a208d4413889f07261d7436b41fba5521e44005818b171a131c25e84930f2a07ec07380f50e3237cc9618df9180a26a4648805715d62aec5808b09080610041a88573046a45aa0fdc00b03162e3425e853f03e7446c0ad8c6903232eec099cd1101723242048c575263d019e93e8958801704cc95487950f22019c29f818b060e04c40828ce701ea1c6407780f325522e346fc80912106002c64881310a46024443e8191083649946888dc11bd237bc6fa81f308aa285a0c8c1310a4621f472c8b291be6257c82a85d70b6e0ae46888dc11bd237d46f38dd104be180c1618ba681232f043218cb080cf062c95487950a7e04cc67380f3012206c40778199032221f4033807f0472416c81e81b71be634446488def1bea00c422a8757034b3fe404f419183164aa43ca853f0266339c0798091020e03bc0c892110daa41642db815f1f9e0dfc42b419183164aa43ca853f0266339c0838b8d02aa439c5fe82cf0a321cc42c18d11192202e46c78065090e120405b862b011e0dfc1464091a5521e4404886430a7e04cc0c5879519ce03d438c8df9178237cc32181fb14422bac3118df2812314fc0c592a90f2a04cc67380f30f222e34841809125021cc4083858317fa057c167842502860fc484985bb033606742e481eb04d619f451d4091831614fc95487950266339c07a87191bf214fc0c5813325521e546738bfd059e0fc45c6840f020e1cc42c1842502aa439c26080ef1a2237cc6f78dc11922175c1db819103ee02e46c780b7011e02446ec8569048a1de47d381a71bee379c3ee85ff0ca21bec2d8413383163084073815b0a7e062c61080e7171a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c222891705da245c0138021016e187c0c580a71b250bb64bf92a711a2234c42885ad0e5e124c5a4410d9216043400589170612171c2e585370eb628bc176831d130a1404476431d8b960c242e3875b145e2e5447288ef256e239a176c3bb077e132c233410d921e248c17689170892242c2678531267621bc425831d0d0e4a8443d882f10e2203c2b6843509360f9c3a683370eca199408686630de22e3c3ce410d81424d54086879d0de1043628b8903021a2362176c913122e242c491849b0a620c243fb88ff055a0f4c439887b11fa2104417851720be23dc506837f0e620bb21e9c3350612171c01387f7046e245c24d8531055a21ec41783d3122e1a9c01380210522150c05b43d386920f4a2a1c6a707060a445178745093614c41568871101e21bc42580a12462150c3b28665198d26de11f8d2491ff0c243fb879d11fe0cd41a385c7004e1fdc11b8eb51ae608fc77048ff91fa22a447f4663932a23b44bd84a3069a198a1c0c71312c104361c0810c8a6f14dc86f49b58ec6203c83b4887894a14d430f83e7110d1fde1dd83bf0fed129e29584a69367383c5bb8dfe935300e48b349a3a50a2d8a34ac6951cca395c11f8d2c92d70d3c3b8c74f0d1a1dc24abc13b22a111961dd83bf08c924d63aa89318afe0bbe0a282ee842f203c10b44f18a6613c2492c20d12d51fce2af85590a4d1a5634a8251048a3a6a34acd5304763502349c6930b521a52113c35f0fe6089a48cd03119c5245632690aa920b02ec6d44887910e419246ec0bb18d922ee1a28aa6917301240ad488ba40e13f4836447789421a3423b48578c06087a40fc2a306a60f14826480d87ce1274346920321891dce0ed8ecc8467255c11946b38602447a284c53f0f2e1dca283c74920e90f16449884b0d1a12941e244bd897a420c2c3800b0a0e2a5c45c880c8a0f12f42838a59256a489c841880d0e5e124c2848a9311ba2a3a284c72f0926161c0078aa511ba2a62283c5070e5e124c95a92a92106161c4458509135a215c40f86b30b4229e40078a7e903f207c54748578016215c54b4509a12a0e748dc4507a44e29940a285070a122962283c8bb0e5e4ad484182a30926297c7c288dd0a0e26d246ec35502dd22ee00590830b0e2a5c7c289bf1173003c554488b8b0e489c5528a93001e222c4dd48578016161c554888b001e26fa40fc5871532222c00789b6901b11d44d644178206105a3c5d22708f912f654585872552002c3978a8d09261e2c52c888b0f2e26cc544800f150612f40268a85150e1acc05392ab01ce4a348e58a6d148e29da3c5ca8b00162a3429f85870f162a242fc8a83001e26cc08193091f0e2a1c95b8a768f171e2c23a89b28f171cbc249800b151a2a2c2c3800f06aa2a0c25e8a8502df1a3435980a702dd153640f850d0a9a44f23abd20d237518ae829862a85c315cc1704663814e1e2c3b3866287bb3a340f88e8685c314b4275404980920f7216fc2df05c21d5a36cc5e90db219fa01ec8650d21005601e80148fab08e432e47758cca1dd23d5c2390eef010c0d84717924a267a2e2c5c51a2a343c1258d1e8b4f169c92b440f8c06103a2e2c5c51bc6092470945c584c209346ee42d38b8a1ea43bb804305a608fc0628c8e85a717143d487750bea08e438b8d2305a61a0a38bc5c50f521ddc0218c6d0096346411c87750bea1ebc68184e50f560a6c0658d1b0e2e2c1a3d5c70b0bea1ebc3ea47a98f52343c11d8d0a8f53094411f8dbe8f0308f4687477784724ce43ba47178dd234922e2c7751bb234441228dc1047217d43d7815b0d021a0c2e286531bee1c5c68882451b8208e499c8df91a2209146e082390bea1ebc35d8db50022012c0218def1922027409980c7201a363c6f8883318d21b9c432846f1f3e37ca3bac7750eee09641268dd88eef378c11f8df48eeb344468f82411a1d1d5e0e6862a880f14f4203879b0b3d15e61aa85788e5f062c5c646b38fb623543eb8851014e43a2282c8cd0fa61d3c28288068d0b427c293439386aa0e4a2d8c17f02063f1c23a85b101e603bc3428923123e02a2342cb8f0d0a16c407780f302fe040c7e38935126202a2350c435263d11de23b91548d0b1acc25185b101ea03bc079817f02063f1c35085b101de03cc0bf81031f8e42548aa886f11260d2486c837914e61a1483789068d0b15ac29587690d0a02a43a789048d6716c407780f30d6605fc0818fc7122e245405446a1923624640544685a1b202a453991a1126116c60bf91f08a4715ac5c1451785ee1a8223ac17f171a124c954853f02063f1c0509095069216c42fc84c5099a1e5c98484750a2e1cbc17a868501ce0f1c2918af68a2f05fc5c684930b6214fc2fc84c5099a4aa43cb8103261211d40058fc701422c0c57c8aed07ce10d428b87a9217111d656b8b0908ea2bc2397c17f171a16c4266909506921cbc57586fb8a5e1bea397c53f020605fc2d885f9171a133498484c509263f1c0509095069204fc29686fb15ee423429146fb8e261c847f746b382fe040c05a8fc68b63222c23e451782fe04fc526447588ea15d457d8ae507ce14d428b8b0b0e8e1c842d887ab22ee0cdc0078b05158e08144e545b186920d5484a89ca8a2f11240058b05242621bc43888731096203c43488bb0a2e301c3438ac7258e2ad223ac5750e26) (ReplayFast.packedGroup 6 0x30b418487e3103a30941c7824f0679070e08087dd207e00040ed900b037a18140298c3b05122fca0ddc15717f1065e5e980c5184904060ed81008003076c00087eb0fbe04065f18c4304a23092003c03717c5000661882c503b6136c00390670fba000484d81c3186e168c5a7803f006a30cc9148bd28003076c26d800100a22d3c0d48bd30bce30dc9148c32800f30c416281db201630c416281db0b5604046148197000e06f2080c51b05ea14740dd82f107d500ce2878510805f1bac37286df006604040178d5b1de202f46d1402f82021b7c37286eb006608e40178da11aae097c733926b01720562017c1010dbe1b943758033047200bc67c825f1b3249ac0638c7e805f040436f86e50d7600bc05e8d5c805f08e401780bd1a6e09dc69e82471a5249ac0608c70805f11c432480530c0a12cc34888990fda20dc0e282bf017a075c11c81f50bde49ac7fa81b518e2355401783fe83eb075c12e8d29073a076c1838d4e82031b7c37286eb006608e4126810104a614a40fa80c319ed14a6375926b0a5233f405f81588a5349ac06180cb18d512ce302924b12661a42126c6df0dca1bac019823904a209641268d9b017a39f2126c6eb24d61b94062800301863212080cd7d018633fa019c23904fa0a0c08087650bde49ac12684b30a5200cc3b687af1a111dce11e8d6e8edb08e412087af1a0914a6637824118f112ce69a82411a7100ce0198765047212cc1208d451a9622ac3f5883507fe19746a144b3819635f2126c10104b208fc0648ebc820308e40808d5b1de214a4735926b018e3322080c2390eda14a41268ea51c9e3a1474f85ef24d61ebc65e8db7006608e432e9009096604023b6c2391aba34f46ab8d37048e34a42f7926b0f5e31c468380330cba40246aa84b383ae0ffc25992568ecf1d9c3b68d3d049635423b6c261049a3a623b3cd5b1d46092476d47658eca094412c823f1cb51d963b28d31047635223b2c24104a6349a3a2c5f10a151d0626d85688a5b14b4802471b8a421e1424446f1939a0fe458743238ca2021492b902504450c86191832081a71cb406946d98f523032202c713080914961aa85248d6314cc3a044798aea11e2350c18d11750ffe2ef83fe8cc709444b344a78ada129a1e6c5e707991986132905c8653194c36c40158bc60052133c2670651025604a866085d341e408641d385d2074a2d0c53b2611167e2588b2681370d5404d43cd807e0f322a1c18906020eaa29bc13b0ade0cdc49c452984be091475145178bc23e021eec6b11e0d07d673382591a5d07a60fa851712ba07840f48e6883eb14a41ee81ed03ea3a22294ce491c8e07e4725451783b2077c3b941778b0a15a428e8176821706740098027011e042a24ed045036216d4009823688f312643504383996a0e0c36086c51c710e0e6fa86bd1be50b264f4871313d907ce2db908682fb1adc0be41ef9ece3dac35e8f6c821b0b242e589770b7204340f7871503120e0c0b28917004e008405b929b03e50b26086838302ca25dc48b85cb004e16e401082c908f2258c49885370eaa1c544b08713001e02dc4ad80a71b661e6c24dc4cb0e5d11e6164892307062e544bb4393852e0e4a164c9770706161c0868165122e009c0108069016e029c6cb82c90f3910d642788cf1019101e389897082df12940b743b1813a35f21c1c38311b10e5629891e087073e2408642ef8d1a1ca43b6410d821a241a164c7550b060bba156c71313110aae389898a83e7029c6ca410d804207cc0b28027016e043448b80a703120eec279871b03f63652142c181076107ce46c8b7d021b0aac4bb810d1216245c0f98923014e18cc3ed88d5254e062c841800f00162be20f9c1f3050a436446c428583160aac49141f383e6242c48b8285124e04ec1a6833705910a16155810d003200ac0138021055a236c49f853d05090ab60f98927121604344bb82ab06960bdc3918917103e12a4151882b10d20ab41c1849b0ede14a486f8988870714f42cf8407145e060c3bd8dec855b23a400588ee855707cc4bb810d1216245c00c802b004e008429982ab0946150414282ad10de21ec4178435070623ac46d82a305ee0e5221ac34d0ecd0e0e00c802b004e00841a4834b212a236a155c977121604345c3856f066e1d341dd864117061c2c389847911ce26440bf817083e725dc086890b077613741de81f30556150427982cf0e9a0cdc2b7864117061c4c4c842ab83e625dc086890b09ba0ef42a092271f2e0b3c478899705f60a7415541f392ee043448584350a82489c7cb893f145223c414e828503e623a2142c585020642541c1828489371c8c1dd8517105621a4603876f0e1611e44c4443592ee242c48b8435120511e629c8cd2886b145c4168ccf094626321e9c71313690c761a5895685db23a40078980842f1354057410d925a172c2dc82ed021a1e8c9488715088a085c43c92951311085e48b890b021a0bb49488217094223042b7858b10e2203c0fd8c88842f25e44cc89931316126c8aa8713042e21c2176c57f0612137400582ed027e2c6a176c00b021a242c48b82ed11d626644cd92a711a616b42d042ed8016242c48b82ed12f6267447683e7093a25ac34688d110a2029c23c42ed8016242c48b82ed11c623bc953868d119e234442088511146221a176c90b021a)) (q (ReplayFast.packedGroup 6 0xf9c2a444358e4215ec30f843507ce22ca0bdc36d168a02d40bd48fd941227f424289f691bb18140e089330d1d216e11f8d1489530bdc254473f8e460bdc42d873e846308c41964537869a14da40ec6050d211a7e5e189d0891b1fe424646638332207226ec5d509b9184e1de86128967115425945db8bb6198a34cc69f0d321a9408685d08833150420c450586b61412099d181026602fc46e48f78a6a1cfa479c0bb190d23c617b89c082fb1cc40be48ef9dd202ec6d646ad87220bd409846138b72172c309445188a21ab2247c34d091d23b61e7846c91d30e144568f2e91c710c45c948dba06219fa46cc9bd13fe0b9c4fd48d5869e0d544f048bb84fa3caa283c3550a0d1a761a9834f1639184e34e83bf22ca04320d9c1b313910f16252868d078a184a45bc7a7116d227e51f8f8e89d74664275489b8cf6490a44cc3c313e9222e797838d1e21221e8278dfa8f1b1e8c3c648119022481a42ec6b7021a32ba27fc4ff10b921e60828130891710cc24548779ac234040618d7e90a31b2c717484f8d863b62254c533095121368a68b1e89fb1d244378b1f09fe13f482348358ac6119a1b5c30106d61e4c1d9482d818a37a2412c31f180d207e2648c54852302d414843a99dc20ea46f5462b8312385a254cb1f17b212a22a5ceed080233322a4c54b0a910b9e23c908110990b9617282e70c5515262a490dc8ee30d6c3b848038b9216ec401481d833a46f413588f2901b1bf439a47738a26145430c42998ee63b8414c8d6090133a846ac82491db1201611f82551d611dce3b98eb504aa35323fcc3bd077e122408645718ae21fe46a782571ad11fe613082551d9d15c67638d6504b23c3a296c5710a591d96563876516111a76354810d0d391dce11f823d1ae51d9e3b38c4717d2092461347678ece30bc12a8be48ecf08fc11e8bec84831d9c12087f9047e1dca3fcc2411d6609546a4424184ae09641208d3e8ea31fe43a88e608fc7041c65b47a98f521f8a3b2c9cb1616226c58242478eca091a294c5330b1508ee11d82511a9909161228e6c848f14a4123825f18cd091e69482471a791f8e3f18e648ff33ab472982411ce5091675382451ac11f8e77282471d351f6e6998e6d047e39723d7c5b50b6e425c11b47a98f5239ec11d8eb68f5309048f247858e9e04ec1ad93271cde233410e89728edb08048044753a3da33a23a8d2831d2d1d1635491628dbf032c05f84408ce33c0c1d38df48c27227c36945f7864e184c19645e5808e4de42db905887d726cc5bc83eb061a376a2d5c56f101212b488945a3a29610e2294c7651cd63a8c1228d5a8a23224c667888a8a1740ac84444e582760d3443b839087470e941d18dfa89bb1af462744b38bbe00e41e444ab8956030c0658c7c895732440608d8e894337c464e80c51a3511c62508e3684d317d413487ae88a31d443a98caf23ed0ffe78b83a71c050fae5bc8dfc86233cbc1888f0887c7066c0ce828c86230c4475a433d895a2e7c8ea43178f26476a178cf571e2a0e9479642c7907e1bb42f685eb19a50b0e290878c830f061c91f42bd87c612ac4e1426f900a1a020c8c4e10321093620e90b683eb09f43c741e18d82192422a867083b7157426d90fb201e106c23441c5833a137c26e86590bea17420e1c1e5248106ee2ff85d703f21ce47ef41b78bca0c920d4c1e105860686302900a832f194492786c50bfe1fe4412868e820307e492f40018002304c08089250002304c08080430aba136c0d08c3317c606a461e8197024208245fb905b09ca30e4235845515e1065e0cb8001182606a461e8c3718561ce461281f917c60684619855d0bea30e4235825908aa29240d78a94832f00046098197020206a461e8c3718561ce45f181a11866010c2ae901904d230e4235845515ed06a626f84db2349068626d80011826403c080841d21f6065c2ae846904d219720cbcbe300fe065c2b0811b02bd033610581b68077107423440018202000401d8c2a80ff15840b0403b824a2fe2003ca670e262982000c001183a00ec6168c25049e07b403f80070fbe1ff45fc8c2503422fcc0668c3e834302ec5f140cd8506183c6168c25071e066c2af84df09ba146c15286bb019a17a42e8865318761e3c3638c350b321e62066cc25185a0e3c1528c390d8206a2003cc2503da00ec616824f000e068a03fc00717f207145e98c2503da00ec616824f186e176c16387e710ce1ecc03f81bb083a30d40648be280ff000460e81c517a6017461281ed007630b41278c370bb60b1c3f287bd03360bd40d084dd09c230cc5f1826b24da30fc03b811b019a00b40e1807f013d071661281ed007630b412782f5034201b410d826b1419070e224845108aa30d461c85990dd2135a0ddc04509b6442c85b83e1187a11242f9873918721b2c91b862883530a1c61d403b800230740cd81a109ba136c27081bb17ee00ec0ed8bd300ba30940f681c3186e06a43f287bd038a30f439c8b0909ca30cc0228be3005a094403f8a67013e09bc224895e8387309426d82072452286c61984e5187a1d1413787650385076e61280c517c507163a281c50bee142a0e2cc3317c606842ae8c3908d6097c22a826f14b9070e3a28c3917c6157428585f7186611ac80d4101832e2f8a000c1010002070c1618c2909be0afc27082bd062e) (ReplayFast.packedGroup 6 0xfec1ef403d827a052c06a80550086021c02a80d50bea052c0cc803d1ae6118c79a80391dc211240418f4d0dba02047a285d901b23ad4042809f01321ee43db83fb0fda401c111886b0b520c240cb8e9103ca070c8058da9057e120c08684d5030e063c282828908a103660418f4d1ae60694770408380aa03542fa814b008600f46b984631e6a00e4770844901b23ad413281b50412020c13e890481b30214485809e81ab015401e8d7308c63cd465580d50f723fc40f040d581b23d3402a803d195635cc2318f3500723b8422480bb013e36a404280d481b3015401e8cab1cf235cc2318f3500723b8422481e10fba1f9481f87bd0176027c6d48005010a3ad413c8e9103b2491a02acee100aa03aa06ac2811d6901567a581471e8a175477086cb01aa052c01e84491ae6096402a81a11e9a065c74881e50c06036475a81a5850224120d0cf4b007a052c06a81471ae6015477082591e8a1b2c22486490bfe137444687b3207e401c43287ff032e3a440f281c3084a068434782a51b523ad41a98916832f010c02e81ff00f901560a58ee100aa0a9a0a3c0d5124a052a040c427010103663269179169903567a58ee11cf200f42248d7304ea035474880d91e8a1b2c0f88ff30c9219347a6827b1d69035601b8ee104a6178401e844903b2145c3ee87e7200e1ecc48a80d481b3052c73c80371dc2094c2f0803d089230441038a0d03da3c4416d82d51e5e3c2419287dd0fce401c3d9831b01ab02ec5ac80d881073b8444583ad14b102063708452807b020479a803d1ae6052c20e8082810300f46b9814b0102010c77080551e96021c01e814b07f602046b98ee100aa3d2c09e84271e8a17642498039076e051c2c381a51d6a065404280990ada02ec6d480d51e9a1b1432885ff249e065c3fa82cd106e3f9c926862707961c940fc870f114d06960218732827b3b84075cd7301923cf202ac3fb06ea177c25982590b5e032404c80bb11223cf40428da900aa3ad206ccf4d050a3ad2040c14b1ae600f41fd81470b0e39e42f380811e963b840648f3d084e3d142ed81f10fce219c05d924d1b523d3406ac6dd23bd026601c81a50791020673c803907f60dd4259825f0b5e20ec44887bf013e02140408eb51b520154041c4d31e79015621382811e8a13747a6403d829600f479a938d216d00f60a58ee11ae600f42c4808300860154043c2392671015635d83c101923cf437386dd1e8a3d342ec80550f720b343f68f450bfe010c05d8e171b52016403e812509e6075c0ff8f110c523a440d48ba91fa23c2202ac043028e161c05d8da900b201f426781d703fe082423784811d223c4401c85d9028e317462d8c5f18c2385c0c4811b02fe049c08b8dbb0a4e1c7c04380990aa621bc4498055249a2214433903f10ca1ffc0d0881d0d260404327888e80ab064c1db853107fa0f0c430805501aa03aa043c0bb1b52051c04f8005010a103c75a827d00d2222c4f340838b121aec01e8d731dc2051c2c38e791956179c0f087dd0fca1f9c3ef8ff1200e21943de85af10ce1ff40648f3d0dce1b742678f451e9a11bc0f885ff249a18a41fe8531017636a462d8c5f0e96385c437887300d2020c2b6844d0132493c75a827d1e5e1a4c15288a90e421dac286855501b204f2041c03918b6317c04f83cd0106021c2b585550c9e1a420f0ce790bce00e4192403d9ae6052c2838f3d0b1200f477081470b0e133c482804300b21bd4106807c807b16242838d73029601b40a382751e9611547708259150614c435d8f3d0bbe161c26780bb0e9611bc6d4887309061bd44208f4d0c3619240f0840b111a0fa401e45898a0e3cf40a3858709ad114e30484528a0f35cc269c0c91dc1114e106907c82430494090816286fb08e4340437588a6115479e82a7883a3cd2142c2811b51052e66c8ee1018a35ca0a3d2a90de20a9c1ba81470de20a9c1428ad906f23cbc7aa8ab706a62c420a3c6f1054e051c0a584d2828f0a9c37888b309a605141bc80b50452051c2fb42a7854e1624153850706fa4252283c69d054e20542838f2f0e1222066d48ee1017635ca40ace1703022b62384c1731c2d1a765c782a68c572cbc7a245898306385a283c69d16e20d2c59d44d389a63cf42838bb309322efa283c4d31e7a12c449c42a7912e18ac153450591d2254449842a7a552257c4ae8107139a1c2449f89330276259c28385050e9e16243a4829d102a0a9c41383150722087417a8921038e49cc38f88810142030c05f828f1e7a3364354807b099d24864908a5292cf2edc0078bca92bf273449f813b1ace24cc1a6895f17562c3a4afcb33001e2ce24aec8e913d625461c289511e5d123e09d848e913327ec44c8a02926327bc1c289d713b63cba44bc62b112e4aa44e64897a55224c40078bc917362dbc151834d112d24c65c28931176522ce34088b31e9524fe5ad800f16dd24e62698bb1094a3cf2499cb85001e2e6a498c2a31dc123f647e8a04924715d4223434f95f2248c4ee834f13cd248e1aa835b1685245e13e8f2e9217405492746f19c2e1bc457948b391662a8c3338a9091fb23f450545b78b6e40421e9c7210e8e0f4a481c10b26e123fe1288dc4916719a43378bb28cb7078c72641b18eee06c402381288af741fc20245498cb62b4a118c431046110d6390868d086a))) (q (q (ReplayFast.packedGroup 6 0x211434d42c3852e2432129c43910e621a4278876f01ce0bd488741878d4e094c21d84bf030e19dc3a242b18d4e0dbc1f181a18f261a9c1b7915903421142153c635062d094e35282c3146908d63378d8484432bc43898af6840f23cc63d404980924aa20d4c3e70a6a15f407f87230a9a42ba098cbc11c8904b61aa850a825736cc6c680bb1e0d026e05d80c91b610136456809a8093002c0958253031604b4024804d0b0e0ccc3c58c05026206a41038221117a231c4498831046a0a9c007834f21110a9e5c48b7f0a5a2e5a098cc05212a0d2410387cd0ec622f4463889310620a9c86c8131174229445c042a797162e248618b4284a70124026834314b21cbc096818b0b0e0ccc23e878b180a13147c281a90e8e081c3b188c7109220c411a87d9171211e45c84235846a279a096c00b025909362d889c4825b126c09642078ae6081a11ac2c913d214b44f2404980160122102c057162507c657c89d3001e2c5a0d9c4ff117901260968049009a1e4429f818b0f1604ac2fc8af903662c2c58b818b00ae16c44f189f70af60aba0d9c0490f222c5c02487910316015c10289d282eb08ac04b412d809a1e6a024c04d0ed201243cd40dd820e0c0c096404981ba16c439784cb098a012456689d115ee05562808b008093012406e85b1244e1cbc26584c50ed204ac3a3824d03160d0c38c825311b20d5411a82a681bb1da406e812b8e5e14fc0268049261a13cc458841d056241a206ec18b0a7e16c43b4804d00921e6c3c587190bf242dc02b869f0365013606e87950f2e2c541d2804d0e321e5c06e8bc1073a42543ca8341268a0e9c199812b02aa2d9c500835b1c4505560f681a501ce22f49468893157246fc860412b874a013438c879701ba2f041ce909506821e541d382e51c4503761d2804d0e5e124c09580dd068a0d043cb8795074e01240368333273a1c640aa86690ec205d403d90830eee4db47418f0104a236120bac8c5114605d45d7861f163105d6461882915d9055625e8a81154220a43a688c3034904ae06e8795162d013602681be81bb1e5c3ca83a5074e0e741a283410b0e0ccc84a80dd02564db40df871902aa2bc454e800f0d3e4d1c4dc41558e8e14bc2b98713034a0f4c45e861f112612f486386690d8a3c02095c72f0926425429f908306ee01340aa82db15c903761a28341066603749b681bf14ce42541a08669025605d41ad937316b905d638c869f268d04ae14d8ee481bb1cbc24990950a7e0ddc06e804d16d22ef454f8a03053619a41ad83c481bb14fc1bb90830ae6299c33480dd088e27845b088bd014e43aa06ec789117a231444988a3025641bc1ad877120da2cd438f87e301b905562b987470a5e06941e988bd0c3e224c86589f1264e2d42095c12b13fd04c687e8aac809301240f8412995e2003c4e54049868a1e541d3839d059a01242c3813126da0554094909502ea2bd2094c129227247cc534412985ea0ccc4d3812901ce07b4578832514c1055609883450f2a0d040248155154a2f345b98bb9173a22f4449906f12861d24503415580920b3417a839d06820e9c3ca834502624db41698154864b199c8f942d38a7e447a0aad09506320c9433482d282630d143ca83a706820e7416682f50092420c2bf853f212a269c094897502620ddc0aa80f30a3a0d1c21f809f02650d1e2b4937b07c2236c23543259c3e47cc16942cd80160b320d4c1a917410c6e2b087ac863337b468b80c519310bc64d0925914550b9e3a789d885ab32544168d128137026c60a8b2c859b012416a879a8137026c16642d580920e741d383a50f2a0b52172cbcd16e60d6c50342d586820ccc29f90950d6604a407a871905aa2ae45e082f1139e0d5c1ae8b7485ab1cbc249834505aa420c18c42d58a7e1acc1a0909505aa29d409480f501ce1cbc249834505ce0b941bb8319a6da44e478d42e795da4aac57242e5a3160b6e585843515f50b5655d8e9507fd0b4e4de8a2715510b364ed89d6858f0d445d542238e262bc20f8c04908f904ae34684a524ed03e63338922815708e41a34099896219ac1d8406f8db61fe2024c0490f2e2b7402487970e5e132c2d88587015501263c881f1162e07c43c887970d76062c86d872f0996131437486eb0b621cbc249853f0afe0ccc11183430092398c2d08143013204ca024c2c711aa2bdc07c806f117201240a1812b026501be142829d00dd03e61e18bbd07ce03e444c406f9c3238a46018c9b1c4e0e1433682e500de103c6e942c793ea2d5c5d185011749088e3a38253068e088c38c8347058e051445c42c7850a0a5c153ca9f152a001c8c34285992237bc2008df284a712f45d182e7174908d614b82d3063237b207cc355046a455c41380f90d5907c62d881f121b61cbc26584c500ae094c2d08e63020a31a409942538e322f0c6528df9018a348a095c0990255088e0a28e62840f15d457841b3836638aa0f8c5990e5d07b629787130ae613aa0f0c0c3019231aa0dac0c719f106a64f7800f171506962b98b3c834314541634197808641620c7c23f1ad5061e244871b07e6453a0a5c6fd262d051e32488dc827b0fec26b40838d82020a02dc05b115d049e3818734822f049c08b852681d7161434240d9809611aa06ac08f013f02dc3dd809980c202da041d02f115502061fd84d080ab) (ReplayFast.packedGroup 6 0xbbc5338fa314aa015c4be8a6082f705ec0c242ef935a05ee09f805714c205fc73140578b6226b40bd8a5905de015c53342ef82fe06161e489ad00d2299a0bdc18902f60f242b59149233e295a0bdc17b06d226b20bdca55079214ac2b59161135a061417783c914aa0db453e88f513620ff40bd8a7a87fb0f2425183c90ad614ac2c583fd14fd0db652a889f07910bbe1e482ef14d613f44d7813f06da109a177c747088e0f24295856b097223d42c589b110de04fc4498b4505de29ea223c729079214ac2b58359097247a2213c179168a028423b8a6e87fb1c84437887110e6224c407886907fa0bd43b743fd8e8e42243da81a48793298c024844714b2063453383fd0792039c21383c723360d2417a83aa8793298c2238a59031a0f22223c44714cd109e2138a68888f298c0c580570b6226b2213c00b14c50b9e1ad82e7218510962b7833709c90ff653083e98092062c16843c98092058a1a2c34506e90f165278f051eee1b3c7b6437786ee3bbc77c86bf1df50dde1bb86c90d863bfa1bbc3c51de10dd665c86c70d9a3dc21a2c6c50d9e3da2192cb17062e2742159c43d08d10ac64db8de484db0984781425f9a2234541278d0a8463373c721825f1a49081e3a382da837f15bc3a383250ebd04c65759105161104a625b8ef682270624089834507f9044e5a582310226081c1a2818d242204c415881bf02520dd413680e715ee0acc58488b715d509b69178105125a09b21bad2b516f60434136892b104509b61ba892b1f7504a60898231026206fc1038345031a1a842c3826d07920ddc07383e906920f1c0944377826208c4350811304da06fc917810506ee243c489891b090a249a1e4c1bf0b0e23f4007842515e109b60988345031a484435092b516f604341bb88230b7606640ce826c86ef04c415886a1031a0d146de8374822708c4103834504620634841921102621a842bf82b10a7e0ddc086816301ea057c07385650ac22a6c9b783e108f63eec22181130832017482d83c903d2287a103c18d068a1e5409883b4817f3c4c10380bf018a34021cfc1610cf24432159c9d115763e8458b4231856206241a2813105660ed422384270f32114c1188b0f0b620e7a118c131068a0624158844708a6039411885b1162e27448a48acc846304c41a281890562111c22983ab069229d42d8853301ca08c455e8ab1263a2aaa118c0e508a211bc7d1823088df274c4ab8b0a88a7057c33c87f726de3eec221827516f6403a228c9c31f462b3a223c34525a1109e0c48131068a405a159c189178d08c63a385330e4245dc25789c8829b053c218814d005a0cac1598230883301cc43c440f899223b21fec13126490fa609883aa867f1d540a6832c81cb15b4072431f939a22d4587430f959e2b347d18aaa85630d14516413196fa0c141588131068a0cfc0c48509063e267c8e4840f0ade28448a48a228563062415881d702620d1419f831f061e14245878509073f22d44e6430f86020c3c8e489d10ade452458b430f8ade1d34299830f2392274c39089c1139246fc98d430f8ade452421c886f1fa643d48e48abc856304c428481310602075c1a2833f03120c7c18782b115550c3e5b7830f13bd0ac617a856f159a2b0c4e189070e463e8c25788a7159e0ac4996431f8cf224442214131868a46e4098430f801e2d6a098c301068a062409882d181ea058a098c131060a0cfc17a82d1156e2aac76089c115762ad4005852f270a2af2168c1310e3206241828345067e0bd418f8acd14422c3c4e88b131d2a0a84397800b255203fc2288493162e0e7c20c906f07d23b5446788d1061e1d7440588a31d363b9416886d70cc2487a18fc13103120d1419f82f5063e1c640c4830505ea0ff400592a908a20e7c2138bc3133e273c1508418884f0d5c0078427160e1bec58a44278e32109c50d86fb1445109e150862108323b8c11090830c850ff61828a1d161a27348e082a106ae0ff218fcac7088e270c0058acf06ba1bea098c189060a0cfc2b782f502622ae4507831f157504c62b7845302622c244e89175162504c62b7845305ea1c8c098856f1786109c4e741318e4614cc2b782f506ae04c4453884d262504c638c846f097204c2237c719073e12e45e08e2288a72b345088aab1cbe2b2a228ccc5239a0ad2223cb6f163a2d943e591c6863f12e418f44359d723c2a213c4b9114d10667738edf06163b0a0eec56508cd07660ec841903ba196a212caed162a2be42428b16883b3ba466e80c51aed076620c8cb303b232ea20ccccd03ba39b2117c46304e906a605381a8829f053c011822e881f24844d2433f867e08a4182840b8f821364023826a87ff361c3ae8d8c87fb3b9c1cf8f06863f14cc99486210b160c7c39e43e981fe0d747e18fa087cf1f3c8a343df84c64c1a1e9c2591dad0ea617c876e87470e8c1d443cd80861b521e4c64303e6486420c43c58d7a3bca1d8d1eb194d08be11785f6875b431c89f868b0d121c443868fe68107078c041437580922f6a1b1c5cf0c250d3e02492ec815302d408680a8868f46f49b8825c862f0d5418b417b8d5205ea122cfd30e8508ee122823b0fb50c9645e8511118d0c5e41385251fa6224c2a3854525110b96400894685b715bc40842d38ade0d8c8fa42cd85f618943f842c98aa617742a984af10e2)) (q (ReplayFast.packedGroup 6 0x5ae25284b109722ec2014cfed04fa197c0bb4025804a242401485b111ae2e1c495410d87be001a014c91f0092198a012c10d02d60e74089819d03360094401828c804b00642e48029021a05ac1d28017004a16ec2e6839d03a6044c003819d0332067c3a88e510f520b04480416b8332044c003819d047504360898007033a06648de40d781ae05ac4e740d781ae2c34954818b021905ae06b84751619043606b8b0d009204348ce8aca821b04ec06b8b0d0092081456d8113000e1e5419c8b13162a043c10e82e681cb463400340d781ae2b6c2d880e5139d035e08980070b62273c06b8acb021a2ae44be8b07178214ac010410d8b62273c06b8acb02760d5c87a91511fa62c1c43785530e96043206bc0d7162a05ac1a0858716261e640348fa317322ae41a48301075d035e2b7816b0eaa450458980692396037c95c80d682d7039456d410d95d211cc57a40e5970e2c4a06bc60107a22bfa04cc019033a45a2037d21d0481019e00c804906d6058c0798fba80570d0c0034027a61a11cc38588f715cd0066948801880430ce4169401980324aa400c810d0042009c262806e804f00842dc85c7005619f2010c01905d2035c010806708890086010838701ae1e6c00c82e90092172c2dc8715021a206404c802712f225ec3338407126a3d2419b894a804f006417480d700420e1c3cd8099126a008400c80490776039419b80270cce3f8479883c3131d009e00c80490b9616e438a83bb1316009c79940e592a62554242894e813316e400c810d1032008402485cb0e2a088c4c2898312de187c7a18337126a2532010c02101ca035c00c81130b8e16e433f82e90446009c003810d02d6109404c84c112f505ae00c85870e26003c23a88e681cb00841c0896881af0ff400c40218032043413180210b9616e438a85c70056256c33e89830226001c14d88f91e0100ae1b280188043112400c80490b9616e438a85c7004219f4033802b0226001c47c8f491b0a095478040678b72171c33e8019009204341df84c11f5a0db43fc402b92d225844ac848512c9008600c810d0b2a13143fc8687004200ac3cb896912c225b44ac90c70f4e1012015c021021a006426284490b9616e438a83bb0b8e3d847b7844f1efa1a0c08980668043489c00cc10d077e0084015801901ae25a44b0895b0e26129c4ac92cb0042035c4b489610e2600644ad85cb0b721c542e3867d0f463efc4b240d783f600ac00c80d706c6091c08686a90ff2124c0728871101e21141df92cb0ade08d43af854f0e8e115c0b5927a848f26145c388e4846b035c0158021021a1aa41df92cb0b9616e438a82350f3a05ae0b5898f094e25ea11ac3bb1ec211546c640d78056035c4cc8b8705de23aa06bc0210f4616e42e5871503f6035a111c223130905ae015856f0a661fe4249858b10e621a4438880f09d2301c0b584a7129e4b1c49e416b92964b1c49d401984e6171c2dc8cc70cfe00641df83a9015e124c0fd892d0b9616e438a85c10c7600843d18f79005615bc299858b10e23ed4407823512ca262c4bc82af05c205ac4a942358c3e256406bc2a31e0d00ae01089630056264c1518995055a172c2dc87150f463c1a015c27305da0d8c4c08995055a00842e585b90e2a171c4c9867d0f463efa010c0210056265415681130b9616e438a810d0b8e170406b82730cfe119425d8f7281af00840158995055a044c00385cb0b721c542e389810d0602746c2402b8226001c334866f132609cc4c040218226171c2dc80d70cfe00843cc802b11f208d2015c5c70b7219fc663402785562662010c11301ae009c00c85c70b7219fc2e5810d00560084123926f0d6e450496382b8846b172c2dc871503f63df206bc1130b9616e408680190b8e00ac2e783bd004e008411a8a350d321e4c34180d724de091a11ac10d077e4b2c13982350226001c2e385b90d06109c212c3bb131e10944c244279eca15bc25a858b10e2203c2138af1130e1c4c80e8b4701ce0ccc91944278226001c0fd91ee846b044c00385cb0b721c542e3897b080e09cc341896f013a08d2212c09d1af10ff60868263898a098a1e4c2491a210bb61768994875304341dd83bf23450db61408240848f044c00380190b724064123436b8092057a138d2e5000d09061208271000d0d9608683bb077e124217ec3850f3e013471242f586761bfa177c0190056173c054841681cb03942c74273821a12fc131c6a90ff1043e6ee885b1bd5015e13989a3000f299c02b800714aa16c44d68333079213e452c83410d2e295a003c0570b620ccc1e4810f14ce2964299834112fa295c00382d2830b0d4417e410f879226b45c38a66820f14cc412843880af16c40c2826300ae043c1e44057820e015c0c2873116da0f22131c10700ae061496386870e620f244de83d707a22a620c2ca67135a041c0a28057079201a40c28a5906ca10e4439886914aa22243918a6126c20ea45064185970e0f22083c9ad0792041c52b8a670872453452a4107820e295a087d23312fa039c2788a60820f0f24083805725860dfc50682a10a6e150c52c4107820e015c532817b021e29620bdc18906d5043e1e484250a6e0bd408792fa81bb0514131815e80af29a4177817b00ae29841e48a671f4629540c28a59062e0d5439b8a0d0a7603d406e41858792) (ReplayFast.packedGroup 6 0x27341a08ac902260ccc1cc8785161d00ce01080490b6227341a08ac90312044c012817b0f262adc1ab836f252639bc1828156804300cc0458add0066022c199802115be1d1c044864080430b0c045803315ba0084019808b00924b5c0a280690e3e094c7318ad680670d04010c2c303660084566806901c20094014879302f62aac391836f22b206841298ac68053044c1998032804303840d98113066600a42d8802102760604019c0d7053619a41d180330ce106060c4836f022600943c9817b05521a9c0d09293157616cc2da8b09060a3a5407f823920e2210c5ea84aa805306cc11881a3030203841b880290a66044c19987750dc508c60d98069027614cc0708113004a0ccc3a684390dc621bc33286690eea204c06b821d0f260c541a4823105520a9c21240e183660ccc07082c905b62c5c29982d312fa4e7216dc2c9036616c492e8020859303840d98333159a2b3c3a3897d265a1902070c1b30b62008418781b30b62008492e80e102762c5c2d18abc858716c40d141b381162afc56e853301160ccc04482d2815702ac1df40e186ae0d6c55e408b8b62068c22483870092022c0d9835106aa2aec0708b168367022c01584490ade0ccc0d98b090a560b0a0d9c449011600ac199856f058614c4575847301f70b2457b408b889215bc2d881a3070e0ccc0558acd0e9a022c584930d0e160b6c0d9876281171d3409d834d0ade14ac7c7831d0dc60b4c4378fd310264a944038313062a022c07d8b5520a22f42224c5b1170e068e0108049034611240558333139a274423b820701c2274a103c533040d068e22489c1009227341998021138a068c237930d08e61c2c4e382970a621cfc4e8446f804227142248049139a272c7c7887b105e3c8447889d08043112402489cd08de272c295834113861a7c010446f88de0d044e1446f80922734199874d261a27443858640889301244e683330056270c2b78449139211ec02489cd08de272c239874b138d11be0248f8f1399112622481a3809227344e4856d0666068c01589c308de11ee438880f23ea11de385930d0d3d11be02485531399068e2378341034511be4e289c900920b244e641a3938601244e689c90ada27442998b9d118e333c257858a806b00d40d144698dbe110405c8d5686ef17d40ea437598ba2fbc12a8c50868b0ddc1a286cb06e90ca62f786ee859718640fd423984720ca20abc23902ad075611c82ca83a708e40e9406f847201ba0bac23903a9001e0ba8006868f08e41a344658d6a001a00cc019000d0e7e1cf80068817102c003422f845e001a0a7c14f000d06c611c81b08227044c0034453847216f2228c23924d1113e11c85b6888f247400342ab8556001a222c23911b510c611c8ce284df08e4137442784724dc2212c2390939101e11c8918880b08e447d43fd84721d5a1efd307000d0efe45f8006877b2c9400343bb9f56001a1dcc23923750ebe339800687531f0400343a79536001a1d2c23926f90e6e11c90f2870308e4935436d914a001a1b4d267000d0d9611c8ff486c708e47f6435d8cea001a0d6c1ad000d0d6611c901884cb0994003422d845a001a115c22b000d0d0e33c8006867f08e4341427584ea001a19ac67b000d06be0d7800684d709ac00343298c0e0a32180cc07225a232a177c297066a123a176c47d0f4502a607980ef01510bae50e8a2100d2267a174cd1104ae347a172cb1106ba2ada0a6c33902760b9a00cc01902990b8600c83b8830f00640c341a180320682160c0190f910ac600c921481d7006407542ad8032238a155c01911350aa600c8c8281a700640694273803211ea119c019046509a600c8a4481ef006407b42678032206a131c0192289091e00c86aa84770064411423780323faa11ac01917ad08a600c8ffc844700647dd421b803210c2102c0190eb107ee00c85d0805b006401641d582c64df432e8442826304c457b41d38b761f0a0bbc019067d056e77c8ed904c235620abc019190616cc2da86a70c0e08dc00d81d482a708a400340ed87f618fa019c11300660e9c0768ce30cb20e7400386d90652074a076c0ed0226001c0a98033074e1b620a9c11300660e9c0bb410b868201245648b1106b60d644e68369156d03b608986590cfe17cc85982670066042c02487990b060d049b88fed011e42f4076883f0e82144c3bc885305d503b608983410216196433f85f326e242f42498033074e099c0ad80e70f5e0e7448180490f3242cc33085bd000e0aa4076821b042601ec13d80d702a6055c6af8d810d8a36220abc04902ad054e06b804902a609446fc81578d3e07ec99688c123822134994415381ae373434f81fb05364cb499483571cc903b69b8801b03aa07a40248a1b1442407450e4033822616dc076834102a6044c00380330766055c11d865901ae338c33f85f309ee0a6c76983dd14e22c22019c11302a616dc003839b047619647f6836f04ee338c33f875b03d2084c133815b01ce00cc41f8a1e82a7044c33085f50cfe195432b8113000e0814620856902a60ac46fd42058002314411f8bee83f701245848b0f05ca2b320e9c76d0519024e049815e82f338441308d1a82174db408980d72272042c1d38df501ae044c14d80068217044c003913905363c0a014c341022604fc0bc810b005105de13484872671)))) (q (q (q (ReplayFast.packedGroup 6 0x38da026c02b00420134981802115ae4e242a48e2c809b00ac026408b8056452455f834906e627545568ad5089621fc3548493096a02847e28ad0809b0a7c4e2404986e6111c1dd81c7039a0ef405b402b8b6200ac024808b009a274458b832506aa286440b858d160204ec1df8acd15ee154c43783e506e6054c521404d809a012404585b1170e274c23b8b990712081a026c5b10092022c02680a70a662e1c4e9847707cd029e4e88b17064a28841aa84c2809b01242c3808b070e1e742d8802b00420c0c41e8f11009a0dcc769838b1e2d01361458069178900ce19b8ac48057022c0158abd00660d542d889c0806700ac55d808b157a2e64024402b80560a5c04580490b6200cc58b89d30a6603ea015c08b009200ac026810701ba16c40538af90316274c2a992bb06a203fc122886e814f16c401581070092013406e81ed13a214cc05340dd809200841df8343025a13241cf8157081e119412080e7078240f43e290a3103e033c08880dd1395041e026802b0092022c25784a3020e2be457b8aef1f463ebc4e441078092022c1df8343075e2c04581840f158a148c57d404d8092013425784a315620efc559404d9576022c55e8049004222a45558b99028a054c1a4814902c100ae1c3808b0092161c010802b021a041c55e8abb15661c8429988a90f3a216455583af099e0134558410d809200842498a3d073e055c09684ef261a403a015c04901160efc015861b021a154c4398869020e2af455d87210a661cec0d49328820f01240458106821b2be457b8ab106a60bdc358402b8d5201242c3808b070e00ac249879d0de500ae04580490ade163c4378893020e2af455d92a7170e2e6455589c10692054c0154107820e04342d881a2820f2c5c08385b1170e11da0f6cfa3089615b457b41a98b62012401081a3102e04d4981410d862e0d5481a8f8b10de154c3a58ae11582163408641a39382271c1a9839483172af44e98b0306a2275206ec28104fe2cc2053c35323c1012604580491622037457e8b0f0b62273418f80a707263f041d78ac881bb16c40458049161e2c444e6831f07260efa024c08b0936012423a81f08117002c06e85b1139a2c3c18f818b15ce11cc42f8b0523822c8457e80a706022adc04582af22de18ca0c5c00b01ba16c418f8b0f139a14d40c58ac9066e04ec1a682c7156e0b3422c418b81ba002c4e68b0f028a1d543228afd0316192c55b40dd8b6203720d0c02102c103762c380dc81f70d4407f857709cd03760d08b870346037407d8b87159a2aec58080ff19ca0bbc7e983bf10de154c57b40fb870e2c0496b82710a4228d407d40dd970e00840d480dd03da008457b8f5504e20dec337849706763cac3748f2883db0d4455d41a9857a27520d1c1a1170e068c19b864b1599068e398838725ae06845c38021159a0dfc961834d0a6e383c14e82ea834327440d080210d4e0dec325859122f6270428a872b1f06041c75d8bc2834310e4438880f0ade270c23b8c888317127c0d440ad96460562003c0ad000d05668de826a82ab0b648c740678446057a026c4991e7a0e2c77b4049801e4aa2013c25d04e9003e007804903164672007c1590ed20e1c2c3872f0316489c37584c507d211d40138067009a0e1438c800f1c45019e0c5853f0606009420c8066804f062c1f480270e3201242c3800f0c6e3852007c69f001e05545664027831601241f48769070e009c1c2830710a9009e0c5853f0b0e068434f800f159a2f1401341a18e3201242bf85871c1638546fc8c0b1c7a0a2c16f800f1bae0cdc0f28a3082b3126c1f4804903162bc43e58af7078e07b41c4919a82af0d0c236412d868609d2061ccd919e61d7467740298052030c67a80c91b1d030e0618b6a8217042c0ac81a302ae31fa001c10b0006055c0d08c7e821704b408541e183c2097c12a88fe83c3097c6f5825b1b8106d60638ccc8367109c13241a59afa095c6ab408786b2021c19441a383421b7c0ac41a18dbe07820c2ce111a36096c6e44181846a1e3a0bdc4ed0e31055e06180bd18e104b606084688217110406581b481fb401c11240e198ca1b1463140ab8b020842015c6a9052100a66f88d1b01763642013c34d1f6500860108049161e00a456c802b01ae16c44e683330546009c55b80ab025a2c42055c02900920084587802b0f4616c44e68ad901ae40b456487d108b1022e3258ac8805700ac41388931fa600840248027156e16c4045831f0c96008402485b1139a00a456c8ac901564bcc319408b8042012458785b1139a00a456c8503162100ae0108049004e2adc587802915b2022c17d80e10b62273418f858d00560efc22c8ac915fa03f458840e1804201242d889cd00522b641aa84591621022e01080490b6227340148ad906660e441cb834d052e00ac56440278042012458785b1139a00a456c833306a20bdc1c8802100922c3c391802915b20bdc2d889cd01fe0ccc413882b1fa621a47c88547030a0c7c01391c080670a5c17a40298052008402485b1139a0d04564813b02261d34199803302162c44045839d161e430c17388cd043a203c0d28b05261a14ec1fe86948117012401080331622062404583b3009200840198b11021616c44e6834115922c3c18f90c311a616b41b38ab7148e028405390ad15f9022e01080490b62) (ReplayFast.packedGroup 6 0x9ae0108cd484c700846f542618042325a12fc0211aa1096e0108cc284af0084197425380420c9a127c021197d09360108f448313008477041138312044a049c0210126109a125c20106c9069601081a507a635aa0d2c2610349091677882551af909060108880847310fc4a0422590ba089211ac71705e108c60108e10807b008401e401f8042007a112c2370f190876010888683cb08d43ce41a980423b6c0d481e51b4d06a601081a91e8e07fe14081ba83c71fac3ef80348377008412041a980423b6c0d48f39019235ba0d4c0211db606a466b80c51add06a60108241004206ec74781a9004208720ddc0211ade3b6c05d82791b4d06a60108d6f1db606a405d8da68353008401381bb03fe40fc3fd8edb1e1e010c0f1868700b209f4795838d054a06a4106926283ff008476d86051e1e078c519924b1e5609f46d341bb8042009c0218edb07023cfc2ff8225041207fc7878e8f0462369c11c8f490376221481f8a33117508e60138043077108c6010802703861fbc43381bb07723d22112c7ab004d08760928e1283c700840f18da71db6079605d8d6e83c700840f28cd71db6078c1204207805618f20f2c02700423b6c12082791d1e079410340578042015a108c3091fed081e4928f3e83c700840f182791d1d041e01081071d5107e60108caa820f0084083824f04aa34ba0c7c51b031d07c6365817483db1b3c0ba4049804201220cbc209032d07860f08f771eea1b0477e40d580b22f3c06a41e196563c0c35e86cb1e09076e5568a1305f22b720e6ced7109e3b720c6c15d031a044a024c1670091071614080be8367082422841b184aa31e2048c257012106ae74f824b1dad06a676d8f3f0d8a3d1a0afce9f0492355a017c02f100a2022037c02100dd044e089802100de008408981a303c2057c8ce81430365068e0d18e131bea095468f41a38346098417441a39bd6096468a40278042009a0c7c51909be0b2a0c5c1450559061e11b878e8207040c49741758056035a0b3c1671b0e095c0b4c0211ae5059e12c825500423d2a0b2c02b0f450586377834501ad0576015847c820f041c6ab415b85c24ccc016401f803e019a0acc2e10919055e1bd935e829308dc3c3413186a60d444d5412d8ac2016c111407f804201fa01dc4db025a43ec01d903d0412012c2ae87d508ca17ec0a4403b825a40f40108157026204b426d90fb0076076c10c403b8aba00ea0abc131025a136c87d819909be055c1ae826300f608620abc5190a3600040ab8661038a186436d8374826304b409887d5022504c626d812d21f61464287820103fe10bc264813082af04b41b280010c6207120a6c1f9110504b62b081a10a32143c023812d085a21f431c85ef02930d64089813185da2fbc62880c517bd04b62b0811b021f00840af40018002043c5f5823d17cd043e124823f188904360868d4a805f351c0178d6c821b357411e8d70820f3b5c12d8e6681f73abc0c78ed681d300ac1be40dd83a21862037c06f021d034632c85a48163011c0b140a782c6057c0208222813b3324048c26118e1022e32c85f5067d00be11e8d58805700ac284802e80df01bc12a878080df0f246ec402f80de00ac0898021005e0e94919402f805e0226010815880df0224017802b0226008402b806f060a4e52044c02f0056044c010808907421712044c02b005e044c026c021053100be015802f060a044c010804d080a48ca043c02103c100be0158113009a1f5410e85b1004206242799233076a0eac0ba92930362039c07983a5005e09f413f8361011215c409980870ade01ec24981310a66162c4388fb5011623243b2408b8e72364c0ad80bb1a3902264e68b11161e0534564404d8056044c010818903c10126770826d1ac100ae0158021009a0124569849b15b202240a2879d0d4e192c2c8875506f61cac0b3832b1f060574067824c811300ac126802b157e0124569849b15b215bc010914915be2b7421c806910de3f4c87a8aad235a2252038c02123390126015804915ba02c4015847515b10126015824d0aa621cc42088690ada12bc015804900e2028495d8ad101222ab40458abf22922b7c6768add1426022441c408b80560244556804900e2028495d8ad10d52154c43d87c7095e111c4f9809d01150246015807101420124026855310e221144378fd30ada12bc22590f515be2afc1e882710a42122c048408b81a2284a038c0490aa621cc420886910de3f4c2b684af005601c455f9149148e2b7c55688952586158c56e8a132596022441c8ad080e300ac2a98871108a21bc25780a70122022c138837300e1029e0158049009a154c4378fd30b0e15440b480ff155a03a43ce408b80921aa42a98871108a21bc257802b00420244138815307762b7c7c58aad038e102a024c1650aa621c4422886f10963f4c015802115aa0f5c14a868702762afc23c8271009201c621b8ade809b00ac02692a915b1013601580250b6227140268adf1eaa359c55f8aad21ea0d5c7e989d510de2b542a9818715a50136015856f0b6227140109149157e05140268ad509460f5c0d5844b0d0e21c45568845009211e4569807102bd0136015804d096a12bc5688b5315a5013601585b1138a15bc3a3808b22922afc0a281ab10e221140538ad3009a4b2c219856301220392053c071097e)) (q (ReplayFast.packedGroup 6 0x1aec0bc82651be21284718801b041a0e920bcc1790cc238c21d2c6cd10a10e8e01586608743085c2ce439f98da32440648c9c872b0e540dd439d83ae006a171c2a102e90b6e16d825384a6039e073818d159101de03b807304db09b400f407d81ea068202dc05b0a4e01f417a40e781ce0b8c1688ac681cf039c0b182e382fe0b8a073c4e301ce1fa49968acc837b0a44293408b837a022a1ccc66702e90b8e566806913850ae61718705057104b62ad812c806700cc1b4416987fe05a20bbc2c302ed01f61fd807c872f0fec26a435987f60f6a1abc3fb07c10d3e1fd8642801710a4005434b87aa002a192c4bb00150c5e20d800a86030f3c00542f9883e002a17ac41300150bce208800a85b318c400542d78c5e002a167c41500150af6211800a853f1084005407580ea002a03cc07900150a5629c800a85230fc4005427587de002a139c3f30c3909b608d8228813b0274674426b8d760d9a12fc4cd00150306263800a817b030463a80bd1901030606080c719f5096e6d58d750172336a11ec23d1bed09662ad81a0847b328c0628d2082bf0b6416b40fb81f6057c12a823d1a89094664884a1018e3442119c04104ee017417c80df04650246048808a836343ec80784631ffd02767b384011eb1024604e8091036106ae0d582bc845b08b404440cd86020334376424f99a23b140628d62847f1504005422586a20f120a3c34b06ae0d62058c6c1028d019e0cc80b100cd087636080d683e70f1406b416783e60d1c9c18224822b157c2ac8567088902ce216800a8117022c18b808b0166059c0568115064a06a62498599069e03141364167815a06a40d1859902c902ce05680b30056068c0b3859902f906a618b808a82cf059c0c440b386fa022c05686e9062d022e056825b04ea02cc128823f03520a7c127808b0cc2045623186e70dd204520aac29b02e9048e264800a822b132417a800a81ab01440a38769049102ce12d825904e902b605680b3052a031c12f40b38196031414840ad84b609ac0648274815305d415082a306c1006e015801b02c606341b3830101ea1c641bf8e448133009c2f88392803704840128163026602a400d8133004a058c056808f016608ea00dc071003604cc187818d02c603bc07980f502460454056827d05020e5404c8065063208743c7815501aa08d210ec51b060e0b3c38c82491c8a08741bf41558f1e0bcc8db40d584f205540c885e501a9076e374834682f709f4044401b803604cc13e80ac803704cc0128163005602b4047801b047502b605680b10111006e163813300c6006c008802502c6269c1398975272e0bb40bd837f03b63c9a1cac27902650e1e28a92210b3a02bc374867c83bf180c0ef91e286bf1dfc1244227846e09220dec33b070d00161af88210fda402c0de85a9000a089a1c9c02726b202221c8c3ed00150e36015832487130d1c01e43278cd20c9a10bc53d001507961408088815f0d0c1a8403b89b615742b0803b015e043c2cc82168227044c0f24225822608920b2c11302c9040e0898102870f044c626438582261a8a0edc11303b50bb608982ec85fb044c17e4235822608d21c0c1130f190dfe0898c04860f044c183437b822623821bac11311bd0dce0898a3886e3044c569436f82262e121b4c11315a90d9e08987a286c3044c5094359822626821aac11315ad0d4e0898adc86a3044c3cd434782261e821a2c11313dd0d0608989c4867f044c1c2433382262b7a197c7d5004d0cb66d280bd1ded0ca626d803b201d0c9e19d81a8830710ac005417d82261e8c02680490cc207e203dc07b001505c613c808882bb10ec05ad11d001500362fa867c801705d42d889c7016a002c193800d06a212a4575400d955e003405ac0b515d900361938aeb001a2e1c005c00b15cd00360ae89c7030600320aec171138d003619386bb065205f426a82a3052a0574006432b854605d2194cae709462cdc571415d866e0c9a05acaeb02260c9c0ae80b4864f044c56840b595ce0c9c0ba811302fe105c3b486bb0f4202d435d8ae715c613542384327970e271a192c1130f4600f2006c00d0eaa2b02006c113001a3f8c86940dd87ee037218ec343004d0c5e0c480c502d10c56115808885cf044c56c424582a60b9a0d2c1a5048a06a2189c35516220d545c38b16862315940d0430f8ace043a182c0f301de001c1709333047509260158798839b0924752402180420732181c021144906ae01081aa834700840d14301804224da086c021021900be010802e81f7008407d40018042000217dc0210ecd0b4601082d080cf008403342f98042407a0abc02102ad029e01080a6830b00840c2412180420482061c021018502c601080b085eb0084315425d804209720bbc02102ed05e60108178837300840dc42f180421f12177c021068d0066010801885d300841cf42e78042102a117c021045d053e010814e8583008416040ad804202b216fc0210621090e010824285b700841f542d38042110a119c02104650b3601083bc8597008498542c980420e9a163c02110a90b0e0108846857b008494e42ad80420da2133c02104cd08a601082288553008479d42a780423d0214fc02119590a760108bfe82c700840b1429980420cb214bc0211e6d0a560108ed6852300846b54275804231ca136c0211a29) (ReplayFast.packedGroup 6 0x4405b40f1809e4252037c70500dd013e014804f009608b40a7804b01120674097814b008a48a41ab905502c2063c14f82f5068603c42bf859b07420354096852702220682078c161008a052c07880d5068e04b42c1877b08c101ce09980b0809f053c022804b062a04bc0a5818d01ea019c012801d00fa08a4027812d00e601541af82e9069e03c20a7c04b011204bc13e80028053012c097805d005204c613b808880bb01140448279000500a6098819b025e012c0448279005208a402e80028053012c18a819b0052072411d40298096022413c812f0036046c0144147815e03c2098c349212a053c0e781cb141e051c09880e6829f0d240cd812f0296012c116814d01ca071c8db8153011103961a48235043603920a6c2370301052e2f985ed02c104c61388131070904ce19b8360825f012c11780270be6044e015839281732fbc5ef80b917e904260258026816302c401086cf0d8e0a9a078c7a503e503ae2588178803b0074078822880f705cc84a404b805617ec0258067065201ec87d805501ea4c340cc82590452052c01a407b831a17ec0258067207a0ca40cc807700f60d5c07a930d04b208a41b3814b0f5a02fa03dc301033240f403b807b01ae17ec0258067021208a40828291025e0bb410580bf036203ac0dd4109833240f403b811d0602035c17680bf013a118c18b81bb04f2086204ec7190ea6027404082a306fd01ee2fd804b207a0b441ab807b0009040620484fb081903ae14081e081ab08dc1a84087810e0b7a066c8ef1aed021e0438252818317cc2d240bd8332074c02b40b180420a5c36282a8812b02548fc81ba813b363467980c71edd008e0118182811f01bc0734087810e10d2046c0c519e1020e0cf819d0586039c16f8083010f0c341858eaa8107067c0ce82c301ce10d416f4081836a3582037c41d0616093a033c23f0a760d5a032c27505b202ca027c079009d014613880e6809f01d4016403b82a6039a01ac105037900c62fd8356805302f412d4023896e027200cc33b06d1003e199868d06d10026184808a800b00a400d800500120064011823d006200d40d181af035a003c01d825f0936015414286eb076100ee01a839d000a002400c8023047a00c40078df51ba21aec06a83b0801f0e7400d81a3035a1aec0628d1f1a1a014404180b1019a003c06a4035806202040144031809e006c0028029076206a406b8065004608f400c8009092604cc01280350376068c1c1808f035e06b4105803b17fa374468892ef03261814018864900ce3e946f784550bbe01bc431875d0dee4c5c6fc406f892632a417f827d1dea334c163837e80cf15fc22e80c11952183430580eb013d00ee06286c11a3d00d606b801b0bea198403781ad00760314151803503e2019c9a982ff19520302033cd23252e0dfa01dc06f073a00ea032c02900ca008c03380870376145409983b1068e09f41c04087803600a401180670012068c0d7853f07620064375813303761dcc01281130a2a07d412440678052019c040c6e90761019e014804f00cb164c1d8404f86ce0ec201dcdd91ba20c8c68840238032002400d80290266009402785f50dba07540d6826507620a2418c803b00ca008c10b836680470a2436e81d50ca6120c01182ad010e418435c86110165019636e85f508c648b2011c2db01ce008c14e830d17f5008e241806500ce008c084406783221b7415d802d0e0e023422f922c80cb064400e806500c20ad40af933c807704cc36e85f503aa06b4329848301020e5c2bf859300ce00ec1c387ac810f1de43be817706360a62027c1ff026500660998287076204cc00d800904020014014823d072a09e42fa86e900de035c0d6803504c637640998063004a0a0c0e581c7063200640804035818a1b1468e40098266022413c813301120e74140823d001237446e08087000a169c1ce8034801304cc044839d050208f40438005018a342c68681e324ad00161ce801b000a02240048c8d02660a0411e8605192231b413082551916310c3ee903f0382013c0bd40098266006c0b88005992209846368255026606b40c28265191e02140028c9f029e323414381fd047a0b54362924f20460532002cc6d1922098412a818504ca323c0428195035a00a41ce820b04020b54646838f000a08f43028651249e1fd43f681c12016002415f8c9303e2326c10786f70e023f9c2f18ca4841f098415b8309113907c62318fa4800b1b9c09984830512194c83083190ed20c341628004830b329c65081bb192200a4099818505021bac10e823c830b328464881f1193d053e64f8c9104c231b412a8029073a09946478ca7010a180c12a8133004a1ba406b86c5047a120c1448319061a039c435821f0fea0afc3f6814f247a013c0168109821202da0bdc133011e009411d8162805300a41cf80cb04a105e625c8af282ab00a46fd80c91a4900a601481790111040618680e6805337c40aa801b073a05e46f082310202346c01484a1010a0a24143820d0412386c6ea8e2f1c0a0c341628856820338cc6f88155003605e46f082311a361284042820d0412493c7178e05200e0e3c3fd810082f305ec0bc817482f706146e48d1b04620e746f88029094205ec00d81e504f2386c6218e331baa0e2c3ee87df0c0a40fc3fe8a33054a3814362820e82f3))) (q (q (ReplayFast.packedGroup 6 0x1aec1c9400d8d760032057c6bb01a102b60ab80e681571aec1bb40a18d760bb204ec6bb06f9025e35d81d4812706e4073408f8d76114a045c6bb089d021e35d843081071aec137407f8d7640ca03ec6bb0cc101e635d840680ef1aec1ec407587be039a038c6bb0fc101ae1d480e680cb09a407340638586039a026c6bb26a5011681680e680870c241b1403d8d761ae201ac29901cd00ce12b80e680630514073402b8d760d4200fc6bb068d004e1bc80e680232eb41264007831a001a007c33706a5001e0128007003600c42d8823f024604bc008800f021e0b4c00f80710ac2156c19a835d052200d405980d324420bf2008c007003616c419281230022004c05b8367017d003e003801b047e00c4097800f052204140598043007a00ac235855d0aae10f429391af006607ec38281bb017e054c13e808e806717bc013402b801e001c091823f00360414018812f052202cc021803d0b62035c192803302a20474026802b0089013626f80b917be3164155806305b2308c0f382ea808b00c41ae83350a4e117c8d780d32442049a019c35d066a0ea403f825901ce149c02a803301a6488406782e502de2c42021c00702460d9a007c00702460bb4018812f045208ec897835d066a10fc1118007003608fc007824500ca09a4015cbf117c20314629400f806208a411d8223000e006c0158007064a00c42d88123003600f40738055019e04ec097912f066a199421f8111023a08fc27980d7092602fc05082cd00ca0aac26f804306920a0c0b682190fa61f5c30d82cf101e228c58787830da2003c1578b0480870ac499b841c8057039c11d8111017e08ac1438289008a021a00dc07500f200941364007804a001c0158077003500ae018812f00560e5c21d846b004a001c00f8011021e05041ae83350086076c17080be80870c3c1cb82ed0d6e0522003c031025e00ac1cb843b08d600941ae8335008608dc026811f022200942c0800707ea149c26f82470609001e0128007047501360158397004a010c35b8031025e10ec2358335004a0d7411b82cb05da1e1a021c02b00620e5c02184830712028421d83050b6206841d4813501ce0154026834d06b60cca026c0e702da3f4c437874b066e0b9a021c031025e00ac1cb843b08d6076c2d8833501ae010c04180bf00ee033413980e501da188c4364043806204bc0158397087611ac0ed835d066a160402183a9028a013408f811b01e603bc0888097004a02e4016826907ea038c0354043806204bc0158397087611ac0ed85b1066a039c19f8103000e09cc01282ab09be1cb403e81a10282022c198815b017e09040498077024a010c13b80ed03d204ca049c0bf011201dc1e6408b8b0211fc08b80be80fb0c1408f80aa809b0c845f78bf501763142018c02b013a013401380930342011c0458397087611ac03e8030813b022c091817c8127013401380930375022e02680270376022c049c5650286051406c839a811701340878599009101360158025009a02742cc836b00e2022c0a18093014e0bbc1bb8c1e813b00ac0be404d83f217d40264095886203040c14073839a0432037c1070cc203ea033c55d08cd0186084846c80bb11b41b2825c80b70cbc236405586120a2c1a0404d81a20132027c35d0565011608e80ef267a331200ec12f0096007400b804f008a01740f5404f8096007400b804f045a01540e78061025e052c033805a80c3075c1838c1680b704bc00b814b003a075c02785bf009608b402a81cf00b618540e886170b86149c044836d01b608a202dc04b09c20db404440558b86075c097814b0096306c0f581e9031e01542e1814b031a089c014405582321dcc02d404f825e005c00e81d70296012c116804f183607ac0f4805500ce046402d8025031d01560a5830705ba1cb41f181fa809f012c09780170056035c0a5822d033604c40a68224802f00740eb812f0296081c00b812f0296018402a8e3b031a00740eb804b0b86013a030c01d03ae012c030831d069d0186025801d03ae04bc0a58061063a18f2030c2bd004a012c0c6801d03ae04bc0a5804f8c1e0b5c0ec814f02cd005e0c6801d03ae04bc0a5804b002e011402e8027029e0764372816680531bcc0f9401d8052013c146812f003a0f8c025822d029608ac030806f046e05340c380dd01ee0b2a030c04f025e00740a583e3009608b403082cb030e01be089812f028e0582030c029009e04bc00e816100c20eec0739315068601cc06b40618096084c0908214803b03c4014804f051a08ac1dd829307c604bc0a5804b045a057c09682f300de136c0b8830106960074016815900c2025404e851f0c16034c0b9820502a213d204ec4db0f5a156c03e406f825e0af405682f30296057c025802701ce05dc98a83430e3a02dc030806f0fe61e3c0258027262a0d0c06b812f015e0272037c23701a6486406a806e82ef04bc056814b02be012c013825900fe0c4424480b700221eb482a823701a64864057806e825b012c01380f10052013c146822b052604bc0a5817706b204b41a1860d195105de097814b0052013c149828d045603c40af804b004e0f8c11680f504b213d40d0856502e6088c05b8495091218340fd802b268505ce26d80610f5a46bc11b80d3101905c613380590009057e28982f90a7604b61ac83570e3a) (ReplayFast.packedGroup 6 0x6fc2a88139026e029439386f90056115c4d4845a801b000c0008165008a0c4c2a98875114621c4422886f112600842ba83990656007400c85ff162e205c1f2906d005606fc2a88139026e029437c85d708ae116c1db803912521ec2001cb87000316c42ba8021001a14a4438880f0002015401740018aea0084006852910ea228c439886910e2203c43788930a6600040b2800f002211dc0168c07000500462ba837506f601441a2804f00b617f2007c39900be00ec8f787391e4900364e88353009a00260099094800b003c017400393a601144e0400180c2000402f8048800300140138005011200d4008800d003e0004014800303da39fc03782811b61000e0018f668003002401a8011001a007c1958001002a0014044800d003e00940198d331b1600dc1408d008067002401a80050022003400f802500020b8c1958089007a01942e98039017600fc0958d9d015206dc10187e50fce008c1aa8d9f0b5e219c1e18032807f002401a801100020014006801f06560224140837f1efd00f67ae8d7b004a02ec7af82811b5d00ce3018052803f04946fd400d806a00440028009001a3bf47838eed199a152c73685d7007e07dc91d87e50fce16bc4338053011217fc0e28f04802b0dfc7bc40118be604bc0198028801b02240068025017e0a040204005806a002400280111dfa17d40cb800d9b0603146754005801200d4025801f0bea0e8c0068033032e191c0148063007a015c0c48f071ac231447538eed010a000400280431b720f7400a835510660cdc07e4057804a01060468d8a807b152c0128402803f05a400f8121018a030a000ccd3252e000414a4035801200d400f8027041602a201ac0410cb200d401e404382a2010a01ac20b0111002600485eb05fe081c10580668013063403a816300060b2c188825902ca00d438c874100620504108812509e60e34004804b025e01cc02b827f00d501d607a871880e73d4c1858f0c80e30b4438c406380c6314a029c3cb0e2618b201bc05f025e01bc038803704f63a2a01bc03700be014a038c05f025e3584037c05f05c602ec6bd81a70fba40fc0e1827b1a75014e02981de80db063400d406b83de05d2000c001019e05d2033c17500020262032c175000202ca006c17500020032031c0e102e90186050817480bf0004074405d80020c7a02dc3ad02e901660008220809f03e40ba404d8b5605d2023c33d02e9010e0ba800100fd0106000807702e900f60ba800100e100ee2cf8174806b05d4000804c806705d40009244805f47540ba402da27e05d2015c68902e900963628174804700041b84021895a05d200ec6d302e9006e0008af280331b5c0ba401780022bda005c0011391000e0018007000205d42588370800f00040ba809d064d000e0ba8001000612e42588007001605fc0c689f906de2ccc07f82a3176a0bdc978805080170634003800102ea124c25b816b0d6e028c2b180b4800f05d400080eb02ea12dc24982170056166a001c1750002124c25c84b709620e845794001831a05940ba800b000e0004025801d03ca000c43b801b002e04a2000c16502ea000400380230606119c08d82f0801705d414d8001000e0094037800b011200bc05586c300e602c2005c007004a01bc25c84b7094a023c010800100fa02bc32c85f3012a020c85e8835060610ec02180cd008200640f4821300be002c5254025800e016a010c29b0002001c019806f0042022401780ab0bea1b0c6ae81b3018e332a010c007006601bc25b86590242025200cc02505360004003802d01be0064049803d004100ce003805d034a009c0dd820900e9007e78381890eba3c0a000c18d003e00040ba8007004a00cc01a875300b2029c08d82c0806b0a8c15084b901960324363837318f6362c10681e48067001c77b84b70036020200fc001000e21dc1968017800e026a000c00102ea00d42f48017008e021c04b800701120a3c125913a800305d400f8035002e011c0008032803f15fc2c1801e806700d40ba85e9002e030404b8033000e01e411c813f0076057425b806e807702dc02c8008802f00d42f48175000e013c01280d1002e022402581dd217a019c41a84670606043c5af855700c2046c085807b013d005e03180070076119c00b82810005018e003803b08ce0f0401a866502ea186c03682bd096e040442088a10da21a1c00e403b82ea00d42f48025000e013c068855d0aae10fc21d82f10622046c01d40618b2e09aa01dc007000601ec1358597013d00d60038060806705d4019860900d600d425b80070076160421d86af0722469c03180310592019201dc06b007600cc0568609000e013c01e4033807601ac003801d08da00cc044403b807601ae01a806b008e12dc003846d060248a403ac29b000e009c048810b018e0a046ad86bf1ab901ae05e81bb0bd2022c047800105f602e201ac007006a0a6c6258c4900d6090c0d581990bde022c04780b880d700d400381a5008f17a4057403581a60354019c07500d600c4003819904ca012c023846700ce20d485e8557006a00cc49280df021600b415c811f0f59035601d808881a7001c236804b0076015a005c2170015025635d809480df1aec03740d18d760352067c6bb027902f635d80bc819b08cc07340998d760262060c6bb022902e60c580e68167)) (q (ReplayFast.packedGroup 2 0x42a98871101e0012000c003000200840b285750a5214cc437804706720fe42ba8155181e04bc8998e2d089a3492001c001000600c41fc810e80070d4c003855310de224c001800d255a014458b400d801a000c000855310e221144378893000e00842ba8399128a25240288313167e205c1f2906d0af2) (q (ReplayFast.packedGroup 1 0x14004800a80070634001801b00d2005a002c18d00460cdc1c6400380da161c0b28023000e055409784f300e201647224001800216c402e40018006) (ReplayFast.packedGroup 0 0xc680010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29450 : (runProg 6 (evenMask 217) (s29450,get4 s29450 0) p29450).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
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
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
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
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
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
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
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
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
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
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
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
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h62 h64 h70 h76 h78 h87 h88 h90 h110 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29450 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3553,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1019,Z5299,Z1019,Z1019⟩,⟨Z1853,(R Z6262 u16 16),Z1853,Z1853⟩,⟨(R u49 Z2578 49),(R Z7353 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3773,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1190 87),Z5463,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2029,Z6740,Z2029,Z2029⟩,⟨(R Z2784 u126 126),Z7479,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R Z4422 u26 26) u90 90),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u76 Z1445 76),(R (R (R Z5635 u26 26) u90 90) u124 124),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u43 Z2216 43),(R (R Z6900 u64 64) u70 70),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2928 113),(R Z7683 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 Z806 78),Z4632,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1617,Z5760,Z1617,Z1617⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7029 u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3246⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3609,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1064 u23 23),(R (R (R Z5349 u26 26) u90 90) u124 124),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1878,Z6384,Z1878,Z1878⟩,⟨Z2646,(R Z7374 u16 16),Z2646,Z2646⟩⟩,⟨⟨Z300,Z3828,Z300,Z300⟩,⟨(R u8 Z1220 8),Z5498,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2057,(R Z6775 u16 16),Z2057,Z2057⟩,⟨Z2819,(R Z7573 u88 88),Z2819,Z2819⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4451 u26 26) u90 90),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1506,Z5662,Z1506,Z1506⟩,⟨(R u107 Z2238 107),(R (R Z6929 u16 16) u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3005 43),Z7761,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z883,Z5198,Z883,Z883⟩,⟨Z1661,(R Z5787 u124 124),Z1661,Z1661⟩,⟨(R Z2485 u110 110),(R Z7112 u88 88),(R Z2485 u110 110),(R Z2485 u110 110)⟩,(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3654,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1099,Z5384,Z1099,Z1099⟩,⟨(R u109 Z1930 109),(R Z6448 u64 64),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2678 u124 124),(R Z7393 u16 16),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u8 Z360 8),Z3875,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1361,(R (R Z5599 u26 26) u90 90),Z1361,Z1361⟩,⟨Z2080,Z6812,Z2080,Z2080⟩,⟨Z2844,(R Z7639 u88 88),Z2844,Z2844⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4498,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u78 Z1548 78),Z5708,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z6963 u70 70),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R Z3077 u64 64),Z7788,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z959 u23 23),(R (R Z5235 u26 26) u90 90),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1731,Z5849,Z1731,Z1731⟩,⟨(R u113 Z2513 113),(R (R Z7295 u16 16) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3716,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1115,(R (R Z5437 u26 26) u90 90),Z1115,Z1115⟩,⟨Z1975,(R Z6600 u64 64),Z1975,Z1975⟩,⟨(R u113 Z2726 113),(R Z7424 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4215,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1395,(R (R Z5617 u26 26) u90 90),Z1395,Z1395⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6869,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2872,(R (R Z7659 u64 64) u88 88),Z2872,Z2872⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),Z4568,(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,⟨(R u87 Z1600 87),(R Z5735 u124 124),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2324 109),(R (R (R Z6981 u64 64) u70 70) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R u62 Z3180 62) u64 64),(R Z7832 u64 64),(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩,⟨⟨Z994,(R Z5265 u124 124),Z994,Z994⟩,⟨Z1781,(R Z6028 u64 64),Z1781,Z1781⟩,⟨(R u49 Z2529 49),(R Z7326 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3572,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1029,Z5309,Z1029,Z1029⟩,⟨Z1860,(R Z6285 u16 16),Z1860,Z1860⟩,⟨(R u113 Z2602 113),(R Z7358 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3795,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1194 87),Z5477,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2043,Z6758,Z2043,Z2043⟩,⟨Z2789,(R Z7507 u88 88),Z2789,Z2789⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4430 u26 26) u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1466,(R (R (R Z5640 u26 26) u90 90) u124 124),Z1466,Z1466⟩,⟨(R u43 Z2223 43),(R Z6913 u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2942,(R Z7704 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u78 (R u76 Z815 76) 78),Z4676,(R u78 (R u76 Z815 76) 78),(R u78 (R u76 Z815 76) 78)⟩,⟨Z1626,(R Z5765 u124 124),Z1626,Z1626⟩,⟨(R Z2456 u64 64),(R Z7034 u70 70),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3615,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1070 87),Z5358,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1884,Z6406,Z1884,Z1884⟩,⟨Z2650,(R Z7379 u16 16),Z2650,Z2650⟩⟩,⟨⟨(R u87 Z340 87),Z3854,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R Z1275 u26 26),(R Z5507 u124 124),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2061,Z6779,Z2061,Z2061⟩,⟨(R u87 Z2823 87),Z7584,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u76 Z612 76),(R (R (R Z4457 u26 26) u90 90) u124 124),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1514,Z5666,Z1514,Z1514⟩,⟨Z2242,(R (R Z6934 u70 70) u88 88),Z2242,Z2242⟩,⟨(R u43 Z3018 43),Z7770,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z907 u26 26),(R Z5205 u124 124),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1670,Z5802,Z1670,Z1670⟩,⟨(R u49 Z2495 49),(R Z7144 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3677,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1103,(R Z5394 u124 124),Z1103,Z1103⟩,⟨Z1943,(R Z6470 u88 88),Z1943,Z1943⟩,⟨(R u49 Z2682 49),Z7401,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z369 8),Z3880,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1371,(R (R Z5603 u26 26) u90 90),Z1371,Z1371⟩,⟨Z2087,(R Z6825 u88 88),Z2087,Z2087⟩,⟨Z2852,(R Z7644 u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u109 Z659 109),(R Z4503 u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1572,Z5712,Z1572,Z1572⟩,⟨(R u45 Z2306 45),(R Z6967 u70 70),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u62 (R u45 Z3111 45) 62),Z7792,(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨(R u87 Z968 87),(R (R Z5239 u26 26) u90 90),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1754,(R Z5863 u124 124),Z1754,Z1754⟩,⟨(R u113 Z2517 113),(R Z7301 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3733,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1139,(R (R Z5442 u26 26) u90 90),Z1139,Z1139⟩,⟨(R (R Z1993 u70 70) u110 110),(R Z6712 u64 64),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨(R u62 Z2749 62),(R Z7429 u88 88),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R (R (R Z480 u12 12) u14 14) u26 26),Z4236,(R (R (R Z480 u12 12) u14 14) u26 26),(R (R (R Z480 u12 12) u14 14) u26 26)⟩,⟨Z1407,(R (R Z5621 u26 26) u90 90),Z1407,Z1407⟩,⟨Z2177,(R Z6873 u64 64),Z2177,Z2177⟩,⟨Z2880,(R (R Z7666 u64 64) u88 88),Z2880,Z2880⟩⟩,⟨⟨(R Z746 u16 16),(R Z4580 u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1604,(R Z5740 u124 124),Z1604,Z1604⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6997 u70 70),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3211,Z7837,Z3211,Z3211⟩⟩,⟨⟨Z998,Z5271,Z998,Z998⟩,⟨(R u43 Z1792 43),(R (R Z6056 u70 70) u88 88),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2549 113),(R (R Z7333 u16 16) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3582,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1036 u88 88),(R (R Z5341 u26 26) u90 90),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1866,Z6296,Z1866,Z1866⟩,⟨(R u113 Z2613 113),(R Z7364 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3816,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u87 Z1198 87) u88 88),Z5483,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2048,(R (R Z6767 u16 16) u88 88),Z2048,Z2048⟩,⟨(R Z2810 u23 23),(R Z7538 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4438 u26 26) u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1477,(R (R Z5646 u26 26) u90 90),Z1477,Z1477⟩,⟨(R u107 Z2227 107),(R (R (R Z6920 u16 16) u70 70) u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u62 Z2957 62),(R Z7740 u64 64),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4692,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5771 u124 124),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7062 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3298⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1077,(R Z5370 u124 124),Z1077,Z1077⟩,⟨Z1889,Z6418,Z1889,Z1889⟩,⟨Z2664,(R Z7384 u16 16),Z2664,Z2664⟩⟩,⟨⟨Z344,Z3861,Z344,Z344⟩,⟨Z1293,(R (R Z5590 u26 26) u90 90),Z1293,Z1293⟩,⟨(R u8 Z2065 8),Z6788,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2830,Z7600,Z2830,Z2830⟩⟩,⟨⟨(R u76 Z616 76),(R (R Z4466 u26 26) u90 90),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1518,(R Z5677 u124 124),Z1518,Z1518⟩,⟨(R u43 Z2247 43),(R Z6942 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3044 107),Z7778,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z930 u90 90),Z5211,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R Z1675 u88 88),Z5818,(R Z1675 u88 88),(R Z1675 u88 88)⟩,⟨(R u49 Z2505 49),(R Z7162 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3684,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1107,Z5404,Z1107,Z1107⟩,⟨Z1956,(R (R Z6490 u64 64) u88 88),Z1956,Z1956⟩,⟨(R u49 Z2694 49),Z7412,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3884,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1385,(R (R Z5608 u26 26) u90 90),Z1385,Z1385⟩,⟨(R Z2098 u72 72),(R Z6838 u64 64),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R Z2861 u64 64),(R Z7650 u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u78 Z698 78),Z4534,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1578,Z5718,Z1578,Z1578⟩,⟨(R u45 Z2310 45),(R (R Z6973 u70 70) u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3143 109),Z7799,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u87 Z981 87),(R (R (R Z5244 u26 26) u90 90) u124 124),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1769,Z5976,Z1769,Z1769⟩,⟨(R u113 Z2521 113),(R (R Z7308 u16 16) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3759,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R (R Z1145 u70 70) u88 88),Z5449,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2006,(R (R Z6719 u70 70) u88 88),Z2006,Z2006⟩,⟨Z2757,Z7448,Z2757,Z2757⟩⟩,⟨⟨(R u78 Z492 78),Z4296,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1411,(R (R Z5626 u26 26) u90 90),Z1411,Z1411⟩,⟨(R Z2202 u110 110),(R Z6882 u64 64),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R Z2890 u88 88),(R Z7674 u88 88),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z750,Z4600,Z750,Z750⟩,⟨Z1608,Z5746,Z1608,Z1608⟩,⟨(R u45 Z2334 45),(R Z7006 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3235 u64 64),Z7843,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1002,Z5278,Z1002,Z1002⟩,⟨(R u107 Z1819 107),(R (R Z6100 u64 64) u70 70),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2553 113),(R (R Z7337 u16 16) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3598,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1040 u88 88),(R (R Z5345 u26 26) u90 90),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1873,Z6330,Z1873,Z1873⟩,⟨Z2626,(R Z7370 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R u8 Z251 8),Z3821,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1216,(R Z5491 u124 124),Z1216,Z1216⟩,⟨(R u8 Z2053 8),(R Z6771 u16 16),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2815,(R Z7569 u88 88),Z2815,Z2815⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4446 u26 26) u90 90),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1494,Z5653,Z1494,Z1494⟩,⟨(R u107 Z2232 107),(R (R Z6925 u16 16) u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7749,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4712 u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1652,Z5778,Z1652,Z1652⟩,⟨Z2481,(R Z7070 u88 88),Z2481,Z2481⟩,(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1095,Z5377,Z1095,Z1095⟩,⟨(R u45 Z1899 45),Z6434,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2673,(R Z7388 u16 16),Z2673,Z2673⟩⟩,⟨⟨(R u8 Z354 8),Z3866,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R Z1304 u90 90),(R (R Z5594 u26 26) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u8 Z2069 8),Z6801,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2834,(R Z7611 u64 64),Z2834,Z2834⟩⟩,⟨⟨(R u45 Z633 45),Z4475,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u62 Z1528 62),(R Z5699 u124 124),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u107 Z2270 107),(R Z6955 u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3067,Z7783,Z3067,Z3067⟩⟩,⟨⟨(R Z934 u90 90),Z5216,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5832 u124 124),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2509 113),(R (R Z7237 u64 64) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3708,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1111,(R (R Z5433 u26 26) u90 90),Z1111,Z1111⟩,⟨Z1965,(R Z6566 u64 64),Z1965,Z1965⟩,⟨(R u113 Z2714 113),Z7417,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z4204 u26 26) u90 90),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1390,(R (R Z5612 u26 26) u90 90),Z1390,Z1390⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6855 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2867,(R Z7655 u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u78 (R Z718 u70 70) 78),Z4556,(R u78 (R Z718 u70 70) 78),(R u78 (R Z718 u70 70) 78)⟩,⟨Z1585,Z5724,Z1585,Z1585⟩,⟨(R u109 Z2320 109),(R (R Z6977 u70 70) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3151 109),(R Z7822 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z990,Z5257,Z990,Z990⟩,⟨Z1775,Z6006,Z1775,Z1775⟩,⟨(R u49 Z2525 49),(R (R Z7320 u16 16) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3763,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u87 Z1186 87),Z5456,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2021,(R Z6727 u70 70),Z2021,Z2021⟩,⟨Z2776,(R Z7460 u64 64),Z2776,Z2776⟩⟩,⟨⟨Z512,Z4340,Z512,Z512⟩,⟨Z1422,(R (R Z5631 u26 26) u90 90),Z1422,Z1422⟩,⟨(R u43 Z2210 43),(R (R Z6889 u70 70) u88 88),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u49 Z2895 49),(R Z7678 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z774,Z4608,Z774,Z774⟩,⟨(R u87 Z1612 87),Z5754,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7018 u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3239,(R Z7848 u64 64),Z3239,Z3239⟩⟩,⟨⟨Z1007,Z5287,Z1007,Z1007⟩,⟨Z1833,(R Z6242 u16 16),Z1833,Z1833⟩,⟨(R u113 Z2557 113),(R (R Z7341 u16 16) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3555,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1023,(R Z5300 u124 124),Z1023,Z1023⟩,⟨Z1857,(R Z6266 u16 16),Z1857,Z1857⟩,⟨(R u49 Z2579 49),(R Z7354 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3774,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u87 Z1191 87),Z5473,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2032,Z6742,Z2032,Z2032⟩,⟨(R Z2785 u126 126),Z7484,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R (R Z4424 u26 26) u90 90),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u76 Z1447 76),(R (R Z5637 u26 26) u90 90),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u43 Z2218 43),(R (R Z6901 u16 16) u70 70),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u113 Z2930 113),(R (R Z7684 u64 64) u88 88),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u78 Z807 78),Z4636,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u87 Z1618 87),Z5762,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7030 u64 64) u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3250⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3610,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1065 u23 23),(R (R Z5351 u26 26) u90 90),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1879,(R Z6398 u64 64),Z1879,Z1879⟩,⟨Z2647,(R Z7375 u16 16),Z2647,Z2647⟩⟩,⟨⟨(R u8 Z302 8),Z3829,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u8 Z1221 8),Z5499,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u8 Z2058 8),(R Z6776 u16 16),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u87 Z2820 87),(R Z7574 u88 88),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u76 Z607 76),(R (R Z4452 u26 26) u90 90),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1507,Z5663,Z1507,Z1507⟩,⟨(R u107 Z2239 107),(R (R Z6930 u16 16) u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3009 43),Z7764,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z904 u26 26),Z5199,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1663,(R Z5793 u124 124),Z1663,Z1663⟩,⟨(R u49 Z2490 49),(R Z7114 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3656,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1100,Z5385,Z1100,Z1100⟩,⟨(R u109 Z1931 109),(R Z6456 u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2679 u124 124),(R (R Z7394 u16 16) u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u8 Z363 8),Z3876,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1362,(R (R Z5600 u26 26) u90 90),Z1362,Z1362⟩,⟨Z2081,(R Z6820 u88 88),Z2081,Z2081⟩,⟨Z2846,(R Z7641 u88 88),Z2846,Z2846⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4500,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u78 Z1553 78),Z5709,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2299 45),(R Z6964 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3078 u64 64),Z7789,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z960,(R (R Z5236 u26 26) u90 90),Z960,Z960⟩,⟨Z1742,(R Z5851 u124 124),Z1742,Z1742⟩,⟨(R u113 Z2514 113),(R Z7297 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3718,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1126,(R (R Z5438 u26 26) u90 90),Z1126,Z1126⟩,⟨Z1981,(R Z6688 u64 64),Z1981,Z1981⟩,⟨Z2731,(R Z7425 u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z449 65),Z4220,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1399,(R (R Z5618 u26 26) u90 90),Z1399,Z1399⟩,⟨Z2155,Z6870,Z2155,Z2155⟩,⟨Z2874,(R Z7662 u88 88),Z2874,Z2874⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u110 110),Z4572,(R (R u78 (R Z723 u70 70) 78) u110 110),(R (R u78 (R Z723 u70 70) 78) u110 110)⟩,⟨Z1601,Z5737,Z1601,Z1601⟩,⟨(R u109 Z2325 109),(R (R Z6991 u64 64) u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u62 Z3181 62) u64 64),Z7833,(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩,⟨⟨Z995,Z5267,Z995,Z995⟩,⟨Z1782,(R Z6050 u70 70),Z1782,Z1782⟩,⟨(R u49 Z2530 49),(R Z7328 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3575,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1030,(R Z5311 u124 124),Z1030,Z1030⟩,⟨Z1862,(R Z6286 u16 16),Z1862,Z1862⟩,⟨(R u113 Z2603 113),(R Z7360 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3800,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5478 u124 124),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2044,(R Z6764 u16 16),Z2044,Z2044⟩,⟨Z2792,(R (R Z7511 u64 64) u88 88),Z2792,Z2792⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4432 u26 26) u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1467,(R (R Z5642 u26 26) u90 90),Z1467,Z1467⟩,⟨(R u43 Z2224 43),(R (R Z6917 u16 16) u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2946,(R Z7711 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u78 (R u76 Z816 76) 78),Z4680,(R u78 (R u76 Z816 76) 78),(R u78 (R u76 Z816 76) 78)⟩,⟨Z1627,Z5767,Z1627,Z1627⟩,⟨(R Z2457 u16 16),(R (R Z7035 u64 64) u70 70),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3261⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3616,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1071 87),Z5363,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1886,Z6410,Z1886,Z1886⟩,⟨Z2651,(R Z7381 u16 16),Z2651,Z2651⟩⟩,⟨⟨Z341,Z3858,Z341,Z341⟩,⟨(R Z1276 u26 26),(R (R Z5587 u26 26) u90 90),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u8 Z2062 8),(R Z6781 u88 88),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2827,(R Z7587 u64 64),Z2827,Z2827⟩⟩,⟨⟨(R u76 Z613 76),(R (R (R Z4458 u26 26) u90 90) u124 124),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1515,(R Z5669 u124 124),Z1515,Z1515⟩,⟨(R u43 Z2243 43),(R Z6937 u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3037 107),Z7772,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z908 u26 26),Z5207,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R Z1672 u88 88),Z5803,(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u49 Z2496 49),Z7146,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3680,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1104,Z5398,Z1104,Z1104⟩,⟨Z1949,(R Z6472 u88 88),Z1949,Z1949⟩,⟨(R u49 Z2687 49),Z7406,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u8 Z372 8),Z3881,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1374,(R (R Z5604 u26 26) u90 90),Z1374,Z1374⟩,⟨Z2089,(R Z6826 u88 88),Z2089,Z2089⟩,⟨Z2853,(R Z7646 u88 88),Z2853,Z2853⟩⟩,⟨⟨(R u109 Z660 109),Z4520,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1573,Z5713,Z1573,Z1573⟩,⟨(R u45 Z2307 45),(R Z6968 u70 70),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u62 (R u45 Z3113 45) 62),(R Z7793 u64 64),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨(R u87 Z969 87),(R (R Z5241 u26 26) u90 90),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1755,(R Z5867 u124 124),Z1755,Z1755⟩,⟨(R u113 Z2518 113),(R Z7302 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3413⟩⟩,⟨⟨⟨Z139,Z3735,Z139,Z139⟩,⟨(R (R Z1142 u70 70) u88 88),Z5443,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R (R Z1994 u70 70) u110 110),(R Z6713 u70 70),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨Z2750,(R Z7430 u88 88),Z2750,Z2750⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4240,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1408,(R (R (R Z5622 u26 26) u90 90) u124 124),Z1408,Z1408⟩,⟨Z2178,(R Z6877 u64 64),Z2178,Z2178⟩,⟨Z2883,(R Z7669 u88 88),Z2883,Z2883⟩⟩,⟨⟨(R Z747 u16 16),Z4585,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1605,Z5742,Z1605,Z1605⟩,⟨(R u45 Z2330 45),(R Z7003 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3226,(R Z7839 u64 64),Z3226,Z3226⟩⟩,⟨⟨Z999,Z5272,Z999,Z999⟩,⟨Z1807,(R Z6066 u70 70),Z1807,Z1807⟩,⟨(R u113 Z2550 113),(R (R Z7334 u16 16) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1037 u88 88),(R (R Z5342 u26 26) u90 90),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1867,Z6298,Z1867,Z1867⟩,⟨(R u113 Z2614 113),(R Z7366 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3817,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u87 Z1199 87) u88 88),Z5484,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2049,(R Z6768 u16 16),Z2049,Z2049⟩,⟨(R Z2811 u23 23),Z7557,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4440 u26 26) u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1489,(R (R (R Z5647 u26 26) u90 90) u124 124),Z1489,Z1489⟩,⟨(R u107 Z2228 107),(R (R Z6922 u16 16) u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u62 Z2958 62),Z7741,(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4696,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5773,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨Z2478,(R Z7063 u16 16),Z2478,Z2478⟩,Z3299⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1082 87),Z5372,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1890,Z6422,Z1890,Z1890⟩,⟨Z2666,(R Z7385 u16 16),Z2666,Z2666⟩⟩,⟨⟨(R u87 Z345 87),Z3862,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1299,(R (R Z5591 u26 26) u90 90),Z1299,Z1299⟩,⟨Z2066,(R Z6792 u64 64),Z2066,Z2066⟩,⟨(R u87 Z2831 87),Z7601,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u76 Z617 76),(R (R Z4467 u26 26) u90 90),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1519,Z5682,Z1519,Z1519⟩,⟨(R u43 Z2248 43),(R (R Z6945 u64 64) u70 70),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3045 107),Z7780,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z931 u90 90),Z5213,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R Z1676 u88 88),Z5828,(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨(R u113 Z2506 113),(R Z7172 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3686,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1108,(R Z5409 u124 124),Z1108,Z1108⟩,⟨Z1959,(R (R Z6492 u64 64) u88 88),Z1959,Z1959⟩,⟨(R u113 Z2708 113),Z7413,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z406,Z3885,Z406,Z406⟩,⟨Z1387,(R (R Z5609 u26 26) u90 90),Z1387,Z1387⟩,⟨(R Z2099 u72 72),Z6842,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R Z2864 u64 64),(R (R Z7651 u64 64) u88 88),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u78 Z700 78),Z4540,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1579,Z5720,Z1579,Z1579⟩,⟨(R u45 Z2311 45),(R (R Z6974 u70 70) u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3145 109),(R Z7807 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z982,(R (R Z5246 u26 26) u90 90),Z982,Z982⟩,⟨Z1771,Z5978,Z1771,Z1771⟩,⟨Z2522,(R Z7313 u16 16),Z2522,Z2522⟩,Z3462⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3760,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1146 u70 70),Z5450,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2017,(R Z6722 u70 70),Z2017,Z2017⟩,⟨Z2763,Z7449,Z2763,Z2763⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),(R (R Z4318 u26 26) u90 90),(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨Z1412,(R (R Z5627 u26 26) u90 90),Z1412,Z1412⟩,⟨(R Z2203 u110 110),(R Z6883 u64 64),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R Z2891 u88 88),(R Z7675 u88 88),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z758,Z4601,Z758,Z758⟩,⟨(R u87 Z1609 87),(R Z5747 u124 124),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7008 u64 64) u70 70),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R Z3236 u64 64),Z7844,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z1003,Z5281,Z1003,Z1003⟩,⟨(R u107 Z1827 107),Z6118,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2554 113),(R (R Z7338 u16 16) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3601,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1041 u88 88),(R (R Z5346 u26 26) u90 90),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1875,Z6332,Z1875,Z1875⟩,⟨Z2628,(R Z7371 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R u8 Z260 8),Z3823,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u8 Z1217 8),Z5494,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2054,(R Z6772 u16 16),Z2054,Z2054⟩,⟨Z2816,(R Z7570 u88 88),Z2816,Z2816⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4448 u26 26) u90 90),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1497,Z5657,Z1497,Z1497⟩,⟨(R u107 Z2233 107),(R (R Z6926 u16 16) u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z2996 u90 90) u124 124),Z7755,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4720,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1654,(R Z5780 u124 124),Z1654,Z1654⟩,⟨(R Z2482 u110 110),Z7078,(R Z2482 u110 110),(R Z2482 u110 110)⟩,(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1096,Z5378,Z1096,Z1096⟩,⟨(R u109 Z1918 109),Z6438,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2675 u124 124),(R Z7389 u16 16),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u8 Z356 8),Z3868,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R Z1305 u90 90),(R (R (R Z5595 u26 26) u90 90) u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2076,(R Z6805 u64 64),Z2076,Z2076⟩,⟨Z2840,Z7614,Z2840,Z2840⟩⟩,⟨⟨(R u45 Z634 45),Z4480,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u62 Z1534 62),Z5701,(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R (R Z6958 u64 64) u70 70),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R Z3073 u64 64),Z7784,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z936,Z5218,Z936,Z936⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5838,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2510 113),(R Z7264 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3710,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1112,(R (R Z5434 u26 26) u90 90),Z1112,Z1112⟩,⟨Z1967,(R Z6597 u64 64),Z1967,Z1967⟩,⟨(R u113 Z2718 113),Z7419,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4206,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1391,(R (R Z5613 u26 26) u90 90),Z1391,Z1391⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6857,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2868,(R Z7656 u88 88),Z2868,Z2868⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u110 110),Z4560,(R (R u78 (R Z719 u70 70) 78) u110 110),(R (R u78 (R Z719 u70 70) 78) u110 110)⟩,⟨Z1588,Z5727,Z1588,Z1588⟩,⟨(R u109 Z2321 109),(R (R Z6978 u70 70) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3153 u126 126),Z7823,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z991,Z5258,Z991,Z991⟩,⟨Z1778,Z6007,Z1778,Z1778⟩,⟨(R u49 Z2526 49),(R Z7321 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3764,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u87 Z1187 87),Z5457,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2022,(R (R Z6730 u64 64) u70 70),Z2022,Z2022⟩,⟨Z2779,Z7464,Z2779,Z2779⟩⟩,⟨⟨(R u43 Z525 43),Z4356,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1431,(R (R Z5632 u26 26) u90 90),Z1431,Z1431⟩,⟨(R u43 Z2212 43),(R Z6893 u70 70),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u49 Z2902 49),(R Z7679 u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z775,(R Z4612 u124 124),Z775,Z775⟩,⟨(R u87 Z1613 87),Z5755,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7021 u64 64) u70 70),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3241,(R Z7850 u64 64),Z3241,Z3241⟩⟩,⟨⟨Z1008,(R Z5289 u124 124),Z1008,Z1008⟩,⟨Z1837,(R Z6244 u16 16),Z1837,Z1837⟩,⟨(R u113 Z2558 113),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3557,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1024,Z5302,Z1024,Z1024⟩,⟨Z1858,(R Z6274 u16 16),Z1858,Z1858⟩,⟨(R u49 Z2588 49),(R Z7356 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3793,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1192 87),Z5474,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2038,Z6744,Z2038,Z2038⟩,⟨(R Z2786 u126 126),(R Z7489 u88 88),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R Z4426 u26 26) u90 90),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u76 Z1456 76),(R (R Z5638 u26 26) u90 90),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u43 Z2221 43),(R Z6904 u70 70),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2934 113),(R (R Z7686 u64 64) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z809 76),(R Z4640 u124 124),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1621,Z5763,Z1621,Z1621⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7032 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3255⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3613,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1067,Z5352,Z1067,Z1067⟩,⟨Z1880,(R Z6402 u88 88),Z1880,Z1880⟩,⟨Z2648,(R (R Z7376 u16 16) u64 64),Z2648,Z2648⟩⟩,⟨⟨(R u8 Z305 8),Z3830,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R Z1223 u23 23),(R Z5503 u124 124),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u8 Z2059 8),(R Z6777 u16 16),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2821,(R Z7575 u88 88),Z2821,Z2821⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z4454 u26 26) u90 90),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1509,Z5664,Z1509,Z1509⟩,⟨(R u107 Z2240 107),(R (R (R Z6931 u16 16) u64 64) u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3011 43),(R Z7765 u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z905 u26 26),Z5203,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1664,(R Z5799 u124 124),Z1664,Z1664⟩,⟨(R u49 Z2491 49),(R (R Z7117 u64 64) u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3672,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1101,Z5389,Z1101,Z1101⟩,⟨(R u109 Z1936 109),(R Z6458 u88 88),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2680 u124 124),(R (R Z7397 u16 16) u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u8 Z365 8),Z3877,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1365,(R (R Z5601 u26 26) u90 90),Z1365,Z1365⟩,⟨Z2083,(R Z6823 u88 88),Z2083,Z2083⟩,⟨Z2847,(R (R Z7642 u64 64) u88 88),Z2847,Z2847⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4501 u124 124),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u78 Z1559 78),Z5710,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2300 45),(R Z6965 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3105,(R Z7790 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R Z962 u23 23),(R (R Z5237 u26 26) u90 90),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1748,Z5853,Z1748,Z1748⟩,⟨(R u113 Z2515 113),(R Z7298 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1128,(R (R Z5439 u26 26) u90 90),Z1128,Z1128⟩,⟨(R Z1990 u110 110),(R Z6708 u64 64),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2734,(R Z7426 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z455,Z4224,Z455,Z455⟩,⟨Z1403,(R (R Z5619 u26 26) u90 90),Z1403,Z1403⟩,⟨Z2175,Z6871,Z2175,Z2175⟩,⟨Z2877,(R Z7663 u88 88),Z2877,Z2877⟩⟩,⟨⟨Z724,Z4576,Z724,Z724⟩,⟨Z1602,Z5738,Z1602,Z1602⟩,⟨(R u109 Z2326 109),(R Z6992 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R u62 Z3182 62) u64 64),Z7834,(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩,⟨⟨Z996,Z5268,Z996,Z996⟩,⟨Z1784,(R Z6052 u70 70),Z1784,Z1784⟩,⟨(R u49 Z2531 49),(R (R Z7331 u16 16) u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3578,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1031,(R (R Z5314 u26 26) u90 90),Z1031,Z1031⟩,⟨Z1863,(R Z6288 u16 16),Z1863,Z1863⟩,⟨(R u113 Z2604 113),(R (R Z7361 u16 16) u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3810,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R u87 Z1196 87) u88 88),Z5480,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2046,(R Z6765 u16 16),Z2046,Z2046⟩,⟨Z2795,Z7526,Z2795,Z2795⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4434 u26 26) u90 90),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1468,(R (R Z5643 u26 26) u90 90),Z1468,Z1468⟩,⟨(R u43 Z2225 43),(R (R Z6918 u16 16) u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u62 Z2947 62),(R Z7722 u64 64),(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨(R u78 Z819 78),(R Z4682 u124 124),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1630,Z5768,Z1630,Z1630⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7036 u64 64) u70 70),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3262⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3618,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1072 87),Z5364,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1887,Z6414,Z1887,Z1887⟩,⟨Z2652,(R (R Z7382 u16 16) u64 64),Z2652,Z2652⟩⟩,⟨⟨(R u87 Z342 87),Z3859,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1278 u26 26),(R (R Z5588 u26 26) u90 90),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2063,Z6784,Z2063,Z2063⟩,⟨(R u87 Z2828 87),Z7593,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u76 Z614 76),(R (R (R Z4460 u26 26) u90 90) u124 124),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1516,Z5671,Z1516,Z1516⟩,⟨(R u43 Z2244 43),(R Z6938 u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3041 107),Z7774,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z921,(R (R Z5209 u26 26) u90 90),Z921,Z921⟩,⟨(R Z1673 u88 88),(R Z5804 u124 124),(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u49 Z2499 49),(R Z7151 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3323⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3682,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1105,(R Z5400 u124 124),Z1105,Z1105⟩,⟨Z1950,(R Z6474 u88 88),Z1950,Z1950⟩,⟨(R u49 Z2688 49),(R Z7410 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3882,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1375,(R (R (R Z5605 u26 26) u90 90) u124 124),Z1375,Z1375⟩,⟨Z2092,(R (R Z6828 u64 64) u88 88),Z2092,Z2092⟩,⟨Z2856,(R Z7647 u88 88),Z2856,Z2856⟩⟩,⟨⟨(R u109 Z663 109),Z4524,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1575,(R Z5714 u124 124),Z1575,Z1575⟩,⟨(R u45 Z2308 45),(R (R Z6970 u64 64) u70 70),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z7795 u64 64),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R u87 Z979 87),(R (R Z5242 u26 26) u90 90),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1756,(R Z5870 u124 124),Z1756,Z1756⟩,⟨(R u113 Z2519 113),(R Z7305 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3417⟩⟩,⟨⟨⟨Z141,Z3756,Z141,Z141⟩,⟨(R Z1143 u88 88),Z5445,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R Z1995 u70 70) u110 110),(R (R Z6715 u16 16) u70 70),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨(R u62 Z2751 62),(R (R Z7433 u64 64) u88 88),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4244 u124 124),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1409,(R (R Z5624 u26 26) u90 90),Z1409,Z1409⟩,⟨Z2197,Z6879,Z2197,Z2197⟩,⟨(R Z2888 u88 88),(R (R Z7672 u64 64) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z748 u16 16),Z4588,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u87 Z1606 87),Z5743,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2331 45),(R Z7004 u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3232 u64 64),(R Z7841 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1000,(R Z5274 u124 124),Z1000,Z1000⟩,⟨(R u107 Z1815 107),(R Z6068 u70 70),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2551 113),(R (R Z7335 u16 16) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1038 u88 88),(R (R Z5343 u26 26) u90 90),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1869,(R Z6304 u88 88),Z1869,Z1869⟩,⟨(R u113 Z2616 113),(R Z7368 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3818,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u8 Z1213 8),(R Z5485 u124 124),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2050,(R Z6769 u16 16),Z2050,Z2050⟩,⟨(R Z2812 u23 23),(R Z7567 u88 88),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4442 u26 26) u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1490,(R (R Z5649 u26 26) u90 90),Z1490,Z1490⟩,⟨(R u107 Z2229 107),(R (R Z6923 u16 16) u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z2993 u124 124) u126 126),Z7746,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4700 u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5775,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2479,(R Z7066 u16 16),Z2479,Z2479⟩,Z3300⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1083 87),Z5373,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u45 Z1892 45),Z6426,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2667,(R Z7386 u16 16),Z2667,Z2667⟩⟩,⟨⟨(R u87 Z346 87),Z3863,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1301 u90 90),(R (R Z5592 u26 26) u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u8 Z2067 8),(R Z6794 u88 88),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u87 Z2832 87),(R Z7604 u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z618,(R (R Z4468 u26 26) u90 90),Z618,Z618⟩,⟨Z1521,(R Z5690 u124 124),Z1521,Z1521⟩,⟨(R u43 Z2250 43),(R Z6946 u70 70),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3047 u124 124),(R Z7781 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z932,Z5214,Z932,Z932⟩,⟨(R Z1677 u88 88),(R Z5829 u124 124),(R Z1677 u88 88),(R Z1677 u88 88)⟩,⟨(R u113 Z2507 113),(R (R Z7176 u16 16) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3688,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1109,(R (R Z5431 u26 26) u90 90),Z1109,Z1109⟩,⟨Z1962,Z6550,Z1962,Z1962⟩,⟨(R u113 Z2712 113),Z7414,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3886,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1388,(R (R Z5610 u26 26) u90 90),Z1388,Z1388⟩,⟨(R Z2100 u72 72),Z6850,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R Z2865 u64 64),(R Z7652 u88 88),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4544 u124 124),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1582,Z5721,Z1582,Z1582⟩,⟨(R u45 Z2312 45),(R (R Z6975 u70 70) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3147 109),Z7813,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z986,Z5247,Z986,Z986⟩,⟨Z1772,(R Z5984 u88 88),Z1772,Z1772⟩,⟨(R u49 Z2523 49),(R Z7314 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3761,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R (R Z1147 u70 70) u88 88),(R Z5451 u124 124),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2018,(R Z6723 u70 70),Z2018,Z2018⟩,⟨Z2770,Z7455,Z2770,Z2770⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),(R (R Z4319 u26 26) u90 90),(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨Z1413,(R (R Z5628 u26 26) u90 90),Z1413,Z1413⟩,⟨(R Z2204 u110 110),(R (R Z6885 u16 16) u70 70),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R Z2892 u88 88),(R Z7676 u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z772,Z4603,Z772,Z772⟩,⟨Z1610,Z5749,Z1610,Z1610⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7010 u70 70),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3237,(R Z7845 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z1004,(R Z5282 u124 124),Z1004,Z1004⟩,⟨(R u107 Z1828 107),(R Z6166 u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2555 113),(R (R Z7339 u16 16) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3602,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1042,(R (R Z5347 u26 26) u90 90),Z1042,Z1042⟩,⟨Z1876,Z6350,Z1876,Z1876⟩,⟨Z2633,(R Z7372 u16 16),Z2633,Z2633⟩⟩,⟨⟨(R u8 Z263 8),Z3825,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u8 Z1218 8),Z5495,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2055,(R Z6773 u16 16),Z2055,Z2055⟩,⟨(R u87 Z2817 87),(R Z7571 u88 88),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z4449 u26 26) u90 90),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1500,Z5658,Z1500,Z1500⟩,⟨(R u107 Z2234 107),(R (R Z6927 u16 16) u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7757,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4728 u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1655,Z5782,Z1655,Z1655⟩,⟨(R Z2483 u110 110),(R Z7081 u64 64),(R Z2483 u110 110),(R Z2483 u110 110)⟩,(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1097,(R Z5379 u124 124),Z1097,Z1097⟩,⟨(R u109 Z1924 109),Z6442,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2676 u124 124),(R Z7390 u16 16),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u8 Z357 8),Z3873,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1306,(R (R Z5597 u26 26) u90 90),Z1306,Z1306⟩,⟨Z2077,(R Z6806 u88 88),Z2077,Z2077⟩,⟨Z2841,Z7619,Z2841,Z2841⟩⟩,⟨⟨(R Z639 u14 14),Z4492,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨(R (R Z1540 u14 14) u26 26),Z5704,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u107 Z2273 107),(R (R Z6959 u70 70) u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3074 u64 64),(R Z7786 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z957 u23 23),(R Z5219 u124 124),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5840 u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2511 113),Z7283,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3712,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1113,(R (R Z5435 u26 26) u90 90),Z1113,Z1113⟩,⟨Z1970,(R Z6598 u64 64),Z1970,Z1970⟩,⟨(R u113 Z2719 113),(R Z7422 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4208,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1393,(R (R (R Z5614 u26 26) u90 90) u124 124),Z1393,Z1393⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6862 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2869,(R Z7657 u88 88),Z2869,Z2869⟩⟩,⟨⟨(R (R u78 Z720 78) u110 110),Z4562,(R (R u78 Z720 78) u110 110),(R (R u78 Z720 78) u110 110)⟩,⟨Z1591,(R Z5729 u124 124),Z1591,Z1591⟩,⟨(R u109 Z2322 109),(R (R Z6979 u70 70) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u62 Z3176 62),(R Z7826 u64 64),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z992,Z5260,Z992,Z992⟩,⟨Z1779,Z6008,Z1779,Z1779⟩,⟨(R u49 Z2527 49),(R Z7323 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3488⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3765,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u87 Z1188 87),Z5460,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2026,(R Z6732 u16 16),Z2026,Z2026⟩,⟨(R Z2781 u126 126),Z7475,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4360 u124 124),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R Z1434 u12 12) u26 26),(R (R Z5633 u26 26) u90 90),(R (R Z1434 u12 12) u26 26),(R (R Z1434 u12 12) u26 26)⟩,⟨(R u43 Z2213 43),(R Z6895 u70 70),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2921 113),(R (R Z7681 u64 64) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z776,Z4618,Z776,Z776⟩,⟨(R u87 Z1615 87),Z5757,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7023 u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3242,(R Z7851 u64 64),Z3242,Z3242⟩⟩,⟨⟨Z1017,Z5291,Z1017,Z1017⟩,⟨Z1840,(R (R Z6246 u16 16) u88 88),Z1840,Z1840⟩,⟨Z2575,(R Z7344 u16 16),Z2575,Z2575⟩,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3559,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1025,(R Z5307 u124 124),Z1025,Z1025⟩,⟨Z1859,(R Z6278 u16 16),Z1859,Z1859⟩,⟨(R u49 Z2591 49),(R Z7357 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3794,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u87 Z1193 87),Z5475,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2041,(R Z6747 u64 64),Z2041,Z2041⟩,⟨Z2787,(R Z7502 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R (R Z4428 u26 26) u90 90),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R Z5639 u26 26) u90 90),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u43 Z2222 43),(R (R Z6905 u70 70) u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2937 113),(R (R Z7687 u64 64) u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u76 Z810 76),Z4648,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1625,Z5764,Z1625,Z1625⟩,⟨Z2435,(R (R Z7033 u64 64) u70 70),Z2435,Z2435⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3614,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1068 u23 23),Z5353,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1882,(R Z6404 u88 88),Z1882,Z1882⟩,⟨Z2649,(R Z7378 u16 16),Z2649,Z2649⟩⟩,⟨⟨(R u8 Z309 8),Z3831,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1254,Z5505,Z1254,Z1254⟩,⟨Z2060,(R (R Z6778 u16 16) u64 64),Z2060,Z2060⟩,⟨(R u87 Z2822 87),(R (R Z7577 u64 64) u88 88),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u76 Z609 76),(R (R Z4456 u26 26) u90 90),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1513,Z5665,Z1513,Z1513⟩,⟨(R u107 Z2241 107),(R Z6933 u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u43 Z3016 43),(R Z7768 u64 64),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z906,Z5204,Z906,Z906⟩,⟨Z1667,Z5801,Z1667,Z1667⟩,⟨(R u49 Z2492 49),Z7141,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3675,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1102,Z5392,Z1102,Z1102⟩,⟨Z1939,(R Z6460 u88 88),Z1939,Z1939⟩,⟨Z2681,(R Z7399 u88 88),Z2681,Z2681⟩⟩,⟨⟨(R u8 Z366 8),Z3878,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1369,(R (R Z5602 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2086,(R Z6824 u88 88),Z2086,Z2086⟩,⟨Z2850,(R Z7643 u88 88),Z2850,Z2850⟩⟩,⟨⟨(R u109 Z657 109),(R Z4502 u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1567 u90 90) u126 126),Z5711,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u45 Z2301 45),(R Z6966 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u62 (R u45 Z3108 45) 62),Z7791,(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R u87 Z967 87),(R (R Z5238 u26 26) u90 90),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1749,Z5859,Z1749,Z1749⟩,⟨(R u113 Z2516 113),(R Z7299 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3722,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1130,(R (R (R Z5440 u26 26) u90 90) u124 124),Z1130,Z1130⟩,⟨(R (R Z1991 u70 70) u110 110),(R Z6710 u64 64),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨(R u62 Z2748 62),(R Z7428 u88 88),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z459,Z4232,Z459,Z459⟩,⟨Z1404,(R (R Z5620 u26 26) u90 90),Z1404,Z1404⟩,⟨Z2176,Z6872,Z2176,Z2176⟩,⟨Z2878,(R Z7665 u88 88),Z2878,Z2878⟩⟩,⟨⟨Z738,(R Z4578 u124 124),Z738,Z738⟩,⟨(R u87 Z1603 87),Z5739,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2327 109),(R Z6996 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R u62 Z3184 62) u64 64),(R Z7836 u64 64),(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩,⟨⟨Z997,Z5269,Z997,Z997⟩,⟨(R u43 Z1789 43),(R (R Z6054 u70 70) u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2532 49),(R (R Z7332 u16 16) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3581,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1035,(R (R Z5340 u26 26) u90 90),Z1035,Z1035⟩,⟨Z1864,(R (R Z6289 u16 16) u64 64),Z1864,Z1864⟩,⟨(R u113 Z2605 113),(R Z7362 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3813,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u87 Z1197 87) u88 88),Z5481,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2047,(R Z6766 u16 16),Z2047,Z2047⟩,⟨(R Z2809 u23 23),Z7535,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4436 u26 26) u90 90),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1471,(R (R (R Z5644 u26 26) u90 90) u124 124),Z1471,Z1471⟩,⟨(R u107 Z2226 107),(R (R Z6919 u16 16) u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2949,Z7737,Z2949,Z2949⟩⟩,⟨⟨(R u76 Z822 76),(R Z4684 u124 124),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1636,Z5770,Z1636,Z1636⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7056 u16 16) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3263⟩⟩,⟨⟨⟨Z35,Z3619,Z35,Z35⟩,⟨Z1076,Z5368,Z1076,Z1076⟩,⟨Z1888,Z6416,Z1888,Z1888⟩,⟨Z2660,(R Z7383 u16 16),Z2660,Z2660⟩⟩,⟨⟨(R u87 Z343 87),Z3860,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1279 u26 26),(R (R Z5589 u26 26) u90 90),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u8 Z2064 8),Z6787,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u87 Z2829 87),Z7599,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u76 Z615 76),(R (R Z4465 u26 26) u90 90),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1517,Z5675,Z1517,Z1517⟩,⟨(R u43 Z2245 43),(R Z6940 u70 70),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3042 107),(R Z7775 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z922,Z5210,Z922,Z922⟩,⟨Z1674,Z5806,Z1674,Z1674⟩,⟨(R u49 Z2500 49),(R Z7157 u64 64),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3324⟩⟩,⟨⟨⟨Z88,Z3683,Z88,Z88⟩,⟨Z1106,Z5403,Z1106,Z1106⟩,⟨Z1955,(R Z6476 u88 88),Z1955,Z1955⟩,⟨(R u49 Z2692 49),(R Z7411 u88 88),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3883,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1383,(R (R Z5607 u26 26) u90 90),Z1383,Z1383⟩,⟨(R Z2097 u72 72),Z6833,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2859,(R Z7648 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u109 Z664 109),Z4532,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1576,Z5716,Z1576,Z1576⟩,⟨(R u45 Z2309 45),(R (R Z6972 u70 70) u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 Z3121 45),(R Z7796 u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u87 Z980 87),(R (R Z5243 u26 26) u90 90),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1768,Z5972,Z1768,Z1768⟩,⟨(R u113 Z2520 113),(R (R Z7306 u16 16) u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3445⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3758,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R (R Z1144 u70 70) u88 88),Z5447,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z1996,(R Z6718 u70 70),Z1996,Z1996⟩,⟨(R u62 Z2754 62),Z7440,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),Z4252,(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨Z1410,(R (R Z5625 u26 26) u90 90),Z1410,Z1410⟩,⟨Z2201,(R Z6880 u64 64),Z2201,Z2201⟩,⟨(R Z2889 u88 88),(R Z7673 u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z749 u16 16),Z4592,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u87 Z1607 87),(R Z5744 u124 124),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7005 u70 70),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R Z3234 u64 64),(R Z7842 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1001,Z5276,Z1001,Z1001⟩,⟨(R u107 Z1818 107),(R (R Z6098 u64 64) u70 70),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2552 113),(R (R Z7336 u16 16) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1039,(R (R Z5344 u26 26) u90 90),Z1039,Z1039⟩,⟨Z1870,Z6312,Z1870,Z1870⟩,⟨(R u113 Z2617 113),(R (R Z7369 u16 16) u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3820,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u8 Z1215 8),Z5487,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2051,(R Z6770 u16 16),Z2051,Z2051⟩,⟨(R Z2813 u23 23),(R Z7568 u88 88),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4444 u26 26) u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1493,(R (R (R Z5651 u26 26) u90 90) u124 124),Z1493,Z1493⟩,⟨(R u107 Z2230 107),(R (R Z6924 u16 16) u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z7747 u64 64),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4708,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5776 u124 124),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨Z2480,(R (R Z7067 u16 16) u64 64),Z2480,Z2480⟩,Z3310⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3635,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1093,Z5375,Z1093,Z1093⟩,⟨(R u45 Z1898 45),Z6430,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2670,(R (R Z7387 u16 16) u64 64),Z2670,Z2670⟩⟩,⟨⟨(R Z348 u72 72),Z3864,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1302 u90 90),(R (R Z5593 u26 26) u90 90),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u8 Z2068 8),Z6800,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u87 Z2833 87),Z7608,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u45 Z631 45),Z4473,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u62 Z1523 62),Z5693,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u107 Z2269 107),(R (R Z6947 u70 70) u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3061,Z7782,Z3061,Z3061⟩⟩,⟨⟨(R Z933 u90 90),Z5215,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5831,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2508 113),(R Z7215 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3707,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1110,(R (R Z5432 u26 26) u90 90),Z1110,Z1110⟩,⟨Z1964,Z6552,Z1964,Z1964⟩,⟨(R u113 Z2713 113),Z7415,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4202 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1389,(R (R Z5611 u26 26) u90 90),Z1389,Z1389⟩,⟨(R Z2101 u72 72),Z6852,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R Z2866 u64 64),(R Z7654 u88 88),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u78 Z709 78),Z4554,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1584,(R Z5722 u124 124),Z1584,Z1584⟩,⟨(R u109 Z2319 109),(R (R Z6976 u70 70) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 Z3150 109),(R Z7817 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z989,Z5248,Z989,Z989⟩,⟨Z1774,Z6005,Z1774,Z1774⟩,⟨(R u49 Z2524 49),(R Z7318 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3762,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u87 Z1185 87),Z5455,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2020,(R Z6725 u70 70),Z2020,Z2020⟩,⟨Z2772,Z7457,Z2772,Z2772⟩⟩,⟨⟨(R u78 Z503 78),Z4324,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1420,(R (R (R Z5629 u26 26) u90 90) u124 124),Z1420,Z1420⟩,⟨(R Z2206 u110 110),(R Z6886 u70 70),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2893,(R (R Z7677 u64 64) u88 88),Z2893,Z2893⟩⟩,⟨⟨Z773,Z4604,Z773,Z773⟩,⟨Z1611,(R Z5751 u124 124),Z1611,Z1611⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7015 u64 64) u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3238,(R Z7847 u64 64),Z3238,Z3238⟩⟩,⟨⟨Z1005,Z5284,Z1005,Z1005⟩,⟨(R u107 Z1830 107),Z6182,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2556 113),(R (R Z7340 u16 16) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3608,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1063 u23 23),(R (R Z5348 u26 26) u90 90),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1877,(R Z6356 u88 88),Z1877,Z1877⟩,⟨Z2645,(R Z7373 u16 16),Z2645,Z2645⟩⟩,⟨⟨(R Z272 u14 14),Z3826,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1219,(R Z5496 u124 124),Z1219,Z1219⟩,⟨(R u8 Z2056 8),(R Z6774 u16 16),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2818,(R Z7572 u88 88),Z2818,Z2818⟩⟩,⟨⟨(R u76 Z604 76),(R (R Z4450 u26 26) u90 90),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1503,Z5659,Z1503,Z1503⟩,⟨(R u107 Z2236 107),(R (R Z6928 u16 16) u70 70),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2999,Z7759,Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5195 u26 26) u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1658,Z5785,Z1658,Z1658⟩,⟨(R Z2484 u110 110),(R Z7094 u64 64),(R Z2484 u110 110),(R Z2484 u110 110)⟩,(R Z3314 u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3653,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1098,Z5381,Z1098,Z1098⟩,⟨(R u109 Z1925 109),(R Z6446 u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2677,(R Z7392 u16 16),Z2677,Z2677⟩⟩,⟨⟨(R u8 Z359 8),Z3874,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1360,(R (R Z5598 u26 26) u90 90),Z1360,Z1360⟩,⟨Z2078,Z6809,Z2078,Z2078⟩,⟨Z2843,(R Z7632 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4496,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1547,(R Z5706 u124 124),Z1547,Z1547⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z6962 u70 70),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R Z3075 u64 64),Z7787,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z958 u23 23),Z5221,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5843,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2512 113),(R Z7294 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3713,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1114,(R (R Z5436 u26 26) u90 90),Z1114,Z1114⟩,⟨Z1972,(R Z6599 u64 64),Z1972,Z1972⟩,⟨(R u113 Z2725 113),(R Z7423 u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4213,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,(R (R Z5616 u26 26) u90 90),Z1394,Z1394⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6863,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2871,(R Z7658 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u110 110),Z4564,(R (R u78 (R Z721 u70 70) 78) u110 110),(R (R u78 (R Z721 u70 70) 78) u110 110)⟩,⟨(R Z1594 u23 23),Z5733,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2323 109),(R (R Z6980 u70 70) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u62 Z3179 62) u64 64),(R Z7831 u64 64),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨Z993,Z5263,Z993,Z993⟩,⟨Z1780,(R Z6026 u64 64),Z1780,Z1780⟩,⟨(R u49 Z2528 49),(R Z7324 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3489⟩⟩,⟨⟨⟨Z194,Z3769,Z194,Z194⟩,⟨(R u87 Z1189 87),(R Z5461 u124 124),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2028,(R Z6736 u88 88),Z2028,Z2028⟩,⟨(R Z2782 u126 126),(R Z7478 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u43 Z531 43),Z4368,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1444,(R (R Z5634 u26 26) u90 90),Z1444,Z1444⟩,⟨(R u43 Z2214 43),(R Z6897 u70 70),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2924 113),(R Z7682 u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u78 (R u76 Z804 76) 78),Z4620,(R u78 (R u76 Z804 76) 78),(R u78 (R u76 Z804 76) 78)⟩,⟨(R u87 Z1616 87),(R Z5758 u124 124),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7026 u64 64) u70 70),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3244,(R Z7852 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z1018,(R Z5295 u124 124),Z1018,Z1018⟩,⟨Z1850,(R Z6260 u16 16),Z1850,Z1850⟩,⟨(R u49 Z2576 49),(R Z7345 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3551⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29450 ok29450)
