import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s38688 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260721) (lf 8560054952304818077732) (lf 57349)) (node (lf 123708011454623) (lf 7527136352371890192400) (lf 123708011454623) (lf 123708011454623)) (node (lf 140200686117047) (lf 13825065006) (lf 140200686117047) (lf 140200686117047)) (node (lf 106994141370981130044981282) (lf 720654014831771656) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9740205143287027277828) (lf 3260781) (lf 846774590507515954) (lf 9740205143287027277828)) (node (lf 4094009387) (lf 98966247473176) (lf 4094009387) (lf 4094009387)) (node (lf 99135164195684672269221896) (lf 7600977398250670227520) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257865) (lf 846764700271607820) (lf 15638257865) (lf 15638257865))) (node (node (lf 87420906365063) (lf 1335324) (lf 87420906365063) (lf 87420906365063)) (node (lf 11289920812058490978322) (lf 12080021532) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 53331750395921) (lf 1004384090159480844) (lf 53331750395921) (lf 53331750395921)) (node (lf 13724918087124272316468) (lf 87970460139534) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10268893331) (lf 13826023502) (lf 10268893331) (lf 10268893331)) (node (lf 1107989974220062870) (lf 9150512888952648220702) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14564270233) (lf 1098994318561935396) (lf 14564270233) (lf 14564270233)) (node (lf 8523817057) (lf 8560136008302017871892) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 1204363) (lf 3195205) (lf 1071946878650089508) (lf 1204363)) (node (lf 1368227) (lf 116557896908816) (lf 1368227) (lf 1368227)) (node (lf 532537) (lf 7379562419573154644020) (lf 532537) (lf 532537)) (node (lf 7315726437) (lf 6936723444023752441864) (lf 7315726437) (lf 7315726437))) (node (node (lf 13490135177) (lf 3187075) (lf 8781713126461723738162) (lf 13490135177)) (node (lf 59926403915789) (lf 112160387203096) (lf 59926403915789) (lf 59926403915789)) (node (lf 8634004080183119200394) (lf 8265069196502723313736) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726091) (lf 8781388846397831544844) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361898505) (lf 13087637548) (lf 44531361898505) (lf 44531361898505)) (node (lf 33538661834773) (lf 1117004865827602460) (lf 33538661834773) (lf 33538661834773)) (node (lf 134704738771093) (lf 1099000914021089292) (lf 134704738771093) (lf 134704738771093)) (node (lf 1117027413064843444) (lf 846754799298215950) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 10330573028832560971784) (lf 7379382255796850196496) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12819341483) (lf 98967589650476) (lf 12819341483) (lf 12819341483)) (node (lf 1810643) (lf 950363986388828202) (lf 1810643) (lf 1810643)) (node (lf 3227913) (lf 90170691551268) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630814725) (lf 3457359) (lf 9002776811174164250662) (lf 4630814725)) (node (lf 1368103) (lf 711652307095502872) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 9150593965840568942644) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 8560136001704948105224) (lf 15906676901) (lf 15906676901))) (node (node (lf 1155085) (lf 10939924496) (lf 855787288662622268) (lf 1155085)) (node (lf 1062952877763625100) (lf 900806791724777500) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886822541) (lf 116562057658446) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676941) (lf 8560090967907697573900) (lf 15906676941) (lf 15906676941))) (node (node (lf 3422724115) (lf 13087703092) (lf 3422724115) (lf 3422724115)) (node (lf 93091568025198314593222676) (lf 94568603549726) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1827033) (lf 950352989795991572) (lf 1827033) (lf 1827033)) (node (lf 8121131113) (lf 1098966279941685268) (lf 8121131113) (lf 8121131113))) (node (node (lf 1269907) (lf 6346391609265000529936) (lf 1269907) (lf 1269907)) (node (lf 1126004373065187498) (lf 8265069181109560524844) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6510321741) (lf 1098994319501459506) (lf 6510321741) (lf 6510321741)) (node (lf 3424537) (lf 1071950180540858410) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764852231) (lf 3318163) (lf 9002812842170206535722) (lf 4764852231)) (node (lf 127554490237064) (lf 9150359763266782461976) (lf 127554490237064) (lf 127554490237064)) (node (lf 13893181639) (lf 112162400469046) (lf 13893181639) (lf 13893181639)) (node (lf 16040911015) (lf 720657313635139596) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552835717) (lf 10939990040) (lf 112711552835717) (lf 112711552835717)) (node (lf 61027123585063) (lf 98959536537628) (lf 61027123585063) (lf 61027123585063)) (node (lf 113813078204559) (lf 1004380791356112904) (lf 113813078204559) (lf 113813078204559)) (node (lf 15973843176) (lf 9002857861673805905932) (lf 15973843176) (lf 15973843176))) (node (node (lf 117110136283283) (lf 1116999922857476160) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098981675319459988) (lf 100066161770526) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8120901717) (lf 129757338665068) (lf 8120901717) (lf 8120901717)) (node (lf 17114816747) (lf 8707628896098669903892) (lf 17114816747) (lf 17114816747))) (node (node (lf 88521357615247) (lf 810727101253926928) (lf 88521357615247) (lf 88521357615247)) (node (lf 105565801316524) (lf 1008906378532012078) (lf 105565801316524) (lf 105565801316524)) (node (lf 2089183) (lf 1071979319612260414) (lf 2089183) (lf 2089183)) (node (lf 3227941) (lf 1071960076145508412) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155655) (lf 3506485) (lf 6936777502612443775012) (lf 155655)) (node (lf 123708011454609) (lf 105562780467216) (lf 123708011454609) (lf 123708011454609)) (node (lf 17114325151) (lf 1117015860944044078) (lf 17114325151) (lf 17114325151)) (node (lf 1876163) (lf 720657313366704136) (lf 1876163) (lf 1876163))) (node (node (lf 10268778631) (lf 3285391) (lf 7231970451485188653106) (lf 10268778631)) (node (lf 24741897609229) (lf 9150404799263056248856) (lf 24741897609229) (lf 24741897609229)) (node (lf 972888033719779464) (lf 7822347334334842257472) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16712016101) (lf 1044923083876270092) (lf 16712016101) (lf 16712016101))) (node (node (lf 113810124955783) (lf 864780749256523806) (lf 113810124955783) (lf 113810124955783)) (node (lf 16308936883) (lf 954863182198259740) (lf 16308936883) (lf 16308936883)) (node (lf 696403) (lf 1004393985764278284) (lf 696403) (lf 696403)) (node (lf 136905641320661) (lf 1071944681774759950) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10671546515) (lf 15033172003) (lf 10671546515) (lf 10671546515)) (node (lf 66524279136309) (lf 9371954882630858309662) (lf 66524279136309) (lf 66524279136309)) (node (lf 761931) (lf 1004400584578973734) (lf 761931) (lf 761931)) (node (lf 211114286383168) (lf 882786896194338836) (lf 211114286383168) (lf 211114286383168)))) (node (node (node (lf 1597587) (lf 3342661) (lf 846766895268331556) (lf 1597587)) (node (lf 10773132750418740527108) (lf 139647641436176) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 106115624304800) (lf 8265006135112823734324) (lf 106115624304800) (lf 106115624304800)) (node (lf 7852630117) (lf 765686708812726280) (lf 7852630117) (lf 7852630117))) (node (node (lf 2885787659) (lf 3383707) (lf 103359462211640) (lf 2885787659)) (node (lf 130303739125925) (lf 9150539907251877609496) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388872717) (lf 116561655005256) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 6567806579146423091212) (lf 16040943787) (lf 16040943787))) (node (node (lf 5435957261) (lf 107215269134382) (lf 5435957261) (lf 5435957261)) (node (lf 64324987412501) (lf 13825064988) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002018649834406084) (lf 950352989393338382) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130803) (lf 846754800640425998) (lf 16712130803) (lf 16712130803))) (node (node (lf 119307817394313) (lf 711647907975233552) (lf 119307817394313) (lf 119307817394313)) (node (lf 12685041819) (lf 100067101294636) (lf 12685041819) (lf 12685041819)) (node (lf 1827019) (lf 1044951123436044330) (lf 1827019) (lf 1827019)) (node (lf 3244301) (lf 765703206855852070) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221568645) (lf 3391829) (lf 846767994779959334) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 7379409281792660979736) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125908377215173) (lf 9372062981116543303732) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074085041038983332) (lf 855758701360300040) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 42334217805837) (lf 734173610880778264) (lf 8560172059089269456956) (lf 42334217805837)) (node (lf 7449468971) (lf 1008893184392282140) (lf 7449468971) (lf 7449468971)) (node (lf 1062962225558880396) (lf 9150593983432754987092) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1957999) (lf 882782497342423052) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 954870335600754742) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 1008893184392413214) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728711) (lf 1044957719029415956) (lf 1728711) (lf 1728711)) (node (lf 8121032761) (lf 6936714443421567451156) (lf 8121032761) (lf 8121032761))) (node (node (lf 10478164980977407000588) (lf 9150296708473952649232) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1126004372394033306) (lf 9150539918246993887276) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 6241755165) (lf 122608297689144) (lf 6241755165) (lf 6241755165)) (node (lf 3391773) (lf 1098976176351641650) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208351879) (lf 3473761) (lf 7010609518202224869418) (lf 11208351879)) (node (lf 1400875) (lf 819738698689396760) (lf 1400875) (lf 1400875)) (node (lf 13893165191) (lf 9371900852629469298742) (lf 13893165191) (lf 13893165191)) (node (lf 1908841) (lf 666609714423037964) (lf 1908841) (lf 1908841))) (node (node (lf 918828891648401546) (lf 13086605340) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4362461201) (lf 113254932529180) (lf 4362461201) (lf 4362461201)) (node (lf 999912930287337614) (lf 1004393985495842824) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1990771) (lf 882782498147827724) (lf 1990771) (lf 1990771))) (node (node (lf 117110136283269) (lf 1144021520621748288) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638441930791) (lf 7600923336363444011038) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510288921) (lf 1004396186398179364) (lf 6510288921) (lf 6510288921)) (node (lf 2089087) (lf 7231925398996240449556) (lf 2089087) (lf 2089087))) (node (node (lf 105014166282383) (lf 1008885487811018768) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823350956087) (lf 927847081589604398) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709890961569) (lf 1071984269629177960) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162407) (lf 1071961175657136190) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3178809) (lf 8560090981101837107236) (lf 1138821)) (node (lf 1008911880453079184) (lf 109960827043856) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 4362592317) (lf 17046683694) (lf 4362592317) (lf 4362592317)) (node (lf 1892547) (lf 765699906710355976) (lf 1892547) (lf 1892547))) (node (node (lf 9731907717) (lf 3195253) (lf 882803388868755506) (lf 9731907717)) (node (lf 59926403964941) (lf 7600923333064909127704) (lf 59926403964941) (lf 59926403964941)) (node (lf 1044953874296242312) (lf 8265096213702441074752) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16712016073) (lf 6272631652368769122316) (lf 16712016073) (lf 16712016073))) (node (node (lf 927828394321764490) (lf 954870333990141982) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16308920467) (lf 954868679756480540) (lf 16308920467) (lf 16308920467)) (node (lf 1728659) (lf 950362884863918092) (lf 1728659) (lf 1728659)) (node (lf 136905641205941) (lf 6936723447322287325198) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12282159239) (lf 1144037463741677664) (lf 12282159239) (lf 12282159239)) (node (lf 35737953542169) (lf 819749693805674540) (lf 35737953542169) (lf 35737953542169)) (node (lf 680011) (lf 1044957720237375526) (lf 680011) (lf 680011)) (node (lf 3252619) (lf 1098959680724140052) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409359877) (lf 3457353) (lf 9002857874867945439268) (lf 1409359877)) (node (lf 12148121765) (lf 819738698689249304) (lf 12148121765) (lf 12148121765)) (node (lf 565315) (lf 8265042163909842763828) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 8560090965708674318344) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476770955) (lf 878285499884830736) (lf 104458973855800) (lf 11476770955)) (node (lf 103915460010125) (lf 123155503644696) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344237589254090412032012) (lf 139651399532616) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 7231889365801174908940) (lf 1941613) (lf 1941613))) (node (node (lf 88520417992845) (lf 1335342) (lf 88520417992845) (lf 88520417992845)) (node (lf 31339638464533) (lf 15033171996) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002017000365523092) (lf 950362884998135822) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783987) (lf 9002866869972572291086) (lf 17114783987) (lf 17114783987))) (node (node (lf 972861642219094152) (lf 819734300642738192) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819259563) (lf 8265042159511796252716) (lf 12819259563) (lf 12819259563)) (node (lf 2056403) (lf 1071972721200316458) (lf 2056403) (lf 2056403)) (node (lf 3375377) (lf 801734202898137130) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11074183301) (lf 3539285) (lf 9002857875967457067046) (lf 11074183301)) (node (lf 127005875298439) (lf 86871619387416) (lf 127005875298439) (lf 127005875298439)) (node (lf 125908377182341) (lf 7600923349557583544374) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449927719) (lf 1062924286098538504) (lf 7449927719) (lf 7449927719))) (node (node (lf 81000834017453136398098442) (lf 819744752580083736) (lf 1062952873400860732) (lf 81000834017453136398098442)) (node (lf 4228243471) (lf 810742494416699420) (lf 4228243471) (lf 4228243471)) (node (lf 1695823) (lf 139652204838996) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 1071933684510556172) (lf 16040943823) (lf 16040943823))) (node (node (lf 29139004497941) (lf 13087719478) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702859460773) (lf 6715425577628246376478) (lf 134702859460773) (lf 134702859460773)) (node (lf 1826967) (lf 122606553661476) (lf 1826967) (lf 1826967)) (node (lf 1121531563521933528) (lf 9002749779680795328532) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10478164998020038557708) (lf 6715389541134645952528) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 35738221912093) (lf 136350985551916) (lf 35738221912093) (lf 35738221912093)) (node (lf 123160135106764) (lf 130856849883192) (lf 123160135106764) (lf 123160135106764)) (node (lf 3359007) (lf 10738073656) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7305658333200028598407) (lf 3178857) (lf 8707709972986590625834) (lf 7305658333200028598407)) (node (lf 10994736873683535806474) (lf 6715425574329711493144) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 40136939708425) (lf 9372062982216054931510) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196222757368004680) (lf 8559955859918876213260) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 43431850270727) (lf 107215269134364) (lf 43431850270727) (lf 43431850270727)) (node (lf 167128854790160) (lf 139646432821276) (lf 167128854790160) (lf 167128854790160)) (node (lf 44535523156041) (lf 1004406080123928584) (lf 44535523156041) (lf 44535523156041)) (node (lf 16846332147) (lf 9003056020057410568204) (lf 16846332147) (lf 16846332147))) (node (node (lf 7822230218758660702340) (lf 1008916280780783688) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104730989123407757334) (lf 105563719991326) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101272277) (lf 950362886474530852) (lf 15101272277) (lf 15101272277)) (node (lf 115457101795695841518534718) (lf 846758097833099284) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8191210140627843104910) (lf 7084360451406527102992) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 34638307647519) (lf 927851479636181038) (lf 34638307647519) (lf 34638307647519)) (node (lf 123709958095008) (lf 5460866824533992112136) (lf 123709958095008) (lf 123709958095008)) (node (lf 3309863) (lf 6567788577942053109796) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138823) (lf 3277117) (lf 846766893926121508) (lf 1138823)) (node (lf 319523) (lf 9371864802941729341456) (lf 319523) (lf 319523)) (node (lf 532543) (lf 8264961099116549947444) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 6272631650169745866760) (lf 1990851) (lf 1990851))) (node (node (lf 13490004101) (lf 3342709) (lf 1098976173398556722) (lf 13490004101)) (node (lf 4094009357) (lf 8265042148516679974936) (lf 4094009357) (lf 4094009357)) (node (lf 15772262603) (lf 136352327729216) (lf 15772262603) (lf 15772262603)) (node (lf 7449960523) (lf 7010501415318493364236) (lf 7449960523) (lf 7449960523))) (node (node (lf 9346855575561) (lf 878307491996762156) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638579237) (lf 1117002666804314140) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762089264516544363790356) (lf 1062965519932293132) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1117027414004498612) (lf 6936777490517815869454) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10330428896601853558792) (lf 17046986878) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11511056563710617616408) (lf 11543101484) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 614427) (lf 116009885696042) (lf 614427) (lf 614427)) (node (lf 3350935) (lf 801730904363253796) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3457357) (lf 9003056033251550101540) (lf 2483134469)) (node (lf 15369412773) (lf 927825091356753944) (lf 15369412773) (lf 15369412773)) (node (lf 1613893) (lf 113261777895476) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 846751500763332616) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624270987) (lf 878307490117713936) (lf 127550328799288) (lf 13624270987)) (node (lf 846771849111306380) (lf 139648178307096) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 112713566560397) (lf 116561923440716) (lf 112713566560397) (lf 112713566560397)) (node (lf 1639370194458083372) (lf 8781415867995595816972) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 79724123619464) (lf 918841538447507508) (lf 79724123619464) (lf 79724123619464)) (node (lf 64325524299813) (lf 774706000413687838) (lf 64325524299813) (lf 64325524299813)) (node (lf 581655) (lf 1044957718626762766) (lf 581655) (lf 581655)) (node (lf 16577781943) (lf 87970862792724) (lf 16577781943) (lf 16577781943))) (node (node (lf 2080612379) (lf 1008885487810871312) (lf 2080612379) (lf 2080612379)) (node (lf 16845889707) (lf 9150503889449974857772) (lf 16845889707) (lf 16845889707)) (node (lf 2056347) (lf 122607492333618) (lf 2056347) (lf 2056347)) (node (lf 3293461) (lf 882798996190953514) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1105927) (lf 3539287) (lf 6936777505910978658346) (lf 1105927)) (node (lf 15637733513) (lf 7527046284777389129752) (lf 15637733513) (lf 15637733513)) (node (lf 8412670170696942895236) (lf 105565330604086) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257863) (lf 639588116658765836) (lf 15638257863) (lf 15638257863))) (node (node (lf 112711552835723) (lf 900827138058944536) (lf 882809985938522174) (lf 112711552835723)) (node (lf 25841409253391) (lf 954857684640038940) (lf 25841409253391) (lf 25841409253391)) (node (lf 100948774286038799349235726) (lf 139654620758136) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1144045712696983758) (lf 846753701128798220) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 83418980840614172431630340) (lf 954868685058244672) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1098981675319574692) (lf 98966650126366) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9076798002143725928598) (lf 122607493185586) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 136905708339416) (lf 765693304271880212) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10551960982613777399822) (lf 8264916043329066860560) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559221) (lf 954862082686615598) (lf 12953559221) (lf 12953559221)) (node (lf 1040479) (lf 122608163618876) (lf 1040479) (lf 1040479)) (node (lf 3490079) (lf 855787294031331388) (lf 3490079) (lf 3490079)))) (node (node (node (lf 79791760533807327459983364) (lf 3342697) (lf 9002866885365735079978) (lf 79791760533807327459983364)) (node (lf 15771984011) (lf 7600869289869380583448) (lf 15771984011) (lf 15771984011)) (node (lf 48933166948361) (lf 7822320312737077985344) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257865) (lf 738678309214519308) (lf 15638257865) (lf 15638257865))) (node (node (lf 43433863667727) (lf 116561319460892) (lf 43433863667727) (lf 43433863667727)) (node (lf 1466419) (lf 918833285130780700) (lf 1466419) (lf 1466419)) (node (lf 44535523123217) (lf 1062972116733624328) (lf 44535523123217) (lf 44535523123217)) (node (lf 9224480056519836713138) (lf 8707529813608332689422) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2080579607) (lf 927853686511222860) (lf 2080579607) (lf 2080579607)) (node (lf 855784546461073558) (lf 8265060166213724373022) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101272265) (lf 1044957720103157796) (lf 15101272265) (lf 15101272265)) (node (lf 1148555360443547838) (lf 1044916484390191124) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 106113677910169) (lf 9150404794865009737744) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575607) (lf 1117004865827602478) (lf 12953575607) (lf 12953575607)) (node (lf 942181) (lf 630578718380752904) (lf 942181) (lf 942181)) (node (lf 3244331) (lf 765702100364902436) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 90117) (lf 3326257) (lf 8707628904894762926116) (lf 90117)) (node (lf 106113677861009) (lf 7600923328666862616592) (lf 106113677861009) (lf 106113677861009)) (node (lf 140200686117023) (lf 1144027563506122798) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892581) (lf 6272532570977943535624) (lf 1892581) (lf 1892581))) (node (node (lf 84122371432583) (lf 3342701) (lf 97861904039986) (lf 84122371432583)) (node (lf 3020251149) (lf 9371756720948718764056) (lf 3020251149) (lf 3020251149)) (node (lf 99135754527527676485877768) (lf 8265060184905422045248) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16712016101) (lf 855771899526365196) (lf 16712016101) (lf 16712016101))) (node (node (lf 113809185431687) (lf 1597468) (lf 113809185431687) (lf 113809185431687)) (node (lf 12282405043) (lf 1144013269854748700) (lf 12282405043) (lf 12282405043)) (node (lf 53331750363153) (lf 122606285062156) (lf 53331750363153) (lf 53331750363153)) (node (lf 112434528969722038816768052) (lf 846764700405825550) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10671562903) (lf 14228414548) (lf 10671562903) (lf 10671562903)) (node (lf 9076653868811560468630) (lf 113260301500446) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711884953) (lf 1099000915631702052) (lf 16711884953) (lf 16711884953)) (node (lf 8523817025) (lf 8707709960891962720276) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 1335435) (lf 3227973) (lf 1098968476816965668) (lf 1335435)) (node (lf 1400995) (lf 123154966773776) (lf 1400995) (lf 1400995)) (node (lf 106115691421857) (lf 7527136372163099492404) (lf 106115691421857) (lf 106115691421857)) (node (lf 7852597349) (lf 747672310303211528) (lf 7852597349) (lf 7852597349))) (node (node (lf 7379382255801213173892) (lf 3219847) (lf 9003074055346641010738) (lf 7379382255801213173892)) (node (lf 59927477723149) (lf 9150512885654113337368) (lf 59927477723149) (lf 59927477723149)) (node (lf 1679437) (lf 9150512912042392404040) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 9002749775282748817420) (lf 15906726059) (lf 15906726059))) (node (node (lf 5435957263) (lf 1144008874291871788) (lf 5435957263) (lf 5435957263)) (node (lf 64325524299827) (lf 13690830876) (lf 64325524299827) (lf 64325524299827)) (node (lf 121510330671253) (lf 122606285078542) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523817079) (lf 855761998687174670) (lf 8523817079) (lf 8523817079))) (node (node (lf 88520954929301) (lf 7526956208386795044880) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819341467) (lf 7379517379178834346028) (lf 12819341467) (lf 12819341467)) (node (lf 1810635) (lf 950367284923760682) (lf 1810635) (lf 1810635)) (node (lf 3293449) (lf 1044925284241702948) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9463472261) (lf 3539279) (lf 846767993437749286) (lf 9463472261)) (node (lf 56628540203047) (lf 6641539518842936737816) (lf 56628540203047) (lf 56628540203047)) (node (lf 117111747322053) (lf 123157382692916) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547845) (lf 8707709954294892953608) (lf 16443547845) (lf 16443547845))) (node (node (lf 24740957921293) (lf 13087408144) (lf 8781505966376422457404) (lf 24740957921293)) (node (lf 3154468903) (lf 918821190502694940) (lf 3154468903) (lf 3154468903)) (node (lf 130306960629901) (lf 123159127523406) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906676909) (lf 8707664920497642422284) (lf 15906676909) (lf 15906676909))) (node (node (lf 3422773267) (lf 1144021519816441908) (lf 3422773267) (lf 3422773267)) (node (lf 103915996995749) (lf 9371720695450234617886) (lf 103915996995749) (lf 103915996995749)) (node (lf 1777863) (lf 1004396185324437524) (lf 1777863) (lf 1777863)) (node (lf 8121131097) (lf 6272631656766815633428) (lf 8121131097) (lf 8121131097))) (node (node (lf 1269899) (lf 711647909048991760) (lf 1269899) (lf 1269899)) (node (lf 1126004373065187482) (lf 9150512896649229615148) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 6510321693) (lf 1099000916571226162) (lf 6510321693) (lf 6510321693)) (node (lf 3473689) (lf 1098971778305130538) (lf 3473689) (lf 3473689)))) (node (node (node (lf 9597689991) (lf 3375457) (lf 846770192461004842) (lf 9597689991)) (node (lf 127554490237064) (lf 94568200896536) (lf 127554490237064) (lf 127554490237064)) (node (lf 15503794375) (lf 9150512902146787754038) (lf 15503794375) (lf 15503794375)) (node (lf 16577781927) (lf 6051198665889813790732) (lf 16577781927) (lf 16577781927))) (node (node (lf 774698310208405636) (lf 13087473688) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 61026049777679) (lf 105557411610652) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405532717199) (lf 1004384089891045384) (lf 131405532717199) (lf 131405532717199)) (node (lf 1949932) (lf 7231979437793722482700) (lf 1949932) (lf 1949932))) (node (node (lf 99516071190661) (lf 12886237248) (lf 99516071190661) (lf 99516071190661)) (node (lf 1499191) (lf 9371765731446508404766) (lf 1499191) (lf 1499191)) (node (lf 5973385241) (lf 130856850292846) (lf 5973385241) (lf 5973385241)) (node (lf 2089211) (lf 9002776801278559600660) (lf 2089211) (lf 2089211))) (node (node (lf 105014166282395) (lf 819734300642885648) (lf 105014166282395) (lf 105014166282395)) (node (lf 1564735) (lf 12214255662) (lf 1564735) (lf 1564735)) (node (lf 1826975) (lf 1062972120760156228) (lf 1826975) (lf 1826975)) (node (lf 3260709) (lf 1098981673909780540) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 548875) (lf 3522869) (lf 7010564478907416199204) (lf 548875)) (node (lf 864779649745617040) (lf 9371810759746200797200) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 140200551833759) (lf 15033172014) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876131) (lf 6272559592575707807752) (lf 1876131) (lf 1876131))) (node (node (lf 110511187370119) (lf 3342703) (lf 8560136024794692288562) (lf 110511187370119)) (node (lf 59926403964965) (lf 100065759117336) (lf 59926403964965) (lf 59926403964965)) (node (lf 1044945627757707400) (lf 8265069192104676802624) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16712016073) (lf 1062937482385784844) (lf 16712016073) (lf 16712016073))) (node (node (lf 711647915559436422) (lf 878307491057238046) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 133602810945683) (lf 1008906378532012060) (lf 133602810945683) (lf 133602810945683)) (node (lf 1745107) (lf 950352989259120652) (lf 1745107) (lf 1745107)) (node (lf 136905641320629) (lf 6567779558648170446862) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12282159251) (lf 15033720928) (lf 12282159251) (lf 12282159251)) (node (lf 35737953558553) (lf 136350046027806) (lf 35737953558553) (lf 35737953558553)) (node (lf 1007709) (lf 950362886608748582) (lf 1007709) (lf 1007709)) (node (lf 3162371) (lf 8560172037099036901396) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3375433) (lf 8560136017098110894116) (lf 7158066364012550996100)) (node (lf 10773348927599370608674) (lf 774702701744455704) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 106115624304800) (lf 9150449850652492824628) (lf 106115624304800) (lf 106115624304800)) (node (lf 7315693637) (lf 8707628889501600137224) (lf 7315693637) (lf 7315693637))) (node (node (lf 2885804043) (lf 3473791) (lf 1044938474622779448) (lf 2885804043)) (node (lf 103915460059277) (lf 116558433779736) (lf 103915460059277) (lf 103915460059277)) (node (lf 59928820162573) (lf 123158724870216) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846250155) (lf 765688906225369100) (lf 16846250155) (lf 16846250155))) (node (node (lf 5435957257) (lf 109964249595950) (lf 5435957257) (lf 5435957257)) (node (lf 33538930286629) (lf 1117009263874179100) (lf 33538930286629) (lf 33538930286629)) (node (lf 8117540287063797563540) (lf 1004396184921784334) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114800375) (lf 8560136005003482988558) (lf 17114800375) (lf 17114800375))) (node (node (lf 720660063086346376) (lf 774698303697944592) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16845873331) (lf 9371765739143089799212) (lf 16845873331) (lf 16845873331)) (node (lf 2056415) (lf 1044957720505810986) (lf 2056415) (lf 2056415)) (node (lf 3293453) (lf 91270202982438) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000375941) (lf 3424597) (lf 8560136018197622521894) (lf 10000375941)) (node (lf 10847144912192639614982) (lf 7526983234382605828120) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111478853765) (lf 139650057355316) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 8560145008904202862600) (lf 1892455) (lf 1892455))) (node (node (lf 80999653353768227677749252) (lf 878288798956634136) (lf 8707746011679214305340) (lf 80999653353768227677749252)) (node (lf 4228243495) (lf 1116979577059786780) (lf 4228243495) (lf 4228243495)) (node (lf 1062970472097464460) (lf 123159530176596) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69826438094895) (lf 76971183112204) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7748434236364146507923) (lf 1008906383028650038) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322573477) (lf 1116979577059917854) (lf 134702322573477) (lf 134702322573477)) (node (lf 2023635) (lf 1062972117538930708) (lf 2023635) (lf 2023635)) (node (lf 8120901689) (lf 7231862348601457147924) (lf 8120901689) (lf 8120901689))) (node (node (lf 10478164998020038606868) (lf 86871082516496) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548349) (lf 116559775957036) (lf 1548349) (lf 1548349)) (node (lf 15101305045) (lf 14965932088) (lf 15101305045) (lf 15101305045)) (node (lf 3440925) (lf 103364830920760) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 7231970447087142141994) (lf 13355835527)) (node (lf 10994466657705893576714) (lf 864774695634190360) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8486430125394151096454) (lf 123157516910646) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196222757368004680) (lf 6936642381429482881036) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 918828891447050372) (lf 98960543219740) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4362444817) (lf 116553870065692) (lf 4362444817) (lf 4362444817)) (node (lf 1071978770998050958) (lf 950352988990685192) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679219) (lf 8707745985290935238668) (lf 7852679219) (lf 7852679219))) (node (node (lf 810731505810817156) (lf 918844288233209928) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339772698647) (lf 7822284265248361283614) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120901705) (lf 950357388916310052) (lf 8120901705) (lf 8120901705)) (node (lf 8523833455) (lf 801722102901522452) (lf 8523833455) (lf 8523833455))) (node (node (lf 105014032031887) (lf 1116971880478523408) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738356146207) (lf 1008911876090232878) (lf 35738356146207) (lf 35738356146207)) (node (lf 123709958095064) (lf 1099005867393450088) (lf 123709958095064) (lf 123709958095064)) (node (lf 3211559) (lf 107762877595716) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3277113) (lf 8707664933691781955620) (lf 1204357)) (node (lf 8265006124671624741008) (lf 8265060158517142978576) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 4362592317) (lf 7084369478396991160372) (lf 4362592317) (lf 4362592317)) (node (lf 1990891) (lf 87970057486344) (lf 1990891) (lf 1990891))) (node (node (lf 110510650499205) (lf 3228021) (lf 8560172053591711318066) (lf 110510650499205)) (node (lf 4094009381) (lf 7822284261949826400280) (lf 4094009381) (lf 4094009381)) (node (lf 1663051) (lf 9150539929242110165056) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 6567779557548658819084) (lf 1925227) (lf 1925227))) (node (node (lf 927828394321764486) (lf 10940039198) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8929043885775664726162) (lf 12885426204) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 1004406080392364044) (lf 1744981) (lf 1744981)) (node (lf 136905641074869) (lf 6936741461720796839950) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 6715326495144419672198) (lf 16644333688) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 66524816023605) (lf 864785690750468140) (lf 66524816023605) (lf 66524816023605)) (node (lf 1007699) (lf 1062972118746890278) (lf 1007699) (lf 1007699)) (node (lf 3285391) (lf 8707908119275567382548) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483101701) (lf 3375437) (lf 8707718976887310499876) (lf 2483101701)) (node (lf 11611185285) (lf 864774695634042904) (lf 11611185285) (lf 11611185285)) (node (lf 1614019) (lf 109963242962996) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 8707664918298619166728) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624254603) (lf 107212047613968) (lf 1098982770468175928) (lf 13624254603)) (node (lf 130304812884133) (lf 9371954879332323426328) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947084) (lf 8265069198701746569292) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1639370194860933164) (lf 765688907835981836) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 88520417992841) (lf 1597486) (lf 88520417992841) (lf 88520417992841)) (node (lf 64325255864357) (lf 1144037459110920220) (lf 64325255864357) (lf 64325255864357)) (node (lf 729159) (lf 1004406080526581774) (lf 729159) (lf 729159)) (node (lf 16577880247) (lf 738678309751390228) (lf 16577880247) (lf 16577880247))) (node (node (lf 972865490711134344) (lf 864770297587531792) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12819259547) (lf 9150485875051465343020) (lf 12819259547) (lf 12819259547)) (node (lf 1728667) (lf 1071979318270083114) (lf 1728667) (lf 1728667)) (node (lf 3522833) (lf 93469226237994) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221666949) (lf 3359063) (lf 1071947978161913894) (lf 13221666949)) (node (lf 1035927981061849222) (lf 9371657641756916432920) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412670172896167502018) (lf 7822284278442500816950) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6912794663) (lf 1071931485487497224) (lf 6912794663) (lf 6912794663))) (node (node (lf 81000834017453136398098436) (lf 878301993096364056) (lf 1071960072789819452) (lf 81000834017453136398098436)) (node (lf 7449600047) (lf 819749693805658140) (lf 7449600047) (lf 7449600047)) (node (lf 44535523106831) (lf 136354475212896) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718439) (lf 1098955282677432332) (lf 17114718439) (lf 17114718439))) (node (node (lf 46731190542357) (lf 1144021519950659638) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702859460757) (lf 7084360459103108497438) (lf 134702859460757) (lf 134702859460757)) (node (lf 2023623) (lf 122606687879206) (lf 2023623) (lf 2023623)) (node (lf 136905708437736) (lf 747678905762365460) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1302559) (lf 7084324422609508073488) (lf 1302559) (lf 1302559)) (node (lf 33538661785629) (lf 139649520484396) (lf 33538661785629) (lf 33538661785629)) (node (lf 1826911) (lf 134155384815672) (lf 1826911) (lf 1826911)) (node (lf 3408159) (lf 127554087092280) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1122313) (lf 3211625) (lf 8781496949281563050026) (lf 1122313)) (node (lf 10994736874783047434250) (lf 7084360455804573614104) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 44535120453641) (lf 139650191573046) (lf 44535120453641) (lf 44535120453641)) (node (lf 1621361843598311496) (lf 8707529812508821061644) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 25840603766799) (lf 109964249595932) (lf 25840603766799) (lf 25840603766799)) (node (lf 1369129474180087824) (lf 819754091852234780) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 53331750412365) (lf 116007604191240) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443662515) (lf 9003074034455920082956) (lf 16443662515) (lf 16443662515))) (node (node (lf 954862087049461892) (lf 13423370312) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015642841255) (lf 9371810767442782191646) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368585) (lf 1004406082002976804) (lf 14564368585) (lf 14564368585)) (node (lf 140204578824383) (lf 855765297222058004) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 8191210140627843072142) (lf 9150395787665754980368) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 69823216672815) (lf 13422362670) (lf 69823216672815) (lf 69823216672815)) (node (lf 123709958062240) (lf 720652915320127496) (lf 123709958062240) (lf 123709958062240)) (node (lf 3326247) (lf 6936723459416915230756) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 90165322645540) (lf 1204359)) (node (lf 352291) (lf 8265069165716397735952) (lf 352291) (lf 352291)) (node (lf 4362575929) (lf 9150404814656219037748) (lf 4362575929) (lf 4362575929)) (node (lf 1990819) (lf 6567779555349635563528) (lf 1990819) (lf 1990819))) (node (node (lf 10268844169) (lf 3252619) (lf 8707908135768241799218) (lf 10268844169)) (node (lf 7315365933) (lf 9150485864056349065240) (lf 7315365933) (lf 7315365933)) (node (lf 13758980235) (lf 9372062987713613070400) (lf 13758980235) (lf 13758980235)) (node (lf 7449960491) (lf 7231862344203410636812) (lf 7449960491) (lf 7449960491))) (node (node (lf 1140973581) (lf 1008900885470511148) (lf 1140973581) (lf 1140973581)) (node (lf 31339638579221) (lf 13422362652) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400632852) (lf 1062972117002059788) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1117027414004367540) (lf 8560090969007209201678) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 10330573011789929414664) (lf 17047249022) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11511308769138242404404) (lf 1144008871808188460) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1007643) (lf 122606955462698) (lf 1007643) (lf 1007643)) (node (lf 3547567) (lf 90170691354660) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3359055) (lf 9003074047650059616292) (lf 4630618117)) (node (lf 99517413499013) (lf 954846689523630104) (lf 99517413499013) (lf 99517413499013)) (node (lf 46734412161093) (lf 9150539922645040398388) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 74772159856648) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476885643) (lf 900827137522073616) (lf 1099005860212703288) (lf 11476885643)) (node (lf 1062952877763674276) (lf 86864505847836) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130305886871693) (lf 123158993305676) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726093) (lf 9002776796880513089548) (lf 15906726093) (lf 15906726093))) (node (node (lf 87970662170764) (lf 1008905283517022260) (lf 87970662170764) (lf 87970662170764)) (node (lf 64325524299797) (lf 6715389548831227346974) (lf 64325524299797) (lf 64325524299797)) (node (lf 974871) (lf 1062972117136277518) (lf 974871) (lf 974871)) (node (lf 9372063017957968363702) (lf 846764700808478740) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10671579283) (lf 1116971880478375952) (lf 10671579283) (lf 10671579283)) (node (lf 12013887643) (lf 112161729380396) (lf 12013887643) (lf 12013887643)) (node (lf 9224371956932425629850) (lf 1004406082942500914) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326229) (lf 93469226434602) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1006706695) (lf 3359067) (lf 7231925411090868355114) (lf 1006706695)) (node (lf 15637717129) (lf 7600833261072361553944) (lf 15637717129) (lf 15637717129)) (node (lf 8412670172895966150788) (lf 9150485880549023481910) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257831) (lf 6936615359831718608908) (lf 15638257831) (lf 15638257831))) (node (node (lf 95117487743109) (lf 918841536568459288) (lf 8560172060188781084734) (lf 95117487743109)) (node (lf 61026049810471) (lf 1116987273641295900) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644900102929465358) (lf 122608163643452) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040960233) (lf 8560136003903971360780) (lf 16040960233) (lf 16040960233))) (node (node (lf 83418980840616371454885892) (lf 954870336271843392) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1098981675319574676) (lf 9371756724247253647390) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1777753) (lf 14966587448) (lf 1777753) (lf 1777753)) (node (lf 136905574121688) (lf 6936741465019331723284) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 10551960982613777367054) (lf 9150359758868735950864) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953559213) (lf 1116991671687872558) (lf 12953559213) (lf 12953559213)) (node (lf 778271) (lf 1062965523153518652) (lf 778271) (lf 778271)) (node (lf 3522847) (lf 882808891795603516) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9740205138888510980100) (lf 3178861) (lf 8707908131370195288106) (lf 9740205138888510980100)) (node (lf 1053936882281627786) (lf 7822230218754297856024) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 57729259970569) (lf 8265042170506912530496) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908967) (lf 765699906978791436) (lf 1908967) (lf 1908967))) (node (node (lf 81605370723237347941498886) (lf 123156241842204) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11289650596080848748562) (lf 927840484519739420) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 53331750412305) (lf 1071979315988381704) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007157) (lf 9002677718788222386190) (lf 2007157) (lf 2007157))) (node (node (lf 3691192343) (lf 954875284275494988) (lf 3691192343) (lf 3691192343)) (node (lf 1107989974220161190) (lf 9150503881753393463326) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16711950553) (lf 1062965521542905892) (lf 16711950553) (lf 16711950553)) (node (lf 1148555359906676926) (lf 1062930883168108564) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 123705863954585) (lf 100065222246416) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575583) (lf 13690830894) (lf 12953575583) (lf 12953575583)) (node (lf 876647) (lf 6936606350433440595976) (lf 876647) (lf 876647)) (node (lf 3178801) (lf 6936741473815424745508) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 155653) (lf 3162419) (lf 9002776810074652622884) (lf 155653)) (node (lf 123705863905425) (lf 8265006115321614434320) (lf 123705863905425) (lf 123705863905425)) (node (lf 12819292319) (lf 1117009263874179118) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 6936615357632695353352) (lf 1925349) (lf 1925349))) (node (node (lf 9731907719) (lf 3162479) (lf 1062947375842525234) (lf 9731907719)) (node (lf 7315234859) (lf 7084369463003828371480) (lf 7315234859) (lf 7315234859)) (node (lf 128106595131529) (lf 9150503900445091135552) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241481) (lf 882793497290637324) (lf 15638241481) (lf 15638241481))) (node (node (lf 113810124972175) (lf 139651063988252) (lf 113810124972175) (lf 113810124972175)) (node (lf 133602945179827) (lf 864791188308672540) (lf 133602945179827) (lf 133602945179827)) (node (lf 12396576851988690042896) (lf 950349690724188172) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 13724904574675183108148) (lf 855771899660582926) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10268893319) (lf 14228676692) (lf 10268893319) (lf 10268893319)) (node (lf 35737953558581) (lf 116558836432926) (lf 35737953558581) (lf 35737953558581)) (node (lf 9150593986187708924056) (lf 950352991003951142) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 8523620417) (lf 9002857866071852417044) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 1597579) (lf 3260741) (lf 7010609514903689986084) (lf 1597579)) (node (lf 1466531) (lf 9371954874934276915216) (lf 1466531) (lf 1466531)) (node (lf 106115624304800) (lf 7600923348458071916596) (lf 106115624304800) (lf 106115624304800)) (node (lf 7047258181) (lf 6567806576947399835656) (lf 7047258181) (lf 7047258181))) (node (node (lf 1138699) (lf 3416479) (lf 855787287454646328) (lf 1138699)) (node (lf 103915460059301) (lf 113259898847256) (lf 103915460059301) (lf 103915460059301)) (node (lf 42336231399437) (lf 113263120072776) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846282987) (lf 6272640659568023879692) (lf 16846282987) (lf 16846282987))) (node (node (lf 1140957193) (lf 107214463729710) (lf 1140957193) (lf 1140957193)) (node (lf 29140480991253) (lf 954876376337989660) (lf 29140480991253) (lf 29140480991253)) (node (lf 134705007206549) (lf 1004392886386851854) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121147447) (lf 78070694739982) (lf 8121147447) (lf 8121147447))) (node (node (lf 88520954929289) (lf 9150269686876188377104) (lf 88520954929289) (lf 88520954929289)) (node (lf 16845889725) (lf 7600878308063751618604) (lf 16845889725) (lf 16845889725)) (node (lf 2056413) (lf 1004410480452206634) (lf 2056413) (lf 2056413)) (node (lf 3326217) (lf 1062939682751217700) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000343173) (lf 3211601) (lf 7010609516003201613862) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 6715326495137909162008) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125907840344261) (lf 9371954894725486215220) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547813) (lf 8781496930589865377800) (lf 16443547813) (lf 16443547813))) (node (node (lf 42333143965709) (lf 1144021517400522768) (lf 9002866895261339729980) (lf 42333143965709)) (node (lf 4228243499) (lf 927828389891653660) (lf 4228243499) (lf 4228243499)) (node (lf 1062970472097464516) (lf 136353267253326) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15906480301) (lf 9002812825677532119052) (lf 15906480301) (lf 15906480301))) (node (node (lf 10134659219) (lf 900827140072210486) (lf 10134659219) (lf 10134659219)) (node (lf 103915996995733) (lf 819741997224280094) (lf 103915996995733) (lf 103915996995733)) (node (lf 2023641) (lf 1004410478975811604) (lf 2023641) (lf 2023641)) (node (lf 8121131065) (lf 6567779561946705330196) (lf 8121131065) (lf 8121131065))) (node (node (lf 33537050976269) (lf 6715326490739862650896) (lf 33537050976269) (lf 33537050976269)) (node (lf 1126004373065121946) (lf 113261241024556) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 6241820749) (lf 116011093688376) (lf 6241820749) (lf 6241820749)) (node (lf 3522841) (lf 97867272749106) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11208302727) (lf 3408225) (lf 1062942977796014122) (lf 11208302727)) (node (lf 15570616456) (lf 9371720692151699734552) (lf 15570616456) (lf 15570616456)) (node (lf 13490512007) (lf 113261912113206) (lf 13490512007) (lf 13490512007)) (node (lf 15503777959) (lf 6272559594774731063308) (lf 15503777959) (lf 15503777959))) (node (node (lf 918813498284261508) (lf 1144021517937393688) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4362461229) (lf 109955994992668) (lf 4362461229) (lf 4362461229)) (node (lf 131405532684431) (lf 122606285029384) (lf 131405532684431) (lf 131405532684431)) (node (lf 1949928) (lf 855760900383555596) (lf 1949928) (lf 1949928))) (node (node (lf 117108257235077) (lf 13087801408) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638441930803) (lf 7379562407478526738462) (lf 34638441930803) (lf 34638441930803)) (node (lf 6510288969) (lf 1004393987374891044) (lf 6510288969) (lf 6510288969)) (node (lf 2056435) (lf 801722101290909716) (lf 2056435) (lf 2056435))) (node (node (lf 88521357582479) (lf 864770297587679248) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738356211759) (lf 900825483422728238) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843297) (lf 1099000917779185732) (lf 1843297) (lf 1843297)) (node (lf 3309861) (lf 104464342712382) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 7231925407792333471780) (lf 77978150488493595035746308)) (node (lf 1008894837821472912) (lf 7527172381168909221904) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1144019871287656606) (lf 1144037459110920238) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1925351) (lf 666607517010395144) (lf 1925351) (lf 1925351))) (node (node (lf 13490004103) (lf 3482023) (lf 8707709977384637136946) (lf 13490004103)) (node (lf 33538124898317) (lf 7379562404179991855128) (lf 33538124898317) (lf 33538124898317)) (node (lf 8560262138234951729288) (lf 9150512907644345892928) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 2040041) (lf 1071944681640542220) (lf 2040041) (lf 2040041))) (node (node (lf 7600770206283894702214) (lf 900827138461597726) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12282388627) (lf 12214255644) (lf 12282388627) (lf 12282388627)) (node (lf 1728707) (lf 1004396184787566604) (lf 1728707) (lf 1728707)) (node (lf 134706483601589) (lf 6936714440123032567822) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10671546503) (lf 15033172035) (lf 10671546503) (lf 10671546503)) (node (lf 66524816023607) (lf 139648580960286) (lf 66524816023607) (lf 66524816023607)) (node (lf 761883) (lf 1004406082137194534) (lf 761883) (lf 761883)) (node (lf 3187075) (lf 8707745989688981749780) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 3408201) (lf 8707709969688055742500) (lf 1089541)) (node (lf 10773348923200854310916) (lf 83565970948120) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953567392) (lf 105565196386356) (lf 12953567392) (lf 12953567392)) (node (lf 7315693605) (lf 7231925392399170682888) (lf 7315693605) (lf 7315693605))) (node (node (lf 9597722763) (lf 3506559) (lf 1062952873400696888) (lf 9597722763)) (node (lf 130304812884139) (lf 9371900836136794882072) (lf 130304812884139) (lf 130304812884139)) (node (lf 59928551661581) (lf 136352864600136) (lf 59928551661581) (lf 59928551661581)) (node (lf 15772246187) (lf 6936741460621285212172) (lf 15772246187) (lf 15772246187))) (node (node (lf 10035389073414974177288) (lf 112163272884270) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 33538930286613) (lf 14227767324) (lf 33538930286613) (lf 33538930286613)) (node (lf 9003002018649834406036) (lf 1004400582968360974) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130791) (lf 8781496933888400261134) (lf 16712130791) (lf 16712130791))) (node (node (lf 7969714099905612644488) (lf 79167924437008) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12684976283) (lf 105564659515436) (lf 12684976283) (lf 12684976283)) (node (lf 1826971) (lf 1062965521945559082) (lf 1826971) (lf 1826971)) (node (lf 3162383) (lf 846768000148668454) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074117765) (lf 3473749) (lf 8707709970787567370278) (lf 11074117765)) (node (lf 12282290311) (lf 7600770210677578252312) (lf 12282290311) (lf 12282290311)) (node (lf 125908377247941) (lf 7379562420672666271798) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449944167) (lf 882780299124572168) (lf 7449944167) (lf 7449944167))) (node (node (lf 81000833945388945089052676) (lf 774708756306296856) (lf 8781532987974186729532) (lf 81000833945388945089052676)) (node (lf 3154436111) (lf 10603446300) (lf 3154436111) (lf 3154436111)) (node (lf 8707854107422429315212) (lf 9371954912317672259668) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503584176538450182190) (lf 1044912086343680012) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1220629) (lf 1008913531129298998) (lf 1220629) (lf 1220629)) (node (lf 134702322573461) (lf 10603577374) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728663) (lf 1098994317488193556) (lf 1728663) (lf 1728663)) (node (lf 113643491687329514818043960) (lf 738671708118220820) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10478164998020038606860) (lf 9371657637358869921808) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 35738221977645) (lf 9371900847131911159852) (lf 35738221977645) (lf 35738221977645)) (node (lf 15101305037) (lf 129756532932664) (lf 15101305037) (lf 15101305037)) (node (lf 3473693) (lf 104464342564920) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208417415) (lf 3539297) (lf 846770193803214890) (lf 11208417415)) (node (lf 10994736874783114616866) (lf 954846689523777560) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 1646665) (lf 9371954895824997842998) (lf 1646665) (lf 1646665)) (node (lf 1621361843598311524) (lf 7010429357724455305228) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 918828891648401540) (lf 100066497314844) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1369129474180087824) (lf 136347495284764) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 1071978770998018190) (lf 1004396184519131144) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8255332403) (lf 8781532961585907662860) (lf 8255332403) (lf 8255332403))) (node (node (lf 954846693886673028) (lf 927851487487967304) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93696104730989123407855638) (lf 8265006123018195828766) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973286937) (lf 1004400584444756004) (lf 5973286937) (lf 5973286937)) (node (lf 8523800639) (lf 8707664924895688933396) (lf 8523800639) (lf 8523800639))) (node (node (lf 8191075032088930599054) (lf 9664053264) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823350956079) (lf 1116998268757737518) (lf 69823350956079) (lf 69823350956079)) (node (lf 1013431976714764448) (lf 1099008066416705644) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227943) (lf 134151156957264) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335429) (lf 3178813) (lf 8781451909986754379812) (lf 1335429)) (node (lf 1008911880453030032) (lf 9150503874056812068880) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 4362592313) (lf 7527091336166825705524) (lf 4362592313) (lf 4362592313)) (node (lf 1925315) (lf 87970057682952) (lf 1925315) (lf 1925315))) (node (node (lf 10268778629) (lf 3277173) (lf 8707746006181656166450) (lf 10268778629)) (node (lf 3020201997) (lf 9150449835259330035736) (lf 3020201997) (lf 3020201997)) (node (lf 5302231115) (lf 116561118134336) (lf 5302231115) (lf 5302231115)) (node (lf 7449976939) (lf 738667308461096972) (lf 7449976939) (lf 7449976939))) (node (node (lf 927828394254614662) (lf 13087522846) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1482805) (lf 954873077803057180) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 1004410478438940684) (lf 64327135043605) (lf 64327135043605)) (node (lf 134705544077493) (lf 765690007347609614) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1253401) (lf 16644595832) (lf 1253401) (lf 1253401)) (node (lf 66524279119897) (lf 927836086473179180) (lf 66524279119897) (lf 66524279119897)) (node (lf 679963) (lf 1071979318001647654) (lf 679963) (lf 679963)) (node (lf 3293443) (lf 9003074038853966594068) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3391821) (lf 1098968476817162276) (lf 4630585349)) (node (lf 15369347237) (lf 900803493189877784) (lf 15369347237) (lf 15369347237)) (node (lf 1630403) (lf 9150503893848021368884) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 8781451894593591590920) (lf 15906709733) (lf 15906709733))) (node (node (lf 10403045515) (lf 107212047761424) (lf 107757508788280) (lf 10403045515)) (node (lf 130303739076749) (lf 136349643374616) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939107644646129676) (lf 9150512914241415659596) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13429720636300764741676) (lf 8560054939110678544396) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 88520417976457) (lf 139651063988270) (lf 88520417976457) (lf 88520417976457)) (node (lf 64325255864341) (lf 16643981340) (lf 64325255864341) (lf 64325255864341)) (node (lf 729111) (lf 1004407180038225934) (lf 729111) (lf 729111)) (node (lf 17114783975) (lf 765699907515662356) (lf 17114783975) (lf 17114783975))) (node (node (lf 972865490711117960) (lf 918813493921284112) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 16845889715) (lf 109962706092076) (lf 16845889715) (lf 16845889715)) (node (lf 2056395) (lf 1098994318964588586) (lf 2056395) (lf 2056395)) (node (lf 3178773) (lf 846770199171924010) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221798021) (lf 3424599) (lf 9003083055948826001446) (lf 13221798021)) (node (lf 11208532105) (lf 6641602569237720039448) (lf 11208532105) (lf 11208532105)) (node (lf 7822338331541218279556) (lf 8265006136212335362102) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040927463) (lf 1098953083654373384) (lf 16040927463) (lf 16040927463))) (node (node (lf 95117487743115) (lf 864780748853870616) (lf 9003056046445689634876) (lf 95117487743115)) (node (lf 7449468943) (lf 918828887084204060) (lf 7449468943) (lf 7449468943)) (node (lf 61028331806735) (lf 9372063005305799114848) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040911055) (lf 7010609501709550452748) (lf 16040911055) (lf 16040911055))) (node (node (lf 46732801155093) (lf 900827140743299136) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322458773) (lf 7527082316872943042590) (lf 134702322458773) (lf 134702322458773)) (node (lf 1630359) (lf 116009886548010) (lf 1630359) (lf 1630359)) (node (lf 136905708437720) (lf 6936723450620822208532) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10551960965571011592206) (lf 7379472327789397770256) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11658630518499183001628) (lf 819754091852234798) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 794719) (lf 1004407183125233724) (lf 794719) (lf 794719)) (node (lf 3440927) (lf 129753110380600) (lf 3440927) (lf 3440927)))) (node (node (node (lf 40133852274697) (lf 3228009) (lf 9002857878166480322602) (lf 40133852274697)) (node (lf 11611234443) (lf 7379508360984463310872) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874309) (lf 7527172407557188288576) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621361843598295112) (lf 8781316788803793485836) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 43432789811215) (lf 112163272884252) (lf 43432789811215) (lf 43432789811215)) (node (lf 167130062766096) (lf 864790088797028380) (lf 167130062766096) (lf 167130062766096)) (node (lf 44535523155985) (lf 122604673957896) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846348531) (lf 6051198666989325418510) (lf 16846348531) (lf 16846348531))) (node (node (lf 954862087250813060) (lf 1144024267454660680) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 105015642742935) (lf 9150485867354883948574) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885013) (lf 1004407181514620964) (lf 16711885013) (lf 16711885013)) (node (lf 140204310388927) (lf 882786895388934164) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 8191210140077751713934) (lf 98965710602256) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823216672799) (lf 927853678659469358) (lf 69823216672799) (lf 69823216672799)) (node (lf 843877) (lf 6272523563778688778248) (lf 843877) (lf 843877)) (node (lf 3162411) (lf 9002758795676143108132) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 1044925280483213348) (lf 1335431)) (node (lf 417827) (lf 9150512881256066826256) (lf 417827) (lf 417827)) (node (lf 4362575929) (lf 100067638165556) (lf 4362575929) (lf 4362575929)) (node (lf 8929278100447367282850) (lf 6936714436824497684488) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110511187435657) (lf 3424633) (lf 8781695112063214223410) (lf 110511187435657)) (node (lf 7315234829) (lf 109961363914776) (lf 7315234829) (lf 7315234829)) (node (lf 15772278987) (lf 139650862661696) (lf 15772278987) (lf 15772278987)) (node (lf 16040960235) (lf 8560027917512914272268) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361898509) (lf 1008913530458210348) (lf 44531361898509) (lf 44531361898509)) (node (lf 64325255864371) (lf 927853678659469340) (lf 64325255864371) (lf 64325255864371)) (node (lf 134705007239381) (lf 1071979316256817164) (lf 134705007239381) (lf 134705007239381)) (node (lf 9150688575524852891828) (lf 8707664921597154050062) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10330573028832560988180) (lf 5829855753602429288464) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11511308769138242387992) (lf 7084360466799689891884) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 104576584825608356753915930) (lf 950362886877184042) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3178761) (lf 846766900637040676) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483200005) (lf 3408207) (lf 9003083054849314373668) (lf 2483200005)) (node (lf 125906229502117) (lf 10200776728) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 116560312827956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 7231970428395444469768) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624500363) (lf 918841536031588368) (lf 1099008059235991608) (lf 13624500363)) (node (lf 1062944631225090188) (lf 810734797835190300) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306960629957) (lf 136353133035596) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726061) (lf 801717703244398604) (lf 15906726061) (lf 15906726061))) (node (node (lf 87970662170760) (lf 1116991674574110772) (lf 87970662170760) (lf 87970662170760)) (node (lf 64324987297813) (lf 7600833264370896437278) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038938879508502) (lf 1071979316391034894) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2039929) (lf 855771900063236116) (lf 2039929) (lf 2039929))) (node (node (lf 10671579275) (lf 9663905808) (lf 10671579275) (lf 10671579275)) (node (lf 16845791403) (lf 9371864818334892130348) (lf 16845791403) (lf 16845791403)) (node (lf 1810525) (lf 1004410480989077554) (lf 1810525) (lf 1810525)) (node (lf 3375385) (lf 1044928582776586282) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2617319431) (lf 3391835) (lf 8560090984400371990570) (lf 2617319431)) (node (lf 11141415048) (lf 7822194189957278826520) (lf 11141415048) (lf 11141415048)) (node (lf 1630279) (lf 109963377180726) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 639588118269378572) (lf 16577847527) (lf 16577847527))) (node (node (lf 112709673787525) (lf 954870333587488792) (lf 1044939574134571070) (lf 112709673787525)) (node (lf 61027123585067) (lf 11543085084) (lf 61027123585067) (lf 61027123585067)) (node (lf 100949364644900102929432590) (lf 630578720192692232) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15973843176) (lf 8707709956493916209164) (lf 15973843176) (lf 15973843176))) (node (node (lf 99516071190675) (lf 1008911880586788928) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098977826827436180) (lf 7084369466302363254814) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510288981) (lf 122608164274236) (lf 6510288981) (lf 6510288981)) (node (lf 8523833451) (lf 7231889370199221420052) (lf 8523833451) (lf 8523833451))) (node (node (lf 86441664369572064459407374) (lf 94567664025616) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12685058221) (lf 12080021550) (lf 12685058221) (lf 12685058221)) (node (lf 1843423) (lf 1062972120223285308) (lf 1843423) (lf 1843423)) (node (lf 3178789) (lf 103364831084604) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740205143286557491204) (lf 3195245) (lf 9003074050948594499626) (lf 9740205143286557491204)) (node (lf 1417261) (lf 8264952076524132401176) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 9150485886046581620800) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835915977) (lf 801728703997820940) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 87420906365067) (lf 123158389325852) (lf 87420906365067) (lf 87420906365067)) (node (lf 11289920813158069854242) (lf 954862082686615580) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 53331750395977) (lf 1099000913752653832) (lf 53331750395977) (lf 53331750395977)) (node (lf 66528306045013) (lf 747685508603494414) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 2080563207) (lf 13691805772) (lf 2080563207) (lf 2080563207)) (node (lf 1107989974220161174) (lf 112160789856286) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101272217) (lf 1062972118612672548) (lf 15101272217) (lf 15101272217)) (node (lf 1148553160883421374) (lf 1098959680723943444) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 106113677910161) (lf 9371765723749927010320) (lf 106113677910161) (lf 106113677910161)) (node (lf 17114341567) (lf 1008919572671741998) (lf 17114341567) (lf 17114341567)) (node (lf 942183) (lf 7231754255613330292744) (lf 942183) (lf 942183)) (node (lf 3211569) (lf 7010528450110397169700) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 90119) (lf 3227955) (lf 801730897383931940) (lf 90119)) (node (lf 123708011454617) (lf 9150449830861283524624) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114325175) (lf 14227767342) (lf 17114325175) (lf 17114325175)) (node (lf 1990885) (lf 639585919246123016) (lf 1990885) (lf 1990885))) (node (node (lf 110510650499207) (lf 3244399) (lf 1098976173398360114) (lf 110510650499207)) (node (lf 33538124898341) (lf 7379517368183718068248) (lf 33538124898341) (lf 33538124898341)) (node (lf 1044953874296258756) (lf 112163071557696) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1908965) (lf 87970326118412) (lf 1908965) (lf 1908965))) (node (node (lf 113810124955787) (lf 107212987285534) (lf 113810124955787) (lf 113810124955787)) (node (lf 12148170899) (lf 918834384642424860) (lf 12148170899) (lf 12148170899)) (node (lf 12396644407632368042000) (lf 1004392886252634124) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 13724918087123332661300) (lf 87970460336142) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 12282175639) (lf 1144030866671910996) (lf 12282175639) (lf 12282175639)) (node (lf 31339772813337) (lf 123155906297886) (lf 31339772813337) (lf 31339772813337)) (node (lf 761939) (lf 1004396186532397094) (lf 761939) (lf 761939)) (node (lf 8120967233) (lf 9002866873271107174420) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 1335443) (lf 3293509) (lf 7231970443788607258660) (lf 1335443)) (node (lf 1351717) (lf 136349106503696) (lf 1351717) (lf 1351717)) (node (lf 12953567420) (lf 7822284277342989189172) (lf 12953567420) (lf 12953567420)) (node (lf 7047258149) (lf 6936741458422261956616) (lf 7047258149) (lf 7047258149))) (node (node (lf 1006739467) (lf 3359103) (lf 882808885621522488) (lf 1006739467)) (node (lf 95119232770189) (lf 8265096191712208519192) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162629) (lf 8265096218100487585864) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 6936723446222775697420) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361882121) (lf 107214597963822) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987412517) (lf 1117005965339246620) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470204565) (lf 1004393985898496014) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523800631) (lf 7231970431693979353102) (lf 8523800631) (lf 8523800631))) (node (node (lf 88520954912905) (lf 83572547584016) (lf 88520954912905) (lf 88520954912905)) (node (lf 12685041835) (lf 7822239236948668891180) (lf 12685041835) (lf 12685041835)) (node (lf 1810587) (lf 116009885892650) (lf 1810587) (lf 1810587)) (node (lf 3195149) (lf 1098968479770247204) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074084997) (lf 3375445) (lf 7231970444888118886438) (lf 11074084997)) (node (lf 10847144912193109418018) (lf 7084261376612771282968) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 112713432342661) (lf 136351522422836) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369543845) (lf 7231979435594699227144) (lf 15369543845) (lf 15369543845))) (node (node (lf 42334217707533) (lf 107212584484888) (lf 882808886426894396) (lf 42334217707533)) (node (lf 3154468879) (lf 954849988058529820) (lf 3154468879) (lf 3154468879)) (node (lf 990904631520952460) (lf 139651802185806) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1067481769849749676) (lf 846753699786588172) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10403094675) (lf 918841538581725238) (lf 10403094675) (lf 10403094675)) (node (lf 134702859460787) (lf 864777994169073694) (lf 134702859460787) (lf 134702859460787)) (node (lf 1777815) (lf 1044951121959649300) (lf 1777815) (lf 1777815)) (node (lf 66528306077753) (lf 738671706507608084) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10478020865789331144716) (lf 7084261372214724771856) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1126003272882405530) (lf 8265096202707324796972) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 6241820701) (lf 122608163455032) (lf 6241820701) (lf 6241820701)) (node (lf 3375389) (lf 97867272945714) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10134610055) (lf 3440993) (lf 1098971775351849002) (lf 10134610055)) (node (lf 15570600072) (lf 810731499300438040) (lf 15570600072) (lf 15570600072)) (node (lf 15503843527) (lf 116560447045686) (lf 15503843527) (lf 15503843527)) (node (lf 9076870068535266164902) (lf 6567707499954620760076) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7527046280383705464964) (lf 107212987154460) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3154485265) (lf 112155286683676) (lf 3154485265) (lf 3154485265)) (node (lf 1071978770998051014) (lf 1004392885984198664) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1933544) (lf 8707718963693170966540) (lf 1933544) (lf 1933544))) (node (node (lf 117110136316053) (lf 1144019869408149568) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772796967) (lf 7527136360068471586846) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120967257) (lf 950352990869733412) (lf 8120967257) (lf 8120967257)) (node (lf 2056427) (lf 6936777493816350752788) (lf 2056427) (lf 2056427))) (node (node (lf 105014166282391) (lf 900799095143514128) (lf 105014166282391) (lf 105014166282391)) (node (lf 35738356211743) (lf 918839882200645678) (lf 35738356211743) (lf 35738356211743)) (node (lf 12986944728738600517712) (lf 1062977070374420584) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326245) (lf 1062953976402378814) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 801730898994544676) (lf 1106053)) (node (lf 1008911880453079192) (lf 9150485859658302554128) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1581121) (lf 16643981358) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 8707529810309797806088) (lf 1990887) (lf 1990887))) (node (node (lf 84122371432581) (lf 3178869) (lf 9002857882564526833714) (lf 84122371432581)) (node (lf 59927477723179) (lf 7527136356769936703512) (lf 59927477723179) (lf 59927477723179)) (node (lf 1044953874296258696) (lf 113262583201856) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1908937) (lf 1098966279404814348) (lf 1908937) (lf 1908937))) (node (node (lf 927820697673220230) (lf 918841536971112478) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 16308953267) (lf 918839882200645660) (lf 16308953267) (lf 16308953267)) (node (lf 1990867) (lf 116007872430092) (lf 1990867) (lf 1990867)) (node (lf 136905641205973) (lf 747675607227482126) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12282224791) (lf 15033983072) (lf 12282224791) (lf 12282224791)) (node (lf 66524279136281) (lf 810742494416715820) (lf 66524279136281) (lf 66524279136281)) (node (lf 778267) (lf 1004407181648838694) (lf 778267) (lf 778267)) (node (lf 3219847) (lf 9002893894868871446548) (lf 3219847) (lf 3219847)))) (node (node (node (lf 872488965) (lf 3424585) (lf 8781496945983028166692) (lf 872488965)) (node (lf 10773348927598900822020) (lf 810731499300290584) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953551008) (lf 9371810779537410097204) (lf 12953551008) (lf 12953551008)) (node (lf 7852564549) (lf 801715505831755784) (lf 7852564549) (lf 7852564549))) (node (node (lf 10403029131) (lf 3244417) (lf 1098981670956531768) (lf 10403029131)) (node (lf 130303739125901) (lf 9150593950447406153752) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114947140) (lf 9372062992111659581512) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9224444023324234301610) (lf 7010528436916257636364) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 79724190736521) (lf 123158389325870) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325524332597) (lf 1144030862041055260) (lf 64325524332597) (lf 64325524332597)) (node (lf 9002984002601856041108) (lf 122605076414478) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712130743) (lf 855761999895183374) (lf 16712130743) (lf 16712130743))) (node (node (lf 972865490711134356) (lf 810727101253779472) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 16845873323) (lf 7600959372857044434988) (lf 16845873323) (lf 16845873323)) (node (lf 1728715) (lf 1062972119015325738) (lf 1728715) (lf 1728715)) (node (lf 3211535) (lf 1071947981517602854) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221601413) (lf 3490133) (lf 8781496947082539794470) (lf 13221601413)) (node (lf 15503646887) (lf 9150296712871999160344) (lf 15503646887) (lf 15503646887)) (node (lf 117111747289221) (lf 7527136373262611120182) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274535) (lf 1044909887320621064) (lf 7047274535) (lf 7047274535))) (node (node (lf 81000834017446539126980612) (lf 107212584632344) (lf 1044938474622943292) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 1144001175226662940) (lf 7449468967) (lf 7449468967)) (node (lf 1062970472097415308) (lf 136353669906516) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 17114718443) (lf 1062926485121597452) (lf 17114718443) (lf 17114718443))) (node (node (lf 46730922074131) (lf 12215148598) (lf 46730922074131) (lf 46730922074131)) (node (lf 103915996881045) (lf 1144001175226794014) (lf 103915996881045) (lf 103915996881045)) (node (lf 2023647) (lf 1099000914557960212) (lf 2023647) (lf 2023647)) (node (lf 136905775554793) (lf 8707601874500905631764) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 85837127663780156267462668) (lf 774698303832293392) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35738221977629) (lf 123156845821996) (lf 35738221977629) (lf 35738221977629)) (node (lf 14832804045) (lf 129757338239032) (lf 14832804045) (lf 14832804045)) (node (lf 3522845) (lf 107762877497400) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13356032135) (lf 3162467) (lf 8560136020396645777450) (lf 13356032135)) (node (lf 90068884478223274941366282) (lf 10200924184) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120453701) (lf 136351656640566) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621353597059760200) (lf 7231790286609372577804) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1171471) (lf 107214597963804) (lf 1171471) (lf 1171471)) (node (lf 167130062766124) (lf 376860) (lf 167130062766124) (lf 167130062766124)) (node (lf 8781650092016033906830) (lf 1004400582565707784) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577896691) (lf 1044912086343876620) (lf 16577896691) (lf 16577896691))) (node (node (lf 954862087250813074) (lf 954873085252239432) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 93696104703966975552176150) (lf 9150449838557864919070) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8120901657) (lf 122606552809508) (lf 8120901657) (lf 8120901657)) (node (lf 8523735103) (lf 9002812830075578630164) (lf 8523735103) (lf 8523735103))) (node (node (lf 8191210140627843104918) (lf 1143993478645399568) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823350956063) (lf 12885426222) (lf 69823350956063) (lf 69823350956063)) (node (lf 1013431976714764448) (lf 5239505895649074839560) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3260711) (lf 1099005863165591656) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1597573) (lf 3244349) (lf 9002812838871671652388) (lf 1597573)) (node (lf 303139) (lf 112159850332176) (lf 303139) (lf 303139)) (node (lf 4362592313) (lf 7822239241346715402292) (lf 4362592313) (lf 4362592313)) (node (lf 1925283) (lf 1098966279136378888) (lf 1925283) (lf 1925283))) (node (node (lf 110511187370117) (lf 3309941) (lf 1044932977064804402) (lf 110511187370117)) (node (lf 7315234853) (lf 105563317338136) (lf 7315234853) (lf 7315234853)) (node (lf 13893214411) (lf 123158187999296) (lf 13893214411) (lf 13893214411)) (node (lf 7315742763) (lf 6936714439023520940044) (lf 7315742763) (lf 7315742763))) (node (node (lf 1187857) (lf 810742501865848876) (lf 1187857) (lf 1187857)) (node (lf 33538930286643) (lf 1008916274136809500) (lf 33538930286643) (lf 33538930286643)) (node (lf 102762974726248130400632900) (lf 1044957718492545036) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1117027414004498644) (lf 8707628892800135020558) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 31337759285257) (lf 1144050655733727352) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524816023577) (lf 1116987273641312300) (lf 66524816023577) (lf 66524816023577)) (node (lf 1007691) (lf 950357389318963242) (lf 1007691) (lf 1007691)) (node (lf 3318163) (lf 765702107344224292) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 3440973) (lf 8781695104366632828964) (lf 1409392645)) (node (lf 12148056197) (lf 918817891967795224) (lf 12148056197) (lf 12148056197)) (node (lf 1663171) (lf 112162266251316) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 9002812823478508863496) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476787339) (lf 878301992559493136) (lf 1044942872669356088) (lf 11476787339)) (node (lf 130304812884109) (lf 9372062965723380514840) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886871749) (lf 113263388508236) (lf 130305886871749) (lf 130305886871749)) (node (lf 1639370194860736556) (lf 8707628891700623392780) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 720655664502898824) (lf 864790095440904244) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 33538661720085) (lf 17046683676) (lf 33538661720085) (lf 33538661720085)) (node (lf 680007) (lf 122605076611086) (lf 680007) (lf 680007)) (node (lf 17114783927) (lf 801728704534691860) (lf 17114783927) (lf 17114783927))) (node (node (lf 1269787) (lf 927820693310242832) (lf 1269787) (lf 1269787)) (node (lf 12819194011) (lf 7822338316140471222316) (lf 12819194011) (lf 12819194011)) (node (lf 1663131) (lf 1099000916034355242) (lf 1663131) (lf 1663131)) (node (lf 3277077) (lf 855777398426681386) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7231862348606289805445) (lf 3473751) (lf 801734195918815274) (lf 7231862348606289805445)) (node (lf 15637733541) (lf 6715389545532692463640) (lf 15637733541) (lf 15637733541)) (node (lf 8412634141899923931268) (lf 9150449851752004452406) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577798375) (lf 720654015100207116) (lf 16577798375) (lf 16577798375))) (node (node (lf 112709673787531) (lf 878307490654584856) (lf 9003074060844199149628) (lf 112709673787531)) (node (lf 34637770743847) (lf 927836086473162780) (lf 34637770743847) (lf 34637770743847)) (node (lf 100949364644900102929465414) (lf 139653010145376) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718415) (lf 7231970430594467725324) (lf 17114718415) (lf 17114718415))) (node (node (lf 46732801187861) (lf 918841539252813888) (lf 46732801187861) (lf 46732801187861)) (node (lf 846776247694688404) (lf 9150395795362336374814) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 2023575) (lf 122606956314666) (lf 2023575) (lf 2023575)) (node (lf 1121531563521933528) (lf 6567806583544469602324) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10551960982613777399830) (lf 7600833256674315042832) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1423172670715232300) (lf 864790088797028398) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 778319) (lf 1004410481660166204) (lf 778319) (lf 778319)) (node (lf 3473695) (lf 134151156957240) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9739988966106397196292) (lf 3309929) (lf 8707718980185845383210) (lf 9739988966106397196292)) (node (lf 15772000427) (lf 7527082313574408159256) (lf 15772000427) (lf 15772000427)) (node (lf 44535120437257) (lf 7600959383852160712768) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712016103) (lf 9002677717688710758412) (lf 16712016103) (lf 16712016103))) (node (node (lf 43433863553039) (lf 116559171977244) (lf 43433863553039) (lf 43433863553039)) (node (lf 167130062749712) (lf 900818886352863260) (lf 167130062749712) (lf 167130062749712)) (node (lf 53331750412361) (lf 1044957718224109576) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577880243) (lf 6936642382528994508814) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237015) (lf 1144024269602144328) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 109961766567966) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564368537) (lf 122606553006116) (lf 14564368537) (lf 14564368537)) (node (lf 1148555360443678942) (lf 81369229623316) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 88521357598865) (lf 7084369458605781860368) (lf 88521357598865) (lf 88521357598865)) (node (lf 69823216607263) (lf 954875276826345518) (lf 69823216607263) (lf 69823216607263)) (node (lf 876645) (lf 6567671468958578475016) (lf 876645) (lf 876645)) (node (lf 3195179) (lf 6567806592340562624548) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597575) (lf 3178821) (lf 1062939679261130788) (lf 1597575)) (node (lf 1351843) (lf 113259361976336) (lf 1351843) (lf 1351843)) (node (lf 532541) (lf 9371765743541136310324) (lf 532541) (lf 532541)) (node (lf 1876069) (lf 738665111048454152) (lf 1876069) (lf 1876069))) (node (node (lf 13490069641) (lf 3449251) (lf 9003056040948131495986) (lf 13490069641)) (node (lf 33538124849165) (lf 9150503878454858579992) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893197963) (lf 112163608428616) (lf 13893197963) (lf 13893197963)) (node (lf 16846266603) (lf 8707601870102859120652) (lf 16846266603) (lf 16846266603))) (node (node (lf 1140973577) (lf 11544059948) (lf 1140973577) (lf 1140973577)) (node (lf 33538661834789) (lf 1008918473160097820) (lf 33538661834789) (lf 33538661834789)) (node (lf 134704738771141) (lf 1098994316951322636) (lf 134704738771141) (lf 134704738771141)) (node (lf 1103514964915290292) (lf 9002812826777043746830) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10330573028832560988168) (lf 7084234350616960499728) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12819341491) (lf 7822230229749414133804) (lf 12819341491) (lf 12819341491)) (node (lf 1827037) (lf 1004406082405629994) (lf 1827037) (lf 1827037)) (node (lf 3211529) (lf 855774099891798052) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630683653) (lf 3440975) (lf 6936741474914936373286) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 6346391613663047041048) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 9371900851529957670964) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 846751502105542664) (lf 15906676933) (lf 15906676933))) (node (node (lf 7453250302387237781643) (lf 1008913528579162128) (lf 7231979464182001549372) (lf 7453250302387237781643)) (node (lf 1062952877763674252) (lf 819741997224149020) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 121509793800333) (lf 139651667968076) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307900154029) (lf 7231925394598193938444) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 87970662154376) (lf 12080930868) (lf 87970662154376) (lf 87970662154376)) (node (lf 93091568025198314593337364) (lf 9150359766565317345310) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1777875) (lf 1004392886789505044) (lf 1777875) (lf 1777875)) (node (lf 8121147509) (lf 882793497827508244) (lf 8121147509) (lf 8121147509))) (node (node (lf 1302683) (lf 1143993478645252112) (lf 1302683) (lf 1302683)) (node (lf 855787295240175770) (lf 7822347323339725979692) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510321749) (lf 1062972119552196658) (lf 6510321749) (lf 6510321749)) (node (lf 3408153) (lf 1062942981286101034) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2617368583) (lf 3440987) (lf 8707664936990316838954) (lf 2617368583)) (node (lf 15570616484) (lf 8264916047727113371672) (lf 15570616484) (lf 15570616484)) (node (lf 5302198343) (lf 9150503894947532996662) (lf 5302198343) (lf 5302198343)) (node (lf 16040911047) (lf 8707502790911056789516) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552868493) (lf 1008913529116033048) (lf 9003083069142965534782) (lf 112711552868493)) (node (lf 61026049810447) (lf 1144008871808172060) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644899552838074382) (lf 1004379691844468744) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15973843176) (lf 8781496932788888633356) (lf 15973843176) (lf 15973843176))) (node (node (lf 117108257235091) (lf 1008913531800387648) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857884217955877012) (lf 7822239229252087496734) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973385289) (lf 122608298491966) (lf 5973385289) (lf 5973385289)) (node (lf 17114816755) (lf 8560054943508725055508) (lf 17114816755) (lf 17114816755))) (node (node (lf 88521357615255) (lf 9371720687753653223440) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557138605) (lf 864791188308672558) (lf 106115557138605) (lf 106115557138605)) (node (lf 1827023) (lf 1071979319478042684) (lf 1827023) (lf 1827023)) (node (lf 3195173) (lf 1062952876890751036) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740205143287027277830) (lf 3244397) (lf 9003083058147849257002) (lf 9740205143287027277830)) (node (lf 3020251173) (lf 9150395792063801491480) (lf 3020251173) (lf 3020251173)) (node (lf 99135754527527676485877828) (lf 109964048269376) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16712016103) (lf 87970325921804) (lf 16712016103) (lf 16712016103))) (node (node (lf 113809185431691) (lf 136352529055772) (lf 113809185431691) (lf 113809185431691)) (node (lf 92487031301390908245950482) (lf 1116991671687872540) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535388905489) (lf 1004380791624548364) (lf 44535388905489) (lf 44535388905489)) (node (lf 66528305913909) (lf 765699907113009166) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3691241495) (lf 1144026468625399884) (lf 3691241495) (lf 3691241495)) (node (lf 1107986125593821334) (lf 8265069173412979130398) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16711885001) (lf 1071979317867429924) (lf 16711885001) (lf 16711885001)) (node (lf 9408965512754617893054) (lf 7231970434992514236436) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 123705863954577) (lf 7379562399781945344016) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115691372703) (lf 1117005965339246638) (lf 106115691372703) (lf 106115691372703)) (node (lf 942187) (lf 630578719991365640) (lf 942187) (lf 942187)) (node (lf 3244337) (lf 765702101975515172) (lf 3244337) (lf 3244337)))))))
set_option maxRecDepth 524288 in
private def p38688 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x207c3c7878d1c9e201412b82ff06ce388a8cfc5130a2a39348c9c43322eb130422d478f8e8e188c37582510f6e1c0c22088911c9a1e3c260887322e9207e40f84411c9a13040764441886218bc28a844082b709f48be8e0d043e0a0c71486a302b639541a8919304f545f610f8051069e08fa0adc27d050638a410f86a3075a09446798cf502b608fc1a18e2f1c7645f472686c7075e467625e84b70b75466e3c6880505fd45f613e84312335056e1418e2904a201548be8e4d1c5e10c43178515043a1bac0a08301100a1e343da881f02b60324220519b8d8e18bc28a84a30f6e11023e2c8a110091e6e3cd87c4912f16d426547978f2e225a8ccc43308b5205e3c8881707ad465e0378558912b1d143804825904a222444a5165a2ca0f5a8cad17f10f9464631d86e6a31f18ec32086e6a3031a8c36347b782821bac10e881f104a1e343c988050f6e225417f8703071e0562134c697043602a42568268a2ff228c3fe4269a29e09ba128c25104d1455612b86e691071e6444143bd91421fa2128c315043608747148e2f1c76455411a82a51c7e0cb41978e0d1caa1bcc13a827707620ef41dd8250a2ab38ec10e8e2f043638a418a821f22aa3834028823f0c8a39541d3832f1c7d09a61348e2f231e38ec18b831b063a46048bf8e3f1c1a3954714827d04660ac415991731bfe39443fa87f70d2e1e343c787fb10f61fac8c882ef0d6a0e142fa8621048e393c12b8e228fdb1e443f6519384fa087c00880b1047e37fc320829d1ca1463e1348e2f231e09f471d917f862a087c18d831d1c1a45fc72a518f84d238bc18a821f231e38a489982571c76393c18b831b063a38fc7068e5500a2191411f82b1056637fc72880a90c421a5c13887f50f1a21ec35a9191894612b488f8e4ca31f38ec8c0c315043e0c5c18d831d1c7e383472a82a522ff0144322823ea2db148429385590916455e21a806b09ca197c2354269862a087c1348e0d00a245b4873823f0c0e190432290e51ca239548c0915722fe460c13d83b1016e39241688e06a2af0a1414d91571c5145fe17787fb0f1a1fd48c68e29074e45fc71f518d8d2e09b28c0c2691c1a087c18a805122da08fc3228e5522fe38fc1cf8e49082a38ea8b6ce3b230238a413e82691c1a0c5410f916d21ca1bcc72a832f1c7e0ac41cf8dff1c9202a4162841504d6462e3fa878d0ff60bba8c4c69f0d4216ea8b6d1811c52460c8b987f50f1a1fec13e91891c7e0e7c8b6518984fa106c177517384fa45ca8c1ce2922660b141b98e48a2db45b4724518184d238341528e3f046a0ec41de83bb04ea09dc8c186f32301461e17791858fd222843fd51839c7e0c5412891819caa45fe1978e3a84a3087c872814900a233cc67a8251086e16ec292817284a3187401582510c3a00ac39c8191070109a613491551c5145f60268dff0532455a8bdc7fb05e145e610f86450de608fc0098312a2ef1bcc38c516f883e0bba134d16f04d238ea8b9d17104da37fc34b82b51ca109a611a827d04d20c5419683351c7e395415882b30de637fc72880a90d2e09c43fa878d0ff621c443d917304ae393c31086b5094612b438c8e4d0e7a45d68b1846d0ce545ce899842105dd45be71d832d066a38fc8b78e54a2e302a4141826aa2df0c5410f8645047e01346ff839f01520a0c72482c504d61fd43c687fb1c7645b620a82eea2d7228c3fb516982820bea8b3c27b0d52394a8b2d15f1029458e21980550c8e115a8b0c5130a2a39343dcc43300aa191c22c47978f2e1ee28afc8a10fe9124610e83670922002417f515d803209ea267c5470701132626785a30991456e24d84ca8f5721843d547a98f52208e44d8822a2b3226c3f05155a2aa38ea8abc3a71c7d4556196831b1c7e0e9c7175153816e4546354827aa29f1ad43fa88a110f5453612b83511c9e3954311864d0cd9452e2e585710bd9452610d805f05b209228a3c8a90fa1451629e87d5113e2152088c1110032044a8a1c6f306961c728a0c05d0c9e092289fc0bd0b7544f637986370e2d44ee05c85baa273198489bc69d0db144d62ee87770b6a139a418c88d106144ce71182c31c5144c62ee85790bd944be2ee857b0bdd441e2ee9106a20b177c882512d8d5609ea6bac5e1081a35d2895c5590b761bd430e87610e7544a61e391278ece1d9430e5125a1ea07d4891c1bd00554486231846504a51246327824a891712442a1848aa23f10cc293864308b5447635386a50b75446e2c081b09483290407b8a4ca233219433ac8a5109119ce33a85f50ce5445e2e38519222b0724889c84b2223227c3e5510f8b8607242f387c9114a2192886c4950961098e10f822104c5442e2bc85dd2206168c2f551098bbe1184883c49709d1441623084eca20711842ee84e8a2031d8c3bd50ff8b962e1287ec5dd0b9a17aa87dc497098943e60cf90f78fa222a43de48ad8b0606ca3ecc7d910d622b2422c6ad0b7506d61d683af0b7506ae0da85470355141e23b843d0a0e0f0641088a310890efe1e085b9077d43d60c481bb03e943ce2ed81b918ad43c60df81eea1df154c2a290ed8142123262bc3e721d52a2654490ed18ae0e1c6154a89952a2a241c28a7ea1db0e441c58c1aa1d705fc0eb50e9815e02cc2dd50e78c2e1814028823ea1cb052418950e3842e08b2870c04b01c9) (ReplayFast.packedGroup 6 0x43a425c80ea9133457c3ee4875801e042a413c861104d205625d84c30b7520160a48791809605aa32bc6570c391e3e232802a8f1b10c428a843e84d70b1c055826a8eb71f7c8bf82ee8dd3002c70f802d008200f47268e0d0a4e05240b946718c7a002c70f802d008200f401c8e4d1c1a37fc219852722e917fe10b8631067208aa22dc6950d650dde053811b019509ae10b827f04d509a62b9855884a3014c293817282b71af430e411380a6447a005ce3b022638fc20d837702b6462c1bb8bd70015044e1bb800b046208cc11a8b9304ae393c71d878f1c52086c0ad825105660ac47288dff12721a5c31080a904d209bc72687f50f1a1fec43d82ef05e21ad420a81170236128c7248e151c0e458c22d81e900d215cc089848f09ca1b821bbc6710f1e45cc8c18e2f172638a41628e4906ee0dd41b182c71c0e0b24729800b046208d412b8e4f1c76086c0ad825119e633d437485ff0d2e0bf4728880505660ad43c68e3f1bfe204440a839b07aa1cf43a381c51caa38348b687208dd319c43c79173230638bc1b1800b046208d45c982571c9e38ec714821b02b609443ad82b51bfe02a413887f50ff21e343c88811100e0e6c17e873d0e8e1ba438c8e548eb745545c94671884238ea005cb931c761e3c714815b04a2087c00586970d36394472986410cc219c411f800f04a62e3c1628e4907f210845ce4671801617ec71d878f1c521d6c16291731c920d8c8c18e2f0ce238fc20d89188eb72e4c12b8e4f1c76056c43a8e3f06a239543a3875a8f331e6444c48759c76106c5c9800b0bf617dc12b8e4f1c76056c17787ff0f221d2443a866c80172e4c0058e3f23464694724837322e64682005c15b04a2002c5c7800b1c761e3c71482c513a63922005c00b0bfa17d45c982571c9e38ec3c78e29043609441a1834f06a238bc7068e5502821d1c8b2917306c60bfc402878d10e2223c8b08672a2cb2e4c71d82571c9e0d4472a874702b61d6e5cb87538ea615143ad400b8f1e38a48b28e3f2336392416291a90686002c71751a9a33639243c78e29058a056c1288b8ea337459471f8e3b073e38bc8d4917306c619c44e9c42113a519c63c78e29043609441a783511c1a39540a086eb233619c24e9c15b04a2274c5ce51a9a2ca38fc1cf8e2f02b609445c7800b9726095c727878f1c52086c0ad834f06a2383472a86eb0c4619c43c687f510de09bc00586008ce32e4c71d82571c9e1d1c311825110e2223c33891618e0611b48b051659726095c7278e3b02b6106c8b291a3069639543118747234a39241b9917305de19b43ff91a7913621d28b9cb930f1e38a410f9172a34b1e3c71482c52341468e8b28e3b08360f2c3c78e2923420b1448c8e48a34338ec20d878f1c52086c0ad918b04d9246611c823717261e3c714815b043e0b241638e531c0e1984034825307f22464894919f838607040155165972638ec20d83cb0f1e38a40ad8251043e2e748b283bf07f245cc5c751659c76106c3c78e290436056c128919f1c920b148b2826ca33f2e4c3c78e2902b6094410f8b8f06e645ce16482c71ca6459e70386611c4701a41294bd78f1e38a410d91728f4f228c3d34b938f1e44cc5c9823104a22f725c9c78f2266056c5cc478b8f1600324e9c4231c291e3e71d878f0836105471f83a11c911e3e3c7815b043e459c7248b931c462f5c00c80b1016e37fc09c8e070236273c4e982d51ca619841fc825297af2e4c71182570f1e087c5eb4b93a2ce392471d8b9306ce0ec47174b938f1e056c5c980b1016e37fc09c8e0702360b344e74b93a2ce39243c7815b043e09ec3548e53059e2e4c1fc8b90a2cf1e3c0ad9167016202dc6ff81391c0e046c16889cea2cf459c3c687e9233e1e3c10f827aa33f38ec35186a91ca61b8416982571c4608641b48651048d459e3c7815b043e1fec8cf82ef05a6459a8cfc15b016202dc6ff8e0705a2453608d82ec97af09ec35186a90dc11e3e154878f22aa388a49ccdff1ca210cc72684c9095a24e23c9c1c107851e3e71d82a51c7e106c1548e5102b609445eb82cb1c920ec471783d7102a20643c68793100a22043c785f9229317fc3594bd79c7608d41548231054a38fc12082650dc61aa432a841b04a2087c4928bd70c3a4524717836717aa0fe4399837aa2930ec41878e4906d22f523c7c21906ce0bf20adc15b0c8239441428e290c0a09f410f829d1bfe02c413d415b84fa087c0ad8e3f05320a0414d8dff1c52394405881b58d4609ea0adc27d22fa38340ad802d006e00fc6ff8e4d0f1e394414281b51c511e3e26080ed022e45220daccf319ea02c40da80ea82b709f48be8e0d043e056c728829d050a37fc714804d016208fc07583431c5e0d4472a8e3b19e633d48a685150f1d45362518e510c5209446798cf50f6e11043c7ce4d036b12fc25c81b482b709f48be8e0d04a2087c0ad8dff009a08fc1a883431caa38bc71d919f0f1e452425184c11c9a18bc3db8440a29345f4706804d043e08fc1a88e55233e03ac05880ad1c52381c1a88e55068638bc3758e3b04a21b1c34e8e532292393c13286230e8e1c0c8a68891114621ca8a4c2c704ae388c32884212292207e8c282f48f1f087c13e815b1bfe013411f8e3b068638bc1a88e5522fa383408b878f094603b23c7c04d233e0504375821d04a2)) (q (ReplayFast.packedGroup 6 0x1d4a0fac5e303e949b61f19244a4d7118c2ac526983aa166426c4e298ad217540cf91e91c51499e24b84caa4cb05ec1b851618e6a4582931c5cb23fd49862ef84610ab1497e19a833d20314976395925b8eaa1d64384915ca4b306bc0d9815f240906f62f181bca4af10140c7837ca4ab1bec3a9482d88be4434240882d1069494e0c381b0a4a31cac3aa87590e164572927d18308fd493607e81010055492e0c190f0a493473c0cc5247892e173426252458bb605e40eb482f913e20ba3e7c81d0f9d201e44d8806a4871f2c8f38198a4831cbc3ac523f818a3a1a2f8c5dd03fe17c28ebc5e308c2475a679c5e3081633ca91ec0dd005514662848518a47703140e6523982a2171c37f917e8bd717742f552378b8e48d60a9917ea467117c24152158b9248528b3c5c722cd48c62c187548cb31d6432c8558a45f055c8b3522d8e561d523cac1570395003600688610f29452e203914aa45718d430e522982f20672875c5db07ea43aa8cdc5e12335489e284814d0a3547862ed83f121d521ae23091e0909f15540d6483b90d6213a3d9c81d0f6506d6454883a8343088c0da4199834214d40cc45ef8bba07ec2f752258b36162c0e552238a1215840ab86ff0b8e146a294c50b0a5138362858e0ca443151c2ab8754a43f1cb433b8750a3b315643a8868b08d5452e181914aa2231cdc88891d8a3f7158c8fd521da09a12ac753521b8306178c0fb81ed036606bc07e815d2409454e0a981caa2231d8c20381bf2432454c1e247c18b9203143e09111039105a60b48161005548662f1818f037e07d290bc5550aa60df290ac0c50391484e24b85baa423057c0154cf582ae171c37f916686f70fe42ee8cf486f30de42ab837aa41f171c0a9817922fd48360c38577035d482e2d285a70785468e2f191a2a41317742f751b58b4e167c8da52078bba17c2902c08f010600aa901c5090876145a406c8a9101917be2be85ee90a722a4429853ca4031cc439a861ca3ff17742bc85ea915722ac420c88d108147f603a819e9bf3031403a8df8a3f7054c0ce51f98806178c3b191ef0ef143c62f1840921e147de28785baa3eb1cbc3aa51f380ea066a8f6c5e323d947c62b285030bcd47be2a7855723db0fec8784b8f8a162e3a3edc81d0fb547ae3ea836d101f227c40751e990ce479e44f87c0a3cb1cb4394861c99bb03142b6807508be33740cf91e38a7a1ef445488529127226c44951e18dae139a8dcc5e1080607bc2dc87788fa346e43e851df8ec21d7c30e51dd809605ac01080eaa3b7143c3af86f8a3b317843b184090efd475e08284e88a5b142c2e7852ca3ab142c2964529888614a28e9c41b1f9947462858528a39f072c8e6c7c90f7d472e0dc81792266075a8e4d0f703394576341915ca38f1c2c388861ca38b054c8b3c50922cd470e18183bea3830c0c1e151bf8d9e46f6369861ca377160c0d751b99152218a8dbc5e307fe46d60c781ee837b06f407e81ec90930e44424517f8ac614248bf48498a12158c0bc8155033a1ef43df88a9114a1f4442481d70b1a146a8d9c72f236315fc8d7c68b0eb1229e45488a6a35b1a2c37351ab8e5e063c8d4c30306f946961fd8428a34710140c790f0a3431a2c372519b880e33d28c5c461091d460e424882d914a20b2425c89f109545fe28d819d22eb212445287bea2e71d8c39591718bc20ff43bc516d909222943e951678a364596425889f0f96072a8b0c6550eed457639585e10cee18743b086cf0eed4546285870f223a18723e4c8a50f91452e0c3873706f944d60dc90f32267072c72ac7d111521f1a729c5dd229539463958e4f8e2638ee2ba87549c5315a42f34e23837a07ba116c041045938362e784430a55199605891508cc71994331855899eb1d8c679c7370ef12e4e31a86c69273012c07548178162038a3fbc6430a4e1c823f0c2b707c11ba68bf87de8ce338ec0058e1f1c9e392420a86e91c520e9c71f832b052619c440b87e08feb0da432889388eb7196c71146e99c76393c72484150016387c13f82c50dd238fc3ad86708dd3393c72482c50016387c13f8e3b082a085c6798cf507560ea437487f70fba1f7c45088a30fea1ff48b8918d05da37fc7288117102a0adc07446e98016387c13f8e3b042e33cc67a831506620ccc7068e550dd22e4c11687dd11421fd48b8918d04da37fc7288693102a0adc726c63d0d8d2e4e0058e1f19e633d472647f78ce238fc3fb8b928ce338ec0058e1f065619c2727ce3b0016387c10b83b1073e38a471f827f065619c43ee88a10fea393c72982c90d3609b2727ce3b0016387c71f832b1c5209fc33887df114621cc3ee88a10fea44cc2fb85fb0d2e394471d86db01da393a899c00b1c3e38a413f8225042e09c413680ab2266460c8b340ed8e9219b2074c0e9002203b288fc58303613936319862d1c9a3944029919d223d2e4e0058e1f042e08ac11486310dd2395244cc6610d52457412947f78016387c10b8347068a39547068631007a08ba338c00b1c3e085c33847e980be0b6410b87e9049217d42fd822b11322e4a3f4c2170fd21fac45088a30fba1fdc11585f7172519c611585ff045218b472a86711ca1381e0858bd780ce15625cec5430a8a44d240cc88910312e4e05582d904dd2e3e2e5852c93a71a443ab4939842e0b8412349198b76) (q (ReplayFast.packedGroup 6 0x1248cc5387a70e2f3a9c4c6450e2d4e1e5e993858f022f429c1c0f903a94e0628084fb17762f1424b886aa6ff0f8c213537d8b7e179a9bdc6d709cd4de68a3886311094dde2ab81f4a6eb0fc407981daa6e7477c3bb53718a8e15141fc91a8a2ff05e40aa8387033a45fc3de858d228e43aa9b7c04d047d4db631e936b8d3a18729b4c76307854c2607a930909b54d9e07a812c978f03d40ea4a5f94be29742b48bc694bf158c2ae8a5ea6cb20a43f353638c7e115a9b0c43b02ae22429afc57d21f94d4e3bb87790d920f8c9a984dca6bb06e4875535b8372075a9acc46b0ab14d5e07a92b0a6ab1714886929d0a2d4d4e42187db03b14d463e39147036a4c3698681d4a69f10ec774534d8c1e1c629a5c64308a54d26347848ea68f1bc438c5345815a038a9a1c46109cd4d062cb84b2a67f06e40e5533d8112061488f533b8b064ccc99cc557035d4cde02793358c86116293dc45f24f54cce2c193318d1a1d62997c10300554cb622c863f09954cae0348252a5c7117c9715329826213a2957c4750cd211ec95753278fa2179a992c09b03554c8e3958776a643026c0d9531d8bc6154c2a4931ca63f0c3c37c531d8efe078c2dd531b8d12187298cc64723314c5e050911aa62b14042f3531386ae44f41b04869908221a2987d30f0a354c4628c930f8cea21942f3530d8a721362985c43909194c262cc81d4a60f019412f53058af217ca981c7c903914c062e6912ea5ff47a493c52fd82f60e3c8fd52fb881607ba97cc43909614bde0278456a5eb05e407a819b25e7479c95f52f18aae07ba977c68d0ea54bb622f80f525da4afa941d2830a354bb64178482a5d710e40a6852aa5d314e40cf52e780c6028a972c17925c703d445152e188124b6296fc0a325bb006c0b552db8e261d5296cc7630ef14b5e3bc877707c61b240ed84db25ab21043eb52d382aa45fa913c6fb244d4b46024804309914b3e262804f08b14b3602580e2a59745d40cc453d8a7a20c424152c98c3a4b1e24e86d109cd4b160df81f4a587011405152c1804205aa8c1d1830a2d4afe3ea883f11454af69008776a57714e424052b988721322271d11d09c6128295bc46109d14ad624d84c6a56705ec1c7819ea563117c26c52af8016099a956c04908a94aae31e8756a55312642dd52a78aaa13a20c8c0ad01d5062e0c8818aa54b15ec2f552a38a8617aa950c1790372075294fc09f0afe1a448c5522f8afe1a4491744d79156135a257c43b0a3212bc94ec8391099493e2e2843b249e146294dc18900554a660df81eca52f08ac3f3885f0cd9387e32184568ce319c418c8e1ea2d319d441791e70a36066c37d853922d11c8624b84e68e371c84303871aa52b15ec2f946e9a1c61ba417b5293892a1362948c59909b14a3e0c4814aa51b460c240528b8cc2094a944c5c902a647ec21d918ca50f1cdc3bc52858d1e122a941d17503354a0605880eaa4ff172c2b885eaa4fb0154323823ea4f7125426b52798b8649ca934c30306f1497e3488752a4b3472c8e8522f891e47c62a98758a397014c22b51c5892e13a28c6d1750a3145a69378482a2a3154c3ab51258d621b7a88bc63908a5443e23084869aeb0114024852a915311348e8418b831600aa452c70922a1228e2eb9268914315dc92c45078862141a44fc5c7245d22762ed91ca9137171c8e247b7863a1eda44cc5e3224922462849116911b175488748498bb62122445c5e31ae9222619d925e910b17548f8422d8c6608b243ec2231131207610e91688437086c8c641d98bb60762122c21904890bfe10e82fe85fb087417e4301843a0c0217dc21d05f5092610c8248848f0864123426f843609ba138c21b04e109b610d826c84e7086c139443d886210f221fc431087d08ae10b822a89b3175c26c451b8a12146a28bc5090a2d07762ed81dc83ab176c0ea41db8bb6076a3b8c5d90ee1137e2eb84de89bb175c26e44d78bae135a26dc5d709b508be10b822e8453085c114480b903a202a3d0c89b0f4121e645188909043228c41047df91461f7a437c8a310f920e6446883890ab227c42a4861913e227242bc8a510ad20d6452883490b722a442d481b9036222a42fc81b10f120a640d88288f4721843d148139112204a300c8a10c011e2e450878a90bb228444247ad91421eb2300c86f0c01167642f859c90b7216c2ce485790ba167229ec8570a79216642c853c90ab215429e52778c9e092e10c824aa4eb05fc0ebc5db03ad49ce2b485e78baa179a294c5730b9e14a262bc5db18ad45862f09160a483160c9204e238bc6388a8bcc209240d110601f84408eb708843ad4665844619928a1c645228544b61a59178a24308848905101844644b2717c5e1220108fe10f823e88a710cc22944598866116237cc50f0df1052e288814a84a7088412945ed8bba17b2298c50b0a6114ae285852a8a5f142c29744a1886e128222ac43308a9115e219845689d3177c27445f38bba17ca235c43508d509ee111827a89d7177c27544e78bbe139a276c5df09d913be2ef84ee8eff17843bf47778bc21dda3bdc5e10ef5387e0058e1e8ce319c47174313844a0c4a872c22521c907ce2f181f283db178c0f641ef8bc607ba0f8c5e303e11de62f087788efb17843be5219880a48628edc73123b549c62bc90fca1eb178c87a526f8cd2) (ReplayFast.packedGroup 6 0x3d347b58331201d3d3618c831b1e995276a4e83310636404aa4ed01f064a4212a4dc6d508ce139aa4cc5cf092e1b0422684c4a92f121431c804908b14d9e27a9366a55718d49555495828e02d4015549380d2511a3e8c5330a72179c3e881d6a92315dc04781650359523e3448756a91b012431c848508ad522e153804d01d5522609a84c6a90f005401180e2a90b02c443ac87501c9520ea41906f04fe40aaa41c28105264002a40d48120560a5476d548185320a4c74e547f802200840b6547d801e006c0b6547b83c202d40855479804a005c075530f8aba4c3aa3bc7491d8d51d63a49062a8e707e40f741758aba05d2405c6ff1015297e52f87d2a8e34c9c0ea545b8d3a1904a2d823ea8df09fc1428283200e42149e68ebca8db43a4966546b8f7e1f240e3480ba446055c1a0c85110160d0281dd005050a40eaa34cea3053a40eaa32d465050a09fc8095467804205caa32d05f052e3fda5ead0e9249a038a534ca69071e0e245334a6994d20e545ea5463a8c6519480b83351e89519619983311edd518e8438f65067a401aa30c28304fe3a4a67ac56119e9517e75482951fed51760258172a8b7005400b9200a657172406481ce83a3198499541c7838e16340e8545989b616262c485e6a8af1dec3be873523bd5156347918aa8a7100c0f845918b222152a28c04f289f02b4072544d81620392a25c0510a61512602880550a55511e12987350cc21dfa1b7c4432509087610c821d06dd51163eb88410faa176c07a845f10aa510e2c884d8a6074c0c3e954418fa603142e49302a87f15bc0ce543d8de650ee31e8718a873173c2985437837e0832a1ac5a50b4e0f12a19c66304a550c62aa818d09d250be24f802aa85b13b42758555285716dc0fa4e0d8ae63832a14c27b0d521a8c3715417859a3eba926c04b009e14aa26bc6cb08be125426b877083e3505c0f851238c6a09820f8d24d282e07cc0f8818d2245509e900877ca84b0244042802aa79b01349e64f3187e23cc2a11c0ad021d4bfe97f91faa8431b5c24b86e509ce19ec343855326e538a62818e28a83f1b5c37251718ec645c28d2c66f10be1f9a3d7c1fd2349134e34786e4823b06fc0f8406182f61c942df85090ad217540a992fd03724fcc3de87bf23ce0fc48a388530f9219d443381d5039214649be84d300c2029c01d811d08de12a407d843d10421ebaa0ec469020613a2a0dc2971ff9506631b86e6a50b027c9425417837606240f7541587c610aaa09c32306d950469b2843ca81f09041b8528f83764a3aa06c18923d9502e2ae85c30fa6451c3e4867510c6072428c84a90bcd50261678770a80f189c37454058f4621daa01c1bb0b75500605893ff808603929fec1b527f713cc9fcc49509b54fde062843b1cdd4fd611a9200a69315e49a4529b831a4a6a9f9c1530ac606e48e453f182f605e455f52f1a5e217b42a2854723714bc62d385a508064bc49f7c4030ef14fb6417874108fd4fae2e692068a7b175c22f853ca46b171c0bd9234a7d306e492253e78ade01d495953e5894216ea9cac0f925eb4e540ee51c982fe472493a480988be4bd219fc51b10120cfa9f1c7250e4631ca9efd3df04fe0a541498eaca7bf4f7c74882991ff54f8613f8297052641c29efc28305023a5a9eec27f052a3aea9edc05127b3191411f4aa78ace2a9a9ebc179239249129eac053233138a603a8e28a5eb01d497a4aa78ac215bc55353d38b8a146a9e8c5bf0a352a662ae85630abe2a629e7caa90ad233229e6c641056a08fa9e5c17b03394f266338b8507ea33429e3ccd907ea2e2a9e2c43b0a314f0e37f89f4a7831c8c3928c6ca77f28a43c08a22a77b0abc0d0483b84ee1872404c83b10114eee37f8aaaa76f3d9c28a9088a74f45ac3fe437b86f62f2a9d2c68b23621d4c2a98711091e4e769c58486a70b05449c6437b86f6298a9c0c3f907b20c0c9054a5f8f9207321bdcbad14be08041048add175a0dec5a081790372158c0a985c713ba4e0492287d30faa1f248f381c90336031403a939ca7030fdc5cc4b9187ea0fdc5c8437ba7020dec5e95381a7024e9c5e8538196822ea40bc92fd0f7a451c4ee9375173105d63e8937c82df05d4009816e911b1404062888ca2d30e3c59d4a5f95ba2eb49c08a6314be2f3c9db8ba9270a2f3c0a985c70e5e46c45da916913ba07f49d2516980ea22142819168a74b2d049d293b98df64bba9dbcbcf0bb21c9c9c2817b02a6171c9db819b23f601cc1c38ba10d1a1d4c13386fb06a24e9421383fb16814ede28487bd0f7e479c429867510ce117428c85e7087211bc5da93b58afe4ece3458486a7630fe49d553af87f6109a9c0ca632702466c5e9538195ba054c52f85c70a122eb49d78bcf17a22f4c5d485d50e4a4bf42f0817b0f7a1efc8f3914710a619d443385190bce11bc5da93b1168207f49c089dca76306e48f08b98a75f4e9c5d653ada2ba1d4a9d5c3d9084d4ea632d8252a74f45cc5e953a58372054c2e3851b1136211c1e5914724db49b421353a3861e0c0c38f53a18022028a9cfc57b23e912be2af84aea2db075c8b6851aa73b2eec9388bb4a1ef43dc9ae485b809a038a252c4a510b54e6e1fc8426a7331aa413d53978796109a9cad2d509b94e4e2d185eaa7231a3c373516990ca45a4433538f82aa4e361c3819ca717)))) (q (q (ReplayFast.packedGroup 6 0x135411883150bbe178c22d82bb057217fc3f480ad100e04546768069058633a23f4c5df0bc21fa489c888b1a560b0c693488b858e0b346c347e99b660b1c69e45ff84fa17fc6d98cfb04fa201c69e87e91b2a09646f4862704561f748af826a900f177c2f18cf88bff177c2f186db0bfe36ac67b880719f234e2403c6db0bbe17843f491391b2117fe2ef85e10c4e08ac3ef87fd0bfe33b434a8ce10fd244e467446958bbe178c1788117022117fe2ef85e319f2189c11587df0ffa0bbc313822b0fbe1ff469d82f088b7001426a827d062a116c1578d1d19be1b6c68b862704561f741de85ff0d2a221c68446958bbe178c327824900b2017c67f80b7022917fe2ef85e10bc644e468482cd19fe02dc34a445b800a1354118827d062a0b0405885ff0fba1f8c3f387df077a1f1440c88830ffa116c403888b19f6217469e82cd1b2a096436f4cf188363742445c0b10bbe178c443888b19d20b34670811102623392445c6a90bbe178436c864b110e0c5442e888b1a4e364c168862d1b1e0ec46c48cf122920bf2678c5e10bc60d8c206840f07ad222e18a82cd059634d41d88d2d1116092c00482fa91170d9c697485d8bbe178c34a48078bbe178c6ef8cf1110e36341668d330d2b018c08a45ff845617fc3168ddc88b709f4177827d062a177c2f085e3081e1acc22d8ddd1bbe375431686a9110e1b64206822b1b1a192c1b187dd077a091a22dc5e3081e153c2f085510836372420683b11ba2221c1bf400584fa135442e83151a860014157845b0d2a201c68a45ff842e08b4114822b0bfe00f4313862d111534ee69d8d330246376269dc41b1b96048c6974d1584fa135442e83151a860014157845b0d2a0bbc2ee85e3081e345420d82111ab534562ee85e304223572359c411082a371a34ac315059e0b5468a8d3b0c5a1a5411587e711061aca68ac5df0bc60444a5c812f19d1116e15783151a8609f42ef85e31a2a0b3c16a8d9b08b6044408b82f688b700cc11487e71106116c69d4d9b9b3634cc20d8d2e9b37177c2f18111026252e46a94d15862a09f46a185f9900e177c2f182ef05e2047c20f81111a65001618a84d510ba08c413e82bb000a1f748af85f899fb1a6c13745f984fa350c2fc4ca18a0213d427f8ca08bf317e467e869b04d933f66cf82ef0836366a002c315045200141154807822e0bc23fcc6270c9a4694115461f8c9a19ba2fcc5df0bc60b2416782d51b0e34ac242c069015a0452002c6310c4e18cc2fc85f70c3e0c540168003000a00cc01e8d15059209bc3fc8807090a35146f2834d060236f2242c4c108ae12140898deb291a33f2242cce3090a35226a1c21704fa1ffc3fd915922be08b4114822b000600cc01e861f0bee189c318862d11160abc68a82c904dd34566d28d431b6e130429393d49117222c6f3485d89aa09f468983151bda217411487df0ffa107c6f1485d8c6234843138d170c663454019803d19be21746804de38bbe178c6f14ded9a260c542ef85e304561f7c3fe841f1bc70bbc17b82d5022e532a6bcc05f05c62fd222dc62d08b5352e2f085e32982103267cc12f0221300e443825e911733e46a58ded1bc62176293949689ab08c468384d5111621725fed187048d222e60183dd1ae62ff420894c11115300e20783df17fb35a413e85df0bc60aec36d8d7f0d360b245fe81111a4a02ac60194a897fb0b2434d827d0bbe178c08b80d529520bb400380ab0ffe34943f6811500d235945fac651049121761188d7909aa35a4683827d062a177c2f18bf5032a2ff42078d6f22f6044469282c710b945ee2a8854122df080c9904bfd8bba178c6a88bf104212fd66a885dd0bc608345f8c13504cd21763a4839d05de204c40044d58462341c42e82ab1ae602c413e85df0bc645eca678d7f09aa3594167865117e234940888115022e01648c24bf180be09241de87fb22dd1356a678d7f2972349416a85dd04b2339c08f84d513d21a343c089ea89ab533c6bf82d50bbe177406f8d7709aa2fd45fe84fd0d1e2fc28bdc2af04be221c3704c03824635da443c5df0bc22d3a42ec2311a0e0abc6be80b104fa177c2f0888729723494a688d7910ba35fc5a7c6a9297d21762ef85e10bc61a5416a864d169e300c36680f510ba45eaa68d4b91a4a177c2f094cf1afe0b5460184d51aed221e6b2825f299e35fc34a82cf110d533e2ef85e10d52195436c48878bbe178c44354cd826a0972443c6510d9a221c42e87ed0ff60924178805900be045c0868d24a997044467f54c98372170c0e454c78362083aa62c86326f953062d685ab2981530e3ac87550cee471a9bec55d26f9530618183c6a97f198436c54a1894e5282a5ec063021952a6a5482eca97700e411454b98bbe178c05b8069022952de2c18758a1bf0cb41989030a0f352dc86f82c920f152de16282d320fd52d605b827a8f5300ec21e87a9019952ce01990e2a96301bc03484e8a95702a4a5554af8072438aa56d16308ae012413354ab8d360b2417894a9a74e09baa53c05f0c9e5296166918585e2461412454a38bea17ec35a54a1806211dc220807b293f20a43d24f65a93e3d9419b9006a93f0c8418f8f46a89f117c27b84d8a10715f410381ae86eb155c3bb87790cc20dd41294f778de60c4a7a6cf4d1eee406c19290829ed7010c097944e9e9b) (q (ReplayFast.packedGroup 6 0x7dc0c181b3037a48126c7c495289d36264b287871329361e28684350b061cac2ac44118822474a6bfd0ad1d8e12b48534d7792821bfc4c24d738ae2172c8e84d6587be10ba6b1c5cd0bd9358621986190c1215dc29591d102ce1c626afd4631efa0c647a84d5d8d1a09926abc3b70b75354e13f829720c9073e3e781ce9a9705547be4d438b0210cc21a868f21d934ae2e38d2a9a7b031473749799e4e0b1c835496d92f213cc27e896c92f325e427b896a9a773b3c1428eaa9a7310dc21a937a9a6f10cc21a93b49a6b15d42954d2f8b06143421a872f030e1562696c15502a223e20bac17503ad34ae0ab81b922d9348e1e78d229a4f08c41334d2583261562691c1570b8e44d2681cf37064e3cca67bc9570876256a673c97f12ee10ec4c34bc186f20934127919f1763449c1e14baf87ba08c41ac4b9581fe127c27449d98d9219a436f49cf8b9614aa4e0c67f2635226e2b1889a935726ac5ca80f313ad26ae07c80f5139d120e05b939881db178c07681170d2a10bc2ee820d000a33dc68140ed8bf2001467b80ed19ce10bc34a40ed800a33dc34a85dd01da45ec4ec40ed800a33dc34a85510a8203b40d9820313b903b60028cf70d2a177c2f085e300e6028404d8baf13aa277c4eb89c108be159421781a713560d5c2e181b90bce218c4339147105e43ac24189d10cd2097c1b980ed139e03e40ec4baf8bbe17746918baf178213e45d84baf89f6140c5d74d238bbe17744ec89d709ee2752681c5e117a6153c2ee8bcf0f024ccc5e84ce78a9e15041bd92db19cd33de66f8ce11a2e33c66788d9f052635a2678c28119ed339e2f085dd270d33866788293053635f25d5c04f0c7e464a34ac0050bf22eb434a8cdf175635cc140829b1ad2345c6be4bab800a17e45d6869519be0a4c13f8cf11a2e367a5c8c4ff18f51a565c8869519ce338234ac3550a9e150434a4b91800a17e45d68d5d17220a0414d8d571a2e35825c8cd5d0532340a59dc00f0022045259cc93112661872076c0050bc2178c59d8b39173603b45c84b3b800a2eac0768b3a975700142f083f707e203b45d54b3b8bc2178c5a18b3907e62cea68ecc9b0d96323268dc0f71705345e05893bc9a2b089411183c69a131be430e4cfb80be529267cc303081933de13f8d7299e3377414b8d728517354413f8d5685130a24686828b1a350a2614482a11b5d33b66838d69052235f2674c29d1b9d337e66f8d130526341a66fc295053235ca601cbcf0f0a2f4a2fccc030bf2103c2a785dd0aa2178c2a0820f19ce337c0d84ce78bba178c1088ce58136083a670c5dd0aa2178c2a094c699bf0d4c34a4cdb850652aa601c4211ab52fd63c08b369253266c3c0898e8bf3107c2fc46958eaa1a52445c69704dd217659a8b370f022cc2403d3bf144d1a562f085dd100e1a5466c878519a5201e2f085dd193a325c3c08c988f5b304460586ed8f02303a359cc6f18d61e0463945fb90320f5a2e9c3090df11216099842e84db2fa407a89e481f70fbc1fa8bde81db16b42d591c0800b09b420783dd000a030413e831504620b0415c85d3090a03eca5d87e70fbe217c3fe85fb1a7a34bc0768d390dda0bb416786b304b2349a376c1291a6d03b6313864d01d91ace2078ce1024a0bda2fdc0fb29761f7c3fe840f094b046c17b40fb9afe349416a80fa890b52e405b885d04b903ee6bf840f014e453408d87ff0ff61ff43f687a10f5a1e9c6bc8d6508b6339c017805b00f6033c07d84f11aed116e12c86e485a302dc16842fd87ba109a168c5df0bc652e412e8133297909b617e83dd000a030411882b9076209b435984a484db0bf411883dd000a03042ef85e305820ae413682d10bf6174c00f8025022a0ec422d42d186060ec46af848505960b446b18d5303a2348a136c3dd000a030411882b905820bf413e8315125217ec13a826c8bf71a8c11285dd0bc62fd4107809b04ba099c31a865b0612187222dc48508b5174e36d8c02890b0b4c242445b9a7a0b446f0426d8bbe178c6a894bb0fbe1ff41768117024a09b4a5e845a85fb0bf42ee8c9705fa178464e82fd0f0232642a7854126610bf61ee85ad0b560bf444583c2894b0f742fd42fd894a153c2a882fd06f912961ee8dbb083a36e217ec3dd1a960d8c4038231000a09f418a85d30a9e15441ab835906fe0534a5c8bf5022e107c6b98cdb1a6600e4a5d80a70fba1f943e287ab05fa0bec06780cb0dda050c25185c90396044c3e384a51bad2fd62ee85e30421201e1ee8806911717842f1840c900f357420d8d5a8bf310846e344d580ba2fd2242c2d5059e34d4a5c8d8e88b717742f1811704223392136c5dd0bc6045c08d82111a4500161ee84d508b60c5413e803304521f7c3fe87e31032177c2f185f9000a045c174811f02220f5c699400584fa001422d831509aa00cc11487dd077a1f7c3fe823122be09b40398485110e533c13047e980ba092a34ac5e10bba1e0c2ffc78719ad17ee20f8dd4890b09f4002845b062a135401982290fbe1ff46ef8cf105ed09b610b827d05760ae42ff87e9090a09b436d85fb05e2047c69c91411a4d17ee13e869484db365402e82490bf609b2242c5df0bc61214178811f025634da3f4c5df0bc236cc36d8dab228244e46c345ff8bbe178c3f480ad022a044403481311aa60b0c6ab445b800a) (ReplayFast.packedGroup 6 0x96c37355a78b7e145aad2c68f090d568e24b84eaaa0b142c2ef849729365412909c5df2425113e227852aa1f7177c24b949b21f61b0435d91f6ab4303e450f559f8f022ae2acec66f087a566e4108872a61303d4984853909b9566624b9342ab2f01cc92945898fae451c42088630b121362acac5df293647da2c6c7770ef21b241f1945903b216342cc85e710d2136a98ac5c126295416a4c9504ab27125ca4d85df08c24b1c8fb86c1088a43ea8fbc61d224e47daac8c58d0bcd563e39b84010ef94c3624a80f52619563603a812ca8b31f5c8a3884110c65162ac5c49726f55626342848690d7125c435558788ce13b2ac2c3f1037249d23ecc7d903b9560e1e58dd8ab03476c8df557f82a6146a91cc179247155f6060813ea4730e5491c557b87ea4fcaabcd0e901d555de6d28778aaeb125ca0e4be589fa2f928ccc63f233155ce019862d045d55c60a4956f80a205caab6c26504ba1a1c11f556b8a8613a240dc64708b11fce40d87f2aad31034905518582ba4612225c58102ca112a1c1c22504420e0a3fcc2930ff1559e0dc815127ad55961128223077d558e1e89538aac31b14160555f8bbe125ca4c949b224e16ecaaed41d233d556e22f84f1090155663bb8dbb237d555e31f863d23a15556025816caaa7210c3ed81d4aaa34734914554f8aa61514a79c68f29e555360608073027d4be624a92f8aa97026c09f554988de214aaa3c6b1053a34eaaa2c44f098d43e60bc90f903a9550e031802aaa8305e40bf8a8aaa7f031421d8890aa7b2cb458d843b164554ee5108a110876285a8c2c1c123094cb699684c68c03180444755398b9203240e65537980203d44f65535889a14c2a99c0c303992c5658a84f1164954c6034810aa9e310eca78927aaa5f4934072444b889635d4926944900ad54b65ce86d70b461694273952b8aa61dda93dc4f124f554a6221848aaa4f0e5c9eb552581be04fa876c5cd21da1c82a91d19f0b7554861f583e717c553ee21c94faa6a303d424a935103994c2e22e930aaa3f455c2ac551d818a22428b3c5610dfe06e40ab83cf22cd546e1c68393072e29c2a8bc38d072e2a2a949c4f3252553c6a789516aa331254a7f55178ac2171428b55158d1e099aa89c181005554460509454aa17542c621532f854e4cbaa87c737080e1df2a86c63f08a523de23088f6aa171bfc66555098d5a1282a83c4f52219541689385baaa07431c2568ed8aa0301cca7e54ff89ea13629abc4ff092a4d5a5c7c571171d53f62bc846109111e3e21a878e98270e541c78c12a9f705344e754f98ae2493470f539d88c215e49ce92da8f4f18fc31a84868f3f1e9c3cf4b9d8dae2e742f554f78d1e1b82a65c231299533e61f783e718d92f861e38cf907891fc61f583e717c1003600687f0a39305e48e49275064247aaa7ac46900e153ce04f848ea9e3210442654ef8dae13aaa76c60b0c361c629a6c603269953ae857833720453d967b2901921020c947b854e98c12186438c54e78cc20992a72c6110c321cec8c954e384ba1d6c13354e1815a537e031810aa9bb015498c54db88aa114c8b180490c72099aa6cc395071e3072a6bc05127a953561188360a9a702b408554d1a2c635caa67c6f70e75387e2b88b8f1c3e273aa65c085049a0972a63c21f04460ae2a60c5450a8e0dfaa5fc231058152f62a2854706f952e630286130e314a1e2009286a957190c0279198a94b52747bd8f4f29170c647b654738e6e1df2a27c5410b7550be379930ea83f18f431f8530994f15842b58ca6a7f31b2c07b93f8a7b7119424753c584ea4f129eac641047d4cbe05880e681ff03fc99753d3a28e377a9e7c63d0e2d4af636b92bc84d3177c2308268a78b093401553bf8cd2449295ec86b283e16d424e868525794ef61fe8e2ea60f4c1c13353b598ba01d44fd53858e363df2988c7330c364c429bad3bb15014d0628b843925094cfe2008426899f15142675307a60e028a99cc3fd08514c861fe8426a63718fc9ea531188c249845ca818aa61f191438c52fb843e0d5a978c00f0022042a96dc57923154ace24a80f503aa493e96a84d88b17162c9a0523b8cf61a1c8ef51d3985a1bfc64a51c1846209728d2d0650e8e41f28c9c4350a1a15628c3c0d501b600aa8c2c307030140ee81d829704fe41f21a0c34127a506060c0814aa30714fc2a681aea2f7151499c516d9ce60a5c73148f9844a08841bf484f8a86213a47bc48f091218e48cc48ed91ee23e4015447f91de23b40154081a30611fa03fc07f000202028a6c1872641452648989150055450639b8731062543b62a185eca1bf17b42a1854709d2420e2db81ec9bdb17149e24deb8b9248ea6f4c17b2709138e2d184e29bcf157c9274d938ade364a07dc3f701f537962df930e9bc70cd486f4de1954e4f3a6efc17f26e937762b792b29bb3170c99f4d878bc2361a1bac18328e501b603683749baf02c4a454dd58af648b26e8c18f25f521ae2f0886a845b085c1164dcb908e451c9224dc98aba16fc9884dab830636aa4e7c571139d371e10092f09b7b0d549ed4dbb8612476a6dbc187210536ce27684eb08d250ba5e0c303047208dc5e04daf840e394a6d5c1f923d9369639a873123be46fc3bd42698a1609a26cdc5bb09c702e42714d9586c20d5c37987169b271c941c7874c9b23))) (q (ReplayFast.packedGroup 6 0x20a43d28078a787289c9e18a20acff474c64c5597829a565ab3ec6d7264559ee3979332a35710148d5458782f637a40a883cf0f7a1efc42987c90b2a161c0e55679818a20b2b33d27b0aca1704b335677a7c240b41428ffaabf3158c0bc81b902ae583c9eb832f1a5553ae72a8794a1ab1d2486a4889abf22224a7543398672401ab3ac323210d4206840831d06664022840d019064e420286ac74521a9511e0329446ace71b449a1567188be13e407a92f48f2b171c3ca566f83ee492ab36c1fb2ca946be2c191aea86f0f3c2e191348a7b117c2b7853d10b21d243cd91fc97631cbc1be442987f246a40c392690e5e0c0c9b883d923ea10a43ac8711286e196c5d8566b8e5e0fe40c3837d0b0647d4920863727454e5622f939486eb166c26c41b3880607e40c18375036607cab34c1730361599e43485e68b27176c22f80f90b26135a2cdc5db107e210c42a87db0b355996954861ca3531cbc8d4419d82f60e3c0ce566386060f2270fc6c10c3935d62e58d751c3d598631a8752acbf0bbc3ff87ed1af1507e395877c8ae7507c29891d5098215cc97b565dacb63cec7f183351f95596eb2d8f39065e3d02b2dc32d06763f5ab2cc63908b1595e25384770879086e8af821aacab15f42f948258a2a1e344128702a82f0c941948fa698931b142644c2f989230bc3c38c44a11f36244c74f6f981e302c3c38bee9dfb4a642064b919722505c7844b9185aa0b3c77e4a059722281219bcc7b09f2322a18fd655066e423c19c831f1edd5956b2a965720620ca4804565786420cec80b56559e8a3d241918f50a11f0cdc7b383271f090cde19e8337064a423aacfd59f1569594eb29803d00823dfab29cf49007e409ab28c6eb05fd593e318833d007a08bab26c627045d52561b39494ac970924003826ea8a351447b584888eff063c3bf96498b7207d2b23c3ef11394f2e1c593caac8b03e40bf81daac871b5c9009372a3fb15b48fe478f8b021e3c015808b091159062e0850124e558fe0a693d0ac7b018ca1141bb837607b2b1dc20724114b2e9658deca49f06d48a381b926191f4607c83eb03b21f449274797830a07dc08081ec889702742c085cf08863834225848902be1e3c06b92b48e0b050428a86eb02b21e5c38240e7804a005c073474f8c6e1d3c38c5639893a13bab1bc01b0042043a0e7c1cf10a158d6101842cac67080cb165631843e088412e562f8b9232eaa38c1b90ace170ca38562d87b610bab15c26704be58a60328252a93f10240df92d91c5e155c24181f4a92b0ef43e287e90bfa0bfa8dcc62508f601fca4f843c836746e42a281b3035e018c0229494ac4f4c9404d917d04b95896288850b02e5588e3c08c4aac430ffc216561f80b600bc08c807aac27488c0ab88510f9e071a829c011021d0b4e16582d320a5575eb0995d6a6ef366c9bb561d89fe002a5e0c1ff26090636a239493031a07d238ac3f917820c0c1df837906ae0d64127824d02d21c5438682790c392f061fc8bc0a10f587480b908f0656421ab0ed61d20620c64857561d862e0c7c811561b8d461a7c1e2561989ce13ac234810aac2f1c7c69a8718ac2b017c16682489e8f3d1c1949022ac270a5c14982951db9575eb09829b2bad584e74f829920594d663319358aa37103ca8d8a88ac231c9c1b8560f82a22272b06c14702d5582e285850f0e3d58260fd81832531581e28093271bbd1dfe39b877ea1bf041486f81ff0b46169c27488ab8aaa07b22cdc59503b9164e2cd8593228a077229dc1db03b214e429d85990b36137c4558770ac0b13ec94894592c07218cac856018ec61ddaaffc47b087957f61b981d0abf70aa49ea55f99ee23df419c8f46a437055c1e98e6a9b23486c0dd8d90abef1cac99946ad8d5a09eaafac15327ad4536101914ca7134e241ad55f382a62272af8c1870e5e23e2af7cc950f0a3342ac8c1db03b214d4ac85309836a451c98454598fae5164420853309b922a638785751151437e0ff90de89c716dc27153d18aba4f42ad3c55d2b4d4c7e399931e994f159c6534ded8abe37b28ecd21f23b12f0610f8bc097ab142c5ea4061871e01829d2c57f2749511627c944489af13c426b5431831250c2971c4f925c54a262b19288a2ff158c8bf53618abe4d82941c563250520b6278882c8a0f00d428345898aca140c07a8588abdb126435755eb869657a6379871ea3e3150c8f84bff81ea03cc5ff54c589f64a44a6255e7881a0f0aaa9c0f52aa6136aaf2c7632645578e22e84de8b13117c2c4529189f64a4233ec67d08c6121a2c6c0f90b19578627b8cc0abbf31fc3c28cb0abbb0e441c38c58abb732643c28cd8914713ec07a8565110a117c4318589036a228aaecc6450e3d575e14e8e96abab18ecae9c051047d57461cf8380ab9f18f438f5535a7b254d411f55cd8d1a099aae5c1251cb95726288850f062518063008700ab7703e4add55c790d21362233c46709d157162ba852cab871a2c24555c1803e009421a810b09d156fe3418752a52306d48a380f503b6076429c9290ab7b05e40ed4c13982629cc1c48a84ab731a14adc532f809a4cbaaddc3eb03b556e633c861caa2b08c40509514ab6f126c05f55b58dae568aad9c6c5099556c60d38264a7134e241ab55af89f631daad6d0d7050a41d2ad5c50f0e394bee11292faab53) (q (ReplayFast.packedGroup 6 0x464aa9ac5750eb154ae1f89644aa0b075443185350bcd53be21d882ca92b014c22a544b840a4a52a1bc15525954f5e98291ff1c23172c1bd4b9f8372158cafa4ad1973e384456853958ad237a29b1c5cf2a094d46a7784ed0b6a54aa5cfc151173d3f0e5e9878317a13ef62e395f29f7306e4b384fb18b924d425cfc153173d3e5e0dc93d69e6b1b2cb634eff979e1e1c5e84e8d8e1246fa708c15502a22b6248cd1e9279522b62e085e690ef06e49ca482182a250da3ddc05b08f601eca0286728f6b0e8c1d288148cd7189423a843d2b3619aa3c6d6190221056614281588e07013c48c42a38e9219ca090c63925ed01e602d80350c5611dcb2b812100f10a462bb91d082b33ecc3da82971f2e0a447dc862b02b211b415186b104fa5b6c456804d2dbe3f0c9b7863b1f7a1d1c33988731042124479a87031c22027c05096e10a5205ba248c03f0f190a8e151834f007e3cd2148c15908da0a5c7cb827d0c8e015411f83151f660a44708825b04aa3ef47d486210c9e0a6c3378fb510e25b7c1a183bd0f8a3f0c7d886eb09210a467d982971f2e015413e82911f865b7c3da4291852e3e5c02a827d0c8e056423686b10f763ea412b96db1f7a22b414d87471f6a19cc8be88771e6a1e8c018819705211eee14b8f9700aa09f4323823f062a0564236805d0f763cd4018819700fa1e7440d8fb106861ed240dc14129291eee14b8f9704fa191c8be87b585363ed23ccc3bd111d0a8e1a783511e6a3f0c151878c8e0b173ca2542a386a23f0c28a83431f621edc7d9415984fa0a5c7cb86b12db622b4026829b1f6a5b7c7e186291dfe38440ac917d069e18ec3238fbd1f7211ec381882710ee0a8c3394703806a11ec21f95ff0a26128c0b980211271056613e82971f2e1ac4b6d88ad009a0a6c7da96df1f8618a477f8e111e6a00c43828fb922c6206c25f85132a6a0c541a18fb11f660504375819702b21ed43dd94950f323ea438182571d191c16018827d052e3e5c35896db115a013414d8fb52dbe3f0c31485150e0a20a43d28fb3032e1edc1488fb108f60d0c7de93198c764dba382c03104fa0a5c7cb86b12db622b4026829b1f6a5b7c7e186290f1a11ec7de863b047e3ecc18a8343032e1c147d84eff852e3e5c358827d008e096c7de86212db622b414d8fb52dbe3f0c12a8fa91f66193c3a3866d10e20ef4b0a8eff025e4d127f7c0a31d1700640714e7ba1d2038a148c07d00fe016c08b93451dfd0a3e1488e811cf60a3c7454fd380924d8a744d4b90d8d37ce6f980c3018e2c82151c7471f650a461488fbf051a3f7a148c2a305223ed250dca1b1fae1d247f74a1b8e8a1d047e94623adc621e47dd8623008e286c1418e11024a3a22746c7471f793a264de8e618192285a6f9ca15019226ea50dd6e31f7621e4311804700aa00b4b70864104fa3a146f98a1b1d1e0d44363861329721c7c39e868d0a265bac7444a1badc63eec43c8623008e37cc02a8e8504fa5b84320917d1cc21bec28a8a1b1d1a28840958e869d1b1bec0238df30c8245f47308e7b00aa14bc2bb86c70d3a3a341648e7f066a065c5334fbb9f7639ec13f8e789f770a541418f9690f321e414c82831f6921e674082811cf5188e13e96e127aa0c54b7196df06863eec73f8e8f1cfa1bac50d9163263211b4289868f1d12188c3a388790ce5286e74783431cfa190413e917d1cc239fc742803f0a2a18bc3db84410f1a1b1c7478e851cc2145434e86a12dba273c297854309ce3a1c27f84f109fa286ab6eca2109fe3a1a7ddd6e104fa4f54320917d2dbe0a0c7e18f352dda1a747e08fbb0a261454b6e56ed84fa19043634fbb85063ecc1a18fb12dc2190413e917d1e6a3f0c18a86eb006e5bb48b18fb90c5e1edc22084a91f755bb6236868f1f7a188c32687470cde21e643988790e055bae312847b087e5ba6acd8672adcf184c36356e5a2fa0d44b6f871f2c2e147ca2456e384fa03a2b70c27d2db603a445656df86a24f62b6ed3191f715b6e14e82831f7d22b674582851cf5112604d88ac84d311848878269258e11248f256d983fe468ab6bc57927264d0ab6ac2072d454d96319843f26ca08b2b63d6c71bd9512e02a944a9ba337442dc8cf2ada70854108818325894fce1f3838b27e55b4603a84f902595b3e94d8558aafb55f4886568582fe1c9c1fa9684ad9b117c27c84dca4ab1a2c92a4c418f0a1e0c62056cb8f0230aab64c1530a315b1e42381b524f555fe39592d8a6cf171cabf524382a2490c0e347b1818a493c3d89366ab8b1c4cae256c58086028cb61c01901c95b062e684c68393171c0a981c8ad7f1a44b4e56bd8af65aee10085f2ad731b2c3b856b78b920314a8356b58e564b82b59d14726b55ac62c18d90ad5f0814b2a530d89ea4c32b56c09503615aae07996a987ee0762b53c073223d4d460dc80c509ea4d42b52d24f0f8d5a8e1ec9338ad43026c0d8569f8c721d42936c1b924d95a762bf848ead3708941108378abff1894aff5699837e1d8c20483c4ac97194434d82db2c955a5e2e7844309895a5627e937c8b231f5c42087d50bb6117c07c859109bd5a4e397858324821d5431b95e8884b0fe421256918232066ab47c3e325b15a3605780e4ad170c648515689ad022d62b43c22504460f22b42d44503b95a0e05c810ead032e2c37f8b8480f3) (ReplayFast.packedGroup 6 0x2f460d993eb17752f0e2e3856d251a5b225dfcdff176b4ab4774474b8e962f445da929503652ed60d98bb7176a07ec5314bb783fe4a525dac857036615ec87e8ad7176a5af45d644d78e4e0fcc26b4bb597762b745da89dd179601d40a9842125951d2e5e8874b16812b560dc889e93af03d4b424595a88a21542ca8bc68e97275c3a58ad514c62f4c0d9927f15ba26ac5e54ad5976e06ca3a5c1b3175a1d2c56a8bb7a89627723a5c1b30e96394a5cec391286d2cf61c881552451215e93f81b28a6f17240dc85d9092a13d49598bc72aa614dc3e9876b10ad2b6e0dc96a524292b5e2bd91ff0d1646c42e587530aa64e2a4ebc9d70366103c56b820725292b5e0d9927f15ab0dec94a4ad38e5e4cc252dc56d23e526ae2e3815307de591c20e8b9e88031da45e98bd1036610045d68a5b13ba5abc531927f17320e5c56e8bcb14c22d042f881ff178217344d54a6187d62e7a52dc40113af2eb41748b9893ab102ca3949ab8366394c5dd8401175a0e5c7e78bcb08762ed2200c1b31356100436b8b9d040e5c0a4d5c9ab081e06cc4eb8209040e4f5c4ea49d783664c145da44018366371c5a081b313a2275c4d581b308021d2e10489dc880326ac4ee81b327d6394c530856b08da1d2c8bc85f3085a16942a283e308022e643bb80f90d92298c52d8ad315aa1c948b44a5b8372117c0bc8b9f25ea13c45db49d7935606cc6e389d7041217cc2168e53085e2b5c2be83e307962efa4d5ca610e9606cc6e3811715b62e745e1856b1732044459e89ab1c22296c03a90f903722b5a708c11715b62e740d98dc70e962f0c5cc81111c222cf659e84f901ee3c92708cadb17861d2c5318bc981ea13e422f817925e647f25cec40f17392f0e0d9840f17672b6c9eb8bb495b727440d94a61836627443b48bd315b6276c0d98dc7167e1d2c20793d714c22ecc0bc91fd0f7a451c0da92e317862e7636b8b9c95b706cc6e3876917a62cfc3a5820927d64c142f98e5317722ecc56d857d179238445305705a92a4ab40d54fcf9f9e4d2c2298639143538460bc92888e971d2c9de4b9d83662e747089703973a16942f985450eed45a607c817f176a117c2cd927a974f49fc1bd4ba58b9a58ea5d1c0c51cad1d2e0d9874b13a3081cb2a474b8366371c5d3840f0ed22f4c3a5851306f610b421783e308020f2cb8191688e9706cc3a5927f14b91d2e0d9876917a61d2c93f8bc88e9706cc20793d71b8e1b5c3b48bd30e921d2c1c789d1250e1694b8049d1a2d22e8c5d289d102f201d427c92ec974f06cc6e3876917a60824729842d085e0f8c20083cb0be615f48b49703179229741c78ba6ae07298c7de8adb071e2b4aa24d44927b15c060d9927f06f6481a8b4cb3f22d228fab7fc221043e097a5dfca5b167a3ef45df56fd8b8e454a62bc5c9018a06e452f8c56adf72e7c20e8fbcadef07a40884bd3adee2f4a9c5c4872d3a190c9c556f98aa61ca496456f783664d662bd91978e564cc2036c06d232e4d62040c55f087613c422f8080adeb1becb01c38b246953260dc889aa807060c5a153878372376472a81d6a5231444a014ba183720314393935d02fe0fd43e987d50f92203ca648deb06420cb41b64845908a0f222c4c0f50b124a44b0149218e5a19dc3ac491fa3621a2c396872917521d4a0d9c91f124206cc9c38ba126664bbcb77c68d22371cb43948ba89807155c87780a10226446a5d4c6e726da1b925d0c1b318062eb49c38ba92dde2e82b79c3fb24b55bbe1ec842f06f65bae38992eea46f47340cd4ba983664e1c6018a63175a4bbc3468add246e2ea439787590aea0decaf9c3f9085948de48f89210df605ec1c39237179615d4384870f0eb21cb4373936b0dc94b7e1ec842ea4bb0ffc213525b83fa10b28f7c04525bd3bfe05690e0979f080c21741b3979e47bc0d98bad1dfe4bbc5e791ef03662eb477f868d179e47bc0d98bad1dfe55fc1f1872b296e298c37d872b123e2484b0092e10da61b3c5a091c710922e820d9c40f0a2606cc1bd925b23f22d0292dd25b13ba466c92e8ba8a4b7103c28981b306f6298c2df925b085e0f8c20183cb168257cc56e41b3a3362ea448f892103662d0492e89dd28e30ff4b1a525d822e4ef436486d7173226ac5e283f12c09496e207842d2c6a0dea8f7d19b24b62eb45e78bcb123e248492e8b41080647bc8b887351b4a1a1c11c962aa4b72f2c48f89211dfe1cac2ba925aa3df2e845d48add0b86247c49084030366298c2b4939523ce219c3b192e123de527c0df873103fa0f244ee90e52dd549765d48add24ba51c45d096ef2de30ff421656ef975a0f841c283cf1f9551c656e8bcf037205fc2e18bcb1ca23bfc5e88bad28e210b41f1842f26b60f2c3e987d50f92479c0e581cd029a030409f932500e6377453154719ca22f440bf85c3123e24844ee96ef14c60e3c7148bb5257a2f144d584fb28e15bbe0b3917b22e15bae44285e7176a14047068bbaa4bb2f2c5d496eb0aee247c490925d2dd62b745e78eff17a22eb42b3820313ba4ef436b8b99178a13ecb7056eb83a62f3c56e85c314c6083c9908b9907960f641f8960f1741581e2e09606adc3170c0dc932723c14fb69f6883eadbb47348fd55ff806a57fab6dc38f173d59c604d8210ac8b19a437d8d92ac3314acafac71302d5566e00f80290326))))) (q (q (q (ReplayFast.packedGroup 6 0x241a52dc10f253123b697a8dab2c41239e471899512220b4c00f88e7004a23b4479c10f243123b64c092ed11ce25442b484fb0bca4e342f3886723ce219433a88630bae005c0148025003e05ec52d88ed11e6142422f96b510a61c9c4824a5b8ad2296c0a9898494b705ec52d896f27724d9a488cd371329239e16985e513024e349768d370ad213ec2f38863228e005c014816d0bca083400f80a311ce05e45e388a3037223ca473c90d11ce244403a81531c11598e2ab9332ac930f8c9ad52f381f25aa292dc5cf1a690b4e30a861105a61b647f2c68d0dc90b4e7f282d30bca45cc3959333041d3f9601282d3003e04544c092f3122a3c1c07c893285a7260430a8611003e59248d182532d6a1b64b1083fb12a2186430486150c22598c92d893505a63f92b31cb3907e61b2c7f453cb82a64f2ab24c1fd2c8f5ad4b10c9650f0a266a4c3c151130e250ab0cc3d908554e0e0bc81b9270554161fd93aaa613170c0dc84fb01ea51649849504abeb082472955eb84124faa8a9c5c322a5237e45f88df002e007c051897100ea37faaedc45f12e53cfe0a98f3e9fff41b41498ffe920f03dc483557d871647f247fc8ff0f062412ab1c7831335312606f8c48aab7173c6b055538b9a17c2aa8c1ff1ca554764e78dbd1ae5543e2f2820e8eff102c3bf54ff886610d42bc95a4a8e710cc00b8437004a173487e92710ae24cb426286c501c5518e2058cf3031e5922a20c2531ab916362c6892ca3e7238c03a8972930f10cc0a6815323e6261a92dc4f71a6e25da7a3c40324b5357e6af9463063a0c9c7a3543790c622b2a05c5651ffb13dcb704eaf9d5e3ff41418e98a807153c3aa4339a10e4f5c19c9080a7af421c1979080a64f4c9c9ad53bf86623f129d4c0170052009400f9148a2df160c999855722dd4e364c785c312054cc60fd9330974703d45d1538b84124a5245ec957041222f2998c5cd241111260fb8448a5eb060c6c352f3930213dc47acd3712e51f0e3e4956288ff005c0148025003e11fc47688b311ea23cc0bd838b0ac647f403a843b0f8620c4aad52ed8866005c01485750b9e58648e852e5a5c622f2456c4f3115926ae0ca92e52596240c4d58984a5cb1e144c752e38af643f2965c433002e00a44e795f51ae54a760dc91cf24514a363979110a3e715d4389852ea327466c970959aa2d31c4c4ee4db78aee14aa200c207002e00a46db840102e5408e1ef94be93bb15dc4ee4d5fa8c6357c18d8325204544462ee857b2325414e0fe9620a07306e4a05935ca03b1cbc2f1818f23253f3e0dc944126b53f0e2d885ab0ab13abe14a827f1d5d384635194b497a70f7c0d945ff8bfe576c66a4bd1aaa2071a2ffc5ff19392f3676987491de12f2e5e587410e8a407414a8ecc97972f2c3a49023052a3b4a5e5d039052a3bc20adc6c302b52f2632295ea978b109c2178133177b07a4a6f4bbb82f64e325d9c173174f003c8294b9d9d2a09fc7554b99907212c25a1c15311212d061c381511e711bb63768c1095bf52747bd4add84ba4ea413344498306112256cc68d0dcd299603a8b9c8c034d9cb64862f0c01298e397874a94bb48640df950f0ec64444241966307c128fe8f391fc94571ccc187837c93bb059c29747b182ce57123a5c57b2661136627a87b088030f6421241b38e961cf42008fc3175a13645d981b289b31d2c39e8401036613644ee81951f862e9a4eec4d90e961cf420081b31f86298c1038bac89b32b7426c8ad9094606cc729846d14c647cc5159705022e03140748e8489b328fc53281b315ba1d2c39e84011f862eb426c8bc50b9a394c52e89dd21be10b421783e307962d047de8bca94bb045c0748a5c94cb2eec0d94a5d89fe48fa51fd2070365215e03a856b02f24bb43a48bc889b3117c3a5856b080206cc5e98857147e13e403a84811056451c0da92e51c222eb452e93eb173203dc26e84d90d9612545de4a5da51a06ca51fc4010e961cf47e1874b0ad62f4c2008a3f15be06cc4ef927f179a171c42b96c9109a20e4418819506f62f44278955b00e655f251fc8570e9606cc3c18bad15ba27741048e5317a22f2c27885c9092a117c0a996c71bce12bc36493be90af215c5318a2b8e9606cc515878313a22eb2515c40103665abc4ef485795b22f4c3a5856b080206cc42b814d145615f451f8adf0b920314b5b882d106601cc0da81b126ae500a51fcbd30e9615ac0d98783175a58ec10385bd03562b74039967894572b6424a8bd308be1d2c2b58a2b0b920314b5b882d106606d408f94fe90af1d2c20081b310ae29747298b4314ca28fc3c1820117592d0e0d98e530e9610046d781fb175a1e0c5a14a5d89f22b645e9845f0e9615ac2008a5d22d22b7c7e78bcca2d31d2c0d98783175a58ec2de8add1796146494e96b694bb13e456c8bd308be1d2c2b58a5d14563f3e6f380c50e824d5256cc74b080206cc8b48a5914ca17343c1970090af2f4c3a5856b0366215c965878315b245a47e74ad9a6ae20f441a86752d6e37b456c52cb88022b7c5e68a65037254748b44bd3836649fc5e9528d84022d025e9cbd323e745a421d8bcaa2d306cc2be874b080245a41038bad0f0643f465f5169836648245ddc5cd17753f3e1bd93eb14b12f4e5e5843b17a538463a5873d08023f0a5e9c74b0e7a10045e88fc306f5) (ReplayFast.packedGroup 6 0x74c4c08025003e11fc4a68115125e03e41f891e11e0a1f5c1018841117e5b3445e447f821a0b4c49493bd0d920ff48cd8061120616340e989810c2a186401286110c12007c98489511672230c08a80f907e2080c782406185a61634481810d0e7a018449491710a8a21dc1ec93211251018603088b708fe238a45bd19b125111fe4c288b712a1018600b802902da1cf430c8d7711c6263c23f898512a21bf4030447f87b211fa200c23126250b4e30c8609021a1cf4169927f0e2d0b4ea7f84331ae626142198d7312062604086858d05a610042eb85090ac225cc22f89510e4a05fc4298855108e1f54911935d12825b544cd42d392e622e4169897c917310cc6b984a3002e00a40b68433130a10ec45c88e304123cfa404c4f91011234e73582931cc5233e2be820a918b0a0c83148bd9a8625c21bac17f092a03e422f856b09e20dd245bc38f241d163645b858d131d22e647188c3120626144be897323e613d422f843b178522de0868915116e22e42a385f29177155c97048b98aae079c45c92d92ac522de48a8025003e22dc20490f1258a07fc08748b7922a22dc45c91ed12c922e61008964916f558c086458d8b1a245245ac72502f6214a459d1d106aa14aa451c349069614c243bc433002e00a40b594e90a5d20b6b69811c8b8301cc096458d821a1cf46c4810d0f02266c1fd81bf004a007c8fc92e103fa155c08781f488ff0c0c9c442d38b9a45e4a39410d85a64ea44ca858d0af617744c0847f021a17044b4872b2afe5804888919307c61b2469b8177289623c44aa8fb911711706086847f0b1a26544c09173120a06e42e092e31a6e25fc451897708be4acc9c588c48b8305dc0bf928d12a504362c68995105a21dc08685cb0c3218249cf93810e3d04364ca8877021a24444598017003e163410380a30c225102086c58d105a005c01285cd1166039400f82d3021a26543b48981116e1b2c2e088b5174623a245bc981116e3c2407a80f9116922de30a86110db122ce2c68995271621da458c2092609228e2bd8433086a4a5410493b3114622f427c896a914713d427888ba90ef11fc4b2482d932a4a942c6447f932a1634531847e8b834b8c496447f932a16344c0847f25c634dc4a3894509e217044a9872b2d1e580488886c9124e05dc43b88ee8b834b8c4a38d37128a20b42e088b6905b512c4d588d28b830fbc07a935710861f6c47781d98372076223fc58d132a260448190f30fae210423f88c328964b2c47193f3130911fe69b92e312fa4d5c4b942d385a6263c45185c1132a260400b80290af6407446f81fb259605b4458882d116615ec80e8981002e00949718d3701ca11fcb5a843312fe339c4c38d3c91675ad4472482d8af640740fd88b1259622cc46388dd25c634dc2e388db11b2031421d855f23e620b2459d2cb0af6407445992e3119d22ce2bd901d1162005c01492cb02da10cc01288b312924b8c69b815301ca251c9fb8944916715ec80e88b102f60e2c39392cb0bae005c012801f25c634dc07280a3116625ec66e896e916705ec1c587270bae14242b191fb0f7a576c42948b1a59622dc51088b111664b941c5817b1a6e4a2445d48df914617044ca857b203a2604473895111c64b8c69b912f071605ec729897d12e6237c944898491bf17342e588c7119f34dc23f48a38b8226544518433002e009400f92e31a6e0394b5e88b912ae255447880c5119e07ec46b92cb014601d467b8dfc919f22e44ab80c50866394c67b8e8491470b4c4af83fb0b120b4c47e83fb1b56170445f8017004a247407180c311464b142ab82d3117e26544c091b112e213e446f48a38b82009400f810e8b8326545db858d931e0b4e4ca89810866005c30a80290c220b4c451858d0bc6233c27988f5120e34dcb5a86d90b8240748d58d2f0aea250c0b588e519ce34b47c445c18b8213ccb5a8d3712ee1594308801f12a6094c48c81f70bce2394486890492335ad42e084f31a6e25dc2b289350bce218c0da8d8f01de2e42486c9871231241eb5a96f312d123d6451858d0ed25bccb1048cf919e5ad44bf48cf9302185430887690f0a255c36c892d0d9607f41fd91a31fd224b41f989468b1b4ea44c0899505a6228c69b896d0b1a233caf29620919f45cc69b88f50aca2434456886310ca451c0da87c91b1e03e4483893511d2233c9ae963507f2249a483c17911d2241c9ad8925121f0f8c9d5490d92fe14ec49648f592ee14ec495458d9a6e25b44c086c90b1a243cb33890c8b1b34dc47a896b0aca25b44c086150c2216343b486d88b1b25fc39587630b1923d669b896d11ea2602483c1512b0649b247ac6c92cce23d2479c56524f623b60da9436914726544c088c3114623b4364898125324ea2476c4fb0c2a18643088609122a57944cd853b1671228e16988ed12fa36ac47183fb1302230c27d85c124e6219c8f388a312a24eac4a09395120523b6b23899491cf060c012801f14b5228e012801f11e516261ed84268a7703e436583f728b214ea169c99505a6230c4c0899505a6179447388ed120e361c704938d0b1234dc4bb88a302fe59ec4a945899c12260469b858925334c24481458989f61dbc2c489729c1323b49d44d87a2e60842483d663130223b4483801f05a6009408686110c2a361c36c8f0913361b2c499490781ea)) (q (ReplayFast.packedGroup 6 0x3646da87570e8e30ec0a98afe81b309446a0803d0d7e355412382270002361415e8ceb04b236a4b2687e5104e1f74313819500ca088410b85af0a1a142c2888fb91b5a0a5c3fa8043237204d401593071a522b44052846d01b203c4a55843f1b4503c60a9814f135e4adc57d80f111d61e2a3facfb9053d1afe15e8ceb0002361412c82511a8200f41238da92c9a1f8c40983d59b520e763a4842107390af61288d41048e00046c282210a1e1434285854d0a7e01cc0cb81b114f60f546da964f0a2a1f946d187a30fea196c31c88df0c3a0af46858125052a01fc52a846d0d7e536a15ec2271b5a0a5c15e8a5491bf142c027965908da20766d3812b00fd1fd66da854b0a7e36a43ab874714fd0f5612382511a82065c01e80011b0a3ee46d695730fca209c3d183d51a161fd4694805b023e01da3facdad044214342888069015a00ac0278da31302369a1eacfb91b5a089c06082a1053f0af40d94251848e142c0b781950a2205cc0228ceb00a6368c319824b1a1600e411787e50f46049417f807e848f0c541988333063235046da8d970496342c288825123b2368c1238cea8497012cb1242479f7236b41238da908f60a8446f42478c6e582a000c001048e0cac18c8d9d073e365a123c29f1a16091c1b38d97044a092c8dc87f48497092c6948001048e0d9c6cb839f1b3a1f7c3fe841b05260b341774247853e342c12587dd0f8a0ef40008241044e091c12e42ff88ee369a123c3d5048e09142fe800900be0bfc6948d97044a46e21eac2cd1a5225ec0f48d54853f092c3f188130fba1f1400087f5103a0a7c6da83d506c610743a2839a87ab35543fa800104961f743e2881d0796089c14f85110a1e47246cb831306c20114285912e853f000412587dd0f8a1fd43f1881d053e47246cb881923b235040e2841d07a947662858511008a0d340b951c9879616cc2d882f9078d20766ce8d551b4235041cf8d9706ce2072220c4410952369a6d0c50b0a22011489747f58482089c12e4369a2223502125c24b0a161fd2000c2410a16152c2a68381239200043f587df06d21fd6319862d1b4636b45d58d0b052a52ea1b4c0010fd61f7c2a5854d04820e048e4824b845e00b4019803d19d635048c98d548003152c2a68241070247246d083690a161fd43e287dd000249dc1258da90bea08bc02080331b46525c67540018a16000402e822f2c9a33ac3198da9292e368a8e4c315063257246cb47f59b420da43fa82cb048d1fd68e48d9d1b420da42fe87f51b2e0bfc00491f28feb193c6d48da10fea36c41b4854b0a9a09041c0850f0a2208941898345068e35046da86db2c9e36b43f2882723b247ce1658244a3b3142c02f805d1a5233aca4b91b91b46342c2568440a39316cc2d883cb078946e6021850d0a2202b4aa151938a161444897c1a702d9444628585112aa9141629f944e878310f41e08504941b11dc254868f1419421e1408edca10309f414d82851d5a45f47324d3baa8e34ec1419064a03b407414a829d0506400a80ece911d3e09fc75b4e91850a0a5c7484fe9852a0a746bd4fc186665a2a7dcc63d2c153ebe00f8025021517fe39e85ff1c121e0464b4fa991120e7c6af4f858abe480a79fce0919313c2627f934e9e0b154c3ba84e69a7334e43ac4ec98e6a1cc40ad4e858b46139a270c5df0a9213842dd4e098bfe378e3c2878319a535de05b810a9aaf3b2c6bb8ece911322246ab8de31e920ccc7c24d8f98fe10ec64a4d878f062cda19cc3392102421a6bbc4a71d9135d600d802102150ce6b3a83389ac330f421d8c329aaf22246f1832b065e3d426a1c57d0bd534f61b387e891bf12b446f4d398e5e1cac2064d2d8772355a32bc7330cad33de0a4816c973b2e7414a82831ff1339e0df936899bb54dc07995a09747114c9a5969e9723069cb6192c29673171cafc4b0383fa514a541c0352371237e02088de833b15bc0ce4a6183a6543a040c5c5010120262b6880894b701049b249ab8ac65b224c3c5711ae92606315965692ff0a54a57497d81ea581246dc28511b525ee09794e092e3158c9b3496f893a59ca248c62f09211d3e377874e92db170cb17492f886e24ba271c5af09c525ae05e95088d5b02f435648a98b9e22a24abcd3900c1255617482e71759254e03091d8929b1d8caac4949870e47224a3c50f262125162b79526928713d495944af8b8a12ba49ac0df2ac124beae08060925b172ca7c492b869e01440b549279caa37aa492c72d0cb652da48ec6030c1e1cb433f8919aa6a1c7a488c5c3264d24361e89532920f010c9a248f59506054c58148ef8eca4c7a474d5d711cf0b040d948df8c66504411648dd8c5a438a46dc2c70156222a227c5cf089d236680f829d1d2922fe3518e4c917b398c7a7829d036522e67348e77063a399a45bc62d2965228619293be90ef21dc7d782c91f5121de16782c31f8104761fd81050239163604d911e821b05cc015818511410186086873d00c23624086858d120601840dc86150c3218443048877131e25944718397116e26145308b38916f238c2b784330c2a18643088609139e0534a9383eb167121de4c780612d5e2594461847f85d224ca169c3d90c2a1864012860907f24e041818d61077e1c5c1818baf04f5018608682d312524ef436483fd233601842c689030372) (q (ReplayFast.packedGroup 6 0x1dc02380d905625b7c6da80cf1b4636a4285854b0a7e092c6a08d990eae145419a8747187500fe0008d6700ee011c06c82b12dbe36d46d480cf1b46189418a834f068636646a08d970e8e00fc37582171049033e6d480011ace01dc02380d9043e142c2a5854d0a7e1ee43238da701e20ac48dc936f2dbe34a41a18255013e36d43ab8123019d03c628580011ace1ee403b8da729ba36a402380d90b5e152c2a685a10a7e342c2658129056649f4b6f834304aa027c6da8757019f36646cb837f1b0a1d1c1b389f880ef366467580d90002359c2a6853f045235040d8819700ee36a4117814f1a16013415880cf01e25b7c53a83351b69053e03b80011ace14fc2858549029e33ac092822f00ee36a40008d6701b208a46a081970a7e15340d885491b461234541847b095a29d46d683351f7236d2117c0771b5233ac0008d6701b208a46a081970a7e15340d8850b0a92152c1a88db50eae1d1c55485151b46053e24787b880ef33ac0008d6701b208a46a0814f1a16095c03b42298a161444028834f02e501de6c2805d005e049406c819700ee1e74114822b1b2e0c6c40d422b8a1e14442a5854d2ba20c4a114c0d90002359c18a83431036365a0a7c0011ace18ec67580d90a96153429f804d056208fc8be8257062a0d0c6a081b11b0a0dfc6cb8031032e206c02e83670f3a204452b807705d60e6206cc0011ace03640a783490455053e11780d91b3a00046b3814f1b5a0a6c6cc841b04622eb20a7c0011ace08bc06c8d9d0a9615346cc841b029e0d2c6cb822904aa36141bf836718b108a66a0822f1b3a366420d854d0a7e33ac0d88197152d053e6ce8d99083608a42858bab1b4608bc6a0854d0a7e36d40a785150c5e2a4c0d8822901b20c540008d67043e46e412d82551a5236a46c2874700a61e64383422f9a8200046b380d904560d2c6da840f029e08bc6d185150452087c285854d0a7e2aac0d8918303f2080c8dc8b85144234a40798c06845f00046b380d9069636d411483151b3a142ca6e8bab094636b414d86290d7217ec440414f9b6a366411480011ace087c285854b0a7e065c6758d55237204d4694814f1b46525c6d487571b4e1d1c0918a26829f36d40008d67043e08a40cb8ceb237234a46aa81350a1614540a78a20845716c42d983c684533674685829901b200046b38171846206ca06cc0011ace142c288956f1b3a144428785b10b660f1c1898363078a0fe41b98d8501b2342c6cc841b1a820cb40e28af481b3366420d80011ace087c9e68dad0536036412d91b91b5234a432782cd17f903660008d67009a366420d850b0a2233ac06c81711a82065c1968a7281b3142c288854d0a7e59a2067c5490a7e123a029c64f2c2901260249198807b0b3c26a40098bfe3cfa000cd99044e00046c28221048e00246ce841b052600f432d80530fc61f7c40987fd01b20bb41148d2905aa36c4067850f0a1a18d49b542299b3a106c285875b06c609641cc8ceb032a065c6a08d5522220ae41bd40d9829e34a40348d9d083603620a7c1231b4d036632d825304b20d8c6758399024a06540cb83691a15014e0048d9d0526091c114822b00a618b46d6403d801236741498227007a033e15d81b2807b014c01e8d5480a7142c02080391b462eac685403d8002361401e8ceb00ca091c0048d9d052636a4313822b0fca1eac110850d0a161444029804923322eac0158da70946342c0528129019d014e01e8ceb001236741498da9044e368c02982b90365014e0008d8500ca091c0048d9d0526189c11587e31026010c09a91931a82014c23680a3032a0e72029c24700123674149862704561f9441380011b0a0884287850d0ff212446d88db50cc24db201ec22700e6099a004cd55048e00046c2850b0012014c6d081351a8200f406c827d052e03a46d684a31756369c6d18633045e1f94413843d08ea053a06ccda11a8200f40008d85048e08a43f3885f01b20a8c0a7c2591b5103666d08d41007a091c11487e3102600046c28065008604d423680a304b206541ea40538012091c1138ceb01b2014c13340f188fa369a06cc0330a1609f414b8dad1756368c6d3863308ee08bc3f288270f4610f402d84a31a5204c4074405399d600cc12380011b0a0884286851104521f943d1805300b634a403480ad0056012c6a081971039016e02d811f00f5014e675850b08da03646a0804b2cb2014a06ccceb0066091c11487e50f46065c46f805385fe368a004c0d9048e00046c2850b1a1600e414a82290fba1f943e287ab0f4603c412c8ceb024a002423682ff1b4618e4b2c845300a6128c6a080cf032e001c03b4009824a587c03f807b1a52065c0048d4106a60d146da8d972ca20d8c3ad40f19a1600e4123829504521f8c4098da9073a36a411382671a1600046c282210b6616bc286850b0a2201940a782511b46012401580bf026603c451042519a160a5452d821788ea369a0a7cda11a82189c01c8247052a08a43f3885f0fca1eac3ee87c501b200046c28153029e0ddc6948133042e01246d185151b6a0d1c6cb82511b621934336838f05f509462a5854d03a20df40f492f0842f00e4123829504521f943d580011b0a0194110850d0a2200ac05280cb01e304a46d340d9848e00046c2850b0a9614fc1288d41057a33ac35f82591b52) (ReplayFast.packedGroup 6 0xac497d90df23ea099a989c1050272036c8c3943129e94c463c28c4a992357bc6484f0fa83a125c9534c4185860b1c7874c2f985e3104b658c28a5f7041436b840928594ba608e90df12c626643c2898aa407097c8fac68d001122ae08284eb09da16dc4555083820a00aca189083283904760fe811ca063169c1e34fff9ffe0a4c14a8ee09fff40c414c8ea2850f3ffc901828723e9480e90190288e771bbc39d52e5a5ca4b7414b8fc0a5cb0c6418e94689b6b36d473152dd9d260a748094c1784064c9253dcc17071e29ea967d46128bd4ace81d92b328c94b2e5ce8319063a3d3a960c31b1aa54ace18e8d52903f3bcc1948ec280a70b3440f8052a54f003c00c80eaa53304d42174ffb9e1a0b1c7fd528da0e60b547894bd1878e16dc5e8919e8f7700d43dd5277886e2f42936c5a30b4e02fa915ce2720e600f601e903ea41f37ec76f803d1d4d480e1408ffea3eb09fc83651f39f3a09fc7da51d9886a10dc2738060a3a306cc801d67727c20a0414d90029d6f3adc0d951c9a3920a6414d8ecea3933b1c14e90ac8f270c1c3c951bd886a10dc03091b9a332139a8a8c54322a1466624186ad09d1464e02484869b971b7c43e825e98db19ec30e4c0d82f225c44238427228e5922559cc6d181a2e246668ab3166606e41f88dcb12e13e162e28f84a30715bcab34c05980a406413f9062980b0a041498ff897ef1b8c32a86e697a310d4274806094db0f4c6028bf714da03245e85087802a009c0b692faa0eb06e40bc96dd039141c627e89109d77367c770828320e9367e14c82811d75344e6898d9f05323432689c2830502344a75bd1831d6e0a0c8434eb7a30641c414c8eb6a3070a6c14e82851d593686010801301d533a66d0827f19d145f6166903ea25f0cd47d351239f7606ca888c01b001e05ca0e7c1570b8e073c9115077a00e0a5c842501f809601346af4fa582b23e947dfc1591f7d3e9613f8fa4983f04142754c1b9832307c3c08c1a9fcf011c12d93d90ea53f667ec8f5920ce0ca482b4fd99fb23d8c18d90609fb30cd418e8f569fa33aec14e907c9f8f0a0c1428e729f6f4f5469d4dcfa89247426a9cd531b9d3d3e75182832009373e7fc8285203d33a66d082851e9d0a861508ce91a0d2b7e14b949d29162b7a6dfc2971d860c647674ce9852e36fc18c8dce854333a4150829d1af90a8618c82a11b7d3e862c186fb23e93e7e010801301c53cfe00894669d3302c449c4d6b863a35aa741c1a71c0301140b54de1853a407a6dac2831e8536c619e827f1eb136b631d917c9b5336a4819827f20ed36a6142941a9b4f19149b74da3887613f46e44da19ec20a5c7a14d9d809e59626ccc0c32c252f461ca81510ade2f426cbc12b023e572a6c2cee7052e3a626b3c78b2c1a4f926aac3db03650a3614683db26710a360d983fd0ec609f46aa8fe71ace087c320828d0d4655dc012827a851b359c1fe8d551fce09f47db8d851d060a347ec9171277a0f64a2d4d8587fa58649e64d6787fa3e7c6b3827f1f6d359e1fe8f9f1aaa3f9c68b82951d0535561fe815904fa0a5c14e829b1f3e3a0c7ec80b107b209ec302936e9a8305e42b489109a533e847e883191f8d342e2e7857523a1249e493935c9a1316943bb4cfd8ec655da675c2030136589c12e863b04c91f6627384e90d9203bc3ec8770976758dc5d947c182a61f048fd4ce7801e08dc56e4c3b82fe244261ac76307912ff613d86ad038616ea5dcc1b919e92e3e2a5937693a715fc39589d295ff4bbc88d875895a30fecb0c49c193821d4a554cd7323962e3a553c3cf02ae1e5452bd1131bd912062b6882f23ce4ba42404a558812339a087c0b7021d26be091812b1c0123ae18586f891bf088c1d88d089103173c90948278aea1562412c5cf24cd0ace32082b322f92076142811f058e236c40dd3a705e120466f08aa70aba158c55747f98712293a3b0ca6917b510fe3af8761087d1fd697786452c5514d63e385352d651f8e00792dc8f6f1b1406f84ca8f47160c490479d849e0e023ccc15702a22a4a3c5c01125811df698794d08e3b05545884707872a055437f8f7c8d7f18e431b91d08c9f05447cb96811ef917fe98485fb8dae3302286d2a703e91356b4d894e899b154c3be4491841a10b2246c5c311091106104842e887f46f4a13441ba4fe05ba1eac65f08d50e760a8894486ef1d64a5b857b041d0b6616c82df209d0da615c834fa7be06ca1a2c64122450d0e15d967703650bfe320863d11110bee24b92cf24cd0bb62c191f4857b152c2a6837c85470a6414e8dda84a30ab40d94247855206ca115c2230a1e1434115414f8b5e142c2d0814e845f088c287850d0d46190430e422b8d4648aa114c3d90011085e15281b2829f132ca6e40f186e64a2a06cc3dd0365033e0f4820e80ef0acc0d9403f859233f2000c0011ace01dc12d80011ace03640788db5019e368c01f8d0b007636a43128d99042e053c1a783431a82365c28a87b70881085e0008d6701b203c46da8da91b321d1c29f854b0eae00fc68580cf1b4616bc2d086411b5a133414e84ad046a2ee20a7c0011ace036403b80f11b6a36a46cc87470a7e152c3ab803f1a16033c6d180470b5e168411f82b304aa36b4266822b095a365c18e8c3481e3143c285854b0a7e19141a887590e3900fe01f80011ace)))) (q (q (ReplayFast.packedGroup 6 0xf8c3278a6d0be6156c9c58b8502f24fa43ea91e71676067c0cd8151085e0f6453d8cce96772e94039813d027e2cecb168190986b10b4536c64f174a29b41fc8c351bfe15e48ff96d708c2168c27481d10d1e443ca6e825e9bff193c1048a6d07f22e9499c8cb9144203146ff8a2119725b149b38ca909fe397460380f317094d9e97892e69bff32e451080c51bfe32a427f800b247e2b7299cca2100ea32a2890c57b123530d653683f907fa193c5d28c35267215e4269868f22421b9c02486bd26cb121c9a9c4630db1448634793492242099299ccba51972193c1048a21195201d466084d9170930d632782091442103c61a4a6d8b1229b26ffcdff09fe32a25ecc6c30d0a1b9a536c64f0412103c1bd892f084e4ce45d28cb90c9e082451080c50b920f2c1ec8b85037207343e39147254203cc5368bd8a673193c2bd92a50b4a169cb43891aa47f003cb61459382f21c8c1fb8592968313fc03a923f2d8a3852491d52d1f623302327cb2d15562e9465c85d11996193c1fd88f92de6288406285012c82219c43691e70f66248c6339395275630f2491cb8f243246cc077958d1951193e6658569174a32e42e48b4126722e1463381b926a6193c4918c3ca6a74d4c9d583e31a814ce62b48b8f170a05e477e933912212d065a08ccaa6af16d42db83c2a6a732e427e934fa74a32a299cc983130a13f42798ca9257a3302989c00f00862b7297dc763250d2e96251893725f62e9466552fba6264fac97d53278ea61ca438f531f81ea117c27c9352a6274bec938820904022884971931319822aac5c28ca910ae333a989d0fd0a8649c42e684972617441c978932d268a1b146ce52fb894624dc665525181de4a826cec6e7098a3674265523d8d8a3124a4b86e68bff17fc51051f9841a10ba21fc40b087e33ca886c6390dcd442636291ac926f24dc59650f7a6f25aaa70fc6bb1c3d43c61ee82312382097c0d38400985f0284b5f497dad260df249bc93712fa30bc5565083879e30f2617d5f72bdd13be277806092fb24dc617897d1e7b466c5c74c2facd625f66d58c2f171e4ef436486d7170a3bf41468203144225f46604efd98ce0fc46034c2fa2e633446d585c318ce260c4c28b8526ba451c4318c2f07b22f3c5108885123e32a2617c58312424ccc977868d0feb1ca43fa871e926f2cb4617893718d331a43b495ee987f05441c88f72985f24dc61f8c2e98d3466c6684c3fa34607f4510840f27360f6c61ac37b05ce301a617c93715562d061fc93ab16812e3e6688781199d2d068cd83f919a2170c5c28c3d180e0fdc9cb960e926f24dc65c4b2f82f20fac9ad4ad181ae48f249bc5e5126e2b4410795ef2d6a2ab2568c93715a22cbc1ec932119a12cbe32781fd07f606fc66892e1277a155c36b92c52c6e450452a8c3510230f6ca4f464f82de1794668917310221c6c5558ccf29b2319c5968c3d170a301c1f8864e95a324dc3c08ccf18ce2cb45558ad1187a0f6460393af155615a4596898513062e14b70868d25de2b643728aff0c7a1c2c35d857f0c3a32a436a95e095a3170c0bd898513060e1c9ca87bd23ce451c433935d24f22e142f181fd037e288471484fb195233042bf868b221e5664ac9910909ca4b1c22285a103ca47942ac496ba93e5a624a4d1e7272924ee8f291b0926f24dc49d88bb2bdd24ee49b8ad1126e25240b791f91275252663383fb15a22cb4555816f187a054479e83f3180d24f606181c6926f24dc49e8949155625ac556cccf0f0e32524b5c9852bde5794abf83e30d9e1b4c5c28983165a17ec6a091c709ee274c6544949926e24f4b518cd0927b3344b788aab192a2e146338b2d104230f249dcaad18d22cbc5a08c3e926f1da45c295412bde4f246338b2d15564d6c3ea91e7272a4b7c61e49238e4e0fd44a4960e917722ec87848f98ec623e248dc68d15fd215e27c8856922f43dc6ee48f9837e178c20492e1171e38ba455c57b24a1213ea8c930b22191dfe4b58d2c89c3182ca768aa885ff15f40fd8183035904de2e69212823b01ac2a485bb09c25a0a047c10524ee047404781371156245c48d877f109e509417f86db04cd0bfe082813924ee568c2758db3093a036c17f86c6909f088c42788f904c61a34a76477f820a49dc455877f1237087c9e6942502711dfe082813703fa49dc86f891b04425094133868d0efe30ba48dc25f04ba1a34a12893d126e1e1c49d491782d63a0c025813891f304d41b448cd8daa561a455c6e7026e07f4047811d020a49dc47c81351d06509412d95d70582089445588cd175a0e447b248f9826e07f408e90df11f2087c111877f20060aec491891b0f0a2eb247cc10502721b9c343927711f2095c989936e8eff04143bf48f9820a23e43bfc6d709da1dfc2348adc91f31b9c346813703fa437c00448ab826a5094aeb82c1122d213e112821f063d1e6657a8a73184630a46108c2702a6368a38ec7990e3a28ca0f9c753001104de08292fb020a047409b855509d216d493b90830b6e345209bc10524ee420c45586d7023a07b42db84e90aa607cc47c842f1df9023e08e810524ee07dc0c188ab03da07cc2db84e9011e420c21785b709d2154c36b88f91df9023e0479491026e517442752fb827a010c09d52e9a4ee509409e411d823a041497d92e924ee50941f081050272) (q (ReplayFast.packedGroup 6 0x5d455c44138dd6298c0a986eb176e4b8c2e392ef0df6580c4b8884d1062318456b89fb0ac64ed462e9283087613fc95d421d8bb2158c284960302f625f41c5872707d245d43de87bf23ce214c218862f101a229c33a9611043a104c1b6488f93b631ca3e2d2e315ad1bae0ba87c5111e1bac380851302de054c3ae8785080a310c605839107da3dca375c51302de2ae46398c4b080a1baa447c7c502ea223c3c28ab11886090c605488f8a2605bc2e3840f157223d42b1817b12fa0e2c8ba87bf23ce10e43e4886719ae312c2f383cf038e03042548cbf09921b141f08f708f8b46ac0ba875d02ea0c543e287850287302c0a18ab08f8b2ae49dc9602828726344c481428ebb31cc3c28c6a8e031e14558411da43204742ac424387220f3c0a983ed0e4e25f40bd87bd0f7e203445387c92c224894a04414387da1c9c4be838b2c0605ec3de87bf23ce45d440688a70cea18bcb08836d0486050a375c419187d1a167d0853481f7103c1f480fb1689194e62286851711105e17581b28827194c0a141cbadf6104c0dc85c703961f2c8f38563113a105c91446998336049c0e446018b8e144c0628d6109610bee2e682fa8b3b08c45d78301a44e0d5a0a1c6eb0ac617642e385090c021c043ae888f0ee21f1434c83010286167247ac15711e91a160dc8563079e1a12631d1651bd927ce39385d926ba05fc8a249db997e2ae42058cb092fb158c9e5440b82f60e2c94443838e5e061c4be417582ea0f3c925838318c627e42be840b2a5a43f48cd89f31a46276a4f9c9c905d22d2a0bad24b02ea102c4f982e917b5318e9258c630816103c9b3c2e91edd492e8cd81750816492c5c58c471a4631ba925d66f07051f4624a84f30fa105d61c1914b02e9441636b910498c7102c513490d837243cc72a890c82eb107c2058c6f070605d42be840b18c6492c5138b8b21fa315c65e524bacda0e0a631c1752d5e0e0a62fc55f2a7d27e60fd924a93b7318c4fc8fb118bd05d69b393690816276c207908f18de2e2c4c981b921e605fc1f387d3228e05d433a886310d6289c9bb8cbd0d8a312437186e7087218e436795a724021bec4a653779326103c847855d2d2a22b49b6ccad257a33129b5c5450aae5a829b4c40b2399276e205851313b60e0a435c4fb0a0614044358cc493b71d8c925966f081206fc0c689daa6cf102c669486b995a21ac65e51cd83660b9460750f198de0f946074de78c061a1cb154b9788be13c46f349dba1e2276c17482eb172d276e4f582e513b53f360b196ac8d0b2cf48e687948707466c2058ab508161a142058383117607fc61ecc0f05d2289a342cb8b27e631ba1c1c40b156a0e0c205868507c65bec5c54685881e083c2108fcc8707102c55a8409081617842078513187a1cdc0c789d519e637441c1908f0da616c42dc91df042a07d49b381330d0a1b9c31f848aa5730e2c6374c3d881617842078763037e4b848e888bb1ffa5a1c2a587310e6a1b5c10a813100c231bc1c5851318de30f40bd8e1f257245d27e6c4191f994d9e2c2951ea2eb171c8fd917513554a5e10a88baa3a3102471751c581222b727fed2e10812155c9624fcb881206fc1e440799c7242b485390a900f23c82205d5f7081507ae0f58c3c94fb10847e54a798576474253ad01d053d29c6420866babc653ca205d35908151936326866a94cf192c94b440ba38a102c8cd957f07c65bec3b193230dae1cac8d88a9914ce0f3c9b34a6794fa299c5388a791ffa29d29b3c72b23622a64abf83e32df606e497786fb113e2a02205d1c52afe4d9c205840f041e2944289816f02a6108479c5367a38a5ad499cc51302de103c1079339148a290c0ab83851e714ce60a98f3907220e2c5a851c5a38a4ce437d85132bca1b3c3698957238e421c1e594c911c14ce62898dbb12ae4eb41128015004e087c0b6835ca38b579436b80610e564b8436986cf0d1a1d4c48991c68a6b06e43ca8535113d43e64fa8d2313f5408e2bf87509bff04148e24c3d8ba2366a61ac3cf18852d7e8e388ef291e1872597c3cf15012aae04f9348873b333c55585ff186a32a499c8dff2a5a301c8cd8b5f0ade0e5c5c28cc118ce06e45978179128a0e7407c87250faa053461e90f910c2203c039836d06e20b9417c8241204606ca9a7c6c30d0e1b9a5afc3e507d62d7a99ccccf195217fc61a8dff117607fc664ca2105d2301a556caad1991408e1ee823104c259141af4f3d8bae15bc9f384f908be1ef40da944311693bf61c895669bff1e0c6684ca98bfe325261acaad19952e9607b96cc905b102441643d187a206ca2ffc5ff16592e3e24e86ae8c9f080cb2a45ff8bfe193c6d58b848bff30d43278ba5197232a42ff917318ce2e3c5108dff187a2e846684dffa2e606e465c85c919a2301c87b934e971f32a463381b9040610bc21683cb07b60f8c0d992751caa54e22ffc64f186a32a45c793bd1dfa1b2414682030bfd32a6b358f3c986b193c4e88cca96831a34118962a967708c48118a6da89a0aea327cb2d1556193c5368a7b87f608042164a6d94f6193c5369305174a288465c8b41195129ee536842f0c9e29b461a938b07b20f6c1d08a7b0e36333c0d98fbb027e096c50d4a7b8c9e29b42f9854322f2168c53d84e9186a4e2c5d283d907b60e7c38d8191203e30f253dcc3507f2) (ReplayFast.packedGroup 6 0x17ea553c4f1256124362ba8ad2904317ec486878526221d744108ab8921b30d467c8ab11886583c77e896d0ada0dbc65545fb8bf62e1a2c0c7130b0123b6b7584929153466c454409d8d160272454d5f72bca1b4c36b89570e5617842ba850b245a1c2438791bf003a009c0c98559236211aa0b2c165089d21561e7960e8feb0f8cb0745fb8f0a2e322c0d2210b01124e04780fb081e332c2e195ef126e57945c28c07092617ea3ecd1c725dd124e0dc87d0811f03ec04784931992172c952476bac6e43d208ec1bf0bc60472249c493011e2e222c0c7130b01161ea468756823b1cbc08e45818f62059c8b4911f291a1d4a26fc50b1152173c26bd1272cc9124e04784932d6a277a249d6b514510fa639691e5224e4aa2047cbb70b02023c3c284491561023e2c0878501f616043ec8c350f86178c047818f2432040408285750a161cbc2ac91b30cb211aa047c7c30ed2263c3ae817b07160fa46218c0b02a2124c65d82e50366023c2cb876b244a1f1c3e5880d036a479cb088de9059a14cc2b684df19564a7c661408f9316310c39385750a1617642f1808f0fea1c243878855195615b426b85871986117408288cd2df2156242ad39129e6118c0ad47f58d1a262c3a8874b15b1023e2aa818929e632ac26b8cc3172a023a249c49318151f6607d85812dd61f0e3b4840f0c0357bc6654581976e5ad42c080fb081e18042248cd7197e15d428585e3157215a43e1872f031e48642ac80ef020a117466388ed25251f0e66b8ab90ad25bac9888cbf081e1d749ca91e710ce49e445684fd198e4a7caef4685830200aa300d5ef199906060af81808b035ad4608849395b20b9410e440b9f6a3e7413f81b2849f1a2ca944175879e312a07dc24f02ea03ecb578c3c8487171c631417582ea03ec2c08b8a82eb05d407d8c3c843b1b140d94175849e07fc9f58bc103a603ecb6c96af02ea087455a8c0f0486124a0bac0fb02ea2adc65f8caf081631c22c0c143156914d62e695b2843b03ec55a821d18dd058e080816289272e2cb6c8c6e82c708140c181bd21be0184902802b02c60bfa180c30106b1104e21090a488231604a88424f82ea03ec126c40f1c1103ee20980fb049e093420892e328961a140dc83ef09260f3c29a87950df61f1c176914703b203bc1e781b90f2a1f1c0da91471a4643e4630930d154e31948858c5c89271a142498a631839124e1f7944b25c61c9c879817f186e27d456b87d3106a1f540dc85d90a1230cc2af84ff288a21543008c3908ba165c24987d88d0b2d641e7815728964b8c5be89cb018a263456b8b768823093c20980fb049a072c3c283ef186a10443428c42882330bc62143d1ace2494a04ec09d2d39093607d824f082609341e88a630b8e160c49092e328962d040d9841113f60ba45f14411837243cc48687d30f86285a1e8d2e315ae512c28989cb16fa2ddc062843b14c62d841f4858312424b8c56b944b081e1a349778d3926962d040748ee2849b03ec2fc8413081e0f44697824c8477058c11d835687a3093c0ba841301f62d7c1e8840f0422103c206841087a303ec209824f16be1fd41e84b5f8396171c3c2840f18d62ace89a814d15651fd634687f496931b1449a8c490dc21a2c3dc424f81f6104c0ba824e94af1aec264437d87420e9c1be424f94ae298c1278a57171a06e466b8c4b0aba0f3c7d0889e91eb026c929424f94ae298c52b85f91a5e103c126c1870e5e0c0c1bf91852be2160c3468fcd049a093c47a8757233e00ac5af83530e2209e48944a579692512c52b4c3fa3ca530a5a4cb8d081e335c63990f30fa619d499992ef0aae1becb1f88f49567598c47ac5832d4208448dd47f58136349a3a5c72d0e52056a229d34b2b7e114a329c57b12421a343a592ef2dfe1ca43fa41cb8f0a2e1a0a1c153039503ee209817501f61e1420785e5041e144c0a1816f11ea2ae479c83912621050e0a1865315725bec5c6459d87ba1672329c3030e5e1a341f194bd0eb1050e2f292ef15725bd43ae40fb882605d43298ab31692144c0b7868d082605d4207840d01f6050c2bd92ef0e962484b7f86fb0e521fd4b018c3f1839050e99c8143185f348c6354ab382ea104c3298ab31693298c5a493b9156225c4423914727d22e1a5a4c3ed07de2d22559c3150d1a104c0a1857b25de2484b7f86fb0e162d041e887f52992580c5b047f58d1a238c5d440fb87da03ea0a1c14318d5194e34685131566194c2bd8a6325de1d2c49087f48ca7194c55c4ab39566298c66b4ab38a264bbc37d8ab325de1c2c388868d0af64b8c49096ff16822b64363861517512ebe062898c9737154c61748318192284a209c4132cda20c40ba8a5717131e145a2ca23165f0ba46054a579452277e1748c1093b70f74a5f498993120ba41758b9a9313277c17289ee9063112420947cd997e1e1465d407f8ce6501403f4771989206ca375c76f1ce9104e3758a630825162e345910e8827104c3758bb7106226249718aa1165e144c34689db134e2a2c54080c50e4e0fa40ab8417038e1f1c3e686e70dca2f6445388390d621b249ce8771154a13d42c549dba5c62a8459789a7153a2a040628157131b295c0e34989a5c62b5c5db92e30af61a3497786fb0e221d6449096ff1542269c4718a9d018a157c21d84ff26aa5be455248318826))) (q (ReplayFast.packedGroup 6 0x171c2b0822713ea27b48a583eb13f61c941c690f30f861f4c17c867505ca075e2ce81b282c7089c0a1893102c627e45ff416394522e344cc8c4b02c658220a1c93101f60cfc2b085090bae176c0dc81431572269c8cd952d2a4255045458aa503ae1c943ed885908ba117c5558a9c8baf24c419f850924fe03ec405888f2a5a23843a289df185e29445b08b8302f625f48ba85d70f7a10e445a845f250a2dda4efd52d00c2269c46089cb13f605ec8ba840925c210e467e85450aa643f4ac4953a911f24c419f8a29171a07fc5e093eb111d202e405919b2db22e32470c931067e03ec4ef8c2f14a22d844709234985f07fc45d49df81f6269c4fd83972469058e8c28162926324c419f814313be0ba420f8a6f2a5a15f460090fd1f622fea603c0c51e112f1624d932c9263277c4988bc523362d825e2cb4d2a5a2e0c07b8117022203ec1c68bc50afa43f45be84f51e492f1608b80fb081e29441058f3d260a2dda498c2e905d624c449981b3171f102452ed34f19f9248e70f84c48a7b13e429e47d1829a01cc17f43cf87ba056c118827505750cfe93f808f073a0cfcb578a20867f49fc047839d0afa0cfc87e8cd1197254b4660841f1f610cfe93f808f171e0e72113d27f044e297407d808f073a5abc510878324fe023c1138a5d073a15f41e790fd19a2248c65c42278fa20cfc1138bc5044e0cfc5ffd6af13952f164fc8ba5ad5e28a25c8c16f2709202e8cd8a28867f03ec3c1833f1016089a5c7d66d1709202e1e780fb1016584c0628cbf13f22df2405d27f170a49fc4fc8cd0867f4d7c113c0fb07260f3c93f808f073a15842e381570dfe202c19f82f9044e0c540b7871b1abd21ae43587d6939f4be44e74b8990760f124c3d1ef130d24b62b885cb249a03943c5892c95b713d456d4b5f80862e424a1c1b91285251e30c8946969747646d94b1181ae456a56bc29d1d212ade0989344956713d49274aad8ec63f2a483c2ab1d31174e3b285d2917f04bc48342ad855a22fa553c34b285d26ae2e389aa930300d44c0497f8c4e25fa52ed16701f529162ff8b1082cb15dc0b244e38b52138a4cbc78701f5023e39e808e93271b4c36786d700c2187229ec5d70a7926162028a5c930702dc5e249538e5a5be24a6c2cd2cbd22d62b788b492971914b7249378c7a3a22476c73d2d1123861c68397148922a639c88a891a343a4a9748a98aa61ccc964489d8386126c8fb486b908220823e8c78301f505d693e951c81f703ec0478175199d1f0e0bf91eb21e51ec65ff8797969603dc5c04175a4fe05d23c7c307251d179e3658ba489df057cb4b444b89ee32b20bac08f081e05d40ded19b0011067e3688277171d05d60ba808f1bc505d60ba819e82bf126c706844302be1e3a0cfc08f081e1ec20bac19f0f86023c20784ef02ea00240de844b011e06e44ab85c3081e3dbc4c987d1198a21548e6444b811e255c2e187c3033e264c6378cbd089643cc65691472842159443185e7198906f60478b8a82eb15dc2f18183037e07dcb3781bd02ea53943cb9491132e484242ac6d72c023b243714821892a2a9a3e1c08f01f6103c55647b1a6ce289a2fdcfb505863eb20cfc19f011e09320cfd19b011e43c441085fb0f6220844ab840f041e023c27790f10b862e2c4c98ab50f8606e40bc93e91a8215a43ea91e7033e0b9403981b3027e037c65e87d109fa4db2410c08f1041179e2f388ad09ee32f41b78cac9043255c3b18409037e4b84b438da5269e47323e1d2b915691ec6047840f1edd17ee277808f17162ad4513886b1a8117e6b4382650d0e31b2277c08f19a50dde9a781b2835f10d421b84ee82eb060c0fb81ae811f03ec0478175081e49fc977868d130a260c94a911b06ed124e89388450c390f9e8cf84de82eb03ec0ba890d07ce103c63443e7921a332a0e5c785145105d6249808f01f6072c3d88b450b8605d41e79083128224fc4fa8c1d21e6451c431888518664c4439595e50bf6274a0bacb450b861ec40ba840f2bee2acc3ae41758bf21ec441085c30f0a1f0c639817526222ae41f3960e8f8755fc3e183e3127e21544704821944620843ae894b0f85208661a90f30fa61f543e491e715620e2c6218151038e04940cc47c38aea178439595e5245a566c2fd47b1956e17e22fdcb5f1d1917e684188211709072e047840f0926084407d81cb0b0e33220e5c1cb0bf21da42fd87c30aea1c4c3c2954103720fbc0eb87d5101e479c3b483cb081e288c5588c6b07161c9c8fe836d19560be42948cbb1f9e0534ab491d48bf3103c3d8954119921c4c7288ab918e6335c514856907160f9c2e18e291222577c2808529197d072e0e596eb1041072e0e587b1104222a42e185f918e628a489a8c57029a571465f45f98e2615d428585f90e56566c5af894d003a009c0c989530dae4c8ca0f85a507c647540a6889d226a2342454ce5119ad20865108ccb126e315c63347b1970a2e3438985750bf21cacacd8b5f122625322c3c5830e26059c3d89169035645ec2c344938926243456b808f092623b441088a9185e301c0ba8b8919ad30be047849311da4ccc4104c078f0a1a34b7f92ef131e446a5c4c5570b8616340a691350eb91abe35795ed0b4649648ea4b5f8aea1c3ca474ad7811e124c4548b870f0a023c5c64821915224344104ab79152) (q (ReplayFast.packedGroup 6 0x1b8c28386d700c202042098d390dc63f2c36b88ffadee1b9c12d82570cab3adc74889ac8827087c67e8413046a2b8c4aa89b28a0f43c40408b130842141c17282e903663784119823127225abc373927f2cb2096c12b871b02de38e47b890af215a42a482190a700ba5282040c655264202023e6c5cf0d7d1956371808110ba0d0c474844101621aa437386550d1e1a1c36c927f05f6109c07283f92625141e576878315e1020637388ff0d0e43c4371927f0e2e1bbc37d868f0cd223a41a180b10d92199428386d725c21f3449a901916422c645958081164d40665918b29163653c459647cda1e204443e680e500863a444de47cda7d6233c87e45078dc623a41a186650d5223fc34390f124fe1c5c37886ef0c321a3c99b913d0e3619542f280b104461b6417d90f3022e036c86f90f9081a1f3412c8b13084242b480c90a7215238e43168506a1f30f0c9ab955ca1e743c493f80e500961002878cb13166a1e1c59850a5966a2cdc3c18b129bc326ec4df8783136523fe34386e30caa4294371834321e223fc42e86a904461b6486f8de091ff23fc4784de18c3a23bc2068de0a14b1b8c1a1868721e21a3c32a90a4a1e3088c3b18fa0a14b1b8c1a186a911d202c4111885d0db249fc17d80e5001e005c021861d11de2b725dec265084e2ef421750838caa19743ac5063a0da0b0c8244e29923a1d4a4bec97d131328244aa8bee92fb06cc4c4878512f93246714843b192141468648f27294e411a0e5ca090396288a816c26d1e053fbe2f196ce9f9b58844c74fcb854e19927e1d29b03e93ebe32e86d89f5b318c9208e8c9f431b5c03086d30d9e480446f8cfc9e1304c40ac4d239a46282277ed19b10f901b636b80610da61b3c2f089932402477c287806c9dc7018410f848327ea3b2697081109d6f3adc78982c31e213ade163917c9c0b38141638e269d3304ac0928ed88deb1bd47e143259e1a3c641928ef69d23333471f81231c093a3612f86612c55318e63182668f9b062c1bf47218f9a321a366c6510d99034e390854321f90346068800301a53a265c58781171901ee017807a9ceb150c2a2866726e5398605b95309c53577c63d4a19962628565988785166d0b5616a904f059a3cb2509ca13142a1e0450c4e09a0a2411c28a8f549bc749fca6e4d7f9bf604a40054419883237ec08d8e04936b3b1c71c8d7f024a26d26f0c413162536ce15f8eb68833047c0928e5a8827106420949198ea64c8c395875f123136962bd87589ac3389c1428e429a7329f45894d279c4e391471082c305de1ffc3fd87ed22be592a691ca270f0e288a67dce271c86236c7024cf99c723c84856881d20c5334694682c9058e3cb2667cd791e4d0b5616782d51e21187e23d861e80674344816812b006601ec23684770242432a666c12b023e3ca2664c1311f593306098842e8f3f3fcc14b904c819b048c1668cfb05e24654a5140a7805e029cb0f879f01992d1e01f800321c5187e01a862500b6501430f47a988ea12a431287a8963b18fc97b4ae995ce2c7407c8ac294832b9c57484f115c92676520899c84db2d1c13680f301f2280a5a3c9c716d203dc5a349b7998226dc07c89ac998303cc07a8ae8941f285421d8a0e995f030c7304c89811e17246434c719f3e5552636c08f138e03145b3415982b23f7a24cc49904f531a614a8f9c98cf010c7f74c6380864c1a62bc04b008a04fa622c1531e7530f62bd818f2db2047261ac2951bc1306630396e697ff15dc93e944905212f569dd8ab4978b3ec46444ba5829251725c7cc23087630825c4c08f0186032450044ef82ca13ba5a8d13325412cbe1fb8b38932f3ebc3a586e691a3142c468442587b610924a2ca09175e31fa42ccfb1191921561c78b508fe3054c2ff47dba24e2e223e1c00f046647123cec153175d1d0e1ed939a8e731ccc187925682871bfc66c40fb852a4062047c0fb0366050c047840f05ca3dba2cec7390f390f96392817b0b3903ee42c80fa849b08c413040fb81f6050c047840f0fb61e1c8478f6f0e860f74126814318d605ec07d872507ca262c1cb8231171e2e1c0dc90f30f8625143ea82f9029a21848f3880f06be37741b886fb00e609043a682608e87050c63583e51316093407d856f18863bf45c3840919fa192611a8de68b3b0f941b6424d932e09321e8c57707a248321c9c2390d0e19221c6c235036509361c9859d0fb6452c1c98b2f0b3a050c07d824d0fe2288c6058c6b05ca1c941c6817f21e606cc3ea82310136203ca07825c87272cbc3ed919b0b3a093407d81430726023c20787f118d61c940bf90f30faa3dbc84782e51446203c0d9837104820b3c4c5885519861d0c04d82648e871f54430868f0e9a32ac3a185908e9b19a4347874d0ad632aa126c143049a2e1a597c143165d2d16030810524ed1fce34d805d0ca20b6c366c2490fe61b32283c4a70a0d2aaea3b8eda93bf22fc056885b04b925f617282eb13d120c60618830926303a42e78bd4849b265c12648e18462097a447c011178921660a1808f081e06f2405d4f127da49ea1c9c393071a3062126c59d1016050cb37824c9017050c5a247db82860936047824c8baf14b48b1459d828603ec3c38ab0867f125c36c42278b8e172465c416382a6090a0a1c0fb0f06050cb5780fb1262050c0b18ba5067e) (ReplayFast.packedGroup 6 0x1e2066c05d1c420104826825d085e033409886e31e2220747e5903e819b0104213842f009a01748268825207e207478880ad01ca07a402e88ff209224bc095880728425bda020c0cd008256a447440418dce0334021805d209a0204047825b0d0e1a3c7f9879f0c5a06cc256811701be1ba422b8041208d12b602e80cd04b60d0c058868f008623fc072908f001250847b39048819b099402e8e21209a020404780cd11d23a9c092829d0d1e0bdc3fe886f04920b8e25184ad22c6411a066c05d1c42097406690490256332469140cd80ba4134788881d207e02c4153942880bb017447495a9019a0992124c6b70bee1ae2066c0cd00ba23a42138249022e36cc040808f0cf61a3c09c80b70dc650a499086a9076209f436c844118920b8c17b8c9f0ffe1ff43f6886f0bfa390c8688477219517f6a5185fd0c561ae22fece3d214e34f4844424980ba23a4ad48d5d0dce033402e88e9084e10bc34782492dee38e402e8249019a23a421784272dee1a3c12d91630a0e1b8c36b82e314250926066805d11d218ec12d88ff0832201c4f68d3905a9017612495a900ba17d6346825e8493357402e414f826a4ffa02ec0cd00ba4a6402e86e70086033412d8343085e109c0588079868623fc1d883b707f624bc1068089034e544a02ec079019a020412e804d085e053c08b80df01ae04c437193992ada023c75b81b31ac2017418a82f519f21ffc3f68893049209142fa85fd06c60d9c44b912d112a56b20a7c25d029e209605882a710b5053e12e804d0102023c412827d11160334213842f0dc61d84b7b86d7100e1eb4095814e904b277c3b0ceb706d73a444f640798dce0334040808f0cf61a1c347825d1bae10bc21383e300f2045c101813103fa49dc75b8cf905ea1ffc3fd87ed1126457c67d805d049209142fa85fd06d620941188761070e0e2454f8a9b149e2abc45bc56520e11d861b18760912f3c64846881d20b120966eb804d11fe06ccab680eb062a02bc44a95ad154e44a203cc25d1bae01343478121019a020404780e901ca2cec13e80ad11163adc03c4775a4761dda03cc42f084e0fec1068195199a01e4403933f13d627841c489e28a3f0314b09414f858641b2066cad9019a23a4ad48265104a4e4406688e91b6623fc34388b70272132444b80b70866053c02a965908821b8c09f800922ae178467e87751f4207a428f8bd7022922de066939111d2458c040808f20d1209637380cd11d21a3412d84a711d11b3602e86cc894f141c69140cd8dce44d49c88f0901be03348b182a704fa045c040808f0d1a096c412813105ee1ffc3fe882310de129c7ef916920d6260483644a79c86389c71e800b0d2e18ac25386b4904b3c248b280cd8dce44d478480df04fa4e4408b8081011e0484066812f05ee1ffc8ac88230f42446c02e8033806622dc8148981204d033689a8f0901be4e44090827d0102023c0668135104a321a066d3910242045c040808f05ee1ffc8ac87a12236017401988b71e1a40a481384a70199446e88d8e1c9e131b9c784915b816250a2784c68d036644d47849144a26b44d4373502d8102023c7fe902ca26b23fc346868f226a01348ad82a722ce02b4072908f001250847b3906d22d30b0c7b75167809a456c8b2c2a70d1a4512445ce431c4e0b0c17787ff0ff61ff43f6915f10de33ec44580ad000e039412484a32945456e34689df01c602c48a2ceb71edd44d6347868d11fe0d0c058825d27fe423c00494211ece3dbcb1e82cd1e5144ce23d96e92bfd446e1168e3ca1f309f407150f380ba01ea861c5750afe1ee244bc5a5112d42b638e8a72a0d30b8c6435045802a039280cc57f2d3a462c9a942dba09241b416d90d29c0f3fbc7035009892e52c27d6d1f12d7d3d9e6918e459c8a140c27c8cc29c8b3d9c63b84fb18f50b8671382e11c893d9e65687871955390672090c908fa38f2720c47508ee3902533c6270e7a0c5453391c69e933b74804831b1e913b7618c83311ecd32ce76f8ea705b63ab2171c2e321a232cc76e4f7199ba2d32796c92104a5209e5f78c0b0f0a3042170c2db1c410b76285882685af0b8416e904f05ae41ca170d06921860b6c82242dd85c20b7481f4ee388761802659c4a921950b8ea8184ab094e3b5a16fc807193e140c65d42d985b2413c81f82df1e210b6617182d905b63cb2171d07305c63c4a650cca1193e140c27c8cb29b0f361c59a4e3b9412289c3c18a289c73110426442fb85f6109a6f0d5df195535fe7d691b31d1934e636b80610d9e2bb6900917095c73bdc1668f5491e324143c288f0936b0fec10649b3835206942ac48ff843e088c1a148259fbe3f6c2538fdc8cab087c61f4441a2c620943dc44138e1238ea17dc3f91d19020656c841301024c84220885c81030bec04086e704b626f4283ce991afd0bee20980810dc63f2c17d8aef085e04c437382571d6d0bee040841305f6217437186d71f96109c47f842e85f71b8c0408fcb009a104c21782010dce49fc347868704b6095c32a80ad02220bec0724413a1e2020410f86e30a0e1b5c03084131b6626cc373927f0d0e096c67e81390762120cac082310e3526ce371850701021b3c2098db30dae3b8c87886e724fe1a3c12d87b9083213244d984211369104e57786e301023f2c20986e704ae3adc0988d388827)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaa41a2400d8bea103c019803d0db61a740d987ed0efe087c320804727aa10bc21380cd0d8e128c2fe81170136027c09992770352222c13d83f90042029405e80bb07620b3497787d9187e1c4c6de864b218617fc0068f2b1e223ca478c8f211dee3c9c1b384750f52054c543400d801a014c8248f55208e00dc31284752b39003682590c921163e0410c805f2c2a10c401d814100190b361d883b90f5a22541668f2b1a6634c47948f191e4246741b3874911263c9a44ac85d1b16363482590431a5a1d242e78ab50bfe05b40a98f54912711d462d488b83521ff4141903f00a63c4a0d4cea703523b6a2fec033007a1a743bf85f50fda011c9ea8427085e087c0d985fd00c607a408596f7125e02e4a4d87d9110d17f6019803d0efe19043f68047043e06cc36d869d24ee17f413d8019110e47942fb4887900e21be17387ac8bfb03340d98eb713da17f40d740cd8bea00cc01e87ed0db64a640668033007a1a743bf86410bea1fb42139299085e087c36d927707f621bc8f2808090df00cc68b83448ffb41bc1418eda8beb00cc01e86db0bea1b0c36280091f9a209c390877f043e0aa43a591b10eb252b46f085751dc6411c161906a8beb17d4019803d0d3a120c3f687fd043e190402393d500123f349778c3f1b7a1c4c2c1857f0c024b9c0998a19011e311454b47fd86d204bc4be47f39d4e0b0c75647ed806600f43f5c6db04c91e7e3ec8f6e8f3338f4864847d218d17d6019877f0f320aa42fa479980661dfc320821f007a49dc34e800923ca209c75b827b00224ccc9ea92ef1c9e36f43008a19011e2a5c0a98ae28eff00cc01e87758db6097a3b0c5750e121d420ddc08f12b906260c481ba8d2709fc83541af8d26396a0c9c13523e500f60c993bd007a00cc0d786410d72064a0d7c193007a00cc0d780b70d721b0c0d041af806600f40c982230d4606bc12f86cd8c6a0b6235cc6b92bca423a35cc6a304464804b00469382463b62179c1231e050b5600c93a08327064c37241a980a6396a0c9c03d032600cc12d82a90d46345c315868d0d26201a0c9d1f5081e097401e8033032609f415786c5291a1a344c181a90d72045c16a82f30ffe45643f686cd045a3fcc8178d791e191b368238ccf21991ae6403822b8252046c79441a99dbe3a9c4a68e5a832700cc8ec91f504ba18d401e86a3044606cc346867b0d1e260c21784270456187468b827b07f2337c00c8011004202f405d8b4b08d606a404d81fd0d8e064c366855922561bbc37b85cf097a3ffc1ac83390bfe05b435c8c1a8d9b06cc66f82230b0a173c8fb41a980661a8c213827b017602f400880190366345c66f83f9044618d430e822b085e028c0d481a7034a26cc89586ef1726173c25e880710ba17fc06182e08d730b849db8e0906ce03ea35bcd71052a344234dc71d0f311a4ea5a81388c5718ac0948e991c7d18ae74c8dfa8bef52dc8d880a2807b3f9401e45f59d6e209a242c2831c4d02ae02682b5268900f62fa93bd0dca17d42fb8345006602ac660848500790b867358ed70a2a3b8201ec117081e1a3c17081b31a4e0bdc36287ff22c61fb43d0920f007a413c86690f308ee434a01eccdb00790b8617082f50ffe1fb49078283245517de2fb86e48c43201c061885c8bfb046c1418f128bef17dc055825b0a0e201a2fbc03301560ad40269345068917d601980ab001247642fa86e50ed2190410f825b05b21a4c35e81b305c217dc141903f20e61b3471345f79dbe3a9c75687f31bf517d6055821f001200cc32091d9228a013415a80ad0dca0b6435d80ea85c332cc14185f481573f9417083690156533421745f5a07e0b3c83943459d6e1eb2170c0ab06d200cc0049145026204bc1a282db8dca00cc20591d90d7a0b64878808f12c50b5e63d84f1191509ce7b5826081570b5c019836901561aec36086c50dca47642fb40ab84be0b8416b82db06d21a3c2138273080627b44bd80ab26a23282170c2d700660da4130834523b21d8405680e90d7a17d216dcfe500660b6c3628f6f12aa348a16dc3691ede348c75b8f6b05c204ac16d45f7a90e0b622fad04505b348043ba42d78bea480c1b487ad04e73adc16b83fb12f60972055c2d9209241b48698f290d3635e405587eb22d609ca252c63d2cc10106098804088af0b2417787ff0ff645648af8b468687000c01f42fb8dde4c3a090cbf1085d0206a5b820c808301a40f494d280670104019915511d100ce25286e308ae01048aa93910686199406f827d022e1984040808f085e109c17d813507f20484129805905ee1ffc8ac88230f4200cc88d44a5894a1b9a256c3f910f9129625282570081129602086e308ae23a41a18661084e4c841fc8b4f04a6402491f44578dce010437186610442095c346868f0d0e23a41a188870d52199400486d712ae48ec0368cfd2402237c29f845701be1dfc28e85d088af1b8c346800900820b8c7fe86d7042240b2171d19b03a101e6920892504a501760078e8a80831b9c346805d209a0204047804100f236cc4748ea7053a115c8258621095a410c4c187491e2212943ff87fd234e21bc339866d08da0b8ca5144ad80ba01e41328457a09a3a9c14e88e90102023c12d8e21024a0bdc3fe886f0492487482440cd815a2ef203cc041019a1b9c021825b068610bc21380b1026a) (ReplayFast.packedGroup 6 0x518c68b81a90142391417940f1839600cc006812104b2095474680650102109c99f842f24ba03c43d68807110e02940d98d170d8a083405081a706ae0bcc16f81230a0213fc1928c3085e741b41638f28839749dc006812104b209547468661010208849778ad31afe2ea4052919b061e52f41fc81ca8433180c10c41218066048468b82f319a202041b542f380660484040800d05e60bd47488d230db64cfc133928b056a017217ace91100d0bce006866100661a74090808104421b6c93b87d9279a35fa090c081083204841798d23277a201a179cfe502431064040800d044200cc34e86610242348c4f686db24ee1f6417982f503663bf49ef927d06890bd620c80810242348c179872b006649dc36d800d0cc21a74110815b0ec2099c01980810d8a49dc4f68d23001a088415494dd059a54ec4bc42f3806649dc36d800d0cc21a74040901912fa3784006822100661b143a5815b0e421d84771950d0f31048620c8081001a00cc179880713da1b6c17a81b31dfa04845138749118a51da1a2c121091625e49578a1085eb1b5c03082210d860ff467e42f3881e003401984190102088439e84a50db6099c8f8927715fe430c8b9869d227213a424b86c704fa0aa417b87ff234e27b40908e0512f211ec33942d98c820ad436342d7856a03a2166c4a5127509ce7718de0843318343634193890a37ea05ec08f14290206040800d08b6020437280bd010249dc00682210066095c31a868d0d1e064c1399181043109ce34686350d760b640044219836600cc1438635001a196c11080090d8e33f48ef87770d423c14878808f190e07ae16b84fd09e631da0c9c033001a095c0c980bd0366020408b840f1a2e334414382cd094613040f582f504321ffc01a847710461e8421e805b04e50b3600680331a2e3344346865b254e094cac787ac84e718cc78642199c4e09fc70e41eb8d26409a0c9c081001a116c09c40bd8102003422d80bc827b1b1400487210e9654d464840cd9dae409c06690c8817b00cc35e86c3010249dc006822102720ad4157826705b21a3466887ac810300cc36d800d017a4c8409e8e8d04ce027c04d81eb1ede02040d98efd032609ca040d4630066003493b8117044209f436186c519fa01b47e983730b0a0204ac085211a2e04d4b298ffb12f229f431986e883d700cc36d813d04ce026c04f80bd1d1a518c00693210cc21a7493b82210fb24bbc5d4870903d606cc77e821883d700cc3628081026a05bc53e869b1e7504f6019800d017a4c842f086db0cc21a7493b81170442190412a82cd132633f48ef8139027a08c43ec850f0cca1b1c7b784a3098220544bc81e31c0a083c0ca8a8302433cac163906e817b00cc36d800d0cc21a7493b8221227202f400487d925de12948f291f10eb252dc1668ba90de61c242748b950a8e099c2db81eb2849033601c9406817b00cc36d800d022e103c21381211a2e12b4154813904fa1b1404f8fd305ee1ffc8ac80bd019a25fc814902708ea12a464f4121884e003401991390db619840908255059a04e41188f0f07f2094a090c12106d10b3612a93cd027109ce9ef8255027108ae00880210e2605b210cc20f23e507ae0b7814a807b150c2a992aa801b1dfc006803d006608640f589570da6178434e821f0c82013415a899323be1b1c28784c31cf50866019803d0eea00cc01e800d0dae07ac10f89570c82086434e92011d910866019803d014a003410f86410da6255c3f6804703d61a7410c822b047e1f64691422b85523adc4f6421992ae1a7410f864115d907ae006803d0dae00cc36d827303d6345c3f5812f013e04d410c840b1a2e3adc08b827d0d8a08ac520808f05e50866019803d001a07ac68b87eb025e3adc13989570da61a7410f879f279907ae006803d0dae00cc36d821903d609841b48085026602dc45d811483d70864139800d006600f44ab86d30d3a087c3f6809f010a024409981eb09064f543ec85fb1edd07ae019803d14fa190436d86c5055252b40f58f6f190e418c1a287f283d700f401986db0c821b14154800d043e264c287895719fa1b4c8ef869d24021b5c2f092ef0ec22f240f582cc868b12a47ed42f397ce2f945f542cd822a02d41e34219806600f436d825f001a00f436b86d3006604e404f808508d6024404d827312ae178434e821f0c82187490091df0a1e0b349ea86c70fb245148cd81a117fa00844b585cf04310b3601e800d0da6087c01989570c82477c34e92010c3a09cc36d82a91d6e3dbc977876117922f42139d321001908ae79490cf294e41220ddc1bb11f508662c28d24835f04bcb1e41a984260bcc7ee41418276339409c4081841e04ea029c5e11a5900de8678e3f08f6431a006c03d00661b6c2fa800d006e357412f96ff0ea6011c1548231123a014c0a0808524ee056c37886f317a1014e01986db04be357402384272dfe10bc029806303d2265c2fb40538066109cb7f842f24ee1d2c1fd8080806f00cc2fa803d0db600dc0298141885e04cc13240cda05608b486440bd9d2e08b476b4053806600f4006803700a6201c3bf82a90f5a1fcc094906280a71b1436d82b504e500de019800d0d8a09f42fa840f007a1b6c06680a5100e04e404f8fd3006e0bdc82887ff22b208b47f9902b00a63c32052c22b035d017e0629242806f)) (q (ReplayFast.packedGroup 6 0x1a4931845a890b17d406683cb1626321c06286a10f0649fc03481a902a612145d78073016a116a350c5f5019a321c08b83dd01d20f2c35087f3a4fe01a2350cb131f621dd427a80c5090a054c03a81c708b61f2c347884b1dde1d044b845db8bce4b54979459588be15ac2ed817f0e4a165495f40cda6be1a8406693eb041228f43f6c08f152d1a8606690fd0af64fac104879f019a4fac10486a121fa15ec0ff927f07961c6c0b786930eea06a48cd94d9027a06ba3f5c39d16551ea62bd85f48d43033487e857b27d60824350879f966a1e660478c988d4303349f5820903fe43f42bd83cb24fe1a4c0d487750a8a1a823c1cb290eff023c647477596e21ae60478acc8d430f2c1ee92d903660f8c7de8b130d370b945774693873a2cb20d4d0a5011e2dc40d48745299118ae55c87831569189664c8c8f10ae2dc222dcc7f19621e0c65640cda5c60332069c0c31aa903362e680cd01a6481c10090fd0a86441c93f85cd240e125c9388d9d25e21b1455b932c81a7034c55a845b01a6269a22dd27f08b514f638d8a8126ea0dac0ab8f7c88b703342ff80d30a7a116c1e583db03663664540445b87b203321bdcb5929b204f2069d27f0a7a034c1bd8a1d24e2328c03a80cd079617fc21f85fb170110fe0dc8179087d0dee93f80d30a7a03341bd845b0bf708049f5445b8bfe0f2c4e494c907b24f0a1bdc53d019a17fc069815324e20f2c9f5820107b20dec42887cf2dfa071c0dc80c307b62cfa1bdc15312e25a244048cac81a714f40698a1f0a7a034c066927f24e24fac2ff840f079608042fd807508b6030c1bd83df0e3605bc3838c3888b7116c0bc8b8281a749fc06680d327d617f62ff83cb04020f6438d816f27861c1ca648b5881a70334207927107964fac87e85710bfe054c2fd80d300ea13e421c85fd0f96071c06080c309921b141bd45fd82a615bc41791e7109648cc0cc874712e117ee2ff83d90e3605bc2fbc707186514f659a80cd21fa15c42ff813787b2042638d816f035d034e22f807509f22f0a066c0cd27d643f4105854525c1033606680d30daa51cc2ee85cd21fa14fc903820b0a86441c084947b223a04dc2fa876512c6125c87d95951c3e4432066c5f5193a17d49f5820b162638ec93f80690a1201849388a971932323c63f81530e4613e403a853d02f63164066967f0e3605bc7c845f5811e361a28ec9cb170a2ddc5be8b830ac2031c05c44a79f6e2e72242ca971626054c4c681c708b631fc3e5817b0af2212c62c89ab080a0c0c21c92172b49116e2b18153246e071a22bc56302a6066a21fc5632dfa054c91b443196d6023c5634419938e023c4d4440b96ca023c560436ba9b20daa1c9c16f0e0d0dce61695dd152d0dae540838915150d1656884c8864b10e422e8471091231f217acc1315110b8e58082e316690bce55e8389157d0b8e1c48b0c85bf505c7e4833d1f310b6e092812b1dc90af670981251cfd0aa664a8c7f0876321a139d67f172106be5808707147906a654b813d16e1064e0ca80c31cfe31c479c413d82f206e42e38153239e47ea090c15328d647ea067c72524c903360c78b130b8e054c2b789630b9a17741e581bf080a0f74b6c8303175a282406181c70f96212c28d89ab0df610e42ce82bd11de135c70f839281731714a7740b58af25152055cfed0256385a040c123025237ba03cc3ef157501a61ce8a44806734745f6400d801a0204110803300f201a412a8121019a0da40d78009211e50847b5406980f200340408069044200cc05580b5017203341b494d32846002484786d7257a50844ea8b1d04a6180c30694570d8e010413e90f1011e3e747da8fe11fb618cc22b40b9815602e404040b5815601e4040800d006602e40668369015a04c400480b50dca18d416d40b580d202d40e840cd9c221b0c00482e30d7102e69cd94e2815701e400680810066095c05582b5015a216c056806902621b9421781d1001202d66e886d7022902ae03c80ab094e02ac006808104ae01e421784272dee1b9436b862b100d02ae00682570dca01e40558009001a08840198641211e33f42f0811701020aa412b80690d3a0744afe86d713261dccac0813f087e045428780b9016a16ec06681b30d8e064c251919d019e1ff40ca8a831dae0a0c83540cd84621c6c28e852511ea033a055c00d0102095c0d4842680f3003404080690d1a02ac12a807905ea15fc066812f18c50336019800d010202ac977806905ea15d42bf85450df61a3403c8255024208841b486a31c2209f43628049019a4b9c9618e61002e4b843908de10c02072c7c290c9214e409c7bf86750842299c198886514122a5cb208c28819b0204006803306d2384413e8221022e04cc3728a7d05c603347e6813c839709cc39040ab8d1a1b940e5868d04ce020401980ab05e5072e346826725de00cc25281cb001a088416f93cd0dca1c2c33089931f9a2ea217acad31e590bce16f868d04ce020400681d10c563eb45698a11218600de720803685bf1a3416f86e485530aa470842df8d1a099c006808100d201e497781cb03a204fc56985751792033ca5e41cb81020034213868d03531b941fc81d08243109c4c1842f00820da2078c009211e33f2040c121001a09643728121001a095412c808100663a340e580f11a463dbc00480a50dae) (q (ReplayFast.packedGroup 6 0x1e76084803300be03349c58a16887f4d84540410980664a5408481b7087e00cc02f83cb0f3a06e42ec8deb0f96212c9dc8f848f3b017c10383ef14a2017c08481b7087e0f2c344c79d0bb104260199295087e06dc08483ef00be00cc2bd83cb040e1a2452481b9124e2b4c54346898066017c21f81b707961a240dc8deb0f96212c2ec93b912e11a2608483ef16ed17f61ec805e887f00cc94a805f0bfa176402f8207036e033455083ef019a0f2c03a843f16f917f608480cd193d06de019805f036e4e2c4de41b7806606dc94a43dfa4fe17fc0b78155068106de084805f019a2c8c58d84ff0bfa081c0db8b0124fe536c2ff953d02de05547c441b780be0334591811707be49fc07481b3018e06da2fec05f040e28f22ecd27f0bfd17160dc8b508b3321342cc8b9889634a5401943ef806615ecb5d805e864b023c6128fb116a5017e192808f193a017c19283ef0796033404780330bb25abc93f8109192a17141c9808f0eea12c463f45d9819a0f2c2e28a630d11090e5e28a2080bf59b41f7824300662edc19280cd079604242e285d9019a17141e5927f011e314c6138a93144231e41c3807500bd17661c985d88487090c01943ef864a00cc1f785fd2cda03341e5944b0b8a1a2634481b9011e28244938c588d13023c5b845fd87de0c9401985fd011e03341e5927f0f8a2a5c047868912b2256c8904689811e054c34488090c9e242448591209013023c5ae84b118991a260478c4f16ce193e1fa8fbc8bfb0334192808f006615ec5db927f021217f454688d511ae2a4c4cf8a8f0876157c06284ff0d1a4bbc37d87110eb24d544a98a908bfb49fc5db808f192a033497786fb12e221443e78153011e0f2c0e38b890bef0f745d645d9811e25122e2c08f190d146612c837e86bb023ca648b70826f04dc517838514610c9659b8b13064a5abc066803306ba2c8c1f7848524fe28f45868acd16022cb48bf84170df6497c58d448587ba1a6c0d943ef94c600ca1aec033176e0c9205cc55f01710c9659b89bd064a1ffc0198b13147a59b456687c5163613fc066927f2a7a0fbc1ae8b0114c62c341c290b1216a0e7ca4a94dd1e990d761ee80e90366031c7728ee9073e52549a594dd06b9105e2b68484864b0c944de43919c924ab486c432596261ffc019832516024a942e58b2d14ca042458d438b85d22bba192c3dd082d090e397857b24ae1d643aa83ab0d124e8cb0585cb187906a651f8b1a826f0e2c1c88af282131f14019c033026e06a43278ab5021200cc09b864f2bea0c940b782090be6150c8bc85a3048617fc06688b10352054c65683411bda211c8a38cc521be13a49288b8a864b0f640194243819a06a465e4137835204dc513403383520424047803324fe324a019c109011e06a409b8a07019a3214b578a950796144c2b1803318fa2f041928b6f2cfe2b54615403382a6023c12190df191a00ccb634243848606e45b743258ac614240d48109011e326c2ec80cd190a04dc50383cb178215e45b781b91f7a05e421f96fd0eda0f7403987c710a606cc1928518896b054494e44b18372090a1c9c513011e054c856434189e210ec28996c71f121b2488b950d0db906a61c996af035204241c995f50bfe082445880cd079612c41ec871b02de0d04540937510462a740ab80c1087604fc9568f8e868304240d48393096222c41ec85f7035204241c995f50bfe054c6f6884d107210ec2b080cd044e0f2c1ed8a7b036603242e28599037212d44768b59072a0a5c1a045f7abea05bc38d85f70bfd12c6afa85ff019a2a841ec8a7b186e48e45be445b8d9244921c9c137072649fc5104393826e06a4289845b07b21c6cb2a89f50a260e4c4d3445b8352042409b82070bfa269a0d4c109011e04dc71d96af24fe01a40668c89190e0f2c54b81a908b6363c2588bad07ba30b4350c16f0e361c1a258c1531bda213441c808f019217142cc81b909622dc427890df191d06a65e081a88b8b10ec28cc1531356444c995410982122cd2242c5c502aa10ec8c68b3c8213429409b89bd2bea42942ff8137137a1214b578108890b0f6485241938ade05441ca8f96826f49fc24289d1090a04dc59a80cd07961a842ff8227156a32f462381530ac603140e38baf0f9632b48f3884b1bd225c428c8c6f0872064cb44820107fe46d4898419382a62ebc6568fb1087e54046624137890a27440c98137018a0e741e586a102de2024411c39d2c262a02404c0c50796054c0e39613175e1f2c619884b12e21d043a2868f1ef11a861ec8484826f12142ff8137090906de58d953d00ea13fc5df41938ffe033465c84850796064c0dc8cf507b230da0c9c0cd0ffe32e4242840f022e0f2c5508b7d02a608049828c9f00ea1a840db91b718c20f6c1c7819303651ffe0668b22890b12142fa8c98890b17d42428c9c8ffb03143e38833038e53ecb5b451f9972308c5dc8b66890b49fc2fa80cd0796147c3fe85f5090a15f408b80cd07960f745d680e916262e246438c9518fe363c27f966d16e206e4493898d18b205345da92528a3f2c4c6438c950a3e30b23fec5f5090a03341e58b13190e59b45b88fb10372323c6f5910b0f8e03bc5f791472d511a86034822702a6226c3a29248890b17d464c85f5152e17d406683cb090a2c4c6438c2d018a0e54921961300ea) (ReplayFast.packedGroup 6 0x484a968061019a0f2c39e816303ba073e72985710b9657d40e741dd8e7a1d8c9438dc72a5a17fc0b78243041222c42f985450eee1b24179873d0e3605bc47681dd149a53c452442438e7a05bc12182f38a7a09b691c837a8487044439e871b02de23b40ee899d1486055c77d41dd8e7a054c2cd88551ef9058e02f8033021204846e380cd03ba57d40b185fe83bb1cf4019805f021204846e3952d00c203340b185ff1ca615c42e581cfa4c6261c270842319fa181c35f877d04cd058e0b1866b1541058e39e8b550b36292a090c05f00660424a9683cb02425abc0b181cf05e6077493f824283bb065419296af2a5a023c0ee87ff2afe0f8c136827383721e5472a81d883bb023cafb8b6e839f0424090816300665abc02f952d019a0f2c0ee81cf0486498c139952d011e466c136835d140627fc4fb89e50ad6117c410817f0e4a12c21aec1b9011e3ec46f58c5117d24f4c3e34273a4c654b40478b690832102c3fe81b504da20820e7d27f039d0776084812102c600ccb57819500be03341e58513039e0c940ab922310a21f3c5dc8c6d038d073e047851e82c727e401941218212017c047803307960bcc2e4812102c649fc0e787eb152610c461387f52afd073e02f816324fe04841798109006654b404783cb039e15ecabf83e3233648b437d835d148e0c945488a8514d606e40bf80f929d607720e7c08f16de2a54b3f94c882c70484179805f011e00cc0848763019a17746798163152a073c17a87eb0ae2172c931955111a231f450389871bf1058eb5a80328243017c047873d0fe61cf4179805f011e03a45d6810900660f2c0e781630372048467a832482c700cc02f8109011e1cf40e78b5302c6291a0e7c51307261d8c0478cf305ea09ca0b1c73d0b3504260748bd302110486a968061011e3ef41f1896314b9042602f808f0bee03a601983ef22e60fbc09080332a5a017c1e585c501d204240b18763250e49fc2ff8ab5027b04f47de8c6f07e20e1c5ed410993a206e40648763250e371c93f85ff039e0dec41140e980660fbc6e38b8b00be171401983ef024203341e5917107fa4ef42a2854b01d2274436780c90ec6371c13e952d00c217744648a4319fa584c2ff85cb2bea05d4931892d2aae1a22074c5d9032a03246e3827d0a2604240a9871b2d1205bc45880e91ced171606685c5197a017c09083ef019a1a844e88aa08d4319ac2ec468997fa4072335d239186d171601983ef1b8e03345be459b832a144c35043ef824209f41f04325aa5a023c1928a732d5e27c20b1d6af198a3ec4513412187b20482084c5c92a5a054c08481630b8a329407c8bf28213371ca968153021245e410485a50be615143bb86c917065b1c5bb41098a26065439e81088243048402f83ef00660f2c3ce859b13f219ac34447ff811e2164503459b80be023c46a859b15291e76090805f011e065493f879d0fd625642cd479d806604841f7952d00be023c1e581530c4a1a240dc94c926561bec3e38dd5228e32349c18bec8d13017c04789090b362dba312d6b50f3d090e12184308243048402f83ef00660f2c33586248487023c1214625824200cc02f808f0c4919aea96808f0f062a5c7d896af141118963ba89f9152d04860ca873d07de017c0478033079649fc03480c92336023c62c817b071e04822fec1b92a5a532437d96fd0f8e37548a38cb527062fe22cdc0332a5a018445543ef87b20bce02f808f019a321a0d7c3ef18fd017e17981af00be00cc066938b2d5e22c4afa85ff160205bc38d952d147a1c1c5908b1907be2c9a0d7c2f300be00cc066919b185e1d8ca9696af24fe06bc2bd872b2afe4c8c952922d07c61b242de86fb0b3617f4566817f0c4a19ac1c392d315d62c9424a80f92a564b5c3eb8a71162919ae0bf8763147228b424a80f92a564b5c3eb84f1108219ac51a4625961e32e44248a368bfb1d8c57c8abd15fa2bec5708a2f02fe125407c952b0ac64b5c3e984f10cea4d0457b459b960a2afc5798a3110922c220d7cb350e3605bc0d78b2c8abf55fc21192948a3b466c586443fad6a2cd2179c43f05e6355221fc9bd07162c4a179c2f3006614748b98b3485e726f4019851d2a5a0ff48cd842d087e031c0198dc70222033413e80e900be081c17989b71cb20b9c53442f3958a2aec17980f71cb1147613e805f07c112c61f8859a887f033413e805f006610fc590957f07fa0f8221fc0332a5a033402f8af90ec610fc5878dc7250e2b0c5838ae715d204441c483f107fa3c8a21fc05f04fa103c1f043ef9412189454b42eb8876157c22f880a821329444e58b77171601d428e405f80be0422172c0c71379017e02f820907ba2bbc58982e5036506de59a8b29137a2c6c42b8a3c80bf00cca96805f0ffe03341ee80e903a6044459489bd0366337427a80c71cb9017e02f8109a60a00cca968e530ffe0334a6d953d16522c6c2788fea80bf017c0ff8acc80bf0f741ec89bd03660bac5894033896206dc08483ef0066017c06683cb04121e742fe8a29040e32fc40480c503721a2421f85d890130314103857b14a62d6c03a9243070e2b4c5b1479d821200cc2bd87c512ee25d448d410980664a540db880900be082410385fd0f3a172408483cb134e27d4b07882f87ee27b2404c05f041220220b1c1b902c520261f781091395)))) (q (q (ReplayFast.packedGroup 6 0x24c3f6424f812608f40478c2c81273d1c043c4512de608f42f185c30bca023c54b80092c42258c2b4824f191e024caf7837323ce219c93988ad09ee1c840438de086e715a40478c2d1bd23162049c08f193a14242f2808f152e30b4004809318b20dcc22f923524aa3782127c08f047a5bcc61685e5152e114412787210ad2179400485c3011e31646f491e710ce49cc94f84fd1bc1093e0df808f12c658842f293631bfe180422e8509193a024e2b485d5011e31640bd8de90e4e478a043c24f0a52110c04380930e1219f41f34451ade6114490c91a301de041409985e5011e00244138c8f09ba378434591ad0dca1a7480c44dd811e13dc22f927910c606d426e86cb19391ff61e9800c88a35bcc3f642f3ac46311a15fc72707e65ae211ed5050ffa08f42f282151176179400485e5011e2a5c50482bf0e4259044328675277225c43ff42bf811e2a5c50487ff0d8a17940a982bf235a378215fc5032772379211ec7fd10160afc2f2950510420e744ab809d08122954b4c92e11ffa22ec13a8325060e155c0808131026633f41798169047a114402b48218bca208428985d111f1208636280df13b5202e15f95050bca002215fd6b5057d1fd60478c7e857f1fd43fe9505057e1ffa404c08f18b10afe04789632c4202742f2851302a60afc3908da31bc215fc3458bd90dce1af461f42bf8d8a2d2406f923d057e04e45fb8277020a1b623fec09d12d654142f280092a0a1fd48d587fd0fff5bacaf747fd811e31640bd8c9d0e4e15a42e185d50a12054c34692ef23e21bec6f289712506211c03988532d7e11cc63f47f5811e541454b47eb91a60a4c28a8e9a89334b0c56e42eb89e20baa08cc49b0931029e08c80a68cff19fc71447e18a262f520afc43702bd171614e85c48f9f02743f04137811e04da067c38f019d0bd6a8d82f486570cac76e419f8ece067a11dc09d04751e7604e94d48cfb15fc33e4797813a421a3bec13516bd1d8604e89368e2b00cc21747038e521d82209c72908251afe04e91c286bf02741af435b813a0d6a1b0c09d06c10d6604e835886af02741ab43e1813a0f82357c4c116391a8604e8fb88497027412540ed813a03b234ac09d0d291a2627a884e8cd758946b3410d821a05aa08ec18f02390fa62a583e88c0b1814357465980462272093c1271419100604e84008bfb02745f0415f82ca057a180c09d060117e63b388448bef0ccc6d845c5a1022b5a2afc72d0cb114f604e87148a3f02746ca4471a7ba3d3a1eec91d26990f6604e925c845315b4b7e87c70f96479c4258228868313f44ff42298a12054c4d5885308e2066a04ec033013a0f640b1413d8066002204ec13d013a0f6406ccc9d011e2cda04ec78504520f2c1ee83d903662c4c5f78b710b8606e404e8a090186297cb55409d87b204f4019800907b22c4c1148b7103722fbc4b1896501b216041a08c9518b214242ae90eb13e65b843e9845d0cea027463f845f08de1e0c28cd5a708631bec2054229827a00cc11480d907ba0f644b289632d6226221a8ca0905ce2fba06cc78501b107563c08c6e81b303641ec8b130b8604f40198009152e31640bd868d25de1bec389835103aa32520e6c03310b9036606c878107b21e7a06cc0d9079646ac1ec8a9717de2c4c5b881b9039a0fdc21844e1959a054c52844cd91fa023c4af44b198aa023c585448580662862218ce552489102e91887530d06254a1a0c18706810fbe567808f16e50f7e0c391a886f712fc38140918122339a1aec6610dc90d4e37186e50cee387a1a3cb6d011e2b221a0c2ed24821cbc1a983470a32447a09ec13d011e12120e7c08f081e073a192c22504462ab2084c49702110bce44c802b01fa0854711413d87b204f2136c9930dc9090e2118fa4827b04f4395868d25de1c2c38896ff132658020eac26702a601cc941413d827a32620e6c1b91bb2454ca9c814d192a5714643413d8e7a04f406c4163992e023c598413d827a0f6404781ce827b0f644b28963006609f43b18163130a10240df813d04fa28244aa8f6e82c70f645b88243229631640bf81d514122c4c0198c970372170c4b2896307962fbc1f891e1270e1f4c0a687c9039a03040b141d5962600cc64b81b90b860f2c06181cd0f8e1f248a3886503aa2f1c24680ef0f06441463f4243962600cc64b8b710372170c1e58a9714c2090c504919b17de31648f087d30faa1f248f381cd2a9a3772121c179162600cc64b81b90b860f2c06181cd0f8e1f248a3886525422f1cb2080ef0f0656d464341dd8a06140463a41cf806643c2084c6d702123c14b00416381364dac09c960125b2538c1cf83510472560209ec18d037e10243b188bb25c23ff48e8873102661b3c2fc41219d1a1b92084c6d7099a562a074c26d0279033637f923480bf169498f4033806627440904033848600cc08481212a5a018406681cf02c6090c019805f02121d8c09092871b8e54b406683cb0bfe05bc07488b103ba04f454f8a7f15462a6c0ab834083bb22c45bd8b571702293c1ef8b7481d3017c084816f024217fc0b1824300661d8c9438dc72a5a0f2c07481dd027a26947d88aa283bb2d5c0ab81dc848704842af803283bb044438d89c92d121e5c77d40e98242017c2ff80cd02c600cc0748dc707962df42fe83db14b1058e019805f0212) (q (ReplayFast.packedGroup 6 0x142404385d514a205ec1c3939522ea06343de843916ee214c345857f08ba121a114c3f915a64bbc56c94bd0c7a4e8a0c6c55d0a1217540c691fa81d317fc9cb80918aba1e5444f87cb12921f82045c03b010e2d64045919b0122080c1468c1d07e22f72048d1732336021c01d8b590bfe4c841e580e91501022e045803b1895022e01d85ff0ed20bcc0488a810116066e5e7858307b6248426e40918ed20bcc0438b590baa024460e864f079608d2048c17903720fe48d98c33084e0f2c7de876d045100ee2f2809d012200ec99088068077024404e85ff179e0274990809d0bca567c3d680871d1230340bc855d0a1217540cd83250e7e1d1437e87bd10a641d48ba92ff228e11bc01d84a927060f020cdc0871d1205e40a9855d19b20fdc9f48d410fa61f5433a91e71356066c21c8477250a32b21f3c08716c10f7604e8792812317fc8b9809107ba28a21efd1c708150f7604389cb0aba14242e185e507ba27ec0bf89f326ba0fd448887d30cea24bc18083df07ce247c50843e789ee11bc28c8a1e87bf02748fc43dd87f25a6c4618428812302748b985ff179e4eac1fc809107ba08d455c43dd813a4eac1fc80910bfe2f3c1f187970aba1424aa0891126b61f4c3ea867523ce0e0c4f983dd274a08f40a989ab207211bc64f43dda5be02749d583f9012217fc2ae8509179e1e5c1f1954112224d6c3e986750faa479c1c189f30bca00342e183dd2772146a1eec45d013a2f3c3cb85ff029a054c0e288e3123e2a7423984f708de2a94ad3849709d21bec099813106c21ee46fe43838aba2544545891f02a626ac62e84770335024604385c3013a2f3c3cb85ff09c22d8404e8bcf14a205ec48a891f16ee4bbc34680910df64cd43728e8d250637941aa847708fa3e2a1b9c3f907bd0c06112821f06010a96aa08a8b25fe41d48ba843909520a92192c153181a1d14a1f42bfad2a44647c242a598923182134c4f70dc61b4450f423d953a22dc5504235a77230320c6d2ff22ea55243de411d86663cca045c5832299021e2f2808f010e08f40458373046a045c0df811d064a1024416876323364b848e88d89031a33f407787310d921b5c3b582bf0626295455683e1054a0e0c64382690ace4c5464793fd10c50e0e2bb87cd04bd0dce0438183047a179411a8117023a1024416919b25c247442a287310dae1dac15f8bb306262ab4087806303610afe08e91d10dae08f42f28235022e20b48cd8763037e10240c6809d2d32043ca4f8063238109a611e808b0f3108d6045823d010e179408e966f1a4504b60ad819f0469022e096823d011e5ad44b3808a825b1da408ec23d011e258c045c5e5047a002411e808f01163272069cb9b235d022e11e808f06e62824b1085e5010e160c0c180d30116180408e82691bc1047611e85e5057e58840df93630e421404062850b010e060c2f1848d10da1ecc34692ef0cfe47c4209870f224e1874368849d2c7216ec07785252d4e04b2045c08f057e08f46169621010e160c0c185e502ae04746f0868b12de022c8878511087249846e491e50a021114390411dac42140c2188de481a708f4047808706e60afc2f2811d18b2209c50496210b06060c2f18c8f012e180428583830d16034c1f391af18064bba1c1c5e5011e37841ee886909190dce224808684d31a2c13442bf847a46ac04385e50b0624841b98827168208f44aa409789f603dc365937d10c606d445384db0b2e0afa045c5830d16462c04b808b0056041c24f92b6870324845a04373811e021c11e844d141104762c1873d0306178c1b9872f05da490420283810c6e0e0c12c89252c16447c8938525023911362c18b451b21110e2c0800888075b1c4ec8b9687cf173c221852902be1c2449143dd993a31fc64785e717dd0dce69789608583089410f8358849f29b4160423d9b56021a086c00f00360432069c72d24d5021e11e85e5010e034c94b423d8bca034c004824f01a6021c11e83dd07ce05442f2808f14120dcc3df91e70f92219c228848d2c8206cc6f091090e410f9e04780d3152d0f762f2808701a608548d1424f847a023c61680d3810e08f40698763080611320c7c04d01c9034e1f38569010e17941fd80d302a2063c1ee880703aa093c6f441d583aa31ca1eec18f07f608f41ee424f8f7e1f24127467d97e644245fd42cb98ba4424630418f87ce034c0a88087047a19f40c782cb0dd90df63c08cc4831f063c1f3815107f608f439c872f176224340b792ef084e2f24ae7837c8cfb063c1fd85e5100e1ce448685e5100e1cbc8d98a111762230c46085ff02de368c50b859d25de109c70f8bc906fb0f6c1be8ce90365034e1fd83e7010e08f44fa82f301a60f7697783dd084e0f6c26e40d38b8648648d980ef186601d4281888510da1ecc92e80d302591376977868d2c56191411f8fe7001e510211ac2350c3909c634b914f04e1093e127845187a624f2226d28727de1dec39886d70ed60c4c556881114a90f9e04389a714de0b2e1fd82e7049f16240d940cd8a162202049c5750826248426f4087847a023c04387630126093c67983e70ad25ad420492d91ffa474445d83250e6a1cc407781050262524c3648061019a33f43bf88091bd21ef40da93fb190e387c22684c8819b0bd40a8808f02de0e747b98f5305962f7c0668bec87cf) (ReplayFast.packedGroup 6 0x4c84069826906420c8c5408c1d188e2d64a6c83f5122e2e7c03a85ff24c630ca191c08900664c8453d819b01a609a41918c6f17162ad49e3817f070e0544ab38fcf0ada32f49388cac864709a41b5832314a2166c2ff90ff0ae243f48ff892d16fa261c6fc8b76864700ccaa0842707c64d6c3e9867524461762190cc7319b2312c55c8b8d071215bc222956684d3289c4d38a29139627ec4fa836b0ade0fd4ab3419b811229ec4de8b01159a066c38a82070e8628f4aa08b0d15de0e1c6ef87d523ce47f43e28b1a83372cd4580808901a628f42cd85d881a72744044c743011202461ed846f23f102262268dab011219fc048819b1316288c4c78cd7170e302c0dc93330c921d2c8f280d3033e32ac2ed8cc2833702441ed842707c636ac04585c30826066c999868d25de102c324962b064206e4134845713f50c8648a89cb171a2d345bb812d091a2e0c43181b50bcd09a60bf935b228e218c134848d12e65bba134c8c31422056c8f2856504d224420cdc691235e028487787530aae149c88f40918b062404481891a81130f6c21383e3085e36ac226885d0122310c635898b1446263c6698b87001a4f041c4817f037249d43e987d50cea2184407922306da0dc42ff8321064609042bb8fcf0c921d3465d826504be56c40b2808907e614b2048cdab089a21741ed842707c6022c744880703aa0bcc0dc9275228e218c246809119b232b45d0819b197902463c08567196202440cdc6c5033514665988b39156113ee580808b188513be99387588933147ca3e849889c31a3c8ff857924e2172c26986e7273a3a3434e94dd26c9023604693da8857449c8cf802b07860c443ed43f3a69a1c6c553919f225209d4342437386e646ac10643df8856270c1f983de89b727f44e683f113dd124612f944704cd11ce1b0814906b111be1ed93ae88af31cc5f190f718b91146209815a889b0f6c99044498df60d6a222c3f107ea3042218c1790faa479c22b442b87ea0f7a214cb8701162b32208c3f51f2d102e0118015043e088ca6380e50d8a0aea19fd2710d8a17346ce86e317ee1a9c19f40f581ea16521f3d20125b10f7e4f183f713890e0e1fb956686fb2fd459a4325953a176c55241c59e823f8c0e28e8e860315a47cb42cb8692175c297428d8e1a36ea139c3f9060602749ab86bf2aca4e043db91bd0a7908d62628d17098d02460ea8cbf012228a20cdd55b09de53b429440979f320c6c7cd40918a0230ea045c0870bfe00ec045831502ae025c0cd871b022e08d404883fd277a1b2436b9309022233746628c0118ca1bfc79840918aba06e408b85e503aa1eb40bf96e107e2024428184fb1a5603a437f828c846b021c2ff803b01160c540ab8097033606e42f283f923361eb4079939719ea09cc1fb8cd883375a246f28e8909f64ef40c6c6d71705025e2ff855d0116055c01d8097037222342e1819b2772146c6f2889f108e140c1e9914703660b2c6ef867c812f45cc0438b8d122624542ff808b02ae00ec5a6819b16c21c9c04b818d170608d437d8de50a06247c5bb4235810e244c48a840a833700ec08b80870bca0fe4b35849081230c5438d80870bca08340b7965b0121022e01d85ff0aba021c045819b16b208d460e8bdd2dc2140c27d8c33082230e211ad19b2cd60bca0cdc09d2642050e045803b0bfe15742e185e52762066c0dc823502861eb4b70850309f603a41468781082232c2146c4111959050e2ff855d0076160c146899913363044b70850309f632c40a18cc6851b160c490817f0076045c2ff855d0a12021c2e183f526ba27cca6289110fa611742818675125e0c0414692c707bd0a36497891f194908d6639894f12a207545f183f721ee160ca628c5d028631920cdc03b010e3a245a6858312420b9c5a081b2828746c42c593a5088a254a074c37d198d022e01d85ff0aba03a40dc808b150205e40a1927903364a840798bdc8337054c3e987d50f92479c34c414390ce479c43287c910c6451c0dc815302f24a84b4881c881d3021c5ac808b807602742f28087022e47e201dc143011600ec2ff85e5278603a40dc819b02ae4f4440388472336451c4fd91e113d9066e01d808b13e9050e0a19173011600ec2ff855d13ea055c514819b2cd60e0c4fd419b9452269c4178b388287022c074c0871395022e2ff808b033608d40dc832501d2080caf9814307fa0a3421583cb19ea31bc1f88c0e828706e42ae814303aa227c0bf83cb282a34aa074c5ff0116066c11a832503720f9c8cd83fd01d231bc91c8a8a87cf336491c959e864b055c2ae8769064a567c10195f303aa0e0e9ae83f50e4e05fc3ea8d2b08524e1a192c76916720a962f283f70f5908d60cd80871d1251c42ff808b02ae021c0cd968127a221443cd8e89233600ec38d816f07ce4e543fc8f7c833717fc045815722e608d40cd822918e605fc1528ab9179e58d41e583e3270d0a960bf81570aba170c1c39075253a4bfc8ba84a907a610e43b88cbe833708d40dc85ff011600ec2ae83250336055c2ae954107060f4c0d982a526ba0fd439387d51a5610a6407832f28250a961e582a515160cbc6064383aa8237649c387cb0f920fd48f3884b10ca253c1c1937c864b17fc1fc842707964ee444f4235a2e6021c5c6808b007617fc043822916c21c9c0cd818d8aba))) (q (ReplayFast.packedGroup 6 0x24840ad447585e6310a237cd0d052a35a222bc4710bee0cd46da444d8506398a222c285088a0c6c2e24445853a3aa221bc29d1cd110d600b801d07fa55fca5c83e6886334ec21a831b08610ffe1ff8437210a0ca485e443787fe0cd418d90a2886b3b0c141905e88670c6c76144319f8e3d821ffcf951eda0c747bd43cfa5ba0a5476143a595e6032460a434f86ca0a746c2403babe600ea169c3a703550a3e29285d0847b33a481d83351aa508c614a916c844335a41428d7c83f335bc6b6831b1a7d06ae56f8907052a36fa0d4cfe91a0905669729077186a3b4c1938e94821b403c81a831d2035039e00281b31abe4774071d2cb259d03360668962803b033400e8962819b023c480408384623d22013c223043e531c1a7401d927e020c00e8005043e009c00a80230442089412f80cd01c633ac0b5868d05a5033610f822104be00140d9861b044600543058225259e129c18c8367063a1a3438c8ff4810713541fc894e803b24fc00e8005036600341e98900803b00140d986170446087c00a80230c164f7c80180cd0d8d006600e8083003206aa01dc203000a305c04d8019003e00ec56e4061985a023c580403baba6180c1294019802e0064086401f84ca575412e4017888a259400281b3003e00cc00b86150c1200ec8bc820924ee47642e6819109061b1c147403b92ca001400f803300c210dc30a84350c1200ec8dc86c701ce36ca01dc43327d600eca3940cdabd6038a00fc01f00c210dc21a899526f624a201dc13124ed007e00f803b2716113201dc01f022e07e4066819512ca00148de815925da00ec4c740cd83f2018400f8957047a23944b48005179e46f4b1a81a9074a0e8c0668158847b263c0fc801f12662d1469b83cf1196231c46b82a507ee022c976823c879f07e4030801f022e25940028bcf237a58d41d283a302b2033401dc03b1205056600286150c1251e4363815883f3103c0fc8785099907e60478957120905fe1298876803f230c00f847f12c9009623a8e4a803f24bc00f8005004a005c3088609275608fc34684dd23664c1a00fc017004a184400f83ff04a634dc0518d5c82b300140d980170c1236cc80e809d047d00a61e78158804b07e494a844d000a06cc0fc843100c2177c69780170c3200a4012801f1206263c46189510116021c8b980c30b0e45244cd8e7f062625040bf83f51cfa0f4c18d938688a31d8cb3e444d92ca1116047890283f324bc97a81fb03f2133404388f0886710cc21b96c08863005c01280e301ca001497184cd125e021c48142af855e4a02212d0b31f0e0cb486243f382f64e3a0c6c18d0dae3dc20c6c3f3139603dc0c643f38dae33721efcc83011e2c7a1edc22310750f661d88cf087af0f5c08d81231d950f5e79281291cb10a261448cec823b047479c43718502399428a8eb0854b466c2f282a507ae0f641b8880687b300148cd83d703660b9c37643d7acf60a961eb808707f2109c04e83cb2336170c045890d1d120bccacf960f0ad2054494e8395054a33621ebc5e525f608a442e43cf85023efa1ddc3271f350e060999277284908a6569857504510df674082931cf10dce35683bb0a090dc610195f2865749f426493190dcd0c8e28585cf01ba548a17ed5d7102e400a165c34b0595064e93e8dce800b0c8c0028193013a0c5408b827d081e00341eb881910020bda11eca512a8208f20c9c2fd0646310c17e832306e21d0c17e8323089a335c4c7898b166231ac1fa81930cfe0cac28c8ad908a2332a195d16f0009064e17e8323000a335c1fa8cd3032658cc55842fd86460bf427d83db2642312c49f89410f02311c34692ef0cfe104c5d442fd86560f6c99093af06e61a34977867f0b122b643a196ff0df60f8c1be808b0826056c471895105fa24521beca3d166e240c5668b0d02b645fc20985fe86e70f6c9d7932106e63a241ed9321275e0df4acf87810e8607542b48c0f070e0e0a1beccd9171a2ae41ca937f23050dce1ed932106f90dc61ed93af170d0caeb19800486470014190c2090e290c066068745173d0bf60a8838706010b4e10f94ed1abd0aee2e78290857306e498193e884d31c24477423b88624fa2118cf6506560cb418b8f4483532414045899083370f7c26d40d38b8e488c0ab9114812326fc0458a248113542c6694005800a02445318091000a09a40444091800a0224048857b07010246048819b000b1d0c0698005011208c404e93210c92138493f849881a702241908005811200140d48005011246141fc83030d7e0b4cb4d926904764f12002c09101120bf41f18d6503f2034c1188315089a201ca8a8649000a050c214851f19a631ac66b8cab037205fc0a681a7194e275c7e791c115ba330c8048cba800b02742058231000a142c2bb81670f3a0d5c38683b105760ae4362923f15ba06949ff94e528660f3c33d88e08643081c6b241a99aca0f6410640d38112034c0d4857b0e860e020d4c0d3011206a4134c373084906a60698091033702242c1838081a71d0c0cd8a3d01a629ec5668179011202749908b35137a2c341c78aef0c92377c27081a90fa9066e4e880d3889a2172044c08901a615ec0cd893f1282246a0cdc08901a615ec53d819b122a244c48d419b811200cc069842707c61c54103819b0ca62ce42ec40d38e86066c0448a7b0066) (q (ReplayFast.packedGroup 6 0xdee13e837a89bb09f426e487784fa319a02ec27d00b912b613e84ac823309f408c486d84fa3bf2434c27d2ba5219e13e8bfe90c309f4966485b84fa24c20cfc19f036505d613e8174849b09340d94859aa4a06ca3cec79d03651a1634281b2834309f40d045358a6a06ca42acbd90365214e13e9578832309f40c8485184fa3682427c27d254d213613e9198909309f48dc484584fa51b241dc27d2a3920e613e8dac905f09f46d3482d84fa216a411c27d17f9208613e88be903309f47cf481784fa2ada200c4010365056e0ad81b2902309f4708480b84fa5b7a404c27d12951d8613e8760900309f472647ff84fa49f23fcc27d26dd1fb613e949e8d5b09f435647e1926a06ca3edd4cb03651f6613e93d48f7f09f4a6b45898b1206ca3dbc27d28b51ebe13e94b4890709f4241479b84fa4e623ccc27d26891e5613e94288f2709f46de478184fa47723bfc27d12711dee13e887c8ccb09f4332476d84fa44b23b5c27d22011d3613e90e6856b0ad40d94233846606ca11fc27d047d0ade15b81b285630ac40d942a7854e06ca155c2ab0365038607081b284ef09dc0d946bd8d7a06ca363c27d0d8d03ae13e80ea84f709f413d46c38d8606ca1f0c27d07c1035606a81b281b7036c0d9427584ea06ca06fc0df03651d2e13c802a8e874b341258f3f0b9e43a239fc34b06920d3a1b8c005036614bc1b845f98c921d5a2b4c001050209fc6b841939166064a28ac29905023aa21d2c3a5091b0a641408df4874b0a641408eab032e39921b8c5ff035706ac14c829b1dd63bcc28a8e72869f3aec1a782e105063d6c28a906a869f0a641b842d3891a3fdc802831d1ff106ae170829d1f06432c28a90d6835306ac00281b3048600140d981ab0066027480e8da103520b4c23a842d026a5732169c00503664bec1fe91711b5245046a9946506ca30720d4c005036606ac80e8da103aa02740d4917122824b04a3241558bfe05540ab8a3c835300140d981ab203a36840ea809d1aa60c6c19a946520763ddc1528033045206a442e41ab83aa00140d5915b074e0e8404e800503660d3c1698297000a06cc04e834f079e15a41d282951d9d0e961b283a48ad30a5477343a5813a30721a7c8d925ba0c6c1a78e9f20660d941d2434f869e30720d5d2fb035512d642e81510463567c55841d5800a06cc01d809d096a08c40d5c569074e0274019803b000a06cc39c885d08ea17e40d582a52b3e23641c381d48ad300142b445f9800a06a42b4c68d0452372a0d4c09d006600ec23a81a9156108c604e803b000a06cc9de86cf22b609ec3c58231117906a600281b3007602740a884b5074e06ac1d783ad074200cc39c82a10ad206a445e828f0bf22ff239cc00522b512d680e91dd19d10c8eb798321170d033e10184b5019d005e00b832287b7005c1ed442b802e10aa096c01702590f9e00b83e68e6b005c48f4093802e024a1a9c01706a51b3600b86cc859b005c1664731802e381a32ac0170ca91c8e00b8e748dfb005ca2b46ed802e3fba365c0171f851b1600b8c3e8d7f005c3ec44d7802e135a34cc01711511a4600b89228cb3005c32c4493802e124a342c0170e950fa600b83e889bf005c26f467d802e246a32bc01715a1194e00b95808c9f005c70f4649802e479230ec0171381186600b8cfc8c2b005c32b415b802e056a308c0172849182e00b89528c13005c5d440ff802e03fa301c0172535175e00b8b028bab005cb2145c7802e56e22e2c01721f5166e00b91f68b2f005caca4595802e4d8a2c5c0172475162600b91868317005c0c54587802e467a208c017238d05a600b81688707005c452436d802e4572180c01724010bce00b91de84e7005c8934241802e22620f8c0172251067600b861c8057005c01540cf80760c845588b3103e2027417987230f5e2e1c0bc890f27d20c043ea8ccb10c2479c407827318d60e3c0ce8ddd06da033c0a6807305f20904132835b0df61d320f8c38306c60074179873d064200ec5988ab118860dac0a8856f0b36332c0f88411170d07c600b81fd07f647b40f885470b0d0e0e179873d064200ec5988ab1188631ac2b7839520a62e1c1c187ac896b080c3c082f28893005c2e7850b2abd0bce1908cd70ace00ec55c873d000a06cc59b82a50b86021c6398b8d071e112417983d3096911261908b3719ae021c5c6803b15720a94639838f02f64f8c0458567013a109c1f18f971a824fa40a687d51c1a21848f3880f196237741b6847d05f211246c9458798ae113a101ccbf06421e0465d403b813658c4101842f013a00ea2b6c2811c310d1600b83448ad340741d392e511b115761d0842c8aa300148914541879a2c4a19ec0050d8d0cc600b85510a9a019c8cf913b0055047608e833d066244ba19ecfd7067a3e6a04bc5411142025a2a0cf371e720c64799411d823a3d0229ec63d2bd114b62968d6b1b0114b618c83331b81136e1418d0689ab160c3ab44a79fb2136c26a4089813a00cc044444d973a11c407183350666439422684a68a37146c76983271d79146e18c83331d8914662a5854f102913ee2e7925b287614c2270d2cf173a0c6418d8db489b70cd4194946e89ab0a0c45c44cd8a0a1d52253d0e506263d647b1801306664f547a144998a82500a246c48d20ce0c64830448d86660c9c82b447f802e) (ReplayFast.packedGroup 6 0xadc04e801d0066001484f8ec120ba18c401c80a921c61f748af803f213a194c1a2800923961a14811438186320ccc84f43558366026c10e82b701fa044c1aa831906890d5685b8ecd039642e21a2d0971d82072c849426d803a1a14136406580ca099a0e5c129007218cc254822d0dd21f9404787ab01a106ce35e8005035104f603b825e8137026c1a296b5013a04f400e83450d0a087403b800501fa00cc8d881cb08a6286430081571eea3d2c18c8f68827b0d1404e801d027a1c240d9434581360944002803306832ab4004409b80ee03f401980050136083c04b409b827a01dc002809b030e0c2c2c6809d00660f4438d418d8bc200220a0c18d0db1026e03b82b70066001418581410136538a185c0fd0066084404b42df8db61b3209ec09d003a1b0c35e800505be04f418086532c010b7e16f8583013a0074342921f06550b7e00282df2d6a0c2a195c6c302b609cc37c430b8066057216fc07701fa00cc002820f05be340c7a042dd9fae0eec7e2426d8dde50ea12ad27323d20fca120c6f32c2d07fe361801d2bd21bcc8bb81b38aea06ca0fac01d06021ddc48c934683bf09cc1e441cf8eee00220d4c6db013a0074019868d0d9a002208dce8702363c1a0c9ca050a020d020c4c03316fe0414645416980662de40828c8282c300cc1074105820a023c20780331432023c28e4121a31218fc3634105820a023c2078484820b073c3b18105011e103c99186c9024259f457787832a5603e4a2c84f31646087456c4121811e00cc5984105881e0f82080c6a30d8d03f601980fd013a310a07ec09d020a30b404e8b010202058407e809d277a1b2436b812113ea4c2461c4121820245c49de809d003a0ff430c808b054a00140b486db0f6e04820b4c54502d246440d441698d821f3437341018202022c04e8033003a11d42ba867c82c302740438b008277125425786b1080504de33f84dc820b023c080c09d160103f604e8b58817f18ec3fc8db280e304dc5198af5070e2c12014c02900e2087406f95a90271021632482dc80e301c40fe808480e3554c038815c810b00a410f813b01ae06249744071817e01c437180bf043e03742eb83e101ae1b3c13d969880e3037406b8029043e178c32084c3097601c436989930c320bcc28781f50b76006c0f192e880e3087c30180fd00e2162c37240718052087c0fa801b010a01c498e92e881fb095c37240bf8fda087c014813b03fa0f8409c825b008e36cc32086bb0fb20c0412a809f010a02fc0f195b70056041407e85b5096e04040b488a3251d04061f08db30c82087c0804105843e0f846d986410d760c042d285cf0203198c475826c81fb087c015932d03ea1bd43b98722817f021487a82410702077cadb4029843e02fc2e680290c8203f40fe81e90c32057207ec0fd0052087405f84bd09861aec32085cf0b9a0414080821f2a964a1409f804704b6184411f8663013a0584977888082c3168418092ef0b0a1bb2014c0bf0b9e05840808193005204c42648db30f72120ca7b4029820205840c986e3090600a20c9c21f013a0f843ff81fd281a0d120b0c0bf0b9e1dc49c887b882bb02f450c8087192d02fe05f86e302c202fc08280fd0202087c0ae8193013a05c411c8237090600ac6d9882103ee1b640ce830105e60c2c1aa86f883ef19eca734193817e2fdc05f815d06560e34082821f0db21b9c30c825b03d221620b0c0bf15b1057607e81010d4e1a940fa40bf81fa040410f80bf02ba15d434690c302c208dc01586630ea5058607e821d03424f343ec84c7008e222c2db846282bb0874320821f02ba4f343ec804703fd057607e8101043e08dc0158355017e07dc2608131250a05740b0853127d616120b0c161032505760ae932483ef11ac0fb954a88d7087c05f864108d615e404f878f027d11ae05f821f046e11aa0ffc13f03fe1e3e0fe81e901e10d561aa8aa7251d11ae07e81010056064c0b4878e832717c42c240bf81fa087435d8641020a040410f80bf03ea16bc25b9285032611ac023825b0c2204cc11f8d630cc617e444283010ddb1bb41ea86e4910b0274440c42f0011198e1aa8bc9251d11ae08080bf01fa087435d827b08d607d42db84bb08c511ae05f80fd043a1aec13d85a70986118e09f81fd03d20f841e241f58bc64a4410f802b0cae221205fc6bb0c82087c2da80bf23ae1a3ca79846305e61b6437240bf911616d410f80bf0db6096c33d8c1f08d6180c06b80fd027102fe44585a5043e02fc2aa85570c06035c44780fd0272554409d825503fa07d433386d3210600220fac641043e193c17986f12442002205fc21d0c82222c11f85b90d76087c05f82f308d6437c08281ed03fa1afc00440bf911616e42da85b10b4a178c331888101ae03f405f8d2d03e9222e2da85a5009a221602a84c6910316e42da85a5043e08fc01582650dea1ee49969489104207b237ac21f02d20b2c947446b8c9e11ac37a45df843244da00bc5cf2932125ca0e949b0bbe09cc22480172a891d0e3f6969884fb09f43a1419384fa064a226c27d089911fe13e8c18836711fc0d9401f84fa007a1b9c27d06e51f0e3e181b287b70f6c0d9432b84fa0caa17ec27d05f921f6ad981b2885710ac0d9440b881606ca096c12d03650cfe19f81b2849f093c0d94005800a06ca10cc27d0431))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec404847f0de21a8404e87ff010a484c32287930482202c0238011001e20bc0d083c90066108c1a08213022a04e2042c80b0f2602743ff8039008a01ec40486f100221914120808507c102066cb8080810b1a3421186e50f360f2203dc0330b4a0f84211807b0ec20ab42e883c9121a1db203dc09d0b4a202c00885cf17921c6c1e4868d00b71e6c37240459016011c007804500b3027402c85cf0e360f843468d5d0dca10b41fc928a80b302743b0847f04323574ae7890d04a5011604e882f00721e4c1f0880b008e202409f86f10c1e19143ff8241006610d402283c907f20af426e8806808b15741f04039813a1ffc41785a70b6e00e440484c708fd00fe40486ef013a219c999871a80730eb404e882f1a7500be39784d4800f09f4b714003807e357c18a802f007238040a2800302de15d49eb8007008a583402c814d0a5a0074209855f09be075407384a50201016601c80031abe00bc18a925f23dd00e601780071abe4f5c01d81a71abe0c54068855d01c5000e01780031abe00e40d38f98807300bc0038003202e4f5c0198d5f062a3e64211878b00720164106813501c6068496e4059862a357c02293d72c1a1e2c0b784231d0600740fe86cb10324b9c0c685291be500e618a836b0e8e0de412c9010806b0e1c359402f800e4f5c1f093d70006001c01780591abe0c5480b8e1b021a407c01a9465120e00ec0b785292c1a14b41d7874506f640346858477195900d601a80390f0100d625184c1201a18bc01a8477087a20a43d2805b1e16205c7cc405981c64b744088138805f000c0868e1b000e405c6af852d27ae0c54068818d01c64b741d6802f00b2403498d8523024101660938266805f0eb4017812b09460ebc8ce900d0c5e11dc21e8085105213443d2807b2c3e01640878f0a81a32184b718f3f0f1602c429482bb0d5e519201fc215000d00e601d87ce800f00e40c6800327ae0aac1699017007e404c3148d5f000e3fc406882c7058a04f478540d1807e404c068887b1106457c40188db05de3c2c20a813d9f3201048054007807e404c34b82c301a221ec44183bd22be200c13782ef000e0e1412240d1807e404c068811705e2086c3fd40d1807e404c34b800500661ad42518eff1e1620747cc813d1c3500e69eb8003007e404c210810d095604a4124888310060bda001c003031a4f5c116803f1f820c641998d5f000a060c01c8033024a3f2409e8e36807318b4a5787e50f5600e406841838c5a52bc3f287ab0072045c068c6e9011e0344255909880074f5c116803f1f82001418c83330066357c18a82ab203e0b4c0018183022e07b478f81311f9107b6163881b04d5060e77f90e12d1a094478f878b030620740f681a71c6d000e11693d7094600fc7e082ab05a61a5c31686b504e221fc001915911b909461088fc8845b0c64199852d27ae07cc80f829704fe428c83082af075a0ebc40a421587c24f5a0ffc1ff06660c646e141ff9b060c746b6418d8a3606320facdd3064e35ba0f9c2950a35073e8a388630fae21044568533252506ce6a88d5b063235620d4c68d022701b4373409b88f601fa036c03f00da02740ff406d813a0074361806d0c3206cc019800503e501de82082cf20fd01b61cf803e80cb00cc0028008807f1b0c35e809d003a01b404d8301007e1b6c32d82f30eed00fe04d800500ee094401f86c30d7a0194089418d9d260c74751411381fa0274019891903ea0b4c7b782c9202a408418e903c80cb026c03b806d00ca466c945409b80ee01b408986db00ca027400e806d022619840ad86db0066001435e86d90136002438186c304a61a64a5b816e8227027407e807704a2044c169826d01361af401980050319044e01f809b0d7a01dc07e809d00660014089901520420c7481e826d031b00240d487590a420632089c033000a044a09ec1a70429044e1648826810b12a41e0406d80da00fc03b808503663e8a065c3012c01021603b809b010a069c12e4085800a026c12882b7013a00cc0b78215041e045c55680cb010a05140f28e830271032e04e801d006600143428008810b094455685e300da00fc03b82b7013a00cc00280090d861af400e80850196056c384832a819719dc32f8e9d2002336c81b406d8cd204f201fc06d007e189c1288077056e03f428d82d3007252bc05487e50f56044c08b86e9011e032a089c06d007e027400e8033000a49bc089864b02b6476c0044113813601dc01f866904ce011415b806d01fa146c31394af0fce217c336866f08da4c1c0d38a1a80db0d5404d821d022600fc3138251056e0274116806d0c964d34330873d0cda21c4439915f0fbe52bc8718eb106863bb2036c09d04da00740ad806d0e12063604d809d266605ba036c09d003a056c378835504da026c10e8113007e19a436186bd0066001438d85250a4206340e7800900da17542458099014219aa116c355013a09b404d86c3003a00cc002822d0e7a4d1c38d85130a42296c1c0846d071908b611687e710be0d5404e826d013600fc31386c3003a00cc002866d0ce6192c236815b0de20d1438d852107020e360368008870300cc0e74345813a09b4999834486ab01dc01f866904bd0d1639e809d003a19b4325815b0e1205ba01fc1b301fa0d541c0803f064e42ea01fc3550366026c361821d04a2) (ReplayFast.packedGroup 6 0x5b8c93f88490bfe150c23484610be635dc88b820700d613ac3cd947f05aa01141b880810df6272c4de8c0d134d019e0198067008a01fc05b92f1049e1b6c09e407f80fe0494274407f8aaa019c022803300d6093c00888e727fe150c02585f30362082a035c6db00710116022807e80cf00fc99780670d5a096c42484691aee029a033c09b016e042c033806a81374cbca96809a814f0204504409b8d1a096c0408e3a80d74cbc01f952d0066088c05b810b29be01ac96393490cf61a340b8812d014e15c42be809b0e364444105965d15e9029e287810b00d64bc4a6f863b0066177439882fb0c2a1bdc554840d2222482c0d8820b0bd9026e01985710afa1c6c888967f0416071201fc1d5021a00fc05380b701a2026c085806b258e09ec0338e6125e2537c071952d00f2103c0198223049e18ec6f194fd0396060c20683b10d320dfa0eac10d0dcd072e04789bc8307023c17482db15ca5874573410d807e02dc05380d10136042c03592c704f6398420794df048e043409ec78d024b168c087c5eb119e481a086c6db04c10346071803f016e173424b85350342499a04dc125021e043493f911701c600fc11196af01a204cc04d92a50d0619dc30585a30b4e04f435182470db6056c2738555030605bc0c5c4110ba5060e02b80ff02cb0c440a5413d8d0615ec07180a7011e103c01988e70dc61aa432a813d0eea2c6c51e8b2d082e2c0209ec08f1645049601f80b70f29043e93f810e8243161c2cb410f807e02dc087848303421b72087c10f048e1b9a087c10f01c6029c01f80b7044609dc09085f30066239c207952d0bba04cc10285f5254a1a1437285a10b4a169c3a886d509ca10442ac841b0a7a015c0c595e6824354b43d4410f821a038c01f810f22c602dc01981a12bad043e086916301c600cc473927f2a19043601f810301c602dc053840f044625bc13d810d02664c12086c96f0af254b401992db29fa18e42e38679021a015447386db2dad043621589470819038e01f80a712f6038c2bc846129fa013c938945111ee04c472940e3807e029c4bd840f01c6173424b8235009e0434412810f1a86082a087c03f014e125c73085cd046a394cb2c8260821b04c406f848321d9038e01f80a7016e21d409880d1aa5a4a542fa403f807e023c34d403f814e54b403c803f0be901e604780d100f22bc201fc0e308c249fc97194db014e103ca96803314c62b6420682471a2e00fa080c23311cd038e27485a3254a026a068c40f07d60fb41f740a781364a942d1949b24fe4a540fd92e321be023ca968223166e26f45778a3d165a2c8c1f680a709d6440c3548b1b14ca1afc58040a7a5c62c8c94a81fb147a437c4de927f03d2029c58d953d00ea13fc1c840a7a54a168c93f92e326861a2c9ce848306ed026ea9685f4810b0df414c8c6880ff00ccaeb82fd2dc6013c923405982ca1c6a022c6a30c6a1b1a01fc41f1daa42fc81281cb218100e627684eb0a864e4a016c587078d003e3c98645013a202c4178047007e582c01680a72bb21bc400780391c1e338c02c81008073003c04e80a72bb2184c5e480350e7a00fc01c87ff105e03f43c9868d00fe128c23f804508623e347c981250f5e1eec77c407f806a1a34007873d007e02743ff879300fe3e348998f9280ff00d4346800f013a029caec86f1005a1914b05873d0ffe20bc3c9807f22663514737828300b23d7203fc00f013a029caec86f1005a1914b05882f0f26038c6a48058801f1e4c04e87ff007e00d40538bc92bb203f401c831b00fe065c39e882f0d1a003c23f804521364254092809a801f202c0238039006a1a3404e87ff007e029c5e495d901fa0c6c03f86f10c2600b439e8011105e191425181210506043c1d6879b0f5e0214007850509dd01fe03f80a7806a02743ff87931a6a169c0078575007e202c0238011105e03f4346826515a61db4068843080ff00b404e86452c1600fc4058047105e2f24aec8e3319de37dc37882831c4a01661d6800f0b7500b601a873d0072202c023802d002202743ff882f01fa1e4c32285a30482202469a805908fe1a34251810d063601fc3388e311c5a37dc32682831c6a1e6c712407f8636065c2518121050604940878811027228840ab807f2126425c78d8477014d01fe899807f08fa4242090cec122663afa087d05d2266416a086c80b008e00d43c9809d0ffe016434685a3101211fc251873d002220bc372879b01c604048998f5d050639ba080ce0b050637c2071cf5f050639c2040c0811b2e002a02cc5a30c8a1e4c04e87ff048200d401f880b008e004441780fd00b210c2042d09b1c664254850861f1e3901660688d5c806b00fc01c809d105e202c3c98aa70e360beca5c83e100b21d840b2844f22e200d41fc94bc80b3004407e827b086100d607e8033006901162198e72807f00fc322803901fa027441784450eda2a9c48695e8807f202c023803f1aba202c00886b101a100fe4058011013a00fa01ac035046100e61f0809d0c8a10d404e882f00721e4c02c880b002234ec022808501a3095c3cd86de810b01ec0238d5c80f703f401984b4808b027402285830aee1c6a02cc4371ef5011604e882f0072202c0088d3b008e1e4c0d88557266600fea5c827a807300e4022803f001f202c023800f00f60162022c039008a)) (q (ReplayFast.packedGroup 6 0x8b412d85071dae3b7c7568ed91bf611dc164868f13cd0176104800b000a5b8c0198369045a096c93f94dd040e123414c82811d563ac475987450256367c3c9868f074a0172116c241053208b2120caab050651d4837422d845a0a04755422d850208b211ac20900160014b718033040236cc01e86e317ee1aa499086d8845b1d2475a4225a1aa42ac3a090ae84371a8c083421590d2181c872413783420044afd406180c2001409b82e717b907b631e84c1048104de03089f5064204dc07e9320826f001423a8c43054a04da0edc0fd085d073e00596e281f3125427983eb01f2073c0ed95910a72571a0f3c41d0019062e30d818a81c303842fc41d588521dd20a1c31502850716121800481eb13e407a41b787a6150208cc119000906be0988efe833f1af40cf4195895a001208fc797003904363b0806c82172004036410784f60012070c2c10039034e11286f30339030e30386548157153c1f440a580d6023c1c5406b811e26f4052927f011e2cb42078bb70eea5abc51e800b164601ac01f857b0bd6169c2d287690bfa2c043e28417027901ae3b48bb700f25abc00580ab0186023c2078b23147a2ca409e8aef01f201aa061c7690af649fc047800b0d361a2c8d686e50d7a1b6432f9193203102ae5db86b8814b1da42fa406b90d656f202eca21134610ec4d0401b8f6228744e480f913d500562d290308017002c971805d144e017400d80d3002a002c97189bd141243f42ec85fb139601ac91c89fb26e227d202ec01b01a600540ca85cd25c645e4086856f00ba2c4c93f806902a62fbc1fb93e91f2e1f4c33a874512e101ae0ca838f2af61fca02ec5cd22f2034c2f88b708037002c08585cd145245e406c4015835e002c2e695eb2c76269a005d3eb03aa045c035805d018617ec01992e302164cc40839271014a06fc00586c1002a045c10d80a3003602ac93f8458815700cc9ef85cd098e20ec2da816d078e450c1a7839d2149002e02e86bb0d82030c9989271002a045c2e685dd10ee43e432c867b045a030c998810724e200cc052805d022e21dc68b800b023e04ac1408f148017002c14081231c050176061810b24e200cc0df8015022e17342ee81ed05fa132c262821f0f72209402e86470ffe142c2b8885b059616541398767077e19ec0f386df07aa071200ac1170b9a00cc00880e1002a07b40db80ab09950056019811701864cc493880e1042a041c05281bf002a00442e685dd0d821aec0d0821b009a12ec2cd867b045b0344130421b9b2e123210ac01110ee4b4402381a127bd0386019821d01c1029608b80a510ee3a420fdc00105020a146ed41ed89361ab40db4107820e075687e810b0ae20cfa0e2cfaf0ab103860708100820f00cc08b80c3020e1e640f081e924fe17342f59271265a16d49ab8373078906de6d9882d14f1041e06181e1020e045c5d341b18362150458041b1811e0f4c6164107a4fe030c08381170b9a06c400a81b7009e17120dbc4970b9a00cc93384c70342111c3dc93de8363125c2e6879924e24cb20d7d35f02164b8c3158a96818749c40618117092e173493f85eb0a864c2a09ec7f51635030e08585cd25c617ac938857d01862e346638cd91962215c55c40c3a5c649c42e685eb0afa071408b80d3035e176409e812503620fdc0db81b903b2030c3e987c903920c920e2cc0f169a30045f9885714dd06c60698b7105ce0012069c10b01a5049608b81251ee1060e6d987bf27bd04f62e685eb0afa4fac002820a824b337468d411b800a1e7a085d0fd0a8a45c408590fd0a8a1734970810e821717348bc810b1626043493f92e321fa15f408580690b9a17c48bc8545152e2dc496c919b07c65b6c62c410da5c617348bc879e821717348bc92e30f3e17342f890fd0afa1ae404791790ab615148ff952d147a2c6c3c18179011e58048cd8aef0d922c34add87250b21038e3b887b90fc1034e97185f481a3196c1ae409b813635ec14d8d7081370a4c14b8dda80d71734356823500d602c404d40ab8162173435682350137013c87c406b8d5a173426581a121fa15e42b8888e808b00f4035927f007e011494a857b25c607ec0b7809b0aa611845d180ab0e3a03441548f8881a3282464384ff18fd02ae0b78af513e2309c6118c21171e0e4c27f8f88813700f40229295254a168c2d0857b0bba088c42484e903ca156430586850d061b9a022c03d00d649fc01f966d008901ae002820100d501160b780690e3630b43cf8707152d00f601e85cd021e125c00290fd0a86212201ec03f007a011493f8c94808b026c022407f88221d4a022c07f007a011401f952d0eea32645898c9d190e28245f787c5018a03cc1fb924118fe103427f8f2f290a3b9204dc51300fe15f401e8045007e54b42b08775162632746438a0917de32240dc80c501a65aac61687d30f9219d490a814d0136145c37d82e70f39026e21c910f1b1d01fe03f803f007a082c94a8e53008a026c50440a78b4655aa04dc09b016e3984a6f824d0e3659fc055409b8136500408d81230252395a04dc9af1e0e047c70a407f807a082c035c6ad1092019e2a185f2807b011401980050d5a49fc42485ff0a8611a423085f31aee081c27586a90f360044a3f84552dc61b9c3638641007a18f4a408fff0e8237cc3f582e0808b00cc03380050d5a) (q (ReplayFast.packedGroup 6 0x26f20fdc00b0011060e1d88426811b060c28594dd011a02743ff82b103f5023628581830c8e143c04682030d161c5a101c08d0a16060c323850f0a9614fc3ac8716811b1a3c3738203011a060c11783030ffd08be2858183043a5372101c68f011a57241a481830a96153429f875704064c5c1178dc50a160a6c1228bab1b9908be0c1850b29ba09b4349822f0f3e022c9388cd2845f060c28594dd2a2e0864045822f02a649c4558422f9a9a1d1c6a3421998b20e3c54b4203811a05c4ae441fb8b5e168443e408d8a16060ca6e808d0b5e168443e85b1011a16cc10c408d8306015410f85110a7e080c0fd82a3046a0a6c0468d108407060c3ff835b00aa142c28885490a7e2eac1018001045e1a0424780a102d909166e282991a1d08d60c18055043e144429f81fb05463464046c0b100561a3c0464219854e0f1a104c00104070a0c1408d108307152429f848904b6121a086c5ff1526023c51d40e784de1ada059cfd90506129c13b8ed280b711bc13f84da8027004c00281f3046a004c02d80e70166001401d8209048a032408683690c8208fc0238005030600343fe83a514ed04360098005048a03240738235003a108c086864104fa1864101410d800a11fc10c8235003a0aa4149810c85530014059805b01ce11fc07e8013048a03241048235089a0a9465d424581ce082411a805b01660014154847f28760184122844d23362172122c0e7048a108c11a82a904120074320861910b90916073824500250aa611a801d000a086423f8293a5de1a34304427d801e4bba122c209048909b659a8b0d071e28f211ac0e7002608d4104809d048b001414c800c846b07cc00240c790622c7c06389b8840f027439f8368802700141038013024f1a743634013848a081c02d80e70166001409380330846003c13692ef00263aac76882c90f59004e1228005040e049c04e823f0026039c00792ef08fe108c13682b301fa00cc02d80b3046a090413b8313054a33546049079066a1bac7364277894e22e418d8ec4846b09140028207024e027411f801301ce003c977847f084609b415980fd0066016c0598257046a0c4c25390790f5908d60738127000a091400792ef040e1b1c04e87ff0566108c01980b3054a133c1bc852f075202242e88d1f1a424622093d39b084e0ab414980b300b600141f18277048a049c37284d30d1a096c12b9163091a0aa413e8651055e14543b682ab04690abe002848d081e0c5c1b387e90fde204c1cc839b074a1d143c98eba84fb09f475242ab9d761d141978cd3197a2cd46568061010e13f423c89dd171655044884235800a02cc02d8293048a134c8b182a90dca1a3409385ff046a0aac3a28eba855b0a4c059805b000a091402e86e509a617643468de305520aae65e843b19590aa61408eb084ef09dc75c42938166039c122800d0412017437284d30bb21a3412d8de30a0e283c76b427d85023a9a13bc2811dbd066e4d689e9054a021c0cd426d8dfa185c36342458166016c103800506d2086423f8245021a0da404e871f0aea1a34ae6825f15a658a2122c207000a039c059805b06d21b1c34e809d003a108c30c8eaf08fe03f40198b9d08e2063422683330e8a0ea41528d051a0e3a848c4876f0ba2243466a42078c7a18d4320860700b6039c0598005173a0da4238809d01fa0cd40c6844d06660c347318e8304cd06360c6851b1d2907ce1228caf1645016e02d800501ce081c35186c70c7a18fc6b9864100660934a3f821a80b71a8c059800500b609b407e82ad074e1b1c3208635094a2f2c0f98df3031a3a52136c6a3000a5bb4136427185ce3022136c0050d462004136426f85263412136c427000a02cc00680fb1ffe0cbc03083b106b1016e351805b067903ee136829901f509b676382931d29016e31e86350c82016c21383f91bcd016e002803b013a03f41d38d5f0f16016a0fec24d08e6052419c806081d3401c6b6800281cf039c2ae80e70d460014363864101660212073c42f01ce02cc2a840e7813a02cc00287d9008e04fc31140b3800a02ccb71813501ce10ba059c0052dc6039c13693cd009a064407580b306420b6434e93ab085e0f8c0fe84eb09a61b94346932100761eb442e823104de03a47448d4109e6080e1018cbc84df334c66b8b87198632ac65d856f0b2509b6073939b000a213c56e426b800a0034132c3d310b908a6149856c82170d7c18f806081cf02749e6806d01fa5b8c01d878101ce0e9c1568d5e81cf027403696e300761e04428847f279a03f4019810b01ce3ea4189842d233604c4114807b0f5a09ac77a82c71e85042e036847f2dc6027401d8781279a03f408594b90c7a1a7c34e91a10d5e585c2d382650792108c04b426580da11fc04e885102160994a5c426b80da03f423f96e310a2027401d87810bee096408594b904fe3d6418c8f5704cb08a4189425984fe3d8a128c63d28764d1c40a847e849b0d84444806084930ed41d98814824b049466e89ca848b32bc17242438d5a34b202ec05d0e2909061208ef10e8a3b32120c741179908d623f93ce82571a8cb7641279d560a04763405d846a00cc10082090016001402e803d0d464c8436385df0c6a1b9202ed27f046a082400580052dc600cc1b494dd045a1b6c12d805d02560a0c835906d024e389a095c369000a) (ReplayFast.packedGroup 6 0x4c35180930a16173c05d85e3104502ee01a809d017600ec3c581a0817700d400980930b9e0e8421683a7013a1efc1d783ad01fa00cc10680bb0a4e04742d484c6823b00d400983af0b9e142c35188228177173c285829101d24672049c3a7006a02743df806f01fa00cc0b7871b007618840c6406f875e004c04e801d07421b0415540358126003c05d803503be027400e80fd074e0e841d6806f050a05bc28584130a4a15d438789210925031e7448b86806b03f404e83a7075e024c38d94b9006a142c05d82850542149441140bb8cca1b8a049c093074e03f40ac8093074e03f46af80b10efe0274430803b02de173c025816b0496024c1d380fd01d20a7a049c09d037a00143ff8093074e0e8407e8033085a08fc0fa88390dbe120c05d82172b621e6c436877b023a0a940cd80c7048209c210bc033125643d410640bb800a00ec3c5879a812706f404980bb000a0e9c07e8753107207d205dc005013a02ec3a9409383be06f400283ad074e027400e80fd0932357c0ac816f0126241a0dec185037a0f8410b41bd806606f41f082d285ab1aa41f340f1813a007401980f085a706a4002803300320e841d7849100110b3e3ae8c5885931dd406c80a5192a2fbc5898b2f152d05460a88a288587002c42842bd839e001214fc0210d5a1dac0e085ba853b1c6c2bd84ee8513001410d81aa84ff073c01988e883ef07dc33d80d10ccd094e2e9819c847f02749e6820781761b9a101c0bd16e107fe32780128123080c04841dfa5de4ccc394868d0f46027400e8608830b0f840d44169810e2c4a0b0c7110c3100960128e4921b211ec86e4025804a391c23e90da804b11dc012415f850238aa0a7d5ad05360a0483e4149869255c20a0c0050282081c2ff41418b9e228a09fc0b1256904763c582bb1e7d00be00780fd03ea0e9c01740d5857a035204bc11d287a025a080c58703bd035638d89a72786352c5104077813a2e94148880480df03f415083a70511019628595aa80330014019800900ca02743b180d522c2466c2f0806d000a007401980770c6e1fdcb05871b29721d3c30c85d50a4a032c97083a1074616ec14f806f003212843f182f5041e1dc408a81411e0101de032809d0ec603548b0806d003a476c03b86870d1e194c09f819d0eee151430240df8ca61b8a03bc033000a019404e876301aa3dbc16091612336007488882532cfe037c1d086870ca601da06fc09d003a037a06ac09d02920e7c8a0877880cb035403280fd013a00747d480df8d0e186206ac637013a45dc0028033001203f431b806d000a027400e960b0e9e1864970919b07420e8c14f801902c2025a05dc04d0c7608fa03bc07705920b0c82a400781fa027411e800714e901be87480bb053d006604e871b0ec617841f0801d0aee060408080d501be162400c814f030a01bc12e4101813a1c6c2bb801d0616040413f8525141216ec874952f02be05a200cc01d00321622037c55900de50ca09fc3db074e476a082c139010210640828a08815301b404e8033041e0bd409f80a9057a041420c40a9841e3f5473f8fb3057a3eac34b80a903fd09fe019808f020a2b2c3c3834683ff0b0ca5441f587fe0a7413f88b881d307fc0fa400385ba03a47d3831903fe000a165cb2b011e324a0fac1f51b71040607e8033042234a206dc0db02010b1e03589be858b023c2078a19014a2cda160c033011e041487896b515990aa6a968782852f13d41544285850a529446c92dd053a0c6c8b64285852a0a5c7678319079d03a6199831d01d1022607e85ff01121bfc0458b3484ff09fc762831b1da509fe19a83291d7900be00780fd005e0b047e3828504fe3bca160c00f005e03f47e88e6504ff0cd469d402f81fa0a0c14e831520fa09fc7b088690c0e20e483d8d3b234a0c7482f90e5029220e402887ff125605cc01782bb1be600ec1f0427f866a419205dc0bb227d0006000827f0506341215bc0c50b92317c6f6843b0b310ace4b8911303910abe10f822314f10ab6490819c855738bc3bc869d06010aa62e480c515b62acc0a68833139d0a9e2be92528547020c1ab806084ef1cbc6d2426f839e0022122c00b001908d63b18008845f02c4430824c83bb160c362419386b201820b4c09d003a00cc0c9822f0b2a07740b4422f866e140cad741f3903e39ca0a1c1431415066e01981431449006e190800b000a5b8c6e3952d02224d6402e801b0016004c00280331be6001472f829b1cb5020e0418f6481cf039c14c86b682eb281c04789ba828705440a1808f0f0a26e20a8c06b028728243b48151028608d440341518406269a0a1c151028605d410081da82eb050c4e5927f001626f451081530ac606e400281f311221f14a9d414382a21da44de806114465bac0a1415182a205d40a88033139608042174175937a272c0438a2282a300140bc817503364c044de83d302a208bc4fd83f5270e288a117c2a51445066e0ba8203000a1da411789bd12da0f4cb0783f7033508be18a80331ca628840b796e3137a07cc90d41758406074c106800514c6002c00996e300660c54002842711d247241f18175070e288459c89b0840708bc101857715a60912136c0132dc629d2122c203045e1e8c002858109b908be1018daf045d08d602e8a26845f1da440342038406274451142038116)))) (q (q (ReplayFast.packedGroup 6 0x474091874d10d2181c30e82e32391048e14c81f2823b0004002811b001a1e4c08391c8806700cc621411b800200143ff80130f7e13ec2e78d350a621bbc030917104d5044e1328004820f0cb418b82991ccd0416000842e82030a6c0af40fb850203ea07ecc6b15620e3c66940838002020c011833881f70a6c83240f180460d5a074c49708cd037e2be81ac80bb00041f183be8037017406f801b02a1037e06f935902e9037e0a1808f058d01760e5805d1411034691f928a819732045008c8516ce31d442b8a8e8177000453c40a98c6e034a04ec08f06a1025e005812a8127000443c408980021d0a03dc001048901de0458cd28047000431e879300460da466f80e70d461b1c03d811900ee34b403240778002022404980772415024e1a6853c80ef00043c9802300f60da4351863d0d8e02240058027020e0ff479f947f00ee00ec443408980021e4c01183690d4618f4363827b0a4e149409f407b80021e4c01183690d4618f4363800b001a009c0db806101f6068403b80090f3e032c3a486db290101de0ee822a804701dc01188610002033421781352c6101de000863d0f2601dc03d804b1a2e33c4044869f0d76214cb7180eb051e1494b57947e811300043c98cf10c7a01dc03d819d0de21bbc04980890e1a10443638c05001620540a39555007600243cf87770e921b6ca414093908a130c36340898002018431e8077033a1bc43c98cf100f6012c363800b102a0034b06803b036d01ee000850f0ad2088c351819c80ef1e4c33d80d104bd01b600081fc80cb0004213405b8d5a02dc241878c80b30004126402f800200bc474403580020ce40c9402f800200bc53c403387a62cc2017c001045d007e64b8a090a0631fa00cc0010019003e00088e8800736cc000c0190002000c036800f013a1f643df93cd006a03f400f801325de1c140e680890bfe055c7b182831ced007e00c8033030a002200cc0010006190404e801d0c3201b400787bf279a00d407e839f0165000e00095a90005001e27b82548007001c00281850dce000412b809d00321c6c003800500660024000868f000e08cc04e876322c218ec00e86190bc2006403282b1000a00d401990f105820bec55394b90812101c1d196010baa3dbc05481050aee06048ab811b0ab2000c19885cf190d0066000863b000e001404e801d00660024078839f01bd001e000800710721b9a003c001013a081c0174003806607ac001856718b25b845b8400380660d1c258818918f61c941f883748003000400180190002044a001c1a90003000c000803507c200ec13640038002077c04e8003000e50ec0aa4007800200d407e83e10076007c6a992b320760eac1998221000d007e1f0800103be000c01a80fd013a00cc360815910ba007c22683f9013a007400183e1000207fc0c3859c803f0f8401d81df006a03f404e84c11032130c14885ff011251740ab82591ea1000e1f087650c26143c303800103be00d4019803b02b2000c2d385ad07520e8c0e1842d00b2024c00f81a314561aca02cc1df01fa027442290f900b2357a00fcb9d259e0d9475740038c0e00040ef81591b561d9428780350066000c1cf86f3061e1acc00f8a7500b611c48ce8122803f077c019885d007603f400f859f00f6130414880770bfe02240ab8d4e80f700d407e8d531b520e249e3401f806a205400340038002077c3b2850f006a03f404e83c9084607147dd800303660942000c035013a0074019800107c201ec025824b0f2220140b787810fc6583440c8145012e112400f86070c1e184c0ac810108460fe43d686d902fd007e1f0807b00020274402816f0f021e4440c824b009658340a28097017603a40688bf70f6a047400f40e987c2000404e807b0f021e44402816f0496012cb068145012e02ec2e78035003a03f40ff84d728324aca05dc5cf013a007407e85a901d24d342938690812f00d407e80970b5606cc21183c8812f104c2ba809d003a157c26f407b87c2000401a809d003a03f405d80130d821aec03d87350c92025c6af86a102d61ed4211828a82d71a34ae6811d18c5025e00984c3097602741d5816b0752133203dc0130d82056407e809d006601ec118818d0846025a0c6c03310ba004c26184c1018203f404e83cb038e1f2c8f3884b031a15cc29581ed0ab652f45dd86b2831b17fc0448970817700d407e809d1aa608f4674831b28ca1bcc05d8155a8321c6205dc3e101fa055404e801d0aea24841494093806a2e7453a80fd09c2024c22b400187c200d453a80130d821aec02d800101fa02ec27083ab0752024c8ce847125de50e404440bb87c200d453a80130d82056435d8b9d01fa0274019816f017608c41ca83870d660a94669416b83da004a0acc09d003a0ff430c41298cba533a091c2bb0111047609a842c81270274a1e80bb2bd100d601a8005037900d601a83e080df2a5c3808ab8806b00d468b8035013a04dc01a8013013a024c08e83a701fa357c38d85cf0d8201941d0842d00de0ebc1d686a300663d340ac803b1b6e201c8ce812902460b4467f415981fa0e9c03d882303f20a54680411d874200d400986c1074e1a8c04e801d04fa1924346825f0eb252f43bd86e48177027400e80ba812700d400986a3013a007404986c103be05bc05dc4130aea0ab2049c035075e) (q (ReplayFast.packedGroup 6 0x24600380bc8117001458940838d0a3692032c25b09dd016e00280a501b100ee002808f190e363c64a80c502ae39ba019c005027900360e2832f06763dca003d197000e00cc04793591661001e22896b50ec6001c0198575011e2cb2003c005006615fc2c1857526b201840038019079a038c1098111024a079c7804007a6461b24019857f0b06156c03093592336006401d8007193e2fcc65280f916ed001e2df800d1542001c65b403b98ca31844798c5c806715fc2c185750ab64d64030919b0ec659f4002803318fd00de0028c968067001454b8c97192a323c62c85bf000d00b600281b0805300140138189005a4cf410780928027474420482d50311003615f833b1b450016032809101560ee41db803300b6004c1fe80830052003410f800510ba4bbcb7586450ba2141436286a90dc5001601b805b0026024403283f907f60f8c0418029001a00ec002896d0352022c65d8b87156203f406496eb0fe20ae2045c005006e00a402d801300ca02441fd808303520fe41fe83e3001a00ec04596eb0462031c3598179071e4e4465e88b7195902ae02d80130052000a019c091010600a401980050b6a16dc356812280b7024404180290066016c2da85b70232048a02dc091010600dc05586bb00ca0ff425180cf043e02bc1b782cd00b502be03283fd0122020c01480370946033c00680ab0d761904019821f0076001405784c7002a173c40885ff00b62a6434686bf25de1b9407486fb0d9202cc661832301da068c55840ed812201941fc83fb07fa00dc01d8aef147a2c2c5998b172a564fc43938590816700dc01d80910bfe2a6403283f907f60ff40458aef147a4fc40ea8b0d16362ca459b87270b2254aa057c06507fa02440418029006e128c067800d043e1ee400b80af21861b12057c09100ca0fec1fe83e3006e00ec55a885d018e334c0578cc4815701941fe80290106001400180ab0f2a1b8c9c88bf704f2110436c40ab899200a639c8091015600a4076817f018200dc01d8005003208c4063885d01f6044c0ed8065026a0f8c1fc80b3020203f2076cad9005305fc041821f006e004c26184bb279a1304082948900524bbc38580130d760d4c35f8d5d0daa44e2014c091006e020c009817f01da04741f193cd0052128c060803b01e20d6c067814d156a031c42e8cd30203170c15c40f1806e020c08280130976130c2609489279a087c07888b30e1a150c2a281f70d2103c6009817f006e128c04880cf00b503b601b80830026128c26093cd0976130c048834b114601941d983b5019e141428c875500b502ce07d81970201020e0418091864200da041c09101660014032808301da004c68b81df049203c41ac40b380ca020c0768037007600140a880e7001e0ec410d82430026004401085cf02da0d5a057c44b1a8102aeb798036810700dc01d800500ca0fe403081b3147a2c341c38091033600141d880828123001405d800f01621e5201bc037000a019404881c307620ecc1da81df0176054440a8012812307c401a8023001e012c0de40778ea61d64396841080b701dc42e4037820a00dc002805b015e20b202dc037104a019402d83f907fa001404881230eda4bbc443409180b6087c00280650122006407d810704e60fec05580b2820f006411c864500c20cbc0a740b3800a006433d86df0daa0a0414d81251e2d02ae3b385b50b4a087cb7b918f0b2d024601b80130986019468b8641279a016c1fd83fd043e0014106882d015e221c05587a30b061d541a5814480b70af401bc06507fa00dc005806507fa00dc00683fb00b6024408380b303aa160406340b3801a00cc08d80b30372022c2e1858102ce303c66c8e0d21ee32b2059c2370472087c0028b3501661e4c977411b800a1cf4437410780b600141738c0a81670d6c8c287a3267a09cc208874b0059024608289b500c9016e006810500ca0fec1fe820d100e16040484037802600dc02d8ad9100d016e01b800500ca000cad4886f1aba1a340ca86de806f0014082820100061b9c00d805b04b60202019c03300ca0ec40014033801a004c002806507620ecc1da81f503da46740a0400d800a00342ff80610236006401982a501660a6c0d48107065e0c5c3c990a28003000401b414f8002053a06dc00101b507d6000820883e7000415741f180020a8a073c00101cd026e000809a83db0004689410b8002042a0f3c00103cd0216000808483d7000411640e38002038a00ac001002900b6000802c83bf00042b440bf800202fa0e6c001069d071e000840a838b000421240278002009a0e1c00107b106f600082fc836f000421541b380021ff20d6c001049d06ae0008224835300048e441a3800230320d0c0011ffd066e0008c048327000452a418d80020a1a0c4c0012d31061e000961a830b00044444183800255920c0c0011a2905fe000932082eb000466f416b800233820afc00129010566000948282ab0004a1a415180020da20a3c0012415051600081f0828700041e2413f80020f0a09bc0012151048e00083c6823b00041df411b800217fc9cd811a8167046c00287ff0f7e1f6400880b32b9e1c6c30784dc8167000400282890165046e00080050ffe2f2410a834f026e06aa006c11b001a018208dc0010236060c6d9400d8002001408d800d00660a9414d83d3043e) (ReplayFast.packedGroup 6 0x3496d927f2a1a009402185eb0a86060c000c15b033a213432080008087169c2d280250dca1b540c0815502b6182468b80970105009600692db0dca1a743038025008605540a38d17007a0234187813903a20982021c5a70b4a143ca9685dd0086455c02481ef0bd215643948733025204fa024c54703ca17ca021c5a70b461432012c6e50d3a481c2f585430a8e0094021942b09d1010e30d86070016138c0f08596805713fc0554025800a17ac2be8543254a481c287861b0c0e002c00692db24fe543401980250dca1b54a9685dd021e01e40348273005616dc0e084e901fe04c40218151023a450c028830f039a1f0a021c6070d3a0234133402b9b36050c68b8138804300140918143061e1032006c00d0042014c10f82b5039e0b0c308813500ce2e52010c04300161b0c0e781350be603ac2a18b94801b002c03280210d7a1b0c93f8049273a00cc006802b008f00140a8803f0dca1b54013927f0036002c02286bf00d22c4c6038092805715f4b2a85eb034e168c02c81f12936034a006c00500421b0c005927f273a0124032952d0bba087c12386e50daa056c287809b0afa59b4b2a85eb034a069c0159157136605c4394873302521cec03080df081a017400681aa8057169c2d18047043e49b4274846902ca00aa04dc005008e49fc00d800b01464b9c0b8947d07ae018414e803b11de01c2049c005190d0086010800b024e1b92010c6e50c7a190404140118d4609ec408801100422d2a032c0650c8218f436186e5010705440af81a1109a1d048a880de80cb54b404186e50d3a016c37286d521be5abc10f819d24fe01cca96807b0af6030c032408d80161b1c1234083a4fe002c86f96af00e654b404681330072009c0a8869d007e1b1c041807b800a01ea046c00521be5abc93f952d252a054401f807b80d2012c03b80d9000a0fdc589823b152d01de002877480a7014c02ac12f026a17cc053920680a749fc005939d039e1af437286d500a659540e3877d1d1a02cc0ce81f104ee0c14a1e4053a4fe002c9ce96c4809700145f780a5182100d605d8035016249fc02c800b00964384b578cf6809f001406f83df0f0e321a004c04f0b4e16cc2d685b90012130435d805310460542029c0090d7600a43ff80550d1a014a02ac005004607ea004c0050046002c56c800880a7430c03b4029800a0332011c02303e61304013402380461b3c35d86e28047013c2dc85ad0b66169c01186c10c8e208c05d4023809e16e418087771326014c03d84c1004601540a84023809e16e41808777132618641d991db00a6002c26082df004600a40f580de80f71b9c05d80bf0d1e0a343dc40538b7216b42d985a71045013e029807b009e00143ff808d0d2a4672027c07b009e024a03dc04f00f6001402984bd0c7e002c10f80e101361b94346810c8137001410f85ab0136039c3dc8009043e430c97789210705039e002809f245e0022070c0530c7e03843dc80050d1e087c35d800b059a039a070c7ff00a618fc00581110e260382088c21f022219ec1394111800a002c977821f01cf1b94004809b8ee61862029c005009e000c04d808d0c8e087c0058ad927221ee400485cf0d5a014c30c40e1800a0274878409b809e003a049c175001e039c8ce407b82a2002c03d8092809f130402786470c7202ec33286e0809f013c25f84c11622026c070876b01750386260804f097e026c00587ff01c2430c08840e18b5616c407081118dce07cc08840e183e61a34370911d01c21c4c20893370cbe53ca027c09b009e087c3238273009e044c08c86d30c1a191c3ff821f0d8a001413741198cf6130436e4113809e430c10f809b0982002c3738111800a04362c58008809f130402781bc81371304086809b011b142c04687b8821b001426084b9097e16ec34a87ff02d5041e0028826820b001439040018002122c0194101800a023c87840fd837e1014181813e81f302148ff85a519e503d6002800881bf00143cf405fa4fe0014a96808b010a00cc02f80df0416032c3c180050afa006c005822726b203e41658cb901ea136456d959718a503e6002801b001603e464340df81164d6401996af073a001400580df190e0014b5780fb02a62a5a07dc4f10275037e00282a880bf0014a96808b26b200cc02f96af073a1e0c002800b190e00142f98545240e16943bb86c92d5e4d6407696c702a62a52065c00516e1017e002808516e20014a968783000a006c045800b044e4d64019805f192603e4642405f8066117c045801b0372002c113808501ea215c02f84d912862b6c07c807302ee053406f810c80bf001400d952d00164d6401980cb189e482439b805e81f30314559843b1066541a076c5f305d6151490386c91a11033e00281628167099c0d38058810b03b406780b3011e00cc5988c2f137a147404789f9147a064c17c80850f7a203457780f1872e0f92076c0cf0f0e02ca067c005019e282461780e8819f00cc06789f901d300140b48c96819f001408b9297000a033c8cd952d1ffa03bc54b8c591e7a1e0a067c0050c49031e0028a968167023c21f40af800a0862055c153056d02160bd957c80f70014055800f0d821aac111800b00f605740ee820f010902ae00786c104461d7c4c983528127001411a4001831a056423e8229000101ee10e802d00f5))) (q (ReplayFast.packedGroup 6 0x41c07a801900c600b4b708005011a0bb492082690a761c3c33b819d033e009a01ec08700c500e601a805900ba03d497793330df6155c6f2814d267616340318087008d00d62b2810701ea018c05e808724f2032c43296e10cea001456992ef0aea1bec4b8805c805f01243c2899880471044324825280430244080401b839600e2008c00100e100360068084801f037c2b3800f0dae01c44568093250a4e44011821c801f553cb00400d881200440478bc1001e020c0064011978203a2007c011001d0036006806680231e1cabf80de801f021c045400d800e05844e940038bea01ea000c00100060034008801b00aa003a008d27f002200cc2bc8461022e0034001800100161a3c04c8487273a190c01781ac8023045c00680030002002c0088021012a06b2010c003000209fa008c46d022e5b14007400d816a00cc93f800d007e000c000800b0022156c2bd857d00d2003c06080210036437c03b808b0126031c03781b91685004600680110002000c00786d1016200d42728555016a00cc36a927f007e088c00585eb0b4a169c2de804b0036011401e90e105fe4b141d8810b08220082025c0010dce00340088003001e199436880c108d2155436a803f0446437c2c496af00960f7418383e30296053403b808b0572031a025c0610836052c0548184806b000c000800f006a17ac2f985a3265100d60008003001e003400886d5007a1b442f585f30dce168c27481e9028e02a401a402180d2007604580930056031a006c003000202ea001c01d0036008400680010102000c3718045090605c200ec021001a00742e580012a5a437cb578003027202dc3ca8171012e0182010c0012b5100360058dd7009a087c0258021032203fc00e85a32936169c8c7800c8043012c0058dd7003a168c27586d121be526c2d385a5043e0004a9680210dcd012e00e800b1bae01342d196e301ca02b427586d1009600742d1949b0b4e169410f80012a5a1b9cb3680218c760082025c01d0b4613ac368949b0b96087c000952d0dce18ec0ce868d01be095c0b8871b11de17d4025806d00a23104833401d803a00043734005800a0b3a04ec0050139007e002801e813700141014097800a0b22046c00501b1020e00281ba80f300142214071800a1e0a037c0051b1d01b600282f480cf00148784065800a3222031c00514310176002860080b300140374057800a3dba029c0050bf9014600291d2809300144b14047800a0842021c005041d0106002820a8077001462c4039800a2822013c005191d00960028bee803b002c00e8025093e009c00d825b031e0202013c01d004a12742db85b5001618ec10f952d21be233412d81391bae0086010819c804b4a8c274401d8c76087c000800b00221b442719207003a040c09880030906036c090401d802217ac2be920700161b54368863b0bba0014271821f041607842cd401180021b8a006c21f028a0c440964001800a007400086db001a00e40f4952d081a49fc00880252d5e15f40878d7525e200ec0b99252804b001400086db001a0074a96803903d2004493f82c900c100460028025003a000436d800d007207a4a96840d07c6002c93f86350606004496384e70d8e168c2da85b70bd6048c2ad857d007e001418180ef00d22c4c11380268023001400e80010db6003401c81e92a5a1034181802507c65b5c01980ef24fe150c2f585a50b4e16f400a818101be00fc008803d0ad62c4cb57839d004f075c423914703b21dd2012c68d00010076020801d004e009401d80010db6168c27384692936169c00596d724fe543401c8635030e05543638d17011a02dc02b81b6808300043468027004a169c2d2927f0c6a002c28f84010256050a013c00100161b6c01c800d035e009c01285a309ce154ca4d85a70b4a18d402196af0082106a021c0250b4e1694021966d007a050a021c00100161b6c01c800d035e009c01285a309ce154ca4d85a70b4a49fc31a816f0083050c351804101a6051a020c0110ba60f6a01dc0010db6168c2738469001a5b5c01c927f026600ec0d392c28077096c02c868d04b644f40f8402580021b6c00696d7007218d42f585430afa4b1c012806302664b0c33d825b00b2034c0f8402580021b6c2f5854309ce16dc2da92c7254a49fc31a8183028604fc68b808d227a01b401d80010c6a17ac2a192c7011a1b6c27385b50072437c02280fd004900ee00280010bd615f400586db2dae49fca868039021e03fc02b841b060600963ad825c801b17cc90385431d09000600682670002169c2d2800d04c6009437286d50d3a4b6c005927f2a1a190404682d9033a001493f952d001600840a2966d21be101418481490036018401d808100e207a494a80d4800300140068263004a1b9434e92db001649fca86952d0bd6150c0008607008e0234021840d00820c3ca604043808e481c012800d0016437c0f4801b05ae0202020c0050dca4a9406f85eb0a86481c131952d0eca010c08780210b6e070427480ff008207ac11940438eca54b400590df03d2078c00d80430101011e006800b25b649fca8686e50bd6150c13180010afa14fc90380250d3a00cc2ee82610092345c1db83b91b3604e40234049aa5a002c0a8804109d216d42db80438042486486f80d080031b5434e8000804b1b9436a869d0016) (q (ReplayFast.packedGroup 5 0x4e408a87db015d004e93f8ca90016024c5e080251e6a00ca003c01b000e0024047800d006e003c0058093018a000403880df011a01dc0dc8ab315b6136414b87c7106605340398ca903925adc2848561018e10e4037857d054e122401d845d13e5001e004808f001a00dc0058093000201c400d84f5018a125403280070b9632a40098033002a12cc3589390802b0024047800d006e003c0058093000201c427a808d106606d49fc802480270024047800d006e002c049800100e213d406280b9003a1f4415b40078012023c0068037001e002c049800100e2006c27a80c500ca037c04685ef23fe031c019856f00ea00ac6548007246620ac0da85e70049001e2b8807509ea12543348749000e20fc41b927b08b612ca007c0050012023c007805e8023002403b808f018e06e493f8ca920ea1d14159400f801e006c9ac80df0012023c014919b00165abc5e092630126031c0578077195241d45cf80c907c6215430c400f8012023c02f80110012023c01285790012023c8cd803b001e01dcac287d710821f4c41a80f3022e002c982868f00ca024c02080c501421a22007c009011e003c07c803a801f59b4004808f018e05ec1b1935901be02bc0428579022e00a49388093018a003c654850925fa1f048ba87bd0b1e10e445a845d1ffa004ca2887a71aad003e93180848013022c1628009001a2cc49ac800100164c1406f8071164600cc72980ed16590026577800901160034598820505d2006a006c5e5000900260028015001a00a4004808510aa004a004c00f001100365778a3d001e2c340bd808b002a00343ea8001011201c4add8076801b003c5868a3d15de022c00a935901be203c07882f90326002603b800d26b2002200ac05b0115003e002808b00b603e403b808b03a6010c020811700d6466c046400d83a601040218001001601c459184f1006649fc2bc809f29e61a3c94284650dca53749458260801328f404580df072e107c09b4007a3ce12049758198800b033c003800d01be019c00480cf010e032c00d8567000e015c002919b013a00ecb0396e1009e007c10e9390801b001c0804009800e001402b8009001a019c04780df0ace01dc01d81b923c25b848a38863001e00cc27e940b009e04240384009a3360012003c0050012001c728811f2bca1b4c39580070d9e062c1b6807e801357dc002c0cf01ea0014019802f0e69001601780f5003211b400284fd0a0613dc082801b017a009c24b95752936005c004802d0042037406b86570b0e1e5418380150b89005e00b80e28043002401684c914ae1b0401140058aca00d402c8039007a026c03c8021005e) (ReplayFast.packedGroup 3 0x240478003000a003c003808d000201c4012808f0016024c5db801b09ea031407b93f9107a210c41a87b32d6e10e4006803300de172c2f796d1018d00362e095c2800f0034003801a801b0024047802500ee06e4001873d000a17940078789115e1e840058093000201c40468adb09b214dc2ed803102fa05e403e40078012023c002800b0126000403880032d5e49fc0638ca902a603ec3e280328007001c004808f001a00dc007800100e249fc654808d01be5abc0638153002601dc005809301f600cc8ff85a70b4a48e4030801101920304012800300a60fdc0398275173e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38688 : (runProg 6 (evenMask 217) (s38688,get4 s38688 0) p38688).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [29] [40, 46] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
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
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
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
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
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
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  intro h16 h24 h62 h64 h78 h84 h87 h88 h92 h93 h104 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38688 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3548,Z7418,(R u1 Z3 1)⟩,⟨Z813,Z4860,Z813,Z813⟩,⟨Z1605,(R (R (R Z5570 u62 62) u87 87) u126 126),Z1605,Z1605⟩,⟨(R u49 Z2505 49),(R Z6732 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z167 u20 20),Z3814,(R Z7688 u92 92),(R Z167 u20 20)⟩,⟨(R u24 Z1097 24),(R (R Z4989 u62 62) u126 126),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z1859,Z5761,Z1859,Z1859⟩,⟨(R u84 Z2664 84),(R Z6923 u16 16),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z331,(R (R (R Z4182 u62 62) u78 78) u126 126),Z331,Z331⟩,⟨(R Z1279 u29 29),(R (R (R Z5125 u62 62) u78 78) u126 126),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2064,Z6036,Z2064,Z2064⟩,⟨(R Z2968 u62 62),(R (R Z7058 u16 16) u92 92),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4668 u62 62) u126 126),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1411 u92 92),Z5295,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2277 107),Z6342,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u64 Z3270 64),Z7260,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3633,(R Z7450 u92 92),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4892 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u64 (R u24 Z1643 24) 64),Z5608,(R u64 (R u24 Z1643 24) 64),(R u64 (R u24 Z1643 24) 64)⟩,⟨(R u49 Z2523 49),Z6797,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3866,Z7727,(R u84 Z187 84)⟩,⟨Z1114,(R (R Z5034 u62 62) u126 126),Z1114,Z1114⟩,⟨Z1939,Z5797,Z1939,Z1939⟩,⟨(R u113 Z2713 113),Z6943,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z360,(R (R Z4364 u62 62) u126 126),Z360,Z360⟩,⟨Z1313,(R Z5169 u78 78),Z1313,Z1313⟩,⟨Z2197,Z6096,Z2197,Z2197⟩,⟨(R Z2998 u126 126),(R Z7128 u92 92),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R Z591 u16 16),Z4742,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1494 93),(R (R Z5441 u62 62) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2314 109),Z6418,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3353,(R (R Z7301 u16 16) u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3684,Z7499,(R u1 Z45 1)⟩,⟨Z936,(R Z4923 u87 87),Z936,Z936⟩,⟨Z1756,Z5644,Z1756,Z1756⟩,⟨(R u113 Z2555 113),Z6851,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z247,(R (R Z4042 u62 62) u126 126),(R Z7770 u104 104),Z247⟩,⟨(R Z1147 u88 88),(R Z5064 u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1988,(R (R Z5841 u62 62) u126 126),Z1988,Z1988⟩,⟨(R u120 Z2772 120),Z6987,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4464 u62 62) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1333,(R (R Z5220 u62 62) u126 126),Z1333,Z1333⟩,⟨(R u107 Z2227 107),Z6182,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u64 Z3063 64),(R Z7186 u16 16),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4769,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1514 93),Z5489,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 Z2331 45),Z6526,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3434,(R Z7329 u16 16),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,Z7586,(R u1 Z101 1)⟩,⟨(R (R u84 Z1038 84) u88 88),Z4963,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u107 Z1815 107),(R (R Z5685 u62 62) u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2614 113),(R Z6901 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z292,(R (R Z4114 u62 62) u126 126),Z292,Z292⟩,⟨Z1166,(R (R Z5102 u78 78) u87 87),Z1166,Z1166⟩,⟨Z2035,Z5960,Z2035,Z2035⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),Z7007,(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z495,Z4580,Z495,Z495⟩,⟨(R Z1359 u92 92),(R (R Z5256 u62 62) u126 126),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2245 43),(R Z6280 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u109 Z3145 109),Z7223,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z752,(R Z4813 u87 87),Z752,Z752⟩,⟨(R (R Z1571 u78 78) u126 126),(R Z5527 u87 87),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6620,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3491,(R Z7367 u16 16),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3569,Z7435,(R u1 Z9 1)⟩,⟨Z823,(R (R Z4866 u62 62) u126 126),Z823,Z823⟩,⟨(R u93 Z1614 93),(R Z5578 u87 87),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2509 113),(R Z6748 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3823,Z7698,(R u84 Z175 84)⟩,⟨Z1101,Z4999,Z1101,Z1101⟩,⟨(R Z1885 u104 104),Z5768,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u84 Z2669 84),(R Z6927 u16 16),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z344,Z4214,Z344,Z344⟩,⟨(R u93 Z1287 93),(R Z5132 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6048,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2975,(R Z7065 u16 16),Z2975,Z2975⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4701 u62 62) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1417,Z5306,Z1417,Z1417⟩,⟨(R u45 Z2299 45),Z6360,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 (R (R Z3290 u56 56) u62 62) 64),(R Z7272 u104 104),(R u64 (R (R Z3290 u56 56) u62 62) 64),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R Z7455 u104 104),(R u65 Z32 65)⟩,⟨(R Z904 u20 20),(R (R Z4903 u62 62) u126 126),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R (R Z1674 u92 92) u128 128),Z5612,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u49 Z2527 49),(R Z6812 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3881,(R (R Z7735 u92 92) u104 104),(R u1 Z200 1)⟩,⟨Z1128,Z5044,Z1128,Z1128⟩,⟨Z1956,(R (R Z5805 u62 62) u126 126),Z1956,Z1956⟩,⟨(R u113 Z2720 113),Z6960,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4384 u87 87),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1317,(R (R (R Z5176 u62 62) u78 78) u126 126),Z1317,Z1317⟩,⟨Z2202,Z6118,Z2202,Z2202⟩,⟨(R u107 Z3028 107),(R Z7139 u104 104),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z609,(R Z4751 u78 78),Z609,Z609⟩,⟨(R u93 Z1498 93),(R (R Z5452 u62 62) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2319 109),Z6430,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3375,(R Z7307 u16 16),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,(R Z7533 u104 104),(R u65 Z65 65)⟩,⟨(R Z959 u20 20),Z4928,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1771,Z5651,Z1771,Z1771⟩,⟨Z2574,(R Z6857 u104 104),Z2574,Z2574⟩⟩,⟨⟨Z267,Z4054,Z7777,Z267⟩,⟨(R u24 Z1152 24),(R Z5068 u78 78),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R Z1992 u104 104),Z5854,(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2787,(R Z6994 u92 92),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z440 65),Z4492,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,(R Z5230 u87 87),Z1341,Z1341⟩,⟨(R u107 Z2232 107),Z6216,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u64 Z3070 64),Z7193,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4781,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1518 93),Z5496,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 Z2338 45),(R Z6540 u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3452,(R Z7351 u16 16),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3761,Z7597,(R u65 Z126 65)⟩,⟨Z1042,(R Z4967 u87 87),Z1042,Z1042⟩,⟨(R u107 Z1828 107),Z5697,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2628,(R Z6907 u92 92),Z2628,Z2628⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4136 u78 78) u87 87),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u24 Z1209 24),(R (R Z5108 u78 78) u87 87),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R Z2044 u104 104),Z5976,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2893,(R Z7016 u104 104),Z2893,Z2893⟩⟩,⟨⟨Z505,Z4588,Z505,Z505⟩,⟨Z1365,Z5270,Z1365,Z1365⟩,⟨(R u43 Z2249 43),Z6300,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3211,Z7241,Z3211,Z3211⟩⟩,⟨⟨Z758,(R Z4821 u87 87),Z758,Z758⟩,⟨Z1579,(R Z5544 u87 87),Z1579,Z1579⟩,⟨Z2474,Z6680,Z2474,Z2474⟩,⟨Z3498,(R Z7374 u16 16),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3581,Z7439,(R u65 Z20 65)⟩,⟨(R Z827 u78 78),(R (R Z4874 u62 62) u126 126),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u24 Z1627 24),(R (R (R Z5586 u62 62) u87 87) u126 126),(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u113 Z2513 113),(R Z6766 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3843,(R Z7712 u104 104),(R u84 Z179 84)⟩,⟨Z1105,Z5014,Z1105,Z1105⟩,⟨(R Z1889 u104 104),Z5774,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u84 Z2674 84),Z6933,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R Z350 u87 87),Z4232,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u93 Z1299 93),(R Z5151 u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6066,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2987,Z7086,Z2987,Z2987⟩⟩,⟨⟨(R u107 Z558 107),Z4708,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1425,(R Z5419 u87 87),Z1425,Z1425⟩,⟨(R u45 Z2306 45),Z6384,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3322,(R Z7281 u104 104),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3656,Z7459,(R u1 Z37 1)⟩,⟨(R u84 Z920 84),(R Z4909 u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5620,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2531 49),Z6834,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3976,(R (R Z7742 u92 92) u104 104),(R u65 Z226 65)⟩,⟨Z1138,(R (R Z5049 u62 62) u126 126),Z1138,Z1138⟩,⟨Z1965,(R (R Z5816 u62 62) u126 126),Z1965,Z1965⟩,⟨Z2734,Z6964,Z2734,Z2734⟩⟩,⟨⟨Z381,(R (R (R Z4414 u62 62) u87 87) u126 126),Z381,Z381⟩,⟨Z1321,(R (R (R Z5185 u62 62) u78 78) u126 126),Z1321,Z1321⟩,⟨Z2206,Z6134,Z2206,Z2206⟩,⟨(R u107 Z3037 107),Z7150,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4756 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u93 Z1503 93),Z5476,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2323 109),Z6438,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3392,(R Z7321 u16 16),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3715,Z7537,(R u65 Z69 65)⟩,⟨Z982,(R (R Z4935 u62 62) u126 126),Z982,Z982⟩,⟨Z1777,Z5665,Z1777,Z1777⟩,⟨(R u49 Z2588 49),(R Z6870 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z271,Z4074,(R Z7783 u104 104),Z271⟩,⟨(R u24 Z1156 24),(R Z5089 u78 78),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1996,(R (R Z5862 u62 62) u126 126),Z1996,Z1996⟩,⟨(R u120 Z2816 120),(R Z6998 u92 92),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z471,(R (R Z4508 u62 62) u126 126),Z471,Z471⟩,⟨Z1351,Z5235,Z1351,Z1351⟩,⟨(R u107 Z2237 107),(R Z6236 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3099 u128 128),Z7200,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z697 u16 16),Z4801,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1533,(R (R Z5506 u62 62) u126 126),Z1533,Z1533⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z6560 u92 92),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3460,(R (R (R Z7356 u16 16) u92 92) u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z139,Z3793,Z7601,Z139⟩,⟨(R Z1067 u29 29),Z4979,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1841,Z5706,Z1841,Z1841⟩,⟨(R Z2652 u20 20),Z6912,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z307,(R Z4152 u78 78),Z307,Z307⟩,⟨(R (R u24 (R Z1224 u20 20) 24) u56 56),(R (R Z5114 u78 78) u87 87),(R (R u24 (R Z1224 u20 20) 24) u56 56),(R (R u24 (R Z1224 u20 20) 24) u56 56)⟩,⟨Z2050,Z5996,Z2050,Z2050⟩,⟨(R u113 Z2924 113),Z7029,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z509,Z4604,Z509,Z509⟩,⟨Z1385,(R (R Z5275 u62 62) u126 126),Z1385,Z1385⟩,⟨(R u107 Z2269 107),Z6314,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3237,(R Z7248 u92 92),Z3237,Z3237⟩⟩,⟨⟨Z774,Z4828,Z774,Z774⟩,⟨Z1589,(R Z5552 u87 87),Z1589,Z1589⟩,⟨(R (R Z2485 u104 104) u128 128),Z6714,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨Z3505,Z7400,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3602,(R Z7444 u92 92),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4882,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u64 (R u24 Z1634 24) 64),Z5593,(R u64 (R u24 Z1634 24) 64),(R u64 (R u24 Z1634 24) 64)⟩,⟨(R u113 Z2518 113),Z6780,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3849,(R Z7721 u104 104),(R u84 Z183 84)⟩,⟨(R u24 Z1109 24),Z5024,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u109 Z1924 109),(R (R Z5786 u62 62) u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2693 49),Z6938,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z354,Z4332,Z354,Z354⟩,⟨Z1309,(R Z5162 u78 78),Z1309,Z1309⟩,⟨Z2177,Z6086,Z2177,Z2177⟩,⟨(R Z2994 u126 126),Z7119,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4730 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1434 u20 20),(R (R (R Z5429 u62 62) u87 87) u126 126),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u45 Z2310 45),(R Z6410 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3328,(R Z7296 u16 16),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3675,Z7481,(R u1 Z41 1)⟩,⟨(R u84 Z924 84),(R Z4914 u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1731,(R (R Z5636 u62 62) u126 126),Z1731,Z1731⟩,⟨(R u113 Z2551 113),(R Z6839 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4012,(R (R Z7754 u92 92) u104 104),(R u65 Z233 65)⟩,⟨(R Z1142 u88 88),(R (R Z5056 u62 62) u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1976,(R (R Z5826 u62 62) u126 126),Z1976,Z1976⟩,⟨(R (R Z2760 u56 56) u62 62),Z6968,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4440,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1325,(R Z5208 u87 87),Z1325,Z1325⟩,⟨(R u43 Z2223 43),Z6152,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3045 107),(R (R Z7178 u16 16) u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4763 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u93 Z1507 93),Z5485,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2327 109),(R Z6496 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3418,(R Z7325 u16 16),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z88,Z3724,Z7579,Z88⟩,⟨(R u84 Z1025 84),Z4958,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1781,(R (R Z5670 u62 62) u126 126),Z1781,Z1781⟩,⟨(R u113 Z2604 113),(R Z6891 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z283,Z4088,(R Z7797 u104 104),Z283⟩,⟨Z1160,(R Z5096 u78 78),Z1160,Z1160⟩,⟨Z2018,(R (R Z5872 u62 62) u126 126),Z2018,Z2018⟩,⟨(R Z2839 u87 87),(R Z7003 u104 104),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z483,Z4566,Z483,Z483⟩,⟨(R Z1355 u92 92),(R (R Z5245 u62 62) u126 126),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2241 107),(R Z6252 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7217 u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4808,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1546 93),(R Z5515 u87 87),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6580 u104 104),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3465,(R Z7362 u16 16),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z163,Z3800,Z7610,Z163⟩,⟨(R u93 Z1088 93),Z4984,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1852,Z5755,Z1852,Z1852⟩,⟨(R u120 Z2660 120),(R Z6917 u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z320,(R Z4168 u78 78),Z320,Z320⟩,⟨Z1254,(R Z5119 u78 78),Z1254,Z1254⟩,⟨Z2056,Z6016,Z2056,Z2056⟩,⟨Z2942,Z7049,Z2942,Z2942⟩⟩,⟨⟨(R u43 Z519 43),Z4624,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1407 u92 92),Z5287,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2273 107),Z6332,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3260 u128 128),(R Z7252 u92 92),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z809,Z4846,Z809,Z809⟩,⟨(R u93 Z1599 93),(R Z5563 u87 87),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u49 Z2492 49),(R Z6721 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3521,(R Z7413 u92 92),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3551,Z7419,(R u1 Z4 1)⟩,⟨Z820,Z4861,Z820,Z820⟩,⟨Z1608,(R Z5571 u87 87),Z1608,Z1608⟩,⟨(R u113 Z2506 113),Z6735,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z172,Z3817,(R (R Z7691 u92 92) u104 104),Z172⟩,⟨(R u24 Z1098 24),Z4990,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1862,Z5763,Z1862,Z1862⟩,⟨(R u120 Z2665 120),(R Z6924 u16 16),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z333,(R (R (R Z4184 u62 62) u78 78) u126 126),Z333,Z333⟩,⟨(R u93 Z1281 93),(R Z5126 u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2067,(R Z6040 u16 16),Z2067,Z2067⟩,⟨Z2970,(R Z7059 u16 16),Z2970,Z2970⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4686 u62 62) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1412,(R (R Z5296 u62 62) u126 126),Z1412,Z1412⟩,⟨(R u107 Z2278 107),Z6344,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u64 Z3271 64),Z7261,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3635,(R Z7451 u92 92),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4896 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1654,Z5609,Z1654,Z1654⟩,⟨(R u49 Z2524 49),(R Z6800 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z189,Z3868,Z7728,Z189⟩,⟨Z1115,Z5039,Z1115,Z1115⟩,⟨Z1943,Z5799,Z1943,Z1943⟩,⟨(R u113 Z2714 113),Z6944,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u24 Z363 24),Z4366,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1314,(R (R (R Z5170 u62 62) u78 78) u126 126),Z1314,Z1314⟩,⟨Z2199,(R Z6108 u16 16),Z2199,Z2199⟩,⟨(R u43 Z3005 43),(R Z7129 u92 92),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z592,Z4743,Z592,Z592⟩,⟨(R u93 Z1495 93),Z5445,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2315 109),Z6422,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3357,(R Z7302 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3688,(R Z7522 u92 92),(R u65 Z62 65)⟩,⟨Z954,Z4924,Z954,Z954⟩,⟨Z1768,(R (R Z5645 u62 62) u126 126),Z1768,Z1768⟩,⟨(R u113 Z2556 113),Z6852,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z261,(R (R Z4044 u62 62) u126 126),Z7773,Z261⟩,⟨(R u24 Z1149 24),(R Z5065 u78 78),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1989,(R (R Z5845 u62 62) u126 126),Z1989,Z1989⟩,⟨(R u120 Z2773 120),Z6988,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u1 Z423 1),Z4468,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1338,Z5221,Z1338,Z1338⟩,⟨(R u107 Z2228 107),Z6184,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u64 Z3064 64),Z7189,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4770 u87 87),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1515 93),Z5491,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u45 Z2333 45),Z6528,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3436,(R Z7330 u16 16),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3758,(R Z7588 u92 92),(R u65 Z115 65)⟩,⟨(R (R u84 Z1039 84) u92 92),(R (R Z4964 u62 62) u126 126),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨(R u107 Z1818 107),Z5690,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2616 113),Z6902,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4116 u62 62) u126 126),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1167,(R (R Z5105 u78 78) u87 87),Z1167,Z1167⟩,⟨Z2038,Z5964,Z2038,Z2038⟩,⟨(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),Z7009,(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z499,(R (R Z4582 u62 62) u126 126),Z499,Z499⟩,⟨Z1360,Z5257,Z1360,Z1360⟩,⟨(R u43 Z2246 43),(R Z6284 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7225,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z753,(R Z4814 u87 87),Z753,Z753⟩,⟨Z1572,(R (R (R Z5530 u62 62) u87 87) u126 126),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6640,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3493,(R Z7368 u16 16),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3570,Z7436,(R u1 Z14 1)⟩,⟨(R Z824 u78 78),Z4867,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1617,(R (R (R Z5579 u62 62) u87 87) u126 126),Z1617,Z1617⟩,⟨(R u113 Z2510 113),Z6751,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z176,Z3825,Z7700,Z176⟩,⟨Z1102,(R (R Z5000 u62 62) u126 126),Z1102,Z1102⟩,⟨(R Z1886 u104 104),Z5769,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u120 Z2671 120),(R Z6928 u16 16),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R Z347 u87 87),Z4216,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1290,(R Z5133 u78 78),Z1290,Z1290⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6050,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2976,Z7071,Z2976,Z2976⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4702 u62 62) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1419,(R (R Z5310 u62 62) u126 126),Z1419,Z1419⟩,⟨(R u45 Z2300 45),Z6366,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3317,Z7273,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3652,Z7456,(R u65 Z34 65)⟩,⟨(R Z905 u20 20),(R Z4906 u78 78),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R Z1675 u88 88) u128 128),Z5614,(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u49 Z2528 49),Z6814,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3884,(R Z7736 u92 92),(R u1 Z206 1)⟩,⟨Z1129,(R (R Z5045 u62 62) u126 126),Z1129,Z1129⟩,⟨Z1959,(R (R Z5809 u62 62) u126 126),Z1959,Z1959⟩,⟨(R u113 Z2725 113),(R Z6961 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4388 u87 87),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1318,(R Z5180 u78 78),Z1318,Z1318⟩,⟨Z2203,Z6120,Z2203,Z2203⟩,⟨(R u107 Z3031 107),Z7140,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4753 u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u93 Z1499 93),Z5453,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2320 109),Z6432,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3378,(R (R Z7310 u16 16) u92 92),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,Z7534,(R u65 Z66 65)⟩,⟨(R Z960 u20 20),Z4929,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1772,(R (R Z5652 u62 62) u126 126),Z1772,Z1772⟩,⟨Z2575,Z6858,Z2575,Z2575⟩⟩,⟨⟨Z268,Z4056,Z7778,Z268⟩,⟨(R u24 Z1153 24),(R Z5070 u78 78),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R Z1993 u104 104),(R (R Z5855 u62 62) u126 126),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2807,(R (R Z6995 u92 92) u104 104),Z2807,Z2807⟩⟩,⟨⟨Z455,Z4494,Z455,Z455⟩,⟨Z1342,(R Z5232 u87 87),Z1342,Z1342⟩,⟨(R u107 Z2233 107),Z6220,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u64 Z3071 64),Z7195,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4782 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1519,(R (R Z5497 u62 62) u126 126),Z1519,Z1519⟩,⟨(R u109 Z2356 109),(R (R Z6548 u92 92) u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3454,(R (R Z7353 u16 16) u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,Z7598,(R u65 Z127 65)⟩,⟨(R Z1063 u29 29),(R Z4969 u87 87),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨Z1833,(R (R Z5700 u62 62) u126 126),Z1833,Z1833⟩,⟨(R Z2649 u56 56),Z6908,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4139 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u24 Z1215 24),(R (R Z5109 u78 78) u87 87),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R Z2046 u104 104),Z5978,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R u49 Z2902 49),Z7018,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z506 u78 78),Z4592,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1368,Z5271,Z1368,Z1368⟩,⟨(R u43 Z2250 43),Z6306,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u64 Z3213 64),(R Z7242 u104 104),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨Z764,(R Z4823 u87 87),Z764,Z764⟩,⟨Z1580,(R Z5546 u87 87),Z1580,Z1580⟩,⟨(R (R Z2482 u104 104) u128 128),Z6684,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3500,(R (R Z7377 u16 16) u104 104),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3585,Z7440,(R u65 Z21 65)⟩,⟨Z828,Z4878,Z828,Z828⟩,⟨(R u64 Z1629 64),Z5588,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2515 113),(R (R Z6769 u16 16) u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z180,Z3845,Z7713,Z180⟩,⟨(R u24 Z1106 24),Z5015,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1890,Z5776,Z1890,Z1890⟩,⟨Z2681,Z6935,Z2681,Z2681⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4246 u62 62) u126 126),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1304,(R (R (R Z5155 u62 62) u78 78) u126 126),Z1304,Z1304⟩,⟨Z2155,Z6068,Z2155,Z2155⟩,⟨Z2988,Z7098,Z2988,Z2988⟩⟩,⟨⟨Z559,(R (R Z4722 u62 62) u126 126),Z559,Z559⟩,⟨Z1426,(R Z5421 u87 87),Z1426,Z1426⟩,⟨(R u45 Z2307 45),Z6388,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3324,Z7283,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3671,Z7464,(R u1 Z38 1)⟩,⟨(R u84 Z921 84),(R Z4911 u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5623 u62 62) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2532 49),Z6835,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3980 u78 78),(R Z7746 u92 92),(R u65 Z227 65)⟩,⟨Z1139,Z5050,Z1139,Z1139⟩,⟨Z1967,Z5818,Z1967,Z1967⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z6965 u104 104),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z384,(R (R (R Z4416 u62 62) u87 87) u126 126),Z384,Z384⟩,⟨Z1322,(R Z5186 u78 78),Z1322,Z1322⟩,⟨(R u43 Z2212 43),Z6136,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3041 107),(R Z7173 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z616 u92 92),(R Z4758 u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u93 Z1504 93),Z5478,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u109 Z2324 109),Z6440,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3399,(R (R Z7322 u16 16) u92 92),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,(R Z7554 u104 104),(R u65 Z70 65)⟩,⟨(R Z988 u87 87),Z4936,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1778,Z5666,Z1778,Z1778⟩,⟨(R u49 Z2591 49),(R Z6871 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z273,Z4076,(R Z7784 u104 104),Z273⟩,⟨(R u24 Z1157 24),(R Z5090 u78 78),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z2003,(R (R Z5866 u62 62) u126 126),Z2003,Z2003⟩,⟨(R u120 Z2818 120),(R Z6999 u92 92),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z472,Z4512,Z472,Z472⟩,⟨Z1352,Z5237,Z1352,Z1352⟩,⟨(R u107 Z2238 107),(R Z6240 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7205 u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z724,Z4803,Z724,Z724⟩,⟨Z1536,(R (R Z5508 u62 62) u126 126),Z1536,Z1536⟩,⟨Z2382,(R Z6564 u92 92),Z2382,Z2382⟩,⟨Z3462,(R (R Z7357 u16 16) u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z141,Z3794,Z7602,Z141⟩,⟨(R Z1068 u29 29),Z4981,(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1844,(R (R Z5707 u62 62) u126 126),Z1844,Z1844⟩,⟨(R (R Z2653 u20 20) u56 56),Z6913,(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨Z308,(R Z4156 u78 78),Z308,Z308⟩,⟨(R (R u24 Z1225 24) u56 56),(R Z5115 u78 78),(R (R u24 Z1225 24) u56 56),(R (R u24 Z1225 24) u56 56)⟩,⟨Z2051,(R Z6006 u104 104),Z2051,Z2051⟩,⟨(R u113 Z2928 113),Z7032,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4616 u62 62) u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1397,Z5276,Z1397,Z1397⟩,⟨(R u107 Z2270 107),Z6316,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3252,(R Z7249 u92 92),Z3252,Z3252⟩⟩,⟨⟨Z775,Z4835,Z775,Z775⟩,⟨Z1590,(R (R (R Z5557 u62 62) u87 87) u126 126),Z1590,Z1590⟩,⟨(R (R Z2486 u104 104) u128 128),(R Z6715 u16 16),(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,⟨Z3506,Z7402,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R (R Z7447 u92 92) u104 104),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4884,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u24 Z1636 24),Z5595,(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R u113 Z2519 113),Z6782,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3854,Z7723,(R u84 Z184 84)⟩,⟨(R u24 Z1110 24),Z5026,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u109 Z1925 109),Z5787,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2694 49),Z6939,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u24 Z356 24),Z4350,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1310,(R (R (R Z5163 u62 62) u78 78) u126 126),Z1310,Z1310⟩,⟨Z2178,Z6088,Z2178,Z2178⟩,⟨(R Z2995 u126 126),Z7123,(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4732 u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1435 u20 20),(R Z5430 u87 87),(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R u45 Z2311 45),(R Z6412 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3339,(R (R Z7297 u16 16) u92 92),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3680,Z7484,(R u1 Z42 1)⟩,⟨Z926,(R Z4915 u78 78),Z926,Z926⟩,⟨Z1742,Z5640,Z1742,Z1742⟩,⟨(R u113 Z2552 113),(R (R Z6842 u92 92) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4016,(R Z7761 u92 92),(R u65 Z237 65)⟩,⟨(R Z1143 u88 88),(R (R Z5059 u78 78) u87 87),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1979,(R (R Z5830 u62 62) u126 126),Z1979,Z1979⟩,⟨(R u120 Z2763 120),Z6969,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4450,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1326,Z5210,Z1326,Z1326⟩,⟨(R u43 Z2224 43),Z6156,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3047,(R Z7179 u16 16),Z3047,Z3047⟩⟩,⟨⟨(R u109 Z657 109),(R Z4765 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1509 93),(R (R Z5486 u62 62) u126 126),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2328 109),Z6500,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3420,(R (R Z7326 u16 16) u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3733,Z7581,(R u1 Z89 1)⟩,⟨(R u84 Z1031 84),Z4959,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1782,Z5677,Z1782,Z1782⟩,⟨(R u113 Z2605 113),Z6892,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z285,Z4092,Z7798,Z285⟩,⟨Z1161,(R Z5099 u78 78),Z1161,Z1161⟩,⟨Z2020,Z5918,Z2020,Z2020⟩,⟨(R u120 Z2867 120),Z7004,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z484,Z4568,Z484,Z484⟩,⟨(R Z1356 u92 92),Z5246,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2242,(R (R Z6256 u16 16) u92 92),Z2242,Z2242⟩,⟨(R (R Z3104 u92 92) u128 128),Z7218,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z749 u16 16),Z4810,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u93 Z1547 93),(R Z5518 u87 87),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6586,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3467,(R Z7363 u16 16),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3810,Z7623,(R Z164 u20 20)⟩,⟨(R Z1091 u87 87),Z4985,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1853,Z5756,Z1853,Z1853⟩,⟨(R u120 (R u84 Z2661 84) 120),(R Z6919 u16 16),(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩⟩,⟨⟨Z323,(R Z4170 u78 78),Z323,Z323⟩,⟨(R Z1275 u29 29),(R Z5120 u78 78),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2058,Z6020,Z2058,Z2058⟩,⟨Z2946,Z7051,Z2946,Z2946⟩⟩,⟨⟨(R u43 Z522 43),Z4628,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1408 u92 92),Z5289,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2274 107),Z6334,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3261 u128 128),(R Z7253 u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z810,(R (R Z4847 u62 62) u126 126),Z810,Z810⟩,⟨(R u93 Z1601 93),(R (R (R Z5564 u62 62) u87 87) u126 126),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u49 Z2495 49),Z6722,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3545,Z7414,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3553,Z7421,(R u1 Z5 1)⟩,⟨Z821,Z4863,Z821,Z821⟩,⟨(R u93 Z1610 93),(R Z5574 u87 87),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2507 113),Z6739,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3818,(R Z7693 u92 92),(R u84 Z173 84)⟩,⟨(R u24 Z1099 24),Z4992,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1879,Z5765,Z1879,Z1879⟩,⟨(R u120 Z2666 120),(R Z6925 u16 16),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z335,(R Z4188 u78 78),Z335,Z335⟩,⟨Z1284,(R Z5128 u78 78),Z1284,Z1284⟩,⟨(R Z2072 u56 56),Z6042,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R Z2971 u62 62),(R Z7060 u16 16),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4688 u62 62) u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1414,(R (R Z5301 u62 62) u126 126),Z1414,Z1414⟩,⟨Z2294,Z6350,Z2294,Z2294⟩,⟨(R u64 Z3274 64),Z7263,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3637,Z7453,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4897,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1672 u88 88) u92 92),Z5610,(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R u49 Z2525 49),Z6807,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z194,Z3875,(R Z7733 u92 92),Z194⟩,⟨Z1126,(R (R Z5040 u62 62) u126 126),Z1126,Z1126⟩,⟨Z1950,(R (R Z5800 u62 62) u126 126),Z1950,Z1950⟩,⟨(R u113 Z2718 113),Z6946,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4372 u87 87),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1315,(R Z5172 u78 78),Z1315,Z1315⟩,⟨Z2200,Z6112,Z2200,Z2200⟩,⟨(R u43 Z3009 43),(R (R Z7131 u92 92) u104 104),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z596,Z4748,Z596,Z596⟩,⟨(R u93 Z1496 93),Z5447,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2316 109),Z6424,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3359,(R Z7303 u16 16),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3690,Z7531,(R u65 Z63 65)⟩,⟨(R Z957 u20 20),Z4925,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1769,Z5646,Z1769,Z1769⟩,⟨(R u113 Z2557 113),Z6853,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z262,Z4048,Z7774,Z262⟩,⟨(R u24 Z1150 24),(R Z5066 u78 78),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨(R Z1990 u104 104),(R (R Z5850 u62 62) u126 126),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R u120 Z2776 120),Z6990,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4480,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1339,(R Z5223 u87 87),Z1339,Z1339⟩,⟨(R u107 Z2229 107),Z6208,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u64 Z3065 64),Z7191,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z688,Z4772,Z688,Z688⟩,⟨(R u93 Z1516 93),(R (R Z5492 u62 62) u126 126),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 Z2334 45),(R Z6534 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3439,(R (R Z7343 u16 16) u92 92),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3759,(R Z7593 u92 92),(R u65 Z117 65)⟩,⟨(R (R (R u84 Z1040 84) u88 88) u92 92),Z4965,(R (R (R u84 Z1040 84) u88 88) u92 92),(R (R (R u84 Z1040 84) u88 88) u92 92)⟩,⟨(R u107 Z1819 107),(R (R Z5691 u62 62) u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2617 113),Z6904,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4120,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u24 Z1203 24),(R (R Z5106 u78 78) u87 87),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2041,(R Z5968 u16 16),Z2041,Z2041⟩,⟨(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R Z7010 u104 104),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z500,(R (R Z4584 u62 62) u126 126),Z500,Z500⟩,⟨Z1361,Z5268,Z1361,Z1361⟩,⟨(R u43 Z2247 43),Z6296,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7238 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z755,(R Z4816 u87 87),Z755,Z755⟩,⟨Z1577,(R Z5542 u87 87),Z1577,Z1577⟩,⟨Z2435,Z6648,Z2435,Z2435⟩,⟨Z3495,(R (R Z7371 u16 16) u104 104),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3572,Z7437,(R u1 Z18 1)⟩,⟨(R Z825 u78 78),Z4868,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R Z1623 u87 87),(R Z5580 u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2511 113),(R Z6758 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3830,Z7701,(R u84 Z177 84)⟩,⟨Z1103,Z5012,Z1103,Z1103⟩,⟨Z1887,Z5771,Z1887,Z1887⟩,⟨(R u120 (R u84 Z2672 84) 120),(R Z6929 u16 16),(R u120 (R u84 Z2672 84) 120),(R u120 (R u84 Z2672 84) 120)⟩⟩,⟨⟨Z348,Z4220,Z348,Z348⟩,⟨(R u93 Z1292 93),(R (R (R Z5136 u62 62) u78 78) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6052,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2982,Z7073,Z2982,Z2982⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4703 u62 62) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1420,(R (R Z5312 u62 62) u126 126),Z1420,Z1420⟩,⟨(R u45 Z2301 45),Z6368,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3318,Z7274,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z35,Z3653,Z7457,Z35⟩,⟨(R Z906 u20 20),(R (R Z4907 u78 78) u87 87),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R Z5615 u62 62) u126 126),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2529 49),Z6832,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3885,(R Z7737 u92 92),(R u65 Z221 65)⟩,⟨Z1130,Z5046,Z1130,Z1130⟩,⟨Z1962,(R (R Z5814 u62 62) u126 126),Z1962,Z1962⟩,⟨(R u113 Z2726 113),Z6962,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4392 u87 87),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1319,(R (R (R Z5181 u62 62) u78 78) u126 126),Z1319,Z1319⟩,⟨Z2204,Z6128,Z2204,Z2204⟩,⟨(R u107 Z3033 107),Z7142,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z613,(R (R Z4754 u78 78) u87 87),Z613,Z613⟩,⟨(R u93 Z1500 93),(R (R Z5471 u62 62) u126 126),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 Z2321 109),Z6434,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3382,(R Z7311 u16 16),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3712,Z7535,(R u65 Z67 65)⟩,⟨(R u84 Z970 84),Z4930,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1774,Z5663,Z1774,Z1774⟩,⟨(R u49 Z2576 49),(R Z6863 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z269,Z4062,Z7779,Z269⟩,⟨(R u24 Z1154 24),(R (R (R Z5071 u62 62) u78 78) u126 126),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1994,Z5856,Z1994,Z1994⟩,⟨(R Z2809 u56 56),(R Z6996 u92 92),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z459,Z4496,Z459,Z459⟩,⟨Z1343,(R (R (R Z5233 u62 62) u87 87) u126 126),Z1343,Z1343⟩,⟨(R u107 Z2234 107),Z6226,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3076,(R Z7196 u104 104),Z3076,Z3076⟩⟩,⟨⟨(R Z695 u16 16),Z4783,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1530,Z5498,Z1530,Z1530⟩,⟨(R u109 Z2357 109),(R Z6554 u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3455,(R (R Z7354 u16 16) u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,(R Z7599 u104 104),(R u65 Z128 65)⟩,⟨(R Z1064 u29 29),(R Z4973 u87 87),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨Z1837,Z5701,Z1837,Z1837⟩,⟨(R (R Z2650 u20 20) u56 56),Z6909,(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4142 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u24 (R Z1222 u20 20) 24),(R (R Z5112 u78 78) u87 87),(R u24 (R Z1222 u20 20) 24),(R u24 (R Z1222 u20 20) 24)⟩,⟨(R Z2047 u104 104),Z5980,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R u49 Z2911 49),Z7019,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R Z507 u78 78),Z4596,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1383,Z5272,Z1383,Z1383⟩,⟨(R u43 Z2251 43),Z6308,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u64 Z3218 64),Z7244,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z772,(R (R (R Z4824 u62 62) u87 87) u126 126),Z772,Z772⟩,⟨Z1581,(R Z5548 u87 87),Z1581,Z1581⟩,⟨(R Z2483 u104 104),Z6696,(R Z2483 u104 104),(R Z2483 u104 104)⟩,⟨Z3501,(R (R Z7386 u16 16) u104 104),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3598,Z7441,(R u65 Z22 65)⟩,⟨(R Z829 u78 78),Z4880,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u24 Z1630 24),Z5590,(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u113 Z2516 113),(R (R Z6773 u16 16) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3847,Z7714,(R u84 Z181 84)⟩,⟨(R u24 Z1107 24),Z5018,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u45 Z1892 45),(R (R Z5777 u62 62) u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2682 49),(R Z6936 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4248 u62 62) u126 126),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1307,(R Z5159 u78 78),Z1307,Z1307⟩,⟨Z2175,Z6076,Z2175,Z2175⟩,⟨Z2992,(R Z7101 u104 104),Z2992,Z2992⟩⟩,⟨⟨Z565,(R (R Z4724 u62 62) u126 126),Z565,Z565⟩,⟨Z1429,(R Z5424 u87 87),Z1429,Z1429⟩,⟨(R u45 Z2308 45),Z6392,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3325,Z7288,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3672,(R Z7477 u104 104),(R u1 Z39 1)⟩,⟨(R u84 Z922 84),(R Z4912 u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5629,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2549 113),Z6836,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z231 65),(R Z3996 u87 87),(R (R Z7748 u92 92) u104 104),(R u65 Z231 65)⟩,⟨Z1140,(R (R Z5054 u62 62) u126 126),Z1140,Z1140⟩,⟨Z1968,Z5820,Z1968,Z1968⟩,⟨(R Z2757 u56 56),Z6966,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z390,(R Z4420 u87 87),Z390,Z390⟩,⟨Z1323,(R (R (R Z5190 u62 62) u78 78) u126 126),Z1323,Z1323⟩,⟨(R u43 Z2214 43),Z6140,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3042 107),(R Z7175 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z617 u92 92),(R Z4760 u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u93 Z1505 93),(R (R Z5479 u62 62) u126 126),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u109 Z2325 109),Z6442,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3412,(R Z7323 u16 16),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,Z7564,(R u65 Z71 65)⟩,⟨(R u84 Z1018 84),Z4953,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1779,Z5667,Z1779,Z1779⟩,⟨(R u113 Z2602 113),(R Z6872 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z276,Z4082,Z7789,Z276⟩,⟨(R u24 Z1158 24),(R Z5094 u78 78),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2006,Z5867,Z2006,Z2006⟩,⟨(R u120 Z2819 120),Z7001,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z475,Z4556,Z475,Z475⟩,⟨Z1353,Z5239,Z1353,Z1353⟩,⟨(R u107 Z2239 107),(R Z6242 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3101 u92 92) u128 128),Z7206,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4804,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1540 u29 29),(R Z5509 u87 87),(R Z1540 u29 29),(R Z1540 u29 29)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6572,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3463,(R (R Z7358 u16 16) u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z159,Z3795,Z7603,Z159⟩,⟨(R u93 Z1076 93),Z4982,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1849,Z5753,Z1849,Z1849⟩,⟨(R (R Z2654 u20 20) u56 56),Z6914,(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨Z309,(R Z4160 u78 78),Z309,Z309⟩,⟨(R (R u24 (R Z1226 u20 20) 24) u56 56),(R Z5117 u78 78),(R (R u24 (R Z1226 u20 20) 24) u56 56),(R (R u24 (R Z1226 u20 20) 24) u56 56)⟩,⟨Z2053,(R Z6008 u104 104),Z2053,Z2053⟩,⟨(R u113 Z2930 113),Z7038,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z511 u78 78),Z4618,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1403,Z5282,Z1403,Z1403⟩,⟨(R u107 Z2271 107),Z6320,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3255,(R Z7250 u92 92),Z3255,Z3255⟩⟩,⟨⟨Z776,(R (R Z4836 u62 62) u126 126),Z776,Z776⟩,⟨Z1591,(R Z5559 u87 87),Z1591,Z1591⟩,⟨(R u49 Z2490 49),Z6718,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3517,Z7409,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,(R Z7448 u92 92),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4886,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u64 Z1638 64),(R (R Z5596 u62 62) u126 126),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2521 113),Z6784,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z185,Z3860,Z7724,Z185⟩,⟨(R u24 Z1111 24),(R (R Z5027 u62 62) u126 126),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 Z1930 109),(R (R Z5788 u62 62) u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2708 113),Z6941,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z357,Z4352,Z357,Z357⟩,⟨Z1311,(R Z5165 u78 78),Z1311,Z1311⟩,⟨Z2193,Z6092,Z2193,Z2193⟩,⟨Z2996,Z7124,Z2996,Z2996⟩⟩,⟨⟨(R Z588 u16 16),Z4734,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1439 u20 20),Z5433,(R Z1439 u20 20),(R Z1439 u20 20)⟩,⟨(R u45 Z2312 45),Z6414,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3351,(R Z7298 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3682,Z7486,(R u1 Z43 1)⟩,⟨Z927,(R (R (R Z4919 u62 62) u78 78) u126 126),Z927,Z927⟩,⟨Z1754,(R (R Z5641 u62 62) u126 126),Z1754,Z1754⟩,⟨(R u113 Z2553 113),Z6849,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4020,(R Z7764 u92 92),(R u65 Z239 65)⟩,⟨(R Z1144 u88 88),(R Z5060 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1986,(R (R Z5835 u62 62) u126 126),Z1986,Z1986⟩,⟨(R u120 Z2764 120),(R Z6982 u92 92),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4458,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1327,Z5215,Z1327,Z1327⟩,⟨(R u43 Z2225 43),Z6160,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3052,(R Z7180 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4766 u62 62) u78 78) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1510 93),Z5487,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨Z2329,Z6508,Z2329,Z2329⟩,⟨Z3432,(R Z7327 u16 16),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3735,Z7583,(R u1 Z91 1)⟩,⟨(R (R (R u84 Z1036 84) u88 88) u92 92),Z4960,(R (R (R u84 Z1036 84) u88 88) u92 92),(R (R (R u84 Z1036 84) u88 88) u92 92)⟩,⟨Z1784,(R (R Z5678 u62 62) u126 126),Z1784,Z1784⟩,⟨(R u113 Z2612 113),(R Z6895 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z286,Z4100,(R Z7803 u104 104),Z286⟩,⟨Z1163,(R (R (R Z5100 u62 62) u78 78) u126 126),Z1163,Z1163⟩,⟨Z2021,Z5953,Z2021,Z2021⟩,⟨(R (R u120 (R Z2887 u104 104) 120) u128 128),Z7005,(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩⟩,⟨⟨Z488,Z4570,Z488,Z488⟩,⟨(R Z1357 u92 92),Z5248,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2243 43),(R Z6260 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u45 Z3119 45),Z7220,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z750,(R (R Z4811 u62 62) u126 126),Z750,Z750⟩,⟨(R u93 Z1550 93),(R (R (R Z5519 u62 62) u87 87) u126 126),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6588,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3488,(R (R Z7364 u16 16) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3811,Z7628,(R Z165 u20 20)⟩,⟨Z1095,Z4986,Z1095,Z1095⟩,⟨Z1856,Z5758,Z1856,Z1856⟩,⟨Z2662,(R Z6921 u16 16),Z2662,Z2662⟩⟩,⟨⟨Z328,(R Z4172 u78 78),Z328,Z328⟩,⟨(R Z1276 u29 29),(R Z5121 u78 78),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2060,Z6024,Z2060,Z2060⟩,⟨Z2960,(R Z7054 u16 16),Z2960,Z2960⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4644 u62 62) u126 126),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1409 u92 92),(R (R Z5290 u62 62) u126 126),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2275 107),Z6336,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3262 u128 128),(R Z7255 u92 92),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z811,Z4848,Z811,Z811⟩,⟨(R u93 Z1602 93),(R Z5567 u87 87),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u49 Z2496 49),Z6724,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3546,Z7415,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3557,(R Z7434 u92 92),(R u1 Z8 1)⟩,⟨Z822,Z4865,Z822,Z822⟩,⟨(R u93 Z1611 93),(R (R (R Z5575 u62 62) u87 87) u126 126),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2508 113),(R Z6742 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z174,Z3821,(R Z7695 u92 92),Z174⟩,⟨Z1100,Z4993,Z1100,Z1100⟩,⟨(R Z1884 u104 104),(R (R Z5766 u62 62) u126 126),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u120 (R u84 Z2667 84) 120),(R (R Z6926 u16 16) u104 104),(R u120 (R u84 Z2667 84) 120),(R u120 (R u84 Z2667 84) 120)⟩⟩,⟨⟨Z341,(R Z4200 u87 87),Z341,Z341⟩,⟨(R u93 Z1286 93),(R Z5130 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2075 u56 56),Z6044,(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R Z2972 u62 62),(R (R Z7062 u16 16) u104 104),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨(R u107 Z548 107),Z4692,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1416,(R (R Z5305 u62 62) u126 126),Z1416,Z1416⟩,⟨(R u45 Z2298 45),Z6352,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u64 Z3283 64),Z7270,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3639,Z7454,(R u65 Z31 65)⟩,⟨Z883,(R (R Z4901 u62 62) u126 126),Z883,Z883⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),Z5611,(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2526 49),Z6809,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3880,(R Z7734 u92 92),(R u1 Z195 1)⟩,⟨Z1127,Z5042,Z1127,Z1127⟩,⟨Z1955,Z5802,Z1955,Z1955⟩,⟨(R u113 Z2719 113),Z6950,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z366,(R Z4376 u87 87),Z366,Z366⟩,⟨Z1316,(R Z5175 u78 78),Z1316,Z1316⟩,⟨Z2201,Z6116,Z2201,Z2201⟩,⟨(R u43 Z3018 43),Z7138,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z602,(R (R Z4749 u62 62) u126 126),Z602,Z602⟩,⟨(R u93 Z1497 93),Z5448,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2317 109),(R Z6426 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3373,(R Z7305 u16 16),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3707,Z7532,(R u65 Z64 65)⟩,⟨(R Z958 u20 20),Z4927,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1770,(R (R Z5650 u62 62) u126 126),Z1770,Z1770⟩,⟨(R u113 Z2558 113),Z6856,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z263,(R Z4052 u78 78),(R Z7776 u104 104),Z263⟩,⟨(R u24 Z1151 24),(R Z5067 u78 78),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R Z1991 u104 104),(R (R Z5852 u62 62) u126 126),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R Z2785 u126 126),(R Z6992 u92 92),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u65 Z437 65),Z4484,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1340,(R Z5225 u87 87),Z1340,Z1340⟩,⟨(R u107 Z2230 107),Z6214,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3067,(R Z7192 u92 92),Z3067,Z3067⟩⟩,⟨⟨(R Z692 u16 16),Z4774,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1517 93),Z5494,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u45 Z2336 45),(R Z6536 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3451,(R (R Z7347 u16 16) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3760,(R Z7595 u92 92),(R u65 Z125 65)⟩,⟨(R (R (R u84 Z1041 84) u88 88) u92 92),(R Z4966 u87 87),(R (R (R u84 Z1041 84) u88 88) u92 92),(R (R (R u84 Z1041 84) u88 88) u92 92)⟩,⟨(R u107 Z1827 107),(R (R Z5696 u62 62) u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2626,Z6906,Z2626,Z2626⟩⟩,⟨⟨Z296,(R Z4124 u78 78),Z296,Z296⟩,⟨(R u24 Z1204 24),(R (R Z5107 u78 78) u87 87),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z2043 u104 104),Z5972,(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),Z7012,(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z501,Z4586,Z501,Z501⟩,⟨Z1362,Z5269,Z1362,Z1362⟩,⟨(R u43 Z2248 43),Z6298,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7239,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z756,(R Z4817 u87 87),Z756,Z756⟩,⟨Z1578,(R Z5543 u87 87),Z1578,Z1578⟩,⟨(R Z2457 u16 16),Z6676,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3496,(R Z7373 u16 16),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R Z7438 u104 104),(R u65 Z19 65)⟩,⟨(R Z826 u78 78),Z4873,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1625,(R (R (R Z5584 u62 62) u87 87) u126 126),Z1625,Z1625⟩,⟨(R u113 Z2512 113),Z6760,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z178,Z3842,Z7703,Z178⟩,⟨Z1104,Z5013,Z1104,Z1104⟩,⟨(R Z1888 u104 104),(R (R Z5772 u62 62) u126 126),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u120 (R u84 Z2673 84) 120),(R Z6930 u16 16),(R u120 (R u84 Z2673 84) 120),(R u120 (R u84 Z2673 84) 120)⟩⟩,⟨⟨(R Z349 u87 87),Z4224,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u93 Z1293 93),(R Z5149 u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6062 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2986,(R Z7085 u92 92),Z2986,Z2986⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4704 u62 62) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1423,(R Z5418 u87 87),Z1423,Z1423⟩,⟨(R u45 Z2305 45),Z6372,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3320,Z7276,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3654,Z7458,(R u1 Z36 1)⟩,⟨(R Z907 u20 20),(R Z4908 u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),Z5616,(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2530 49),(R Z6833 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3889,(R Z7739 u92 92),(R u65 Z225 65)⟩,⟨Z1131,Z5048,Z1131,Z1131⟩,⟨Z1964,Z5815,Z1964,Z1964⟩,⟨Z2731,Z6963,Z2731,Z2731⟩⟩,⟨⟨Z380,(R Z4404 u87 87),Z380,Z380⟩,⟨Z1320,(R Z5182 u78 78),Z1320,Z1320⟩,⟨Z2205,(R Z6132 u92 92),Z2205,Z2205⟩,⟨(R u107 Z3035 107),(R Z7146 u104 104),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4755 u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u93 Z1501 93),Z5474,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2322 109),Z6436,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3384,(R Z7317 u16 16),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3713,Z7536,(R u65 Z68 65)⟩,⟨(R u84 Z971 84),Z4934,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1775,Z5664,Z1775,Z1775⟩,⟨(R u49 Z2579 49),(R Z6869 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z270,(R Z4068 u87 87),(R Z7782 u104 104),Z270⟩,⟨(R u24 Z1155 24),(R Z5072 u78 78),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1995 u104 104),(R (R Z5860 u62 62) u126 126),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R u120 Z2815 120),(R Z6997 u92 92),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z463,(R (R Z4506 u62 62) u126 126),Z463,Z463⟩,⟨Z1350,(R Z5234 u87 87),Z1350,Z1350⟩,⟨(R u107 Z2236 107),Z6228,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3080,Z7198,Z3080,Z3080⟩⟩,⟨⟨Z696,(R Z4799 u87 87),Z696,Z696⟩,⟨Z1531,(R (R Z5501 u62 62) u126 126),Z1531,Z1531⟩,⟨(R u109 Z2360 109),(R Z6556 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3458,(R (R Z7355 u16 16) u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3765,Z7600,(R u65 Z130 65)⟩,⟨Z1065,(R (R (R Z4977 u62 62) u87 87) u126 126),Z1065,Z1065⟩,⟨Z1838,(R (R Z5705 u62 62) u126 126),Z1838,Z1838⟩,⟨(R (R Z2651 u20 20) u56 56),Z6910,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z300,(R Z4144 u78 78),Z300,Z300⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R (R (R Z5113 u62 62) u78 78) u87 87) u126 126),(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,⟨Z2048,Z5988,Z2048,Z2048⟩,⟨(R u113 Z2921 113),(R Z7022 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z508 u78 78),Z4600,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1384,Z5274,Z1384,Z1384⟩,⟨(R u43 Z2252 43),(R Z6312 u92 92),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u64 Z3220 64),Z7246,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z773,(R Z4825 u87 87),Z773,Z773⟩,⟨Z1582,(R (R (R Z5549 u62 62) u87 87) u126 126),Z1582,Z1582⟩,⟨(R Z2484 u128 128),Z6713,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3503,(R Z7390 u16 16),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3601,Z7442,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4881 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u64 Z1632 64),Z5592,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2517 113),(R Z6777 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z182,Z3848,(R Z7718 u104 104),Z182⟩,⟨(R u24 Z1108 24),(R (R Z5019 u62 62) u126 126),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 Z1918 109),(R (R Z5781 u62 62) u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2688 49),Z6937,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z353,Z4318,Z353,Z353⟩,⟨Z1308,(R Z5160 u78 78),Z1308,Z1308⟩,⟨Z2176,Z6084,Z2176,Z2176⟩,⟨(R Z2993 u126 126),Z7103,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z579,Z4726,Z579,Z579⟩,⟨Z1432,(R Z5428 u87 87),Z1432,Z1432⟩,⟨(R u45 Z2309 45),Z6406,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3326,(R Z7294 u16 16),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3674,Z7480,(R u1 Z40 1)⟩,⟨(R u84 Z923 84),(R Z4913 u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5630 u62 62) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2550 113),Z6837,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4004,(R Z7749 u92 92),(R u65 Z232 65)⟩,⟨Z1141,Z5055,Z1141,Z1141⟩,⟨Z1975,(R (R Z5821 u62 62) u126 126),Z1975,Z1975⟩,⟨(R (R Z2758 u56 56) u62 62),Z6967,(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨(R Z401 u104 104),Z4430,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1324,(R (R (R Z5192 u62 62) u78 78) u126 126),Z1324,Z1324⟩,⟨(R u43 Z2216 43),(R Z6148 u104 104),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3044 107),(R Z7177 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z618,(R Z4761 u78 78),Z618,Z618⟩,⟨(R u93 Z1506 93),Z5482,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2326 109),Z6444,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3417,(R Z7324 u16 16),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z87,Z3721,(R Z7578 u92 92),Z87⟩,⟨(R u84 Z1019 84),Z4954,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1780,Z5669,Z1780,Z1780⟩,⟨(R u113 Z2603 113),(R Z6885 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z277,Z4084,Z7792,Z277⟩,⟨Z1159,(R Z5095 u78 78),Z1159,Z1159⟩,⟨Z2017,(R (R Z5868 u62 62) u126 126),Z2017,Z2017⟩,⟨(R u120 Z2821 120),Z7002,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z478,Z4560,Z478,Z478⟩,⟨(R Z1354 u92 92),Z5244,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2240 107),(R Z6244 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3102 u92 92),Z7216,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z747 u16 16),Z4806,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1541 u29 29) u62 62),(R Z5511 u87 87),(R (R Z1541 u29 29) u62 62),(R (R Z1541 u29 29) u62 62)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6576,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3464,(R (R Z7360 u16 16) u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3799,Z7608,(R Z162 u20 20)⟩,⟨(R u93 Z1077 93),Z4983,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1850,Z5754,Z1850,Z1850⟩,⟨(R u120 Z2659 120),Z6915,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z310,(R Z4166 u78 78),Z310,Z310⟩,⟨(R (R u24 (R Z1227 u20 20) 24) u56 56),(R Z5118 u78 78),(R (R u24 (R Z1227 u20 20) 24) u56 56),(R (R u24 (R Z1227 u20 20) 24) u56 56)⟩,⟨Z2054,Z6012,Z2054,Z2054⟩,⟨(R u113 Z2934 113),Z7044,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z512,Z4620,Z512,Z512⟩,⟨Z1404,(R (R Z5283 u62 62) u126 126),Z1404,Z1404⟩,⟨(R u107 Z2272 107),(R Z6328 u104 104),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3258 u128 128),(R (R Z7251 u92 92) u104 104),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z808,Z4839,Z808,Z808⟩,⟨Z1592,(R Z5560 u87 87),Z1592,Z1592⟩,⟨(R u49 Z2491 49),Z6720,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3519,Z7412,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3632,(R Z7449 u92 92),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4887 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u64 (R u24 Z1640 24) 64),Z5597,(R u64 (R u24 Z1640 24) 64),(R u64 (R u24 Z1640 24) 64)⟩,⟨Z2522,(R Z6787 u104 104),Z2522,Z2522⟩⟩,⟨⟨(R u84 Z186 84),Z3861,Z7725,(R u84 Z186 84)⟩,⟨Z1112,Z5033,Z1112,Z1112⟩,⟨(R u109 Z1931 109),(R (R Z5794 u62 62) u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2712 113),Z6942,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4362 u62 62) u126 126),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1312,(R Z5167 u78 78),Z1312,Z1312⟩,⟨Z2195,Z6094,Z2195,Z2195⟩,⟨(R Z2997 u126 126),Z7126,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z590 u16 16),Z4741,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1493 93),Z5437,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2313 109),Z6416,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3352,(R Z7299 u16 16),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3683,Z7492,(R u1 Z44 1)⟩,⟨Z934,Z4922,Z934,Z934⟩,⟨Z1755,Z5642,Z1755,Z1755⟩,⟨(R u113 Z2554 113),(R Z6850 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z244,Z4032,Z7769,Z244⟩,⟨(R Z1145 u88 88),(R Z5061 u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1987,(R (R Z5837 u62 62) u126 126),Z1987,Z1987⟩,⟨Z2770,Z6985,Z2770,Z2770⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4462 u62 62) u126 126),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1330,Z5219,Z1330,Z1330⟩,⟨(R u107 Z2226 107),Z6176,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u64 Z3053 64),(R Z7181 u16 16),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4767 u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1513 93),Z5488,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 Z2330 45),Z6520,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3433,(R Z7328 u16 16),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3737,Z7584,(R u1 Z100 1)⟩,⟨(R (R (R u84 Z1037 84) u88 88) u92 92),Z4961,(R (R (R u84 Z1037 84) u88 88) u92 92),(R (R (R u84 Z1037 84) u88 88) u92 92)⟩,⟨(R u43 Z1789 43),Z5684,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2613 113),Z6897,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z289,Z4104,Z7815,Z289⟩,⟨Z1164,(R Z5101 u78 78),Z1164,Z1164⟩,⟨Z2022,Z5956,Z2022,Z2022⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z7006,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z489,Z4572,Z489,Z489⟩,⟨Z1358,Z5252,Z1358,Z1358⟩,⟨(R u43 Z2244 43),(R Z6264 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3143 109),Z7222,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z751,Z4812,Z751,Z751⟩,⟨Z1556,(R Z5522 u87 87),Z1556,Z1556⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6592,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3489,(R Z7366 u16 16),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3813,Z7630,(R Z166 u20 20)⟩,⟨(R u24 Z1096 24),Z4988,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1858,(R (R Z5759 u62 62) u126 126),Z1858,Z1858⟩,⟨(R u84 Z2663 84),(R (R Z6922 u16 16) u92 92),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z330,(R Z4180 u78 78),Z330,Z330⟩,⟨Z1278,(R Z5124 u78 78),Z1278,Z1278⟩,⟨Z2062,Z6032,Z2062,Z2062⟩,⟨Z2962,(R Z7055 u16 16),Z2962,Z2962⟩⟩,⟨⟨(R u43 Z531 43),Z4648,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1410 u92 92),Z5293,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2276 107),Z6340,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3263,Z7258,Z3263,Z3263⟩⟩,⟨⟨Z812,Z4859,Z812,Z812⟩,⟨Z1604,(R Z5569 u87 87),Z1604,Z1604⟩,⟨(R u49 Z2499 49),(R Z6725 u104 104),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3547,(R Z7417 u104 104),Z3547,Z3547⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38688 ok38688)
