import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s31666 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260685) (lf 57349) (lf 57349)) (node (lf 57727112241189) (lf 12081004596) (lf 57727112241189) (lf 57727112241189)) (node (lf 140200686117051) (lf 950356287794053132) (lf 140200686117051) (lf 140200686117051)) (node (lf 12986944728738600517712) (lf 7674593222366639472676) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1188989886728839172) (lf 3342661) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 8707709976289488486540) (lf 139654889193596) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 99135754527527676485877828) (lf 1062965521542905892) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 860263) (lf 8707908134668730171440) (lf 860263) (lf 860263))) (node (node (lf 1450125) (lf 3539327) (lf 1450125) (lf 1450125)) (node (lf 3557072917) (lf 9371810767442782191646) (lf 3557072917) (lf 3557072917)) (node (lf 44535523156041) (lf 1044951124644003900) (lf 44535523156041) (lf 44535523156041)) (lf 7315726385)) (node (node (lf 10478164980977407000588) (lf 900827139937992756) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 103916399648939) (lf 7527109351664846848054) (lf 103916399648939) (lf 103916399648939)) (node (lf 2023647) (lf 8560226073697495678984) (lf 2023647) (lf 2023647)) (lf 17114816747))) (node (node (node (lf 1335435) (lf 3440927) (lf 1335435) (lf 1335435)) (node (lf 7046766601) (lf 113261777895476) (lf 7046766601) (lf 7046766601)) (node (lf 1441187619047702576) (lf 1098994316951322636) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925349) (lf 8707745998485074772004) (lf 1925349) (lf 1925349))) (node (node (lf 11476770955) (lf 3359063) (lf 11476770955) (lf 11476770955)) (node (lf 4228210703) (lf 123156845821980) (lf 4228210703) (lf 4228210703)) (node (lf 1663051) (lf 1062965521677123622) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 8781695117560772362300) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013723795) (lf 12482723875) (lf 12013723795) (lf 12013723795)) (node (lf 134702322458773) (lf 7600896320263237877800) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709085556937) (lf 1098994320709419076) (lf 123709085556937) (lf 123709085556937)) (lf 9224480056519836713138)) (node (node (lf 8191210140077751713934) (lf 1144024269602144328) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723839311931) (lf 9298077853035035983936) (lf 68723839311931) (lf 68723839311931)) (node (lf 761931) (lf 7010555458514021908492) (lf 761931) (lf 761931)) (lf 16980549869))) (node (node (node (lf 9463472261) (lf 3326251) (lf 9463472261) (lf 9463472261)) (node (lf 10994736881380117200906) (lf 112162668904506) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 42336097181701) (lf 1044957718626762766) (lf 42336097181701) (lf 42336097181701)) (node (lf 7047258181) (lf 8707800042780114944038) (lf 7047258181) (lf 7047258181))) (node (node (lf 11610988683) (lf 3342691) (lf 11610988683) (lf 11610988683)) (node (lf 105564995944616) (lf 1008918473160097820) (lf 105564995944616) (lf 105564995944616)) (node (lf 59928551661581) (lf 1071972721200316458) (lf 59928551661581) (lf 59928551661581)) (lf 139104127639725)) (node (node (lf 116558232961156) (lf 15033983072) (lf 116558232961156) (lf 116558232961156)) (node (lf 100617327796375) (lf 9372080988917983051816) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327135043605) (lf 1099009165123027054) (lf 64327135043605) (lf 64327135043605)) (lf 134705544077493)) (node (node (lf 10773348927599102173218) (lf 13422362652) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 139100906021045) (lf 950337595827666952) (lf 139100906021045) (lf 139100906021045)) (node (lf 1728715) (lf 7674584203072756809742) (lf 1728715) (lf 1728715)) (lf 17114783935))) (node (node (node (lf 4764852231) (lf 3178813) (lf 4764852231) (lf 4764852231)) (node (lf 130303739125925) (lf 138551887888456) (lf 130303739125925) (lf 130303739125925)) (node (lf 8412670172895966150788) (lf 1044951121959649300) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 7674692308155511570480) (lf 16443547813) (lf 16443547813))) (node (node (lf 13892706443) (lf 3506553) (lf 13892706443) (lf 13892706443)) (node (lf 6863008549520194945170) (lf 918828892587393054) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8707854109071898083468) (lf 1071979318672736304) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8523735119)) (node (node (lf 1269787) (lf 112163272884252) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 954875282731991116) (lf 1531963) (lf 1531963)) (node (lf 729111) (lf 8560036922513145774088) (lf 729111) (lf 729111)) (lf 17114783927)) (node (node (lf 8412526040113556504708) (lf 116558836432926) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738356211743) (lf 950373879711924232) (lf 35738356211743) (lf 35738356211743)) (node (lf 8389369885) (lf 8781587005880947834894) (lf 8389369885) (lf 8389369885)) (lf 3227907)))) (node (node (node (node (lf 155655) (lf 3424531) (lf 155655) (lf 155655)) (node (lf 2751782921) (lf 13423181896) (lf 2751782921) (lf 2751782921)) (node (lf 140200551866527) (lf 1004406080392364044) (lf 140200551866527) (lf 140200551866527)) (node (lf 1585320401457315920) (lf 7674611236765148987428) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 11342520453) (lf 3490125) (lf 11342520453) (lf 11342520453)) (node (lf 4228259883) (lf 819747494782369820) (lf 4228259883) (lf 4228259883)) (node (lf 128106595147913) (lf 1004396186532397094) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047028777) (lf 8560226096787239862322) (lf 7047028777) (lf 7047028777))) (node (node (lf 1712265) (lf 13087522846) (lf 1712265) (lf 1712265)) (node (lf 64325524299813) (lf 954857690277511208) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436465225) (lf 1071972722408276028) (lf 5436465225) (lf 5436465225)) (lf 1657385143260479536)) (node (node (lf 1302559) (lf 918841538581725238) (lf 1302559) (lf 1302559)) (node (lf 105015911211163) (lf 9371810780636921724982) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023575) (lf 8707908112678497615880) (lf 2023575) (lf 2023575)) (lf 9372081034555501134010))) (node (node (node (lf 7158066364012550996100) (lf 3178789) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318121824393) (lf 139650057355316) (lf 97318121824393) (lf 97318121824393)) (node (lf 1581247) (lf 1004392886386851854) (lf 1581247) (lf 1581247)) (node (lf 1925351) (lf 8707908128071660404772) (lf 1925351) (lf 1925351))) (node (node (lf 13624270987) (lf 3440987) (lf 13624270987) (lf 13624270987)) (node (lf 7449600039) (lf 918833285130780700) (lf 7449600039) (lf 7449600039)) (node (lf 13758980235) (lf 950356289807319082) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 8707800055974254477374) (lf 16040943819) (lf 16040943819))) (node (node (lf 29139004465171) (lf 12885426211) (lf 29139004465171) (lf 29139004465171)) (node (lf 1098977826827436180) (lf 7527136365566029725736) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1008921229322191048) (lf 1062972121565462608) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 8389566549)) (node (node (lf 1843393) (lf 1144027568137027662) (lf 1843393) (lf 1843393)) (node (lf 35738221977629) (lf 8265096213702441074752) (lf 35738221977629) (lf 35738221977629)) (node (lf 1007691) (lf 8707655913298387664908) (lf 1007691) (lf 1007691)) (lf 16980484285))) (node (node (node (lf 10000375941) (lf 3277107) (lf 10000375941) (lf 10000375941)) (node (lf 129205167022219) (lf 138550948364346) (lf 129205167022219) (lf 129205167022219)) (node (lf 97926681115943859833552900) (lf 1071979316391034894) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 7010609518202224869418) (lf 7315693605) (lf 7315693605))) (node (node (lf 13758472325) (lf 3285391) (lf 13758472325) (lf 13758472325)) (node (lf 92484965266054652776169490) (lf 1135023662652096540) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 130305886871749) (lf 1004400585250062384) (lf 130305886871749) (lf 130305886871749)) (lf 130307497500845)) (node (node (lf 116560313360516) (lf 16913031292) (lf 116560313360516) (lf 116560313360516)) (node (lf 1107989974220161174) (lf 1144013272942362676) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 134704738771141) (lf 6493893499862860808200) (lf 134704738771141) (lf 134704738771141)) (lf 1103514964915290292)) (node (node (lf 99517413531813) (lf 15033171996) (lf 99517413531813) (lf 99517413531813)) (node (lf 139101174472877) (lf 950350789967396872) (lf 139101174472877) (lf 139101174472877)) (node (lf 1663131) (lf 8560054940210190172174) (lf 1663131) (lf 1663131)) (lf 17114833089))) (node (node (node (lf 13355786375) (lf 3350935) (lf 13355786375) (lf 13355786375)) (node (lf 103915728511141) (lf 123158993305676) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302181895) (lf 950350791846445092) (lf 5302181895) (lf 5302181895)) (node (lf 7047274535) (lf 9002857881465015205936) (lf 7047274535) (lf 7047274535))) (node (node (lf 9597722761) (lf 3391869) (lf 9597722761) (lf 9597722761)) (node (lf 8929061901273685835922) (lf 9371756724247253647390) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 100948774286038799349235726) (lf 950367285460631602) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 139654017663206)) (node (node (lf 3959676955) (lf 138551552344092) (lf 3959676955) (lf 3959676955)) (node (lf 33539064487979) (lf 7084387492795500675124) (lf 33539064487979) (lf 33539064487979)) (node (lf 581655) (lf 6936768480020026228744) (lf 581655) (lf 581655)) (lf 1693418338862825560)) (node (node (lf 127005875314855) (lf 11544100904) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823350956063) (lf 1044957718224109576) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832804045) (lf 6936714443421567451156) (lf 14832804045) (lf 14832804045)) (lf 3293443)))) (node (node (node (node (lf 1138821) (lf 3326229) (lf 1138821) (lf 1138821)) (node (lf 26940786647049) (lf 15033794656) (lf 26940786647049) (lf 26940786647049)) (node (lf 1144019871287689374) (lf 950373879980359692) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 827459) (lf 8560081973902582349860) (lf 827459) (lf 827459))) (node (node (lf 900812293645844612) (lf 3457359) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3288653839) (lf 927833887449874460) (lf 3288653839) (lf 3288653839)) (node (lf 128106595131529) (lf 950362886608748582) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108541542600) (lf 9002866895261339729980) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1204243) (lf 12080021539) (lf 1204243) (lf 1204243)) (node (lf 103915996995733) (lf 7084369471799921393704) (lf 103915996995733) (lf 103915996995733)) (node (lf 6510223437) (lf 1062965523287736382) (lf 6510223437) (lf 6510223437)) (lf 1990771)) (node (node (lf 10551960982613777367054) (lf 918841539252813888) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 7010609527555859234970) (lf 7822284280641524072506) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 5973385289) (lf 9002650696090946486284) (lf 5973385289) (lf 5973385289)) (lf 14020088513050675347548))) (node (node (node (lf 2483101701) (lf 3309861) (lf 2483101701) (lf 2483101701)) (node (lf 128104984289445) (lf 112162400469046) (lf 128104984289445) (lf 128104984289445)) (node (lf 1581233) (lf 1004396184921784334) (lf 1581233) (lf 1581233)) (node (lf 1990891) (lf 6936768496512700645414) (lf 1990891) (lf 1990891))) (node (node (lf 1155085) (lf 3408225) (lf 1155085) (lf 1155085)) (node (lf 4362477609) (lf 1008908577555300380) (lf 4362477609) (lf 4362477609)) (node (lf 1679437) (lf 950363986388828202) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 8781713136357328388164) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46732801187861) (lf 13423370312) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228309043) (lf 9371810772940340330536) (lf 4228309043) (lf 4228309043)) (node (lf 679955) (lf 1062977069569114216) (lf 679955) (lf 679955)) (lf 68727329169461)) (node (node (lf 352291) (lf 1144037463741677664) (lf 352291) (lf 352291)) (node (lf 11658630518499585720348) (lf 7600977402648716738632) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1827037) (lf 8707709956493916209164) (lf 1827037) (lf 1827037)) (lf 14093884496544902529118))) (node (node (node (lf 13221666949) (lf 3178809) (lf 13221666949) (lf 13221666949)) (node (lf 8633913990596238000266) (lf 113262583201856) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 125908377215173) (lf 950352989795991572) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906709733) (lf 7674701312056231444522) (lf 15906709733) (lf 15906709733))) (node (node (lf 2080497675) (lf 3482023) (lf 2080497675) (lf 2080497675)) (node (lf 102816619602099) (lf 6862945487022662680606) (lf 102816619602099) (lf 102816619602099)) (node (lf 130306960629957) (lf 1004407182319927344) (lf 130306960629957) (lf 130306960629957)) (lf 1067481769849749676)) (node (node (lf 3691241495) (lf 107212987154460) (lf 3691241495) (lf 3691241495)) (node (lf 450613) (lf 927841590339813430) (lf 450613) (lf 450613)) (node (lf 134704470204565) (lf 6125057697579801018376) (lf 134704470204565) (lf 134704470204565)) (lf 974963)) (node (node (lf 125906229469349) (lf 11544018974) (lf 125906229469349) (lf 125906229469349)) (node (lf 1135012671898730668) (lf 1004399483054063624) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 6510321741) (lf 8560081961807954444302) (lf 6510321741) (lf 6510321741)) (lf 17047716032))) (node (node (node (lf 11208417415) (lf 3506497) (lf 11208417415) (lf 11208417415)) (node (lf 130304812916909) (lf 123159127523406) (lf 130304812916909) (lf 130304812916909)) (node (lf 15503843527) (lf 1004399484933111844) (lf 15503843527) (lf 15503843527)) (node (lf 15638257863) (lf 8781505959779352690736) (lf 15638257863) (lf 15638257863))) (node (node (lf 1171593) (lf 3506557) (lf 1171593) (lf 1171593)) (node (lf 3557187605) (lf 9371765731446508404766) (lf 3557187605) (lf 3557187605)) (node (lf 131405666967695) (lf 1062965522482430002) (lf 131405666967695) (lf 131405666967695)) (lf 1144045712696983758)) (node (node (lf 12550660251) (lf 954870333990141982) (lf 12550660251) (lf 12550660251)) (node (lf 94902964506261946789871642) (lf 7600923348458071916596) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1827033) (lf 7674647250169005228040) (lf 1827033) (lf 1827033)) (lf 8523833403)) (node (node (lf 1035927981128999074) (lf 105564391079976) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 4228341791) (lf 1098994316682887176) (lf 4228341791) (lf 4228341791)) (node (lf 778319) (lf 8707709960891962720276) (lf 778319) (lf 778319)) (lf 3178761)))) (node (node (node (node (lf 1138823) (lf 3490077) (lf 1138823) (lf 1138823)) (node (lf 57727112224777) (lf 102266661453876) (lf 57727112224777) (lf 57727112224777)) (node (lf 4362592317) (lf 1062965519932293132) (lf 4362592317) (lf 4362592317)) (node (lf 876611) (lf 9002812838871671652388) (lf 876611) (lf 876611))) (node (node (lf 2885804043) (lf 3424597) (lf 2885804043) (lf 2885804043)) (node (lf 7449485327) (lf 102266124582940) (lf 7449485327) (lf 7449485327)) (node (lf 8560226109437932765320) (lf 950367284655325222) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108407095464) (lf 8560226102284798001212) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 10134659219) (lf 12214255651) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573461) (lf 9297978760649094119464) (lf 134702322573461) (lf 134702322573461)) (node (lf 14027448525) (lf 950373883738456132) (lf 14027448525) (lf 14027448525)) (lf 16577896691)) (node (node (lf 12819095707) (lf 1144021520621748288) (lf 12819095707) (lf 12819095707)) (node (lf 9224218816401005428890) (lf 9298167921729048674362) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 729161) (lf 9002749775282748817420) (lf 729161) (lf 729161)) (lf 14020088509751603462204))) (node (node (node (lf 4630618117) (lf 3227943) (lf 4630618117) (lf 4630618117)) (node (lf 8560081976655523119240) (lf 138550679928886) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1630403) (lf 950362884998135822) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 8560136018197622521894) (lf 1990819) (lf 1990819))) (node (node (lf 1207006482449645572) (lf 3514795) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 106114751766697) (lf 954868679756480540) (lf 106114751766697) (lf 106114751766697)) (node (lf 59928551710733) (lf 1044951123436044330) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315693645) (lf 8781713142954398154832) (lf 7315693645) (lf 7315693645))) (node (node (lf 10182981059645553156100) (lf 13826023502) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 93696104730988573316399126) (lf 8265069178910537269288) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1728659) (lf 1099005866588143720) (lf 1728659) (lf 1728659)) (lf 134706483601589)) (node (node (lf 1400995) (lf 12080021532) (lf 1400995) (lf 1400995)) (node (lf 106115557187765) (lf 8265069198701746569292) (lf 106115557187765) (lf 106115557187765)) (node (lf 1810587) (lf 8560226075896518934540) (lf 1810587) (lf 1810587)) (lf 115457101795695841518534718))) (node (node (node (lf 1006706695) (lf 3359035) (lf 1006706695) (lf 1006706695)) (node (lf 97318390292621) (lf 139650862661696) (lf 97318390292621) (lf 97318390292621)) (node (lf 8412670172896167502018) (lf 950362885400789012) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443613413) (lf 8781587021274110623786) (lf 16443613413) (lf 16443613413))) (node (node (lf 5301723143) (lf 3375481) (lf 5301723143) (lf 5301723143)) (node (lf 133603213615283) (lf 9297915704756752678942) (lf 133603213615283) (lf 133603213615283)) (node (lf 8117504253868195217548) (lf 1044957720908464176) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1957999)) (node (node (lf 10671546503) (lf 107214597963804) (lf 10671546503) (lf 10671546503)) (node (lf 532533) (lf 1144016571477246010) (lf 532533) (lf 532533)) (node (lf 9002984002601856041108) (lf 8707601867903835865096) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8523800631)) (node (node (lf 6641602578041397330052) (lf 105563719991326) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592315) (lf 950363984107126792) (lf 4362592315) (lf 4362592315)) (node (lf 8389369941) (lf 8560145012202737745934) (lf 8389369941) (lf 8389369941)) (lf 3162371))) (node (node (node (lf 1188972292462395396) (lf 3195205) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 130303739076749) (lf 138552693194836) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729796874309) (lf 1004407181514620964) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 8560226095687728234544) (lf 16577781927) (lf 16577781927))) (node (node (lf 1712271) (lf 3408255) (lf 1712271) (lf 1712271)) (node (lf 64324987412501) (lf 9371783745845017919518) (lf 64324987412501) (lf 64324987412501)) (node (lf 8781650092566125297806) (lf 950363987596787772) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 7449944145)) (node (node (lf 33537051025429) (lf 100067101401142) (lf 33537051025429) (lf 33537051025429)) (node (lf 94905178115550791936065562) (lf 9371810779537410097204) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1728711) (lf 8707709954294892953608) (lf 1728711) (lf 1728711)) (lf 16980599027)) (node (node (lf 1384489) (lf 116559507521576) (lf 1384489) (lf 1384489)) (node (lf 8523341879) (lf 950350790235832332) (lf 8523341879) (lf 8523341879)) (node (lf 1827023) (lf 8781695095570539806740) (lf 1827023) (lf 1827023)) (lf 3326217))))) (node (node (node (node (node (lf 90117) (lf 3293453) (lf 90117) (lf 90117)) (node (lf 3288670247) (lf 12215222326) (lf 3288670247) (lf 3288670247)) (node (lf 140200686117047) (lf 1004399483322499084) (lf 140200686117047) (lf 140200686117047)) (node (lf 12986944728738600517712) (lf 8560036937906308562980) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11342520455) (lf 3424585) (lf 11342520455) (lf 11342520455)) (node (lf 8707709974640019669132) (lf 1008893184392282140) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 99135754527523827993837576) (lf 1071972720797663268) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 860261) (lf 8781695110963702595632) (lf 860261) (lf 860261))) (node (node (lf 1712269) (lf 1335324) (lf 1712269) (lf 1712269)) (node (lf 7852171301) (lf 7600959365160463040542) (lf 7852171301) (lf 7852171301)) (node (lf 53331750412365) (lf 1044957721713770556) (lf 53331750412365) (lf 53331750412365)) (lf 7315529777)) (node (node (lf 10478164998020038606868) (lf 918841538447507508) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 105015911276715) (lf 9297996782744185028662) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826967) (lf 8707800026287440527368) (lf 1826967) (lf 1826967)) (lf 17114816699))) (node (node (node (lf 1597579) (lf 3473695) (lf 1597579) (lf 1597579)) (node (lf 97318121824421) (lf 116560312827956) (lf 97318121824421) (lf 97318121824421)) (node (lf 12953575613) (lf 1099000914021089292) (lf 12953575613) (lf 12953575613)) (node (lf 1990885) (lf 8560226089090658467876) (lf 1990885) (lf 1990885))) (node (node (lf 13624254603) (lf 3424599) (lf 13624254603) (lf 13624254603)) (node (lf 7449600043) (lf 819754091852234780) (lf 7449600043) (lf 7449600043)) (node (lf 5302231115) (lf 1071972720931880998) (lf 5302231115) (lf 5302231115)) (node (lf 15906726091) (lf 9003056046445689634876) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013756563) (lf 12483584058) (lf 12013756563) (lf 12013756563)) (node (lf 846776247694688404) (lf 8264979106917989695528) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14027432137) (lf 1044949469739245648) (lf 14027432137) (lf 14027432137)) (lf 2007157)) (node (node (lf 1581215) (lf 954875284275494988) (lf 1581215) (lf 1581215)) (node (lf 33539064504349) (lf 8265069192104676802624) (lf 33539064504349) (lf 33539064504349)) (node (lf 1007709) (lf 7231916387398939181068) (lf 1007709) (lf 1007709)) (lf 16980549853))) (node (node (node (lf 10000343173) (lf 3162419) (lf 10000343173) (lf 10000343173)) (node (lf 102815948431499) (lf 113262180548666) (lf 102815948431499) (lf 102815948431499)) (node (lf 55531042086981) (lf 1062965520066510862) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258149) (lf 8781587019075087368230) (lf 7047258149) (lf 7047258149))) (node (node (lf 13758472331) (lf 3178861) (lf 13758472331) (lf 13758472331)) (node (lf 1466419) (lf 1135019264605519900) (lf 1466419) (lf 1466419)) (node (lf 59929625468941) (lf 1071979318270083114) (lf 59929625468941) (lf 59929625468941)) (lf 130307900154029)) (node (node (lf 116560313360530) (lf 16912449571) (lf 116560313360530) (lf 116560313360530)) (node (lf 135801968418983) (lf 864790096044884020) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726248130400632900) (lf 6493884492663606050824) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1135041812513980628)) (node (node (lf 10773348921001831055364) (lf 13690830876) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 139100906021037) (lf 1004380791356112904) (lf 139100906021037) (lf 139100906021037)) (node (lf 2056403) (lf 8707601871202370748430) (lf 2056403) (lf 2056403)) (lf 17114718399))) (node (node (node (lf 9597689991) (lf 3244349) (lf 9597689991) (lf 9597689991)) (node (lf 103915460059277) (lf 139651399532616) (lf 103915460059277) (lf 103915460059277)) (node (lf 1630279) (lf 1062965520469164052) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 8560136023695180660784) (lf 15369543845) (lf 15369543845))) (node (node (lf 13892706439) (lf 3187075) (lf 13892706439) (lf 13892706439)) (node (lf 8929061901273753084066) (lf 1144008873956327454) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1695823) (lf 1098994319367241776) (lf 1695823) (lf 1695823)) (lf 140203773485263)) (node (node (lf 2080612379) (lf 116559171977244) (lf 2080612379) (lf 2080612379)) (node (lf 34638710399027) (lf 1144026467081896012) (lf 34638710399027) (lf 34638710399027)) (node (lf 680007) (lf 8707610875103090622472) (lf 680007) (lf 680007)) (lf 16577781943)) (node (node (lf 1368103) (lf 123155906297886) (lf 1368103) (lf 1368103)) (node (lf 69823350956087) (lf 936823495659749384) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305045) (lf 8781713106670514438158) (lf 15101305045) (lf 15101305045)) (lf 3252619)))) (node (node (node (node (lf 155659) (lf 3178773) (lf 155659) (lf 155659)) (node (lf 7046766631) (lf 13691617356) (lf 7046766631) (lf 7046766631)) (node (lf 140200551833759) (lf 950363984375562252) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843421) (lf 6936768495413189017636) (lf 1843421) (lf 1843421))) (node (node (lf 13490004101) (lf 3359055) (lf 13490004101) (lf 13490004101)) (node (lf 3288686607) (lf 837761893560287260) (lf 3288686607) (lf 3288686607)) (node (lf 128107132035269) (lf 950356289538883622) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047028777) (lf 8560145037491505184828) (lf 7047028777) (lf 7047028777))) (node (node (lf 14027202697) (lf 11274838056) (lf 14027202697) (lf 14027202697)) (node (lf 64325524299797) (lf 7379508369780556333096) (lf 64325524299797) (lf 64325524299797)) (node (lf 6510223439) (lf 1098994320172548156) (lf 6510223439) (lf 6510223439)) (lf 1657385143260282928)) (node (node (lf 10551960965571011592206) (lf 1144021519950659638) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 138001528610987) (lf 9298077847537477845046) (lf 138001528610987) (lf 138001528610987)) (node (lf 9076798002143725928598) (lf 8781695088973470040072) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 2072701))) (node (node (node (lf 1089541) (lf 3195173) (lf 1089541) (lf 1089541)) (node (lf 128104984289447) (lf 102266795671606) (lf 128104984289447) (lf 128104984289447)) (node (lf 12953559217) (lf 950350790370050062) (lf 12953559217) (lf 12953559217)) (node (lf 1990887) (lf 8781695104366632828964) (lf 1990887) (lf 1990887))) (node (node (lf 11476885643) (lf 3490139) (lf 11476885643) (lf 11476885643)) (node (lf 7449403407) (lf 837769590141796380) (lf 7449403407) (lf 7449403407)) (node (lf 15772278987) (lf 1004399485335765034) (lf 15772278987) (lf 15772278987)) (node (lf 16040943787) (lf 8781587032269226901566) (lf 16040943787) (lf 16040943787))) (node (node (lf 46731190509587) (lf 12886237248) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002857884217955877012) (lf 7822284270745919422504) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728595) (lf 1071972723750453328) (lf 1728595) (lf 1728595)) (lf 8389566517)) (node (node (lf 15033958558) (lf 1008922877850550356) (lf 15033958558) (lf 15033958558)) (node (lf 68723839311925) (lf 9298113881832055013440) (lf 68723839311925) (lf 68723839311925)) (node (lf 614427) (lf 8781442889593360089100) (lf 614427) (lf 614427)) (lf 139104664527037))) (node (node (node (lf 11074117765) (lf 3309875) (lf 11074117765) (lf 11074117765)) (node (lf 837764100167843978) (lf 139650460008506) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 117111747322053) (lf 1098994317085540366) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 8560136020396645777450) (lf 7852564549) (lf 7852564549))) (node (node (lf 13758734477) (lf 3375473) (lf 13758734477) (lf 13758734477)) (node (lf 92487031319406406334308386) (lf 1135030259721961500) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 130305886871693) (lf 950362887279837232) (lf 130305886871693) (lf 130305886871693)) (lf 139104127393965)) (node (node (lf 1237015) (lf 17046683683) (lf 1237015) (lf 1237015)) (node (lf 1107986125593821334) (lf 837769597792239670) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 119311307415701) (lf 7674485120582419595272) (lf 119311307415701) (lf 119311307415701)) (lf 9298262528114529304756)) (node (node (lf 95119098552453) (lf 16912449564) (lf 95119098552453) (lf 95119098552453)) (node (lf 139100905971885) (lf 950352988990685192) (lf 139100905971885) (lf 139100905971885)) (node (lf 2056347) (lf 6936768483318561112078) (lf 2056347) (lf 2056347)) (lf 17114603713))) (node (node (node (lf 10134610055) (lf 3375425) (lf 10134610055) (lf 10134610055)) (node (lf 97318390243469) (lf 138552156323916) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893181639) (lf 1004393987374891044) (lf 13893181639) (lf 13893181639)) (node (lf 7449927719) (lf 7674701315354766327856) (lf 7449927719) (lf 7449927719))) (node (node (lf 1171597) (lf 3416479) (lf 1171597) (lf 1171597)) (node (lf 1482805) (lf 6863008537417445982238) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929465358) (lf 950373882530496562) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 131407344877774)) (node (node (lf 3959644179) (lf 139651063988252) (lf 3959644179) (lf 3959644179)) (node (lf 33539064422427) (lf 8264979113515059462196) (lf 33539064422427) (lf 33539064422427)) (node (lf 974871) (lf 7231916385199915925512) (lf 974871) (lf 974871)) (lf 2056315)) (node (node (lf 127004935774343) (lf 98967321215016) (lf 127004935774343) (lf 127004935774343)) (node (lf 4228341815) (lf 1062965519663857672) (lf 4228341815) (lf 4228341815)) (node (lf 16980353237) (lf 9002749779680795328532) (lf 16980353237) (lf 16980353237)) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3375389) (lf 1204357) (lf 1204357)) (node (lf 57727649128485) (lf 16912842876) (lf 57727649128485) (lf 57727649128485)) (node (lf 1144019871287656606) (lf 1004417075508805644) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 876647) (lf 8707655926492527198244) (lf 876647) (lf 876647))) (node (node (lf 1138699) (lf 3490127) (lf 1138699) (lf 1138699)) (node (lf 7449485351) (lf 954855485616750620) (lf 7449485351) (lf 7449485351)) (node (lf 128107132035209) (lf 1004406082137194534) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108541542568) (lf 7674728343549600366652) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 3422724115) (lf 12080930868) (lf 3422724115) (lf 3422724115)) (node (lf 134702859460787) (lf 7527091329569755938856) (lf 134702859460787) (lf 134702859460787)) (node (lf 6510223433) (lf 1071972722542493758) (lf 6510223433) (lf 6510223433)) (lf 7852679219)) (node (node (lf 86441664369572064459407374) (lf 954870336271843392) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224227824150620029098) (lf 8265006138411358617658) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 729173) (lf 6493920523659648335884) (lf 729173) (lf 729173)) (lf 14020088513050675347516))) (node (node (node (lf 4630585349) (lf 3326245) (lf 4630585349) (lf 4630585349)) (node (lf 128104447385737) (lf 113261912113206) (lf 128104447385737) (lf 128104447385737)) (node (lf 565315) (lf 950356287928270862) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 7674638259462424887334) (lf 1925315) (lf 1925315))) (node (node (lf 42333143932939) (lf 3440993) (lf 42333143932939) (lf 42333143932939)) (node (lf 401449) (lf 1135009369000722460) (lf 401449) (lf 401449)) (node (lf 59928820162635) (lf 1004407181917274154) (lf 59928820162635) (lf 59928820162635)) (node (lf 1941613) (lf 8707908152260916215888) (lf 1941613) (lf 1941613))) (node (node (lf 10182836931262867980292) (lf 13690830883) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3691405351) (lf 8265042157312772997160) (lf 3691405351) (lf 3691405351)) (node (lf 1745107) (lf 1062977070374420584) (lf 1745107) (lf 1745107)) (lf 112434676543674628493180980)) (node (node (lf 417827) (lf 10603446300) (lf 417827) (lf 417827)) (node (lf 11658900736126696767540) (lf 8265060189303468556360) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1810643) (lf 8781505939988143390732) (lf 1810643) (lf 1810643)) (lf 14093884496544902398014))) (node (node (node (lf 13221798021) (lf 3211577) (lf 13221798021) (lf 13221798021)) (node (lf 1053944578863022218) (lf 116561118134336) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 117111478853765) (lf 950356288330924052) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443580645) (lf 8560145027595900534826) (lf 16443580645) (lf 16443580645))) (node (node (lf 5301723147) (lf 3506545) (lf 5301723147) (lf 5301723147)) (node (lf 100617462112403) (lf 7084306415907579953182) (lf 100617462112403) (lf 100617462112403)) (node (lf 130305886822541) (lf 950367285326413872) (lf 130305886822541) (lf 130305886822541)) (lf 1135037413930401964)) (node (node (lf 3691175943) (lf 11544059932) (lf 3691175943) (lf 3691175943)) (node (lf 4362526761) (lf 1144014372453990454) (lf 4362526761) (lf 4362526761)) (node (lf 9003002018649834406084) (lf 6493992579054663139336) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1040503)) (node (node (lf 99517413499013) (lf 98966650126366) (lf 99517413499013) (lf 99517413499013)) (node (lf 1135011022429913260) (lf 950357387037261832) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 8389402717) (lf 7010609502809062080526) (lf 8389402717) (lf 8389402717)) (lf 139654889996480))) (node (node (node (lf 13356032135) (lf 3522881) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577741) (lf 138552290541646) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893165191) (lf 950357388916310052) (lf 13893165191) (lf 13893165191)) (node (lf 15638257831) (lf 9002866888664269963312) (lf 15638257831) (lf 15638257831))) (node (node (lf 11879440521) (lf 3539325) (lf 11879440521) (lf 11879440521)) (node (lf 7852171315) (lf 7084387480700872769566) (lf 7852171315) (lf 7852171315)) (node (lf 131405532717199) (lf 1071972721737187378) (lf 131405532717199) (lf 131405532717199)) (lf 7449976937)) (node (node (lf 12550627475) (lf 1144021518340046878) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550665770) (lf 7822284277342989189172) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1777863) (lf 7231970428395444469768) (lf 1777863) (lf 1777863)) (lf 8255332411)) (node (node (lf 1035920284480454790) (lf 109962437656616) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8523341883) (lf 1004380791624548364) (lf 8523341883) (lf 8523341883)) (node (lf 1040479) (lf 9002857866071852417044) (lf 1040479) (lf 1040479)) (lf 3211529)))) (node (node (node (node (lf 1204359) (lf 3522845) (lf 1204359) (lf 1204359)) (node (lf 3288670217) (lf 105565196386356) (lf 3288670217) (lf 3288670217)) (node (lf 35738356260913) (lf 1062972117002059788) (lf 35738356260913) (lf 35738356260913)) (node (lf 942147) (lf 8560136017098110894116) (lf 942147) (lf 942147))) (node (node (lf 5033517067) (lf 3473749) (lf 5033517067) (lf 5033517067)) (node (lf 4228210727) (lf 109962706092060) (lf 4228210727) (lf 4228210727)) (node (lf 8560262138234951729288) (lf 950373881725190182) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1925227) (lf 8707800054874742849596) (lf 1925227) (lf 1925227))) (node (node (lf 10403094675) (lf 12215148598) (lf 10403094675) (lf 10403094675)) (node (lf 103915996881045) (lf 9371765736944066543656) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709085573321) (lf 1044951125180874820) (lf 123709085573321) (lf 123709085573321)) (lf 16846332147)) (node (node (lf 12819095703) (lf 918844288233209928) (lf 12819095703) (lf 12819095703)) (node (lf 9224227823600260169882) (lf 9371954898024021098554) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101272277) (lf 8707610877302113878028) (lf 15101272277) (lf 15101272277)) (lf 16980599029))) (node (node (node (lf 2483200005) (lf 3162411) (lf 2483200005) (lf 2483200005)) (node (lf 1044931881915957384) (lf 139650191573046) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1663171) (lf 950363984509779982) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 8707709970787567370278) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1207006483456303114) (lf 3539297) (lf 1207006483456303114) (lf 1207006483456303114)) (node (lf 11879686313) (lf 1008911876090232860) (lf 11879686313) (lf 11879686313)) (node (lf 59928820162629) (lf 1044957720505810986) (lf 59928820162629) (lf 59928820162629)) (node (lf 8389501005) (lf 8781713156148537688168) (lf 8389501005) (lf 8389501005))) (node (node (lf 117110136283283) (lf 14228414548) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015642841255) (lf 9371873823335123632168) (lf 105015642841255) (lf 105015642841255)) (node (lf 1744981) (lf 1071986467847127148) (lf 1744981) (lf 1744981)) (lf 139104664461525)) (node (node (lf 1466531) (lf 12214255644) (lf 1466531) (lf 1466531)) (node (lf 106115557187757) (lf 116010288668720) (lf 106115557187757) (lf 106115557187757)) (node (lf 1827019) (lf 8781713105571002810380) (lf 1827019) (lf 1827019)) (lf 17114816751))) (node (node (node (lf 2617319431) (lf 3391803) (lf 2617319431) (lf 2617319431)) (node (lf 130304007577771) (lf 113263120072776) (lf 130304007577771) (lf 130304007577771)) (node (lf 7822338331541218279556) (lf 950363984912433172) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676933) (lf 7674647272159237783600) (lf 15906676933) (lf 15906676933))) (node (node (lf 5301854223) (lf 3408249) (lf 5301854223) (lf 5301854223)) (node (lf 102816619585683) (lf 9371702681051725103134) (lf 102816619585683) (lf 102816619585683)) (node (lf 8707800064226900869260) (lf 1062965522348212272) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8523735119)) (node (node (lf 12282224791) (lf 107215269134364) (lf 12282224791) (lf 12282224791)) (node (lf 434217) (lf 918839888643194944) (lf 434217) (lf 434217)) (node (lf 9003002017000365523092) (lf 8781388844198808289288) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114783987)) (node (node (lf 8412526040113757855906) (lf 109961766567966) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 35738356244511) (lf 1004407179635572744) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241820701) (lf 8707718964792682594318) (lf 6241820701) (lf 6241820701)) (lf 3187075))) (node (node (node (lf 9740205152082650513412) (lf 3227973) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 6936768500368374268044) (lf 139652204838996) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535120437257) (lf 950373881590972452) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 8707800048277673082928) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155209) (lf 3441023) (lf 1155209) (lf 1155209)) (node (lf 4094074917) (lf 7527136360068471586846) (lf 4094074917) (lf 4094074917)) (node (lf 8781650092566125265038) (lf 950367286131720252) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 7449944113)) (node (node (lf 33537050976269) (lf 112161730093132) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124557991190806554) (lf 9298077846437966217268) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2023635) (lf 7674701293364533772296) (lf 2023635) (lf 2023635)) (lf 16980599019)) (node (node (lf 26940786663461) (lf 123156577386536) (lf 26940786663461) (lf 26940786663461)) (node (lf 69823216672799) (lf 1004393985764278284) (lf 69823216672799) (lf 69823216672799)) (node (lf 2089183) (lf 8781713109969049321492) (lf 2089183) (lf 2089183)) (lf 3178765))))) (node (node (node (node (node (lf 155653) (lf 3326221) (lf 155653) (lf 155653)) (node (lf 26940786663433) (lf 12483657786) (lf 26940786663433) (lf 26940786663433)) (node (lf 105015911309471) (lf 950357387305697292) (lf 105015911309471) (lf 105015911309471)) (node (lf 1585320401457348696) (lf 8707610890496253411364) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 13490004103) (lf 3457353) (lf 13490004103) (lf 13490004103)) (node (lf 8707709976289488437388) (lf 1144001175226662940) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912455614661) (lf 1071979317867429924) (lf 114912455614661) (lf 114912455614661)) (node (lf 860233) (lf 8781713125362212110384) (lf 860233) (lf 860233))) (node (node (lf 14027202701) (lf 1597468) (lf 14027202701) (lf 14027202701)) (node (lf 7852171285) (lf 9371954882630858309662) (lf 7852171285) (lf 7852171285)) (node (lf 5436465229) (lf 1062965523153518652) (lf 5436465229) (lf 5436465229)) (lf 7047094321)) (node (node (lf 10478164998020038606860) (lf 1144021519816441908) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 105015911276699) (lf 7527136373262611120182) (lf 105015911276699) (lf 105015911276699)) (node (lf 2023623) (lf 8781587002582412951560) (lf 2023623) (lf 2023623)) (lf 16846315707))) (node (node (node (lf 1335443) (lf 3490079) (lf 1335443) (lf 1335443)) (node (lf 92919941079177) (lf 123157382692916) (lf 92919941079177) (lf 92919941079177)) (node (lf 12953575613) (lf 950340894765252622) (lf 12953575613) (lf 12953575613)) (node (lf 1876163) (lf 8707800041680603316260) (lf 1876163) (lf 1876163))) (node (node (lf 10403045515) (lf 3359067) (lf 10403045515) (lf 10403045515)) (node (lf 7449436175) (lf 837768490630152220) (lf 7449436175) (lf 7449436175)) (node (lf 13893214411) (lf 1071979318001647654) (lf 13893214411) (lf 13893214411)) (node (lf 15906726059) (lf 8781713131959281877052) (lf 15906726059) (lf 15906726059))) (node (node (lf 7748434236364146507923) (lf 12482797626) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098981675319574692) (lf 9297996775047603634216) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15101206733) (lf 1044951125986181200) (lf 15101206733) (lf 15101206733)) (lf 8389566579)) (node (node (lf 1843359) (lf 1144026468625399884) (lf 1843359) (lf 1843359)) (node (lf 68723570860085) (lf 9298086860234290741312) (lf 68723570860085) (lf 68723570860085)) (node (lf 761883) (lf 7674638245168773726220) (lf 761883) (lf 761883)) (lf 16980549821))) (node (node (node (lf 11074084997) (lf 3195187) (lf 11074084997) (lf 11074084997)) (node (lf 129205167038635) (lf 116560715481146) (lf 129205167038635) (lf 129205167038635)) (node (lf 97926681079912863791333380) (lf 1062972117136277518) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 8781695105466144456742) (lf 7852630117) (lf 7852630117))) (node (node (lf 112711552835723) (lf 3244397) (lf 112711552835723) (lf 112711552835723)) (node (lf 32439284441139) (lf 1008919572671741980) (lf 32439284441139) (lf 32439284441139)) (node (lf 100344827939109294114947140) (lf 1098994318964588586) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 139104127590605)) (node (node (lf 954862087049461892) (lf 16912769148) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 855784546461073558) (lf 918833291573428276) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 102762089264516544363790356) (lf 7674476113383164837896) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1135041812513980596)) (node (node (lf 88255274414891845003001860) (lf 13825064988) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115557138605) (lf 950340894362599432) (lf 106115557138605) (lf 106115557138605)) (node (lf 1728667) (lf 6936723447322287325198) (lf 1728667) (lf 1728667)) (lf 9408965512754617893054))) (node (node (node (lf 10134560903) (lf 3277117) (lf 10134560903) (lf 10134560903)) (node (lf 130304812884139) (lf 113263388508236) (lf 130304812884139) (lf 130304812884139)) (node (lf 5302198343) (lf 1071972719723921428) (lf 5302198343) (lf 5302198343)) (node (lf 1892455) (lf 8707709976285125509168) (lf 1892455) (lf 1892455))) (node (node (lf 13892837519) (lf 3219847) (lf 13892837519) (lf 13892837519)) (node (lf 8929043885775664726162) (lf 6715425577628246376478) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 43435743043599) (lf 950362887414054962) (lf 43435743043599) (lf 43435743043599)) (lf 140203773452495)) (node (node (lf 3959660571) (lf 116561319460892) (lf 3959660571) (lf 3959660571)) (node (lf 34638710399019) (lf 6863008549512073887796) (lf 34638710399019) (lf 34638710399019)) (node (lf 679959) (lf 8781397851398063046664) (lf 679959) (lf 679959)) (lf 1144050111280365750)) (node (node (lf 88859811120682653817520134) (lf 138549069316126) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592287) (lf 1004417075240370184) (lf 4362592287) (lf 4362592287)) (node (lf 15101305037) (lf 9003074035555431710734) (lf 15101305037) (lf 15101305037)) (lf 3260675)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227925) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 13825835086) (lf 57727112241161) (lf 57727112241161)) (node (lf 864796144299327646) (lf 1004407179904008204) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1843417) (lf 7231916400593078714404) (lf 1843417) (lf 1843417))) (node (node (lf 110512261111941) (lf 3408207) (lf 110512261111941) (lf 110512261111941)) (node (lf 7449485355) (lf 864783491727163420) (lf 7449485355) (lf 7449485355)) (node (lf 114912455598217) (lf 1004399485067329574) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108608430249) (lf 8707718990081450033212) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1712305) (lf 13087604776) (lf 1712305) (lf 1712305)) (node (lf 64324987297813) (lf 7822230227550390878248) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395977) (lf 950373883335802942) (lf 53331750395977) (lf 53331750395977)) (lf 1657385142991847472)) (node (node (lf 10551960982613777399830) (lf 900827140743299136) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 102816351084699) (lf 9371873831031705026614) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777753) (lf 8781713103371979554824) (lf 1777753) (lf 1777753)) (lf 68727732019261))) (node (node (node (lf 872488965) (lf 3227941) (lf 872488965) (lf 872488965)) (node (lf 128104447402121) (lf 105565330604086) (lf 128104447402121) (lf 128104447402121)) (node (lf 12953559217) (lf 1004393985898496014) (lf 12953559217) (lf 12953559217)) (node (lf 1892547) (lf 8781713118765142343716) (lf 1892547) (lf 1892547))) (node (node (lf 13624500363) (lf 3318163) (lf 13624500363) (lf 13624500363)) (node (lf 7449600015) (lf 954863182198259740) (lf 7449600015) (lf 7449600015)) (node (lf 13893197963) (lf 950357389318963242) (lf 13893197963) (lf 13893197963)) (node (lf 16846250155) (lf 9002947964452679057476) (lf 16846250155) (lf 16846250155))) (node (node (lf 29139004465157) (lf 12885450816) (lf 29139004465157) (lf 29139004465157)) (node (lf 1098981675319459988) (lf 8265006128515753967656) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 696403) (lf 1071979320820219984) (lf 696403) (lf 696403)) (lf 7852564533)) (node (node (lf 303139) (lf 1135023667417153620) (lf 303139) (lf 303139)) (node (lf 68723839311901) (lf 9298167925027583557696) (lf 68723839311901) (lf 68723839311901)) (node (lf 1007643) (lf 9002803818478277361676) (lf 1007643) (lf 1007643)) (lf 9335178535360133824700))) (node (node (node (lf 13221601413) (lf 3359031) (lf 13221601413) (lf 13221601413)) (node (lf 1053944578930204834) (lf 109964048269376) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 125907840344261) (lf 950349691261059092) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564517) (lf 8707709972986590625834) (lf 7852564517) (lf 7852564517))) (node (node (lf 918828891447050372) (lf 3408241) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 92487031301390908245950482) (lf 1144037459110920220) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130306155323589) (lf 1004406082808283184) (lf 130306155323589) (lf 130306155323589)) (lf 1135037413930598604)) (node (node (lf 2080563219) (lf 17046683715) (lf 2080563219) (lf 2080563219)) (node (lf 1107989974220062870) (lf 864791195556511798) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 121510330671253) (lf 8707502788712033533960) (lf 121510330671253) (lf 121510330671253)) (lf 1135041811574325428)) (node (node (lf 125905692598437) (lf 17046683676) (lf 125905692598437) (lf 125905692598437)) (node (lf 9298023808194401697964) (lf 1004396184519131144) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9224371956932425629850) (lf 7231916388498450808846) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 16980385985))) (node (node (node (lf 11208351879) (lf 3408193) (lf 11208351879) (lf 11208351879)) (node (lf 130304007577765) (lf 139651667968076) (lf 130304007577765) (lf 130304007577765)) (node (lf 15503794375) (lf 950352990869733412) (lf 15503794375) (lf 15503794375)) (node (lf 16040927463) (lf 8560145030894435418160) (lf 16040927463) (lf 16040927463))) (node (node (lf 11879440525) (lf 3441021) (lf 11879440525) (lf 11879440525)) (node (lf 4094074931) (lf 7084369466302363254814) (lf 4094074931) (lf 4094074931)) (node (lf 100949364644900102929432590) (lf 1044951123972915250) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 139654017663182)) (node (node (lf 10671579283) (lf 878307491057238046) (lf 10671579283) (lf 10671579283)) (node (lf 67624059232299) (lf 9297996781644673400884) (lf 67624059232299) (lf 67624059232299)) (node (lf 103367511432038938879508502) (lf 7674638242969750470664) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8523849851)) (node (node (lf 127005875298439) (lf 100066832859176) (lf 127005875298439) (lf 127005875298439)) (node (lf 34638576148511) (lf 1071972718918615048) (lf 34638576148511) (lf 34638576148511)) (node (lf 16980353229) (lf 7674638249566820237332) (lf 16980353229) (lf 16980353229)) (lf 3514795)))) (node (node (node (node (lf 1335429) (lf 3391773) (lf 1335429) (lf 1335429)) (node (lf 2751766537) (lf 17047060606) (lf 2751766537) (lf 2751766537)) (node (lf 1144019321196298398) (lf 1044951121422778380) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 942183) (lf 9002803831672416895012) (lf 942183) (lf 942183))) (node (node (lf 1006739467) (lf 3375445) (lf 1006739467) (lf 1006739467)) (node (lf 4228259855) (lf 1134999473395925020) (lf 4228259855) (lf 4228259855)) (node (lf 8560262142083443769540) (lf 950363986120392742) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1049465172316979368) (lf 8560172059089269456956) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3422740499) (lf 12080144436) (lf 3422740499) (lf 3422740499)) (node (lf 99517816152213) (lf 7600878305864728363048) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912858317001) (lf 1071979319612260414) (lf 114912858317001) (lf 114912858317001)) (lf 7986896947)) (node (node (lf 10671579287) (lf 1008913531800387648) (lf 10671579287) (lf 10671579287)) (node (lf 9224227824150620029082) (lf 9298023806540972556346) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510288969) (lf 6493992581253686394892) (lf 6510288969) (lf 6510288969)) (lf 14020088513050675216444))) (node (node (node (lf 1409392645) (lf 3162407) (lf 1409392645) (lf 1409392645)) (node (lf 792726454291169416) (lf 116560447045686) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 614467) (lf 1004399483456716814) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 8560081975002093977638) (lf 1925283) (lf 1925283))) (node (node (lf 42333143932933) (lf 3473761) (lf 42333143932933) (lf 42333143932933)) (node (lf 532529) (lf 1144016568389681180) (lf 532529) (lf 532529)) (node (lf 59928551710789) (lf 950367284923760682) (lf 59928551710789) (lf 59928551710789)) (node (lf 8389501035) (lf 8781695128555888640080) (lf 8389501035) (lf 8389501035))) (node (node (lf 10182981059645083369476) (lf 13690830915) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 7986405427) (lf 7822338313941447966760) (lf 7986405427) (lf 7986405427)) (node (lf 1728707) (lf 1071984268823871592) (lf 1728707) (lf 1728707)) (lf 139104664576213)) (node (node (lf 1351843) (lf 11274616860) (lf 1351843) (lf 1351843)) (node (lf 11658900734477227950108) (lf 7822347338732888768584) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1810635) (lf 9002866868873060663308) (lf 1810635) (lf 1810635)) (lf 14093884496544365527102))) (node (node (node (lf 7231862348606289805445) (lf 3277113) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318390292645) (lf 123158187999296) (lf 97318390292645) (lf 97318390292645)) (node (lf 125908377247941) (lf 1004399483859370004) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 8560226092389193351210) (lf 15638241477) (lf 15638241477))) (node (node (lf 2080497671) (lf 3277173) (lf 2080497671) (lf 2080497671)) (node (lf 133602945179827) (lf 7600815249972386922526) (lf 133602945179827) (lf 133602945179827)) (node (lf 130306960629901) (lf 950373882396278832) (lf 130306960629901) (lf 130306960629901)) (lf 9298226494919463764140)) (node (node (lf 10671546515) (lf 98966985670684) (lf 10671546515) (lf 10671546515)) (node (lf 532535) (lf 864793394579767354) (lf 532535) (lf 532535)) (node (lf 8117540287063797563540) (lf 7674584199774221926408) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 974951)) (node (node (lf 125906229502117) (lf 100066161770526) (lf 125906229502117) (lf 125906229502117)) (node (lf 1135012671898681516) (lf 950362884595482632) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6510321693) (lf 8560136005003482988558) (lf 6510321693) (lf 6510321693)) (lf 17047486656))) (node (node (node (lf 7305658333200028598407) (lf 3547567) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103915460010125) (lf 139651802185806) (lf 103915460010125) (lf 103915460010125)) (node (lf 8486430125394151096454) (lf 950362886474530852) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911047) (lf 7674728336952530599984) (lf 16040911047) (lf 16040911047))) (node (node (lf 14026924169) (lf 3359103) (lf 14026924169) (lf 14026924169)) (node (lf 33538661834773) (lf 8264979101420431556638) (lf 33538661834773) (lf 33538661834773)) (node (lf 8781650092566125297862) (lf 1071979318806954034) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7449976913)) (node (node (lf 12550627467) (lf 878301994170105896) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 8265006135112823734324) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023641) (lf 7674692286165279014920) (lf 2023641) (lf 2023641)) (lf 8255266875)) (node (node (lf 8486322021408760414342) (lf 112161460944936) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 69823216705567) (lf 950340894631034892) (lf 69823216705567) (lf 69823216705567)) (node (lf 778271) (lf 8781505944386189901844) (lf 778271) (lf 778271)) (lf 3227913)))) (node (node (node (node (lf 1597575) (lf 3359007) (lf 1597575) (lf 1597575)) (node (lf 7046832169) (lf 109963242962996) (lf 7046832169) (lf 7046832169)) (node (lf 4362592305) (lf 1071972719187050508) (lf 4362592305) (lf 4362592305)) (node (lf 106994141370981130044981282) (lf 8707709969688055742500) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9597722763) (lf 3490133) (lf 9597722763) (lf 9597722763)) (node (lf 2886000655) (lf 112161729380380) (lf 2886000655) (lf 2886000655)) (node (lf 8560262142083443769480) (lf 1044951123167608870) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315742763) (lf 8781587031169715273788) (lf 7315742763) (lf 7315742763))) (node (node (lf 12013707411) (lf 12214362166) (lf 12013707411) (lf 12013707411)) (node (lf 134702859460773) (lf 7084387486198430908456) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027448521) (lf 1062965523690389572) (lf 14027448521) (lf 14027448521)) (lf 16443662515)) (node (node (lf 12819095695) (lf 954873085252239432) (lf 12819095695) (lf 12819095695)) (node (lf 1548349) (lf 7822338327135587500096) (lf 1548349) (lf 1548349)) (node (lf 14564368585) (lf 9002776796880513089548) (lf 14564368585) (lf 14564368585)) (lf 16980599021))) (node (node (node (lf 4630683653) (lf 3244331) (lf 4630683653) (lf 4630683653)) (node (lf 1044931881915941000) (lf 105565599039546) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1613893) (lf 1004407180038225934) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 8707745999584586399782) (lf 1876069) (lf 1876069))) (node (node (lf 9887797112474035109892) (lf 3228003) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12953460909) (lf 1135012667535654940) (lf 12953460909) (lf 12953460909)) (node (lf 44535388872717) (lf 1062965521945559082) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429788191944845590604) (lf 9003083094431732973676) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 117110136283269) (lf 14228676692) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015642841239) (lf 9298167911833444024360) (lf 105015642841239) (lf 105015642841239)) (node (lf 48933972254741) (lf 1071986468652433516) (lf 48933972254741) (lf 48933972254741)) (lf 139104664461493)) (node (node (lf 1351717) (lf 12482723868) (lf 1351717) (lf 1351717)) (node (lf 139101174472891) (lf 950336496316022792) (lf 139101174472891) (lf 139101174472891)) (node (lf 2056415) (lf 8707529813608332689422) (lf 2056415) (lf 2056415)) (lf 17114816703))) (node (node (node (lf 1543626759) (lf 3506491) (lf 1543626759) (lf 1543626759)) (node (lf 103915460059301) (lf 116561655005256) (lf 103915460059301) (lf 103915460059301)) (node (lf 8412634141899923931268) (lf 950367283447365652) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 7010609521500759752752) (lf 15906676901) (lf 15906676901))) (node (node (lf 9961593097067773902854) (lf 3424633) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 133603213631667) (lf 819749700785061918) (lf 133603213631667) (lf 133603213631667)) (node (lf 8707854109071898132620) (lf 1062972119417978928) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1040495)) (node (node (lf 12282159239) (lf 109964249595932) (lf 12282159239) (lf 12282159239)) (node (lf 532521) (lf 1144019870012129344) (lf 532521) (lf 532521)) (node (lf 729159) (lf 6494001586253917896712) (lf 729159) (lf 729159)) (lf 16577880247)) (node (node (lf 8412490009117514285188) (lf 112160789856286) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823350956091) (lf 950367282642059272) (lf 69823350956091) (lf 69823350956091)) (node (lf 8389369933) (lf 8707745986390446866446) (lf 8389369933) (lf 8389369933)) (lf 3195139))) (node (node (node (lf 9740205152082650513412) (lf 3260741) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8707709976289488486564) (lf 138553498501216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729259970569) (lf 1044951123033391140) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 8781587024572645507120) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11879424137) (lf 3473791) (lf 11879424137) (lf 11879424137)) (node (lf 4094074901) (lf 8265006123018195828766) (lf 4094074901) (lf 4094074901)) (node (lf 8781650092016033906830) (lf 950373883201585212) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7449747505)) (node (node (lf 51131384569869) (lf 864790095440904244) (lf 51131384569869) (lf 51131384569869)) (node (lf 105016045559987) (lf 9298167918430513791028) (lf 105016045559987) (lf 105016045559987)) (node (lf 1728663) (lf 7674728314962298044424) (lf 1728663) (lf 1728663)) (lf 16980598971)) (node (node (lf 2751782949) (lf 138549740404776) (lf 2751782949) (lf 2751782949)) (node (lf 8523341855) (lf 950352989259120652) (lf 8523341855) (lf 8523341855)) (node (lf 1826975) (lf 6494001601647080685604) (lf 1826975) (lf 1826975)) (lf 3195149))))) (node (node (node (node (node (lf 90119) (lf 3162383) (lf 90119) (lf 90119)) (node (lf 57727649128487) (lf 12886310976) (lf 57727649128487) (lf 57727649128487)) (node (lf 140200551866551) (lf 950362884863918092) (lf 140200551866551) (lf 140200551866551)) (node (lf 1585320401457348688) (lf 8781397866791225835556) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 110512261111943) (lf 3391821) (lf 110512261111943) (lf 110512261111943)) (node (lf 3288686631) (lf 810740295393411100) (lf 3288686631) (lf 3288686631)) (node (lf 128106595147973) (lf 950352991003951142) (lf 128106595147973) (lf 128106595147973)) (node (lf 860201) (lf 9002857882564526833714) (lf 860201) (lf 860201))) (node (node (lf 1450121) (lf 10940039198) (lf 1450121) (lf 1450121)) (node (lf 33538661720085) (lf 918828893258481704) (lf 33538661720085) (lf 33538661720085)) (node (lf 53331750412361) (lf 1062972120223285308) (lf 53331750412361) (lf 53331750412361)) (lf 1657385143260479568)) (node (node (lf 10478164998020038557708) (lf 878307492667850806) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 138001528610995) (lf 9298023804341949300790) (lf 138001528610995) (lf 138001528610995)) (node (lf 1630359) (lf 9002947931467330224136) (lf 1630359) (lf 1630359)) (lf 16846250171))) (node (node (node (lf 1597587) (lf 3522847) (lf 1597587) (lf 1597587)) (node (lf 128104447402149) (lf 138550545711156) (lf 128104447402149) (lf 128104447402149)) (node (lf 12953575601) (lf 950349690858405902) (lf 12953575601) (lf 12953575601)) (node (lf 1876131) (lf 8781587017975575740452) (lf 1876131) (lf 1876131))) (node (node (lf 11476787339) (lf 3391835) (lf 11476787339) (lf 11476787339)) (node (lf 4228177935) (lf 864790088797028380) (lf 4228177935) (lf 4228177935)) (node (lf 15772262603) (lf 1098994318696153126) (lf 15772262603) (lf 15772262603)) (node (lf 16846282987) (lf 9003074060844199149628) (lf 16846282987) (lf 16846282987))) (node (node (lf 1220629) (lf 13087752250) (lf 1220629) (lf 1220629)) (node (lf 1098981675319574676) (lf 9371783751342576058408) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 15101206729) (lf 1062965524495695952) (lf 15101206729) (lf 15101206729)) (lf 8389566565)) (node (node (lf 15101075615) (lf 1008919579315667022) (lf 15101075615) (lf 15101075615)) (node (lf 68723570860061) (lf 9371873836529263165504) (lf 68723570860061) (lf 68723570860061)) (node (lf 1007699) (lf 8560081960708442816524) (lf 1007699) (lf 1007699)) (lf 16980484317))) (node (node (node (lf 13221568645) (lf 3227955) (lf 13221568645) (lf 13221568645)) (node (lf 129204227498123) (lf 123157785346106) (lf 129204227498123) (lf 129204227498123)) (node (lf 97926681115941660810297348) (lf 1071972719321268238) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 6936768498711723900970) (lf 7315693637) (lf 7315693637))) (node (node (lf 11610988677) (lf 3309933) (lf 11610988677) (lf 11610988677)) (node (lf 32439284424723) (lf 1144027563506122780) (lf 32439284424723) (lf 32439284424723)) (node (lf 100344827939109294114947084) (lf 950357389721616432) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104127590573)) (node (node (lf 954862087049461892) (lf 16912449603) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1107989974220161190) (lf 1135006073687605300) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 102762974726248130400632852) (lf 8707493781512778776584) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1135041812513849524)) (node (node (lf 10773348927598900822020) (lf 14227767324) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 139101174472885) (lf 1004392885984198664) (lf 139101174472885) (lf 139101174472885)) (node (lf 2056395) (lf 6936741461720796839950) (lf 2056395) (lf 2056395)) (lf 17114833121))) (node (node (node (lf 11208302727) (lf 3309885) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125901) (lf 116561923440716) (lf 130303739125901) (lf 130303739125901)) (node (lf 6912860231) (lf 1098994317488193556) (lf 6912860231) (lf 6912860231)) (node (lf 7047274567) (lf 8781496952580097933360) (lf 7047274567) (lf 7047274567))) (node (node (lf 927828394254614662) (lf 3375485) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 8929061900174174208146) (lf 6862999530218191224862) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 100949364644900102929465414) (lf 950363986925699122) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1144045712696983758)) (node (node (lf 2080595987) (lf 123158389325852) (lf 2080595987) (lf 2080595987)) (node (lf 67624193466427) (lf 7084369478396991160372) (lf 67624193466427) (lf 67624193466427)) (node (lf 974919) (lf 7674611221371986198536) (lf 974919) (lf 974919)) (lf 958569)) (node (node (lf 100616656707719) (lf 139648580960286) (lf 100616656707719) (lf 100616656707719)) (node (lf 8523358271) (lf 1044951121154342920) (lf 8523358271) (lf 8523358271)) (node (lf 16980386013) (lf 6493992585651732906004) (lf 16980386013) (lf 16980386013)) (lf 3285391)))) (node (node (node (node (lf 1106053) (lf 3277077) (lf 1106053) (lf 1106053)) (node (lf 3288670245) (lf 14228488276) (lf 3288670245) (lf 3288670245)) (node (lf 1144019871287689398) (lf 950367282910494732) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1843409) (lf 7674638258362913259556) (lf 1843409) (lf 1843409))) (node (node (lf 13490266249) (lf 3440975) (lf 13490266249) (lf 13490266249)) (node (lf 4228259879) (lf 918826688060915740) (lf 4228259879) (lf 4228259879)) (node (lf 128107668906181) (lf 950357389050527782) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108474212521) (lf 8781505966376422457404) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 936845489046913160) (lf 1597612) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 103915996995749) (lf 6863008542915004121128) (lf 103915996995749) (lf 103915996995749)) (node (lf 5436448841) (lf 1044957721847988286) (lf 5436448841) (lf 5436448841)) (lf 1657384043480219696)) (node (node (lf 10551960982613777399822) (lf 918839888039215168) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 138001260109995) (lf 7527136375461634375738) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510288981) (lf 6493893502061884063756) (lf 6510288981) (lf 6510288981)) (lf 68727329366077))) (node (node (node (lf 1409359877) (lf 3260709) (lf 1409359877) (lf 1409359877)) (node (lf 97318121808009) (lf 109963377180726) (lf 97318121808009) (lf 97318121808009)) (node (lf 1581245) (lf 950352989393338382) (lf 1581245) (lf 1581245)) (node (lf 1892515) (lf 6936741474914936373286) (lf 1892515) (lf 1892515))) (node (node (lf 7453250302387237781643) (lf 3375457) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1450033) (lf 864793387331960860) (lf 1450033) (lf 1450033)) (node (lf 8634004080183119200394) (lf 950362886877184042) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772246187) (lf 9003056050843736145988) (lf 15772246187) (lf 15772246187))) (node (node (lf 46731190509573) (lf 13087801408) (lf 46731190509573) (lf 46731190509573)) (node (lf 1499191) (lf 9298023796645367906344) (lf 1499191) (lf 1499191)) (node (lf 680003) (lf 1098994321514725456) (lf 680003) (lf 680003)) (lf 7852433461)) (node (node (lf 319523) (lf 1144030866671910996) (lf 319523) (lf 319523)) (node (lf 68723570810909) (lf 9372081002112122585152) (lf 68723570810909) (lf 68723570810909)) (node (lf 104576584825608356753915930) (lf 9002812825677532119052) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2089087))) (node (node (node (lf 11074183301) (lf 3424567) (lf 11074183301) (lf 11074183301)) (node (lf 1053936882281627786) (lf 112163071557696) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 112713432342661) (lf 950350790772703252) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 8781496949281563050026) (lf 6778560549) (lf 6778560549))) (node (node (lf 1171471) (lf 3457393) (lf 1171471) (lf 1171471)) (node (lf 92487031319405306755432466) (lf 6715371534432717832222) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 114912724033677) (lf 855780691794182192) (lf 114912724033677) (lf 114912724033677)) (lf 1135037413930598572)) (node (node (lf 2080563207) (lf 17047249022) (lf 2080563207) (lf 2080563207)) (node (lf 9076653868811560468630) (lf 918834391085056054) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134705007206549) (lf 7674512142180183867400) (lf 134705007206549) (lf 134705007206549)) (lf 2023543)) (node (node (lf 99517145063557) (lf 92369580261406) (lf 99517145063557) (lf 99517145063557)) (node (lf 1135012671898730676) (lf 950356287525617672) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 6510321749) (lf 7674638246268285353998) (lf 6510321749) (lf 6510321749)) (lf 17047716064))) (node (node (node (lf 13355835527) (lf 3440961) (lf 13355835527) (lf 13355835527)) (node (lf 103915728511117) (lf 116562057658446) (lf 103915728511117) (lf 103915728511117)) (node (lf 13490512007) (lf 1004396186398179364) (lf 13490512007) (lf 13490512007)) (node (lf 16577798375) (lf 8707718983484380266544) (lf 16577798375) (lf 16577798375))) (node (node (lf 14026924173) (lf 3473789) (lf 14026924173) (lf 14026924173)) (node (lf 3557187621) (lf 7600878300367170224158) (lf 3557187621) (lf 3557187621)) (node (lf 100949364644899552838074382) (lf 1044957721042681906) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 139654017630414)) (node (node (lf 10671579275) (lf 900827138461597726) (lf 10671579275) (lf 10671579275)) (node (lf 34638576115755) (lf 7527136372163099492404) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777875) (lf 8560081958509419560968) (lf 1777875) (lf 1777875)) (lf 8389615675)) (node (node (lf 819747502366670982) (lf 102265856147496) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 69823216705591) (lf 1071979315988381704) (lf 69823216705591) (lf 69823216705591)) (node (lf 794719) (lf 9002803822876323872788) (lf 794719) (lf 794719)) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 3440925) (lf 1597573) (lf 1597573)) (node (lf 7046766629) (lf 100067638165556) (lf 7046766629) (lf 7046766629)) (node (lf 1581121) (lf 1044957718492545036) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 6936777502612443775012) (lf 942187) (lf 942187))) (node (node (lf 2885787659) (lf 3391829) (lf 2885787659) (lf 2885787659)) (node (lf 7449600049) (lf 100067101294620) (lf 7449600049) (lf 7449600049)) (node (lf 7969930299079227113608) (lf 1004407181648838694) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108541313192) (lf 8707746011679214305340) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 82814444134824463330082835) (lf 13087703092) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702322573477) (lf 7822239234749645635624) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085573325) (lf 1098994320306765886) (lf 123709085573325) (lf 123709085573325)) (lf 8255332403)) (node (node (lf 10671579279) (lf 1135014321366990912) (lf 10671579279) (lf 10671579279)) (node (lf 9224227824150619963546) (lf 9371810782835944980538) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 794713) (lf 8707601870102859120652) (lf 794713) (lf 794713)) (lf 14020088513050138345532))) (node (node (node (lf 2483134469) (lf 3211559) (lf 2483134469) (lf 2483134469)) (node (lf 1044931881915957412) (lf 123157516910646) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1614019) (lf 950357387439915022) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 8707655927592038826022) (lf 1990851) (lf 1990851))) (node (node (lf 1206980094170578948) (lf 3490145) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 4362477609) (lf 927847081589604380) (lf 4362477609) (lf 4362477609)) (node (lf 42336231399437) (lf 950373881993625642) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389501029) (lf 9003056057440805912656) (lf 8389501029) (lf 8389501029))) (node (node (lf 83418980840616371454885892) (lf 13691805772) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4228309031) (lf 9298077839840896450600) (lf 4228309031) (lf 4228309031)) (node (lf 1990867) (lf 1071984269629177960) (lf 1990867) (lf 1990867)) (lf 139104664576181)) (node (node (lf 1368227) (lf 1409052) (lf 1368227) (lf 1368227)) (node (lf 11658900736126696718364) (lf 8265069196502723313736) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 2056413) (lf 8707745985290935238668) (lf 2056413) (lf 2056413)) (lf 14093884494345342271550))) (node (node (node (lf 1105927) (lf 3309881) (lf 1105927) (lf 1105927)) (node (lf 103915728511147) (lf 138551351017536) (lf 103915728511147) (lf 103915728511147)) (node (lf 117111747289221) (lf 950357387842568212) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 8707800044979138199594) (lf 15638241445) (lf 15638241445))) (node (node (lf 43432789794823) (lf 3252619) (lf 43432789794823) (lf 43432789794823)) (node (lf 102816485367955) (lf 8264898036627138740254) (lf 102816485367955) (lf 102816485367955)) (node (lf 8707854109071898132676) (lf 1044951123838697520) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1135037413527748780)) (node (node (lf 12282159251) (lf 100060054863900) (lf 12282159251) (lf 12282159251)) (node (lf 450601) (lf 954865387127341114) (lf 450601) (lf 450601)) (node (lf 9003002018649834406036) (lf 8560027915313891016712) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 974903)) (node (node (lf 125906229436549) (lf 102265185058846) (lf 125906229436549) (lf 125906229436549)) (node (lf 1564735) (lf 1004406080123928584) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 8707709957593427836942) (lf 6241820749) (lf 6241820749)) (lf 16913268928))) (node (node (node (lf 1122313) (lf 3178821) (lf 1122313) (lf 1122313)) (node (lf 130304812884133) (lf 123159530176596) (lf 130304812884133) (lf 130304812884133)) (node (lf 1646665) (lf 950363985986175012) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 8560172052492199690288) (lf 16040911015) (lf 16040911015))) (node (node (lf 1450127) (lf 3383707) (lf 1450127) (lf 1450127)) (node (lf 64325524299827) (lf 9297996769550045495326) (lf 64325524299827) (lf 64325524299827)) (node (lf 8191291231262545068174) (lf 1098994319501459506) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7449976881)) (node (node (lf 837756402512576650) (lf 1008898686447255592) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 94905178124558541550600218) (lf 9298023803242437673012) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777815) (lf 8560136001704948105224) (lf 1777815) (lf 1777815)) (lf 17114833147)) (node (node (lf 1035927981061849222) (lf 113260972589096) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4228309023) (lf 1004392886252634124) (lf 4228309023) (lf 4228309023)) (node (lf 1843423) (lf 9002866873271107174420) (lf 1843423) (lf 1843423)) (lf 3293449)))) (node (node (node (node (lf 1204363) (lf 3408159) (lf 1204363) (lf 1204363)) (node (lf 57727649128457) (lf 112162266251316) (lf 57727649128457) (lf 57727649128457)) (node (lf 4362575921) (lf 1071979316256817164) (lf 4362575921) (lf 4362575921)) (node (lf 1892581) (lf 9002857874867945439268) (lf 1892581) (lf 1892581))) (node (node (lf 10403029131) (lf 3539285) (lf 10403029131) (lf 10403029131)) (node (lf 7449436199) (lf 116559775957020) (lf 7449436199) (lf 7449436199)) (node (lf 8560262142083443753096) (lf 1044957720237375526) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449960491) (lf 8707908141265799938108) (lf 7449960491) (lf 7449960491))) (node (node (lf 10403111059) (lf 13087719478) (lf 10403111059) (lf 10403111059)) (node (lf 134702859460757) (lf 7527109343968265453608) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101206735) (lf 1071972722945146948) (lf 15101206735) (lf 15101206735)) (lf 16577880243)) (node (node (lf 105014031999119) (lf 1008916280780783688) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738222026781) (lf 8265060184905422045248) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101272265) (lf 6936768482219049484300) (lf 15101272265) (lf 15101272265)) (lf 16980598973))) (node (node (node (lf 4630814725) (lf 3260715) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 109963645616186) (lf 1400875) (lf 1400875)) (node (lf 46734412161093) (lf 1044951121556996110) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 8560226090190170095654) (lf 7315726437) (lf 7315726437))) (node (node (lf 1207006483456303108) (lf 3309923) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 12953460905) (lf 1144019866924613660) (lf 12953460905) (lf 12953460905)) (node (lf 59928820162573) (lf 1062972119015325738) (lf 59928820162573) (lf 59928820162573)) (lf 139104127639757)) (node (node (lf 98966046916740) (lf 15033720928) (lf 98966046916740) (lf 98966046916740)) (node (lf 135802505322675) (lf 9371954888128416448552) (lf 135802505322675) (lf 135802505322675)) (node (lf 51132995510293) (lf 1099008065611399276) (lf 51132995510293) (lf 51132995510293)) (lf 139104664330421)) (node (node (lf 10773132748219717271556) (lf 12885426204) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 103916399665325) (lf 1004379691844468744) (lf 103916399665325) (lf 103916399665325)) (node (lf 1826971) (lf 6493992582353198022670) (lf 1826971) (lf 1826971)) (lf 17114783983))) (node (node (node (lf 2617368583) (lf 3522875) (lf 2617368583) (lf 2617368583)) (node (lf 95119232770189) (lf 123158724870216) (lf 95119232770189) (lf 95119232770189)) (node (lf 8412670170696942895236) (lf 950373880517230612) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 7231970450385677025328) (lf 16443547845) (lf 16443547845))) (node (node (lf 10671480971) (lf 3449251) (lf 10671480971) (lf 10671480971)) (node (lf 133603213598867) (lf 837764099294576670) (lf 133603213598867) (lf 133603213598867)) (node (lf 8707854107422429315212) (lf 1071972721602969648) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 909391)) (node (node (lf 819742003734659206) (lf 112161125400604) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1405158271735988264) (lf 927853684967718988) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 974937) (lf 7674593206973476683784) (lf 974937) (lf 974937)) (lf 17114783975)) (node (node (lf 8412526037914533249156) (lf 113260301500446) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362592311) (lf 936823494854443016) (lf 4362592311) (lf 4362592311)) (node (lf 6241755165) (lf 8560226076996030562318) (lf 6241755165) (lf 6241755165)) (lf 3219847))) (node (node (node (lf 1188989886728839174) (lf 3293509) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 8707655931444491223180) (lf 139653010145376) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729796874249) (lf 1044957720103157796) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 9002947953457562779696) (lf 1908841) (lf 1908841))) (node (node (lf 14026907785) (lf 3506559) (lf 14026907785) (lf 14026907785)) (node (lf 7852236853) (lf 9298023791147809767454) (lf 7852236853) (lf 7852236853)) (node (lf 1712209) (lf 1044938474622967868) (lf 1712209) (lf 1712209)) (lf 7315726417)) (node (node (lf 10478020865789331144716) (lf 878307492533633076) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 105016045559979) (lf 7084387493895012302902) (lf 105016045559979) (lf 105016045559979)) (node (lf 1827015) (lf 8707745983091911983112) (lf 1827015) (lf 1827015)) (lf 17114816755)) (node (node (lf 22542605918217) (lf 139649252048936) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691405495) (lf 1004396184787566604) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843297) (lf 6936723459416915230756) (lf 1843297) (lf 1843297)) (lf 3244301))))))
set_option maxRecDepth 524288 in
private def p31666 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb2224fcaad1b0e3ccc7a08d751b06067c6b3869d0cc2357c0d788031a9e0dac0da81e1062e35c4089833306d20b2442387e3107a2d6c120419f955a361c79986611abe06bc4018d4f06d606d44bd81dd03c207e411883171b0235c40898333033e024c05380a11a96351402f8035093e20dc3ef87dd108a003430d82cc833f353c6b88113035e2f845f2824f049618cc35786ab06c20e246c282c9108a1f7c41b849f0556015c6a58029024a161c0cf84f501cd25ee6c181b50022012c029824f1a8a35f426186ab098225ec6c24f419b0619841b581b5063a078402580531a8a35f426184c116893cce6af8aad1b0e19841b587a11e652ab66af836b155a0cdc6bd87671b0208c421382c09e7f10dc029866308b93cf63e187d49e6f10dc029866308bd3cc61c186ee955b357c7988f2f10060dac5af8f371ae206d432b81dd03b6012c1878d75155a3ce66a28d4f02f63ce46be4aad86d62d7c6be88031a9e150432b8f371ae206d40ed830f03ba012c6a28d7502f60044325872317c22ab46b380971e5a12c436886a1053e361279dc8e310752ab635286cf04a21e9c168855b15593ce66c184c309822a7279bc1af1006353c1b581130e260ccc16688430fb621dc7988b5f1afa10cc325803d0a823cd6223876708ee1a5c6c0480386d606d402788031b0619740ee81e106423cc46c34f338d9e1a843528d85053e359a583c1dd0cae3cba401c803118704046a24803809e0dac0da88031186359c027836b0642361c5838f3116bd2c1e6c380b10d660dac0da8d7d0986130458381dd1e6308c4797c7671b012c1e1b581b50c3e188432b81d11b022c1c1058d5f1e4707cc78fc019049d230e04b88c31e460c6c6ba48c3809e0dac0da880383c2138632b866109b70db46c044c389c216d426d436b836a09b4134826b04aa360c6ba8d451ace3c7c4618d7d0cc60dac15d81de86db1d9c6c3436b918635f4331826d1b0609a46ba826b1a8a09546b38f1f012e1a741758f231a9e3cbc6b883171b0e19146c3878f1a9e00d40bd80970d3a06c45f18bdf17c23cc43ed883b04820db41b584c30d7a02f446387ef915a200a261c17b086e12c426184b908ba11842d7859d114a155c3f785eb0bc622bc3038aca9e6300d40bd84370ff6202c05e84b108c214ec09c4f2f806a05ec21b809703620da4089824110761f6c3fd880b017a04dc258853b08c13c8e175869d03620c541908d711b0e0da43c78713048220ec41e87db0fc6218442383b306aa0b2a461c26b1a8a09546b3809704da360c34e81b104d235d432384c100723c8c7968d7106d2090441d87db0ff6230c05e86bd02f61e3c6a783211b0d3cb601c8433062a0c5c6a78d8702f6150405e84491e571ffc794c8d710f53c8e1358d45007209b46c184c10c8e10cc1348d7504aa359c78f80970d3a06c40da82bb03be188c3308d870f1e1af446188c50fb61f8c41d887b048211241b083690a8235c47918d4e9e3f025c34e81b1036a004c015805303a6013c6be8d4f0866191c260817b017a1fec3ff87db0fc620ec43d824108920d841b485411ae2361c1e9c71d05cd075e0278d4f009635140158011086606d4310863d0cba19840eb8d831b0e13042a0844910ee21ec3ed87e310761ffc462824f1ace06c434e8097048202f435e836102f61e2c1e98d7496bf06d4029866303b92d6e04b8d45013203b46a54ae18a82283a4bdc97b053e0aac6b38d4b15c2029c1254ae18d561abc5708b5b1e3e2d7a5b1c8d710592d6e35586af15c236143528d830c5225ec03681f703e62d6c6bd82971ada08ac3798d8096b70dfc1ff8d7516b6107c5afc0f71ad92b866c28be51a9613e41568b5f1af61b8406d8b6308122b82793c6490076071a792c2fd05e20c146ba8d711b0e0e04330871d05ce004c0f04f23823a0b9a790c7fb10ee02f40988448917b1f8c45e861c9e3f357c4bd82af1dfe0a441498f1d9a96361478dc0a70daf1aac12746d38da6188436b4f1991ee207278bc6550d213c5638e83170e913c4e1ae835513d93c461ab8a2c9e1f143c3428eb29e1b08ec11a8f0b8cae1a42784c0ad0b993c1e38e86530e853c1605386a504a53c0e33b8f018d421bc2442c8d111093bfe6af8d6d050e359a34cc68513b51a5e34c861f0d2d3bf62fb85330b36162a77dc20703f6355a77cc5f70a2e129427b4edf8bf23b7a247c48f090e162a77bc6ab0dd5302e6058c0d0b153bd61c182e90c62094a779c1bb07060b9c318824c8f0f1e1c3c2863a9d9b3b340d0816f00513bc6236846f03ed127e33481e48933127c2b984989ddf10dc2a8865f08c11aa635486a70b993bb64588eeb91d6225a774c5d50302180c773c815112723ac45847ed8fda224a772c7c31dc13b8e2cf851b08d63b74770849d095619b437445158bf211ac252851509ed3b862fb851b1dbf11ac27d4edd88d617dc28d84f69db71df43d64ed99aba082c6b746ef8d56094a376c6ef0c521bb276bc76108213b562fa81690ee2063c769c7b31da3209445c88fe87271abc2e643918726172c1c84ecf8022093a766c15502da0682362c6530d211afe35f86c50c753b2e36086c70c753b2637c86f51d3d3b1e2f7858f0b9e1812762c1510319028e6c28d830dee35b204fc09f01461732761c6350c42013c0f04ec1823a0b9275fc1ad0385) (ReplayFast.packedGroup 6 0x1e2c051865d150e080c5568d5e950f013c0298b0903a62a1a584cb090da617a42ad47db8fb6028a583c53b0a822aa62308d7c8fc7028c3f187db85ea1f6a4bdc43708c11f8e4208d45033e35b436a8d75083e0db46c382e10056014c0278d7d1a9e10cc0bd8541076e218c3f1887b1e690bd613082f481473d1c6c1819f0145210602587db04be0bd2406c8e310c11f6e0cf8d6d036a077432b865d1d851b561b68d87036a1b540258275160d1b56406830f1ae20c6c6a7836d1b0e0b840da8d45006a1f6c5af8d7d0866192c2a087e7089212c417a84c11b06197435281dd0daa00441e082508fcf044c43e87e7101e04d2406c2e11e8635f4406865d1b0621046a284c309821f6c5a24841836a012c13a81d8901b06d40ed87db84ba0bd21b6c1b50cc20bd41b68d75063a09740ed44e180da07ca1b6c2f5033e35b40da836d06c21f6c6af84e103e6006403686ef1a960a646c247db833e35b40da82930522153e6c28d4b014e1bba270c19f1ada06d4314867704a6361405382991a950db617a836d04be35140cf866104c20b846b681b509c2077c19083171a9e35c40bd8035083e044c1d888630fc6203409944e19a8a360c170805303a6013c6be84c31a9e13040bd8aa886db0bd433082e1033e35b40da81db03ba0c8418b80110096353c6b88d4502f6107c0d9836d076221843ed8b5b1086357c19987dc86db06d41b0824a85eb359c0cf8d6d1dfe0a2c17a806d1a950bd66b3819f1ada06d477f828d03e619dc6c242e1836a0bac2a782f506c20db44bd84e103be004c1708d8710820f4c13082771ae2359c1b48d7485c30bac1b681b509c2077c0278d4f002625ec2a782f506c2067c17c830b1ae235d4170825d1e713b0e7618d8092f70db417581b503b619747a048c18f4a1d2a322c8e31069153e17581b5036206cc6b38d710c8a23040e6825d1aea0bf417f8d4f1b0e04741e9871d048609141c1838f071a153a460c1b31ae206c46b382eb036a25ec6a7804f023a0784311866105ce361c1c088c08c8b06c46b382eb036a191432e826103b519164208f411de6361a17ac2eb06da067c0da86450cba076c0ef827704c2004c0278d751a9e0c2c17a8d871ae21c7479c82e48c8b0bac1b68f431afa10cc0da8d831082361c3228ecf1e823bcc6b38f4703be00ac025804f1a8a353c04b84c11e423cec1204f479b06067c6b686571e8b1c046c04f43836a014c33181de9e8321046c382eb036a076402783051a9d3b3e4208d871b060bac0da869b0d3a359c7798ecf03b13bce12e88c185fe35d2420c19f0cc2360c051cd6d0e02028c6c088398cda1a4a3f5c7e31071127e420861d0fd623021b6c36d1ae20bac0cf8d6d036a127c77f82271b020bb417882f31aea353c6c3804f0cc2078413b8ec38e02360a24fc2eb036a0bb417882f31aea353c6c3825d009e19840f0436d85d6067c6b681b5093e353c027811d06da3b0c0f086231d823ce41278ef3014e35ec14a8d4a9e671f0c374436d9e823ccc6b3849f1a9e0bac0cf8d6d036a3d0c760871d1b0e0bfc1b68d749e873ccc0cf8f399ace3ce46b64f419e66359c24f8d4f023a0bac0cf8d6d036a0b8479cceff05120cec6bd4f33893e353c08e82eb036a09746ba8f3907a63cca79cc25d1aea07341c1838f071a090c1228f390e3a3cca79ccd7505d6153c799c2ff1b0d153e0da8ec1023a013c5f08be51e5a10ec2e6854f028d3cb631d802903da18ec01487631e4b05741a6449f893e359c4bd825d05fa35d278ec01f04860b9a4bdc1b505d63c92422c1b50cc21c740f0801305c9127e24f81cd05d60bf41828d751b0e1c74401c7a50e89127e17e83051aea361c175819f1ada06d433081e100260f4c1b6c37d06d70a246bd41d78d42360a0cfc1b506d6200c6a7819f05d60bc417e830503ae35c46ba8d87044619846af81e100260f4c1be849e833f0dac0da819f0446075c7918d67108a35ec27081dd001e07cc0f78673067636046b8897b06d235d418e836c92f70dac0cf8f231ace088c4228d7b036a13840ee800f03e619dc6c2869f03de0cec6b8804b1a8a025c1978f1d1006353c3ee88470fc620f41204845833e3c7411181d712f62112791c223036a2d6c0ee861f0c423c8a78ec22303ae0dac0da81b10366359c6b88b5b03ba187c31081f105a209325adc00f002207cc314824e92f7088c0eb836b036a0d844bd8d67049a092c310801103b925ee1b2836f12f5075e1b58b5f1afa06d40ed81d703b125ee6b8830f1ae921161b5819f044621146c381b512f6012c583497b90060dac0cf822316be06d44bd832f066235c41878d751e7219740ee800f03dd25ee401836b033e088c5af8d7d108a361c4bd830f1aea3ce432e87671b022ab6339869292f7353c6c38541007a35c408987dd1093210c3ed880b026921160cf82231006353c1b581b50cc207740ed804b062e0c746a28d711aea05ec08983630662106416488430fb621841d847df8d4a093a24fc49f1af51f7608982c8893f0a6c3ee8d66833f0dac6af819f093e1f7c6b348378fce21223efc1b51af61f7615482a71e39127e0cf8d7b0536357a0cfcaad1b0e357c0d788031a9e0dac7998d831e8235d40cf8d67093e00ac02580531a8a35f4261817b012e191c2608b451e5a02f46b887fb02260ccc1b487db1086)) (q (ReplayFast.packedGroup 6 0x20d60dd833b0e6719cc11581f08cd719bc38f833f0f821d921e9c1bb07a5103e32f8744848f028c6aa82fb065e0cec1af84191af5024e2078d5f048e01b40498d67057606ec0f981ef0cee0cec7ac46138ce608ac2704247881e357c12380931ace352c15082a51af636142a5c6771e6515260518d55035a1522207c093081e359a2a4c1c11ea606fc3248d871086360a25cc06b0b151186464886487a7047418c83d2848f230c34d80931ace028c6aa81ad006e025c1238d8304e21a846ba8d8505f6118441488e3107609041518361053e35ec6af833b1eb511860518d55035a071c0df864303fa36047678d5e848f024c6b380970146355401b80b10d3618a40dd81ad0d661924141824706c20df41208d7b107a235c41681c305420a6c0fc8d4b09c2357a123c0931ace028c05886b30506091c318862903760b9c17483131b0e11846bd82a10536352c6af84e104563cba230c33b1abe103e14e833d81ee352a123c0a31aaa192404b80370d3606b4009811d1a9e0c040e38829105a10ac47188d7107623141208361048e0f3c1698f5b1abe0a6c20742f5833a1032123c0a31aaa192434d86330c422f843c586bd0962130417a8d7d0bd611742ce87a50aad05f62f18556812706ec0518d55035a095c12d82591aea360c6a282fb0c9200dc0e3882d105e235c46488c5101e3dcc0be8d4f02f6024c12382e905c6007c009802702220cb412981370c421a6c29d82f50d7a1e2c3a142f589621304554409382f6028c6aa81ad0c9200dc17d81c7105e232446a882d11ae1ffc0dd86230c6218dc388871d04a6361c00880930f1e1ccc17a80bc848f09646a282571aea353c0bd80a31aaa06b412d8d830c9200dc17d81c7105a235c3ff81bb17c22f9425c80110046024c1238f1d017a0cb425884c11afa197c230845d0c7615243b1846d093a162c339866d067a357c6c282a91af512e612c8d4504ae35d46a7817b014635540d6825b1b06192401b82fb038e20a44718835105a235c3ff81bb17ca094c37786210c521a6c3568d8509721e2c2a58d7b0c26357c1a187c508621f42309c1bb1ecd152e19780a31aaa00dc0d6833b1abe07f433581e5000e02da25cc0a31aaa06b432480371aea0bec0e3882d11ae218c4628be117ca0edc35e86f3083213046c08d7b1afa0cf419f848f0d2105f60518d55035a096c6c1864904b2351401b82571aea0bec0e3882911c620d47b9882f1192235441688d7118a0abc0dd811d1ef20c646c3878f1ef605f46bd83671abe07f425c832f05aa152c12986ef0c663614014866b00ae07922a5c0a31aaa07f40d6825b1b06192412c8d45006e095c6ba82fb038e20b446b88c51052238c41a81bb0046091c7b186650c2619a431d86bd1b02130432a8d7c897304740518d5505f606ec17487110e6614ec0a0436783760cec1748ef50c5600640fb417d8f1e04740518d55035a192401b82fb038e20c4456887f105e232446a882d11ae218c46281bb17c62f845ef8be508320ecc1db836702ca05f40a0853b1ee21ccc6be87670e22185c21b854b1b020ba435e8655096212e422e85af090e229c47588cd0e1a0aa46af83410686162a7bdc0a31aaa192400880511afa130435e869b04a53de608e82571aea096c6c182591a8a3dcc0518d55035a192401b82fb038e20bc46488d503760b9c1e986310e22361c3c787330a76051400882529ee7028c6aa81ad0c9200dc17d81c7106222b443f882d11ae218c1b083831af610641d983b10f1e05ec6c38d4f0632047409f814300a23dca7bbc0a7049d3dd60bd83b49ee735f429d8f71886613042244f6f915a21fa7b6c78b0d9a3dae30f8f3289ab194441c44cb899613542e64f6988da12727b3c29b0552359c3778d849ecb19bc31d4f638376028c6aa81ad04a6007c05382e91a960cbc02f81e4881f35ec207829f0f8636127b0c46f00513d7e31586230d253d762198541088d3d6e0dd86290c6207dc00d82e89eb336141518d7a9eab06ec7aa4f5782f63d427aac019003e07dc31582e89e6335b40dd8d5f05223bfc149828f1a9636146bd80a71e61210e32c80a31aaa00ac01f803b006e35f46a78d45086e15444214f53835a193418481c09ea3025405b4f498b3a162a777c0510aa2051a767c673014635540d681c7037e18f40fc8692833f014477740a39d9e359c0cf8d6d01460daa0ebc6a10d9d028e7a48ecf1ace067c6b6828d1b0a19dc05182271b021c040eb8f329e9f05d40b980289e9b352c33b8f4b80da07da7a4cecf033e3bfa3fec8e50ff91f663ec800c9e8b06743e184109d9f067c76780a1014e043a767cecf1abe028c1138d811e8a067c6b681b50e021f7c6c14f4780da093c31481f69e8b067c6b682611b06028c7678d5f044e3d127a0c17307293b3e0cf8d6d0146078c11d8ecf0d560a3c6bd8f358cda3cca790c1af06660b2a767c19f1d9e35b2779c65d0d9d3b3e1498d849d87235c4314d718f8606742094b098d5a1732583c8d711892a1e21b884389a61182420c4330c961504224480d836a013c18d81e08fc716742ab47db91c6210a36ac7c3081d0db62e384dc85eb12c458342e18766203442140a386da361c05182e10c9635f417a8b5e85c32f840cf8d6d05c20db46c387db009e353c0298d7d0a821d9c6c088411a8a1b546ba817b0fc6) (ReplayFast.packedGroup 6 0x165c3b883f510c93b0e2fe846b0a3a3b0a7e2c0b1098d3e463b885f31f213f0e06480288a8b14b42a24fc18cf621b240bc5db102d3efe3d084c29f7b04c440b4fbb809e05027dcc5b90f590bde17c82f703053ede42587e9801a22b43f44fb582ea1b5e0dc86d69f67194431d48158bea20527d8c1750952173240ac74f0ad620541a44faf824e060a7d6c2b30e193eae16883249d8b17d41fd8ec49f5314b409385469ecf17d47b3489d917222727d3cd8b1ab608046b2488b91ee222a7d2c66d0dcd3e8e3be83c117c93e862f987531f411f7e0dc87de9f431b7438687b717be232a7cfc5ad0b46060a6c2c52d0b2604c439785db0a8d23462998d84899714cc26548cf91a2233a2a9c4510aa51f8e29985eb0e7e1f8a78dc7611e363b3a76cce3504423b627cec35d13d13e6e470886c9e371e0c20381711e363e527ccc3f51da717cc7694f97827a04ec0144f958bfa056c0b881a09f270ebc39588429f230fcc3d94f8f8b0e16141a44f8d8bd61eb27c5c4a50b9922de1ec88b7117221c44764f89856a39727acc5ef0ba61db47ac43478262176c3978816868b0d142c483469f0f206445c88f09f0b1dbc39583a50f293b4e769818c9f0716dc2dc83949f0314b439485468a97152c2104f7f880e2d727bec6bb1e1d3dee3a988c2908717bc2cb85d31085216e475885a909b23dc42648a191ee22842b64f798eb61d7c31d4b4d8b5a2d32439c87510e53dce47e889191a222427b5c5f51ed53db60b185f50b2e3dae2ea8605115e23dc40e8f6787ee3b127b1c5970baa18121f7c5ef0eae1dc41f78f598f662f843024f1b9e360e5a7a9c5f307fa2d0a7a6c2d1064d18062ca85130c013d2e07285149e7314dc2e64f318ce61a52797c65703b53556435887111ee22e440e88b71aaa063278fc3e90be61b7415a842110d623dc40e88f5031a15ac3db417d8a6605f278ec3dd0be63c72413c875104d3c7645788b711ee22e442c88f510e20ddc3da828d0841213e46f884e8a97152c47a4be397c6207277fc4f10dd53bd63c0877f0c75225e29b877f0e412096412889708413b3e2fd878308121f12761c0e509ed155e29985e90aad361e29985569b0b112c2a94d838942137a6bec5330aa535ee45c88b69acf05941cf81829abf11bc2c54d558ac218126a7c5f507e2063240bc52d102d352e16883909a8b1dbc1d0879497cb0b441ca48658be621925f1c8f7115d219630288af11ee207447a886490ff178443f4897917221c2449c893112d2f864578bdf91ee23d25aec2d106912d564578ec6969b17cc3ac83fb0f6521fe1f4887e96871b743da4aa98ede0b162fa8151058a0fb41ba885b11d6207c0c648ed856a1082474c46b0939238647588e8913323b444c854691ab22c4763489991be2262462c52d0b1e151c7768ec6918717cc3b685490f6623a4449c8eb11f121fe2f9876d0a9223a4475881f11f221960c6856b0f65205e2a3889911be205c0c148438f2a181441dc89311d120d616883d4905b22e4412481587ae063233dc8eb1029153e45b88b911c1152e47b886a8a931db43ca44db903a23dc40941c3807e070a265c5e9089615521e9c0a10dad0e3e33d86790b150e1e35586e8824718c431a812305cd0dae31a862900ce07ca1b3c65f0aa21d32160c6510d25091e32986928127024c7988247012606ec05182c11af60cec7ad8f5506ce094c6a58d67054a361433b81f11e6a08f21b3c06d070a08f40f742c1812635b416082891acd0b0612380931ada06ec14b82950a9d091e0518d55012635b410781bb058235ec1b58d67070235d41b3882b11ca214c1478297052a357c6c28d4b0cee01b412381f6870b19cc7a5436b812635b4160836a86cf028c6aa80931ada083c17d854885830d840498d6d07060df41c383851ace0b041468d848583028c6aa8d7505f6024c6b68d67083e083c2a4882d11ae218c1d9878b1052238c41d8be117ca0d9c34d869d1b063db416084cb04f50d9e04980a31aaa359c0dd81ad0482026477f8f391e990b0634d869d1b061b3c32c865109b5024e0518d550582024c17d83d306fa35d2049c0a31aaa04046a28037071e0b0404981ad06ce0d841c18d67037e025c414882d11c6235c41d87ff04821a6c34e869f1b0636142a584b10171152e7b586d086cf0d9c2a58d6686cf0b0404981bb0496093400f80a70d560d9c6a58d850556357a2a5c2c101ee352c14e82a51abe361419d8f5b0a950f3605585cc871f0b040518d5503fa085c6af88351b010cf6761882c858310c41608d671af60a8419e42c1858235ec04981bb014635545f28381071e35d417d841916860b445a683371abe0fe45ae87331b0a1f14156867907991cce33b86ab1e3e07da215c6a504990b0621882c0879b3d2c6a542c1858235d46bd841901262d541b2842b1acd0b0604982c1079a360a216c67304561a4a1e6c42d0f520f42160c3d31af6028c6aa81ad0c920f346c0873305822154464882f03811cce0518d55012606ec0fc81fd1abe19cc3098d4b0e660a846b34733849600640f942c1879a36041e98d7b012606ec2158d6705820cbc19b87331abd0b061af8417058203dc1158d4b053a357a215cd7b012606ec125824d014e1aac6a582ad1b090f36049842b0ece361c18987a507990f4e0518d5506020c0c6a783d31b0d))) (q (q (ReplayFast.packedGroup 6 0x4276346868f0c75426e32c90998d4218ea84bc2d10f631e0c1ca47918eda1d4c3c887690de61ec284ac23d09363c547c7509383ba003c0f95091941e163c508483390d220ca847c6e50dc618ea846c65b08b93b160b18ec4a117058c0c64889911223fa844c76f1011421e3a390858e6204c41d78df2a107194c36290818c561d1283fc37510bf217c479507da0da41ee7738604a0f335ec302471b8e361d1283bc7830f8941d62c2849ca0e711ac27a50718bd2155c2aa8723087a3c42837c5a9098d41b60b18182a0d7128c4045069809a116a833c5c909b9419632f845ea0c7119477d45458b9e163c286843f0a8941860718028a02340442a3505f88be196c26e505d80da07da82dc77d07821eb282ccbe30c05415e16e87208e9b11943a650558cc625ea783c3231e0e0cb2829c891116941462b484e8a09f140c77d504d87da05a47fc504b8b8e1eb2824c89111fa1eda823c04d08b941162738f730f61410e05884dea0831d8420587c4a07f1db481cc753207140f600d813ea07722444114d5f80d6357a7d4c7231f5140e636d87b0a06f129c31d50358d7e129c26b50338eba0b54390408d811a40c62298496969b3c645ef8b4d1d8940be47c88e11ee140b63a987b0a05705c40d05029803e04fa813c62b0e85409605386d6a04715043b450218ee22d0a80fc6e10f6d3f663918fd889e71aa427984aea03b11ac27b501b895213627acc7531eb1406625385cc91bf057446f4fbf91a2112c7df50178b9e1ca476390159dda150a809c5d50c0a058c4578f190315404677588b10c09403e06784ea8a8b151477588b10c05403627387070fdb1fb4469415582aa00a2805c7530eda1eca804c65f08b9401e25284f48e9b1b7c27647478e9a188c3a350058cee07da801c6a90dd540062ad8f3f06593ffe3f4861c8147024c05183249ffb20b447f8ffb8dba1eda7e3c65508b93dc62f0876f074e1e527b1c0f101122322792c1e71e493c4678887689e8f1aec3834f2780a6198c0f04f118ace120277dc4a309cd3ba618a822706953b5616883449d9b35f46c3813d08b9360e028845c9aab1b741fc87b696b71b6c27348f78086011c2aa48eb82ba2396034858a91c7049c2ac48df82ae00a246ec5f11b05235e2f78d548fcf0bcc3f348c98bfa3b32462c5ef1dd122fe0b48fc69173173c462487f875a21fa1f7c59707dd22b61fa8ed48387193c0e148ab8bde3d8a454c1b91e8d10ae0dc842a914f191c7b8473383721cca3eec35d1e2108161028efa836706cc3ee48a583722d6a43ac1ad1e4d063e2fa818e8c1317bc30442cd83660b32165c1b305950b3e0d982ce859306cc164424183620902222c4330889111e2198446889310cc22441c1835a07020e3c1ad038d13a62f884e88a8f14b42a345438a5a150a303c5ef0c0d1ece2f987b2832717d40c9418b8bea062a0c8c5f503211ed62f987b48f6317cc3d847b98be61ee2277c5f109dd13b62f884ec89cf17c427344eb8be213aa0e2c1ad038906fe0d681be90bf21d442f48a39172228a40cc8b910311f8646b87e08feb235c3fa487991ca21e2415c8e5105515b646f856c822f237c08b488791be23723f2c8eb0fc922064758886901323dc404485991ee2162434c86911011fde45687f690ab232442a480f9192203a3ecc8e30fb1201e47188068c3b22fc30e45af915216ba451c8ab0b5d202645285ae8fcb229c2d7456d914615b208bc809022d00363f2800c8fc31f840064f998ea61dc40b48f9883cb06bc0f246018bde1802401c65310053fe60a8818d8bea0632301c5ef0c0523462ce85e911a11ede2f987b68aa717ac2a94841807a21021c2c1b707093dde0dc8f7689c306dc27043d383720f4a782c1b91e093c563308f14908b0c5c4224ef1836e3bc27fbc6771ded1bbe0dc86ee83c306d40f041df836a077a22cc43708b1117e21b845e8e4314dc39041258a7204920edc1b503b507760da81dc83b306d40ec41f5836e07d20fbc1b703ed092e0dc824a83e706dc0f941f1836e07c20f7c1b703dd156e299855a8aab14cc2aa45598a661562257c43b095d116e21b845a88bb10dc22e44f78bf213da23ac43908e9094e0dc8252849b06e4126425183720942127c1b9049d13e62fc84f889eb17e427a44fb8bf213ea27ec5f909f91f162fd87c485cf06ec17342e983760ba2172c1bb05c90b8e0dd82e29d8306ec7604f95880a3e5244bc75b112d184e0db86129e47095479141a18bfa06827fac46d0b153fce235851d09393fc625284dc9fdf194c3a1862b0d25154e299873b0aa53fb62fc846b0b152c1e2a08ce291331cc444c487b960e21ea7f5c5e102ca0e9c0c14fbd8e623ef2444c8b91111226629685e1075e22627f4c89d11e13f9e36c870691331e5409888989fcb126424b86530ce21a4a40ec8f7103a3d9a7dec5e1075e3ef2302c5ef0c093f8e0b18f669fc30e9c3b788429fbf236c3b44fdd8a261c32797c1b51e5d3f6e1ec84209fb3049c6c34f9d9f3a281a7ebc86b08413f563bd87790c753f4e28c84d69fa316e42e587ac9107237c441481b90ea206a47ac8f70be623d43d94f1d8b2e0e7c0b285d50bde1dc478e8604908f235c4234fcf8ee20fcc5a1c5f316853f362ea877102ca0fd4432c8651f9715842af8ed29f93040c26b4d838e0e139c3598d829f8f) (ReplayFast.packedGroup 6 0x18ea59fc3fb17ee09646388b3f22b230a4599829919092cce2fc85fb16652cfe12c8b3f01d630a259fcc6b052231c2599c6ab22d12b662fc85fb0d563e921fdc1c922e2097c8b083fb06c22b642fd85f9167617f456d80db17e6029c8ac86ef17f60a4c60f4ad9839245c412f83fb06c215fc2c085fb0b0617f42b88ad907ea302c58fc42908212b662fc85fb0bfa2b543708ad78dda307a378c0a70ddd0fee8b8825f039217e42bf85fb0bee17f42b883fb167e2ce456b8b23048a1b8406d8c1f17e61bc433680f101f2305c5df849d182611fc59943fba2e2097c130825d03922c7c2de85bf07f60e542fb85fd0b620ffc0d545b18bf617f4214841287f7306c60485bd0bf617f42d8831707060b4461187ad181a1e3c5a08ad907f62c6258fcb1f0bf22c842fe8ad101f2036c5f94b1f8bf22c842dd85b11826137458f517782c617540c051758bee17f40d551738bee17f48b951718bee17f48b89173878a06aa8b8c1c90bee26d44fd85d50b7e16f42fd85f70bfa06ac21489cf13fe27ec1cb88bf13dd2c7e2818b1ea2df03ac61a516b8b7e16f48b5516d8ea622b2854c58f215145ae168839895233f3454851698cee1bc28b3ca8d165e0e9c58e5165852232228b1d161195609ac5ff516184aa097c601515f8bf217ec376515d8cee13828adc037037d45662fc85fd22a9455e2fc85fd05120a546618c4922ab029c03680e6a2a70bf41808e1e98ff31fc66c821718e131fe107821d18fd45466688cab0546338256fc3f307fa2b7a6fbc1311bed453e192855106454536039806d09ed3bfe35086771dfd452e79f845d008e08f28a4c48d1e7d1fe643487f889d3119428384e889d71b7c28584ea976314445d84bb38a0a14245d94bb18a16144c5d851478d421b328a2c4910caa011c22f40a582360294014510d8b2a44328a1c5950c114506036910ea27f0efc84b513d8aba15a43018be3031944ee47e88ff112235ec273855d0c0544e6126825301420a12790c7131e4144de02386550922117289ac6a50cba0984368513384be012c0665131919e22d282ec5eb0bda25ea6aec4770d2135463428b0a843f35741098207043e35426aed05d043208046ae505da0ba354a897c32d023a0ba2896c0ed020a13da895c011003e0502894c00f00360502893c201040e382a892c1d10e7a0c92891c65d03b9269e4d385130a22266a4d3c99f0a12269a890c66103b5416682c818aa23f1aac126505d841a37f240ec16320da207440943478b260d1a2d2c65d03b5061e33b905c82ff05fc2d281868cdf19bc3b2511d8e56292288dc5970c09168627585a10c0544662e88602a22f17442888602a22b013c0298554a22718b431986ea8c73189c00a8639027e1d146c351118c421baa887c1f70ebe19dc3e250c182a21d5c2cb83fb21822d365a68604968f2d1c35d8b44a21b174c301510b8b52139a884c6590e89441e2cd85e3220735f48818d86a20b361c6be811d2207014409f51018b6e16e41cb50ff9faa1c6a87ec38f03ed43ee2568028a1f317240d044cb8b3a132a87bc6a3095d20ce41981c4a1eb01240268554a1e7427434850f18112020c01450c78096431a877c76f0f2943b623980e309ed1cc639888b8a023173c8084aa9906611121d2c169074a2aa2875c50321d3128c275415582b205525adc50f094611945ad50e78a4e023c2cf849c9fcf1acc7f350e58d761e5a871c6bb0ede1e5a333c6671ffd438625785cc9bef1cc46fb48438e561dbc1d288429147228c47850df8f021f1286ecb630ffd436e13d8f050509436608c815ea1af013c86ac66103c12bae1fe83f315d5434e3428fa0a1a30fdc1f583f915f1433e0478498a197165c86550cd8f6e2f8430150cb8b2629da864c6710cde162a19ec33d076d431e32e827903c143163a987571475430e008824e8fbf099c3ef50c18b4a168c76950bf85720a1285ec2450c7542d60b285e1074e061284ad0b509293bb61ff83b905a23e0a47ac7530ee23b1c1f988f5115d23567768d84829319ec46a41438292004c0a150918ce607da7dacf7111c2207a263ca070352131a762cec5105a23fc1fd87591ff5131e5078a07098e3ed43e489b70bb642445088a151d8e22bc45888b317be3bac4438d85140242547e78a04a12b0f1c3e48a150ea60ffc7dd82d116ba1c8c1a283910a8e150c3b48127087a19fc3428687064628244f48f23044a42527dac9b7140e068c7da50bb814e00a2454c0a711513ed65088ec7115e3c644e887919fc6280a263c4c70f211ad635a8ffe8f23281c0d189d0898f42444db84c7141d139640e88ae898f058c503852d0bb628445098fbd0e52405c7f08ec7140210f450288af116222cc1dc8bdf11023bac47088870f22151c50a84010f06131c50182d11f69131e78c81630bea05443ab8357031622843b489e90cfe1a14504808f093213fc28e8523141a282c27286bb098e05ec3cc50b985a21e0c7dad0970ec20e447da87c49de71a947794b4d969a22ba85bc4a5211e13d285ac04712f542ce21d85cca16319843a14ff99ff21812857c14b069142b62a190ab887a1362854c5cf0c05429e2c481a0a14b19b4329863a9ff30fb40b488af1e323fe2851c6af015a093a5aec5770aea0ffc5ae50a182d20fc40c7509f82e23e8a7ddc2d11f460c9c192811b1f75)) (q (ReplayFast.packedGroup 6 0x85468782a917b507be0fc8c7903fa085c10a81ee884f109c8ba4b278bf217ec5d786e117492bb62fd85fd15da1c5459349a98cee07c2213c42708623332213c9a9000a10c461a8ad522be33842138cd9054a32ac13086f319b9109e218915f19c2001456a89a9186a109c20b80ed03f20bac2c085830ce607c40f9806717a20a948b18095005a2e240bd8c55062a10a41a44b89876e02dc59fc7ef10cd2cee1548bee884f26a400285f90bf62cec3768427167e3124652829d19852cfe59f82ab053e30c259fcc2d054a3222213c255167e2e2461682ad084e325a5c4c2ab03fa30a259fcca503fa321259dc9a9000a30d4646820b19b20aac14e8ce115b232aa4d4c005019e0af459c8c8d04122cea3c6c5810b060d322decccd0f1a26a220ac5bd0b0217ec2fe90330e420b6420a4b3983f22ce461a84e10ce633641108b3b81e22f4259cc1f916720874620867303e6019c10d8bc2967307e4270867301e2086c10e8be8964f2bb42fd85fd15e62c6e1fe8b9681db1e2c0764af183f23344101821b043a07be0f78c968b7f16fc2de8be495b719cc5694ad595b6083c0fe821515a92b6e63f81f918e2080c10d8c6b05522f1a56ac1f918fe32341548bd095a3019c0f941ef83e207bc339806717d12b3e03381ee9353080c649478d83f2333410d821d17ae340c154c067053719cc0f94005800a10a48ba411580b201ea002d17522e60014058811503920ae413d915f0f1a029c4d44115a2e616f42df8115072a0b4414d9175072e17e42fd82bd05521bb468a4a9180b201e214dc5fd053617ec2fe8adb07ee2c6a14dc3fd07f22b3a08ad175022a0a6c2fc85fb0bfa2b4461e8a9115aa2b6c37082bd1a2a33445998af09523036c5484ad1814e0af437782a91a290a6e2fd829b07fa0fc4593429b8bf617f456d83f315a104568ba82bd22e60014058828105362ce408a8cb2967317e42fd8289051e0a5c6448f0319850a6e2fc85fb19a232ac14d91511e063232590c33315112a462fc85fb0bee17f459c8ad516422a4459d49a98bf217f48ac89a904692cc62fd85fd070610423c6cb3105531e3414b82a88f1b1e346684b319892345414a8ce0965b3fdc11c4af18522325a577d0dd016d2b4e0f9801d0c7521963b688648f1b0a641498c3d22b2325a38ac3f107e62c021fdc22900ce09ce33b81f2822b0a342fc85fb1a2a0a1c7818c96800b00141df83c50afe16042fd85830bfa15c41fd827307f6001408a8c0304ae2ffc1508bf305360a8c5fd8c1f057645721fdc115000a0efc1e285f90bfa09bc1318cab07f63344150829b186a1c5464643fb8bf617f42084115800a0efc1e2811507f617e42fd85fd08222b4c1448295051e1e32576c5fb0bfa0f9c56bc3e507b22be2569c5f90bfa32cc1458287187a1c5464b43fb8afe16042fd85830bfa15c45ff828904e71044605411584c609cc08a8c1e84e717ec2fe8b3308222fec1478c0c800b17e42fd827315ae17e42fd86ed0009099e02d81e4800b001413983fb15a6099c69e8703020634b2569c2af04fa09ec07585f90bf62b4c7818aed18620a1c6164aed85164592569ccc3051631224d4c06301cd09ce00282731352099c14c8aed01de2b4a576c6f718892b4e37e86f71a5126a600282730bf217f4146829305321e366448c310e2b01b404e80e684e7001415783fb04f60456149829917f645645f940ed8bf617dc3e740058afe16042fd85f70b0615c4139800501da096460584270fa903b60028273022a3034659915f1a2a0a940768c3c822b109c004c5fb0bfa302420940058bf217f460180051956457c67082a5186a0274073806d053e3232002c27318062cfc1fd826705d6337432481c110621fdc41487db19a217ec2fe8115000a2bc4214800882cf019c01440098bf617f45798ad312da2bbc209400585d617ec2fe8417082610441978361070633241648005001203ec03c8bd0822b0bac66e8649038220a43ed864519a217e42fd85fd0f1a105c2098411065e0d841c18cc905960b2430a87150e2e002408a816703ca32348ac8c351da6036c59d89a915d91e361758cdd0c920704417846110521f6c66885fb0bee17f43c68b310852104c596899515dd2cc62fd85fd163d1e3666e8cd10bf617f43c68af186c22c7a3c6ccd1199a0bac2fd85fd07620ecc0b185d50f1a21942148b31172e104c4cc8aef865e2bb605081b905d616042c18361070633241a583230592079c0248111005109ce1fd85bf0b7a0f5c1398397072a0b445768c0315de0cdc6469159166630d41568ce095df17e42fd85fd17122b3c5778af10dc2338456c8b33046d2e262fc85fb07fa2e3406d916e95db17ec12d825917ee2bb41fe83e5163642fc5c44aed97ee17ec2fe8acf15e242fc1f38aec97ef17ec2fe83f907ee0f7c6098ada84e70fec1398bf704b609642fd8c171836308c59383e5217e2e5a611c3fd1837305c2fd85fd15f22b441f390bf15e5305e1f985fb07e217f456d83d9182742fc5804bf784e6300c05086ef19c20aa61548c8d22b20ab461a42738bf217ec1398cab05461bb4670427397ee09cc1518c130de632ea609c2a9055a32243098c3084e70a8c5ff8273197d2fde2fc85fb0dda307c66182a101da312259fc3fb17ee2cfc637810118e2457c1468c84981345ac2084b418d86) (ReplayFast.packedGroup 6 0x1d128b2c61f22c91e2631b863308761e228d1c6250c5a1a428d0d0c90d21467e11a83850479467631681f2982718b421c86330876304a8cdc6270c5e1a4a82ac05320a9466622d84591e7e011c32a823c8b5f15b42d751978c4218a43495195809e077a8c9c4930d2d4646047823aa0c3013c830518f83920cb2897d12f0649463608e82e6a3171d8c3ae8ecaa313166c0be900906e5461e0f98071069146160568252a30711bc28351818106079c11a517f836a06e413d517d847a4274362517b83760b6c79651798e7e3e9a362c23d046a19cc3624c6b98d623ba8b9c2c306f142fe0e490be9aa31a1c6a84fc789163f1a8b8c11d07293e062c98f808d47196c35186cca2df0d4451d516b8cba077a8b4c6a50d99459631486cca2c71a9412951618aea15dc1a451598c4218c43a250e3a1c644228abc2790da52cc6330826b1661454e19d82e8a2a328941ad89faa27f0d141a6815705cd44ee89d827c9f4b08dc7d2823ca277188489c51338cbe01344bd45718ae21732891c71d203943ee32c865b0ab5438e31186310d9933862fa8ce0a1bb128c28186e122761eda86bc46f093943462819118a0c319740f040e181c2418284fc243072d425e2508cd8a12719840ef4b9b87fa0fc45cd50898cb21d0a83ec5f908d6141a837c1e70051217e42f8376a0430fd4810506d8316033c27e501588d61e62286c50d087e4054301501d8cc21d1280bd14721be1b32800c5fb0f063c241cb4fa79b0e16748004fa580ce07da7c8cbdf1f213e6e0da83229eff19fc24c4f5783a20cb27a4c6df1e421fb43854f218dbe43a2781cf9b08413b4e2cf851b11d139163078e7a8b47168c8374e2b8ec611c477e4d938e562dde35d879296e7183c730472f8e5e1cac3948b728e5f2ddc3978baa9aab336c69ecd310df634ea69bc2510c420782696c0c1018e00a2694cdad0a82364a68ac1bb036e0d2a687c57b0a6e0b9c1a54d0388de01d267ac65512f5259647c885b06e9258e29685d70fc902064b18965005101fe87487ed0e19000603f8001010133be3a986db0f6e3dcc8744ce182d2422266ec32d06461c741744cd98a3a4072668c7530ee21b6c8224ccd8ec21d6c1724cc98d761a1428784a308ca4032661c6870d0a27ca569c1b715a52b6e0db8ada997f177487142c582d20b125d9c50b176532ee329883899670bcc79047598eb23552655c30522a53296203913e95d72bac3d790d0811b16740464c9f8b1e405a64bc407212d14c62ea906c822f14c408b487f82c621fa649c06521b1323605091329913029c1254c85880a427a0e1c1ad0385229e01c88a686e7166c1b94c7f8642435a2a9c59d0aa531163b883dd1685225e16c88969133164c44c4c0b8262311242ec37510ba216c41688f9181531e6412818e98e313ec27c847321f531be3008513116a31ae467870e97cb0b440e881cf17c9141e2998f4889cf141c23284e689e7173405484f298ab1d847bf4bcd979a0cb244ccfbd0b5a2262624c1710bfa1df42f685cc988b173c2c7907c89d3128c2744c418742438a614c437087218b4312859d185130f631686250d25152647c88e10a9130d62cd85e31af9305e21d8633087218b428f8c16986310dc21d85e50a4a135a616c437087218b4312859f0a4e30a624a84971847023c349421f843e3e9c10682191c0d307e73c82031c7d1e263c485cc98373acc73c86f71d69305e37484f498271ba427e4c0d845e07725fdc6851261087e6c58e4503fe38aa102c21f17f6081470182111ac1302e0b48c0987ea1ecc601c56b03190e261c485cc97ff44e413e4bfb843e35bc70881ff1c692fde1188b3297e70e8c0b2818297df056c1a64be983920ae411e4be5868a079c0f48f4f0f0e0e525edc3bf17af0724192479981c212b427b43738bc615521b8c3730b5a0dc2353c66d0d4e18ea3c9c7930b461e62432c16310c92f461968659179b0c8c38e8742950f013432d8a86882b001420a8a06978f18cc1274b2b96561ca45974bc3801e00440734baf8ce6088c32b9092974b0fc45714b97862a0e525c6c1bb03720e623efc0a10fbd2cee358863a9673012c8914b338cae2cc602581dc964f19cc0f84af18e260b3a576c6a506fe093256cc21313d12b5601b81ec8f1b195c119804503b903b611680ec8e230b4420945b18b6220c22dec4bf153916c63fb80788b0701ec2c0c7f71061109e0bd8541153d105620b917486d719cc16041f5806a3d5a0f7c037012a07b657781c682230cec19440ed8ce6002603381f4800b00140fc85810bf6160c2fe8009078a0efc2088aed01da09a40f78c79171a0d32076c5810b062b54578830f069100260048427055e00140fc80ed15e20a5c147828902223294644821d15b2327a088c2971352455a076c5b10013109c157800500122ce40fc8299051603b4599867703e6086c0338bcc81db07e4076821b1675002600484290f1903b610e8d368013109c00282b1174a0cbc5cb81d503a606d421382af01da00140fc82eb0bf617f42de836b0822002459883610486091459983b310c6211c08881ed15a61c4420a82cb0e6e2c9c67a411183f207cc316867300520444164821d19dd0dae0fc85810b0616fc1a48aed05aa087410d8d0f17b60dac56d4ba58b02160c1a6834b166200225cbc005084e0abc56a4b8d842e)))) (q (q (q (ReplayFast.packedGroup 6 0x404a133c6450fb6099c30a82cca5b3190423e80010ff31fe4222516ba2d60a040ec4ee79dce3faa96bc5970d0a18042a7c54f0ed14b5602292d38cae077a968c5390a66051a967c3a7197d46561909194a59b0164016807aa597029c12952c99f2e05f2963c28f052e390a962c237172f0c6c5cb4159a21e45040ac81a0a3f716748fd52c387fe3a1c1688391068a0c8c19281e903ce3e5c3a08739049218ea743c3ff17c9387e0bd81369c33387c70c82fb1d0d387e17682ef1c3d4b062f0867b11c23fac91d8d44a57f204c4738feb1ee248ee093923aa56f00640f94d37861e09741c092b705ce007c69b52bd806a05ec05b506b8be2174483552bb988a0e7c2a552b9823604fa7b9c5330a6e1d2a3dcc3e71ff516ae3b087c489df06440c785690ad616ac2d684ef1ee61ee295bc01300220e0412e82510c620b9a31fc02d0c7e130495ac47d08894ace19d8186a56341345f1cbe323e94abe3948fe0a16342c419352ad8baa18128c3c3450c561d748c352ab82ba0d22836c16907b6063a7e5c14b0b0e41b22d0c1690ee23f2c304455d90461684448855d09d946162e986069e43141479050578eba415a351c4c90d453d6e35791849eab0cec1c18f551eb6094a838c59920e12f960da8be48c73009431c4c418bba3102954c3170e3a1d2a604c16917be3c643b88c08a5470ff436e92a2a54f19dc1c352a5824e22e2951c8af18073c645ef87b50f6e16b460152a197c6181a830cc7f20c21eb294fc37d06994a7616d8348a53710ec21b84dea2f70b748bd52998eda1e5a94bc5390a6e0b9294acd7b23d54a4e23884f6a523286c1a88a2ca51f0d6451450158a3a4052946c1c906454a2e25480aea513283c93489f88d7f1afc39b863b0e7a1afa859c535216542c68588322a50f19d437551c98d0a1c1a46ed1c911b93e6e0dd8f9aa50b1acc3845283894a13e2825c6cb0f59154626184dd0aa2412a940c83b0f2d3e2e2fc8f8aa4ff115c2aa527d8e521da279cc63b0f0e3ce22d0c8231e32224445785a0a4f7118c283527985b60492272c4e50c0549de3428c6ea0f7175483d9176a4eb12a40734fa185663e8246ac8d51d8d412636d90491df549ce8648692a1bb174486e5225a44a22ba938c2c30671353e0a58d4ea4df1da417f8305030549b60b18d4ea4d702c40bf52698d96032c1e59222a31f0f2c8c74fbb87823eea933c09f019940d62f68523011e2344225873509321a3481a909c96b7143c5ad86db0946119444790450b4e15b2932cd870ab6167479f52638cb625ea930c9f106b6286a92fc0310c92071292ec04f028d496e0658a1ea4b30d5451b525783ce01d292ac3591371494e1aa89baa4a3144c304524f8bfe1f527eec6851fb940262aa90091b0d41e683c8870a49b17b406586cb24151afe81986bf0f59492e1ac835d13d54926255863aa48f049c46252459f5e361a921c1bb036e0d3a920c86d0cf63e7a476c67b11d948fe898870ca47b1cfc0be523b8e4605f291cc73520ad3c467888708a46f036c4fb523583ce340a919c1bb03720e427c6c73f1f1945e62f59178a463165c917c4e523d548b68768f4ea4570ff40c752298cb619646be47ed8a12119406d87eca44f01240a05225911646ba911c1c905760a121eac2bb07a9488631486ce976b144c2858bb4a43f115c26c44b98a46112c26c406f80de12e290ec7392065486e0318028a4331ca42eb4fc188423f040c2521782a228e290ac0310389417e82f84d8a0d3133c834521385622c9242ec16910b948462ec920f8e523512424c113109111563a084550ab5483639c8720a417129428c84dca413190c0e3520784860e62902c7af0fa1480e4db81c9136948063d791dea3ff033c0c747ed8dbe1fb28fec64f038d47ee22988f721ea445402a4825904a0632831c50120c547e61f280db23ef0ad463c48ed90da23b28fac59723d53e062ec8f80a15b239c4788ce1113a128485651f38196130a8f8c44b0b3a3d840428496a3df0e843b78f030f2947b622a8c34a3d7174c30247ed8e1a1fb427651e98dd641da207c555081e361a8f3c3e5031d47962ee87970b5213128f1cf870309478684091590dd5477e20b87d0a3bb0a2c1bb51db882e1f5a2ebc50f0bad47661aa8359142d475e2ff87d6a3ab0d5451c4885887e47422ebc5d7087e1a1444251d383920a128e8c5930bae150a7fac7631fe9473e3b0840720ed473632d8458910b166444251c79ec2126a7e2c73d0e6e18ea788c7230d66416a76ec46b0a36167c84a84950cbe471c3d648ad8ea617d40b483f50ee222b45a180cf11f23b7425087e491b71d4c0b483f50ee22d0c47c88fb10b6221c3b482ff05e60dd244dc27d04f61acc7e248858a86226c775888511b63c42257c6af095d472e1688bdaa39310f4240417d8b3605f27b0c4391ec1425628d846b0b3e425476951c78cb6194424a45638ac61f928e2c51f21d9470e46f8761230547063918c34a37f023c8dec6510d2146ee0e482bb230146e62518962a36f1ca43ca447388e600a2388c3990e220e5a8dac75f0f8946ce39d86c70f593b7e28e8edea3631a14287870ca35f141406d8f2088e7237c0f3808301c611cc03a51ad847e09ea0c9c50501b6064c81d8f20a35711ac047849ca353128c4458809234f158c77d50818c3e42028d2c6250c6e) (ReplayFast.packedGroup 6 0x24f42808729087e3ab2224c92f089220cc48248b790e62d4a224c449185a25023cfc355131116867c38f70889324bc224879f0b42250449c85970a161824458867b116e049c48285d51acd22de2f584370ab61cfc1ac89168b4311242d0892f12721f5436f89a70a52468c45b868522263ad2461d11720a6418a45bc9a70a52267c4ce899b215222bc445893921d20d8431980230c5a007412986eb07b246bc7218eab12de102c0fb45a188921f5449784490f3e17b445b89ab176a16842fe899d0d0a10dc00b843b004e008c00e8777216602040b0839f11561754458867b030a31bc82145a193560d844b883db0b4226bc2fd92d4916f24bc2248939116e267c28590a9117621cc5a9895c916f24bc3cf88b71186173c2f6843708761a146378fc909bd31be35982b518dd230e2248966916f24bc224894110670e7c45b88aa8f3f1f5c224d1a3125e24e421b8017004e1e7c3e388c30a760dcc61a813f06420c7c175890502ca0e7c21b8bfb1292386c74a8cff0bc200fc327835d114620cc22448c38f8e468c31b86250e8624c45fd893d129214244614eb7886e005c0138373186a1cfc09f48a38ede17c425188a291871ca43078eb68f3f18cc31686e7234624bc1b08939004e008c0d28177129e1b6c482839f0bee10ec29a88c317f6179c3cf85cca017183c74c479f8f3e3a82461c9490bc20e7c21b894f12920f743a9900b1186470449e53698ee240e2973c5ff03553f7e20592e69c331e544708fde8a1b163c2864e179c320bfc70b53678cf6359a9b2c77d26a92d0e3b683e716854d562fe817121654b9688991cea023165c80852d58eee4d527c8c7531f2142fe1e290bea57708cc96a486587fa21925d3c6df174d4aa62f58d7ca4fb196431d511b8ec21f5288ac661255116462c8868524f940be6bd9184a017402c394902ea1bb1dc45a18be12235424611a909104792d4e15a92e48a970ad42a543f987f243721f0c3e107d22d4a7ceca131f3a1f1c50a510b88ca142436d910b205940ce39b903290bb1dc442e4f9d942626dc3e68a071f3a0ad488a87530f7223fc41688fd119e23ec44383e70dba1ebc2f3816321161ed491583590ac2281406780db14023c4450686851412023c7715115834a2742869c3e721a520d67ca8171239e1e0c41a50b9a2ba0d3278dc75d05ba0d22729c6b320852d5699e8b549bb30ee420090b8906b3c6c81288350735158e3b687530a0a128c81f86db0ac64112451c8a3197d334666885638ac623e23dac3dd2575152e2a587b49b93372414582951ca537266ec82891b91435688a90d489b7058c29884db03190e4e1c9839aa6c708b41544ec18e3a3b029b0c31d22414d7e9af8e0f040638029afc1fd041e38ca272c5d502c613929aec75b05c5464615f9190a6b7100c1a653598a4613729abce311b960a7472353558046009c0bb90b2a6a7280c0a889d0a6a30bcc9784fc7899e3f1a823c655208d4d3e3f880789ebb00f47ae42678226099a798c22b1e612bc60898af0a69b150401c87e7114d30360228c0ca697011c84652b5805a12f495a53498982150453353478f4a1d1a9a2c31d21a94d0e3f780b89f0f3e1c7f553418f16477a99fd2c110d94cf61f48c02a4d7049c935533b998e0ccc64553398dee1c0469a533799961e3c67150338ef240ca7c8d11b1f2222ba808c72920214cd609e91faa66717ac2e653319e32422a997c4170fa94cb63658280a6571e2c3eb531783924c5a8f8c3e721b9046e99485c90b72148c26584b902364ae406191f11f2d4ca62e485b90a46113c06484d8a64f129428a846b09b203a424b44f189e21bb2992c7c71da61bb2939c65724e546563309194a64706ec0db8344a56b190495a461582e21e0c2048396859b002c0038333059a18540f24e439cb20a7472151b583e226a48da53218ca21b3298fc3a126053d4e1fe8f531da2422a98ec27b140d3eae7438faaa63714dc17353199e5602f20f6c64903d9488630f9220a42b193490a52878b161aa49434f119e221da2764d3191d923a643798e9aa6333a7475086ff1d493fa63948f711fd23e0270bc2f30606385a98bc2b917d208dc033910ea13f00a47a7909ea62b1d4c96b5313848600a294ad29511e14c4605891aca61f20ec88c530d8ede0e9c0b283749eb3165c7ac5079a0f21082984c3e526114c2e7b8812705861c8c194506d9e3221648ee906ca613058c1d68824a033406431d52838a2e4a0a869c2b521a54c1e140831b04fd4c1603981f2a6070ad47ed507f8ede41fc3ca53018dba300a2d0c5a1181222ba853d0a70f893f5e1f48c031fad4bfe47b9008a313178c47b9188a0d7140c88c906b115d4bf691987830ec20e5c7928f4ea1f743ec2ad8d8709a6167482352fb8f861bb297cc67309c12cee29a85370b82170c59d52f78caa117a97ac48b08b14bce34e8240861b195c5564137861a06b432581c70a8210cc414882f10621f644078f6f026e02cc4204135822604d2978c71305994bbe326830d007607122c0c0330b0201ea976c6430389099e1998266a5d707f40e252e98c1e3aaa973c15b0b56172c0d052e587b20e7c2104b3384ea2cca971c11302653b0618c8ec0a5c3194c3a252df895613f2824c505209133be2828ceea5bb046c0bb45818b02070a82cc1630b2e175482c52db8b2e)) (q (ReplayFast.packedGroup 6 0x7fe02380511796314402d81fe83af32dc41887f71eba075c65c4f65a0be116a0ebc7050dfe1be43b38ca9197a330466287a50cb209c40eb4f5d8a66451497b8bcb08ee3d92796c8310fee07f4299804d1eba32dc7968cb9228a4bdc5e5847700623d9602d807c9ebb01342998fc7099e32e48998f498ece3312796c533150e1bfc65e4ef38ece4194662402b805607f4299864f0c9232d465e8a8722b62ff2015d2eb005600ec2d88c509dbb32e48a28cb49db30bac177929719593b5e658828f054e32a4756c0f7185d3aae3e187d08083010429a8539013a486a729c4f70c1e1f522d8c5330a7205022b8c56f0ae107fe0ff8031060216c49754e4384ce1fc271fc1d5064938d62608d189be719647b94deb8c3e18843744de9897e3472655cdeb195637a41818df29c3f194c3a44deb99560bec17f8dea9c0700c42c181be9c033b5c206438b8982201a1c4c38b071137f63ae8f649ac304740a047b182e21ec219ec33d038d04de01d813683db00dc0f64d0f806a387a019c03325b1201e01f880699ff00b45484c6f8b364622286c5d10a1926be29c89ae989309847794af185f22bc261ec64b1eb9305e38c92e093571e144d5498782ba261a609cc1302ed2fde60b8176967309ac5fb44af84f22ce2056c0ad095d1afe2f686be97f74c8c7964b5b8be62d6a5dac5e71db915462f58550972f17c48d44aa98a0a3d2203fc50500fd26c60ba9000935f15f468749ad8b2a49424d5c75d247126969259260930f021c91a44b98bd212e24bacfb5209925be1168ad0927318a40fb48c78f0a415a43fc69d012e21dc7b788691e76231c40282410d7a0e9c05e48078c9e2aa40e144f18f8613c23fdc5e924fd081e3fd88071c1e081c7114807840207ec73c47fb9c7e38cc1098e008db71b6c76c821d0436358236dc203041608246b745298a5207f4101820b1c2114a6294820f042e38d2294cdfd043a380a280c8070ff50fe606d91e682ef1b6c4a48529125e0fe436d8529121a24e40bb86370c4a1d0c3078c2d089214020bbc3f9120a0d54294890d02ee10dc61a872310fe247c972894e921b06240d5478983521f3a2a7c2d117b6093a294c1a9120a1b6c0bb85290c6e005c01381410a9e18943a18789077224341ab8f4d123d1e262a783b9002e009c0a086370c4a1d0c19681c9121d153e4a0893d11aa245a294c17713560ee43c484010c661b6c21b80230c5a189400e85290d2230f42ce8c29011e0afc29181030d9a25bc6ec824f212244042aa4529886e10e4294859d1852042424d452982ee26ac1dc878908021e0c0d483f9120a1b6c49c84370c5a00742a789870aea1d842ac8d7d03ee25042dc85e90862165c28589a5258a14a4272935f12e9153e0bb81a917f6100439189050db605dc4c3874f1282165c2a788aa935705dc3c4840103521b6c2748575130d1e260d48788889318cc31284489343165c91290d08f131b6c3e746e7a0a241622b1c5631da21e7a36dc3f90f121b6c0c487c703551b6e49c83f9135626bc319862d0dce268436d894e93432e5c4d8860f135a30b44d04b978ea60fa480f88ff105a036c27749af93561e2449c86330c5a26543e389990dce1b6c30789ad185a26324d6c4770a121a148d18eb493571e241fc818925cd1e263e689410f920fe449c894f0a161e220bbc177124d0fe64d583f9128126ae0d28908934f223c47d910a87f324240d183f8934b15542db8f83172e0c5c2ac45559afa0c842aa49a3862a0c5c2ad498ba34a04fc2ad49878c6618b48f487ce930b1674274c437002e009c09f91a50ab10fe64848177124e17fc27483f90fa617ac9b2497f87ce3d621fcc4e90bfe0fe43e9479f8dc20f9c3db43f989d2165c49c843b0a6a31243cf899112b6264c4cc90d10ea622c47758d8512fe32141fc89868f3f10ec29a8c4909d224e44c2879f0ea647c449c4985887614d46248597135e26944b590d111623bac6c28985190a0d544c549898ea647c2274c4e923ad24c61d687290f2513a63c19355087614d462485eb09d226443cfc961134622ac4588eeb1b0a260c642879e89d31e0c20481710c6618b427486eb214d13a649c859721a222bc4458503019e13a487486d91d9e15d44988437087203e40788496889330c44c48448933f058c0c7499d8f9626422b3c5030ba2157c2b3860320a63bea4cdd143267a22ba461c59511851e2606d86e107fa1574277456381b648aa224c437087614942f284d882ef241449c844902ee165c2ea850b0c0622bc5ef93690ac61f244a7456382ee175449c85970a16180c45888e10ac625247b887291279158e49c81770baa165c2858603116223842b18949074e32fc49b45638a1625242f485d50b2e180c45888e10ede0e9c3cb890f0d66032c94d4177928211241b08017004e008c00e899b0ac6020475b87cb0bc617dc29a8027004605da2b1c4491336158c3c487cd13591e264ce84490bee0d8429a80270046178c75b81778f12069c0bb45639272266c2b1899d8f9611222b1c3a70ede059421b856306e630d44b8c1270e4616822b1c5e10be226bc81f856311f2268c2f289709337112449c899b0ede1ca44828f7111ce2f7c81c87cb129d266e4a487cd0891262606586ce92e3178421b843b0cf623840c28e530f2d25be1e291d28a0310dc49b89311292) (ReplayFast.packedGroup 6 0x32dc3818cbc83af194434a403b8076321a0e0c66d05dd045632a8496820b14cc0eb40e98a8213045b0404d8a6e14cc70f403b85263302015c1bd0056321c0db80e9007632bc0268ca9083e083c0828673022a20bc42a81c1185e0a6414a8cc119620bbc13e81c485df14dc29a8651213107162148a06838332bc654841f038a0e1208ac04d1952083c07481bf038204543248cbc820b01346548cb9020a07fa0d6c42919610456299803f006e32d45438bfc820b04540828bca822b32e40268ca9041e00ec0de853300ee08f44f4811504f611f45438cb4809b10c402681ad198200ec65785c10af20bbc20c8cb101ee1f0c72942ef8056321c0d68cc10cee06dc29b853505de1a8431d86510cb20272177c04d007606f42e08579140e44b4141422b8d421baa026c02b190e06b466083fb17960854018803b195e03a42e285c30a6e14e437687c319620e5c20c81bf105e2154218804d05d20716197835e835b0714074802b190e06b465c867315a207cc5e5800f00ae00c410a81bf10621fdc03d810d020211dc65b8f6508f632d20e2c02b190e08ac65c81ad8df2043465b404d996210642bd857d195a0d241b1833116fd00ee0268101009a03a45fe8037020a2f2c10a803b19724bb441887f719fe3ab201dc105179608545fe8037009a00ec074802b190e184c6178059012a33fc0d687f10fe620ac0e292150c2233143ec8313063e32b40898c50820b041c026c10501f60132166c60f0fad07fe3808cbc809b041465481bd0a662f2c0268cb9047a04540ebc47708fa11fc65a9069196d045601880e9041e06fc41887f70056321c37d811519824574617404d979600c410780e9037e20c43fb8001179600c4074820f037e20c43fb804d196a11ec0818cb6820b32a410780e90056321c2998bfd006e06fc41887ef0fee04140eb8bcb000211dc1668cb50caa116425881fe859b00ac6438673006e03a40df88310fee3dbc3f78477059a229c8de8cbc859b10fc0ffc0b9000e01e20ebc67317fa06f4299822d228a27a465a827f0ca21a5423b8493100e12f465b410597fa00dc0748ca9041e06fc41887f70fde32e40eb81ff196a4004082880684531eac32c914683ff07fc2468705196d07fe02385331de5075e65c8ca917fa00dc0de8533179608f456c8079000209fc003847708fa02e465a84b12399041623c8fc8807700ec5e5810518a203a40158c870a6e14cc0eb8ca9041e07fc1169145161a32d42a08e1f198907fe65c8f490a664d1a0ebc03b179600ac643853302664d1c04e413384520aa201dc10518a203a40158c87036e14dc29a8533042a27ac511803b198a4bbc2a08831196a1fdc04e867304561954026863b0266000450084770d864662099c1bd04fe2802026c533009a4bdc23b8000813b3314036c767197100ee074810518a208544f5803b0056321c0de80fd197a497c41887f702662ff40368a91185d01b603b81b70a6a14e42bc856f00da0274014804d196a075c3098cb9093611f450e41d78a6e14cc70f823c826703a410a80fd197a497c41887f7016233fc61781330cbe1e947b94133996a193c0748bfd006e08540e288311ede00ac64381bd0b8216cc65e84df098218fc5a28cb90c2609fa082c0e90a6614e40a38043179608540288cb50c9e04cc5fe8037038a20c43fb8cff185e000423d80f9196d03a617582fb06020c0c1778caf18a2331465680e91972085c0998bfd0a723bbc5518cb5020a2f2a099c04925a1041607e8cbd01d232e423e838a81fb1eac6f940e98a6e200a015c1e31dae00ac17582fb05de3b644d78caf06fa32b2015c1fd0a6600ac41887f701d2193c3248643196a32f465c8a87228a2ff45e580371eb903a60998bfd0056075c65a803f10621fdc0fe80e91796016c0ff8c2f052232a408280fc83ff2f2c65a80ef01fb01ec23d8cb681d303f4654829101d230ba099c02b03ae32d401f8831105e215441487db0c8a3b5c0fe81ad03fe0b34099832f207104ce0ff81ad03fa3b5c0158831105219143ed81d7196a00fc166839d037a04cc29c853708b632b4172832d008614cc0a04133837a07f476b802b105219143ed88310fde075c65a803f03fe06b4417880f059a116c65684610a6e14e4551903f18a20cbc0bd82e906c20ec41da841f0f1604cc654800b01ee02f461784b109820aac65e8cc122ca3cca81fc1fd1dae00ac41486450fb620c40eb8cb5007e07fc0d6882f10aa0b3481cc35f083e041c6544f338d423cca551c5330a72010c18c814688b70e740f185c50b8614cc29c857b0afa0b0c199834b07322a8c22d8c5095470e7429c812702f6337455142cd995e10cc7b784231e5a3144166903f20723312166c1e30af615f41a58cad06660b3408981b30fd20d8402f82f5185d40fe29b853906fa0c4c17350399082400625e8fc9821232da796c5330a72116e021814083ff00ac0eb8cb5007e20c43fb81fd1f91075e41887f703fa06f47968bfd006e07fc0eb845b1f933d745e5445b8a6e14cc8a28cb908b632dc37f8767197a33147e3c7a121113d962e085330b663d9222dccaf0b8614cc2d9848d08b641942668cc5197a0a0c7dac7ad1f0f1e3c50941d790621fdc7968bfd03fe14cc0eb8f87179645142468ef319713e1e01b81fd1ebb016c03c41d79e5a2ff401b81fd03ae))) (q (q (ReplayFast.packedGroup 6 0x1e43f88139028a32b41788266828b14dc29c857b0afa0b9c94f82e4827301f4654821b007600ac63682eb061e099c656406d805631b432b8bcb00fa32a410d803b009609d459981e1101a089c175830f18a2321c656802f04ce016c9a7403b80fa32a40158c6d0b8a170c2d98caf028a06b409c8321062a33141cc841f007609e40e48cbd0f5a1e3c105842905dd00ee0158c6d028a04e41908cc500da00ac636845b070a01f465481b5044e070401d445b805631b40a281390642331465785c30b663ed465e4385805631b40a281390642116a0e2c333169504e6657807d1952107c09c802b18da05140e281c9140d07160e2878b027200ac63681ad028a32bc29b8533095e32f43c78a07198a07543a141c5827206b40a28caf00fa32a40158c6d036a170c2d981c5197a107c50381c903aa0bbc3d68317070a18fc65d867316750bbe03e8ca9005631b40da85350a722cbc101821b190e2f2c0338d2c85c3484c5ca41c5838a04e4657807d1952107c3d08a56838b32bc03e8ca9083e06b42998a87196a04e46288cc50a82294a09ccc51005631b40d681450a660b8418b8cc5038a32d42a0813904f2283a09ccc51005631b40a282e1062e331409c81c5196a15042e185330b661eb453c41c5805631b40d6807d195214cc82a8a87099e0bba09cccc5082e06b40158c6d195e1e3c65e82790a662a1c65a8541038a00f43c5814505d604e44088869108212c48ab41c5995e17142e18533074e07141cb8b5685c3051429b853305c21e2c85842e198a20514656841705d632bc2148cb106620d8c17081b2841732b42bd857d19620d241988363170506b6322861100fa32a40d6820b04060aa4643420b8c2214cc0d69145196a19145fe8145195e00ac636857b0afa19a4628817b152615046628317041632b2334c02b18da184402285b084174d8c643834b164106b60158c6d0c2201142998539028201f46548cb9043a19141058bfd028a32bc0158c6d0b8a170c628817b013a0c5c6568399035919163088caf17fa05140158c6d039208941198cb90c8a31440bd8669062e3d22334cc870af615f4656834b06662a5a322ccb9005631b41908f488c2305140158c6d0c22073c2d886688c232f2c03e8145005631b430882810cd20c84662806d005631b40ea86448cd32f2c03e8ca9043632bc5fe8145005631b4628864982f6480a322c07d19521354556803a835b2a2c1b181ac8c2301f4654838b843627a2105c07d195232bc0a2802b18da082c0e9841f140d082e29985390282082a1c2ccad00fa32a42bd857d190e0d2c176c20306662c42105c07d195232bc5fe8c5102f6107c4df4145805631b4299853924ba32bc29c85370b861714105839905ca0e5c1ff814517fa01f4654841f18a20bf40bd8aa6828b00ac636804b00fa32a420f85330a72051462882fd1435082e65785370a7215ec2be82e7195a082c658836306920bb41988b64841714dc29c82e704160e2c1c28bfc871700ac636857b0afa012c1a58645044e4b4a105c5370a720b9c6568caf05da14dc29c82e7195a0e2c5fe8611179600ac636804b00fa32a410d864925a6082a324ccaf00fa32a420f802b18da19141138c87066610a45b3464580fa32a40158c6d218e32f431fc7011971184e29985790ade126c24e84cf20a9184603e8ca9005631b402581b5257601046178611044a0a446434611805631b4849809c871714dc29c82e7070b32b465782ed195e00ac636830318a205ec4dc43038a6614e492e420b997201dc0158c6d0af215bc7a18cb5093611f4585407d80fa0aec0158c6d00fa09b465e8269195e09ac5fe85c30b8216cc1818cc50f5a1e3c105810d196e137425f8b36841700ac636807d04d232bc1368cbd060633143c782ff04162f2c1358bfd005a06d42e0857b0afa08241108c871972184c3398657185e2cec04a8f31164e07cc00781df070a32c41a48419062a2e240bd8c50870b1f0c66c86ec8607082c5e5802b18da01f41358bfd005a09a4657919518a20bf40bd89b924060c5c1048221195a321c65c92e30c26203c617880103e901f61058bcb005631b41c28c7f18a201f49b08b31195e2ff40bd8303136901f61058bcb005631b41c28c7f18a200bc0fc82230462321c65c805b0cd20e2c65a847d00fa1fc432281e5065e0ccc4228cac8717016c0158c6d18fe314401785331e6e3c9c23b82eb062e01f47218cac870b00ac6368cc5070a0e2c22dc02b18da013c66281dd0cae01b21c2cc51005631b41c2838b846201b21c2c20b179600ac636853316be32d42a089f9060708241108c87175e32e2105c0f3005631b4117820b232a3314181878d00d90c0e0158c6d045e082c8ca8cc5008a06d42e285c30b8214d429985390b6609ac134826d015e32bc3d68cbd00520bfc3c780670606321c65e8bfd005631b42e0857b0afa16cc65a84df09822dec18a834b195a0ccc5c5420b985e00ac6368045045e06d42e285c10a6a14cc29c857b0afa31441c2826b04d209b45fe80af195e32f404a803502f600a402b8067190e06bc1c59093062e0d2c656833302262a244ab87e104161ffc65c80bd228a130465a438b997a32bc2e185330b6633143d6878f152a2b2410585411db90e160158c6d181a1e34330809c8607415479b848d09b90c06023926285df) (ReplayFast.packedGroup 6 0x2f04006821b121503f618e82c30af615f41a484af1a82108c30881c901fa1382308c1b5047e281c15889e907a207440f487a9167512be2128f44893f0674208445b836a14dc29a83271a1230e4330867722ba18ec11386a105eb34043808d04830f0e2c17a8d09030e30e21c5cc3b030e344a17ac2f5188e108c36a4385817a0dbc1b082c30af615f41a582870516324418dcc9518560bd621182f484d3183c3e941e1850e31a20e2c28d190502f6161809703620bac0e281e1105203a4134803502260c6c57882cf0366186c30b832f0666090441e87e100ae401405e431b836215ec2be884b106e20fc979824105161a6c30c828705121fa402b82ef19220d2c64a8c2b084635c2177c5370a6a06dc33b81f30c7607441948659190109a61758097038a078441480e90a6e14d462c8c4d036a0c741348837107e4bcc1208c630d3609de143865d189e19dc31d426998ce1c4c1758cb30596313c1978187051630920f0cf3b0fb609041458617050e0b2c167832f022630940c38c4e838b0a3404b82eb18ca342408981c5190603a44148f3b0fb6090430b82ce838b025c29b8535036a0c746a08af1106e20fc97982411a761a6c143865d0c76328c07ec6730ece34d2074c037041e06fa05ecc91194e0c74634409d8a6e14cc32987a50e85012e32b802b0b8a170c2bd857d0076012c1188227039202744068ee9062a332c1cc8cc726760da45a5409d8a6615ec2be80bd18a60c3c2a0933b069628d2025c03b009600ac32b809d01d207744f4804f01fa07842a081c5178908ce086849683c314cc50740fd8a662b8462940e9836a07043258433012e195c0d8827704da332c66f869f017a0c5466383690e26090441e88bd0cca1a4a05ecccb0a66314c2a080fc813b012c01d80bd016216cc21e85c109be00ac299809d01d207849a48cda83c3150405885b3087a170426f853304d24d2429980fd1a090276015809705d6195c0da831b062a02746828cf106d20784339866d19420a7c69d41e18e2600ac29b85350c762cec34d8241107a211c1658cb3065e26a4650409d8c9600e4015809709821a7404e8ce50e260784105c7ff017107862198657005606c479488bd088a199423b869481d3318c6298269013a316205ec65703ba27a402780bd01d2314c0e2c209175e313a074c53315c102f605885b3087a170426f853317d603a45e2403b809610f405886570b8214cc2d982af017a137c0e281e117d6130401d81dd16c2013c2a08bc480772fac26080b100720a04983830f178a00ec5e941e1816216cc21e85c109be0abc299838b05024c1c1e2821b03c2318c2a089f883c3130415a8b288077150401d41c5817a07242998ae10056195c11381c90e46170c2d982871942313c40687ad1f0e32420a2c78f17a902f60da8533038202f40e48ae1044e00ac0a2831b18ca0a7c627414580560a340e48227005617142e1857b0afa31946848ca31dd20c541cc8cf306d2071205ec04b005606d40e080bd028a0c540ebc28d18c9051602581b5038200ac05e814503ae192c21980970b8a170c1cc8657036a14dc29a857b0afa0a346848cf306d21c4c0f0869b0c7619cc1a58ca306662c3a0f0c28d03620904145883d050e311c45e8ca30cca13820ebc1b50382086c1468bec828b0c6c13b838b178902f62998541017a09dc50740bd8a6602f407ec17b138d02f62998bd5043627e2025c02b012e06d43c68233009603f413681c1028a075c05e84bd00560a340848d2a817b00e404b884110d2201414680bd02f634220ebc039199605ec0eb93191081075e25e919319a905160da80fd03821e34136804b0466192c219802b012e06c40a284bd03c2337c6658c5319aa1a7c18a8493198e075c1b487130cca127c12041e180560a340f041ff851a00aa0f0c1b5038208cc8c98d2a835b337c14f8c8a828b08cc0a2802a828f0a3467941458c9600e404b869708ee11144348805017104e66658105851a342207ec04b0f1a02c40838280813b1304325803910fe01f6222806d88ee1a5a025c2330f1a10f405885c10a6616cc134831b061e09dc1e284df009601b46788c57191e331c260854104062cd2036c57b0afa012c1a580b10b6610f42e084df046601b42a08c5318c61304627820306662c4a036c0b10b6610f42e084df046600e4299806d166a2e7401d82b118a501b611985330af615f42608cdb00960d2c650820306662c5a025c233055100ee3f38840805714cc0158c6d0076012c036878d2576451413a8277063a0c6c1878cb517fa32f46628c51269a32b2036c02b18da00ec04e85370a66198418e88c080671304019404b979600ec0158c6d028a31440368cb9027201f45fe804b04ea184c0829345143a0c14662407d827201b465c802b18da00ec03e8ca901fa3c9c13b81fe81fb01f46548bcb027201b465c802b18da00ec0a28c510ade086c2bc8cb5093600cc23e84c1143a32f418280fd198904e60368cb9005631b401d831d1e9101b65e5802b18da00ec0a28c5100fa32a410d81b50b8214dc29a85330b66195c0368bfd0272089c33989f90c76051c18e8cc50a8232d482a8f3716be122c36184dc828f2ff401d802b18da17042d98f2f1e8609dc65a84df197a13044fa41458a6614e4027831b028d04e6643805b005a01f4654821b0076)) (q (ReplayFast.packedGroup 6 0x2de63184c118b9012e000802b0d5606e42bd857d009602dc194822904ef1ccc1a4837f223d08a601d82af0019051e613829118d102de1c0911e8097000401586ab03720abc191832d223e0b44399800d007714dc29a90a4801b08dc29489e88003000400681470076012c143828b051202dc64a84f1185502de77f82ef1875012e006803b061e08fc15780b1053d00ee00681bb028e08fc15780b10a6e14d401d804b062e02dc3508276816f319c62c85c30b66318c3d682811f0d012e62c8001028e025c11f82af01620bac626832d04f603a44148f3b05ea318c979828b06ca30942788c5a807700340a382eb009602dc07488310fde08a401d42f58d4219643d086ce80770a1c1458289007508a604b92bc809702c4000800d0376051c11f82af0a6e14d42998317009607240ea82810d42070431d8677030e0a240bd841f038a34e464e82031526150468d84cd20a9071610e8a8d0ece10a468b41878452342a025c00d062e000411f81871a16071467d804b04531d9c68041c58a66415479b84cd09160bd20c3c41f0a66131a05bc0b1047e0abc63a8289083e071463b403b99f232449598c3880030034175803b061e0c4c05b81d7030e0004640870318f50006074820f10621fbc3fb80010e060a1c64d828905de3432000c0970a66349c05c81ed0a1e45140008bea830f061c69887031a49075e01b8035189902de006803b06260c3c0dd814705d6070405b803503ae08a469241d78376070404b85330af215bc0c38c7d01d220c43f780b9096212f418d8d1a830f0a243b38d1705de061a05ec4251d5502de05e8c5e807700340a3803b03ae02da18dd263239a011c24e41d798be06ec0e080bd8e0a318205bcc5f0e06318a01dc0b7007605ec67e87031a0900ee2d980b10b8202dc26e823f055e0a0454e803b19fa12fc682403b816216cc11f82af016e0a042e084dd153a00341758533017a075c18b905503da3494697803b1a3107b625e8de883af00d404b853303ae12f425f92bd1902347469887ff228a2d8c5f58211037d075e69381ed18f502f614480b10b6608fc15780b70502170426e8a9d001a075c33f800d028e1b64157821d065a27a411b823d00ce0c6c05e84bf1a190c6e19d900483af19fc54e8533153e15e42b7831720aa125454d8767087e348205bc00d0376051c04b82eb038202dc69281d7062e08a63b38d2e83af33f401a8c7b24120c6c41841c588524c7205bc00d0376051c0e080b702f61c1468040b78376070401a809705d602dc3ff8b63038a34049048c750ece0dba0e2c097006a02dc40084610ffe2d8c05881c50e0a06ec0e086a105d6075c0748c7c83af0bac32e86cf0f16107c1db41c583760704350823f055e14dc29a827b03aa18ec33b8705050e3272006c147001a08fc15780b10a6e14d462b81c519ca05ec1148ceb06fa1a841c2827b03aa06d40eb438592a607043828cec86fb33ac05885c10b6633c414084dd0b7908a600681470512339c14584f1186d075e31d8677050e323a0e2c035047e025c0e28c7306fa20c43f785330af215bc0eb822919d602e425884bf19e2498c8e68015008e070424e437d85d603a2114c1d7047e025c0e280b105d608a41be86a10cb6451c1e586d086fb08fc157829f84fe10bc15a8a06845331cc01a8097096213346788875268620c20ebc23f012e0714639803505d633a432781c710621fbc7b787f703ae33dc05c84b1098208a467841d7908212f4675810901f22f4c61b821119fd071618e8cf703ae33a402581c483af00d429990551e6e12c423b80b90ffe1fd40eb8bd3043600020ebc533228a07163b38cec837b324414f8d08828f051c14681bc828f00340eb8147038a0414189828d1a810dbe18b830f1a15071600681d7028e06dc11f85370a6a14cc3b381c5061e340433982270cae00ec59d863b19f641543618b5e838b00343b382eb051a0712177c5370a720df48a941c5836e025c29b8535190634d4074867310523cec0e2869b0d3a18ec3288d3a838b09041b082890389075e20f81d6856319340e341d7801a075c14482ef06c20ac20e2c5370a720712177c17b012e0bac177431b8fde4af2158c5370a720a340e2ccf322a6344a006c23f0b8a170c161800d073a0da41cc82b103ae00341b485c501620e742e1823f05860e64158841f1f360c9c157831b0cee071218dc53303c20a0426342b1873a025c11f82af01620bac0bd8a9904f6072454582b105df4af459f83b0838b0a1c62741bd850e328a0c3c287194d02f60db8d131a2219dc0f0400d817a0d841b7800d037a0b0c1918187051a15ec2be828b038a0d241c541c5851602f41b0836f001a06f416183230652061c0db828d047e0abc0588423038a311c33b81e104fe0e120f0c5370a6a426a0e2c00d037a0b0c1918423051a0ca405e8361033a10443e1809d1a6a03e43828d2a830f0b0c2bd857d06960a1c145831a801b00340f0800d058602f41b78c7718ea0d840e28329047e0abc058809d030e019c177827f084a0e163d283d085df1acc35082ee830f0abc11e915d0516309a006c28d001a0e1207ec22515a100360da80bd06de0d841618097047e06c405885c50b8214d429c828b030e0cbc22d831d01fa02bc6128c47189600d4089867726a220dc00681cf20dd00360f98ad100ae) (q (ReplayFast.packedGroup 6 0xa646894135988e0a5c61d409d84ca2bb2025c0b70066000401581b90a6e14d42bc857b013a1a9413b804b026a3d5433e927d065904d629b85331f8e0caa025c09d05d601f405b81d700be06fc41887ef105e118401980010056170c2bd87c504ce012c62d8cf91e0a0d8409a9341053d099e04e82eb00fa02dc0eb805f037e20bc2308033000200ac14a829718ca3424623817b0836099a0e3c5370a66071a149c32d0f422f4213bc09d016e09dc3d0832c84ef194419681478a6e14cc3a1413599f23dd462d409d85d601f405b81d700be06fc41887ef006604d404e86f70e0631946848d2b02f6051c05f409d855e02c414281d70a6634146318d3b02f61bf46938277013a12c405f42778a662a7c29b8d1d03ea193c32987430f160ad419e4135806604d469e42678762061e1b08f04828f14cc25884c11a3e027632a92f480bf02dc0198c8300be1bec63e405f816e017c019809c80bf02dc0198c83000200ac02f8673052631a205bc187016e01f4019800100560abc4f48261028e35520c3c0b70066061c1338d350e0234ea133c187016e00cc15786f71aa909461288ca30522311a128c293053230aa114c29319e5061e0e481d10a6e14cc0c381c78f421d0a0c3c1c7016e14cc0c3841f098d071e05b80010056097418e8147038e1a9412683c11891071e0e38d3083eb318c69f85411a3907961aa8a02838f1d9c69f4147816e04d60199338816f01f4000802b01620bac2e085370b66051c0d784df016e097469b831d0f1a04d44f482270af615f41a581e519d2071c64c41e58982282a09ac0b1035e14cc6318beb1a3a33c469f80350a8204d44fc880b044e099c65040b78162051c0d7807d006607940fa8649016d07d6019814703ca02c42d981470b8206bc26f807d006607d40bd8c650dee318a0faca8f03922a720f2cd0503c31bdc68441c78666280a0a3c001005631240a3867300661ea40e38c91052634220e3c0010056051c33982610d4a01f43248c4f1eee0c3a03ec20300f9027664186f7190101f604e807d194200cc37b8ca280fb01f404e8c4f03f2000401585330d4a098432e8b5f03ba3264008825118920f043d08c91084e329a03ec09d03f214cc6348213042232745e49145193201f425e9193193501f61758c69189e00d432781c710623dbc03e409d806602740f0820f03f24be46418299184d017e0dc85370a6a017a0f0c09d041e087463e409d800200ac04e81f90066086c0dc92b703c22fb427082991781078629a8539008a059a0e2c78f1a7106be2e085330b66415479b848b09b9051e0dc85370a6a1a9432e863a813b086c339809d043a2f9a04ec0010056011429a85390372019c01480a70ce6027410e8c3e813b19cc019821d053234d202fc6a51f650036006809d065100ee33686570c7500ce01d8001005614dc019825d1a6e0c748128147223e15ec2be834b000200ac1b0837f0772281c20e8c951876316c68b8ce7035e025402f803519660ccc089884b12f21fa20a3c57b0afa09da019c03b000200ac35581b90a6e14d401986770c7607440ea866113523d3488f40338076000401586ab037214dc29a80330c7607440ea865701d227a2019c03b000200ac175866d028e0d840198c91189e327417a817b006a219c3f78f511856409413081e08067051c33680e90cca00ec000802b0a6a00cc81289e9061e0c6c20f817b140e3a1c54b828f05220ccc61d8383186d00ce0748001005606e417585350a7209840e481d3048600a402b81c500c626d40198c610e02318a019c0b10b8214cc2d9817b1a0234145ea803319f603e426e9054838b0d84187831b05de05ec43188670fd61fbc14781e500960cbc1c18228828f19b4074803b000200ac2bd857d0de2051c1eb911f04c207240fa830f0636107c0bd8291187e071418b834b04510c6e1488c38861f0a44612422995120ccc1488c3683eb32740f0c7011941051e000802b0de219b401d81470392447a0a3c0e9028e0a3c1488c3a828f14dc29c857b0afa0d341748c8f192232541988363161d03a6101821d1939012e67c8c5b03ea30ea01dc00100561aac0dc82af0162012c114832d050a00ec0f08677046e14a40a38323000200ac175836105a20e0c18780e918ea31346348c7702f60cdc544430f905e118417a828f19f20bbc62d42f59922313c177c41f053f05ec1d84147855e000401581b90d5608a4196803b009602c414281e10cee14a411b81d705d614e42bd857d0de233741a6814701d220c43f7829f05223d44648817b189d0a7e61c8c25083e05ec2148a8c84530004015804b077e08a4194829f0a6e14e417486ab055e15ec2be82ef046e3cd41a642ef80960efc000802b07960f1437885c10af23fdc16684f6853f0a7c33b81f300321bba14fc5370a720ba437886ab0af615f41a68f35053e312c3b38c3e853f0a446538767193908a6000802b00960efc37883c5079609941ce81d70d5606e415782eb062600ec11482370a52051c2bd857d069600ac0dc86ab00761c8c37880e910621fbc14f80951ea202e42ef82ef05ea0a4464742ef961e059417742f5896214cc1998ca109823264377865f002225ea177cb0f16222c6420e876f10be351214fcc430e0230fa114c00100560c4c02583bf079619dc377801903ee15ec2be80bd0691) (ReplayFast.packedGroup 6 0x37640f883490572052c80980cf0fcd20461ff893d12760ebc39581850f260d6c0588a0f0d6627e41dd82b905020a1479286ab0486072c0e68f4f22f60e52406c5d510c920063f781a30abf1b744f083fd180622bc95685610abe3ff484543df94ce20041ef46b781863f0a35ac6b70d69133e267828487bf271c51a8a79101a294c97383ad07be0ad421088711af6201a406ca350346271c53c85ff13c2058c865922e900f46144d688038a1629747a58a6e9003200451a835514a520060d187ef146a43044f047ef8f9229ea3f5c3fd26011f9e20091cf1a96325c1688ed50d56090c2e4817303e23fdc878854f1d0e1f4e66c86c485ef1b7415a8fd6853f059498685e11ee23fac85a82f7053d14d614287d304f5083e29a8d6f041e355a3e9d22922d11ec60568388878b0f145ff47ab8bc6166c84182c508391e969b484a319a11e362cd90e3245210723c0c6df19911dfe2f28f8a8edb289c1d689b886530ca44df430b9bce0c2c70a47438a6643d49334733801e006406646d58efa0e6227ac439087613d40bb46d185ae3d0235ec43d1efd009686e89d6802b005401281411f3519963328b9b07e62c1234fc5f123711a561488e2e8cd314cc999466597362bd2325c5eb1e4e43549544649808604fa322c61f204d0c6e18d92b921c118fe200869310721d7c83b461b8cae1a4a0f8c1f10689186676a91cf05a207c633b81f08c231dfc38c87c48bdb14445f091188a931cac3b686dd205a17842a445cb8efa16f62f6904a83e307c40f98761255516560b2907e8abb148c36584c28a6b085410d8e1089e3273c4f684f116462a2c0b1923089e327ec95889ec897f003c15f81cf212112be2528fd288b714447a3443f8f060e6a213c64707c221ec35e442582863584192424d849e428c12681750b99108e7cb84ca883b30d46c1817c883710243d843e3862e424a1f0c647007211121dbcf1313e10ec632e826d181a13341368f3716be08c424e43a58c86086475f437f8a1627121bec51113910cee36f89c4861f17b426e42f58bd23fc2177cf4f11be49e2134c7411b0d04462c6840f219502de05b811104d2100c99142698222244c08883511235044617a837d0286044405b830f05de09a41bf83b106760e9451a43b188061f2c3bb8a7707e21d1c6fb437f816e1f2c0d189e286fb02dc1db82f506fa1f2c4f1437d85ea04441bf80b705de09a418783a702ca17843bf87770f061dac2db83e10ec2100c1be83b107e21cac7c288e720fe2164161837706b6284411f89fb1e4a44fc1a481e90aee055c77a8d2d2452073413f43e185ea044405b8269061e0e943e58a3685eb0bd4088c111076f068c05b41118f7a0dfc05b82ef04d20c3c1d387810f06274c1f887bb085e04421d8c7cb016d0e2e1f583f115c90e161d381650bc2478c7b843818b36440a1bfc431016d045608a869686fb009c00b843713150dbe007903c86cb28949578a2286c7032c26e433b82623fa217ac2ef05ea09a219bc511261e32fa198c58f1f790cae0f4834c865304c4529431b802240a205bc2ef04d202dc3b5832906360ca41778269061e02dc3bf87770b6e17847c2889911e220647f58a53024e0942194c0b714350c761c7834e86373e4c52a430f816e0c3c3c18a3c861f1e0c50c826905de0bd43c187cb148d0bd63b58f9285df1e0c4de82ef04d226e442189c885df1f2c05b89be84d31ddc13489ca858b19543298d7c851b165428984e484d31ddc05b8a5704d21eec14681a313c90a363bb8783149205941d1877f0b8e1dac2db87cb14fa17541628a73051a28e43b088d50b2e22ac53c88af116222cc78c867b110e3f2c298907d024e298420786850ae649bc27e856b019e4b6a162c7770f0629240b286df01b60fc40c7850b0ab90a361d182c4816f0d6405b82698eee289a0f6cf030f2d02de8ec85cb03da056c20581a10f060d6405b8777082e0f3c3c092cb01ee1e043c187bb022209a472382a31ccd09a614482971c9d07b61ac89b9051a1784134832f0f060d6405b876b03da19ec42d88e1261a483c3ca8d67216a0a7e089803510924bc20f6c2690f060d6405b8777082e0f3c43681ed08410a363c18359143109a63c1835904d109de20b81aa84d30f941ec8ae68223044472e42678eee1f5a128c59b081d092e2f0876b0b6e19ec47081831fb21e520f6c7810f0610743dd87bd02233a3c14682990221075e9b3886c837f38c41558e66826b21b421041119ba64b2c72440b7875a0e84552409d8a724c6a03ec3db23dd017e35d8c6b1881012e17f82fd117100ce0f68e351a4d003656f8ba516b100060258001005600341bf842500be0f443d2800100560034025837f00be322405b803304a2092c1268111003224e202fc033013a017c02583cb001a1094166405f80be1bdc3818d2a80bf34ec37e8d26801b02740198135009600341e583c5006615ec2e187c5013a0a5c69d870304d234aa006c00d00660004015805f19120a5414b8c4680bf00cc04e8134801b00cc02582eb00fa02dc0eb805f037e20a43ed800100560e041df82650772281c1b0857b0b861f1415782eb0b8a15f400688a90342099c1f08add07c62b8a133cc5b19ce0d540d942658af615f41a441359a221bdc689409d8096000401586a504ca3ddc000802b009602740198135052a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17842cd853313ae058c15a91f911ae0f942108a430ad621b4437867b0496221c3bf8b0d0ed118e69608a5c826b0ad409a4269882e1f441aa81a50c7209a43b68a3904d206941d689d50b5a28c23b6c783089228e41d689d51236058c59f91f9146509a60d285e30b36101c30793230eda31540a5815d02ae09a40b188e312920f9415a8825073a29bc30c8d2d1665238e48582698eda31540ae8587080e4c8c3c182d10ec248348e789e50db2178c2cd890913ba0ad4471850513be423c3cc8f9704d11db6203932308922d0231ccb610c721db41ac8a268edb0eb41ac85ad143d18e65b08b650b36178c31c84e90f062cfc0b1876d23f229ca5b2c3ad0b36178c31c84e90f062cfc0b1835923f228825b1c7010f252d860d2845186b2274a189c74108a230d2188c311062605f25acc74123d92c363918b0c91131414251901f111213125abc2c50d212d2e29084cb24d63efa5a2c6b7021d04d61d683db258204d25a0c783167e101c29285e318aa057430c80c985a2473c2038ed503d2032259fc5250bc614cc252877f238a05cc35b921f1e9d238e35d83ad0bc21c2c47188cc8b5b0f9415a85e103da10842d6886d0cf623840c1923b16ed2b7e3be8a8d15bd212621c843b10912cf633b8a0e966f0f2c7658f8c966b03ac4c345958bc216521c9c787072618ea599c2bb039214d2591d19f021d2c860708ede900f3d3c0148243087d136e29884db0cf615844034b198a224a8258bd33f263d2c4e1618f8e9623048c3544b0b8f0e4062281c503161643aa229c4530ab12c362dc816124892c2e829860691c719ec44088e116ee1c8c35d88e30f2d2c161d68b7695eb13dc0bb48e3a3ca3e7c21e88e295e303ec1424aed88a2156249dc6bb127525c6265897111a12b96770883917692b4e06784fa95332a64192438f85a2352c1a2916104ca09141c78ad295c71cf471f4a9d877e2a72570c04f05092a5e54b834a95bf3fd47654add8112424256cc0b126592b461e58bd6954729dc26184dd089a40da54ec1c917b62a667d483228a2f145c8034a978b160e3c9824a918a4a47ca547c1b7036a08d2546c15d11be3d3c903454b856a0f9c2a592410841152e36e83e70a952a26145837094f7072453cc81f108b19ec42d884494ef1b245a04a6f875a3e7252ec86d2605212e284884a946b145c7f84a23a1e208d2507c76108162fba3d4c7a90fad27e63b0840b04cd26be4d78ece93c319b4888883884cf099c3e241bf837e372a066c51d0a2a4054066810e935f10242c4902a92ff18ac4bf484591c221124d4ccfd1a021bfc68241d783ae2d4a278c4f116791cc6098873087530e7c1d48a1893172d4c515497f8c621baa4bcc515145d255e37586a10985254e1cf83ad149124f615a85110e1924ee288870a83db0ad435d81ec91db0f9447648a98d761c223b6c3a90ed92116986930b1fd51fbe25185050bbe1b742f981651f9e1dc43f7483382c60e7c1ed8fc08abf05941cf818487f3157c967429f91520d5441988a9053e28d449d8a4507f221144f043f98f8e29ec3a985e702c60fa41ae89f906b2288c1e082d1224a0ad43dc86dd11f623f447f8887119e20b484583f90ac229bc78892890cfe1a1484a8a5c92771f1c53d8c45116e2402453c27b048a45f2419c8a906aa22a414f8833146a21144534833866e29dc4198a448f4b1dc42f987a490831ddc1e580e50dca1b8c0d08ecb1f8a3ee214fc8a9053e0d5451a4115822a1a4a14fc337240a22a414f884114f524e69948f4e908329e419b87d7034a2784420890b98aa052c46bc2b5261123061df928c91530cdc5294803a37a08f2064cff70dd610fc25386a101910a7e5228a79053e200c0d289e090070cdc3eb429f866e200c1978a5307e20a7c98148a7866e06aa450c4ab0d6121ee93b829923911d763ae834890771a1c7d048118a220e9c8c2883b197d1fbe47c88fd0fca22448d3462f8c5e18d4375455f91ce1b7c5cb43378352271c0d18a77066e157c3f74337834629dc4f08163066e28d48658f6a866f29dc408833688d3171c2e4839487bf078c9384337948a11a419b90cb07be299c53c9117115e2f7c3e48fcf14f50cde4e38337148921d614a82ad0e150cde53b83df14ce432c1d3833690bf1be473148558a1247222d3c42910bd0f7e25883df08d306a453b43df87be271a14fc86b053e21b20a9c5a70eea3ffc0a9846911410fae2db85c709b10f7e1ef83eb106720cc52943eb87d60f7c42a87c9065e29e40d189e110cf22ac432c3f110c722bc458829f90b219ec470829e90ab17542ff8a7b1f9e23fc6bd90cb0c09200e1d3839f17550fae1ef8a6710aa28d40b285d514a60fac1cf930310e2235c6bd89e1135a200c30348558bfe432c51a81a310a9217e2188e5c90ab17547fc89e09097036c3a645cb8786172a424c4fd02ed20d681788f087bf0f7c4e3480791624ab2400c7af0f2b17fc3e740c99e9e032426e43df8baa0f7c533893b148a2004529884914f20eb497381711f2a101406780f701ca03e4537897f14f620d465281431446201c15a850b115e22c46f6888b11c213ac2d483050f29212652992e7108b3214420c359144520061ef8801148a068c408ca7907fe24f449d85d50bfe27840b1880d14f61e0c3b091cf21964ab4458867b11c2204451182d10772) (ReplayFast.packedGroup 6 0xaec1ae89ec868301e492c424b80f24cba0e7cf2502b63d8c11e413580f2476a03ec35113a901e603c878b1f3a01e41ea813506ba183c1d6839f13de49a415d8a41082e073c09a807d0ea6058c1a08a4306ba27bc1f487af031210443dc82b511fe39ac416850f133e092c51f43d5826a073c03e83a905ed04d603c81cf02c601f43a9835d075a29bc1ac83e907aa0f74210841305a20e743be8135053e176c2c987b90ac623e447f89451dd620b454e899f13ee033c5724421a49a49a42b189f688270f541ac8079039e058c03e83ad14de1d4c1f4835d07ba0b4409a829f0bb6164c3dc82b50dba23e447e88ff1dd6233c4168a9d133e48dc4f9924d236227d21eec35d0ea61ebc4f587b9056a1b742b188fd1442233c9268a1f23622ae450e43d58c1e0eb4537835d00f20d541ac8a1713da49a415d8a31082e073c03e83550ea6058c1a08a3306ba27b41f487af0312104c3dc82b51cd623fc287882d145e267c125c08f04950eb60e782f700fb01e403e878b1f3901f603c87c700f201f41e583ad039e0624525839f06ba27fc15d8ad7082e10447c443ad80f21f1c1e1807d026a073c14f85db0b26058c1aa835d147627fc16881c923960aec46087a115320a14093889f0162206c0c0407d80f20d6403e424b819e3b8a105c2d915a1073e1ac81cf034a04d414f820b13a6176c03c878b06ba273c4eb839f02ca1dc462283dd0f6a23e4157867b10b63e742af837707960724988420b80f21e2c7ce8b61026a0a7c2ed8593039e06943a9835d0906273c1688a9d11261ee20e7c1cf0f8e01e20e7c1a513cd0326212918e80fb1f1c5144079a402114403e820b0192058c2ed8a8107ca073c3b08a49128e250c4a982b526060d748fc882518f221b443789fd14e6052c2b4856b029a053c06780d10cf6221c4418d67025e1f643f88079049629840478ee517b2167c7f6424b8b261a14811824a841703240b1807d08a2176c1ac81cf1502101c2c98949144e0b441f282b518aa18640a5818d104a207c1ce8eeb17ca2a620e7c07d23a9032603e81a513c901f622880c9039e058c1d687290bb60f9403e83e5075a164c0b18729102e04ac09785db124a248446b82b50ad6053c2108c7910da21bc0688eeb11c2221c3ec854312622c142c888770c8e11120e7c0c908a2073c394820b080e242c20b83ad06b204d43a383e5056a0d747488e7307aa27aa105c3ad0b26058c3948817025604bc1aa85db123a24641f288ed030a235c15a814f084231e443680d111c21f84582820a839f058c1d687290bb60f940e78a4b00fb1dbc908807d20da239a0e7c1630e520eb41ae89ff06aa28ec1ac8a290b26205c09382d111822852064c451019206944eb9211116e23ca064d1df075a11442ed83590a96473c36c87290b2606944e982b5019227745bb85d711e223bc4ed889d119e149c2a1835d115210f44e7867f219d032629285e5034a0b444838909080e1d843c1835d139e315479282651daa3e3c0ab80c90d6e1dfc0f487991df211cc51a893921e203dc0e788028a9706942414451826a0a7a1a0c3e9203e412447f8569105a06320ebcfd5166d04d62a581d708a204d491e81270bc6166c39f8d7d0f1614cc2fb85511f3a246c1ae835506820e7c0b28771188a0f7447c867b10b6060c1ba85df05862b444fa434193de28ac0e4808f05762b4411a823d06860d04247491b879604f439f8d7d1d9a42347c6876b128a0b0c48d839f02ca31141ee89649237290451f88898a1e434a2a8c13508a248f43c58f9d07961b2c29280cb0aa1152e2f1859b026a114439f8d7d20b60f040eb923d027a049c75b85330bee2b8c846888920660b448a781b515be29bc2a5488988a204d491e813d0e7e178c82d859b1afa2b8c84681a50d66075c3a987af087a04ec75b835509063c4c48d8a3107d2177c4448a33011e03847714ae3826a114439f878b0b963e720ebc13508a248f409387c715c629b42ef8b0d03ae292a586c13508a21f1c39f878b06ba0d544ff8a3b23963e72571c13508a21f1c3c5835d13fe49a47ce4451826a11440d287c706b2274c51481630ea60d744f58ab9811e28a41f487b90ac623fc510882d23fe3b8a547d0bd072d11461ac8a1d08a2287c28781350f8e434c5144451826a06943e3835908a24a3c0b18a8f07523c7a547c75312263adc3be8b3f0ac6288252ec4f518e125161e58ae28b4f10bc2d3455d81961572329c76126b50e9601883a487c313041f041c78cb2071a0a3c653028d238e18b912290670cdc55c4785951e45f23b6c40725f918e61dc8faa8b5b0ee4743448386aa27521c9cf6109390c7e265831f11a10e063c2921c863b178c2cd85f70a6644141c088c723da05cc0ab83930ec60c72134c17509523ce2125c6850b32120a09ac4170fa206941348953026a178c2cd8533049629ac4f28a490bbe058c1ae83db06aa27f451c8761056a47e49818833104a31e45398a1310da02c40a580cf0a3e3fb415d867b021e359c09392fe849709a44a981350c7209a44a98a410b5a275a09ac1a504d2112409a894513ca254c524816306aa0f6c51c876106b2289c5ac82b523f231e453980cf2506423c3dd82d5241904d613483ad04961db44b8813513b51db629285e30b36275c51f8163089647e49938a4284971a142cc8b17075a)) (q (ReplayFast.packedGroup 6 0xc72128c1a5085e07b42fb839d11761f1c307860d0c1627644958a57125e058c2f0826f0f06281c1df8a1b2522269444c8761080e473c15d88e5149e095c6c988e711e23c6440c8183030a049c0588251021e1c74067890a84df058c52b85f7079e0f4451e87dd0ec209bc52792cf11ce23c478c8819113a42d405883f50a660c4448580cf021e0aec6a78a9687eb178414f83f50a5a474425b8ce084df0e7425880cb120e0c4495f88a91e32222c48580cf021e09bc4258a509217058c4cf818b07ae42ba483c76f0bc20a7c1fa852d0b2642b48db48bb885e17fc1ce87d102fe1e2c45d48efa09a25d478c8729257e0a7a3eeca2d0fba0fb48268a7b13e123b636e8ba691330a7c44c8a1a91d3238444f43e9a02a0fa246cc3bf140d22a6527831f149907b603c88a9034a07b446c925491cb2cfc18ed1e106392366292878b00f20d744d989b511b2236e1df89b691b301e420b839d07a226f406582bb02d20f6c08780cf23ed07b60d288a900f249540f683bf11af01e44db41ed80f20e744d989c303da26f22abd1cf1f2a1b64807405f80f2270c4de805f138113ce03c925280bf1a14287805e887f220447091e485ef1aec2ab4263873a0bda12bc533077e1e0c882910302e610fc279825704c6043a454c8a9116e22ee1e58f9c916f01e492a48a980f2272a1dbc7dd076d227e2ec91b6912700c410c858388fe160c1d2480384c22d7a390c8030e41057e0af850690ef04ec3f14873846e08d433691be8e433a646ba847d1d2514067ea87211d9510ee5d88500885710e421d8af4849b1a94215877d04991e963d28cca90df089c18647198e324072436c07121211e663cc8e63044235a242ec44b1e2d210603288e4817f02fc9ab45b7808a424a0edcf430e7e41520ecc1db03b21884861436d8b6e0db2194c329143520962dc9066902f0a74726480390063a5423f8d72900711e423d8d768fe319b41c347b98bd20b123dac65710711a560aa81a0817f02fc6e382871b8902fe14586948177237c1a540038176000c05f47a58002301a3cfcd0b19f6150462c4799843a086c6bb445d88ee11723c4c47708f6411c74b477f8cda25ba1e9c25f07a51cde2458f3e8cbb19741368c0c8e1b00e498c84448d9f00e426083e11e5602fa356c3cd04f5157e2af83d907ce2ad22eec6dd0bb91a4e35692ca8a032ecc5db850f1771037628080dc8bbb1b7c56343cd8d4a3d6c1e682528ac7048c2e6455f955e0fcc55f41ed87b61dbc2ee81ec8aaf177494c455395f61aec57f45518dba27322a5cf5b1611104e31186310d9d0fd63948a52868f2e443948b94827f04fc95c917084e31464252922d1f15069e0d289d882ff09c4508834704e2069c2a88a7f148e1dc40b183f5204223e442d8377047e0dd4512841314fa0f2433d854b22a20bc42ef82b902fe2b645344551868e09c40d38a7f07763b1451b83ff057a29fc3a983fd0dba3fec72e8e8f11fe20b48a8908b133e052c145832b070e39221a3c7d504e3069c13887cd0f160d1c7ce454ba04223e433d82f117e50d1e2a8816300f2286c3a9834714a6166c2a98a3d07ea3e64604885d0ac2236440988db05e619fc3438a4d13e2149c5a5808f149e23a42ef854b14a1154e03c8163143615441a38a530ea624ac49785570bce0f0c4d5855f149e158c526855307fa3fec47e88ff112220b48d7818d133e29440a580cf1c56492466c4563949e166c29987530bee11dc2cc86850a1e402c1628691083a4324338866d0e46052c3b48b5b11b2294478c851f15a6062a2afc3c30a4a032c9268fbf14a21b743768a4d0a123a722abc0792521154603c8a5884e306a43e8426f8bca09c41378a348a9714143d245498f0e2a3a007c00f03962b72241c7890fa1108608c9102834f069c21089e308a301e40d18a54884301e40d287cd13b10bce2cc868505e61da20d3c7cf00f2108450d81a713a5108621081a713ca15244f3442180f2296403c854914ad104e39585e11ef50cae3b1832a88230b4481983cb1f1a4cd42ce8ade87d3237c83e43dd8dde0a02064c1c9079603221eac4a50a3243b45a243ada5be4c821d4c2d115390e7e0e6828484171cdc10543418ad64cc213bc17701ca304a125d08d050907961628692839f17847c241358aae3cfa03cc079082e06ac12581cf026a01e45088f1d1409073e125817103ca10147ca80e5026a01e40e78a10849704d403c8a11142a22ac45d887303ca092c5a98a04849704d40ad8c5506b228020f2c13503c9073e45588af17be1d4c1f3879f1eb20d645108fa314e504d609a807904ed04d612580790682105c4fc86d908161d840ad924307aa22ac45a88cf026a0eb41ee839f0752249c81981ce87bb0f5445588bb10e64c0c09a8341075a0f5445588bb10e6092c3b0815b00f2105c4fc86d906b20f74819840b248622d44678927039f210415a835d148627bc28582bb03921c3433f81ce87bb4c0c50c43d580f2105c0d5824b00f20d0420b89f90816056c1d68a47073e250449f8135056a0f641ea83cb2066397442082bb13c227ec3438e8a87ab01e41ac8a2486830eb41a088ab117621cc1aa898a875b092c09a8079082e06ac1e18615075a3e548e780e51fee283a1d6d1d906aa0eb448f83c308360b5c0b887830812056430a8243171a3c4c0e48a22875b) (ReplayFast.packedGroup 6 0x2dc82086d90ec2102c0ad84430346175403c8a3d02ca0e8c2cb850d07ea22c445a867b1dd6233c6c28a5307ba294407286e520fa0684526816f0a261a148e48fdd030a281c37786b3055e02c46e48f0b04fd0f760d180790886165c2ea88ef07ea22c47758d8514a617ac45a88cf1166220c33d88af1116034c05b90410db2102c0ad8761248617f428583dd0342061405884ed149e230c77d927b149913b6497811b149a119434288dc87bb24bc36c815b2486033c1ee90b909da293c81a8465149914360d180790886210c52b444381a6068c03c8a1a87df042424a431f8a16144c52d41598a22142c532415380f228f41d38a56822f01e45bf83a7170d037e894832c81a7068c03c892f1256034c0b8831f03da23ac3be8c85145a23bc204841b0c2a056416b824306ae27c40e482bb1445034e0d1807901a628f206cc1ed2445034e06f88eb0eee068c03c859701b228b40b2831f03da17f41ab89f1039249a415d8a4f0a22034c52985330e7e17ac43586ad0162491c87d40d3834601e418f88eb01b228b42cb85d507ea22cc1ab89f124d2293c15d81c911622204457875702ca17bc26f8a4d07de175418f81ed0a2216a444d87731116068c03c892d125205947ad8ec314a21b7c790904f01a615a4233811708861acc35c828502a602c409788c488871dcc2d485a3098a02d4221815289bf151445d850c822f04ac08b43ef92c61a7c2508ec314a1037e0d180d90baa01e451683ef14b1036606c81a300f228f206cc0790346165c2ea88eb11de0fd4457888b125e102c0ad876124861ddc3e29033063e241c391873d0f421e8c8478a5101b21cfc52940d980f2068c2cb85d507ea22cc44388b11dd622bc445892d12521f1436c8165063e07b429685470a8604bc095843d01be293c2218f210ace41ac82780d301b21da43b987750ccd037e06584df0b92037a483c92f08161d843bb87c50db2056c921903303da16f452783dd03423f4459e8eca87bb033c07290eb14a1092e79f824a81bf06843e280df01ee0f721cec0cb073920d6288883487eb18041fa48ef8346493a18fc1a3063d23ae0d191d68ebb0ea440c833685ab0b543ae48e5916247d246dc2c3064d23663a0813d0659233631d8ef50b561aac350827c91771c8c093832c8623174c18848a983da44ba453c1ed19b905ae0f68fa6814707b4051411782d6045a451d1d9252100b60168f5082bb057492b47a980be1ea200ac1ed002922660f68f5690e307b48bc486b83da3e323f3c1ed1a9516fe0f685be8be307b464b432783da0c9a196c1ed06590c960f68324864707b419143cf83da0f3a1dfc1ed1f35054e2f88152877345fc453438f877e0e3a18dc3b90fcd09a6968831a80430084134478d8bc61e3235fc1ed0d7d1c460f68710908b07b454c429383da0a4a1e8c3d1216120660f692c290130f44783471d87a22f322cac3a70b29140e04e8b10884f174428143b1876241521e5c4c1084d0f1e02f8b72878307b40e9832d009209ea1ceca77050909be285851114ea493453641ed87a209bc02f81ed07962a8205dc0db01750c7e03c8a0684df0f441e3807904dd07b61e883cb03da0ad403c83c1073a165c38e87dd10120f6418f90790ba2270a404c2b500f23f6c4388d7b135a2a6a38ec71d0fbb01e44de471d80f23f6c4388d7b1d8e2a7a30cc6850b1e1754845913d0ad612042a092d68c17017c0d541ed83da0f421fad11707e9180e2528519241643b435b42f592ce01e44ca41b7836e0bd22ecca8500f22c02297c729148912fe1f8809a858f022425f4117858e045a26dcafd00f22a0a22ad2a31155114e9518ec687f33b9c8f543f5949e0fe452643db86fa270a04dc1650ede17bc26d92ad07ea22bc45888631e3221641ed812f0256422c1bb930d01364bc40a78fb687db0fb453c904c87eb174c1fa4435880e18621fcc6030a163d2c52843f5a52a43ba0b3c4350a5e059a1edc52d0bb21f921e8c42f00be1f5a1bac13d0b3a114a194cf6714550c7634389ce86234a048fa42f58a5225da131c59d15d9095e2f4845482cf1dbc0b28808805f00bc97140bd8a7601e419440bb909640ec85040699a2a059c05d406580ca01a477e405f817a01e402f81a5136507b6217826e834f14142f0876f02ca0fe205ec42f034e017e12b807924aa095c03c88db04c61f1c12b81ed00f203c44e5839d137a1dbc1ed816906ba0d544da89bb011e0ad498f91f900be21ac4e2885925063be41ba80bd1625098e12b807904c6273212bc42f137e10bc0f6839d063a1f1c17a83cf02c6295c50d85e11132166c2f188f704ae293c1ad8d9313e223c404788191f5e402212bca57113224ac49780b704ad0bd621788d9063a1f1c21783d103da10bc08480f10856182c30687c702c60e7452b892b147a17844778a2d0ec20bd452792cf11ce23c440c889d216a3fac1fa812711ee31bc1b9808f07d212444f88a510d0e141469188a285eb10bc3e38a5711de28b43b0876f03da042407d860b0c1a058c2fb839d0962241c299831111ee22a495f831f11d61a1478c88590122072448583f101b621141bb8a51119a0a94145928505e90c7621785ff073a0c743e84475a192122423a44b780f22582128c98f00f2257a0f6c1ed085e09444df431d82fe09be1e58a0684af2cfc94891cf080e))) (q (q (ReplayFast.packedGroup 6 0x3c6444588cf140a144435d91af14860ca415e83188653165c2ea9013133e052c83e8a3f23920a5c93b431990ea199c43d8a3e811b1474235808d07d10c460b38a4085ef175490b8a6b1632422a16ac51108b644c48c242a3906a0bda12bc0d315d5060e069881113b9059e0b38a490546058c0b388ab1162238433d88af11161e5401d85e90baa095c05b8a19075e44747c98351030606143c985a91456049c05886b3080616ac265920b0db228fc2738a4284af058c45588af1e320ca401d840304ae0c6451f42578806248c49388ab116a233c4598883110e22bc445803b0bd21a142898257027a04ec16a884b14850b5625285190c0603847f384f884af1a14491892704ae41c42b9857705aa212c5218519216d0a8e06989d702cf0a8c0b38597255a22bc78c904d116a233c4598883110e22c433d81650f2a17ec01d85e90baa28e42018311016e289c2d583a317e61b640c281270162132c53086850a2641c4383835b0aee458435989fd0a06482c1ee43118b2e4ab44578f19209a28e4201803b06220c662ce84cb08962344291874106323e3c1a28495092e19cc61143118b2e4ab4459888302ca00ec2f485d514c21a142898a1301960fc405d913d14e61204252851921550a8e0b38597255a22bc78c904d007614ec432416781a6279406981671086274a0b3c76f074e05942cb803b0bd212c42ea88ab12e23f841fc831111621c8c09386b30cf60614058920b11b6165c1fc81650baa0e9c45588b10cf6061401a88b5119e17bc457816710b23f8439287270ede0c44069930d06f206c404b869d01721ffc1518289117a3f743408b030a16070a095c12b149505260a48ae685270a4c4f3429b8baa4a8c30241c3a47e18120a4cfcf15d104c64eb8fcf13cd04be3ab8590825717547e68b4d1455026e13784e480770cdc46a803b066e052476388af1e32058c098804b9ece285a01dc33711aa00ec19b814902623b1c3e488af0fd628a201dc337029200ec0258c0a80770cdc098803b11721ca4513403b900204c40a1809b0e8e231c1ff833702923b1c45a88cf1166221c45888e10cf6058c2c785d5025e04ac5148a271226245c8e78729193e1b6450083bb057a00ec0bd833114021d8448b891312222454197836100f20a6c4f5835f1e4a214442987db105606cc0e183d71b6a36646d782950512072c16d8d91217636721ebc0c701820bbc69643319276496c694403b830a1e4c73480b10d661c0414082851d46091401d41498262052406989d2855b3d9c51d429b8d0e114c3b44131813604c426f8331066e0a6c76388af1e32058c7b38a3b08021e0c3e48a39066e1ca476388b5119e22cc44388af1e32163c03c82ad0ad60f5a156d0132116033c14a80db055a24ec7ee8a3312f228c226fc33705363b1c4578f1902c63d9c198829b14761f2420083371d8e22d446788b3110e163c48c891d13da28e4343872920221da4097812b08a71d3c2b587550ea241dc80986d90566035406886b50e110cc619b829b1d8e22c4775858f0baa0cc41b2c2d1108a0ffc3f383a90b5a008c5e3433187fe0cdc2c78ec711623bac2ea82d1108a4c8c4598887115e3c640b185ff00f210d43e78fbb1f4627fc4a7872302ea1a1c3b4881511be074c263429b86620cdc14d83650b1e034c2ea80790eae279c20087830f92279439486051166221c1ebc7690cfe4c5c263429b86ca034c14d436581a62752198c33701a6175419882d10b1e18144588eeb108a2a742d68dd912e50cc6069843513cd04c634f8130863b07b4368429b86ae273a098c3370b1e175404d81310c0a22bc5ef80d305271d644ea4131866e114c3d785ff0f9e0ffc19b80d30baa3eec391875312120b442c78605117222cc093888706461da42d6831c81370cdc04d81310a1a1f241498163053623545b6429b86622862149c0d315ce1cc457b41318a1a1f24098809b14920cdc50282bd1d8e281445a88cf1166221c4578f1903da163c80881270536072438e829322750a6e297816313de1a1c3b4856b25b6063406782b3055a036c7ee893b148628fc28a8a408263168c04dc09b0a1a0cdc3e481310bfe0d9451340df81a6279204dc50d0f920f5c19b8ec7115e3c64826809b255e28e204dc50d0ec20cdc2c782eb07ae3b1c4578f19209a026c9578a13057a252400a8ec7115e3c640f683f12142422c06780db029629cc16a8349069a0b4c06f91bb03920cac696839d04f629ac7ad84df19b2298206fc9fd0d0e0acc7368fef053621bc06f43d78a1a1f2419b80d3255e279204dc3d70806246448e8a39074e026a286c50d0c32292a34fc453066d186619b84530a1a168e06989d68a1b143419b87950b463f3413782bd1d8e22bc78c816521420fc406d8a75249a29b430c8a630852199a30ccec71166220c4578f190c321512333c0cf19b214747ad8e6b0c2b0a2c72845a39f9a2852286c0d313ce23d419b44ed8c5a18cc37484f4837706ec0da832489d70acc30085130d1248fa221c6f31cf9109e2ba875b081d0fd66c98351146109fe17f93148293235419b4131826217540a48bf281a7068c069827f11450f7619586ea84ff17f406988ef016e068c22190410db209fc0b88f95019e039403c8a511156109c45788b1149e222c7758d8514a614cc2f485cd094213aa13fc0d311de) (ReplayFast.packedGroup 6 0x1e0c8da80450076024c0e8816703e214a41a889ec83e3424c2db88e30db63e0c8fd828c83a3059c1d78cab1e86156c2ac85e90b1a47ac458818591c20fd20b3ca1706ae27aa088c03b016601143ca83bb08020af4919878302c617542ff91cf03e20b6c16e81f70126059c8d2908122b2407488486eb050a02c408180fb07ae43b42da811123d622c433d8185075e07420fbc127027e19240278049050a13540e883af0a6219ec47241d193d6060e343820e82cf02cc01d80450f2a10048e781f105b61b641dd82bd2466175404981831956059c4f584eb1439060e36c803b1e86156c2ac85e90aee16342ce865323d619dc07e88b111c2060c1d787991b2627d20c1ca1f1aa20b520b3c59d04c60bca09ad23305020a141218245039618ec46f832a81271a5c31f861f012503563438fac819b48cc84f40938c7e091c131404581aa058c0598045080220345f182ac808b03540f680b3007614cc2ff9233008a0b1c15f87cf0f060c7404980cd021203c4041808f0856443c0148f4f13620e542f482d9026a297436c908f03a208dc33f82d5141504d62ea85ff0876181c4578f190f21033604980b30bfe01143e78783063a0afc0f6923301aa00ec066823b047a450488781d1003200740398167026a0f548a581832202268c1c84183a1461b5c27e413581aa011404980cd0bfe1f3c0598783057e08ec8878167063e04d20b3c2bf047601cc01d859d093a13fc09ac59709ca280a066c093016617fc02287cf0f060c7415f80d503da058c01d80cd026a3c343af866d20ed04d68d1867f0f060afc9199141221e19cc00c86910c42093c8808b570aea163483b91eb0db21bac45783d51e323d9c16a8b4e819b024c05985ff008a1f3c3c1831d057e035416381ed246600ec069859d0d1a059c11a80cd019e03e4614818301c211bc24b885d02b24d4c82c40cd819a1a34347859d0f0617ec0f6923302ee060c681858920ee1bac77b8631220204d42aa87430916043a0c1c31d03da48cc0148f4f072a0e5c16c82492139059e346868f016617fc3e787830bf60afc9198163007617548a081f71de2007403885070eb61efc76f81350e66043c27f8607115e3c644458a0b1ece46bc5a841358a6617a408d8b0a812702cc2ff80450f9e1e0c18e82bf01aa0b1c0f692330392024c08480fb01e2020c215931304f5024e06a80b30bfe01143e78783262e072415f803b233e08d484881eb01261a4436291bd113242fc09380b10b2e41ea049c057003a072411a807103d617fc3e785fb03f207b491982eb08ee1a3c8c18f790eb61efc122839d1dbe0e4413d810302b2024c7018e091b820a2c707404588620354022816323ea22bc78c8f67140501162ff80b303da03543ca8783236a058c01d85d502ce04d41c88469072a060c14686db0a52042407d804501223124876882508760c620c1c1ed0722090c7c18783063a46d49199335030604240428c29100d060e7b0859d0db63fcc24e817709fe03e401486071a0622bc0a58f190306062a09ac783236a04d42ce82f711c60c4217bc59d0f0646d41888783236a07b49198533062a074c19485e913460bdc21b810904e20a3418f8318865317fc93285b505ee042404890ed08760a3418cccc3183d04d63c1831d236a07b491981350e823b044718529051a0bce26582f3018e040c0608f6101f61272179c27b050a091436641358f0646d41798135062314a414642f78db60a364f9828d13d904d618a81350ab10bce3c1831d03da48cc468837505e60cb417b810901f6021413d824318523e5a17bc2f7020603041c942f784f614d4121854d238d0bce1ba88d105b21e0c18e91b50bf607b491981630a66175418a81d524ca1564880843704be090c1228f79005241dc6af9183010a423c0a586db021e13fc3039059115e3c640c1c0db1ece2c520b3c783063a07b491986970c7e16740ea88d9058a19543289101050a090c08180fb1ec2125a0afc533090e357c0af412d982603e427641298e72225a06fc2d1068a037c00e919c81bf1f9c122824305a20e0406b8323064a04f409d874117f5035e3f382430b7e07b491981d303aa237c1c740d581660ffc168834503da11a43f39233007647d44578f190f2a1d846ec8435239e10c44858819239607240f48ef7019e10ac66c81090d8902ce069818313ca02cc0c1831102ce0fc417b40b38306037c06a83110baa22fc0c18167115622bc4598f1910b2221c5358a131502289c4a38943080602dc1d185110b561b640598a7307e2428484585a70ad60a2c1b882f3057a199c53040b38baa22ac458867b02ca0e8c0c280b317e604a409685111166221c457888b0b2e128c37380d7172e413c2b387e90ee61dd4233861d0e5a1a0c3b440d585d6165c197831102ca060c2ea8079115622bc4598f191116220c18c8a13057a1e542018947128614441f890a1235e422c89e80d101aa29cc0a6866714c21a1424084410fd2215c1af81f905661a5c73643198306059c53543119492060e18c831102ce060a18cc5a306230c4418c803b0a76034c19491f510864ac41c58862865300ec29d832f10cd0c660b38311063220449588a3086330c44408816706220cbc1d382eb126a24cc2cb84be86230c4445588af1e323f8c515431186221e5420187610076175445588af116a)) (q (ReplayFast.packedGroup 6 0x6160e886c500fb14746144045808a1f2c4f1807d008a004c3e5804b030a07245238a3707da29f20c2c07d008a1f2c12784f080fb01143e5804b0802004c3c1831d057a1f2c1639233146e278c4a0875702c606148788be9039208d433981e3146e05444a08783246642448a0807d07ee3d9c094882110460e74427889114d20ce48d782c314e20c9423487d2830b1f2c156404580261f2c02582bd016622ac45a88cf1166221c4578f1908021e0c18e82c7246600ec2cb804513ca2754484875706ae0b540e490f117d208d433f86730ed21c8c44b832d073a3e5c8cf89dd00e61aec288845b0e1e1b6436f82970532277c1d68dda808b1f2c0b18f670089012e4e4804b139505a615e843518aa0b445ae82c7063618e40e4858711be230407880f902c3014424b86c48097165c2e9804b23ea22bc4588f191dd605848fa88af10b23c64201876100260af40c281c91e4a4c8c48289b3137a0fc43b78169031a052c1a4826385860b4c1bd8d2d235906168fa88af0806174c15e8184839f0dd41f441859e3226cc4da89bd05661a1c1f890a11cda333c06780db0d2e338484b89c482c3100c9918013057a10d42f88c551daa1f9c5ae91cf06ca07248e5875d02c217240a5858703d23bdc19b873912a2062c0e880cf0fa5012e02591f5137622bc78c89bd209a26ca025d1f50f06004c200831d058e48cc02589bb1166221c457884d0b2e0af43ab8357136a072498b867f234626cc3b490f102a20fdc391823507be0c92025d1f50f06004c200804b137501f689488088097165c1ab87571166221c457884d057a26d40e49317011e19fc11a89b30ed2078c0a883f70e460ce41618324802706a4025890512822524009890880971f3c03e8185009626e40598a24830b1f3c03e804b030a02cc1318a4714fa05943b781cf11ce278c107cf1910b242841f891dd0b4d061602589c91396210c4de404b80960612041d32306620f5c09a404b85de02dc15e84030b561d84025908122b21bac041915080970af420189c922a2012c1078a7c85df02dc17782bd080616ac3b0836f21024564375808306a10dbe177803b08060af4025835186b60b52177c2bd080602dc2d5876106a242048ac86eb06de020e3a3801f26463c94041808d0d8a022487881cd05dd0d4615e840306a20dbc025c8c7016e16ac991804b039a04fc19881cb10e61a8411e81e90ca243ca025c8c71956012c0e5813504c21db21b7c35b13690d4646382bd08064c8c3b0814319560d6c4da8f2503960f5c3b68c49026901f603e818586a2289203ec2d9030a01f40098f6d14710d464dc8a270026274a198c13f018e2b82146c9c9051a291a194c6dd07e639c218fc2f115110c6644288bb0a890ae62a5825281af072415c832d01ae44ac21292270782458c85f43118dfe398a17bcfa50d2246f489d42f3810e435a16fc7871e9e00a41ca82df0a910b763b783a702ca07240f682b9217e09f4058823f070a42d43918813064a21648b94135873e04d216cc351146d035e196811d064901261ff804901be0b4406b8845066d0b5606989cf002627f20dbd19b036d0b1e1dd84010f06007a156c24f13f504ae52389d70b2e04aa146c17f07462892131c26317320e8c5be4263875e0e9c5b5424f86ae28da124c4f709f211c41c3420f866e050c84341f7899a133a0f8c3571375074607880fb021209ec142842b1dee29dc27b85b50a690736021813e803f008c00c8011003e0332022ca371376011451c418586a226ea0b3c8ab01a622bc5ef8292812744147a09102810748cc0e681cb11c61c6438d8a8d0691012e065825f22024992024c2dd230d004e05983bb008a00ec3ca84010f0648cc00982b900960dbc09f804f0086005c0249091047a08d413d82850ec2473c0f48ff7011a46f2025c03b016601143ca80130776100415c85fb0096420404180931f4a420c60b808f02bf424411a811180e2460a049d1592102469491987830a661d848e78f250dd60f5c04682850d8a438c04485e904e1020e8ac9081234a48cc3c185330baa072c80e871911c618441c88f8308d20e54375824304e205cc7a780e121da43c42398cd909fe3c3430381d111620ebc0c2404b807602cc022879500260eec20082b90f06012c6558083012641dc2ba875f02ce156432a8fa481271efc0e8823510e62bc2041c7830ec23c944638083047a03c408480890856024c94e80cc8107473c919866d0106189432883d70509020e46689850d21012e01d80b3008a1e5400980d30776100415c81cd039604440b3907702be012c1d791f5116223843958ea316c639a2025c40120ee0eec15c92330f0617ec0b1803b0a66074411d80f10212020c2158f4f019a0e5409082df0a9219d402541d18bf6058c299910f00e601c4025c58b0b1a47ac4578f190095057e95d815e82cf48cc2ba875f0eb6109c27485b90a91057e2fd85330f7e19b4348859d099615646c38737091e3e0c880812104be057c087411183961e0c2fd8761239e3c9436c809306920b6c0668439086e13a4283855b0b1a17a48f588b111c204441d78d93126d04464c089830d0a0b52049c57702ae13a4066401381660eec3ca840124661e0c022803b057a0444049813f009e004c00b804903ee09ec1429077048a15d46668f791f0648a2049c0b30802) (q (ReplayFast.packedGroup 6 0x1e2c00280b307fe005499188ab115e22c444588e1002615d42ce91611e4a0b6c50083af0e56243c4e88a090f262ddc42586b3141628342f486b72415004e002878b01660ffc0098a0b003e0ebc500401f915622c4470802116ee1cac1518b48802700143c580b307fe4c8c00985ff003e1f3a010d3230f16004c00f8a0b115622c433d88e10042049c5bb87230ab210f43958b470a2210fa010c5d31f3e439200fc4e90ec217ec99185e902ae42048ac801f081e1fec3118f1b0042237a00fc5e9239e42048ac8367095e1baa00dc6ed0d61005600289e906b62802009c6d30bd213a42099221221248a488291030c761e1c0b986a50735003e05989b6800b001400981a30f9a00944f140058036005400983c9057a00140d1800f0f9a00943e4866501060724934804902c6291c3b88fcf181224fc4a08a6911f222542ef885b003e2b4419187230e7e049c8658547066d007e0e491bb04c5005600987c90029006e01280130f9a0af43e4801b13f6012c00f801303461f3401289e30d0e020c009873f0bd60af400281a3001e1f3401287c90cca40cc0248a471812250446586dd056620ec38484ff0d6621ac2e3877b078a07540eb876306c629a43f791b114e2073c52f401f80261f240d1800f0f9a0094332801b00920cdc4fd89e30d0e176c29685f302c6291c3b88fcf18121b74159883b11f2232c27f87e50e12128435984b314d2032c187401b802600563e6802514fd0016007801b0106001400983c9057a072400a85330bd61cfc56888a90c561c7c17b8fa50b3a023c6be8235212201c424740158106072400983c9057a035c00a87a121220f14047862905ed006e01280130f9a0ab200ac01b2252229a007c08300260f2415e87c90efa003c81983ff05a2007c18e87e7025a25141228bfb018e074c14287a10649003e041800f00260f243e487cd004a0af4214877d003e17ac39f85cb02d604ec09e81bb025a0334156820b03922cdc87881eb0469003e01280130f921f3415e8083002a04b4156800f019210a40e4801304161df41e482bd003e0c743d090f104fa09143c2408380261f243e68025051a02d404d801307920ffc91982bd0f9a00944a0808322a102d600987cd004a0cdc512801303461f2402487cd004a361444a89e30fd629fa04dc02500261f34512802500261f3416c4049804a004c3e689c8804b034405a809b03a217540d180490049034604d845503a102d600980490f92068c0e888ab115e2f7c09883fd0137004c3e481a313ce04ac0e880130136068c3e488ab116219ec4578f19026a012401d80df065e105c0b1908b031e252c4a68569029a053c06880db14ea49344388a6d024e45dc05a87d910a20d7c45588b5119e22cc44188b10cf6165c343826f019e175415980db03861c3c53a86d9249a3b7c4388a6d14c6049c24084c122ed04ae00981a30f92279c1f880130f92012452540df8baa28a406f90dd1431037e45588af17be0ff40a4409b802601240b4813f0136095c2ea80d30bfe4374095409b81a6026a024c0490076004c0ae83ff01be004c09a87c9009222ac45781a314521fac4e9415d82ce012401d80130e7e172c3e4815d0b2e068c22a82930bda27720b3c135009205740d185970536274a0aec01303461f24024809b8136279a024c013009204fc1ff815d01bf0b4439f8ad101bd01262cb80130f920cdc2e7813f1d8e22c4775815d075204b4024415d826a26e209fc013030a068c09a89b913660ff40c681f124d226d209ac167027e074410785d501a63e444eb408393561df40db87a1026a020c07580fb02ba161479241b793561df42f58edb1d96024c2bb832a82cf074401d8013027e1ebc0698597115622cc4438167025a083c0db88ab1166221c458867b115e2f7c2cb87530baa034c34c89db0dba1da413f902d060a3e7a0dbc9ab057a0ffc3a9877d05d60f242ce81b70e461e843b4835b0cfe079c4e7420f83a222ac45787eb027d079e04181e72321059e0e8813f0f5e11540b341e382ea090c36a413f827e004c0e883c90f920af421485d501a622ac45788b11e32216433d8a4b0746279c5f983f121420c7c72e413f8026074401d87c922de26ac09682bd079210a40f192330efa17ac1758297027e093c0498edb0aee3b2c195820e849f1e84127413fa4660bac07580c701f604fc80483d70ae60574107429783a2004c3e4803b22de26ac09684290efa0bac1e482bd0b3a06dc3d0820f01062cd409a41e38efa17ac17580cb0d96172c94d83310e461cd426581e3049f04d4107c35b13fd078e2ea90c525ae298a04dca3b0b2e026a0e8c1850b2e004c0d189b307fa1fac0c688af249a0dfc30441b78bd61df42148092831b165c3a987af0bfe270c1ed85510ba243320c2c0130f9227320abd103220a055c1a441698f92004a025c1b5036d004e21781a30025011659081770a3a13d2009c1a90f9e004c3e5804b008a06340b481850f96291c53e89e302ca1dbc1d382dd0bc21acc3cb820f11cd061600980450f96012c0c689e313f61f2c0c68169148e29f41d383f10566169a0b4c2bd08064c8c21a85f118aa3b543f382d116ba473c0b481c9239605cc2c381e911823fdc31b8017030a05020c6c40326460af4059803b086a315476a87e716ba473c0b483810392472c2c381e91fee) (ReplayFast.packedGroup 6 0x940a64351807e47f2046c1b90119093e02f824e83c70a040f141bb837600921a4c3bf0049076629981d883d709ec0f5432b81b60caa1a1c07906ba2a5219cc41f05a50cc620f916681070ff437080830f6d0cae3a987b30dc2020a192c05f1956385c0a1811d220d0c166508ca70f1e32420e2c5c30b820c140e28d00803b018c00e41cb839609fa18fc41707ca0f9c2ec42c99e761f6c16482cb0016185c120431b829e0e62185cbbd177e1732182cd331a621732046c66d01190bde168804a812311dc04842638bfa098a049c09307b21c5217acaef1d7d0bbe00287a885bf19c40e842dd8af214dc33e81d085b70d6416a42d980f2273216ac42f03da286c03c81ed13710b4e0a989be858f2a9403c8b68857f0ed403c83b2857b0ad455b41a383462b2c55d83a11561068e03c8b93074e2eb206cc0cb01b1004e0d18012803709941564013834a1f52007c01b001e1c04009424585163932025c2450095078e0f1804a807700ec02542bb86c6012a010c0210095083e107804a8417082c02542ad9522012a151d0db009507de0fb804a8497092c02540d981b2012a0f5c1eb009507660ec804a85370ea402541d183a2012a0e7c1cf00950a5e926804a85271574025428da60e012a0b4c1690095059e0b3804a81af035c02542858d86012a141c6c1009509e613c804a84db09b402541cb8396012a0e9c1d3009509d613a804a85030f0c025425f84be012a135c26b00950986130804a84bb0974025425584aa012a12dc25b0095096612c804a818b031402541c98392012a13fc285009509f6364804a84f71b1c02541d583aa012a13bc27b009509c615d804a8183030402540c7818e012a121c243009509be2de804a84cb1b2c025426382b63fd212bc5350095032e065804a849f179c3d6424d8ece3a7a122c1c90645023635580d0801b00340464021801a0082107c00d1545082e00682de80d3003403441f1801a0fa20f5c00d0a01079e006827083bb003434a41d9801a10420ebc00d167d07460068a76839f00341dc41cd801a24e20e1c00d0d6d06de0068422835300346fe418f801a43c2070c00d01c1046e006811a82ab00340aa418d801a1db20c2c00d259105de00686be82d7003479c4169801a462a0b3c00d1a59057600688de82af003435340a5801a02920a7c00d1e9d053600690fe8293003484e413f801a423a09ec00d1fa904d60068f96826300347bc412d801a3bd2095c00d17f5037e00688c881af003476540d1801a18ea014c00d005103363e18dea81870c2c70540b599a62c1c629409d813a158a040c26b16bd0096002892b000a0d64012407da2fe012a013c27d0095008e30f9110803b00340dc90ba802f359410a8e06801b003405a87c90259003600b800502ee18cc31686250d9a00343488023131a265c4c8850f0d0a1aec00e8eb2804701e4312862d001a1a4400b86330d9a00140bb896912c21aec4ae8f0f003b147c3eb400d801a01f40bb401788920322006c017019a1894006863308921b3200bc0cd002e30b48d1401781a2033461880790c4a05dc84a895d019a30c406b80d100f2005c0138023003a030c2eb808081af12dc068c0cd001a034406b899681a3034406f812b000a2642095c0cd02ee18cc21c862d0dd2145a06fc0cd001a1124068899d019903460668005185a034206bc7cb17ed03464c992191319033600680c9800a1f5a061c00d002e009c011801d12d21ca4040400d801a01e406680c90186001417a896d08aa2662006c0cd0192030c00b8027004600744b5808112a2259c068800d21822562068c95b16aa1b6427a80f9109103360618bf6819309dc061c9050f921f1c03c82f501a624344b640b5925e01e44824005800a012a059c2810095026e141804a8127024c1f28b1a81272be41f38af2811b17ec8e1404b809628444db808d01a63db44e8408d9406012c4db8079140e003450840839da213ba025c8d70352281a007c2af001e004a024cb9f00f22b0201dc5eb236500964be807912a900860dc90bc803f030c254830e8037005473c8e810dea3a0a00ac0150dfe1be47424015888639ea009cc1b0dfa1c0c75d400f8df61c1475c400d800a26dc002800f0f9228540d1800f0baa00143e48013001a4374502400f801e001450940138026001400787c91425004e1ff80050f2a0ef43be801500260b443f385bf1dda0994126812d10d63b6c2d683370e46007a009c795077a1df400280131e4e006c2f5864b20c2156c2ce8723136e175450a93151411006e0d1803b066e3b1c45789b30fd62732009c0150f2a0ef41ff82bf0efa001420b9181098e17ac0968a010042006c0098025116622ac4db40139c2e004c0494025910e08f433f87230b2e1da43a98a14803708d40f4823d135617ac919877d07220e5c16d83430b92006c3d691030b3a46f200dc7a10d8a1e14046801a804317ac919877d0112023c08480fb039a3d3c6558395072e1e8400990a3061e402200ac3ff0f2a001400a802516ba1f9c76a8eed00423eec39e88a503b9009600a83ff0f2a0ef400291210b4a3b6c0ec9100802b1e5400a82d106460c9409387230e7e22e419b401fa54a0c8a007c005001e00ec4db4013871a428c2b8400f83461e2c00285ff0026003c002801e80432d7c2aa401f9bb21f3a009c005136e))))) (q (q (q (ReplayFast.packedGroup 6 0x14cc20f806119ee026467680b5843a2caa04cc57b0afa0d2c33984e1055d018620f80050a660da412e8b9517221ca469c836b1a7d002601e804d000a00bc18a832103da17142e1853300c200ac1cc800904f2341469f8cdb19e2107c1b4834680c300f402681c9000a00bc18a81ed04c2341466d8cf1083e01841768ca080c315e42b78b27159e126a004c1b506fe01340178321062a072401e8061047e0a342bc856f164e126c8b2800880c3170c2e281ed047e0e6400280611e2602d404c8cca816b03a429983311656342a030c23f051a00140e0805d092607b409c8099050e01845fc40998b8617140f6823f073201d6663933b06d2045c55540618b8617140f6823f0732107c1438c8f1932326c1b484bd171d01760f681bd000a01742e185c503da08fc1cc836900c201e420f933b1555018658e8b7f26760ccc10d8bc880bb331c1148c8e807b01340ea81c9005e0c5419081ed06fe11dc0da85c50b8615ec2be85b304d60954136802b07321eb401e8061069601746828cf1183232841b4833317022c3c019820909262faa030c5790ade19cc59d83fb04650176002857b0afa0d2c02e8cfb19ca301c6488647012e1304199870d00f22e1202ec57b0afa0d2c02e878f00ea0b94602806117f101d66748c9900c30da41998b8280bb34841728c20807b15e42b784950216126a017c04d007a15bc2bc849700ea07b4017810d199500be02681c9000a02d401e8075062e07b417585c50b8601740fa8b3100560e646298cc7179e0da451e89ef00f20d4c17c802e80bb01d41bf805d04aa09846298cd319b63004260817b138501762e2804d03da02d401e856f0af2125c03a83170b8600ac1cc810d18a6331c600836902f626f201ec075009a02d418b81ed05d617142e1805d0cba314c6698ccb198e00f40e4826104f200ac1cc8c0106d205ec17e405d80ea013405a831703da0bac23b80ef00ba00ac12a81f518a6334c6638cdb180205ec01a83e110fa203c971405d88ee01340f680b500ea0724077831705d606d42e285c30a5606c411f839905fe2cc40208c531776334c6638cdb1866044c01e843306d2191c04c92f3107a211c79487e103660b3c223844500c2017419a87170a7e14f425a85af02f20bf217fc1ed047e041c05942fd800a2abc545835325c60be6164880a85cb00e432384c110fe0f82077c107199501d60da853900ea03fc07742af851630da12ec41f043a2c72077c5c30b8a013405a831703da03bc1cc802b00020abc60282cd06d2107c0ffc005147903be03a804d000202d433081f501de098460c40ef8a6e15e42b780ef092a023437b8c1c81df124c3808c1480eb013400082af0b8a170c2e085b300ea07d4166830b0436107c00281c913e101d602680b50ade15e424d807503da000460382af039209e465d81e080eb170c2e2804d016a0c5c0f68399005600042e085b3039201d4602830b06d2086c4f74075809a15bc2bc849b092e07240da85390af215f40b380ef061a01d205ac0b5020606d429c85790ade03fc24b41f586fe323207fc08502cd02d602681ed06fe11dc0da85790ade03fc24d80b504ba0b9417c8c0103ea070489a81ff18390be617282cd05d600046298cd3187a21f4434880f100a343c00592bc85cb30840008ce284bb15bc2bc80ff046507d629985b3066e170c3d68c1905f22b2403c8baa816b01342b7857901fe125c0fa810d016907d6157825c81ff01340fa865d01fe0b9405a825d84ba000461042e58a6620cc0e4835d152503b6000821d040630540768bf8859b07b43d240ff809a07d432e81ed01fe0974299829e84bb02d4000825c83eb01340f6837f0b8614cc2d987ad000a07d403c80ff05ca0be45d58ba104ba170c2d981ed0f5a14cc03c82cd17550be629982d50f1e1e7c53342e5983234140bd8c6283eb01341bf81ed0b8616cc3d6853303ea299c56482d518320004019810b19b50b5614084c11a421e3c67d4281980e1e3c61041f5809a11dc0fa828104ba170c2d9804d03da1eb41bf879f03ea11dc140878f15860b360008033021602d2140c1ed0f3e3484610803907c2191c260800110fe02d412a802a84bb2fd42a08c0e815f17142e08539010a03d4057802881ff319c610817b1a1501362bc856f009a4aec1f7404d800a15bc2bc849b0cae14dc29987490606013416680ff06ce0bfc17e8c6681ff0c0c026856f0af2125c12e85c30a6616cc07f87ad0c1e0e0207fc303059a098414080fe859b14cc3cf837a850317142e185370a720e5c1cc840505c9097629381aa81ff0de403c83a3147901362b7857909360c0c07f847700be001412e802b009a0b3414087d6859b0bbc00282d50a6e14e41e782e70f160b341c682f90d3a0f2a17ccbf518420be4602438d98c634fc17c8cf0859b348462e82f919d103fe00290c70af215bc07f849b092e195c13a85330a6e1d242e185b30f5a0b3207fc5790ade4aec07f849487170a2c61c437f8a460dfa0f0cd0503c2332a1c3c5210fad0e0603c80d3175a2dd48428ba886ff17042d984d704f213621bdc33714a601e44e3437986c6286a19fc33f0ec90dd618a918c86e315cc2bb807486df08846bc436786c62a9a1b2c4191cd502b605690f7004d0d8e03c89b886bf45ac13b435ba272009a178c5090e9900be178802e829b) (ReplayFast.packedGroup 6 0x4bec7fb81451d1906b602f80f701d602cc053827f1d36399402780530cc61bf40778ea51d3e19b435586f11dee3cd40c6c0e3041505e679f9055022e141a0a4c2ab1d49051e14c8ea4828b0a3c71d4141806e0bd2018c0310b0504e6730885f1ccd04ae31386350d9a013a08bc57520e9044e1008e36820b1cd439d80d081ff1aac79a40fd81fa1c0c18840fd9d321c0473040ef8dfe1c1473240a18142406a076c2530dde437a062c0c50dfe1be471640c59c4a1bcc7134099813226fa05ac1310f8902ae1ac89be812f1f142d5935c80bf10bc04b807900be182c04cc0d314a9025e16d89be810f031c0e54081957a01e452b407581563c22034c15d069d019e13b83cd04fd0176326864f1d5d013e0da81b9004d01365288505149d01061fe832a807b095c3d0827e806708641008d62805f358c1008d8880573814714820d1ab1002635586a1004d000600480530b620024026853320aa06d4017803300a6200c54385c50a720004033810500510006004802f1e8600f42998033150e0b340f685c5009a200c015800500021e2c2e1857b0afa01041cc834b00ea03b419840418af614cc0049055036a00bc29b803303a2013424885790cfa200c7a181ed000a00043c585c50b8614e42be87d10f860102026c02f001200cc401802b0a6641540da853703a2133401e8f4303da0014000878b0af215bc24e81c10ce604e402683d1076e0b4419c81ac809b15ec2be831506960172020c34d072e0ba2019c009006614cc026403380120014000878b0a6600ca01ec0090a6641542e085790b6615bc1d8808126b100be000878b001214cc82a85790ade00140178231045e0102017c03d000a00bc000878b001214cc82a8663036a14dc0e4874b009e08ec24588b70e5e338c69f87031a5d013e2e085390b66123404381c309b900f600280010f16002429990550cc606d429b84cd03920a143a58149116e1cbc6718d390e0a34ba017c0050a66002482a85790ade089c112849d0a424cac000c0090a6641542e085b3000209d41779358800300f40008147001214cc82a8663036a14dc2bd857d000a02d413287491e2a072465d8b3b0ce60d2c1db4001807a0024029853320aa06d42e085390af215ec2be856f01321274000800504ca0c3c0e180c505e60f8c03483b6800315e42b78099093a06d429c80ff007a002433185370a661d2c19085c520aa026402791150b8617042d984dd059a09840158399005e000404b8c14805f314c6008cc702f600ba04cc5330012148c82a409780021c14608404f8a6641542e085790b6615bc1d8826b09b901061c3849c807b025c027809901de03f42d980050a66002482a81b50b8214e424684dd008209ac0e189871e860b442e185b30f5a26a419c803c812f03bc07e85c30b661eb4309809681fb14cc004905504c2170c13780050af215bc07784cd093a2a1c04c80530cc606d42e287d101fa0416078928a81fb0a1429b85390af600a409580670f860b72077c099009e14cc00490550b8614dc29c85790ade03bc1ba82e701fa0ec454382cd000a09bc19c8ccb02a6272a07ec009035e2ce40028539009e14dc04c80ef05ce16cc0e485c30f5a03f433681e106860b4a07ec1c90c3503be004853300a641542e182d11e86001413780b5031a1f42074c1c900c102d612f8261035d02be87381aa8133013c94b8533001241542e1800504de07241a18b8706ae2cba027c04f000a0edc00281c91145013e299800920aa013c0da853703a2014c29c857b0afa0d2c0f48f4302820c9a04bc0050a660024019d0550b8216cc019404f8a66002482a85c304de00142e085b3006614cc004804d8196415201ecce30ece335a019c38709b900be1b48ab2801317142e1837f009a0bac0f6802f06420c5400281c9007a013c004803319a6332c6639337012e1304600825f00560e641b48b95164a0afc1a982c910c1025e5d08079158500ce02681ed005e0c8402780090d6617142d98033012e087410d8203038a0c1433980fd028a2fc204bc033009e002402681c9000a00bc18a832103da0dfc2e285c30a66025c59482d504be00ac1cc8b2b163a342c1b48cf6812f00cc23b804d03da00bc190804f001201e420f8cfb012e1b3c1404097883e097c075838b005500ce1bf804d03da00bc19083150392013c00480050066097c0158097165e01e454a4097800a087410d80af1742026404b8ce919da2f4c25d849319d5026667d809917aa12ec2498cfc815f107c7968bd4806711dc0198079083e33ec3678c0680671acc5d08b2f043a086c0578c0f1a362f742498032815f12ec2608c11182a124c5de4097800a17142e1823f06d20e64170404f809a00bc18a81c9009e15ec2be834b00c300141db404f8b86013401781ed064216cc3d6826104f206d429b80d7009e15e42b78673015d002601e804d039200140178315064207b4299857b0afa00241a58061005609846828d3f19b6107c595821d043634c41548bea80c30134017831500120cbc01e81d5064207b4175837f00c2338c6658cc719b61c4c1b482790596300441b8097107e090434d86cc80c3170c2e2804d005e0c540f6823f073200240e48321009e06d42bc856f00c2341413c80b5015f126c0578494816b070408240999a1614cc05a8d0080c315ec2be834b000a)) (q (ReplayFast.packedGroup 6 0x3cfc82a859d008e198c82e8001036a02cc04781db03be074443b876b0b8e1ddc09e801d19b201060fa806106ba0b9413182d500820aba170c6ab001d066624c825d03320d9c1708d6c86cf11e423f8d6a833312641b3825c832b06540cc43679cf235bc23d8e7686bf13349314199832e066406f42e985d2142c1694081939601e4040435b8cfe02ba11ec51b04b900be017802a8417080c1054183847a060c0fa43538ce219b427d434d80f226ca1a5c0fb04190a6611b82988647183c12b42d785ae0c8a0c6c18d00610b8673a847d1cf104b6170868d025a04f424142e18c1a3da409e860f09063da409642458bba01e418d415982b2012428281af85c201e4562418d848a071438081c2828f051c0c681ae85fb083432c8346831b11f40f0407380e606340f642458dee1bcc0d741b78932091412e400d85de07e42f285210b3e17dc299844b11a225c47f281ff11ee1e0c7d8806105fa00340db42b186120ac21a3c20d22d206f21a1ced304b90ce6235825c866f0d740fa424f8ed21acc12741cd8b3e0972034c761239e101c2f882d10fce17240ba81cd265201a48a68ff685bb0da40ff41fb938601e416e41d586ba0b720e9c36103f5024e0da81d503a6053c0b54005800a024a05cc0050171020600280808157001405540af800a02ba026c00500990cd60028378866700141b34331800a136a15ec00505790b1e00282c6834700140d1432f800a1c52024c0050091054e0028152865700142ec4327800a243205ec00501790c8600288a2863700144764251800a094218bc0050aa50c46002855e84cf0014133430d800a27e2185c0051e790c16002849e8607001470042ff800a446a17ec00513490be6002871085eb001420a42f3800a45d2177c00512550bb60028b6e85d3001455b42e7800a2dc2172c00514a10b860028ba285bb001452742db800a28b216ac00514b10b4e0028aba859b001450d42cb800a2bf2164c00515e50abe00289d8847300145bc4205840a08e40fa41ab800a06aa000c53300023cda155c6db03e9086e104821b1c650aa624c825c854b147423582a50ec207c2152c59d011640c2151c4a5053b41cc12e42998a5207d2147c6b301650a3600289be850f0974140c50908ca1a142cc884b0dbe223c44588831196120442a843d0d660ab204cc00509e6026213fc079137509de342825c84eb001404c426f86ae07d2135c2b303e9093e391824e84bb09740028a4c84bb01e44e0408381b6020a109c005265507d600289b500f227c20c6c073031a084c0fa4257800a1f52129c1b50372021a126c271021d092e002840c837f3bdc04d405f80be06fa09cc05f0271091602f872081fb017c07e412b80be04aa033c05f00cd00f602f803c8013017c00440ad80be02b2120c05f063508ce02f826e8187017c061407d80be01f201dc05f0075082e02f820a8463017c15141f780be07da117c05f049508a602f8468839f017c0e7422580be1b52111c05f0849087602f835e842b017c84240b380be02ca108c05f0835083602f827e8407017c91941fb80be0d6a0fac05f1bfd07b602f8e3883d3017c68541e180be397a0e8c05f0f59072e02f8e9c838b017c73341c380be3a820e0c05f1d1d026e02f809a804f017c01341bd80be09da0d9c05f072d06c602f8e98835f017c73141ad80be3a8a0c6c05f1c6105e602f8e608293017c6cf414780be35a20a2c05f1ba904ce02f83988217017c72540ff80be372a077c4a5252502fe02f8caa81730d744df408780be0994065809a80ef017c05f407380be449c73181fb1c3501c63c18692809f10240ee403584a604c4767403180be06346bc804f00e601c474f80351c3a021c6eb8059021a00c474d407380be01c474f80351c3a013c10c814480e3017c01a8e1d00e635e410a805f00e2013c04380ef006a01cc6bc86551d2e18f46d88e1d006e375c07f847b097a1fe4966407380be021c6eb804f026638ec0a4805f010e375c02781331c7601c415380cd1d1901c602f80ef006a026c02780871bae10b471d80711d4a1fc43e182a71d1901c602f80870556375a01ac05f006a21bc0d6403580be00d46f8804f028e38ec1119195049a3a9a01ac05f009e06bc111830d006a042c1fd8ec8806b017c02781af04463c8c1868e9f1c9a03bc6d8803500ee021c6eb80951a0e35e40868e9b054a11fc75292cd04e61fcc03880730ffa21e405c92b5096205e474b41af80be06b60a38e3a831b041c027414780be013c0438dd704aa205a03bc05f009e01dc0a2c1071af101de02f804f00ee393479182091c7501de02f80771d3e021c6eb81f9061a0a7471d407780be01dc1b740ff821a3a6a077c101009f017c0438dd71cca051c02f804f01de38ec73280871bae03fc05992a70f860a5474640ff80be021c6eb83d30489013e02f8e651c3a09fc0278e9f0426017c0438dd701f6040c6bc8e9b00b200c2027c05f01de38ec013827f018e032c7fb92a700123874732804f010e375c3bf8d7900b208440818e9b01fe160474b865512f6411c0988aad20fa07c443640ff80be1e22077c05f010e375c1488e64810f03e402f8e9b01d636c40d68e97097a130c00280f70166029c13f8e65009e1bf407782b3056a3a9474f8b290de2051433680ff0cae021c0c6414580be03dc07580b31cca) (ReplayFast.packedGroup 6 0x269c822900d110e1dac1274005800a0034241400f802e07f41048d5a800b07ec292801309c6003437680790636179401e82650036094c065801f057620941b685c1094e08cc32f800500d2003c05281f50d0e01ac227815d00a501ae12e86970a123ad2029c23304a617dc2cf844b1fea0a7c1238177017a050c6fc400f8bee014c12a815d0c1a003c8d081a9091d01a611980cb04ca021c05982f900a609c48494005819609940028b1f1eb636cc0e08087016605ec13891951be9004e009800d834a01e415781fb09c6036c035828702c61f1c04085e50bee00f403c85210b3e032c006818b05de07fc0a591cf00d2008c4bf82cd041e1d1439583af03d23fd2006c0cb0b3e14843e380810bee00f403c881f1dd6026407481f5001a0bbc041829e813300f43b080f700fa020c14f85330972357c93a408380f23e0405e806903fd01ae06d81fb0f8e02041d3876f07e20a0412e899f12e2207c474829e807b01e40358099013a00f414f87570a5a164c05780810e520abc2fa81511fc60d5c41081f5110e15b4097876908c60d6c12e403d813a01ac03c80a9007a09742cc868500d61d5c04c85e30a66027403c87c70102178404b816306ae3f8c0fa881f1042208c33d888711221da442582ef06421c8c1728c3502fa049c028813b0a3e038452e881d03021eec0a980b103ce09c411740618b3614cc2fb87ab21061ee434890c902fa046488340458f8e020201ec03d08960a4c01e84cb11a23b0404c809d00d602044b885e10996049c468844b00f2120c15782ef03fe207408d878306ae0ebc09981f504e2032c15682cd04c2023c09481ce807b02642fb8117007a011404787c104e20c840e4815e808b09bc035403d813a01ac01e83f7012d00f6030808f020a0184138812b0132045c19085f700c2072401e823521221efc088403d81320274190803d0276178c99a80450a4e0c4c29985f7039204b4591809f015a173496e8361010500f6082808101320c840be803d0e46149c1a4811f016203ec1c280838132027408b83210a4e178c03c831300d6018415781fb03fe04b40b18151063a020c0c982e4823f0184074c08f049900f604c859b0bc603ac07b80e90079045e24181058132027403580af8f8e01e4054c0971fc6209c480875905a902760d2809981320272052c26504e2032c10640a3845606fa04ec327012f01e4157408382524cd4189813f008901ae03c82da809b11ac05740418ea6020a010c13d01ae0742000d0551e7e1674029866320ba00040da801d020a121c02681db0e6a1cfc346822701ae03440a682f30042097c020858b00d6025c2e481230d621efc337834501520c0a04bc01d036a014c79f8105009a076c113868d20aa1cd406b866301a21cfc0a6802104be417424380410b3a0004179858b00d6027c0cf86a91142027405182e3012e05a417f40a3868a0c8204ed0551e7e1674243800105e6162c02981b50f820cfc09280291a060674181406b80d6089433581b280d717240a781730d62340c3df80e10dd9010600082f30cc6053404f81b500a605741904021a0aa013479f810503b6198c0da868d05e61cfc0a6873501ae1cdc020805320ba000400e80b3021e01d401082b9013a01ac08f8028813b41540268f3f020a076c33181b50d1a0bcc39f805320ba053439a804101ae02cc01080d10d5e027400080750572007439b810f044e121c2ce858b01461f1c79f8053036a02a40d540a38cde0c141a2404d820a014c331905d1e7e06d40268f430d1a04f40e88283014606a419040a380a63cfc331905505e641742ce800103be123a026d05500a6198c82e9265020a1cdc0208f3f0b3a000400e804d03a209e408781c905ea06d4939806b014a04d2026c1c91e7e07d408287370082198c0da801d0b8e1de409e81570ce641cc026821b014504160da866320aa014c82e8f3f0b3a0104000801d022e1e843cd81671ed204140bf859d093a15fc04f8393001e1aa4992816d035505fe17080b282cf045c0ed90550e7e3cfc2ce8001090a059c190817f05e6162a0bfc15b015d059e39f83230ec20c8208bc1b50cc6014c82e8f3f008200740b3811702fe074409e867904760aaa0bfc1b5050604c41914167a0aa014c331905d24ca3cfc00e8167032a183c00e805320aa3cfc331905d24ca059c179819502fe095a0cac59d036a3da40f58315220905fe82a8f3f090a141c029866320ba49940da859d008200740ef81ab03920c540cd81f503d6099c33b86da82cf06d42ce817e808309b482a8f3f0b3a014c331905d000206d400e827103b607443b585c70eee04f40b387b50e6e41cc020417f83a21ddc09e816782ce095a0b4c5ff02d20ccc1b182c705da08e43f782e682d302ac1ac817f074607fa0b3c60f1ed102a60ca81971a05029605280a905e619a200ec0fb003a059c083820c82cf0c049a58169008e09ec82e801d0e7e06ec43b87e305ea14cc3ce808502ce04d403a8107037905a69a5804704f6417418087a1064216746c3802502d207c4141879d05e609a20efc42124c9007600e826104f209b479f9055008e198c82e9149036a44dc047808503b608749328315026a07d40f190150d0e077c026c35d0099077e72a8e8903620d7416e401d9e7e415433181b5008e041c00e808f010a077c43b8166803b))) (q (q (ReplayFast.packedGroup 6 0x4a404585f11e25023604d808c814719b4115409b8196073407b80b70046045c0b680a2811b032c05f862f013e008c0b680f7014619dc08b857702c20dc497d80de8047008c4bf866d011a08ac04d409f8196027c041866d12ad02fe2528164814b16cc2e084d880cb02fc0528043066a05bc032818482df088c05f414b863a00a204dc16d013504465e18043021d01be420806f021d027e03b8083055102760b6820c8117027c132816d1eb6026a043c06b021d00d6307803480cf3c640a58190806b0274045808702da043410281ab013a01e40b68103021a06f47fb820d00fe05bc3d3879d0cb60a0c07c85fd04ae26bc01a8067002214cc1af409d82da040c086820d0222014400881f70cb602740de80f90c1e458c0b785eb0f42095c6c381ab0aee102481540bf817e0cb419a41118cb604420b7c103021a083432d834682db05b4094413980d2045a096c12d02721c1437e81c282db07240b341698d1239e20b3c0b903e9059604f80c882c704c42414161839a06aa0afc82f08c20f6415f415182a2008473882450672401c1948a6c800b001456a415b800a07ba0abc00505d10506002814082ab001415e402d800a00b20a9c0050aa105460028310829b001419d4143800a0df209fc005067904f60029202827700145c44003800a000a09ac005139104ce002828c825f0014566412d827206c437d81ca82573d6c2dd85c100de039c1088155025502ae00280aa825717242dd85c107064a1c83b4129800a02ac199412788121f0420390d90b1504962528ff104fa13640238098815b073419c80ac8247171c28f87bb09f1047e2da85c703a1046e6c686ff1b15045e01e8096822b0d841184111899a1172082c00505a503f6138806c81d309c40fa4027804e134c0de40e184ca032206dd1cf004102e600280b881b3210404840d3867201e404740d18126007404b40bd82b613fc3b0840b1fbe068436c810d020605bc38580ed051d02de25280a881670ce403c84fa813f032c04f40b1807a024a057c33909f502b604b8cf5011d02a619c84f6806b06e401a404f82e2013a052c2eb06490176321805c813f0994187409d88ee116204cc47708bd025e24e825c8127125412e408f892e0972045c48b04b9021e246825c810b112c12e4083889e097203fc52304b901e628e825c80ef022c12e406b811e0972034c68d04b90186226825c80a7122412e404d810a0972025c46f04b900f6236825c807709fc16d4025869a0aba010c7dd03fd007e17280791389005e16c82d480270bbc03c8902801b457c8014005800a00340d54005800a01e400b801305c9005e00b84828027003403c82af00f2005c16a85f50a3e0a5c006801700260d8458f8079065e05943b886dd1f9e3d4c8b68c0911f2159406788cb03f6177c3f288ad09420974124850f0c2a46c200dc0090dd1005e002807905ca1f1c04080130ede0e9c2f0800d00f2006c33f8017053e1ca42c9889f055e386447383f10681005e00d87c70102004c3b783a70bc200f400b872302fa049c7f5881b11e61e5c96786b3003e25c412882a4803f178c2cd82c50d2e107406c8060802f006c33f801680371f1c040801300361dbc1d385e10a3e007c394829f0bc605f40938feb103623cc3cb92cf0d6603f4138810103ea482c0ea401f8a3e06b430686870d0a07d48d5825c80371f1c04080130ede0e9c2f08165001a01e43918f7111ce23c442c889d00360a7c3a386450a5a164c7f48543055e049c21e83f119c216541bb84a10a3e4714161823f036e012c08380f103e601da00dc00d002e1a1c34281f5009a097200bc7c70102004c01e85a1024e0d2400b82a504b9005e7b888e71e321dbc1d385e1001a01e42cc8e190ad649b41574013802e1f1c03c82d5002e006c1fe803d00261d4c7fd88ff105a23f446788fb110e23e477586dd003e179c03c829703fe07ec177908b00a6177c2b0829f053607d415986871e21004e00980250036005c01e83fd00d21d4c00f8ffb11f623fc443882d0bce01e40ff899f21161df44d580cf0296158401d8e2b0042034439184ab0ed2336413b4069803601e414f87eb112a361416640538efa179c2fb923d0e7e30d401d81d91b05005e03c803d002e007c24181ff0ec2147c2fb82d10be2101c8e785b90b9205cc0ba860d04061f9c37186e5238a00a4049805305ee063c2a782711f1e0582029c273069e161c27b80f701e20454102401f800a01e41724017800a01e41728081007a120c00b801f02861d1c19a8215053d007e04080b70a3e00940eb82a50f1a1eac0fd8f7d04b9006e0068096802f01e40ff400d834a034c2284005801a001406981aa801b001403c8275000a01e419382ca800b003424181a5001a020400280170f02097200bc00d010200142ef80170a4e128c36f85050d763c84554888d11160acc44088cb03ea1314383808f0d79005e293803d0ec2003404080050962138c03c80db0a0a069c16491cf062e101c01190171d520a841538e571fee3902006c7c7034a00340fa800509c601e412282b30d0e01fc06d82ae801b1f1c006801380f20b52006c4e30dda001428286df0bce128c25885f700f21fbc006825d034a09c42938e7d1a560104164801319de4ba414587b11cb1004e14a8289258e37848aa8e58801b1d4c23286850b32) (ReplayFast.packedGroup 6 0x35b401f865b074a08640038061105e20c43c584610fee01ec029800d057e0144047400b807e096c0028035012a002c00880f91b99002e12d82190015004604a80070cfe096c0028035002a03e4008401584b61604005c0f91a9100163ef826104b600cc3218005012a00f2002c25b0006001407f80f502f10016001825b0d4a024400a8643000a04246e74005806e1f7c130825b037203d40538e7f06120ac40028829000e002c3ed802880671e8403a402980c604dc6f680430052047472d8713022a0b3a00ace7501ea3732001c7050006005412d86a504c21f7c01980911b463834321803902b603c46e6403985f60782019c015005719fc130825b0305005600a802b02da19fc0c1402b802a05b41a540158006096412a80390dfe00ac6db8e210c86005407983fb1bba38f404a82010281005637f84ff0cfe00546bf402b84e2000c12c825500721bfc0158d970066351c449805700b609cc6cd403384aa096437f802b1b2e09c4001803907f6366c10081f4805700ac04a8033007f190c01ec217028100ce015810704aa1bfc6ac847f005f00b43ff87f504424b32015c2710006096412a80390dfe19fc0178dc301e6457401581f4805f09c4001825904aa00e437f8031005e0c1c184803d01e6457401981f4807b36f40328de4805f190c138800304b2095401c86ff000a001c449802f020e3532017c6ff0cfe03cc8ae802f03e900e637c86ff09fe19fc7588dbb018a190c01c815b000a378c00380f31126046a01cc031060e0c246fd80651d79005623f82a8800700e433f843d09fe11e415486410df21bfc001801504b209546dd8d9707f6366c10080e8802b00e437f87050c8211e40018da904be384c27f80150cfe10f4154804d00d607d41398112807311e432087050df2096c3ef80031b561f7c382826104b6190423c80031b2a00fc0a4843d09fe19fc027878b007a1e846d08dad06120d440af813e800712f401c84451e56000a027c67f087a13fc23c807104560ce4027403d8f8600f4023830a807b00f419c8f008123007432d8060811f023c18383090f4237ba047c7a1018502363078e7c80ff08f403f408b8cb61a8c037829c810b073411e808481130d940bc40858672020a006c00d08b9020e00680d080030034000401d801a007203fc00d015901d600682fc80e700340ac4049801a0122038c00d22c901be006914680cb00340cf4061801a1b3202fc00d03f501564c4801680a70454087404f808e0322025c4f30265011e0e68092804f0d8405e4021809e0082011c557004100664638020802335246e6847d1ba10036006807f0d0a004400c8129039209aa008c019001a01fc28c85250022040c08480f9021a00d40118da71ba239dc04a803901921e2c09482eb03920cdc09d4023828e0514011828b0215008e130818d1fee0a440f64019801a1494086810301c20832008c00d0a320044359867f0a4a13fc03f82650102028c07e80190046443445a88cf0e0e1b7c0aa4023856a041200cc0810e1e232c469888b17be35ec8868105035e1fb45a186df05e20cc409781c5019e26bc0d14011802209c4006806d00fd004600680cb00fe083409481c900d90036006800f84e2059a006c0cb008e120c00681a50196008a006c0cb001a003c008810f003201f404e827d050a04c483b816d030619b46ae401982da08c2008c0cb004e032c04e827d0bf6011c040800d01921794078804b0032004412180a10122008404c853300ea1eec0918053074204b411682b500bd014e15780bb05c9012e0658047001e027413e807d050a04c413080c901e21794076907700e6003406584a501de43b409284d908ae082a007c0cb008e1f0c007404784ca0272007c7bd0bf6032c06485e5013a003c25290070af20184013400f8196003c013c16d0379003e13e80c90bca1f043de85fb019601f40068261001e029426c80a1079a473c0138047021e18340954047a39e009c06487c10bf601f430680d900de00a43e085fb00ca011c649812721fa11d411b404786e60b5c3a34027822201540448acf00da0a62007c00d0196132403085330132011c5e1810e801b032c007807d013a0994142827d001a014c0b68085004e020c26884c9009617dc0388483016a01840e3816e80e3032c007809d04ca120c065800f00a605b40138071010e059a030c3890799014e065800f0046018406580a507d60034151800f013a09f4142826500fa12c42fb85e5039a13640d28163095201bc073810f010e01dc029826b0052162c0ae811902420dcc045824b048209847f7816e81171f14114815080c30aa403581668097032c007802381c20272006c0cb009617940e68061014a13642e484a5001a008c05840618196003c0b6802700c201ce0118ff705310186065800f013a1324041816d009607342f2915f04fa0a1403e80b70672038c0788231012e053c336816a8097012c05b80e50355012e00780cb0046012c03582a902da2cb4013404b83ea05b406580230dda027c007807d041a06f41328ff70102081c102807302ae01341d083ab0356008419a8783048610240a5400f820e0234151814d0116073404680cb02da09c40fa804b2336465c7af808f00c22b6c007408f89860b7c047404b812e045c10f804b03e5022e12b80e1019209c409980cb104a)) (q (ReplayFast.packedGroup 5 0x22c477580130eee00a405c927701561acc19a886b027a00741bd4013800a04d4000807909fe005c0a98012800b0064002802d002e010400f402d847a0002015c13300aa017a004c009010100864d0805e803b0c6402f401b826624f402f40158286017a009c99b02650046790805e801b128c02f400b8ba2017a003c3d90265000e1aa8132800300040d2825700be04cc00686850a1e000c0038001001a002c00180150c42189c3288657041a074c06080c700410006099805f001a143c00081ab000a434c195400d801a002c05481a5095a172405980030026043c03b80108027003400580a9034a12b42e480b3018e0046185801303b90036004800b015212ac0598081035602143e38010801700040728024800703dc004827103ea020400084e3020e04040058339016602a4343801b01060214001857702c20c2c006401b86a61354123811e8017017c080810704e207d400084e30a1e1a2c03680039b7236046ef8059005a025406e4001826600ac004800300020204063800b064e179c0e6808501f603ac03f835303c9000600083270033001400b800f80be2224099400580120112000c009064e000c0e6806b01021f1c0698139000203ac00d80b2800706240d5800902da0834040827b0006021400280b3010e20e2002c009026605b41068081000600cc04281bd00fa061c078833700d2035c00c919e80070024040816d001607e4007805f0a1e083413d81bd0006043c00e80151c4636e46ef803300ba001200ac3531ab9003e004805f0266143c040816d041a09ec0de80030d6606242fc80cf0052335473c870f0f8e357430688cb063e019c864400b83ea01b402f81330a1e0adc0b440098266002400782b50426002c1d083c68017017c09986bb001e084c15a80091c8a00bc28f808900161e2c00a400b8f16002c241402f80be04cc3c586bb001e084c15a80091c8a01c4115808d048a002e06d804a8013017c282801f00be1e2c00480710a1e13fc109808b039a034c005806b05810026007809d0266017c28282130a1e1aec15a800f003e00c420c8e6f09fe03ec0758343015e05b4004402b84e20cda004c0091e6900a615a8132802b0334037401186a61ba2006c4ff001a01cc07290f90151003628785130091002e19c823d008d001e15a8e78800b02540a0400380561a14035826b0fbe098412d8003000a383c00380f9006a38346a9847d1b2a00bc6df400784b6001413080030212383a002c7df000a096c0018da5000e04246a1400784b600143ef80031b4a00d46d1847d0432160402c80f91b1d00163ef82610d4a096c001867f006e001400581790332) (q (ReplayFast.packedGroup 2 0x2409a80150016000c000801f001a00ac0a680290096102c30388af116a222c46780230022035400380cf03ea009c1388e6a8007002409a89ad116a233c00280250d0a000c01d800f002e0c3436c801a801300140d28024800301e400040058012001409a8021003d0026004800100f2001409a800b0c02) (ReplayFast.packedGroup 0 0x5004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31666 : (runProg 6 (evenMask 217) (s31666,get4 s31666 0) p31666).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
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
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 30] [40] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h12 h16 h22 h23 h28 h56 h60 h64 h72 h76 h78 h80 h87 h120 h124 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31666 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3376,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z993,(R (R (R Z4953 u12 12) u22 22) u76 76),Z993,Z993⟩,⟨Z1602,Z6054,Z1602,Z1602⟩,⟨(R Z2456 u64 64),Z7405,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R (R Z167 u8 8) u12 12),Z3641,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨Z1145,(R (R Z5056 u12 12) u76 76),Z1145,Z1145⟩,⟨Z1858,Z6334,Z1858,Z1858⟩,⟨(R u60 (R u56 Z2633 56) 60),Z7678,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z3886,(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u28 Z1321 28),Z5276,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2050,Z6582,Z2050,Z2050⟩,(R u56 Z2853 56)⟩,⟨⟨(R Z693 u16 16),Z4436,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1497,Z5655,Z1497,Z1497⟩,⟨(R u107 Z2236 107),Z6869,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3463,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u28 Z1009 28),(R (R Z4984 u12 12) u76 76),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R (R Z1649 u16 16) u64 64),Z6094,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),Z7470,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3716,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1162 23),(R (R Z5097 u22 22) u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1890,Z6386,Z1890,Z1890⟩,⟨(R u113 Z2708 113),Z7788,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4077 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1353,Z5366,Z1353,Z1353⟩,⟨Z2086,Z6646,Z2086,Z2086⟩,Z2942⟩,⟨⟨Z776,Z4620,Z776,Z776⟩,⟨Z1523,Z5766,Z1523,Z1523⟩,⟨(R u45 Z2299 45),Z6974,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u128 Z3195 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3525,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1067 u22 22),(R (R Z5004 u12 12) u76 76),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1744,Z6152,Z1744,Z1744⟩,⟨(R u49 Z2525 49),Z7553,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3774,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R (R Z1249 u87 87) u120 120),(R Z5167 u78 78),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z1962,Z6438,Z1962,Z1962⟩,Z2769⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4104 u12 12) u76 76),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1400,Z5417,Z1400,Z1400⟩,⟨Z2175,Z6702,Z2175,Z2175⟩,Z2992⟩,⟨⟨(R Z905 u22 22),(R (R (R Z4912 u12 12) u76 76) u78 78),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1552,Z5958,Z1552,Z1552⟩,⟨(R u109 Z2322 109),Z7076,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 Z3244 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3598,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1128,(R (R Z5027 u12 12) u76 76),Z1128,Z1128⟩,⟨Z1782,Z6214,Z1782,Z1782⟩,⟨(R u113 Z2557 113),Z7654,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z330 72),Z3863,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1301,(R Z5214 u22 22),Z1301,Z1301⟩,⟨Z1995,Z6484,Z1995,Z1995⟩,(R u23 Z2807 23)⟩,⟨⟨Z618,(R Z4160 u78 78),Z618,Z618⟩,⟨Z1466,(R Z5482 u22 22),Z1466,Z1466⟩,⟨(R u43 Z2214 43),Z6801,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u107 Z3044 107)⟩,⟨⟨Z934,(R (R Z4931 u12 12) u76 76),Z934,Z934⟩,⟨Z1578,Z6006,Z1578,Z1578⟩,⟨(R u45 Z2339 45),Z7160,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3405,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u28 Z997 28),(R (R (R Z4957 u12 12) u22 22) u76 76),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1614,Z6068,Z1614,Z1614⟩,⟨(R (R Z2460 u16 16) u64 64),Z7417,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u72 Z179 72),Z3677,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u23 Z1150 23),(R Z5076 u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1873,Z6352,Z1873,Z1873⟩,⟨(R u56 Z2647 56),Z7718,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R Z4056 u12 12) u76 76),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1325,(R Z5321 u22 22),Z1325,Z1325⟩,⟨(R u56 Z2055 56),Z6590,(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R (R u56 Z2862 56) u64 64)⟩,⟨⟨Z724,Z4484,Z724,Z724⟩,⟨Z1506,Z5671,Z1506,Z1506⟩,⟨(R u107 Z2240 107),Z6874,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3153⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3488,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1021,(R (R Z4990 u12 12) u76 76),Z1021,Z1021⟩,⟨(R u128 (R u80 Z1661 80) 128),Z6112,(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u113 Z2511 113),Z7479,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3737,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1166 23),(R Z5119 u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u109 Z1925 109),Z6402,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2719 113),Z7804,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z465,(R (R Z4081 u12 12) u76 76),Z465,Z465⟩,⟨(R Z1357 u92 92),Z5374,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2096 u120 120),Z6660,(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u60 Z2958 60)⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4672,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1531,Z5774,Z1531,Z1531⟩,⟨(R u45 Z2309 45),Z6978,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3559,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1088,(R (R Z5010 u12 12) u76 76),Z1088,Z1088⟩,⟨Z1756,Z6160,Z1756,Z1756⟩,⟨(R u49 Z2529 49),Z7597,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3823,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1275,(R Z5181 u78 78),Z1275,Z1275⟩,⟨Z1975,Z6452,Z1975,Z1975⟩,Z2779⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z4116 u12 12) u76 76),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R Z1409 u92 92),(R Z5442 u22 22),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2195,Z6736,Z2195,Z2195⟩,(R Z2996 u124 124)⟩,⟨⟨Z920,(R (R (R Z4916 u12 12) u76 76) u78 78),Z920,Z920⟩,⟨Z1560,Z5974,Z1560,Z1560⟩,⟨(R u109 Z2326 109),Z7102,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3613,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1132,(R (R Z5031 u12 12) u76 76),Z1132,Z1132⟩,⟨(R u43 Z1802 43),Z6294,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2579 49),Z7658,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z380 72),Z3874,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1306,Z5246,Z1306,Z1306⟩,⟨Z2018,Z6506,Z2018,Z2018⟩,(R (R Z2835 u87 87) u120 120)⟩,⟨⟨(R u45 Z634 45),(R Z4184 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1471,Z5598,Z1471,Z1471⟩,⟨(R u43 Z2223 43),Z6820,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z971,(R (R (R Z4937 u12 12) u22 22) u76 76),Z971,Z971⟩,⟨Z1582,Z6012,Z1582,Z1582⟩,⟨(R u109 Z2360 109),Z7193,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3420,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1001,(R (R (R Z4961 u12 12) u22 22) u76 76),Z1001,Z1001⟩,⟨(R Z1622 u87 87),Z6078,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u49 Z2493 49),Z7429,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3684,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u23 Z1154 23),(R Z5081 u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1879,Z6366,Z1879,Z1879⟩,⟨(R (R Z2675 u120 120) u124 124),Z7774,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z406,(R (R Z4069 u12 12) u76 76),Z406,Z406⟩,⟨Z1339,Z5353,Z1339,Z1339⟩,⟨(R u56 Z2063 56),Z6614,(R u56 Z2063 56),(R u56 Z2063 56)⟩,Z2893⟩,⟨⟨(R Z749 u16 16),Z4560,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1513,Z5711,Z1513,Z1513⟩,⟨(R u43 Z2244 43),Z6899,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3495,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1028,(R (R Z4994 u12 12) u76 76),Z1028,Z1028⟩,⟨(R u128 (R u80 Z1671 80) 128),Z6120,(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R u113 Z2515 113),Z7503,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z247,Z3759,Z247,Z247⟩,⟨(R u23 Z1206 23),(R Z5143 u78 78),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z1943,Z6418,Z1943,Z1943⟩,⟨Z2731,Z7827,Z2731,Z2731⟩⟩,⟨⟨Z478,(R (R Z4088 u12 12) u76 76),Z478,Z478⟩,⟨(R u28 Z1361 28),Z5381,(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6674,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2965⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4708,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1540 u22 22),Z5789,(R Z1540 u22 22),(R Z1540 u22 22)⟩,⟨(R u109 Z2313 109),Z7005,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3581,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1093,(R (R Z5014 u12 12) u76 76),Z1093,Z1093⟩,⟨Z1771,Z6182,Z1771,Z1771⟩,⟨(R u113 Z2549 113),Z7606,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u23 Z314 23),Z3830,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1281,Z5197,Z1281,Z1281⟩,⟨Z1986,Z6464,Z1986,Z1986⟩,(R Z2783 u120 120)⟩,⟨⟨(R u43 Z531 43),(R Z4124 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u60 (R u28 Z1417 28) 60),(R Z5447 u22 22),(R u60 (R u28 Z1417 28) 60),(R u60 (R u28 Z1417 28) 60)⟩,⟨Z2201,Z6779,Z2201,Z2201⟩,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨Z924,(R (R (R Z4922 u12 12) u22 22) u76 76),Z924,Z924⟩,⟨(R Z1569 u78 78),Z5984,(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u45 Z2331 45),Z7113,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3618,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1136,(R (R Z5037 u12 12) u76 76),Z1136,Z1136⟩,⟨(R u107 Z1827 107),Z6304,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2604 113),Z7664,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3878,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u28 Z1310 28),Z5257,(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨Z2032,Z6518,Z2032,Z2032⟩,(R Z2839 u87 87)⟩,⟨⟨(R u109 Z660 109),Z4232,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1487,Z5610,Z1487,Z1487⟩,⟨(R u107 Z2227 107),Z6833,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z984 u87 87),(R (R Z4942 u12 12) u76 76),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u23 Z1586 23),Z6022,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7261,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3456,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1005,(R (R Z4980 u12 12) u76 76),Z1005,Z1005⟩,⟨(R u28 Z1626 28),Z6086,(R u28 Z1626 28),(R u28 Z1626 28)⟩,⟨(R u49 Z2500 49),Z7442,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3710,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u23 Z1158 23),(R (R Z5091 u22 22) u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1886,Z6374,Z1886,Z1886⟩,⟨(R (R Z2680 u120 120) u124 124),Z7782,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4073 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,Z5361,Z1343,Z1343⟩,⟨(R u72 Z2079 72),Z6630,(R u72 Z2079 72),(R u72 Z2079 72)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u80 Z753 80),Z4588,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1517,Z5745,Z1517,Z1517⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6944,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,(R Z3184 u64 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3501,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1038,(R (R Z5000 u12 12) u76 76),Z1038,Z1038⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6134,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2519 113),Z7534,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3763,(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1238,(R Z5151 u78 78),Z1238,Z1238⟩,⟨Z1953,Z6430,Z1953,Z1953⟩,⟨(R u56 Z2746 56),Z7837,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4096 u12 12) u76 76),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1386,Z5398,Z1386,Z1386⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6682,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2982⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4908 u12 12) u76 76) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1546,Z5818,Z1546,Z1546⟩,⟨(R u109 Z2317 109),Z7022,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3237⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3589,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1124,(R (R Z5020 u12 12) u76 76),Z1124,Z1124⟩,⟨Z1778,Z6198,Z1778,Z1778⟩,⟨(R u113 Z2553 113),Z7620,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u23 Z319 23),Z3858,(R u23 Z319 23),(R u23 Z319 23)⟩,⟨Z1287,Z5206,Z1287,Z1287⟩,⟨Z1991,Z6476,Z1991,Z1991⟩,Z2787⟩,⟨⟨(R u107 Z556 107),(R Z4144 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u60 (R u28 Z1426 28) 60),(R Z5463 u22 22),(R u60 (R u28 Z1426 28) 60),(R u60 (R u28 Z1426 28) 60)⟩,⟨Z2205,Z6789,Z2205,Z2205⟩,(R u43 Z3018 43)⟩,⟨⟨Z930,(R (R Z4927 u12 12) u76 76),Z930,Z930⟩,⟨(R u23 Z1574 23),Z5998,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u45 Z2335 45),Z7147,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3317⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3633,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1140,(R (R Z5045 u12 12) u76 76),Z1140,Z1140⟩,⟨Z1849,Z6320,Z1849,Z1849⟩,⟨(R u113 Z2616 113),Z7673,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3882,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1317,Z5267,Z1317,Z1317⟩,⟨Z2046,Z6570,Z2046,Z2046⟩,(R u56 Z2846 56)⟩,⟨⟨Z677,(R Z4323 u22 22),Z677,Z677⟩,⟨Z1491,Z5616,Z1491,Z1491⟩,⟨(R u107 Z2232 107),Z6852,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u109 Z3137 109)⟩,⟨⟨Z989,(R (R Z4946 u12 12) u76 76),Z989,Z989⟩,⟨(R u23 Z1590 23),Z6046,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7284,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3378,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u28 Z994 28),(R (R (R Z4954 u12 12) u22 22) u76 76),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1605,Z6056,Z1605,Z1605⟩,⟨(R Z2457 u16 16),Z7406,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u72 Z173 72),Z3654,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1146,(R Z5068 u78 78),Z1146,Z1146⟩,⟨Z1861,Z6338,Z1861,Z1861⟩,⟨(R u60 (R u56 Z2639 56) 60),Z7679,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R (R (R Z4050 u12 12) u76 76) u78 78),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u28 Z1322 28),Z5278,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2051,Z6584,Z2051,Z2051⟩,(R u56 Z2856 56)⟩,⟨⟨(R Z694 u16 16),Z4440,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1503,Z5661,Z1503,Z1503⟩,⟨(R u107 Z2237 107),Z6870,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3464,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1016,(R (R Z4985 u12 12) u76 76),Z1016,Z1016⟩,⟨(R u80 Z1654 80),Z6096,(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R u113 Z2508 113),Z7474,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3719,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1163 23),(R Z5115 u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u45 Z1892 45),Z6390,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2713 113),Z7789,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4078 u12 12) u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1354 u92 92),Z5368,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u72 Z2088 72),Z6653,(R u72 Z2088 72),(R u72 Z2088 72)⟩,Z2946⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4628,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1525,Z5769,Z1525,Z1525⟩,⟨(R u45 Z2300 45),Z6975,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u128 Z3196 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3553,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1076,(R (R Z5005 u12 12) u76 76),Z1076,Z1076⟩,⟨Z1748,Z6154,Z1748,Z1748⟩,⟨(R u49 Z2526 49),Z7554,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3810,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1254,(R Z5170 u78 78),Z1254,Z1254⟩,⟨Z1963,Z6440,Z1963,Z1963⟩,Z2770⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z4113 u12 12) u76 76),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1401,(R Z5433 u22 22),Z1401,Z1401⟩,⟨Z2176,Z6719,Z2176,Z2176⟩,(R Z2993 u124 124)⟩,⟨⟨(R Z906 u22 22),(R (R (R Z4913 u12 12) u76 76) u78 78),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1554,Z5960,Z1554,Z1554⟩,⟨(R u109 Z2323 109),Z7078,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3601,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1129,(R (R Z5028 u12 12) u76 76),Z1129,Z1129⟩,⟨Z1784,Z6218,Z1784,Z1784⟩,⟨(R u113 Z2558 113),Z7655,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z333 72),Z3866,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1302,(R Z5221 u22 22),Z1302,Z1302⟩,⟨Z1996,Z6486,Z1996,Z1996⟩,Z2827⟩,⟨⟨(R u45 Z622 45),(R Z4166 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1467,(R Z5487 u22 22),Z1467,Z1467⟩,⟨(R u43 Z2216 43),Z6802,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u107 Z3045 107)⟩,⟨⟨Z936,(R (R Z4932 u12 12) u76 76),Z936,Z936⟩,⟨Z1579,Z6007,Z1579,Z1579⟩,⟨(R u109 Z2356 109),Z7167,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3412,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u28 Z998 28),(R (R (R Z4958 u12 12) u22 22) u76 76),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1617,Z6070,Z1617,Z1617⟩,⟨(R u128 (R u80 Z2477 80) 128),Z7425,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨(R u72 Z180 72),Z3680,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u23 Z1151 23),(R Z5077 u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1875,Z6354,Z1875,Z1875⟩,⟨(R u60 Z2648 60),Z7771,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u72 Z398 72),(R (R Z4059 u12 12) u76 76),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1326,Z5343,Z1326,Z1326⟩,⟨(R u56 Z2057 56),Z6594,(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨(R Z746 u16 16),Z4512,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1507,Z5685,Z1507,Z1507⟩,⟨(R u107 Z2241 107),Z6875,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3158⟩⟩,⟨⟨⟨Z35,Z3489,Z35,Z35⟩,⟨Z1022,(R (R Z4991 u12 12) u76 76),Z1022,Z1022⟩,⟨(R u80 Z1665 80),Z6114,(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨(R u113 Z2512 113),Z7480,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3739,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1167 23),(R Z5127 u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u109 Z1930 109),Z6404,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2720 113),Z7805,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z466,(R (R Z4082 u12 12) u76 76),Z466,Z466⟩,⟨Z1358,Z5376,Z1358,Z1358⟩,⟨Z2102,Z6662,Z2102,Z2102⟩,(R u60 Z2959 60)⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4676,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1532,Z5777,Z1532,Z1532⟩,⟨(R u45 Z2310 45),Z6979,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3202⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3560,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1089 u87 87),(R (R Z5011 u12 12) u76 76),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1768,Z6162,Z1768,Z1768⟩,⟨(R u49 Z2530 49),Z7600,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u72 Z289 72),Z3826,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1276,(R Z5185 u78 78),Z1276,Z1276⟩,⟨Z1979,Z6458,Z1979,Z1979⟩,Z2780⟩,⟨⟨Z512,(R (R Z4117 u12 12) u76 76),Z512,Z512⟩,⟨(R Z1410 u92 92),(R Z5443 u22 22),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2196,Z6742,Z2196,Z2196⟩,Z2997⟩,⟨⟨Z921,(R (R (R Z4919 u12 12) u76 76) u78 78),Z921,Z921⟩,⟨Z1563,Z5978,Z1563,Z1563⟩,⟨(R u109 Z2327 109),Z7109,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3614,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1133,(R (R Z5034 u12 12) u76 76),Z1133,Z1133⟩,⟨(R u107 Z1815 107),Z6296,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2588 49),Z7661,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3875,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1307,Z5247,Z1307,Z1307⟩,⟨Z2020,Z6510,Z2020,Z2020⟩,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨(R u45 Z637 45),(R Z4188 u78 78),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1474,Z5603,Z1474,Z1474⟩,⟨(R u43 Z2224 43),Z6822,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3105⟩,⟨⟨Z972,(R (R Z4939 u12 12) u76 76),Z972,Z972⟩,⟨(R u23 Z1583 23),Z6014,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u109 Z2361 109),Z7200,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3451,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1002,(R (R (R Z4964 u12 12) u22 22) u76 76),Z1002,Z1002⟩,⟨(R Z1623 u87 87),Z6080,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2495 49),Z7430,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z194,Z3686,Z194,Z194⟩,⟨(R u23 Z1155 23),(R Z5082 u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1882,Z6368,Z1882,Z1882⟩,⟨(R (R Z2676 u120 120) u124 124),Z7776,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4070 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1340,Z5355,Z1340,Z1340⟩,⟨(R u56 Z2066 56),Z6618,(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u49 Z2902 49)⟩,⟨⟨Z750,Z4568,Z750,Z750⟩,⟨Z1514,Z5712,Z1514,Z1514⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6905,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3496,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1031,(R (R Z4995 u12 12) u76 76),Z1031,Z1031⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6122,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2516 113),Z7506,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z256,Z3760,Z256,Z256⟩,⟨(R u56 (R u23 Z1208 23) 56),(R Z5146 u78 78),(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨Z1946,Z6420,Z1946,Z1946⟩,⟨Z2734,Z7833,Z2734,Z2734⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4089 u12 12) u76 76),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u28 Z1362 28),Z5385,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6676,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2971⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4904 u12 12) u76 76) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1541 u22 22),Z5791,(R Z1541 u22 22),(R Z1541 u22 22)⟩,⟨(R u109 Z2314 109),Z7013,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3582,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1094 u87 87),(R (R Z5015 u12 12) u76 76),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1772,Z6186,Z1772,Z1772⟩,⟨(R u113 Z2550 113),Z7607,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u23 Z316 23),Z3831,(R u23 Z316 23),(R u23 Z316 23)⟩,⟨Z1283,Z5198,Z1283,Z1283⟩,⟨Z1988,Z6466,Z1988,Z1988⟩,(R Z2784 u120 120)⟩,⟨⟨(R u43 Z532 43),(R (R Z4130 u22 22) u78 78),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u28 Z1418 28),(R Z5453 u22 22),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2202,Z6781,Z2202,Z2202⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨Z926,(R (R Z4924 u12 12) u76 76),Z926,Z926⟩,⟨(R Z1570 u78 78),Z5986,(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u45 Z2332 45),Z7137,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3619,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1137,(R (R Z5040 u12 12) u76 76),Z1137,Z1137⟩,⟨(R u107 Z1828 107),Z6306,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2605 113),Z7665,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z385 72),Z3879,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u28 Z1311 28),Z5258,(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨Z2038,Z6522,Z2038,Z2038⟩,(R u56 Z2841 56)⟩,⟨⟨(R u109 Z663 109),Z4252,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1488,Z5611,Z1488,Z1488⟩,⟨(R u107 Z2228 107),Z6849,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u45 Z3124 45)⟩,⟨⟨(R Z985 u87 87),(R (R Z4943 u12 12) u76 76),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u23 Z1587 23),Z6032,(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7263,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3458,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u28 Z1006 28),(R (R Z4981 u12 12) u76 76),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1627,Z6088,Z1627,Z1627⟩,⟨(R u49 Z2502 49),Z7456,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3712,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u23 Z1159 23),(R (R Z5093 u22 22) u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1887,Z6378,Z1887,Z1887⟩,⟨Z2681,Z7783,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4074 u12 12) u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1350,Z5362,Z1350,Z1350⟩,⟨Z2080,Z6634,Z2080,Z2080⟩,(R u113 Z2924 113)⟩,⟨⟨(R u80 Z756 80),Z4592,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1518,Z5746,Z1518,Z1518⟩,⟨(R u107 Z2269 107),Z6955,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u128 Z3185 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3517,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1040 u92 92),(R (R Z5001 u12 12) u76 76),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6138,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2521 113),Z7535,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z271 u8 8) u22 22),Z3764,(R (R Z271 u8 8) u22 22),(R (R Z271 u8 8) u22 22)⟩,⟨(R u72 Z1239 72),(R Z5152 u78 78),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z1955,Z6432,Z1955,Z1955⟩,⟨(R u56 Z2748 56),Z7843,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z495,(R (R Z4098 u12 12) u76 76),Z495,Z495⟩,⟨Z1397,Z5402,Z1397,Z1397⟩,⟨Z2155,Z6690,Z2155,Z2155⟩,Z2989⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4909 u12 12) u76 76) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1547,Z5907,Z1547,Z1547⟩,⟨(R u109 Z2319 109),Z7031,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u128 Z3239 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3591,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1125,(R (R Z5022 u12 12) u76 76),Z1125,Z1125⟩,⟨Z1779,Z6202,Z1779,Z1779⟩,⟨(R u113 Z2554 113),Z7637,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u23 Z320 23),Z3859,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1292,Z5207,Z1292,Z1292⟩,⟨Z1992,Z6478,Z1992,Z1992⟩,(R u56 Z2795 56)⟩,⟨⟨(R u107 Z557 107),(R Z4152 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u60 (R u28 Z1428 28) 60),(R Z5465 u22 22),(R u60 (R u28 Z1428 28) 60),(R u60 (R u28 Z1428 28) 60)⟩,⟨Z2206,Z6790,Z2206,Z2206⟩,(R u107 Z3037 107)⟩,⟨⟨Z931,(R (R Z4928 u12 12) u76 76),Z931,Z931⟩,⟨Z1575,Z6000,Z1575,Z1575⟩,⟨(R u45 Z2336 45),Z7148,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3318⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3635,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1142,(R (R Z5046 u12 12) u76 76),Z1142,Z1142⟩,⟨Z1850,Z6326,Z1850,Z1850⟩,⟨(R u113 Z2617 113),Z7674,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3883,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u28 Z1318 28),Z5269,(R u28 Z1318 28),(R u28 Z1318 28)⟩,⟨Z2047,Z6574,Z2047,Z2047⟩,(R u56 Z2847 56)⟩,⟨⟨Z688,(R Z4338 u22 22),Z688,Z688⟩,⟨Z1492,Z5630,Z1492,Z1492⟩,⟨(R u107 Z2233 107),Z6857,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u109 Z3139 109)⟩,⟨⟨Z990,(R (R Z4947 u12 12) u76 76),Z990,Z990⟩,⟨Z1591,Z6048,Z1591,Z1591⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7287,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3380,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z995,(R (R (R Z4955 u12 12) u22 22) u76 76),Z995,Z995⟩,⟨Z1610,Z6058,Z1610,Z1610⟩,⟨(R (R Z2458 u16 16) u64 64),Z7407,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u72 Z174 72),Z3656,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1147,(R Z5072 u78 78),Z1147,Z1147⟩,⟨Z1864,Z6340,Z1864,Z1864⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7682,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R u72 Z395 72),(R (R (R Z4052 u12 12) u76 76) u78 78),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u28 Z1323 28),Z5306,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u56 Z2052 56),Z6586,(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u56 Z2859 56)⟩,⟨⟨(R Z695 u16 16),Z4468,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1504,Z5664,Z1504,Z1504⟩,⟨(R u107 Z2238 107),Z6871,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3465,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1018,(R (R Z4986 u12 12) u76 76),Z1018,Z1018⟩,⟨(R u128 Z1655 128),Z6102,(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R u113 Z2509 113),Z7475,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3733,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1164 23),(R Z5116 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u109 Z1918 109),Z6392,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2714 113),Z7791,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z455,(R (R Z4079 u12 12) u76 76),Z455,Z455⟩,⟨(R Z1355 u92 92),Z5371,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u72 Z2090 72),Z6654,(R u72 Z2090 72),(R u72 Z2090 72)⟩,(R u60 Z2947 60)⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4648,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1526,Z5772,Z1526,Z1526⟩,⟨(R u45 Z2301 45),Z6976,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u128 Z3197 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3555,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1077,(R (R Z5006 u12 12) u76 76),Z1077,Z1077⟩,⟨Z1754,Z6156,Z1754,Z1754⟩,⟨(R u49 Z2527 49),Z7558,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z283,Z3813,Z283,Z283⟩,⟨Z1255,(R Z5173 u78 78),Z1255,Z1255⟩,⟨Z1964,Z6442,Z1964,Z1964⟩,Z2777⟩,⟨⟨(R Z509 u76 76),(R (R Z4114 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R Z1407 u92 92),(R Z5435 u22 22),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2177,Z6725,Z2177,Z2177⟩,(R Z2994 u124 124)⟩,⟨⟨Z907,(R (R (R Z4914 u12 12) u76 76) u78 78),Z907,Z907⟩,⟨Z1556,Z5962,Z1556,Z1556⟩,⟨(R u109 Z2324 109),Z7086,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3602,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1130,(R (R Z5029 u12 12) u76 76),Z1130,Z1130⟩,⟨(R u43 Z1789 43),Z6222,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2575,Z7656,Z2575,Z2575⟩⟩,⟨⟨(R u72 Z335 72),Z3868,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1304,Z5235,Z1304,Z1304⟩,⟨Z2009,Z6498,Z2009,Z2009⟩,Z2830⟩,⟨⟨(R u45 Z628 45),(R Z4168 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1468,Z5587,Z1468,Z1468⟩,⟨(R u43 Z2218 43),Z6803,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R Z3047 u124 124)⟩,⟨⟨Z960,(R (R Z4935 u12 12) u76 76),Z960,Z960⟩,⟨(R u23 Z1580 23),Z6008,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2357 109),Z7168,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3415,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z999,(R (R (R Z4959 u12 12) u22 22) u76 76),Z999,Z999⟩,⟨(R Z1619 u87 87),Z6072,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z7427,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨Z183,Z3682,Z183,Z183⟩,⟨(R u23 Z1152 23),(R Z5078 u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1876,Z6356,Z1876,Z1876⟩,⟨Z2664,Z7772,Z2664,Z2664⟩⟩,⟨⟨(R u80 (R u72 Z399 72) 80),(R (R Z4060 u12 12) u76 76),(R u80 (R u72 Z399 72) 80),(R u80 (R u72 Z399 72) 80)⟩,⟨Z1327,Z5346,Z1327,Z1327⟩,⟨Z2060,Z6606,Z2060,Z2060⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨(R Z747 u16 16),Z4556,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1509,Z5692,Z1509,Z1509⟩,⟨Z2242,Z6878,Z2242,Z2242⟩,Z3167⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3491,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1025,(R (R Z4992 u12 12) u76 76),Z1025,Z1025⟩,⟨(R u128 Z1666 128),Z6116,(R u128 Z1666 128),(R u128 Z1666 128)⟩,⟨(R u113 Z2513 113),Z7483,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3756,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1168 23),(R Z5132 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u109 Z1931 109),Z6406,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2725 113),Z7821,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z476,(R (R Z4083 u12 12) u76 76),Z476,Z476⟩,⟨(R Z1359 u92 92),Z5377,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6664,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u60 Z2961 60)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4688,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1535,Z5781,Z1535,Z1535⟩,⟨(R u45 Z2311 45),Z6980,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3572,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1090 u87 87),(R (R Z5012 u12 12) u76 76),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1769,Z6174,Z1769,Z1769⟩,⟨(R u49 Z2531 49),Z7601,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3827,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1278,(R Z5186 u78 78),Z1278,Z1278⟩,⟨Z1981,Z6460,Z1981,Z1981⟩,(R Z2781 u120 120)⟩,⟨⟨(R u43 Z525 43),(R (R Z4119 u12 12) u76 76),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1411 u92 92),(R Z5444 u22 22),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2199,Z6744,Z2199,Z2199⟩,(R Z2998 u124 124)⟩,⟨⟨Z922,(R (R (R Z4920 u12 12) u76 76) u78 78),Z922,Z922⟩,⟨Z1567,Z5980,Z1567,Z1567⟩,⟨(R u109 Z2328 109),Z7111,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3615,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1134,(R (R Z5035 u12 12) u76 76),Z1134,Z1134⟩,⟨(R u107 Z1818 107),Z6298,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2602 113),Z7662,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z382 72),Z3876,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u28 Z1308 28),Z5248,(R u28 Z1308 28),(R u28 Z1308 28)⟩,⟨Z2021,Z6514,Z2021,Z2021⟩,(R (R Z2837 u87 87) u120 120)⟩,⟨⟨(R u109 Z657 109),Z4216,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1475,Z5606,Z1475,Z1475⟩,⟨(R u43 Z2225 43),Z6823,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u45 Z3108 45)⟩,⟨⟨Z982,(R (R Z4940 u12 12) u76 76),Z982,Z982⟩,⟨Z1584,Z6018,Z1584,Z1584⟩,⟨(R u109 Z2363 109),Z7232,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3452,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 Z1003 28),(R (R (R Z4965 u12 12) u22 22) u76 76),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R Z1624 u87 87),Z6082,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u49 Z2496 49),Z7432,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3707,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1156 23),(R Z5086 u78 78),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1884,Z6370,Z1884,Z1884⟩,⟨(R Z2677 u120 120),Z7777,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4071 u12 12) u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1341,Z5356,Z1341,Z1341⟩,⟨Z2076,Z6620,Z2076,Z2076⟩,(R u49 Z2908 49)⟩,⟨⟨(R u80 Z751 80),Z4572,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1515,Z5715,Z1515,Z1515⟩,⟨(R u43 Z2247 43),Z6934,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3498,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1036 u92 92),(R (R Z4996 u12 12) u76 76),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6124,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2517 113),Z7507,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z265,Z3761,Z265,Z265⟩,⟨(R u56 (R u23 Z1210 23) 56),(R Z5147 u78 78),(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨Z1949,Z6422,Z1949,Z1949⟩,⟨(R u56 Z2736 56),Z7834,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4091 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u28 Z1364 28),Z5391,(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6678,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2978⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4905 u12 12) u76 76) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1544 u22 22),Z5796,(R Z1544 u22 22),(R Z1544 u22 22)⟩,⟨(R u109 Z2315 109),Z7014,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨Z87,Z3585,Z87,Z87⟩,⟨Z1122,(R (R Z5016 u12 12) u76 76),Z1122,Z1122⟩,⟨Z1774,Z6188,Z1774,Z1774⟩,⟨(R u113 Z2551 113),Z7618,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u23 Z317 23),Z3847,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1284,Z5201,Z1284,Z1284⟩,⟨Z1989,Z6470,Z1989,Z1989⟩,Z2785⟩,⟨⟨(R u107 Z551 107),(R Z4138 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u60 (R u28 Z1420 28) 60),(R Z5454 u22 22),(R u60 (R u28 Z1420 28) 60),(R u60 (R u28 Z1420 28) 60)⟩,⟨Z2203,Z6787,Z2203,Z2203⟩,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨Z927,(R (R Z4925 u12 12) u76 76),Z927,Z927⟩,⟨(R Z1571 u78 78),Z5994,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u45 Z2333 45),Z7140,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨Z139,Z3620,Z139,Z139⟩,⟨Z1138,(R (R Z5041 u12 12) u76 76),Z1138,Z1138⟩,⟨Z1833,Z6314,Z1833,Z1833⟩,⟨(R u113 Z2613 113),Z7667,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z386 72),Z3880,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1313,Z5263,Z1313,Z1313⟩,⟨Z2043,Z6524,Z2043,Z2043⟩,(R u56 Z2843 56)⟩,⟨⟨(R u109 Z664 109),Z4268,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1489,Z5612,Z1489,Z1489⟩,⟨(R u107 Z2229 107),Z6850,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u45 Z3125 45)⟩,⟨⟨Z986,(R (R Z4944 u12 12) u76 76),Z986,Z986⟩,⟨Z1588,Z6034,Z1588,Z1588⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7269,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3460,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 Z1007 28),(R (R Z4982 u12 12) u76 76),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨(R u28 Z1630 28),Z6090,(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u49 Z2505 49),Z7457,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3713,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1160 23),(R (R Z5094 u22 22) u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1888,Z6382,Z1888,Z1888⟩,⟨(R u49 Z2688 49),Z7784,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4075 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1351,Z5363,Z1351,Z1351⟩,⟨(R u72 Z2082 72),Z6638,(R u72 Z2082 72),(R u72 Z2082 72)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u80 Z758 80),Z4600,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1519,Z5762,Z1519,Z1519⟩,⟨(R u107 Z2270 107),Z6969,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u128 Z3186 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3521,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1041 u92 92),(R (R Z5002 u12 12) u76 76),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1731,Z6140,Z1731,Z1731⟩,⟨Z2522,Z7548,Z2522,Z2522⟩⟩,⟨⟨(R Z272 u22 22),Z3769,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u72 Z1241 72),(R Z5155 u78 78),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z1956,Z6434,Z1956,Z1956⟩,⟨(R Z2759 u22 22),Z7849,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z505,(R (R Z4100 u12 12) u76 76),Z505,Z505⟩,⟨Z1398,Z5410,Z1398,Z1398⟩,⟨Z2170,Z6692,Z2170,Z2170⟩,Z2990⟩,⟨⟨Z883,(R (R (R Z4910 u12 12) u76 76) u78 78),Z883,Z883⟩,⟨Z1549,Z5954,Z1549,Z1549⟩,⟨(R u109 Z2320 109),Z7049,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u128 Z3241 128)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3595,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1126,(R (R Z5023 u12 12) u76 76),Z1126,Z1126⟩,⟨Z1780,Z6206,Z1780,Z1780⟩,⟨(R u113 Z2555 113),Z7652,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z322 u8 8),Z3860,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1293,(R Z5210 u22 22),Z1293,Z1293⟩,⟨Z1993,Z6480,Z1993,Z1993⟩,(R u56 (R u23 Z2796 23) 56)⟩,⟨⟨(R u107 Z558 107),(R Z4156 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u60 (R u28 Z1431 28) 60),(R Z5472 u22 22),(R u60 (R u28 Z1431 28) 60),(R u60 (R u28 Z1431 28) 60)⟩,⟨(R u43 Z2212 43),Z6794,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u107 Z3041 107)⟩,⟨⟨Z932,(R (R Z4929 u12 12) u76 76),Z932,Z932⟩,⟨Z1576,Z6002,Z1576,Z1576⟩,⟨(R u45 Z2337 45),Z7154,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3319⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3637,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1143,(R (R Z5049 u12 12) u76 76),Z1143,Z1143⟩,⟨Z1853,Z6330,Z1853,Z1853⟩,⟨Z2626,Z7675,Z2626,Z2626⟩⟩,⟨⟨(R u72 Z391 72),Z3884,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u28 Z1319 28),Z5272,(R u28 Z1319 28),(R u28 Z1319 28)⟩,⟨Z2048,Z6578,Z2048,Z2048⟩,(R u56 Z2850 56)⟩,⟨⟨Z691,Z4430,Z691,Z691⟩,⟨Z1493,Z5645,Z1493,Z1493⟩,⟨(R u107 Z2234 107),Z6863,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u28 Z991 28),(R (R Z4950 u12 12) u76 76),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u23 Z1592 23),Z6050,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7399,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3382,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z996,(R (R (R Z4956 u12 12) u22 22) u76 76),Z996,Z996⟩,⟨Z1611,Z6066,Z1611,Z1611⟩,⟨(R (R Z2459 u16 16) u64 64),Z7408,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z177,Z3672,Z177,Z177⟩,⟨(R u23 Z1149 23),(R Z5075 u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1866,Z6350,Z1866,Z1866⟩,⟨(R u60 (R u56 Z2646 56) 60),Z7703,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R (R Z4054 u12 12) u76 76),(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨Z1324,(R Z5319 u22 22),Z1324,Z1324⟩,⟨Z2054,Z6588,Z2054,Z2054⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨(R Z697 u16 16),Z4476,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1505,Z5670,Z1505,Z1505⟩,⟨(R u107 Z2239 107),Z6872,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3467,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1019,(R (R Z4989 u12 12) u76 76),Z1019,Z1019⟩,⟨(R u128 Z1660 128),Z6110,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u113 Z2510 113),Z7476,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3735,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1165 23),(R Z5117 u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u109 Z1924 109),Z6394,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2718 113),Z7792,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z459,(R (R Z4080 u12 12) u76 76),Z459,Z459⟩,⟨(R Z1356 u92 92),Z5372,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u72 Z2093 72),Z6658,(R u72 Z2093 72),(R u72 Z2093 72)⟩,(R u60 Z2957 60)⟩,⟨⟨(R u80 Z813 80),Z4656,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1529,Z5773,Z1529,Z1529⟩,⟨(R u45 Z2307 45),Z6977,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3557,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1078,(R (R Z5007 u12 12) u76 76),Z1078,Z1078⟩,⟨Z1755,Z6158,Z1755,Z1755⟩,⟨(R u49 Z2528 49),Z7569,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3816,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1266,(R Z5177 u78 78),Z1266,Z1266⟩,⟨Z1967,Z6450,Z1967,Z1967⟩,Z2778⟩,⟨⟨(R Z510 u78 78),(R (R Z4115 u12 12) u76 76),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1408 u92 92),(R Z5441 u22 22),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2178,Z6727,Z2178,Z2178⟩,(R Z2995 u124 124)⟩,⟨⟨(R Z908 u22 22),(R (R (R Z4915 u12 12) u76 76) u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1558,Z5972,Z1558,Z1558⟩,⟨(R u109 Z2325 109),Z7098,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3603,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1131,(R (R Z5030 u12 12) u76 76),Z1131,Z1131⟩,⟨(R u43 Z1801 43),Z6226,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2578 49),Z7657,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z352 u87 87),Z3873,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1305,Z5236,Z1305,Z1305⟩,⟨Z2017,Z6502,Z2017,Z2017⟩,(R Z2834 u120 120)⟩,⟨⟨(R u45 Z631 45),(R Z4172 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1470,Z5588,Z1470,Z1470⟩,⟨(R u43 Z2222 43),Z6812,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u60 (R u28 Z3067 28) 60)⟩,⟨⟨Z970,(R (R Z4936 u12 12) u76 76),Z970,Z970⟩,⟨(R u23 Z1581 23),Z6010,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 Z2358 109),Z7190,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3417,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u28 Z1000 28),(R (R (R Z4960 u12 12) u22 22) u76 76),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R Z1620 u87 87),Z6074,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z7428,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨(R u72 Z186 72),Z3683,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u23 Z1153 23),(R Z5080 u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1877,Z6358,Z1877,Z1877⟩,⟨Z2670,Z7773,Z2670,Z2670⟩⟩,⟨⟨(R u72 Z402 72),(R (R (R Z4064 u12 12) u22 22) u76 76),(R u72 Z402 72),(R u72 Z402 72)⟩,⟨Z1338,Z5352,Z1338,Z1338⟩,⟨(R u56 Z2061 56),Z6612,(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨(R Z748 u16 16),Z4558,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1510,Z5709,Z1510,Z1510⟩,⟨(R u43 Z2243 43),Z6889,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3176⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3493,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1027,(R (R Z4993 u12 12) u76 76),Z1027,Z1027⟩,⟨(R u128 (R u80 Z1667 80) 128),Z6118,(R u128 (R u80 Z1667 80) 128),(R u128 (R u80 Z1667 80) 128)⟩,⟨(R u113 Z2514 113),Z7492,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z244,Z3758,Z244,Z244⟩,⟨Z1201,(R Z5138 u78 78),Z1201,Z1201⟩,⟨Z1939,Z6414,Z1939,Z1939⟩,⟨(R u113 Z2726 113),Z7825,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z477,(R (R Z4084 u12 12) u76 76),Z477,Z477⟩,⟨Z1360,Z5380,Z1360,Z1360⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6666,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R u60 Z2962 60)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4692,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1538,Z5788,Z1538,Z1538⟩,⟨(R u45 Z2312 45),Z6990,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3575,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1091 u87 87),(R (R Z5013 u12 12) u76 76),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1770,Z6178,Z1770,Z1770⟩,⟨(R u49 Z2532 49),Z7602,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z300,Z3829,Z300,Z300⟩,⟨Z1279,Z5196,Z1279,Z1279⟩,⟨Z1982,Z6461,Z1982,Z1982⟩,(R Z2782 u120 120)⟩,⟨⟨(R u43 Z530 43),(R (R Z4120 u12 12) u76 76),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1412,(R Z5446 u22 22),Z1412,Z1412⟩,⟨Z2200,Z6758,Z2200,Z2200⟩,Z2999⟩,⟨⟨Z923,(R (R Z4921 u12 12) u76 76),Z923,Z923⟩,⟨(R Z1568 u78 78),Z5982,(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u45 Z2330 45),Z7112,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3616,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1135,(R (R Z5036 u12 12) u76 76),Z1135,Z1135⟩,⟨(R u107 Z1819 107),Z6300,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2603 113),Z7663,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 Z383 72),Z3877,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u28 Z1309 28),Z5251,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2022,Z6516,Z2022,Z2022⟩,(R (R Z2838 u87 87) u120 120)⟩,⟨⟨(R u109 Z659 109),Z4220,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1477,Z5609,Z1477,Z1477⟩,⟨(R u107 Z2226 107),Z6824,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z983 u87 87),(R (R Z4941 u12 12) u76 76),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1585,Z6020,Z1585,Z1585⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7236,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3454,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z1004 28),(R (R Z4979 u12 12) u76 76),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1625,Z6084,Z1625,Z1625⟩,⟨(R u49 Z2499 49),Z7435,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3708,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1157 23),(R (R Z5090 u22 22) u78 78),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1885,Z6372,Z1885,Z1885⟩,⟨(R (R Z2679 u120 120) u124 124),Z7778,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z429,(R (R Z4072 u12 12) u76 76),Z429,Z429⟩,⟨Z1342,Z5357,Z1342,Z1342⟩,⟨Z2077,Z6622,Z2077,Z2077⟩,(R u49 Z2911 49)⟩,⟨⟨(R u80 Z752 80),Z4584,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1516,Z5716,Z1516,Z1516⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6942,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3500,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1037 u92 92),(R (R Z4997 u12 12) u76 76),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6126,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2518 113),Z7508,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),Z3762,(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨(R u56 Z1219 56),(R Z5150 u78 78),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1950,Z6426,Z1950,Z1950⟩,⟨(R u56 Z2745 56),Z7835,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z484,(R (R Z4092 u12 12) u76 76),Z484,Z484⟩,⟨(R u28 Z1365 28),Z5395,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6680,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2979⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R (R Z4906 u12 12) u22 22) u76 76) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1545 u22 22),Z5797,(R Z1545 u22 22),(R Z1545 u22 22)⟩,⟨(R u109 Z2316 109),Z7018,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨Z88,Z3586,Z88,Z88⟩,⟨Z1123,(R (R Z5019 u12 12) u76 76),Z1123,Z1123⟩,⟨Z1775,Z6190,Z1775,Z1775⟩,⟨(R u113 Z2552 113),Z7619,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z318,Z3854,Z318,Z318⟩,⟨Z1286,Z5203,Z1286,Z1286⟩,⟨Z1990,Z6474,Z1990,Z1990⟩,(R Z2786 u120 120)⟩,⟨⟨(R u107 Z554 107),(R Z4143 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u60 (R u28 Z1422 28) 60),(R Z5458 u22 22),(R u60 (R u28 Z1422 28) 60),(R u60 (R u28 Z1422 28) 60)⟩,⟨Z2204,Z6788,Z2204,Z2204⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨Z929,(R (R Z4926 u12 12) u76 76),Z929,Z929⟩,⟨Z1572,Z5996,Z1572,Z1572⟩,⟨(R u45 Z2334 45),Z7141,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨Z141,Z3632,Z141,Z141⟩,⟨Z1139,(R (R Z5042 u12 12) u76 76),Z1139,Z1139⟩,⟨Z1837,Z6318,Z1837,Z1837⟩,⟨(R u113 Z2614 113),Z7668,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z3881,(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨Z1314,Z5266,Z1314,Z1314⟩,⟨Z2044,Z6526,Z2044,Z2044⟩,(R u56 Z2844 56)⟩,⟨⟨(R Z665 u78 78),Z4294,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1490,Z5615,Z1490,Z1490⟩,⟨(R u107 Z2230 107),Z6851,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z988 u87 87),(R (R Z4945 u12 12) u76 76),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u23 Z1589 23),Z6044,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7270,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3462,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1008,(R (R Z4983 u12 12) u76 76),Z1008,Z1008⟩,⟨(R u28 Z1636 28),Z6092,(R u28 Z1636 28),(R u28 Z1636 28)⟩,⟨(R u113 Z2506 113),Z7459,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3715,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1161 23),(R (R Z5096 u22 22) u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1889,Z6384,Z1889,Z1889⟩,⟨(R u49 Z2694 49),Z7787,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4076 u12 12) u76 76),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1352,Z5365,Z1352,Z1352⟩,⟨(R u72 Z2084 72),Z6642,(R u72 Z2084 72),(R u72 Z2084 72)⟩,(R u113 Z2934 113)⟩,⟨⟨Z767,Z4604,Z767,Z767⟩,⟨Z1522,Z5763,Z1522,Z1522⟩,⟨(R u107 Z2273 107),Z6973,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u128 Z3188 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3522,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1042,(R (R Z5003 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1742,Z6150,Z1742,Z1742⟩,⟨(R u49 Z2523 49),Z7552,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z273 u8 8) u22 22),Z3773,(R (R Z273 u8 8) u22 22),(R (R Z273 u8 8) u22 22)⟩,⟨(R u72 Z1244 72),(R Z5156 u78 78),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z1959,Z6436,Z1959,Z1959⟩,Z2768⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4102 u12 12) u76 76),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1399,Z5411,Z1399,Z1399⟩,⟨Z2173,Z6694,Z2173,Z2173⟩,Z2991⟩,⟨⟨(R Z904 u22 22),(R (R (R Z4911 u12 12) u76 76) u78 78),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1550,Z5956,Z1550,Z1550⟩,⟨(R u109 Z2321 109),Z7070,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u128 Z3242 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3596,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1127,(R (R Z5024 u12 12) u76 76),Z1127,Z1127⟩,⟨Z1781,Z6210,Z1781,Z1781⟩,⟨(R u113 Z2556 113),Z7653,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3861,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1299,(R Z5211 u22 22),Z1299,Z1299⟩,⟨Z1994,Z6482,Z1994,Z1994⟩,(R u56 (R u23 Z2797 23) 56)⟩,⟨⟨(R Z559 u76 76),(R Z4158 u78 78),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u28 (R Z1434 u12 12) 28),(R Z5481 u22 22),(R u28 (R Z1434 u12 12) 28),(R u28 (R Z1434 u12 12) 28)⟩,⟨(R u43 Z2213 43),Z6800,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u107 Z3042 107)⟩,⟨⟨Z933,(R (R Z4930 u12 12) u76 76),Z933,Z933⟩,⟨(R u23 Z1577 23),Z6005,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u45 Z2338 45),Z7158,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3320⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3639,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1144,(R (R Z5050 u12 12) u76 76),Z1144,Z1144⟩,⟨Z1856,Z6332,Z1856,Z1856⟩,⟨Z2628,Z7676,Z2628,Z2628⟩⟩,⟨⟨(R u72 Z392 72),Z3885,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u28 Z1320 28),Z5275,(R u28 Z1320 28),(R u28 Z1320 28)⟩,⟨Z2049,Z6581,Z2049,Z2049⟩,(R u56 Z2852 56)⟩,⟨⟨(R Z692 u16 16),Z4432,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1494,Z5653,Z1494,Z1494⟩,⟨(R u107 Z2235 107),Z6865,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u109 Z3143 109)⟩,⟨⟨Z992,(R (R Z4951 u12 12) u76 76),Z992,Z992⟩,⟨Z1599,Z6052,Z1599,Z1599⟩,⟨Z2435,Z7402,Z2435,Z2435⟩,Z3375⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31666 ok31666)
