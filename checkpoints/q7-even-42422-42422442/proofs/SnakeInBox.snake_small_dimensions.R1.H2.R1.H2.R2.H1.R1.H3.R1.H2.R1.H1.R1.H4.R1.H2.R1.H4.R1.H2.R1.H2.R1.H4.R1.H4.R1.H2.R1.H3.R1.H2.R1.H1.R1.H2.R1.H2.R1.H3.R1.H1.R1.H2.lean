import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s39868 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293453) (lf 1099008059235991600) (lf 57349)) (node (lf 10671579283) (lf 94568200896536) (lf 10671579283) (lf 10671579283)) (node (lf 34638441930791) (lf 122606687879206) (lf 34638441930791) (lf 34638441930791)) (node (lf 1810635) (lf 1071933684510490636) (lf 1810635) (lf 1810635))) (node (node (lf 79791760605864921497911300) (lf 3522871) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8412526037914533249156) (lf 123155906297886) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325175) (lf 950362886877184042) (lf 17114325175) (lf 17114325175)) (node (lf 1925283) (lf 738671708118220820) (lf 1925283) (lf 1925283))) (node (node (lf 43431850270731) (lf 3482023) (lf 43431850270731) (lf 43431850270731)) (node (lf 26941055082509) (lf 123157382692916) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 134154579509328) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307900154029) (lf 846774597218435122) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1220629) (lf 12215148598) (lf 1220629) (lf 1220629)) (node (lf 26941055115281) (lf 1004384090159480844) (lf 26941055115281) (lf 26941055115281)) (node (lf 134705007239381) (lf 7231970428395444469768) (lf 134705007239381) (lf 134705007239381)) (node (lf 17114783975) (lf 9002776811174164250662) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1597579) (lf 3473689) (lf 1099008059235991608) (lf 1597579)) (node (lf 10551960982613777399830) (lf 7822338305145354944536) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 66524279136309) (lf 129757338665068) (lf 66524279136309) (lf 66524279136309)) (node (lf 794717) (lf 882782498147827724) (lf 794717) (lf 794717))) (node (node (lf 110512261243017) (lf 3260741) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005875298439) (lf 116559507521576) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681115941660810297348) (lf 122608163455024) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 846758097833099284) (lf 16443613413) (lf 16443613413))) (node (node (lf 113811198713999) (lf 3539327) (lf 113811198713999) (lf 113811198713999)) (node (lf 103915460010125) (lf 113263388508236) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886822541) (lf 6936615357632695353352) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911023) (lf 129753110380624) (lf 16040911023) (lf 16040911023))) (node (node (lf 99516071190661) (lf 17046986878) (lf 99516071190661) (lf 99516071190661)) (node (lf 16308936883) (lf 1071972719187050508) (lf 16308936883) (lf 16308936883)) (node (lf 974871) (lf 639588116658765836) (lf 974871) (lf 974871)) (node (lf 2056435) (lf 8707709970787567370278) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10000343173) (lf 3227941) (lf 10000343173) (lf 10000343173)) (node (lf 123705863905425) (lf 11677319196) (lf 123705863905425) (lf 123705863905425)) (node (lf 12685041819) (lf 950363985986175012) (lf 12685041819) (lf 12685041819)) (node (lf 778271) (lf 747675607227482126) (lf 778271) (lf 778271))) (node (node (lf 11476787339) (lf 3539279) (lf 11476787339) (lf 11476787339)) (node (lf 31339370061833) (lf 9371954888128416448552) (lf 31339370061833) (lf 31339370061833)) (node (lf 5302198343) (lf 950367285460631602) (lf 5302198343) (lf 5302198343)) (node (lf 15503777959) (lf 9003074038853966594068) (lf 15503777959) (lf 15503777959))) (node (node (lf 26939175854093) (lf 286748) (lf 26939175854093) (lf 26939175854093)) (node (lf 26941189316623) (lf 122605076635662) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644899552838074382) (lf 87970057420808) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846315699) (lf 8707628904894762926116) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268893319) (lf 7527028265980833103888) (lf 10268893319) (lf 10268893319)) (node (lf 64324987412501) (lf 122605076414478) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798002143725928598) (lf 87970325921804) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 115457101795695841518534718) (lf 93463857528874) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13355786375) (lf 3457325) (lf 13355786375) (lf 13355786375)) (node (lf 55528894308389) (lf 16643981340) (lf 55528894308389) (lf 55528894308389)) (node (lf 33538661785629) (lf 116009617260582) (lf 33538661785629) (lf 33538661785629)) (node (lf 876647) (lf 855761999895183374) (lf 876647) (lf 876647))) (node (node (lf 81000834017453136398098436) (lf 3375457) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 15772000427) (lf 98967723868206) (lf 15772000427) (lf 15772000427)) (node (lf 12101460473106039078920) (lf 116011093852220) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7315742763) (lf 93469226172458) (lf 7315742763) (lf 7315742763))) (node (node (lf 88520417992845) (lf 13087522846) (lf 88520417992845) (lf 88520417992845)) (node (lf 131403384971431) (lf 122604673761288) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535388905489) (lf 747672310303211528) (lf 44535388905489) (lf 44535388905489)) (node (lf 134705544077493) (lf 90165322645540) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10330573028832560971784) (lf 116557896908816) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 134702322573477) (lf 116008409235476) (lf 134702322573477) (lf 134702322573477)) (node (lf 16711950553) (lf 747674507715854348) (lf 16711950553) (lf 16711950553)) (node (lf 3252619) (lf 103358120001584) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408145) (lf 8707709977384637136946) (lf 77978150488493595035746308)) (node (lf 1269899) (lf 98966247473176) (lf 1269899) (lf 1269899)) (node (lf 105015642841255) (lf 14966587440) (lf 105015642841255) (lf 105015642841255)) (node (lf 2056415) (lf 846753699786588172) (lf 2056415) (lf 2056415))) (node (node (lf 84122371432583) (lf 3277113) (lf 84122371432583) (lf 84122371432583)) (node (lf 88858040197222780681601030) (lf 95668786282536) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 105015642808479) (lf 1004410480452206634) (lf 105015642808479) (lf 105015642808479)) (node (lf 8929278100447367282850) (lf 7231871355800711905300) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 43432789811215) (lf 3408249) (lf 43432789811215) (lf 43432789811215)) (node (lf 59926672416781) (lf 112162400469046) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928820162573) (lf 1099008066416705644) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307497500845) (lf 107762877497400) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 29139004497941) (lf 13423108168) (lf 29139004497941) (lf 29139004497941)) (node (lf 1369121227842879504) (lf 950350790235832332) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 134704470204565) (lf 9002857859474782650376) (lf 134704470204565) (lf 134704470204565)) (node (lf 2039929) (lf 1098969576328527910) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1089541) (lf 3391773) (lf 1062952873400860732) (lf 1089541)) (node (lf 88521357615247) (lf 927828389891653660) (lf 88521357615247) (lf 88521357615247)) (node (lf 31339638497305) (lf 950350791846445092) (lf 31339638497305) (lf 31339638497305)) (node (lf 6241820701) (lf 6936642382528994508814) (lf 6241820701) (lf 6241820701))) (node (node (lf 7379454317793297612932) (lf 3408201) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8486322021408760414342) (lf 7527172394363048755240) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 112713432342661) (lf 5570691120) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547813) (lf 1098959680723943444) (lf 16443547813) (lf 16443547813))) (node (node (lf 96217938911367) (lf 89620398440472) (lf 96217938911367) (lf 96217938911367)) (node (lf 846771849111306380) (lf 139651667968076) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1062962225558880396) (lf 6272559592575707807752) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140203773485231) (lf 747687701318516772) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 810731505810817156) (lf 1144024269602144328) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16308920467) (lf 950340894765252622) (lf 16308920467) (lf 16308920467)) (node (lf 1777863) (lf 8707502790911056789516) (lf 1777863) (lf 1777863)) (node (lf 8255348797) (lf 9003074048749571244070) (lf 8255348797) (lf 8255348797)))) (node (node (node (lf 11074117765) (lf 3162407) (lf 11074117765) (lf 11074117765)) (node (lf 123156108132496) (lf 12080021532) (lf 123156108132496) (lf 123156108132496)) (node (lf 12819259563) (lf 122606553006116) (lf 12819259563) (lf 12819259563)) (node (lf 1826975) (lf 7010528438015769264142) (lf 1826975) (lf 1826975))) (node (node (lf 7453250302387237781643) (lf 3424597) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11342766217) (lf 98967589650476) (lf 11342766217) (lf 11342766217)) (node (lf 15503843527) (lf 1098994319501459506) (lf 15503843527) (lf 15503843527)) (node (lf 16711999657) (lf 801730904363253796) (lf 16711999657) (lf 16711999657))) (node (node (lf 44533509398543) (lf 109962102112284) (lf 44533509398543) (lf 44533509398543)) (node (lf 61026184060943) (lf 950340894362599432) (lf 61026184060943) (lf 61026184060943)) (node (lf 1071978770998051014) (lf 1062937482117349384) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121131093) (lf 846766893926055972) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671546503) (lf 9371702673355143708688) (lf 10671546503) (lf 10671546503)) (node (lf 31339638464533) (lf 78070896263182) (lf 31339638464533) (lf 31339638464533)) (node (lf 8120901717) (lf 1062937482385784844) (lf 8120901717) (lf 8120901717)) (node (lf 1148555359906676926) (lf 846770193803214890) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 11208417415) (lf 3244337) (lf 11208417415) (lf 11208417415)) (node (lf 88255274414891845003001860) (lf 92369580261406) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1423171020843745308) (lf 1004407181648838694) (lf 1423171020843745308) (lf 1423171020843745308)) (node (lf 942147) (lf 765699907515662356) (lf 942147) (lf 942147))) (node (node (lf 95117487743109) (lf 3514795) (lf 95117487743109) (lf 95117487743109)) (node (lf 1417261) (lf 112161863598126) (lf 1417261) (lf 1417261)) (node (lf 972888033719779464) (lf 1071972722408276028) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15906726091) (lf 882798996190953514) (lf 15906726091) (lf 15906726091))) (node (node (lf 720655664502898824) (lf 11275624488) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 105015105872015) (lf 950367282642059272) (lf 105015105872015) (lf 105015105872015)) (node (lf 12396644407632368042000) (lf 74770549178376) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 9150688575524852891828) (lf 846766895268331556) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 88520954912905) (lf 7822320286348798918672) (lf 88520954912905) (lf 88520954912905)) (node (lf 134702859460757) (lf 950362885400789012) (lf 134702859460757) (lf 134702859460757)) (node (lf 16711884953) (lf 765688906225369100) (lf 16711884953) (lf 16711884953)) (node (lf 3318163) (lf 134148203675696) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3391763) (lf 103359462211640) (lf 1335429)) (node (lf 10478020865789331144716) (lf 109961363914776) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 855784546461073558) (lf 14966587448) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1728667) (lf 1098955282677432332) (lf 1728667) (lf 1728667))) (node (node (lf 84122371432581) (lf 3277117) (lf 84122371432581) (lf 84122371432581)) (node (lf 100617059377319) (lf 100066832859176) (lf 100617059377319) (lf 100617059377319)) (node (lf 1144019320927797406) (lf 1071979318270083114) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 7315693605) (lf 81367618945044) (lf 7315693605) (lf 7315693605))) (node (node (lf 87420906365067) (lf 3219847) (lf 87420906365067) (lf 87420906365067)) (node (lf 59927477723149) (lf 136351656640566) (lf 59927477723149) (lf 59927477723149)) (node (lf 100344827885064449117683724) (lf 6272523563778688778248) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 69826438291535) (lf 882808891795603516) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 46732801187861) (lf 13825761358) (lf 46732801187861) (lf 46732801187861)) (node (lf 11289650596080848748562) (lf 116007872430092) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 9002984002601856041108) (lf 1071931485487497224) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13872496543863466033208) (lf 855775192826708006) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 4630585349) (lf 3359007) (lf 9003074060844199149628) (lf 4630585349)) (node (lf 8191075032088930599054) (lf 810740295393411100) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11511025036863824265240) (lf 116009482977316) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101305045) (lf 87970460073998) (lf 15101305045) (lf 15101305045))) (node (node (lf 1006739467) (lf 3375437) (lf 1006739467) (lf 1006739467)) (node (lf 31338833174565) (lf 7822338313941447966760) (lf 31338833174565) (lf 31338833174565)) (node (lf 125907840311429) (lf 129757338239024) (lf 125907840311429) (lf 125907840311429)) (node (lf 1958119) (lf 8707709960891962720276) (lf 1958119) (lf 1958119))) (node (node (lf 6420178585566483398790) (lf 878301993096364056) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8707709974640019669132) (lf 139651802185806) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1695823) (lf 6936642379230459625480) (lf 1695823) (lf 1695823)) (node (lf 1958125) (lf 747687703466000420) (lf 1958125) (lf 1958125))) (node (node (lf 954862087049461892) (lf 83572547584016) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339638579237) (lf 950350790370050062) (lf 31339638579237) (lf 31339638579237)) (node (lf 2023635) (lf 666609713886167052) (lf 2023635) (lf 2023635)) (node (lf 892989) (lf 882798990016774186) (lf 892989) (lf 892989)))) (node (node (node (lf 13221798021) (lf 3326247) (lf 13221798021) (lf 13221798021)) (node (lf 319523) (lf 12214255644) (lf 319523) (lf 319523)) (node (lf 16845791403) (lf 1071979317867429924) (lf 16845791403) (lf 16845791403)) (node (lf 123709958095064) (lf 6936777490517815869454) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 24740957921293) (lf 3408215) (lf 24740957921293) (lf 24740957921293)) (node (lf 10994466657705893576714) (lf 112161729380396) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1646665) (lf 116011630624824) (lf 1646665) (lf 1646665)) (node (lf 16711983273) (lf 1062939682751217700) (lf 16711983273) (lf 16711983273))) (node (node (lf 44533509398537) (lf 116561319460892) (lf 44533509398537) (lf 44533509398537)) (node (lf 34637770743823) (lf 1004392885984198664) (lf 34637770743823) (lf 34637770743823)) (node (lf 8781650092016033906830) (lf 738665108900970504) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852433461) (lf 1098968476816900132) (lf 7852433461) (lf 7852433461))) (node (node (lf 1253401) (lf 7527046280379342618640) (lf 1253401) (lf 1253401)) (node (lf 64325524299813) (lf 1071979316391034894) (lf 64325524299813) (lf 64325524299813)) (node (lf 8120901705) (lf 6567779557548658819084) (lf 8120901705) (lf 8120901705)) (node (lf 1040481) (lf 8707718980185845383210) (lf 1040481) (lf 1040481)))) (node (node (node (lf 13745036271623) (lf 3195187) (lf 13745036271623) (lf 13745036271623)) (node (lf 125905692598437) (lf 94568603549726) (lf 125905692598437) (lf 125905692598437)) (node (lf 34638307647519) (lf 1062972118746890278) (lf 34638307647519) (lf 34638307647519)) (node (lf 1990885) (lf 846764700808478740) (lf 1990885) (lf 1990885))) (node (node (lf 774698310208405636) (lf 3342691) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59926672416811) (lf 136351119769646) (lf 59926672416811) (lf 59926672416811)) (node (lf 15772262603) (lf 1071979319612260414) (lf 15772262603) (lf 15772262603)) (node (lf 16040943787) (lf 97867272699952) (lf 16040943787) (lf 16040943787))) (node (node (lf 87970662154376) (lf 11544059948) (lf 87970662154376) (lf 87970662154376)) (node (lf 855780147877691534) (lf 1062965519663857672) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1728707) (lf 1098953083654111240) (lf 1728707) (lf 1728707)) (node (lf 8121147447) (lf 8707718976887310499876) (lf 8121147447) (lf 8121147447))) (node (node (lf 7969714099905612644488) (lf 954846689523630104) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1098981675319574676) (lf 122605479264276) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 778267) (lf 8707628891700623392780) (lf 778267) (lf 778267)) (node (lf 3178761) (lf 1071960072789655600) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335431) (lf 3326229) (lf 107757508788280) (lf 1335431)) (node (lf 85837127663780156267462668) (lf 123155503644696) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1107989974220062870) (lf 122608701145156) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9224371956932425629850) (lf 8781496932788888633356) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 110511187370117) (lf 3547567) (lf 110511187370117) (lf 110511187370117)) (node (lf 127005875314855) (lf 9371765736944066543656) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663171) (lf 14160429104) (lf 1663171) (lf 1663171)) (node (lf 1941733) (lf 6936777493816350752788) (lf 1941733) (lf 1941733))) (node (node (lf 96216999387271) (lf 3383707) (lf 96216999387271) (lf 96216999387271)) (node (lf 130303739125925) (lf 116561655005256) (lf 130303739125925) (lf 130303739125925)) (node (lf 112713566560397) (lf 7231754255613330292744) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943823) (lf 1098981673909780540) (lf 16040943823) (lf 16040943823))) (node (node (lf 83418980840616371656237060) (lf 15033720928) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12282405043) (lf 1004410478438940684) (lf 12282405043) (lf 12282405043)) (node (lf 729111) (lf 6051171644292049518604) (lf 729111) (lf 729111)) (node (lf 1040507) (lf 1071947978161717286) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2483200005) (lf 3490079) (lf 2483200005) (lf 2483200005)) (node (lf 8191210140077751713934) (lf 1008898681950502940) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819341491) (lf 116009483042852) (lf 12819341491) (lf 12819341491)) (node (lf 1826911) (lf 1062937482520002574) (lf 1826911) (lf 1826911))) (node (node (lf 10403029131) (lf 3359055) (lf 10403029131) (lf 10403029131)) (node (lf 31338833174537) (lf 9371873823335123632168) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412634141899923931268) (lf 134155384815664) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577847527) (lf 9002866873271107174420) (lf 16577847527) (lf 16577847527))) (node (node (lf 7600842271574581174406) (lf 1144021517937393688) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 34637904994347) (lf 136354475212896) (lf 34637904994347) (lf 34637904994347)) (node (lf 100949364644900102929465414) (lf 8707529810309797806088) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577896691) (lf 6936741473815424745508) (lf 16577896691) (lf 16577896691))) (node (node (lf 3691192343) (lf 927820693310242832) (lf 3691192343) (lf 3691192343)) (node (lf 33538661834773) (lf 122605076348942) (lf 33538661834773) (lf 33538661834773)) (node (lf 1826967) (lf 738678309214519308) (lf 1826967) (lf 1826967)) (node (lf 8523833455) (lf 801734195918815274) (lf 8523833455) (lf 8523833455)))) (node (node (node (lf 2617319431) (lf 3244331) (lf 2617319431) (lf 2617319431)) (node (lf 1368227) (lf 13690830876) (lf 1368227) (lf 1368227)) (node (lf 1126004373065121946) (lf 1004396186532397094) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 123709958062240) (lf 846754800640425998) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 80999653353768227677749252) (lf 3391835) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745468587) (lf 136350985551916) (lf 11745468587) (lf 11745468587)) (node (lf 12101460473106039095364) (lf 134154579509304) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16711753897) (lf 801732003874881574) (lf 16711753897) (lf 16711753897))) (node (node (lf 10035389090457605750796) (lf 878297595452440606) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 61027123585039) (lf 116007603929096) (lf 61027123585039) (lf 61027123585039)) (node (lf 53331750412361) (lf 8707601867903835865096) (lf 53331750412361) (lf 53331750412361)) (node (lf 134706483601589) (lf 8707664933691781955620) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10330573011789929414664) (lf 100065222246416) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 103915996995749) (lf 950349691261059092) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564368585) (lf 738667310071709708) (lf 14564368585) (lf 14564368585)) (node (lf 3162371) (lf 846774590507466800) (lf 3162371) (lf 3162371)))) (node (node (node (lf 40134926016521) (lf 3424565) (lf 40134926016521) (lf 40134926016521)) (node (lf 125906229502117) (lf 109961766567966) (lf 125906229502117) (lf 125906229502117)) (node (lf 1432179319744348190) (lf 116009885630506) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 1990887) (lf 6567779561946705330196) (lf 1990887) (lf 1990887))) (node (node (lf 918828891447050372) (lf 3309933) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 33538124898317) (lf 109963242962996) (lf 33538124898317) (lf 33538124898317)) (node (lf 15772246155) (lf 1098994320709419076) (lf 15772246155) (lf 15772246155)) (node (lf 7315497005) (lf 10738073648) (lf 7315497005) (lf 7315497005))) (node (node (lf 10134659219) (lf 1144021519413788718) (lf 10134659219) (lf 10134659219)) (node (lf 1071961176664227982) (lf 1098994316682887176) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135043605) (lf 9002812823478508863496) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130791) (lf 9003074047650059616292) (lf 16712130791) (lf 16712130791))) (node (node (lf 972865490711117960) (lf 7527028270378879615000) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1499191) (lf 1098994317488193556) (lf 1499191) (lf 1499191)) (node (lf 1007643) (lf 855760899175481356) (lf 1007643) (lf 1007643)) (node (lf 3326217) (lf 1098986069003108400) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 90117) (lf 3326221) (lf 846774590507515954) (lf 90117)) (node (lf 10671579275) (lf 7527046284777389129752) (lf 10671579275) (lf 10671579275)) (node (lf 93696104730989123407855638) (lf 116009886548010) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056413) (lf 1098955282677366796) (lf 2056413) (lf 2056413))) (node (node (lf 79791760605869319544422404) (lf 3178809) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8412526040113556504708) (lf 136350046027806) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819226783) (lf 1004406082405629994) (lf 12819226783) (lf 12819226783)) (node (lf 1990851) (lf 9002749779680795328532) (lf 1990851) (lf 1990851))) (node (node (lf 17043571204103) (lf 3178869) (lf 17043571204103) (lf 17043571204103)) (node (lf 59926672416805) (lf 136351522422836) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162629) (lf 134155384815696) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906676941) (lf 97867272945714) (lf 15906676941) (lf 15906676941))) (node (node (lf 46730922074131) (lf 13087719478) (lf 46730922074131) (lf 46730922074131)) (node (lf 11215841098488869093392) (lf 122606285062156) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 134704738771141) (lf 846751502105542664) (lf 134704738771141) (lf 134704738771141)) (node (lf 17114783927) (lf 91263223595046) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1335443) (lf 3490073) (lf 882808886426894396) (lf 1335443)) (node (lf 10551960982613777399822) (lf 819741997224149020) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 31339772715033) (lf 130856044986478) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510321693) (lf 1062926485121794060) (lf 6510321693) (lf 6510321693))) (node (node (lf 6198790635083801870468) (lf 3293509) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6715398561535624495238) (lf 123156577386536) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926681115943859833552900) (lf 122608297689136) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676933) (lf 855765297222058004) (lf 15906676933) (lf 15906676933))) (node (node (lf 96217938911371) (lf 3244417) (lf 96217938911371) (lf 96217938911371)) (node (lf 130304812884133) (lf 116561923440716) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629901) (lf 639585919246123016) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114718415) (lf 130852622024784) (lf 17114718415) (lf 17114718415))) (node (node (lf 117108257235077) (lf 17047249022) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282388627) (lf 1071979316256817164) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038938879508502) (lf 6936615359831718608908) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2056427) (lf 9002857875967457067046) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11074084997) (lf 3260709) (lf 11074084997) (lf 11074084997)) (node (lf 88521290481808) (lf 918829986595848220) (lf 88521290481808) (lf 88521290481808)) (node (lf 16845873331) (lf 1004407181514620964) (lf 16845873331) (lf 16845873331)) (node (lf 1843423) (lf 6936723447322287325198) (lf 1843423) (lf 1843423))) (node (node (lf 13624270987) (lf 3342673) (lf 13624270987) (lf 13624270987)) (node (lf 10920724719606218145800) (lf 9372062974519473537064) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 13893181639) (lf 116010422763570) (lf 13893181639) (lf 13893181639)) (node (lf 2040039) (lf 747687708834709540) (lf 2040039) (lf 2040039))) (node (node (lf 44531361898509) (lf 1335324) (lf 44531361898509) (lf 44531361898509)) (node (lf 61026184060967) (lf 1004379691844468744) (lf 61026184060967) (lf 61026184060967)) (node (lf 113813078204559) (lf 87970057486344) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224480056519836713138) (lf 9002776810074652622884) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282175639) (lf 7600815242275805528080) (lf 12282175639) (lf 12282175639)) (node (lf 33538930286629) (lf 950362884998135822) (lf 33538930286629) (lf 33538930286629)) (node (lf 1777753) (lf 846764700271607820) (lf 1777753) (lf 1777753)) (node (lf 140204310388927) (lf 1062942977796014122) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 10134610055) (lf 3457327) (lf 10134610055) (lf 10134610055)) (node (lf 88253503491431971867082756) (lf 17046683676) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4094074925) (lf 122606687027238) (lf 4094074925) (lf 4094074925)) (node (lf 942183) (lf 1062927584633421838) (lf 942183) (lf 942183))) (node (node (lf 95117487743115) (lf 3408225) (lf 95117487743115) (lf 95117487743115)) (node (lf 11745452171) (lf 7527082325669036064814) (lf 11745452171) (lf 11745452171)) (node (lf 13490512009) (lf 122608163618876) (lf 13490512009) (lf 13490512009)) (node (lf 7449960491) (lf 801734202898137130) (lf 7449960491) (lf 7449960491))) (node (node (lf 88520417992841) (lf 900827138461597726) (lf 88520417992841) (lf 88520417992841)) (node (lf 105015105904783) (lf 950362884595482632) (lf 105015105904783) (lf 105015105904783)) (node (lf 53331750395921) (lf 765686706665242632) (lf 53331750395921) (lf 53331750395921)) (node (lf 1117027414004498644) (lf 1062939679261130788) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 88520954929301) (lf 123154966773776) (lf 88520954929301) (lf 88520954929301)) (node (lf 134702322573461) (lf 122605479002132) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101272217) (lf 6936723446222775697420) (lf 15101272217) (lf 15101272217)) (node (lf 3260675) (lf 104457765847088) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1106053) (lf 3440913) (lf 9002857882564526833714) (lf 1106053)) (node (lf 15944730714125) (lf 7822230218754297856024) (lf 15944730714125) (lf 15944730714125)) (node (lf 100617327796375) (lf 116010423418930) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826971) (lf 882782497342423052) (lf 1826971) (lf 1826971))) (node (node (lf 92918464454791) (lf 3178813) (lf 92918464454791) (lf 92918464454791)) (node (lf 88859811120685952419553314) (lf 8264925063722461151272) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 140200551833775) (lf 116009885892650) (lf 140200551833775) (lf 140200551833775)) (node (lf 1876069) (lf 765693303735009300) (lf 1876069) (lf 1876069))) (node (node (lf 43433863553039) (lf 3424633) (lf 43433863553039) (lf 43433863553039)) (node (lf 33538124849165) (lf 113261912113206) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928551661581) (lf 1099009165123027054) (lf 59928551661581) (lf 59928551661581)) (node (lf 1067481769849749676) (lf 10738073656) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 46731190542357) (lf 13423370312) (lf 46731190542357) (lf 46731190542357)) (node (lf 1369121227842846736) (lf 950352989259120652) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 9003002018649834406084) (lf 855758701360300040) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147449) (lf 801731996895559718) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 872488965) (lf 3440925) (lf 1071960072789819452) (lf 872488965)) (node (lf 88521357582479) (lf 954849988058529820) (lf 88521357582479) (lf 88521357582479)) (node (lf 66524279119913) (lf 1004393987374891044) (lf 66524279119913) (lf 66524279119913)) (node (lf 761933) (lf 666610815545278478) (lf 761933) (lf 761933))) (node (node (lf 7379454317793767399558) (lf 3424585) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8486322024707295297670) (lf 7822320299542938452008) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111478853765) (lf 14160625712) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 7010609506107596963860) (lf 15369543845) (lf 15369543845))) (node (node (lf 113810124955783) (lf 107212584484888) (lf 113810124955783) (lf 113810124955783)) (node (lf 1062952877763674276) (lf 116562057658446) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062970472097464460) (lf 666607514862911496) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140203773452463) (lf 747687701855387684) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 954846693886673028) (lf 927853686511222860) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8929043885775664726162) (lf 122606285078542) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2023641) (lf 9002650696090946486284) (lf 2023641) (lf 2023641)) (node (lf 8255283261) (lf 9003083055948826001446) (lf 8255283261) (lf 8255283261)))) (node (node (node (lf 13221601413) (lf 3211559) (lf 13221601413) (lf 13221601413)) (node (lf 1008894837821472912) (lf 918833285130780700) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12819194011) (lf 1062965521542905892) (lf 12819194011) (lf 12819194011)) (node (lf 1843297) (lf 78069084061710) (lf 1843297) (lf 1843297))) (node (node (lf 1155085) (lf 3473749) (lf 1155085) (lf 1155085)) (node (lf 11342749833) (lf 7527082324569524437036) (lf 11342749833) (lf 11342749833)) (node (lf 13893165191) (lf 1099000916571226162) (lf 13893165191) (lf 13893165191)) (node (lf 2040037) (lf 90170691354660) (lf 2040037) (lf 2040037))) (node (node (lf 26939175837705) (lf 109964249595932) (lf 26939175837705) (lf 26939175837705)) (node (lf 34637770743847) (lf 116009215262728) (lf 34637770743847) (lf 34637770743847)) (node (lf 999912930287337614) (lf 1098966279136378888) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8121131061) (lf 882795691481890852) (lf 8121131061) (lf 8121131061))) (node (node (lf 12282224791) (lf 6420241635954756255760) (lf 12282224791) (lf 12282224791)) (node (lf 64325255864357) (lf 122605076611086) (lf 64325255864357) (lf 64325255864357)) (node (lf 5973385241) (lf 1098966279404814348) (lf 5973385241) (lf 5973385241)) (node (lf 1148553160883421374) (lf 8707709972986590625834) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 13356032135) (lf 3309873) (lf 13356032135) (lf 13356032135)) (node (lf 88255274414894044026257412) (lf 7600815249972386922526) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12685058221) (lf 950367284655325222) (lf 12685058221) (lf 12685058221)) (node (lf 106994141370981130044981282) (lf 87970862727188) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112709673787525) (lf 3539297) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055131685) (lf 113261375242286) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 1071979319478042684) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 93469226434602) (lf 15906726059) (lf 15906726059))) (node (node (lf 79724123619464) (lf 13087604776) (lf 79724123619464) (lf 79724123619464)) (node (lf 131404458746023) (lf 116007604191240) (lf 131404458746023) (lf 131404458746023)) (node (lf 696403) (lf 846751500763267080) (lf 696403) (lf 696403)) (node (lf 1103514964915290292) (lf 8707709969688055742500) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 119307817394325) (lf 9150539902853831098384) (lf 119307817394325) (lf 119307817394325)) (node (lf 134702322458773) (lf 950363984912433172) (lf 134702322458773) (lf 134702322458773)) (node (lf 761931) (lf 6936741460621285212172) (lf 761931) (lf 761931)) (node (lf 3326211) (lf 882808885621522480) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1597573) (lf 3178773) (lf 1062952873400696888) (lf 1597573)) (node (lf 10478164980977407000588) (lf 112160387203096) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1107989974220161190) (lf 116011094507580) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056395) (lf 7231970430594467725324) (lf 2056395) (lf 2056395))) (node (node (lf 92918464454789) (lf 3162431) (lf 92918464454789) (lf 92918464454789)) (node (lf 96218610196615) (lf 7527091329569755938856) (lf 96218610196615) (lf 96218610196615)) (node (lf 565315) (lf 1098994318964588586) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 846758097833033748) (lf 7852564549) (lf 7852564549))) (node (node (lf 96216999387275) (lf 3416479) (lf 96216999387275) (lf 96216999387275)) (node (lf 90673421238059478307651596) (lf 139650191573046) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114947084) (lf 630578717843881992) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826438094895) (lf 103364831084604) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 83417800140907063963435012) (lf 13826023502) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11289920813158069854242) (lf 950362884863918092) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 9003002017000365523092) (lf 1098953083654373384) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130805) (lf 882796790993584166) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 1409392645) (lf 3408159) (lf 1409392645) (lf 1409392645)) (node (lf 8191210140627843104918) (lf 11274616860) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11511308765289750364200) (lf 122606552743972) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 15101305037) (lf 87970460139534) (lf 15101305037) (lf 15101305037))) (node (node (lf 2885787659) (lf 3391821) (lf 2885787659) (lf 2885787659)) (node (lf 22542605918217) (lf 8265060171711282511912) (lf 22542605918217) (lf 22542605918217)) (node (lf 125908377182341) (lf 130856044576816) (lf 125908377182341) (lf 125908377182341)) (node (lf 2023655) (lf 8781496937186935144468) (lf 2023655) (lf 2023655))) (node (node (lf 7600770206283894702214) (lf 10939990040) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1062952877763625100) (lf 123159530176596) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535523139655) (lf 7010429355525432049672) (lf 44535523139655) (lf 44535523139655)) (node (lf 1949932) (lf 765702099828031524) (lf 1949932) (lf 1949932))) (node (node (lf 954862087250813060) (lf 7822104113566684741648) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 31339638579221) (lf 1004393985898496014) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728663) (lf 6567707499954620760076) (lf 1728663) (lf 1728663)) (node (lf 7852630077) (lf 93463857463338) (lf 7852630077) (lf 7852630077)))) (node (node (node (lf 7231862348606289805445) (lf 3457321) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 352291) (lf 954863182198259740) (lf 352291) (lf 352291)) (node (lf 855787295240175770) (lf 1098994318561935396) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1013431976714764448) (lf 9002812826777043746830) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 42333143965709) (lf 3424599) (lf 42333143965709) (lf 42333143965709)) (node (lf 10994736874783114616866) (lf 113261241024556) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 40136939708425) (lf 129756532932664) (lf 40136939708425) (lf 40136939708425)) (node (lf 2040009) (lf 1098968479770247204) (lf 2040009) (lf 2040009))) (node (node (lf 10035244958226898321416) (lf 123158389325852) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 61026049810447) (lf 950350789967396872) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535523156041) (lf 738665109437841416) (lf 44535523156041) (lf 44535523156041)) (node (lf 112434528969722038816768052) (lf 801730897383931940) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 31337759301641) (lf 95667175669776) (lf 31337759301641) (lf 31337759301641)) (node (lf 64325524299797) (lf 1098994317085540366) (lf 64325524299797) (lf 64325524299797)) (node (lf 5973286937) (lf 738667308461096972) (lf 5973286937) (lf 5973286937)) (node (lf 8523817057) (lf 882798990822244394) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 40134925950983) (lf 3227955) (lf 40134925950983) (lf 40134925950983)) (node (lf 99517145063557) (lf 95668115193886) (lf 99517145063557) (lf 99517145063557)) (node (lf 69823216672815) (lf 1071972720931880998) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876163) (lf 87970862989332) (lf 1876163) (lf 1876163))) (node (node (lf 918813498284261508) (lf 3178861) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 33538124898341) (lf 139649654702126) (lf 33538124898341) (lf 33538124898341)) (node (lf 13758980235) (lf 1062965523690389572) (lf 13758980235) (lf 13758980235)) (node (lf 15772246187) (lf 10737877040) (lf 15772246187) (lf 15772246187))) (node (node (lf 1204243) (lf 13087637548) (lf 1204243) (lf 1204243)) (node (lf 1071961176664260774) (lf 1062972116733624328) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1990867) (lf 801715504221143048) (lf 1990867) (lf 1990867)) (node (lf 8523800631) (lf 882795692287361060) (lf 8523800631) (lf 8523800631))) (node (node (lf 972865490711134356) (lf 1116976278524887064) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1098977826827436180) (lf 1062965520469164052) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 680011) (lf 9002776796880513089548) (lf 680011) (lf 680011)) (node (lf 3211529) (lf 1098981670956531760) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597575) (lf 3375385) (lf 1062957271447273528) (lf 1597575)) (node (lf 10478164998020038557708) (lf 136349643374616) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 9076653868811560468630) (lf 14161281104) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 9002857861673805905932) (lf 1810525) (lf 1810525))) (node (node (lf 92919001391241) (lf 3178821) (lf 92919001391241) (lf 92919001391241)) (node (lf 100617059360903) (lf 109962437656616) (lf 100617059360903) (lf 100617059360903)) (node (lf 1613893) (lf 14965735472) (lf 1613893) (lf 1613893)) (node (lf 2007269) (lf 7231925398996240449556) (lf 2007269) (lf 2007269))) (node (node (lf 113809185431687) (lf 3408255) (lf 113809185431687) (lf 113809185431687)) (node (lf 103915460059277) (lf 123158724870216) (lf 103915460059277) (lf 103915460059277)) (node (lf 130305886871693) (lf 630578719991365640) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943791) (lf 104464342712382) (lf 16040943791) (lf 16040943791))) (node (node (lf 99516071190675) (lf 15033983072) (lf 99516071190675) (lf 99516071190675)) (node (lf 100617462112403) (lf 116007872626700) (lf 100617462112403) (lf 100617462112403)) (node (lf 680007) (lf 6272532573176966791180) (lf 680007) (lf 680007)) (node (lf 17114816755) (lf 1098969576328593446) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 4630683653) (lf 3522847) (lf 4630683653) (lf 4630683653)) (node (lf 88521357598865) (lf 1144006672784883740) (lf 88521357598865) (lf 88521357598865)) (node (lf 12819341483) (lf 122606552809508) (lf 12819341483) (lf 12819341483)) (node (lf 794719) (lf 1071944681774759950) (lf 794719) (lf 794719))) (node (node (lf 11476770955) (lf 3408207) (lf 11476770955) (lf 11476770955)) (node (lf 31339370061861) (lf 8265096200508301541416) (lf 31339370061861) (lf 31339370061861)) (node (lf 8412670170696942895236) (lf 116010422566962) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911047) (lf 882786896194338836) (lf 16040911047) (lf 16040911047))) (node (node (lf 7600842271574514024582) (lf 89620801110044) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 26941189349391) (lf 139653010145376) (lf 26941189349391) (lf 26941189349391)) (node (lf 100948774286038799349235726) (lf 738678308946083848) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846332147) (lf 7010528450110397169700) (lf 16846332147) (lf 16846332147))) (node (node (lf 3691241495) (lf 86871082516496) (lf 3691241495) (lf 3691241495)) (node (lf 64325524299827) (lf 950357387439915022) (lf 64325524299827) (lf 64325524299827)) (node (lf 2023623) (lf 747685508469276684) (lf 2023623) (lf 2023623)) (node (lf 8523800687) (lf 9002812842170206535722) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 2617368583) (lf 3260715) (lf 2617368583) (lf 2617368583)) (node (lf 1400995) (lf 13825064988) (lf 1400995) (lf 1400995)) (node (lf 1126003272882405530) (lf 116009617195046) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 843877) (lf 8707709957593427836942) (lf 843877) (lf 843877))) (node (node (lf 81000833945388945089052676) (lf 3440987) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 96218878664843) (lf 139649520484396) (lf 96218878664843) (lf 96218878664843)) (node (lf 99135164195684672269221896) (lf 950363987596787772) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1117019166727536808) (lf 91270202982438) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 10035389090457605750792) (lf 819744752982736926) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 91277957943850287122137102) (lf 122604673695752) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535523123217) (lf 747672308155727880) (lf 44535523123217) (lf 44535523123217)) (node (lf 136905641205973) (lf 9002812838871671652388) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10330573028832560988180) (lf 109960827043856) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 103915996995733) (lf 950350790772703252) (lf 103915996995733) (lf 103915996995733)) (node (lf 16711885013) (lf 8707601870102859120652) (lf 16711885013) (lf 16711885013)) (node (lf 3187075) (lf 882803388063301680) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40134926082057) (lf 3359031) (lf 40134926082057) (lf 40134926082057)) (node (lf 6641602578041397330052) (lf 112160789856286) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1432213954964668446) (lf 122606955397162) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 1892547) (lf 738671706507608084) (lf 1892547) (lf 1892547))) (node (node (lf 918828891648401540) (lf 3342701) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 59927477723179) (lf 112162266251316) (lf 59927477723179) (lf 59927477723179)) (node (lf 8634004080183119200394) (lf 129756532932688) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429720636300764741676) (lf 129753110380592) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10403094675) (lf 12080930868) (lf 10403094675) (lf 10403094675)) (node (lf 26941189365801) (lf 639588118470705164) (lf 26941189365801) (lf 26941189365801)) (node (lf 102762974726248130400632900) (lf 846751500763332616) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130743) (lf 765703199339659302) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 7822176175558769311768) (lf 1269787) (lf 1269787)) (node (lf 34638441930803) (lf 116009483894820) (lf 34638441930803) (lf 34638441930803)) (node (lf 104576584825608356753915930) (lf 882782497342357516) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3178765) (lf 129749620490288) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 90119) (lf 3293455) (lf 97861904039986) (lf 90119)) (node (lf 1302683) (lf 7822194189957278826520) (lf 1302683) (lf 1302683)) (node (lf 93696104730989123407757334) (lf 122606956314666) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810587) (lf 801717703244398604) (lf 1810587) (lf 1810587))) (node (node (lf 79791760605869320014209030) (lf 3211577) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1368103) (lf 139648580960286) (lf 1368103) (lf 1368103)) (node (lf 17114325167) (lf 950363986388828202) (lf 17114325167) (lf 17114325167)) (node (lf 1990819) (lf 747678905762365460) (lf 1990819) (lf 1990819))) (node (node (lf 43431850270727) (lf 3277173) (lf 43431850270727) (lf 43431850270727)) (node (lf 33538393350157) (lf 139650057355316) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535388872717) (lf 1071986467847127148) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 1098976176351641650) (lf 15906676909) (lf 15906676909))) (node (node (lf 46731190509587) (lf 1144021519950659638) (lf 46731190509587) (lf 46731190509587)) (node (lf 1369121227842879528) (lf 950349690724188172) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 134704738771093) (lf 8707709954294892953608) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577781943) (lf 846767993437683750) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1597587) (lf 3522841) (lf 8707746011679214305340) (lf 1597587)) (node (lf 10551960982613777367054) (lf 10603446300) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 66524279136297) (lf 130856850292846) (lf 66524279136297) (lf 66524279136297)) (node (lf 6241820749) (lf 1098955282677628940) (lf 6241820749) (lf 6241820749))) (node (node (lf 7379382255801213173892) (lf 3342661) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8486322024707362447522) (lf 136350717116456) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 117111747322053) (lf 116011630624816) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676901) (lf 882786895388934164) (lf 15906676901) (lf 15906676901))) (node (node (lf 113810124955787) (lf 10939924496) (lf 113810124955787) (lf 113810124955787)) (node (lf 130303739076749) (lf 123158993305676) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097464516) (lf 720657313366704136) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17114718383) (lf 134151156957264) (lf 17114718383) (lf 17114718383))) (node (node (lf 117110136316053) (lf 918844288233209928) (lf 117110136316053) (lf 117110136316053)) (node (lf 16308953267) (lf 1098994316951322636) (lf 16308953267) (lf 16308953267)) (node (lf 1777875) (lf 7010402336126691033100) (lf 1777875) (lf 1777875)) (node (lf 1007733) (lf 8707718977986822127654) (lf 1007733) (lf 1007733)))) (node (node (node (lf 13221568645) (lf 3309861) (lf 13221568645) (lf 13221568645)) (node (lf 1008894837821472912) (lf 927837185984806940) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12684976283) (lf 950367284521107492) (lf 12684976283) (lf 12684976283)) (node (lf 1827023) (lf 765690005200125966) (lf 1827023) (lf 1827023))) (node (node (lf 11476885643) (lf 3375445) (lf 11476885643) (lf 11476885643)) (node (lf 92919941079177) (lf 6641611587432091074604) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503794375) (lf 1062965522482430002) (lf 15503794375) (lf 15503794375)) (node (lf 1892553) (lf 765702107344224292) (lf 1892553) (lf 1892553))) (node (node (lf 26939175854089) (lf 548892) (lf 26939175854089) (lf 26939175854089)) (node (lf 34637904994319) (lf 950337595827666952) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405532717199) (lf 846764700003172360) (lf 131405532717199) (lf 131405532717199)) (node (lf 2007157) (lf 801730896981262372) (lf 2007157) (lf 2007157))) (node (node (lf 10671546515) (lf 7822176171160722800656) (lf 10671546515) (lf 10671546515)) (node (lf 33538930286613) (lf 1004406080526581774) (lf 33538930286613) (lf 33538930286613)) (node (lf 6510288981) (lf 882793497290637324) (lf 6510288981) (lf 6510288981)) (node (lf 1148555360443678942) (lf 1098971775351849002) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 11208351879) (lf 3178801) (lf 11208351879) (lf 11208351879)) (node (lf 88255274414894044227608610) (lf 927851479636181020) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4094074909) (lf 950362886608748582) (lf 4094074909) (lf 4094074909)) (node (lf 942187) (lf 1098956382189256718) (lf 942187) (lf 942187))) (node (node (lf 112709673787531) (lf 3440993) (lf 112709673787531) (lf 112709673787531)) (node (lf 15772016811) (lf 100067235512366) (lf 15772016811) (lf 15772016811)) (node (lf 13490495625) (lf 1062965523153518652) (lf 13490495625) (lf 13490495625)) (node (lf 16040960235) (lf 93469226237994) (lf 16040960235) (lf 16040960235))) (node (node (lf 88520417976457) (lf 954870333990141982) (lf 88520417976457) (lf 88520417976457)) (node (lf 131404458746027) (lf 1004406080123928584) (lf 131404458746027) (lf 131404458746027)) (node (lf 53331750363153) (lf 6936741458422261956616) (lf 53331750363153) (lf 53331750363153)) (node (lf 1117027414004498612) (lf 1098968476816965668) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 84122774184073) (lf 136349106503696) (lf 84122774184073) (lf 84122774184073)) (node (lf 103915996881045) (lf 950357387842568212) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711885001) (lf 9002758782482003574796) (lf 16711885001) (lf 16711885001)) (node (lf 3285391) (lf 107756703383600) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3457297) (lf 9003074055346641010738) (lf 1138821)) (node (lf 33537051025429) (lf 100065759117336) (lf 33537051025429) (lf 33537051025429)) (node (lf 105015642742935) (lf 122607493185586) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728715) (lf 76971183112204) (lf 1728715) (lf 1728715))) (node (node (lf 110510650499207) (lf 3195197) (lf 110510650499207) (lf 110510650499207)) (node (lf 88859811084653856798556166) (lf 98967321215016) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200551833759) (lf 1062965521945559082) (lf 140200551833759) (lf 140200551833759)) (node (lf 7852630117) (lf 6936741465019331723284) (lf 7852630117) (lf 7852630117))) (node (node (lf 43433863667727) (lf 3449251) (lf 43433863667727) (lf 43433863667727)) (node (lf 59927477723173) (lf 116560447045686) (lf 59927477723173) (lf 59927477723173)) (node (lf 100344827939109294114947140) (lf 5239505895649074839560) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 129753110380600) (lf 1957999) (lf 1957999))) (node (node (lf 46730922074117) (lf 13691543628) (lf 46730922074117) (lf 46730922074117)) (node (lf 1369121227708629008) (lf 116007872364556) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 8117540287063797563540) (lf 882780299124572168) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8121131065) (lf 801731998506172454) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 1409359877) (lf 3473693) (lf 1098981670956695612) (lf 1409359877)) (node (lf 105014166282383) (lf 1116979577059786780) (lf 105014166282383) (lf 105014166282383)) (node (lf 66524279119897) (lf 950352990869733412) (lf 66524279119897) (lf 66524279119897)) (node (lf 6241755165) (lf 738678309348737038) (lf 6241755165) (lf 6241755165))) (node (node (lf 7379454317793767399556) (lf 3457353) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1384489) (lf 8265042157312772997160) (lf 1384489) (lf 1384489)) (node (lf 125908377247941) (lf 14965932080) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 7231970434992514236436) (lf 1892455) (lf 1892455))) (node (node (lf 113811198697607) (lf 878288798956634136) (lf 113811198697607) (lf 113811198697607)) (node (lf 1062944631225090188) (lf 123159127523406) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854107422429315212) (lf 6567707497755597504520) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203773255855) (lf 6936723459416915230756) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 954862087250813074) (lf 1144030866671910996) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1482805) (lf 950349690858405902) (lf 1482805) (lf 1482805)) (node (lf 1777815) (lf 6051198665889813790732) (lf 1777815) (lf 1777815)) (node (lf 958573) (lf 93462246850602) (lf 958573) (lf 958573)))) (node (node (node (lf 11074183301) (lf 3227943) (lf 11074183301) (lf 11074183301)) (node (lf 123156108083344) (lf 1116991671687872540) (lf 123156108083344) (lf 123156108083344)) (node (lf 16845889707) (lf 1062972118612672548) (lf 16845889707) (lf 16845889707)) (node (lf 12986944728738600517712) (lf 846754799298150414) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 15944059559947) (lf 3539285) (lf 15944059559947) (lf 15944059559947)) (node (lf 92919873962120) (lf 100067101294636) (lf 92919873962120) (lf 92919873962120)) (node (lf 15503777927) (lf 116011093688376) (lf 15503777927) (lf 15503777927)) (node (lf 1876169) (lf 846766900637040676) (lf 1876169) (lf 1876169))) (node (node (lf 44531361882121) (lf 113260637044764) (lf 44531361882121) (lf 44531361882121)) (node (lf 25841409253391) (lf 122606285029384) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071978770998050958) (lf 6125057697579801018376) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 66528305913909) (lf 90165322580004) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12282159239) (lf 6641602564839673528336) (lf 12282159239) (lf 12282159239)) (node (lf 64325255864341) (lf 1062972117136277518) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510288969) (lf 6272631652368769122316) (lf 6510288969) (lf 6510288969)) (node (lf 9408965512754617893054) (lf 8781496949281563050026) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 7305658333200028598407) (lf 3326257) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 99517413531813) (lf 8264898036627138740254) (lf 99517413531813) (lf 99517413531813)) (node (lf 12685050028) (lf 116009617457190) (lf 12685050028) (lf 12685050028)) (node (lf 1892581) (lf 801728704534691860) (lf 1892581) (lf 1892581))) (node (node (lf 112711552868493) (lf 3228003) (lf 112711552868493) (lf 112711552868493)) (node (lf 33538393350187) (lf 116559910174766) (lf 33538393350187) (lf 33538393350187)) (node (lf 5302231115) (lf 1098994320172548156) (lf 5302231115) (lf 5302231115)) (node (lf 16846282987) (lf 1062942981286101034) (lf 16846282987) (lf 16846282987))) (node (node (lf 87970662170764) (lf 900827139132686376) (lf 87970662170764) (lf 87970662170764)) (node (lf 131403384938639) (lf 74773166686216) (lf 131403384938639) (lf 131403384938639)) (node (lf 679955) (lf 74772159791112) (lf 679955) (lf 679955)) (node (lf 1117027413064843444) (lf 8781496945983028166692) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 119307817394313) (lf 711652306021744664) (lf 119307817394313) (lf 119307817394313)) (node (lf 846776247694688404) (lf 950367283447365652) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1007709) (lf 7010528436916257636364) (lf 1007709) (lf 1007709)) (node (lf 3350935) (lf 103359462211632) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3227925) (lf 1098981670956531768) (lf 1138823)) (node (lf 10478164998020038606868) (lf 113259898847256) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1107989974220161174) (lf 122608164274236) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1663131) (lf 846753701128798220) (lf 1663131) (lf 1663131))) (node (node (lf 110510650499205) (lf 3211583) (lf 110510650499205) (lf 110510650499205)) (node (lf 127005338443943) (lf 7822239234749645635624) (lf 127005338443943) (lf 127005338443943)) (node (lf 1614019) (lf 1099000916034355242) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 882786895388868628) (lf 7852564517) (lf 7852564517))) (node (node (lf 113809185431691) (lf 3441021) (lf 113809185431691) (lf 113809185431691)) (node (lf 103915460059301) (lf 112163608428616) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344827939109294114897932) (lf 630578718380752904) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13503584176538450182190) (lf 1062952876890751036) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 83418980840614172431630340) (lf 14228414548) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 92487031301390908245950482) (lf 1004406080392364044) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 729159) (lf 9003074032256896827400) (lf 729159) (lf 729159)) (node (lf 16712114393) (lf 91264834273318) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 2483134469) (lf 3440927) (lf 2483134469) (lf 2483134469)) (node (lf 8191210140627843104910) (lf 918826688060915740) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 94300641405253634983526424) (lf 950357388916310052) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14832804045) (lf 846764700405825550) (lf 14832804045) (lf 14832804045))) (node (node (lf 2885804043) (lf 3440973) (lf 2885804043) (lf 2885804043)) (node (lf 31339370061863) (lf 9371864816135868874792) (lf 31339370061863) (lf 31339370061863)) (node (lf 8412670172896167502018) (lf 130856849883184) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892551) (lf 9002857866071852417044) (lf 1892551) (lf 1892551))) (node (node (lf 7600842263877932630150) (lf 13087473688) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1433647) (lf 136353669906516) (lf 1433647) (lf 1433647)) (node (lf 44535523106831) (lf 7231790284410349322248) (lf 44535523106831) (lf 44535523106831)) (node (lf 1990771) (lf 6567806592340562624548) (lf 1990771) (lf 1990771))) (node (node (lf 1237015) (lf 783705503086903312) (lf 1237015) (lf 1237015)) (node (lf 64325255864371) (lf 950352989393338382) (lf 64325255864371) (lf 64325255864371)) (node (lf 1827015) (lf 6936642381429482881036) (lf 1827015) (lf 1827015)) (node (lf 14020074998952721350716) (lf 1062942977795948586) (lf 14020074998952721350716) (lf 14020074998952721350716)))) (node (node (node (lf 1105927) (lf 3162411) (lf 1105927) (lf 1105927)) (node (lf 417827) (lf 1116992771199516700) (lf 417827) (lf 417827)) (node (lf 1126004373065187498) (lf 1099000915631702052) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1013431976714764448) (lf 846754799298215950) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 42334217707533) (lf 3539287) (lf 42334217707533) (lf 42334217707533)) (node (lf 90068884478223274941366282) (lf 116559775957036) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120453641) (lf 129757338239032) (lf 44535120453641) (lf 44535120453641)) (node (lf 2039977) (lf 765703206855852070) (lf 2039977) (lf 2039977))) (node (node (lf 10035389073414974177288) (lf 139651063988252) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 61027123585063) (lf 1004393985495842824) (lf 61027123585063) (lf 61027123585063)) (node (lf 53331750412365) (lf 6936714436824497684488) (lf 53331750412365) (lf 53331750412365)) (node (lf 136905641320661) (lf 6936777502612443775012) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 31337759285257) (lf 98965710602256) (lf 31337759285257) (lf 31337759285257)) (node (lf 64324987297813) (lf 116009215361044) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120901657) (lf 6936714439023520940044) (lf 8120901657) (lf 8120901657)) (node (lf 991329) (lf 9003083058147849257002) (lf 991329) (lf 991329)))) (node (node (node (lf 22541666230281) (lf 3277107) (lf 22541666230281) (lf 22541666230281)) (node (lf 125906229469349) (lf 98966650126366) (lf 125906229469349) (lf 125906229469349)) (node (lf 69823216672799) (lf 1071979318001647654) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876131) (lf 1098966279941685268) (lf 1876131) (lf 1876131))) (node (node (lf 7527046280383705464964) (lf 3195245) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 8265069182209072152622) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772278987) (lf 1062972120760156228) (lf 15772278987) (lf 15772278987)) (node (lf 9224444023324234301610) (lf 103364830920752) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3422724115) (lf 11678277678) (lf 3422724115) (lf 3422724115)) (node (lf 1071952929991475342) (lf 1071972718918615048) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1728659) (lf 6936777487219280986120) (lf 1728659) (lf 1728659)) (node (lf 16712130803) (lf 8707745998485074772004) (lf 16712130803) (lf 16712130803))) (node (node (lf 972861642219094152) (lf 86871619387416) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9002857884217955877012) (lf 1062972117538930708) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 679963) (lf 76969572433932) (lf 679963) (lf 679963)) (node (lf 3227913) (lf 104458973855792) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204363) (lf 3408153) (lf 1098986069003108408) (lf 1204363)) (node (lf 1302559) (lf 139648178307096) (lf 1302559) (lf 1302559)) (node (lf 31339772813353) (lf 14966587472) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510321749) (lf 855760900383555596) (lf 6510321749) (lf 6510321749))) (node (node (lf 110511187435657) (lf 3195205) (lf 110511187435657) (lf 110511187435657)) (node (lf 127005875364007) (lf 112161460944936) (lf 127005875364007) (lf 127005875364007)) (node (lf 46734412161093) (lf 103359663538224) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876165) (lf 801722102901522452) (lf 1876165) (lf 1876165))) (node (node (lf 96217938927759) (lf 3473791) (lf 96217938927759) (lf 96217938927759)) (node (lf 130304812884139) (lf 136352864600136) (lf 130304812884139) (lf 130304812884139)) (node (lf 130306960629957) (lf 720654014831771656) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718439) (lf 107762877595716) (lf 17114718439) (lf 17114718439))) (node (node (lf 117108257235091) (lf 16644333688) (lf 117108257235091) (lf 117108257235091)) (node (lf 133602945179827) (lf 122604942393356) (lf 133602945179827) (lf 133602945179827)) (node (lf 974919) (lf 639588116121894924) (lf 974919) (lf 974919)) (node (lf 17114816747) (lf 7231970444888118886438) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 4630814725) (lf 3178789) (lf 4630814725) (lf 4630814725)) (node (lf 123705863954585) (lf 11543085084) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819341467) (lf 950362886474530852) (lf 12819341467) (lf 12819341467)) (node (lf 778319) (lf 6936714440123032567822) (lf 778319) (lf 778319))) (node (node (lf 13624254603) (lf 3440975) (lf 13624254603) (lf 13624254603)) (node (lf 26940786647049) (lf 9371900844932887904296) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670172895966150788) (lf 950362887414054962) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911015) (lf 1071938082557263892) (lf 16040911015) (lf 16040911015))) (node (node (lf 1187857) (lf 107212987154460) (lf 1187857) (lf 1187857)) (node (lf 61026184060971) (lf 139654620758136) (lf 61026184060971) (lf 61026184060971)) (node (lf 100949364644900102929465358) (lf 747685508200841224) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662515) (lf 7231889378995314442276) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268893331) (lf 92368640737296) (lf 10268893331) (lf 10268893331)) (node (lf 29140480991253) (lf 1004400582968360974) (lf 29140480991253) (lf 29140480991253)) (node (lf 1630359) (lf 765699906978791436) (lf 1630359) (lf 1630359)) (node (lf 8523800639) (lf 846770192461004842) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 9597689991) (lf 3309867) (lf 9597689991) (lf 9597689991)) (node (lf 1466531) (lf 14227767324) (lf 1466531) (lf 1466531)) (node (lf 1126004372394033306) (lf 122606686961702) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 876645) (lf 8781496933888400261134) (lf 876645) (lf 876645))) (node (node (lf 81000834017446539126980612) (lf 3539291) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129204361732267) (lf 7822338316140471222316) (lf 129204361732267) (lf 129204361732267)) (node (lf 12101460469257547055112) (lf 1004407183125233724) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1925227) (lf 846768000148668454) (lf 1925227) (lf 1925227))) (node (node (lf 10035389090457605734408) (lf 878301993499017246) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 105015105904807) (lf 950357387037261832) (lf 105015105904807) (lf 105015105904807)) (node (lf 53331750412305) (lf 747672308692598792) (lf 53331750412305) (lf 53331750412305)) (node (lf 136905641205941) (lf 846766893926121508) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 84628054252196339615170568) (lf 112159850332176) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 134702859460787) (lf 950352989795991572) (lf 134702859460787) (lf 134702859460787)) (node (lf 14564368537) (lf 9002749775282748817420) (lf 14564368537) (lf 14564368537)) (node (lf 3219847) (lf 97861903990832) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79790579942186610048679940) (lf 3424567) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412526040113757855906) (lf 113260301500446) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819292335) (lf 950357389318963242) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 6936714443421567451156) (lf 1990891) (lf 1990891))) (node (node (lf 1171471) (lf 3285391) (lf 1171471) (lf 1171471)) (node (lf 59926403964941) (lf 113261777895476) (lf 59926403964941) (lf 59926403964941)) (node (lf 1679437) (lf 130856044576848) (lf 1679437) (lf 1679437)) (node (lf 15906726093) (lf 134151156957232) (lf 15906726093) (lf 15906726093))) (node (node (lf 12013707411) (lf 13087703092) (lf 12013707411) (lf 12013707411)) (node (lf 26941189365777) (lf 1004380791624548364) (lf 26941189365777) (lf 26941189365777)) (node (lf 102762089264516544363790356) (lf 74772159856648) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114783987) (lf 765703199876530214) (lf 17114783987) (lf 17114783987))) (node (node (lf 2080612379) (lf 6641602569237720039448) (lf 2080612379) (lf 2080612379)) (node (lf 31339772796967) (lf 122606553661476) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827037) (lf 76971183046668) (lf 1827037) (lf 1827037)) (node (lf 3195149) (lf 130849266335792) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 155655) (lf 3375377) (lf 1098976173398360114) (lf 155655)) (node (lf 1269907) (lf 95667712540696) (lf 1269907) (lf 1269907)) (node (lf 93696104730988573316399126) (lf 14161281072) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827019) (lf 9002812825677532119052) (lf 1827019) (lf 1827019))) (node (node (lf 79791760605869320014209028) (lf 3227961) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 30239724216359) (lf 94569274638376) (lf 30239724216359) (lf 30239724216359)) (node (lf 17114325151) (lf 950367284923760682) (lf 17114325151) (lf 17114325151)) (node (lf 1597603) (lf 6936723450620822208532) (lf 1597603) (lf 1597603))) (node (node (lf 25840603766799) (lf 3252619) (lf 25840603766799) (lf 25840603766799)) (node (lf 59927477755949) (lf 109963377180726) (lf 59927477755949) (lf 59927477755949)) (node (lf 59929625501773) (lf 1099008065611399276) (lf 59929625501773) (lf 59929625501773)) (node (lf 15906480301) (lf 103364830920760) (lf 15906480301) (lf 15906480301))) (node (node (lf 15944596496389) (lf 13422362659) (lf 15944596496389) (lf 15944596496389)) (node (lf 11215841098488869093392) (lf 1004392886252634124) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 134705007206549) (lf 8781496930589865377800) (lf 134705007206549) (lf 134705007206549)) (node (lf 9372063017957968363702) (lf 91264834207782) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 7158066364012550996100) (lf 3375389) (lf 9002893916859104002108) (lf 7158066364012550996100)) (node (lf 86441664369572064459407374) (lf 900806791724777500) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 66524279136281) (lf 134155385176180) (lf 66524279136281) (lf 66524279136281)) (node (lf 761941) (lf 720657313769357326) (lf 761941) (lf 761941))) (node (node (lf 7379454313395251101828) (lf 3375433) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8486285992611741450374) (lf 139649252048936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125907840344261) (lf 122608700391472) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547845) (lf 81369229623316) (lf 16443547845) (lf 16443547845))) (node (node (lf 113811198697611) (lf 13087408144) (lf 113811198697611) (lf 113811198697611)) (node (lf 130304812884109) (lf 136353133035596) (lf 130304812884109) (lf 130304812884109)) (node (lf 990904631520952460) (lf 6051198663690790535176) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040714415) (lf 1099008062188847212) (lf 16040714415) (lf 16040714415))) (node (node (lf 117110136283269) (lf 927851487487967304) (lf 117110136283269) (lf 117110136283269)) (node (lf 133602945163411) (lf 1099000914021089292) (lf 133602945163411) (lf 133602945163411)) (node (lf 1827033) (lf 639588118269378572) (lf 1827033) (lf 1827033)) (node (lf 1007677) (lf 9002866883166711824422) (lf 1007677) (lf 1007677)))) (node (node (node (lf 10000375941) (lf 3326245) (lf 10000375941) (lf 10000375941)) (node (lf 123156108132504) (lf 954858784151683100) (lf 123156108132504) (lf 123156108132504)) (node (lf 16845873323) (lf 116009483239460) (lf 16845873323) (lf 16845873323)) (node (lf 2089183) (lf 6936741461720796839950) (lf 2089183) (lf 2089183))) (node (node (lf 13624500363) (lf 3391829) (lf 13624500363) (lf 13624500363)) (node (lf 11342766245) (lf 95669054717996) (lf 11342766245) (lf 11342766245)) (node (lf 13490512007) (lf 1071972721737187378) (lf 13490512007) (lf 13490512007)) (node (lf 1892521) (lf 90170691289124) (lf 1892521) (lf 1892521))) (node (node (lf 44531361898505) (lf 1597468) (lf 44531361898505) (lf 44531361898505)) (node (lf 61027123601455) (lf 1004380791356112904) (lf 61027123601455) (lf 61027123601455)) (node (lf 131405532684431) (lf 87970057682952) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852679253) (lf 90163711967268) (lf 7852679253) (lf 7852679253))) (node (node (lf 12282159251) (lf 8264898028930557345808) (lf 12282159251) (lf 12282159251)) (node (lf 64325524332597) (lf 1004407180038225934) (lf 64325524332597) (lf 64325524332597)) (node (lf 5973385289) (lf 87970326118412) (lf 5973385289) (lf 5973385289)) (node (lf 1148555360443547838) (lf 7231970447087142141994) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 13355835527) (lf 3211569) (lf 13355835527) (lf 13355835527)) (node (lf 88255274378863047984037892) (lf 1117009263874179100) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4094009373) (lf 1004406082137194534) (lf 4094009373) (lf 4094009373)) (node (lf 876611) (lf 738678309751390228) (lf 876611) (lf 876611))) (node (node (lf 112711552835723) (lf 3473761) (lf 112711552835723) (lf 112711552835723)) (node (lf 8633859947400709554314) (lf 109962840309806) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14564270217) (lf 1062972120223285308) (lf 14564270217) (lf 14564270217)) (node (lf 16846266603) (lf 846770199171924010) (lf 16846266603) (lf 16846266603))) (node (node (lf 720655664502898824) (lf 1144021518340046878) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 131403384971407) (lf 950363984107126792) (lf 131403384971407) (lf 131403384971407)) (node (lf 12396644407632502259728) (lf 765686708812726280) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1117027414004367540) (lf 7231970443788607258660) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 88520954929289) (lf 139647641436176) (lf 88520954929289) (lf 88520954929289)) (node (lf 134702859460773) (lf 116008409301012) (lf 134702859460773) (lf 134702859460773)) (node (lf 14564270233) (lf 765688905688498188) (lf 14564270233) (lf 14564270233)) (node (lf 3293443) (lf 5369167920) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3522833) (lf 882808885621522488) (lf 1204357)) (node (lf 33537050976269) (lf 7822239225953552613400) (lf 33537050976269) (lf 33537050976269)) (node (lf 135802505322663) (lf 14161281080) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056403) (lf 1062926485121597452) (lf 2056403) (lf 2056403))) (node (node (lf 110511187370119) (lf 3244349) (lf 110511187370119) (lf 110511187370119)) (node (lf 88859811120682653817520134) (lf 7822230227550390878248) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200551768223) (lf 1071972721200316458) (lf 140200551768223) (lf 140200551768223)) (node (lf 7315693637) (lf 801722100888240148) (lf 7315693637) (lf 7315693637))) (node (node (lf 81605370723237347941498886) (lf 3187075) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 59926403915789) (lf 123157516910646) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344237589254090412032012) (lf 720652915320127496) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826438324303) (lf 134151156957240) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 46732801155093) (lf 13691805772) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466419) (lf 122604942131212) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 1062924286098538504) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8120901689) (lf 846767993437749286) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 2483101701) (lf 3522845) (lf 8781713131959281877052) (lf 2483101701)) (node (lf 105014031999119) (lf 783718697226534940) (lf 105014031999119) (lf 105014031999119)) (node (lf 66524279021593) (lf 1004396186398179364) (lf 66524279021593) (lf 66524279021593)) (node (lf 761885) (lf 747685508603494414) (lf 761885) (lf 761885))) (node (node (lf 1138699) (lf 3539273) (lf 1138699) (lf 1138699)) (node (lf 26940786663461) (lf 7600977385056530694184) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111747289221) (lf 129756532932656) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927719) (lf 846758099175309332) (lf 7449927719) (lf 7449927719))) (node (node (lf 113811198828687) (lf 878300893584719896) (lf 113811198828687) (lf 113811198828687)) (node (lf 1062952877763674252) (lf 136353267253326) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062970472097415308) (lf 666607515399782408) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9372022478413690945710) (lf 7231871364596804927524) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7822230218758660702340) (lf 6198790635077291409424) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 33538930286643) (lf 1004392886386851854) (lf 33538930286643) (lf 33538930286643)) (node (lf 1728711) (lf 6272559594774731063308) (lf 1728711) (lf 1728711)) (node (lf 958525) (lf 846770192460939306) (lf 958525) (lf 958525)))) (node (node (node (lf 13221666949) (lf 3309863) (lf 13221666949) (lf 13221666949)) (node (lf 303139) (lf 1144013269854748700) (lf 303139) (lf 303139)) (node (lf 12013887643) (lf 1071972720797663268) (lf 12013887643) (lf 12013887643)) (node (lf 123709890961569) (lf 78070694674446) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 15944059559941) (lf 3359063) (lf 15944059559941) (lf 15944059559941)) (node (lf 1400875) (lf 109962706092076) (lf 1400875) (lf 1400875)) (node (lf 8486430125394151096454) (lf 122608163455032) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876137) (lf 90170691551268) (lf 1876137) (lf 1876137))) (node (node (lf 44533509398541) (lf 116559171977244) (lf 44533509398541) (lf 44533509398541)) (node (lf 61026049810471) (lf 950349690455752712) (lf 61026049810471) (lf 61026049810471)) (node (lf 1071978770998018190) (lf 6272631650169745866760) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7852564565) (lf 1062939679261065252) (lf 7852564565) (lf 7852564565))) (node (node (lf 6715326495144419672198) (lf 94567664025616) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 33538661720085) (lf 1071972719321268238) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510288921) (lf 738667307924226060) (lf 6510288921) (lf 6510288921)) (node (lf 1040505) (lf 9002857878166480322602) (lf 1040505) (lf 1040505)))) (node (node (node (lf 1122313) (lf 3162419) (lf 1122313) (lf 1122313)) (node (lf 95119098552453) (lf 9371702681051725103134) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564735) (lf 1062965521677123622) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 87970862792724) (lf 1925349) (lf 1925349))) (node (node (lf 112711552835717) (lf 3309923) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055131661) (lf 123156980039726) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893214411) (lf 1099000917242314812) (lf 13893214411) (lf 13893214411)) (node (lf 16040943819) (lf 1098971778305130538) (lf 16040943819) (lf 16040943819))) (node (node (lf 87970662170760) (lf 1144021519011135528) (lf 87970662170760) (lf 87970662170760)) (node (lf 131404458745999) (lf 122604673957896) (lf 131404458745999) (lf 131404458745999)) (node (lf 1745107) (lf 1062924286098276360) (lf 1745107) (lf 1745107)) (node (lf 2023543) (lf 9002857874867945439268) (lf 2023543) (lf 2023543))) (node (node (lf 720660063086346376) (lf 10200776728) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1098981675319574692) (lf 116008409497620) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 761883) (lf 7231889365801174908940) (lf 761883) (lf 761883)) (node (lf 3547567) (lf 1062952873400696880) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3277077) (lf 882809985133166648) (lf 1204359)) (node (lf 10478164998020038606860) (lf 116558433779736) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1107986125593821334) (lf 122608298491966) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056347) (lf 8707709956493916209164) (lf 2056347) (lf 2056347))) (node (node (lf 92919001325701) (lf 3350935) (lf 92919001325701) (lf 92919001325701)) (node (lf 100616656707719) (lf 8264961092519480180776) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630403) (lf 116010422517808) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 801722101290909716) (lf 6778560549) (lf 6778560549))) (node (node (lf 87420906365063) (lf 3359103) (lf 87420906365063) (lf 87420906365063)) (node (lf 95119232770189) (lf 113263120072776) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871749) (lf 6936606350433440595976) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114718443) (lf 1071960076145508412) (lf 17114718443) (lf 17114718443))) (node (node (lf 83418980840616371454885892) (lf 14228676692) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11289920812058490978322) (lf 950367282910494732) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 974937) (lf 720654015100207116) (lf 974937) (lf 974937)) (node (lf 136905708437720) (lf 1062940778772758566) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 4630618117) (lf 3473695) (lf 4630618117) (lf 4630618117)) (node (lf 8191210140627843072142) (lf 954855485616750620) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11511308765289616048152) (lf 1004400584444756004) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123160135106764) (lf 87970460336142) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 9597722763) (lf 3457357) (lf 9597722763) (lf 9597722763)) (node (lf 26940786663433) (lf 8265069178910537269288) (lf 26940786663433) (lf 26940786663433)) (node (lf 7822338331541218279556) (lf 134154579509296) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892519) (lf 855765298430066708) (lf 1892519) (lf 1892519))) (node (node (lf 7600842271574581174410) (lf 954870333587488792) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 26941189349415) (lf 139652204838996) (lf 26941189349415) (lf 26941189349415)) (node (lf 61028331806735) (lf 666607517010395144) (lf 61028331806735) (lf 61028331806735)) (node (lf 7852679219) (lf 765702100364902436) (lf 7852679219) (lf 7852679219))) (node (node (lf 2080579607) (lf 9663905808) (lf 2080579607) (lf 2080579607)) (node (lf 33538661834789) (lf 1004396184921784334) (lf 33538661834789) (lf 33538661834789)) (node (lf 2023647) (lf 666609716033650700) (lf 2023647) (lf 2023647)) (node (lf 2089087) (lf 1098971775351783466) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1006706695) (lf 3195179) (lf 1006706695) (lf 1006706695)) (node (lf 1351843) (lf 13422362652) (lf 1351843) (lf 1351843)) (node (lf 1126004373065187482) (lf 950352991003951142) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 123709958095008) (lf 7231970431693979353102) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 42334217805837) (lf 3359067) (lf 42334217805837) (lf 42334217805837)) (node (lf 10994736873683535806474) (lf 123156845821996) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 44535120437257) (lf 130856044576824) (lf 44535120437257) (lf 44535120437257)) (node (lf 1646761) (lf 91270202916902) (lf 1646761) (lf 1646761))) (node (node (lf 82209907429028706310520840) (lf 878294296917508126) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 61026049777679) (lf 950352988990685192) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523155985) (lf 738665111048454152) (lf 44535523155985) (lf 44535523155985)) (node (lf 136905641320629) (lf 801730898994544676) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10330428896601853558792) (lf 9150395787665754980368) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 93091568025198314593222676) (lf 122606285127700) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 15101272277) (lf 7010501415318493364236) (lf 15101272277) (lf 15101272277)) (node (lf 211114689232992) (lf 97860293378096) (lf 211114689232992) (lf 211114689232992)))) (node (node (node (lf 40133852274697) (lf 3309875) (lf 40133852274697) (lf 40133852274697)) (node (lf 99517413499013) (lf 100066161770526) (lf 99517413499013) (lf 99517413499013)) (node (lf 69823216607263) (lf 1098994318696153126) (lf 69823216607263) (lf 69823216607263)) (node (lf 1925351) (lf 738671705970737172) (lf 1925351) (lf 1925351))) (node (node (lf 918828891648401546) (lf 3244397) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 59926403964965) (lf 100067638165556) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893197963) (lf 1071972722945146948) (lf 13893197963) (lf 13893197963)) (node (lf 1941613) (lf 107762877497392) (lf 1941613) (lf 1941613))) (node (node (lf 82814444134824463330082835) (lf 13087653934) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1071961176664260750) (lf 1071979315988381704) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1744981) (lf 801715505831755784) (lf 1744981) (lf 1744981)) (node (lf 17114800375) (lf 1062939679261327396) (lf 17114800375) (lf 17114800375))) (node (node (lf 972865490711134344) (lf 92369177608216) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1098981675319459988) (lf 1071972719723921428) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 614427) (lf 846753699786522636) (lf 614427) (lf 614427)) (node (lf 3293449) (lf 1062957271447273520) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335435) (lf 3424537) (lf 129749620490296) (lf 1335435)) (node (lf 10551960965571011592206) (lf 7822320290746845429784) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 31339772813337) (lf 129756533358700) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321741) (lf 8707718963693170966540) (lf 6510321741) (lf 6510321741))) (node (node (lf 110512261177481) (lf 3227973) (lf 110512261177481) (lf 110512261177481)) (node (lf 127005338427527) (lf 113260972589096) (lf 127005338427527) (lf 127005338427527)) (node (lf 97926681079912863791333380) (lf 116011093688368) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876133) (lf 9002812830075578630164) (lf 1876133) (lf 1876133))) (node (node (lf 113810124972175) (lf 3506559) (lf 113810124972175) (lf 113810124972175)) (node (lf 130303739125901) (lf 139651399532616) (lf 130303739125901) (lf 130303739125901)) (node (lf 121509793800333) (lf 639585917098639368) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911055) (lf 1062957274937262148) (lf 16040911055) (lf 16040911055))) (node (node (lf 117110136283283) (lf 16644595832) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170899) (lf 1062965519932293132) (lf 12148170899) (lf 12148170899)) (node (lf 581655) (lf 6567680478356856487948) (lf 581655) (lf 581655)) (node (lf 2089211) (lf 846767994779959334) (lf 2089211) (lf 2089211)))) (node (node (node (lf 9463472261) (lf 3195173) (lf 9463472261) (lf 9463472261)) (node (lf 123705863954577) (lf 918828887084204060) (lf 123705863954577) (lf 123705863954577)) (node (lf 12685041835) (lf 1004406082002976804) (lf 12685041835) (lf 12685041835)) (node (lf 1040479) (lf 8707601871202370748430) (lf 1040479) (lf 1040479))) (node (node (lf 10403045515) (lf 3457359) (lf 10403045515) (lf 10403045515)) (node (lf 31338833158153) (lf 9150593959243499175976) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630279) (lf 950363986925699122) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 1098959680724140052) (lf 16577781927) (lf 16577781927))) (node (node (lf 9346855575561) (lf 92369915805724) (lf 9346855575561) (lf 9346855575561)) (node (lf 34637904994343) (lf 9372063005305799114848) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644900102929432590) (lf 765699906710355976) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880243) (lf 765702101975515172) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671562903) (lf 7379454313390888255504) (lf 10671562903) (lf 10671562903)) (node (lf 64324987412517) (lf 116008006647822) (lf 64324987412517) (lf 64324987412517)) (node (lf 2023575) (lf 87970325856268) (lf 2023575) (lf 2023575)) (node (lf 8523735103) (lf 882798990016839722) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 11208302727) (lf 3326251) (lf 11208302727) (lf 11208302727)) (node (lf 1351717) (lf 15033171996) (lf 1351717) (lf 1351717)) (node (lf 1548349) (lf 950357389050527782) (lf 1548349) (lf 1548349)) (node (lf 942181) (lf 9002857862773317533710) (lf 942181) (lf 942181))) (node (node (lf 81000834017453136196747268) (lf 3318163) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11611234443) (lf 9371864818334892130348) (lf 11611234443) (lf 11611234443)) (node (lf 12101460473106039095304) (lf 950367286131720252) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 7449976939) (lf 91270203179046) (lf 7449976939) (lf 7449976939))) (node (node (lf 79724190736521) (lf 10940039198) (lf 79724190736521) (lf 79724190736521)) (node (lf 96218744414351) (lf 116007603994632) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750395977) (lf 6936723444023752441864) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905641074869) (lf 855774093315080228) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10330573028832560988168) (lf 113259361976336) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 99517816152213) (lf 1004396185324437524) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272265) (lf 747674507178983436) (lf 15101272265) (lf 15101272265)) (node (lf 3227907) (lf 1098976173398310960) (lf 3227907) (lf 3227907)))) (node (node (node (lf 79791760533807327459983364) (lf 3506487) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412490009117514285188) (lf 116558836432926) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819292319) (lf 116009885696042) (lf 12819292319) (lf 12819292319)) (node (lf 1925315) (lf 7231862348601457147924) (lf 1925315) (lf 1925315))) (node (node (lf 17043571204107) (lf 3342703) (lf 17043571204107) (lf 17043571204107)) (node (lf 33538393350181) (lf 116560312827956) (lf 33538393350181) (lf 33538393350181)) (node (lf 59928820162635) (lf 130856849883216) (lf 59928820162635) (lf 59928820162635)) (node (lf 15906726061) (lf 97867272749106) (lf 15906726061) (lf 15906726061))) (node (node (lf 7748434236364146507923) (lf 954870335466537012) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26941189333009) (lf 950340894631034892) (lf 26941189333009) (lf 26941189333009)) (node (lf 102762974726248130400632852) (lf 1098953083654176776) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880247) (lf 6936741474914936373286) (lf 16577880247) (lf 16577880247))) (node (node (lf 1946378259) (lf 6715389545532692463640) (lf 1946378259) (lf 1946378259)) (node (lf 31339772796951) (lf 116009618112550) (lf 31339772796951) (lf 31339772796951)) (node (lf 1810643) (lf 1062926485121531916) (lf 1810643) (lf 1810643)) (node (lf 3244301) (lf 134148203872304) (lf 3244301) (lf 3244301)))))))
set_option maxRecDepth 524288 in
private def p39868 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcd447d9039062e346c35483190542095c525828107d60f8469b8d7d1aee083c12a846911161f6c43790c307f20ff46b086b70549292e68d8d8f0542014413b804d1b1a14a469b850b041e292a81cc6a90542095c13e827f07d60f8401480491a6e35f46bb8d1b041e09540ba84691116223c3ed87e110de2054861819308462a1a47dc6a90542095c6b38253100223ec13e827f07d60f9c0248d371b0642f468d48fb9002359c12986a9054235b412b88fb1b1e1b8481c832f0092435c140885510b20fac1f087db0fc234dc6be8d7710ca23cc43981750712430c1cb813d07f20ff432f8d610df613f435b80f3002a0aa281ccd6711f6363c370880104a60f9c19090cf1a363634059850b0d1e274684a82d491f70c9468d83231b0620046b38253054223ec1f590bd1a6d20066b38d6d20fe0cec40080651a4523ee1928d1b0646360c6b382530d520a8412b82810016013469b90bd1003359c6b68257066a41fc19e82a70d7a3642150c2a113a11fb63f688fa8fd3243c42442a1875a094c12a8d671aee1fa46be880104e20c546c183c5078e34dc6c9873d05be0b842248451089e0a82400cd7d04aa35dc1298d67075a095c84e8d37009a0a0c3548d93087e0f1c6c147e984a6359c1d6825710021fa4352831904f9200612a8d7704a6359c12b82e921b609ea3f4c7e9213e20046c949d1875a35b412b903913a20ba413e827b0d4a01246c783091a3527461d6903904ae2744352827d05020c8c0268d8321ba34da4e8d0390fd2364c84f88011ace27446c7868d075a433c6c690d11a360c843d98d82a1a302cc285909505ad433e12b80510d560a0284fc7e91b260eb412b827b009a436469b49d18fd2364c6c783ad1ada095c36e86df0dc236446b38801214e09ec6c6800d00920b9c68d852906ce142c4e84801862a438a3f4cd8f075a095c354827d050200a40248051009a346c6c68d370fd21b8484f47e99b1e1a3c28584930df623dc47c87e10fd2227c40084a30322037c059909fa1be359a81ccd6d055a40e46bb90d11afa433c84f8d6705d2433486b484d8fc22132478c66b0fda23c284fc3ad04ae0ecc1da8d37213e364a868d0391aee4344163907ea1a335f4867c3ad04ae0ebc1d983b51b0634dc6c98315213f013435482828d77125c03385470d76133a81cc3ad1ada095c8688d37009a433c81c82830ce21a9435490371b1e364c84f90ef066a439c17384490182362c1a28d22a13f0bc4183909f1acd43be156838510ca1f6c42a90e51ace10fc871d0e31b05439637082d2a19f35f48728d6705d2434469b82ad075a35b412b90ef206e1cf46c983c71b060c8421c8d1b1b1602cc86750f18dce1ba430c50efa1ca359c87390d710aa1f6c43282e921db0ab41c28d6ca1af0ba486b8d6ca1cf359c6b6907f067210246c550e5a1a234dc18a8d8304e21124228844f05be0b84873873d21c943ae1c290e99092243c43250e79b060eb415090e59b26438e1e38d7c8543095c81b817d009a2dac5b782a1093218642c381b085431a2401382a10d12009c3c290e1839a1062868d0d1213a359a86fc3151b0643761e28d7ca1b7012468d8d6d060a427a86cc3cd1af9435639e8764a1a3434486a8d7ca1af434c1698d1b0dc20c946c750d585d20b3c1e28d8306420c8c68d8d8f01661b8416b88550fb6219416382ad1ada41fc1c250d19afa0f141e68d8321a2364a869c0b305de0b42868c2ad075a35b412b86a90506012468d843901660bbc6c590cf86720b44866c85521971f6c864c8650709431e42590c59222215a861c175072143063f28874a17f0b9c3788d90a17b083c05982f908d20b44859888aa17742cc3fd50b9892a014435584b8a16f125402886ab097542d62ed8590a167243c42a50b190962444438452f800e0e52294c52f0c0214a2857c8f9215b237c40050ab8ffe42a6483889ea14f095c02886ab04fd42962bc8a04a147241c42050a18d2200e4135509da13a35f284fc43f1b0542761e283b31b0610fc6bb48ed8fc223b4335509b86820d0c6918d912133030484bc6f105cd425637d8855121e23ca4e8cd1b1a4605ac0a089d0a12718c42eb8652a123094c02d834d0519423e403908d923220c209cc5a3106a24344694137826e005409c508b8e7a0f843b449eb884a10bc50649d793ae1d444f55089818e1862843c73d0d361d8a842c0c30c31420e35e86e50e5d420632187c50c261522456c901115941fe6b08d6d066e359a82bc64320ad41f63229052994f329c65285c0a0f7116c83cc7a30f421a2283bd043047241d61018026a0e712542c486a709791bb637786ed0c3141c62f381f4a0df179c0fb506d91c641ae48988c6a0d3080c06450678c5215f4832c21320c72324486882aa0c3188c109864d20bf20a448988e2a0bb13b4287505b8bbe190c82886010ca1416632284c320af13bc2a5505585b20dda829c4c30a9d414626186430a95413e3cf87c8a09b190c3198650a09713bc29250498c8e1e0c3cf87cd06ce1162823c8311232206a822c5e903ed115641c88e9123d07e622284470c3107be0fc85ad03dd114e22a861708a5410e0e28201047141061b682aaa07f0814119503d94362c4420f8b02a07706ec11040bd817202f430c50398d0219bc0268282a06f05f41d55035849e099a819c04701e5) (ReplayFast.packedGroup 6 0x94c15682a110aa215c3ed87dd1106212c2198289000a14bc6bb83e10f1a364a3f0cd7d04ae1a7c1418d6107fa2232297c10320fe35846b3825301fe1d4c15682a10cc2198c16a885710b21f743f08d7d109621cc1fe852f05111f660818d6704a6435a23cc859109a42420cbc7d90011040e0818d61058e1d4a081c47901fe35b408180bb0182346c0b58d230282273a081c2510206362c6be80ff0ea60ab46b687e5066a0d8c69190eb032d1f9623c80ff1ada095c17386f11b220d0c563410390ea1f6c42484791afa03fc3a982ad1ada040c05d80c11a3605ac6918141068a272c87b87e4820721d43ed8849112a1d4c08184791afa03fc156825705ce43dc6b08291159a0fec446cd7707b20f8444648959afa1d4c1568d6d0de236441a382c71ac2094420086af051521d623c80ff0ea60ab46b6825710ca21d41c28335068e42fa43ac0ff0ea60ab46b680bb0182346c691834510df05041c1438b868e0e12081c47904ae040c34f8283009221bc1b1838b1b1521be68d80ff054235b4691816b028227321c5c753058e358408183351afa03fc156838b1ad9040e23c875302061f961638d608fc7081c22b4479862a360c18c87b11b1d114612883fd07250e2e1c290e921ed065e19a90f700b6362c879828c820703fc1508d6d04ae426c56240ff8d3e0ba43a982ad054235b412b81971b060c1417683071a36359c6c7804901761bac14182e7066a07e46c69039092611446c983eb07c234dc6be8d7704aa05d487a8d6106ba0d7c6c58d2307f60e44437887110ea1f6c3ee87e510ca22543f1838b08f203fc0818008a1eb095419a8753055a0a841fe839110e21f7442590f70516362c879c6af06ca3642228c2e9032e360c6b683071b1e0bb46b383051a3635f45b580bb0dd6095c173804905061d4c15682a116de43d43ed884910de43cc6bb8451089e0e7c2248d8b21ee3584149802709321864291870aa1ef0cd4128840105160a24357805b1b220d9c69150f384aa1cdc8798392a1eb35b405d86eb04ae012417383350ea60ab443280f1027a0e2a81cc03b1a6e0fac81c41f98092148407c419785d235b428b8d37032e00a4019803b1a36363487a8d8f05e207e46b350f58a4203ec09e90f483f32dac5b780bb03f203e2879c3fb07fa362c1ae8d60832f0ba428b8d371ada095c0cb8d8f06120bc468d8d67009202ec14180f907b235dc1f38d931afa2dac5b790f70af243ca87bc4fd1b1e1a341508b6b16de241428e90f39b1a07e628f851903f1438e48388f6832f0ba428b8d370542095c0cb8d1b00920a0c1f383d91b2635dc6be90f321c643d427e85211b1a1a4c482851ca1eb012407c80bb016e359c691870b0dca36446b6833b0ea60ab41638d610d5e4244874838aa1c7095c17481971a3601241418d7d07b235dc1f38d930a2e34dc09e90e309fa03ea871c04902ea1cdc12a87530542438c3ed886f058e0e541fe8d60a1e715dc2bc8d8d21df125425ec5210979438e44d851d1b1a148407d451d89261a4c2bc84a2832f0ba428b8d37032e364c1f3846c8a2f095c02683e50505065e1748d6d05de359c12b86eb05422dac5b7819705060f646bb8d7d14963634385851d0a2e07e286dc51d0a2e1862525c2e90926438a0cbcd6d05de359c150805121b636346bb84930d2615e412a873702ea0e5c43787db1026226c0cb80d709451d4e1508d6d04ae1d4c17490a71b1a124c525827f04fa00a4024804d1a3634dc1778309060a359c6c78d8321b61bac1f38d771b2635f4871c70b0d2615e48714a4b8ea60ba48538d8d09260a846b6868b0d4a1aa46c78d9306120bc41838d1b1ace360c0248a4b01760f941ec8d371aee35f407c85790076438e27e89050945437e487886e904b077c3f7c7ef10494376309852aa1b321cc48388589117222c437488da072360a3a9c7531b06223481cc7af1b252b8e24a84bc959701ac2e049038f66363a445c90f111523ee84e88f48ea7095c3a9804906421a7c13f475391f635f41ec8d7707ca34dc4468d930542346c0198acb214e363424986930af2241425184fd0ea6142c6c786a510031bac38547539a362b2c8538d8d111a364c34988fb07ca34dc01984930af20a841ec8d771afa241425181750e6e35b46b3880115c61f6c4098865120606540cb875301a610bc1c14ae391f60f646bb82551ada2154869490582ea1cdc12a889b11421f6c3f2886f102e24145718394959723ec1f28d3700660f646bb8175111a364c39b82551afa0a8418a832304ee09e46b388011b1e1b84059868d05aa215442c87db0fc2204c479890310e60e5456584fd0a16363424a84bd0aee2b8e3a9842703292b2e37d8d8e91f722346c982a1219e363434988fb0d4a363c5258d1b0a52142c56583151ace20044e84a4b84ae0124190827a93a31b8412980b30a16274247dc88d1b26433c6c686930926095c13e8281062a0c841918029009a359c4008d1b1b1e34dc12980b30dc2142c2bc82d509462154487889a911b095c35488fb111a360c1f3831504f9223647d903906320c5c68d8a4b111a0b64571488d854235b41f583e11a6e35f46bb820f006609540ba84691116223444787db0fba1f844378867102a430c1c2842303252b8e68d8d8f0542433c6c685290a162b8a84fc065054d427648888669497)) (q (ReplayFast.packedGroup 6 0x456a8afc39907e145762b98618a2b711f422b8459074a444a8acc0bd004d455e3bd8796a2ab06242328214a2a701dc0ec51518d3e09f28a7c5cd0aca1932864c56f219120ee44c883aa29b122420a514b9e0e3c641e58ecca29318cc329487d921a21f28a3c8e5103f243440f51458ef21dd434451218e461522418d1211061450e3ce879b0d11450600e80f8a27f15cc3cd8742a16b15bc85a513d86a63fc289dc6470f3e121c3e651398ade18d42c751378ade163a2c5c4a50b1544d62b7858aa2670854898c8291039411e0fe81b721260882056d04703b502ae055800b01594276365909ca25f1ca43958688a25b1d5c3ae8688a257062c87cc56b21f144a61cc8452a24f0e6422b51258e2e1c7434451238bd207ca890c91911c1447e0e5823291d317a4474511d8406044411850ff8b9615ac87f48819132220288dc6eb05cd245e48c8916a23304fc10951178ef6072c88ac3990829444e1728688a22311fc0e5903ea21f176c886c6312217190c3284b6f89022dba884c0d300ee343a883c4e12207231c880c9131151232648688c8a1ff15fc0ed90fb918e244c40e50f98afe43b6464890d1056085285fc6b10f8942763bb86470d861a243ce87170f8923a60e181f2907323a441c4829922620a284bc1c30f061052849c21520ff20c448c8826a0e706fc81f4d918c86424a6c7c7771b171d7c6bec5db0f2d35b62e7864c9acf080c1194267807a099a6b0c635094a16326abc4f720a134de05d8361212d348e36086bf0b812dbe3cf8b6b8f061f1a3a9c2590d821d4a3fecd6d01fe355c3fe83031b1e0ba45b78b6b05d6359c17f8d830dd611141808d1b088e40e434c870a96db011c07c489585ba1a22411c8e910451ff63ed8d6d066a03fc6ab8d7d057622543fe47db81f61f6c6bb4893817603c2447c5bd09d1221686f883c90af215c48888670711210635385890ed91ff607f8d57049e098c1328029007a00e401a86910d2a363469b8d1b1b1e364c2909072897b17943cb447ba13a20fa07dcd7d01fe355c6b682bb04ba03ec6c587fd1ace10fc6c183c305fe12f441e883f1082243c488890711262214447846920fe0cd419f8347068a35846c88d230d7a0304032904107f243b421985d516da1f3c23d4b6d9a8e348c5b6821d03fa06dc098821f02c220c468d8919041e206c0ec507f81fe355c6b687fd1ace10fc6c182ff097a20fc48888671afa0aec1c2488d88021abc85f48558d6e43e23fecd7d1ada03ec6c580ff1aae0aec17583390ffa360c44a84bc8ffb03ec6c58d6d067203fc6ab82eb1afa0aec1278b6b16de110c220888d0ffa20f441f890f1222215443390d321ca0e0c68d8d8f027a40e419380f6911b35b407f8d5705d635f415d824f16d62dbc1d683c9079634dc6c9888d20fe099c41e890f10aa434c87282d31a36363c36e9039064e439e350870aa0ff03fc6ab8b6b16de440a3fec4bd1b0635f407f8d571ada0aec87f9100897b35f407f8d571ada0aec1e184bc81f735f407f8d571ada0aec12784490872359c6c182eb078612f441e890f10aa03ec6c8833d0dc60b4a07dcd7d01fe355c6b682bb1b060f0c6b382eb097a20f4487824f01f60cd41b587fd1ac103ee6be80ff1aae360c1e18d6d1ace0bac15d84bd107a243c42a80fb0dc21cc46c740fb9ada03fc6ab8d6705d6097412782d705a602d483f90e721f503de07b800d01f544162f481f4a2071a5c3488d8d1b1e013c86d9072a20303fc6ab824f04ca098c34a888d1b2543fe07f8d57049e0f741ed8d931a6e1a5401c8268a1fb1cfc2e050fb8d7a348c87cc065055543de28586faa1eb1a9c3b250f38dc60d4c05a82d4a1db35f407f8d5707860fe421844bd81fe355c12784bc9093016c1a6824f10920a3432d866104ca426c8654849849e2124425890f122220f442b82650cba432a25ec26510ea098c3488d93097a363a86bc131219b018c2e050818b5216ac840489191fa2242865c0b5069a0b52864c6310b1d42fe12782b106aa0a2a85ec4930a16128a84dd0b31079228e46f88a2a1231efc55350398a36148c30c4ac5808e06a24e6c6b30d11272e26380269207124c2bc84a08fcb0cec05a87e4912b20fc84e8384911b03fc6ab8029007a00e46c68d370b1205f40d844bd8d4203fc6ab8029007a00e401a8d8d1a6e346c24a8589097921d6127869507a20992438c0b1028203623fec85510920b4c1688661000a0a323f2c24f05d60b423f0c5d90b811f7637f86888fb703fc6ab83b11af91d4e03582a88a5f013c83940ff8ea60b1c07f42a18412081c013410384a642f207fc10320fe35846b3825301fe1d4c15682a11afa14bc3ed8d7707fa0a2c42587dd10ae21c4228866505a51f6e3a982ad1afa35843f08d8b080235b40818d6704a641fc297828b10921f6c07f90c88fc31f8407f82a10872360c56483e11b26240c3988d911ada040c83f875301fe0ab46b38d610a5e1b8c865825310922154146800505a91f86081907f1ace094c3f090d68fb324443fe452f820641fc29787d90fc321543ed88650ea6040c83f80ff21d914be3308753020641fc6b3825301fe0ab46b6852f0092346c05990cd05a914be3f087531ac21984081907f1ace094c07f82ad1ada14bc16a800521d60a22297cd7d0fc2095c3a9869f05063584081907f1ace) (q (ReplayFast.packedGroup 6 0x17ea469c8d70bf5234646c85fa8b4723542d1481191a6168a3f5c8d10b4505de408817680131fac00447df8fbe0022147c251051d48860dd82218c820882879c5cf0c9b18ec326458b8bb218d42c550bf8c8e42fa6b3c6491acd41ce32490728a3b00ec28e485584b2215284fc25321e5422e12c909e9a6f096c69b504f8d52422a6bbc647209d0a0e12b82828503095c14044b5892a12d225dc49509751d0e2b9874282ff15d40bf427d84ae09f213fc25704fd09ee12b827a8553096415442ab84b20aaa329c6430ca50a9e12c82a6854b096415242a384b20a8a2c9c56f0b2516362b7858c8b2315bc2c844fb893213ea25bc495096d12e624a84b88a9719142a544cf892e133a173c25b05cd1536322854c8a9319142a4454f8c8a153a2a8c6450aa11f3632387cc8f8b191c3e247c98c8e1f2207dc0fb1aed0eae12e83aaa06f097481b521f8386411211bc649046d08c63248230a07f192481f42338c9208ca11ac64904691f1e32387c68f97191c3e5521d8bbe22a28cac47f232944fe3be913ea437177c82650438c92410a11cc6490471459e3239166898b13142e05219843e17dc29d5217837235b62e7863b03be451c6b6521589de14aa909c03f0145447e246911ea17f1e0485f52118d661b6a907c57d241b18c4328520b8c8a130c2e052098fa22b6a903c3cd07aa3d72902d11d14e148062ed897112e61f4456d87770f2e47fe3aa909c958f17343bb8ac6a2db07cc0fb819d22f14476324911ca293138c2e050e388fe072c20a48c7884606e487f457d83ba1b4c2be48ab8af232da454c6432291196632185e50cb1227e871889e8afb2b540ee8acf0afa16ac2f08ad70b8e18bc3e88ac715b515f656a8acf150e45b44558a01031618bc2be849d209a2b422bec07b0b8e15ac2be88c7122622a440e81d90b3e13728fec751240922ae5438acf15aa45b48b4823d048229c44e781fd00f24134568849d0ac2034c455890d116922ae2e388ab09c122d6317882b116a085c3d88514a203130482e84db220222ca8b6cad7159e45b40ee51e5838607d28b6c62f0fa22b6c3bb85c7158d2dbe3bb87970eae4272563c6470c761e7c5b791e50f8a1f1c5668ac70e46121c5698a710ab204340fe81bb0c9a20c410f4909a20613620eeca8715b2481c500890903ba2b542eb91fe83bb077456785df23fd0776217807b03b924268fe864716de45b20eec5d50316461448488c70b42244c40e81dca2db2b645668771240e48048fe8a87140210bc323890922da2b52484c5d50e9246144848790a30b17543179184a40f2b6490385e323fd481e56c9201150e47f488586310c662b44300864716de2b3421286590482273c07b80d3240e448456985571c19481e5688ad512e62b3c24e85611c421a7425a52058c5e11948eb5203837e4582900cad923ff1f5456b51fd95b21f3c56d51fba266075a8fcc4ef0c6614928fbc23d222147d6321823d20e547ce32081b70441454612b915091332434455482f913220ba8f8c72720a546ce24791b290e7241c43951ef9056207c0eb46578c8608fc32b51b580f246d25b5c649091a2daa8f6c8b9114d414e3249052a3d703ac0135053825e414a8f4c56b0af9479e0698216a3cb12143e351e3831643fa8f0c07902b946d68da815b1156243440551df8982137a431c90110c60d6a8eec8b9100d46463169190a1f318a487c51db8bd21e5a8ecc6b50b81475e0c890f8a3ab1ddc3cb51d3832208528e8c83510fa10123f3c00911be1f9a8d4c4812351473e34c8688a39b06dc0ed51cb855e3bca8e4c0cb02d540ee32084752075471e3238b6ea38b15ac0c0857ea2cf15742b18ad322ce2b428e1c64108e240ea890c4c3224147064568820a36318b48d8480f9132203a45cc9191171446e01f80f083c3096c88d41d783c216640eb51bf88e6467a8ded13f213946ce32391b28bdb17e42f68214a3771574311863b09da46dc403880d1232240445c88e70a76165432645978b32165c20251b98ad617240c8874d0c5215fa2c5c56f0b1546de069855702b135862b78d60a36b174403c84c10ab6137a8d9c7250f9146c6069821aa35f16b42df8796a35b170436984cea3571f4c56d51a98732425a8d3c2b31ad1469632387770f8d41263c190492275468e08e824ca2d7172c8b551a1837e192411d823103ee07cc088819b22f1467e1438404a33b24744808862a337062c10a458f8ade163a84cc62f0312455489881daa0931e7c2408205232a11648249098a33306040ec51858ad6062c8c25197834e067c01351958c92072c1028238a32716f42dd8414a323034c109518f89de1862209c1910c521d3487c4411882216fc209518d8c52062c0db90fea317070c2ee81f2a313180c3028456a30f15ac8c2c7490afd44463249110a30704640b751818c5e17543a4912a8cab190c32a511f8c0a17f488f517f890244528bec09d20dd45ee3218656921341ac48451798122022401351778ad612742bd487b923221ea32ac5e30ca91ca63949170a2eb02dc01351738982233e48c88cf0b4545c63be87810d11194632185df0ca145be48e88bf920222fa8b6c6310ca1345606980771a2945ae0c581daa2d3190c32c51678e46130c2778548a2cb06e421391638c52062c3a490fea2c31924243903e8b1f06942c7515ba0f2) (ReplayFast.packedGroup 6 0x28f45008169139e2b349008acf00ee48ac56c9249246548ae0ee8acd248d48060ee8acd1231451e414821295af451c91341dd95ae48ac56b81dd24022b52943c1b9084e45aa8b3c48d0465077651e8a0103162b5c31185cf22ce489c471906b03ba15fa942c49b0a1d441e24e8625220e47a2941c04b0971459e0b49167139d07760ee92818e921b5456c44df8982042426f9254a3af475c2bf44df9132137a93fc89909b549f6313818f0ea215fa93dc51324f322dc4165277890e49c293ac0a524e7005c0d452718f3e1f1a937c7c70f8a11bc38682250a7a49b645f8836a4d7063c87f51c58e8a4712934c045007e14a2933c5f70a1d498602380f0a4a743ec0eb5239891248e2886c77f073a1d0a56dc2e308b12b369298169139e280451e824324c22b4407b80d3246a2b540c5910d0da62b643e78acd15b5443656a8ad102d2273c5008acf00ee158424e8d1b1b6e388402084b6959b18bc2ef8651221a180c56a8b6b03161d2456681b9084e43fa932c68924c713d438c8548a4c328f40b489cf140218cc9258ad90f9e442c3288adb0bae2b3c56a8077246606e48e38acca4bf081411c525d8082029292dc01d0351496633c876289c31384881d1030af5495e45c853ea4ab20d445e90caa4a705a41265251a2e21f122a2c6ed0a8a13ea927c4c30a9548260dc841f03bd459e2b28acf22ce4822926c4f30a4d48160dc842703bd46d6260853aa1c3011425b4ad389e218620b4d24f15a205a40ee91b5140248c46c88ad50dae2b3c2a98ad3248e2b6451e9185118a4234870816f02da01bc049923301f206d40db9204a39302dc07c51b5a46208fc5388a3d03fa28040db924d0c622b548da91c915b143960e690e4a49f48c4319917b246218cc11f8a71147a4936918924b15b207f450081b72216175c56a91c9a30a48cc91e88c500de42348e4821ea497178488552458b52442a91ec62f031641948c250e181fa047c5388ac9836e07f410f4973a0fe087a29cd16f0a7125c645b88ca9213189424e890923d1074e0e28026830f0814118416983a605a46c88ad5248a39cc9238ad9030e18cc56887491e4a14bc78e849d159e24662ef9168830f074c8bd8169830e246456a8a0115ae173c91e81d303ba39cc8da8ad9084e10b45668ac9147a489c47088e5211a207c4b88a71036e05a403781d892e3069c4b8897321c149260dc81b7159a44445384187940248f40e981dd03aa351c924842d147a061c9258869027a0ab41c68ef8a4970ab4851826305963b3a924c1dd03a6280491e81d50302351c04f8acf12322b5456b85cf15b2176c310864d11ca226451e818915921d7c2c8849b09c148be35384b892332b5c50085cf248a246491e861d0c9a238c835922e923346d456c416983fa246410f80cb01fa05a23b6c4ef0a911d9e3b686710ecd491e2f09168a48b28040c58a3ca48740d423dc47b07194906276853aa47f17dc29d523d83a63c2a91dc1c502fd481e88184daa35718b40c5916b093a481a870d1ab039612343c190e1208204448cb41d3947a46d456c8a0103a648c411f8a71036e48ec919c5d5031646148ebd0fb03b1074e500806f246607540e9923123ae48ee91a8ad4a4730a4420c50e1852e438291bc0bb01f1475e51e823f14e207f431791b515b228048c288c5119a423441791d6a46728f450091b515b248cc56a9231246b18c42eb910aa46718bc0c591850e9241ac87f88e3036e489c538823f15ad48c656b91b5245548be3c6857ea45b01443558282a4571f5456c522989da14e2913c62321e548961cc8410a44744d489b81a70971486689a9217809e12e2903d0fb23d1475e10f8213239303f48e451bf8bc241328dac6d503b945b634e84b4a2571f7c3ff4ac78846485a0eed12b159e28f42be81dd0c5e176c8868ad70fa22b1c56d5155808201142c6406180c217028a7c4ad226944ae51e86d303b943960e38026a1a7143429c90d1917222c2525c3b51495432e31e9218a18717748b650bd8d1e4342850c5e916dd41de2ad91b4a0cf18a48eb50478c82411a830c629225524161da890483f30c940fc50418c9241da4e8c56b20cd246631d906092271dcc8df49118c5e4552487c2fd13a1243619c810292170f4c90349078c76453a133c69704cd240612890ca91ff1a3c85e48fd84aa430a47ac25321a523be12990e491bf093c85048dd847a2892111c64104450a26128828891b70964820439584aa0e521c9c25507250e5e12a8396872309541c8428d84a20a32145c25105150b5612982d485a3094c16842d784a60b5a169c25305a5127e249849e8943124c25044a38926128a132c24f04c909ae127826a8a7718f429d457f8ad615fa2bdc56b0af5089e3208226843f190410f42258c8208923e0c63f0f81150631e85408a7f18f429f45398c7a14e229ec63d0a7909a6127826884c7093c13147df920e1f7a40ac90710291fd648387f4910f241c443489d9222227241fc911107d236648888f4916f240445b486192022182406c9011019214e48088529023243440848d7921a242a43cc90d10f1234648988d082ef244c0bb48b3922622ca469c91911a5225e44b88fe9187225c46148a5912e2292402c8df10091fde46f87f6911323f4444481791fa205a0cbc90f032d19ae477866a8bf723742fd48d591b6)))) (q (q (ReplayFast.packedGroup 6 0xef48024f57807e057c9ce4e9d87920ecc7a24e819d023a741e48f569d030ec41d98e80a7d31c7c2648548a7cf18d42778703095a14929f2c4e50d3a011425d53dd8bd2069489c93dd0b2129c62ab8a70a58b171c96252d596762a048b0848725a902fe0bd80bf004d4f8e0329394a7c337dc7a4830f1fdd4f7e39b8450a7bb070c0fa93db808a1a7427284b8a7b30c5c02480f8a7af0c649d553d5850e11cc7c853d38022007c07853d19ea20c2c70153cf801e03ca97cc6f125f14ee69e793b91bd60bdc6ea53b985fa4ee29e7ce171ed60bd47e553cda79a0be41858f40a79b37c41798ddaa797002c00b81aaa79308a405f8130a78f010c9e2c6a504fd2b362e28acca787203c47553c186c20a920d9c5c503654efe069815ca77b36f41798db8a7773da470a83011fd94ee61878f38a76f012413d5313a62620ca9dac81d105208429d9d05f042d4ec600e81b0a75f02f49b780f0a75b4eb49d78f5b079a39e29d7c3cb07923a7a9d6d0071d2e0f547a944138b92104a9d5c6a504f94ea602381b091b718b406b821884371af446d4211842217bc10d53a78a7a4e962f5864ca7471f243e58781228517ce2f98810a74304ac0928026a73f012c9cec0b701e54e6e05d80f2a73301342c95397809a01442c6539585561e0435e87cca727119c10b5391906e22fc41a864102121304408938f8be614ea8a3d14710654e362eb863127061cf481b9384a7171cf49c4c6a10ec94e1e2eb8631270344d49c09136a70b1d94353858ca70744dc89a817d2703013c0d4537f8c06181422c537d8e4a1f2c3e485ab0f02180c2c691370d4e450a9bdc00b01e54de669182aaa6ef034c2b08154a6eb13dc01353738a9e15342de8615047135862ec8d60a6e30b9c37886eb0e654dbe023804b0b1914e638984c109da14e43e05075a47608dc11a81c920e94db68b887caa6d7044c08c8026a6d3024c0458026a65701249955367816e04d256bcad722d54d9639184ef0a921b1c36785bb25b11ca63e387290f9135b62b28d6ca6c71ecc2895361840a08d29afc4cb0236152a9a2d35f268a0ef41dc8ecca6bf39b478083cf1d914d7641890f2a47708040e282328afb15f424f50ff840248ea067c18921fd00260678008a6b700fc07953598aaa4d5e276853ca687063c9a1535585b2114a9a9c207075543fe31490fe83a707240e940ad8316172c0fe80ac944706e40db8a22a6a318f48b9534f8c6645ea8f1c6290372478a9a6c1fd23e54d2e2ea807724094bfe0c792fea69313ec30c5347821a4c0698082269d731d4475c52c58c4a127496253459ce20edc73353438c4e43fa056c1bb015a488299ed33d268a4d0c7d7830b1bcd4d16175830105fe37aa9a1c2f305ea37da99ed33d1e92373c17c8f32a67b4cf46e683051e714d06175830305fe3f2a99fc2f305ee3fba99ec2ef05da37527dbcff31c060be47db533b809a4ce63548282a66f06dc05691f2a66b013c5715333824205ba6b6c0771ad94cc6312857e8d671ad435985c0a65f18742bf532d8c4a144c4b8857ea6571a94995488191022332995c32505054ca608f8230a64f12748f45325801a0b9a97fc62725fd4c8e24e92c2a64302d419d82d0a63f0c7c0f0531d85b2116298dc2e10d1143168628866a633365c68e814b1c614c5e39287ca83b706240ed53158e461db2989c829042d4c4689981d8836720c497541ad8366003c0d652ff83721d4497f530f8d6e0aaa986c3a507321daa985c5e122ad44660db81fd0b96062c31491d70afe2314466908d105e446410f40cd91a6209a004c0d3019a127c4528008a613012407853078182009a982c12f0aa14c0e378836105cd4c06936853ea5ff107c87f52fd8c02442a97dc73d0ed1076e20f81daa5f302ec17352f790f6206a97ac7270a994bce24c8618a5e3043410f52ef8e4a35da976c07902b54bae30e864ca5d31c8c2a452e7a11a238448352e5893a408a971c6b122854b862df8238a5bf0a6c01352dd8d621a6c34452db88e2041c11252d9a2861f12969c6a52503012414152318dca1a22907c39915ab1e7c22b4ad1a156127a0eec10903ba14f2567c2e508b129c60848154947b042410f49cf80ea2b1a2bec8a5108d05a60b492310bc645a4918923502d248c451e857d047a29c40fe92d315a209044e780d315aa483c56785c7093a158431688b511924a042bd520fa46228f436b920ea5af1a8c25c52d58b7e1f1a969c16924624b462f1904ca57f1f143e3870d08de4afc29f52cf83fa40ea966c0fd04614b2e0fe8220a593133c2e052c7821246d2962c57b12e21452961c62520ba25c42bd52c1893a371295fc8c11076088a95ec7510322119475a52bb904e423445c8a019402087a95cc6a709694ade39d8764a56b02dc07852b3838607da958c4c30a914abe88e90c2a55b07f410a52ab89da234a954c7750e854a9e02584b6a54b18542955229898248a2951c11b004d4a8625d86a30a554a7e11c929d824604a401348db80ca236a94dc1610a954a66418864ca52f026c0f752958eee1f12949c3a50e854a462d485bd03e94a3e3688688a51b1aac571528b814241c2944c3ed210e0fda924c5bf03ed48ae45f88e6a40306fc0fb4acd959a15fa56cd1e9159b41ac471864c9403167c29d41dd8bee087a0b4c1dd159a05a46c88ad482d3) (q (ReplayFast.packedGroup 6 0x2ef632387d108d60b4c0658b4d0652096c19986eb177a2f063ea8b3c977b268c5dcc3ef0d9244b25dbc5cd16312ece54287d115012e9e53187d114bd2e8e321864904912e6630586090c8e192424882d908b52df630586090b6e191c2dc864908ae105c2484b77854e2d5600d8688969b09b45a3c6470c862afe55387d115452a5e1af93f8947301645454359866a0d641aa8bb927f231724e3c33506920d0c5e393f918d121263218649027a09245a6468b8c86192409e814104922eaa27fc6bd054d11ee1fd83928723100414542d388d613fc34582d3138e0cca169c4ff05a62afc3458391075a0ba40178263107e219c42486450c920c7c1c2833508f604f40a28137174d270e02c828e88f70ba455f8391075a0b4c017847b04c521261958329147219143248335138602dc09d813700ca0584600833718090e463458abf05a613fc1d683910656212419449c3866a191432389c321062a5c5db833717652a5e19d834118b1270e648833b17a121263988c9116ee2a5c1748a6b17a2212463a82c919fe05244e14a6b8c8a192405b8b7c87231a2c1c8831f138f1cc45d1487586c2271a1c8c68b157e0b4c27f82e9075a0ccc05d8875107a20fc3f490df10ce28e419a8b9907222ddc5a18bd1068231d43228649071a041c08582c914d50e4619a80bb0c8a19244e3839116aa0d045a3813702c22d321c8c3350de21914323872f0d5a271c5a18391175f1ec46384391875a0d0419f8bc708922ef45d7828f000e0e425d7c3fd17812d0e322864916852e6619a86450c9233ac5b289c718ce0d045e28b4380ba04ea43ac26510ea1a446734a9782ca309251cc2e9070921d6127826704c6099443a80390d222a5a345c2d3157e28e45a1831f075a1a2c17486450c922e6419a8349174e04dc09e838c974f2f343d88bc497330eb4174868b07092d0e1d682d3157e2d0c51c4b818dc60b525a1c2e90d162d0a5bec15f28052d0e1c286450c920cd419e8343069231645db8065016e04ea5a0c13d01e51a2e12782e910d2219485190b304ce098c1328003005e00e4345865d0d2a1a4454b831f16820cf416a4b4199122f7c64a85210b124cd251ccabf05a60ba41d68b7d1472098c41f8867070a0cd45a04a398d2a2e9c34b8b99005e00e45a18a3917012d063228649070a2d041c64b7d875a19143248265107e219c1c2838d066a2d061a4813d026e2df21abc05b06ae2a2a561c6470c9229bc2484abf96820b4c27f82e9075a19143248b8f1942328c561832b18f62afc41e87e921662ebc3988cb5213e2ee405b813b00ca015462e834f15152ebe5d78cb506d60dbc62e884917712ebe19a86e3213e0b545dc800506d22a2c62e4b9d80be009a5a0c60b0c1211bc22c8ac3971e0c7c65887b119412afe12785b50b6e16e42d3826704c621d46538039197214842978be2952f2dcc5fa8d0919ea28e62c493e485a713fc5c38a39152e2afc6288c33185e1cc462686e1066a0b4a55fca97066a30cc61786e305a52a5e2358a96957311ac1954a97985e0ba4322864918660cac3988c510dc60cf454b8137175e02d49f6814918912a5e19e86e305d21914324813d01c64fb41c18005016a21a45d7884d027601946158a8b8d5e0a32536c0b7026528e627f8b87063e313418d87b1187d271e32286470de21af439744ff89fe0c5c13686450c8e190c4e38ac1156e0b8416c8a8b0e262e8c358872e938f13fc18b831904da191430386470bfa1f4455c8b9d0a56155455a483183fa188c10944ff89fe20c49ff826d138d272656187d1157d270e38389c2938f19143218649048e092404e8b9d15462a7c2ac8a9a90634ffc32185b90c92169c41883e50c7120c627f8831174e1ebc5ca48318c1618241f0845a8c7307d412345078c16182422d44ffa7fe501c41884ff04da1f443228647157227240768161156a15545e544ff9062501c190832527fe09b431c86470c8619245608a6d138e03b40b08ab314722f345a08bcb09fe141c0fe8a6f152e11d491088330f322342537c60b0c125022418d407106229ba975c7970d8644b255ec75f27b92a662e292ea90630c8413686450c16182432386430bfa169ca078ac11572157422d845907320f7c1f0846f153244dc0dd88311579503e190826d0c1618242db86430b4e1f4422d83e10f9e1e5c55f540d8d12502e38d86f4a8130e6422d48318b8a4bac418822494df09b45375407a7fe09b4a0381652812502c537c6490c8629b432387d114dd502e32286470c86042455c87d1156d502632386432811501ea0393fea81327243e889c6a80f0c843218649048e182c30485b90b4e07d4a02c3df08b5500e02e81329387191432189c7138615544e054018c86192412353ff84da0ba45c18317064a30146108c092802309460493ff0dc20b4e17482d2a8031b8419e82d2a7ff0cd419d8337175630049fec6bd21150b4e1c2886521660b4a9fdc03504c54fe632286490182019409d53f7878a0f247b74eb983223ae29fac5e50bd202a29f9c0c106be0b9a06dc037093e42ac06d53f1805e40d29f7c6e3067a4fb61c390c505a94fae1b382e6a73b0d041c390e90519198632d86610df53a5e9ce8e97079e3d4a9cec3b9076e39ea454c5e3048222a2802c5bf0f8a1f1c35e836b081a0aaa753c73d07553a067408ea71ec2) (ReplayFast.packedGroup 6 0xbfc1758ce719060a4e05d931f08fa2f12049c2d302d207e496f82d302d207e40498293194e0a5a1acc56116350a5e2dc85a7174607da149c6430c92092c96f409385a605a40fc80930526141c12e839f06b211bc20380270daa0a5a203c1f905a605a4424809b05a605a40fc884901ca141c1c786450b6e190c2dc85a7059a0a140fa83e308a218e45a18b7d0ee606ec203887f0f2e20e42fe92cf14bd212632186491091024e32185b90c92169c023809303ea212612392de86b30d6428383a1073e0a4c12e81f905a605a430586091706116405d82e51586009c4248093052a0b32561c6470c92268c4b08475130521260138689008e1a6c1fb435983f20b4c0b4860b0c12191c32484911706116456192f910920d62149c1f905a605a430586090c8e192404582cd052601942488b831586116469b83588a0f07e416981690c8e1924283940709220d741668bd702ca4b7a5ebc1f905a605a45d192de9707310c66e82ff19452df6322864316162c3c2aa8b0896871914321864914fa2a042aa8a7a8c731914323864316762cc42aa8b288bfb1f4c5978555164d11466568c48852f191c321829686cb1c8438d8688852f268c4cd87d3133d07e6a0081f9052e329c31c429787be141c2db860907be0fac3a1940104ea095c30586470c92115c5a186eb052e0084171868916fa0a642484297852e0f7c304860b08ae07e4a0082d30dd60b9c1b18ba3194e05aa14bc3df0c12182c22b81f91746500413982570c8619240b2816101760a5c123819b1972009a0fcd401055a0b4c0b483ad181230545c182ed060e301461080bb263e30440fc83df07d63034a038c2706ba0d941b18737180230945d5845121620d5a0fccc0905a605a460a830718422e0c1768c05017607e46088c19263e19142fe85a70b1a30745eb83e1181a501c1ae836506c611f46008c2517560ff429b8b0a97af169c2dc81f318c62f5c1698169181230541768c050c8e0fc46138449073215e460b8b3708ea2c32a03c60b0c12115aa00c2d302d2500413f8049009a010c31c8b83981230541828b82a8031a943548b42a7ff2a943a48aa0a7f3002c006813aa7bb2cf43898b2ea10702ec98f42978b6a191c2dc864900da420c14b8490a78b097412d845aa73b1d0c34453358dea1a2296fcc09182a0bfc5fe512780b64e72841c5b50b720a4c0364885910a0e5a671c399092132b665682ff19c534261758c3e99ff004407c4ce799ce32841818c3e99eb01249e24cf18d3e33be024827e99d7426c9fd4cd5859a2a1a5cac6b705492e3e39b8396970f33545c78b9505fe2e1a66accd518660c1461f4cd586020c2c6504ccf88fa30ea653c6430c92092464dc09b048d322634f8c888c73190c2dc86490b4e18e2644c2cb18e3010c13f4c3b859231c25b2cb6510892f8e2848a3e96cb1fdc03e4b6181021fdc4224b5596ca0af461f429f85ba0b6c14f8b5505512d6e35e82a896a32d845a88c33057e2d6a5a8c2c105762d425b0cc9b18760af45b04a6f8c12181ca0543478fa22ce2169c60908d6182c1a382d908b632241ef8a6f066a0b4c15683ad17c60cbc6538c15180a2f5c0818b82815b108c0564ca78c8616e432485a7280209240fa8163194d2f8e64483250c1211ac305834705b2116c1ef86430b7219242d38be3280209240b281f497c71824235860b068e0b6422d8c8904f20e8412e86071972503416986b717c6302265cc6470c8632d64d187d113350a7e33d829f004d329e3988c9106ea325635b82a89923017c02e837499131824235860b068e0b6422d83a104ba29bc16982ad065630ac34c86b70552006c3ee4c7585b64b7a631c649144a29fc4fa818b17ad317653f849d14f130ae6158c9b18660ac462e4c2b98ea30ac15d8c6298eb0ad41578c3a921f1a3c4874c718d6e31a602f82a898b31b8416a434788d60d1a628c03504d52fd635e82a497c7300415a8c1097bf01941514bd186fe2f364f387d113c52b0e323864915e62f145614bcb95d604244e94bc78dbe1bea561ca7308ea2b921a3cac3068e182c3048458978b182c3049126977b2bcc3e78af096ef2bbc3e88af296e730fc65082af18cd2b0e5618347868e2d1c1694b4d8d6e2dda5a3cb73169a2d1c64d4b73855a30cc61d82b5058230ac5dc8b50969b0ab415782bb057a318c5dc8b60968f0ac415f82ad18ba2ee45ad4a9780be0a9a1a3c2d306322d3454b8bbd068e2d1c15682c117721ec45b94bbd855a328466782c116ca2ee602f8baf8d6e0a9a5a1cb4319de1eb46734b4d969a328415a8cce969b0d1c15a8b478f6233525a1c7b10f5e342254bcbaf18cd271e0a0838c90932a5c0608b4305991a2e22a87c0868f1ec465842d390922d1c5dc8b4d08d60b4c06586450c920ccc194868b068e271c398801b004204ec2248358868f30241cc8449182e0d1c19f8345184a300410d8baa8d1711ac16980cb169a0ca41998849168e2ee417483ad12ee271c16f868a938f1bac12e86430c922e8c123809b059a1a6435b83a10d110d665de8347938e0d1c1ac49c7938e328a5decbd119e20d1465a4849969a11ac16980cb05b20ca2345c6450c922ff460493fb107e219c1c1813d02961a2ca01884897732d1c5a6846b05a6032c323864306660ca4375825b177a2cec5dc87cf16712ee6321899b1771))) (q (ReplayFast.packedGroup 6 0x6ec11354d78e462c82a6ac4af0a4d534e2528526a9a3017401349d181a612744e854cf83fa2742a66c02f04d1532e26590569c07081c70152a1a542149aa64c097034207baa63c62d01ae085aa3ad475044542be06e90af0df552a623594a8a98b1d84a61c4ad0b2553061cb865f04d552fe23e94baa97b02f427d54bb88d64d52a34c49d28d248a2a5cd36f01e552de255915526de4e5c0295081a1021c8c30086030a9216ec3e252298aa648a2a5ad12f28f1461e3139186a96712942ec89cb011a13a2a58d0cf065952be1508618a4ff49fc47254ad8d121bf427882e50de943d62c690f5226d51fe24d947ea577042427692bb042d52ae16c832ca9530b649bf54a78aaa4902a52c723293151a6a3494a0a9471274a50548b89da522aa50c5c90c4a15ea263c1c1098d5256a4a861895eb1c8c3928af4a93f1e14262542b862e50aaa4ec26d2511526e8aa81f4a9331e0c24087caa92f1a8c25a528b83864a2aa41d0b9290612e2a4ac79f28221164a49c6f309f552462ab905ca91f41e430c548da046142c70a548b8aae14ea963c56109da4b1aa44c5b10f894bbe24292eea193175c86454878bbe130c274548584f20caa4e5c4971395520e351832aa90310b42138af6a44b201c0ac429185224892a3fc181168551f62eb936f0bd551ee3868548a8f31e0c24587cca8ef1e0c2459316a8eb423c0ac50818e4642048855473963e493c59854718f061f12a37c72506e951b62769102a8d70fdc3508c8299c7116c6718458a8d322fc465546780f6077aa32c0492849518e80a83cf1ec93a5e74b8f5d20060ef475054619a460aa23c3c67b0d061e1c9fb545f90aa0b32a2ec0b728b1516e0e18418a8b3017409849b393f601e44d9528d80a24a32a2bc04d0501515613683f6a8a702dc09854518cda1e1a917c73f0f0d400615182a500d2348a3f0d03120020bfc7bc45eb8bae43249178b42898f131c3f0451584ae096c19445118a2217ac28a544f84da0ca2a26cfe107723f5aa25c26d0665461e2e49186a8931a9414054478b5616b420a54458cde19f43b2544380ba028aa20c66f0cfa1d8a445c88b08d150fe14d8418a87b1a9c0258ae2a87706dc51e54398f061f2aa1bc5a70c3150d639e9412a8671c4c0859356a8631804958542f80de05baa16c6a5050550ae05d80f4a5470454951542991922352a13c55724dd50963548280a84742348bf54218d421d8a928c72324a1507e39381210a99507616c8372a4a3099c30984f50d9a4942a0dc7671d51506613b833298eb0de463a8376a82f1be406a8512a82b087c07e8550a8271aa43b254118c8e1e7c8448458a81f095c1f64ac38b5616b4561540d80160034098526d89da042410f926d0a75489623e9224a8171b1c3679142a8133d3c9028fb4a80f1d2c3a48afea80309b416653f7892e15c42e053eb81c603a40134e03873e4f626d8ce030af236c29efc66f0cee1b6a9ecc1bd02fd3fde7f58f4b061a3fda9e0c25d04b2105a9d9cfeb1fe615e474953759fd63fb42818feea687131c036533f89d24cee34e8ae2a64f017401f80a6a20715ac31288d092a3253c4a8802689b31744315849d0e92021e88184d8810b0214000808692bb1c9c958495b92b62574013531f89064d8281fc483207d4ba63c1877d07554b7e11b82350b5a181432952db8396122411b52c58ca616a42d6854b0c2a08c2956c625264d2d3612c8b4ca51f1d449a151e78c5a479a0edc1b903b515163008544a20f171c88349098b8e242263dc5d518f549f61da93de959b1874566520f879a4fda902c2eb267d45fe0dd92daa2cf120490751218baa48122b6c623255905de2b681769887191c62145898d4e1622877c6bd278140160349004a1a702ec9ec50b18bc24752830c1cb22cd34262e5927c84cf191c890424f849e099a47fc03711fd2b662e2861d15b12d0e2eb8b4299cf0fac99d4cdd874244fa65cc54f0a9a132c9ba4cb18f021df48a191250f911f862b787e0995b18642a2c0c30a89329e3c1917e994713b48694c8387ee0fb439e876298f71dc4213879098c708ec0df81f7223a45e2626c7d5133d310e2b884970bd21ddc2e04c3fa0263824285900e986730cc61f83c707a23d8a61fd01320620f2c7b54c33a0423de41e19030985f175c3189134984f4eb475483b11d05309612f93b9061a4f32610c44b0c3130662b092c4978b171c83349ab8f062f124d3cfeb1cae0cec7e349a5934a15542af89a6934b26ac2ac89a4982f125424b809d0bce13a260ac499092e4ba2602c61d27662a62600c5db0b192f5e2f48571092e1dec5e2c1c30b812e0e0df9122836706cc1104b7d931e12744cb4b5588d609b41f74b438c621632561c29108fa10622c4c5890975212624292708fa71b2494746398b9641822fec0c10de24faa283c5070bfa320c17f8c2e8bfb0bb46844507994230cc1798c7a88a32d5465042938016005407a41f999ce07e417f830d196107e661983071899024e169816903f22e1c0498bd725be05945a8409385a605a40fc8b870526024c3218aa30c8a2a7c3238aa708a2156454d87d30da62a92203caa714d211d4548429780961a8c877429385a605a40fc8b87052e328461982f3061a31ec1498cb0852f0b4c0b481f9170e0a5c61f82ed060e30bc1498c4c852f0b4c0b481f9170e) (q (ReplayFast.packedGroup 6 0xf4c7ad55d99cf239f41dd8e82abaf402c74c83bf1d69402e1ea83cf077a402aaeac1431b7d4f3600a800d01454ee69dc93cd06220bec6e655d39fd63d9c1578f9caba305d40ca55cf8e6e0e52ae6c69507aa00e413455cb816a427c087880510b9572600a800d054e0b6c13f49c387fa270aae3c2b104d14e7e9cf8f5709d1571630b8238ab870434ae0c1bb04494b66391917125b156fe34e86daab7b090432a49cb8bce272c013808f09d156ee30f856321e556e639387329237234448d87c0ab6f01749b355b5840208c2912c10903ba4892929d2532559545e0c792531a1152de45c908d03fa545a926c09d0bce18d42528d61296e13a40ce89cb01ca493240bc32119e1128e0ca88170945064e0ba8192ab67007c00880f4ab630f8c81b55af8d361e4c3b255ad802e007409a55ab8e1a4d5aad4c25704b20b329e1d3c302b1569e243820524e235dc2df85fd0471270e3f490df1386198c1ca40bf83ee07cc02e8041017d569602195a38d3e0a02ad0c28706f63e0aacfc5750ade06c2a2bc3eb28ad567602b802b027e0202acdd1b903225666466882f04214f86006813495574f845555495890e08143cf864729294b8665692e08f231d243c85395847e2462803d39527c6072411c458f8bba163a1c8c2b50721307660e8f5b20160f0c8034c1d983a3dbc1d89014983b0ebc1db8f649837306c60e8618a70b177431a938522710d6e143835aab2f1bac3738458ab2b15242a684cb0261564e3b58c010ec90366019820f01b1564605880dcab1f017c16280a89cf739ec1e08f64a7c3563c9f082ff0602385a9f0d58f1bfe0c2c9f0558f861a0c3c1818df69557563c5558dcf06224f82555c3071555563e7a78ddb060a3daaac6cd232591562e0c49046ab1313b42ab810b0a7a47748db558782f606a2ac2c56f0ae61daaac1c23d037e061a8cfc771084a467aac0c7830f994b1608f92c5047e1804302854b0b7a08c2abfc6990db555f62fa8226aaf70894111859f0b4217dc2fc854122de1f02abcc55d2aae4e9ca8cc8e12a3155de0df823d046d55d63cf87c4aae7003c00583ab0cf20aa2ab8cea11d520f4473d51a1a3420804631556f8de60b9aab6c18b266d55ae0c59046a82b06d42de9414aad326049e0c1c30ef64f02ab3c7d1162552d68a194b4aacb1f4459b55638fa22c7aa8cc22504461664a8c41dd917242340ee53a7906e4e9c45f85950a7d453e3ad85db229d4b1611f92c48a8b18542a2532f8b8a4cbaa97c2072a5d18762e2861ca5271dfc94952ad8b8e4ab2993c15f264d46b636191ac853f096414f4a4b806e292a9d7c56f275d4e462ad93908a73154c29c44e18b8e13828d5c5cb2355475e2e591d6a203154c88050bd84a642f29d2c5cd274955862ce87c0a74b159408493a4aabf13c437a555d87c2556e39e876aaab31e7c94a486386fe0a1c4318836a74b13049d255578aba48faaaac18f1599432e2ae81090b9a241c26088e1274a22e48655553890a1f2a555c3091ba927164e280771555554621c8418aa9f1a843b554c3a672530c141554d85b20cbaaa5c3a3082955266d3814b1c9d551e2ba8573075555163e88b3c9227108c489554180ea5502aa1c5db22712b1e03d8ac6aa83108c0ef544f85b2513a335c7470e9e19aaa9fc01b0042125c098854aa47f22e48468109044a088c2cf923eaa7b06dc1125481a90228242108a0caa4b11f4a92915aaa7306d40fa542b8d9a54e256fc04928552ad656f826d156954ee037815b86fe056aa9cc6c50d1154de37c8512a5e715c497955358e4654a2a99c7070a5554c62b98768aa5f0e8c9ec540f84ba503a450c1212a51205e40b88a08c3b18742bd552d80de07d2a95c29d06e554a6277854ca91f15bc32284ef27d2523a8c7c645231d12be257858ca097191427793e920961c0c37e915caa4f13bc97a5525853a0de20eec10903ba167c29f552389de4ac2a90c4850e51547e03791e4a74b20dc84688bf11c24e9429d551d8c8a4fa48ae45ef8f8a1f1c386846f274e088c2f785f70c9a48ac29e548fa7ce523aa8dc4ef27d21914261926322ba1c0c253904aa2bb1a2483c915caa3317bc326551789da28060848a00a74f20dc84688bf11c24e9a133c4ef04cd5456264854eaa27130ca7651598b6607048ac551189921702a87c47103fa488222ac455044d543602784e8a24b44fc89252498b56492256dc2a115b6009aa85c18b0afd542605e80f88a0314048814593a26e164c2ec90b8996332c43e3550789de4d7aa82c6a315c5540ea8189f708562822a81c42d085e2a32a80c02f0d2209a2a7fc17d29fb01340d8530386c6057c1944589809e16228b3c7830902459c1cc87cb08a608249818410a9f716a42a554f98d5612ea874c4ef283d225e1c390e90511214644b8850a0ab11f482a4e038336380aa7bc0fd02dd52de2f381a3296d53d612e8259083552fe1cc94bea9e709dc19454f1856e28e2a77c25d04b6114aa76c1210e4e153a441c883086153ae3838332a9d3191427793e727d241e430c935f0541136e260855309b5539e1bb94e580ca0aa2a71c7c519ba44928cfc1bb08e2467aa70c6a30d4244d28e8c1bb08e2470c14391d0a9bf47048ef54dd808e06aa561c5ad0b5610541cc8ae115862a3255cc26d05b22ae2a6dc47715cd4a162769284a9b3) (ReplayFast.packedGroup 6 0x1932346d595026d128eb4e868d05e2128c7634e698d3a4a0a251c4a30d1a0bc477b8e690d1a0bc417486ab00a2429c28b8283055a0eb41ec8ef31cd63bc40ba82cb058e350476b81d5005a270c02c87f11026020c0ca84d10aee53e2251c68d05e25a742518ec680ff015c018868f09ae57cc0a3807e89473b8c734868d05fa0bc437b968105d21a7c28b80310d1e01249409685075a0f647798e6b1dfa3bc40ea857902ea1be42514ee38d1a0bc4771969f1a813b8eb4e868d05e23b1a76ac5dd226939a634682f105f63bd2346d4c32d3a3b1476a8ee90d1e1a342688e690dee0ba4b4196a52d01240e01d89029cd33bbc1f2803b1cd13b56b4e8ec505d23b546448d3e9dab3b94b4e8ec505d2429c76a969d1d8a014417486ab05060eb485382ad0d1a134402c96a11cd200b40ea80830fe2270c77183d92985270e0ba89c2ad435a7476282e90d56145ca61cee7060e3b82777c3e507ce39a4777890307ce3bbc2bc83d91dc62414772468dad3a3b1437b96831dc25a041838ee7102e0ba4b4e8ec51dc20c1c773868d0d3e145a346c2ad05d25a7476286f72d065a040248ee1060e3b9cb508d3f1cd200b43468ee9217253e428f857729860eb41ec8ee31dca05d40ea81951026270c76ac2c71da91a3601682e92d3a3b1437b96832d02012477083071dce5a14777868d0af25a8c77289051dc60f64b52c69f25015a8e174969d1d8a1bdcb41968100923b841838ee72d0a3bbc37c851cad435a74762969f85d23222b4ec30305ee3b82b4dc0a52d3300540784b8f82ea2e3ab4bc579006e241447f56958eea0eaab49d6931d8a0c2c773569385f20bd476656918cfa1daa510c50b0af22882b47c2ef1dcd5a366e182ed1b795a2e17486a50e155a2633e870aad0f0ba407b568587ce4ce2b41d68306120bf477056839dda0bbc77d56819b7e37241788dbca08b026c822567fa53a4102b3ec23f222159ee0d290c8a563177c97e92b0acf33b5c76382b31a815996b3292aca73301449cc5061a0c2185c5b55677849a09240df925eaceb01dc2ad8154ace7074c2e0567181aa1be4288562383761dcc23a96228a7f13042ad853e8b2f22ec45e906b10fa165c2bf566f89da505a8dec777237959b63e88b0498b7326464b83fd18b559ae64f87b3196d59a624191f4ac730df4b1c5667831647a2b32c8c5117248a2b31c77724e1488e31885d70ebe30bc34e9222acc318a4a8551ef831247bc1084a7181a652dc4038a70acbf1d7caa1565d8906497ab2dc03f014a596600a80f2acaf18a40c58212acab156c8da56538e261f02b28c62d01a65242b27d08d259508ce10281bf047608ca0c3c1bf0476061ab26c5e92341592e12095f0ac93134424e85611b8e4a9c78e53238ba21d2499151e187024782b23c09703e9591608396428b1f1d7c2c7564388ee088ab20c181232158fe0379104a57707f40698557257558f6a5b8826a72703449c9563b8eaa1d6c897563981a20572ac3c09b03e9534e08e931ea96706f48914fe39fc618543028d6129a649340bd958701ca52cc8cb56378b7613a27f1c6150c0a12a407585269ebf3d7c7c882af1fc502fe0df80bea8af1aa4a2b441184ba09642085635840a1e7c24384588f9b123c09787cd0c26185c2a885bd047158ce2af8a988be720dc45f88350c82130408685f30a8158c63bd85e90f2e1a6caad562faa8e40dc3a08618a0df0284837435b86fe0d6ab16d33d2c570ca40b45629817203cab13c3b12019589612e825b08b9588e9c88226ac43030c09a561f9b7e04fc6a0407f914a1fe403f50aba156037a4d5c647135501860e08060a97b52f430c561d85fa3cca4ebc9d70e922782b0dd407166a1d4458154cd8d2a5332b0cc25904b60dd28acc1bd22b1547e0c0951eac2f1c8c94a511788fe445aab8c77b1b1548ae91485cd0c3e48aa902d571268248147d755719e923dac1788f38a8c741fc8e94203840608c2485d5711216518ab0ac3d11ea5584e1dd8c1ca007400c1da83cb1ea9400e7ae83bf200513862b0849d09c1584638c92b0a60313042ad81092601474e31491d2ac1f08ec901560d847a57c2b05c77b08295826474921f008206c2b03c467298d4d1e2609346ac0b55f429d5603836207d2915d22b0c99166e419883711a222fc2cd8540aafb190445e88c1102220ecabe4ad395a61a22b00c32f07ca0cb205fc23d0bc602fcabb511f847a178c88f8652a22b1dec88a55ff80d60a9aafec77724ed57ee84e879b252902fe05f8232abf30e6422e55f78b6616940fa53358e061a2293fc5cd0982156493f864c8bd718c48aa85eaa347072c50fc233234608e21abc38510d221341ab447988f22402442c7770f95197632e8665110a09aa4f4c35f0d6e422a4e2c5710ae61834307933487a70f4c7388f19079a3c1a1e9c3d31cde0f1c73a43d3878a0f4c78749b39366271403d807513d126ce4d98a1eabeb1a7425d55f38a06135c24f55f18bc645a2a60c859214621cca6055ef8dc20b5aaf6c6b72bd157ae3838528abd31d4c15480690b81579e3928376abcb0a1c71755e3989a266aaf0c4e52b7d577e57795dd8faa2bc2aedc18709210d661ac89e2abb3156c59655d7802a0034053500b8632322274fcef5055e3b721dcc3b92016575c1e883b71d3d0ee6aec83b91ede0f047aa43b98772))))) (q (q (q (ReplayFast.packedGroup 6 0x9144cd467b848a267cb6f899a848b267c122867b2ab25cda33dc98f0da626944c9870d24561b4c4c543558b9a48a445c972a848b267c122896f124d09164cf82450c9625bc4968249182e006c4b78021125a04cc4c98013004a19ec4978bab17ae0aac717867f0b7e25dc1aa895b050e1b544ab4355932625dc497801b12de0084099867b055638bc4c1855d22fe4e9c386957506a919fe4c9892d125e006c4b78021026619ec5d58bd7055638bc33f8c430e5e38ec47883558aba1c4c1aa8967274a26a2497c10912b124b6b8c973692570604a964245933e252c12295fd0fa224e2122c9930aba5ae449b8a9911c242340098025035624ac4b7864b0042006c099892d048a0424aab81fd1c4e11bc51e8191036a06ec49791151261252e4cf896512de258c325894b12a30934888494b93265ae44b1894b2bfa26124a5c5cf0aba192c4a9864d11ca207c470863d00260094010801b037225b44a8894b0ad61304afe88cf0ee625524b6c5cf2d4a25b40c5897f2bfa1f444d6496d837255048a986d512d92596369899e92c725bc325899312a65ae436985cf0aba1934470908d002600940d5864b048a006c0528963036e28f486581fd1295258e4b1893d12ca01dc69245ed8f5217b2692c18b1a49300631a8c0092df25bc60bd73712f31ddc424496fae72264c24a8021003604ec60b95eb02d21b543e88e7b12f2259c4b7810d06f6393a60bd73d2e72192c24a80130cf619cc00d91c7048e0aac60b86d52bd65cec13f8f8712d55cf60109739003604ec4c986d32e76258471b810d12ed5cee4c9855913155ce6afe97378fa2268a978c1b703fa4bc2b5ac62303fa157408493a703ba5ad2b9ad2ef02695cce24a84990c6a149a7d9cfc91f660bfc79f4959821625628bec23b037e45f2b98c5e7135549ee27685530c5a531c06b927aabd703b4af5572f8f9e268ab96c6330cad5c4611f8d9099cf2d0c6738c2ea75b12540098499004218cc826921b0bae4a84292870701e112362468b6b039657120adc10b02b526b624a818103165c444d64e7b8ab226a636989a8984f309c9d683b5077e39eab95c8e11dc5168648b85a10f814ee62e685592d8130960b48c2527715ca636980a6ae4f16dc3cb5615983a5c94b0a9002ae4b30741e39002a5334a6496549858fa22612b91c3c91dfd5c863e8895492a718843178952ae3708f4b8d571f91622314286971d8f5a15eab8dc6330ca9411611d9044ae3306fc6215717915a136ab5cc495002600942ed86352d7244d2771c5551dc55c563a290b0ad6f1254009802516865adc617571383fa44cc8e657118bb61d7c2c841cfa38e49dc0e7570f8ebe5bbab86c5dd0b194bce324820525e55bbe2ee96ee984f4eb461383b3077a3d929fbc6430bc24fdaad2c2cb2b495c2e03d8d2eae131dec32481cb27ed419e2e3875120cd182630786090b814fce37593f29bd31d24b664dd39ba637a417b8e0ea7874f0c326570780f647eab80c109100e46da59fd7012a8a2cfab82c5d5085a4262b81c70d0e655c063ea8b3aadff4e5cad1541781aa18ac54c8c0511c617dc45994168fbb1c143ee54cd87965332aaec6a92ab95bf6116836328b15bee31e84ed11a65b9a687c1411a1d4dee05b937b26cd514639c94510ec54f860d8800b27c137d66fa8dd305d637a28f6c4c1093a13b426d91ed0a755be645b850eadef0f9ca1256f59a921eb46a54ddf9bbe37d41588dce91e31f444bc425184a21abc47856f38e0e1cca903c4c1093a01ec90355f99aaa0adc796530fa61e0b32822c1bf2089549e0979526a093465410294990f3e41242fe95f908d95bc63bf83a508295bbe0d28590addb0694b2f503f837e08ec81f56eb8ebe4322b74c0fd232929c62ab8a70adcf22c428956e5837e40fa8a0c047228206aa26fc0770ba206dc26f56e38982062c48452078c52174c9039666adc3346c8708e20adbf08fc92356dd8f3214e63b984730a7148e60e5877b24715b6e0fe9066ac470424b1156d9a72220442fa8a3cac7b07f4b1e9190a2a7174c8a956d7891a50e2b67c8cf118a528a95dc62b09da155ca5b80d3257622c4b6756d5836e46aa043c62b010d5b4e3a49468a6734e5c99c519b8c52466ab68c46f29f156362dd877524c940168028acb95965632043c5c7093a154c2608086ad9f1ec428956cd83fa18e2110c1fd0ada41fc11056cb8eea476ab64c4f70a993e2e7cd8f2b077e3e2aad8cf2b077a3e2aa8cc73d2b614e9608493a52aae54627c3cf311fce3e541578f609e633e1c7a682b51e613e1e15882bb1f0d5b1e64480fea26344c40ec49138372244ab62cd691aba0abc6a95113a2260dda93ac04124e95b0e05b9032ad83188c0fe929923855afe38b86f4ad7b026c12456bb8e8a31eab5cc58d2d6f1d7c0d441cf803600940e793f6a68f15649a355c388e2570ab5ac21f11c25ace2cc864ca5c71ddc44292e30f8d5ac623896a0ad5f3e14726834d1f5d5ab624e9100ad570dac5fa56a9809e12dab53c241248d55b60fe85cb2ad95a962e781daad4706e4aa0548f8c6a523ab50c62f08ca562ab4ec1fd23f95a0e03d818b220d5a0634d87632b2b19e436d556b80f213824e7c563139d138631284e0a9f318a4ab5530183fa4c02a61c62d257542660fe81b721313bc62d5904c9ddf180c94a4ee38c3e) (q (ReplayFast.packedGroup 6 0xa4421888905623eb464989a507f21e3421949a5980626940008029107a437c642845f04be3eb42ba857319aa31f41d583f7008215bcabc4fad800200a441e90df134a210c642830b19aa31f444883e317ba11a6107846887c715bc2ba804107c606c266ac45f0c22183c1c7845a990b32046428c02886b1e2421a4c8596ca2f7421c8c7d07fa23f25b2c56f0aea0104abc49a58052020c643803d108a1fdc41e90df05620a142b78b5700b222345b2807d17ba07444d281ad07d20f6c649927d18f92696065825f19020c2c1948cd4911b052c63c408381062e2c01a82b119162234022804f16ae2f7402c814d16c922366458b8b108a1fdc2b793e52bea2d5c26880591f59020e42287f7056215bc02593e52bea2d5c268802f00b2020c4d281d1109755bc5ee402980520ac42b78c8480030ac4142856f0b6216cc20c95af0002212c41f888d190b1a5c3488c87191a0a5c5c593fb060231e2446c001109620fc2d885b3050a1064ad78029ab8e00a4017803916ae2f74ac78c02800316c42d98285083256bc6428401056215bc44690df107a0004147865b2b8e00f40178c8727ca2d5a000c56f00020164ae38b570d2e4f9464355af875a0ec4aa38c7c911b321420082b1111a57cc145488dab5e320464284010562198c4468c7d072a001cb02488d990a223464784010b6216cc1428419056215cc2ba825d07560f6c1ee8bdd19261cc4ae68c8d108a228cae59605851257ce19f8c78ab9715bc02d8059176a2d5c9f294d1190e2e2c285851cab5f1844307845f08b1534601f85710aea02dca68558f8ade15d4abcc1e9035555be2b7857529b9555e5f581d516cd55065f481d516c554fe5f081d516b150de2d2943696cb0acc01783c903aa2d94ae35537847605b2a96c2ed1c2d376e6ed952d1bce0bec6fb552d86220bf47d74ddb9bfe3ed417c8fee9b9b3734180830905de3d026e6cdcd1bb60bac6f84dcd85e20c0c6e6552586020c246255521a172515c89a550b8796589aa75c6a12b09538e2848cf2967f1e243e78b3ea99b242c21c8c26a2ef171c8bb4347868e2cf2a5dc5bb0f861522a51c7810efa1f72a49c6010a91150e32285af0a86186296bc0c10261483e2b08d8ca0072cd4741c7cf166d383e3e78b289c1738347058e0e9217242c741920f1cfa0f2c75a4c1da5ae400c60e547d964e1f545924e0b8a06382aa2ec017003a04c296bd6132c293a0e485920f07860f1c74150c789a24b5a610c289218e23ba51cc6e3069e28e486382d4889b11346104fad829a02024e6c77f139937ee0be81aa9b6336c46fd4df59bea3eb47a382ef1e6d3eb618082f51f592b561028ad4a8231d24a5153fd8f3e54821a9c3532b951e462e487908afb00f42be49678c56259a9fbc0c12df94fc63ce96be939f187c4e753a58b96599a2f5c5d70bd54d8634795f2a6030424abc4e4f85fa393a4c1c2f113052e3e15f94cc87830f045c752f382be517294cc5cb2cc14a4e27a961092071a4c481526d8086563a915c7392b5d38be24c8e2e8a8b18342a24cf5864a33d2063c0c7292546b6063956ea29f18d48a74c15982a00928c1c37d02d1457e01291aca2135864a9250cb8f3e538a63ad61918e900262498008a17b155c9364ed98c5654da73dc2092821393e37090bc9c7703b4a754e2faa7e0092045c08b2305389e318947c9b8b41fc8f34d258c464a6268cc1fd2725316614e8418988706ec1104c17807e4ad25d5c7a1252526b655589a9866605a24d2c1d5010515f634b857d049d264e1b693fc930b1a4481a4983867602d462c497dacf225fc4be8ec292ff0adc15a96c4895f18d4257497d85763b6a4bbc66f2d2125be790850b1e3925b634893f092cf155cb374965877a5c8a4b1c86b0711256e7618ed907623b6a497ca7f0e922a0a3e6c72d0f99091604d9104839f06c401381c1218500960e78789189a073c122894712b6266c91a89352e0a25f43c480130d06009433987630356265c3a496cd231a117c213892e92b7266c4c98245128e178cb258927257641344c749558b9215ac31e84c12d9d254e2f18242929706ec276810d098217442a996048f0f109c8c64245848a266c4b0878712961e7c5b54787839e25843c3895512a52566009801b014a00840798935131e251c49391091315255e2df927692ab06d449a8983128e109c8b189970c624bcc3cf972e92a72584010801b1296121c8b0925f047e5cd24a5d72f039d1e1e4b08649039e1e240df894b12a6178c8fb878692a709144cd494b92c2091424391f5133524e63b881b9119d24de89a83eb0b1924c6a5d94a92a321632497d15f130519eeb3b9360848b1f540e7420ba45222ec459862d09da18f424e96652206082c28741cf8cf625844cf82450bc2190c4c9892f13461ddcb31957527ee073c237870d0da606d4b53894713164c04493492f848a24c431889970ad6186c4a381fd132618f43cc8633131e13b446a88c9133e1b4c497898b2d4e2df42e39667126924c64cf924b048924be4c98927048a267c8df898f2576251a496c5cb0c5220cc83597152a1523c60fe82228d1711d43b9868b259d19fe2518efa8cf719ec4cf8245092a004c010801b237e1b4c0798927131e262c4a380d30cfe08f449a96b7014a01dc5be8d188cff249c4c780d3092a36445be8dc4848b) (ReplayFast.packedGroup 6 0x1414655843319120ba4165804304ae09441ef8bee84a3000405980cb0c2218342b885750b6216cc12886b700be2a5c61d8027082a0da4064425193f2217c37182510e6e330a128c25118d910ce12b808319f90b5612b89a50106322417482cb00861a4c000843305a927e619e8b8085ab00dc0598bf717c20cf437182d510b2217485490ad093e037426889bf827a0504053805d175110ce441843291db1cdc356c85911da1ab43ee49a591063224065832e91070b2c644849b019618342b785ff07ca0f64191852d134a220c65d8cc517ca317c64b850b0af20ad455848838b6216cc4d28417019617fc24d860d0a5a0b2c441857917ce2f845f9850b17b60ad41fe8a92934b0b2c34f82570b6216cc35b8a97187627141b584149107032c2ff849b0c1a14b42b78b23059615bc2d885b30a1632bc6698883082e31bc15a83fd1529220e165869f04ae15cc2b886b7152e1a2438d89c4886315bc59140018ade0004616843111063224ad293e506420c8c1f383e507b2321c5c58c8d192631fc5ee8c7d0d265a5a441cc7f16ae00046168431137e2f740ea85a50b6607d463c82c104ae18342b985710ade17fc34f88831716269416386b713f61a244fc83e7192615e4643928d214e1c0429549f9971610c40008c2d0c1a17fc8a890cf0646321c2968c8d0a1627e24dfc56f0aea01341f281b0934b315c02c802b18f2052c160843103aa01f43f889a5137e31f41d989c2937f15cc2ba85b10b6655441d549a598f20b042188001185a0eb41ec89c318f9220e0008c2d0d3e2d5c63c82c10862012419088170506145c16383ad07b22f7462b8c7d03aa270c1fe8882911b13f49464431800230b4218884b07c2324c3d78c809117119c0b4488987f6222c47e484b8c1e184422d476984da05a234ac7e904c9198e15a83fd152110d60b194428867183c308940488630004616856f0aea53f46408431171631fc5ee83c5041e2922218c001185a56940008c2d009231fc2b7857516ae10c40d78bdd03aa0f1450444318ade15d42d985a52c050a2626880aa84cb0d0ca7840838d6210ca01cc5790a162b72014cb3f068d000663f825f0002315c12c80290072320463c82ff05761adc0418843107e2224433826507060cd42188bb50692323c14484338ae615c434c923088631adc42a908b07f20b242188b5703a207545ee956f2c55099663c8433176a01941328335070910ce0a48c8a84cb1adc15382ab05920fe45ab8431029607440ea884b1715020e63c82bb0072320417f802904c60994041869119190a261958168810715bc01e8035190e0a5c5c54039980631e415d80290002315c2b780830512017c5b2803f02ca2f7401c843505d20c0c07b8c8d09fa0a5c643869704d221144518433093d10d60008c57057615bc21a82c927ca2a1c64383270afa32342818c8a886b000462b805f007e0594219c4d10592029a144c08318f20aec0148b57051200bc2b782e90606323414b8c8719161a5c26b8269108a228c3fb849f065a13f45da816101ed0a265ab802f057600a40008c5704b215c42ba8263108a1fdc144832d176a019405b8027008e2f740ea8662865b015c0a2808085132d5c2b784d1065a2f7402395f505110cb65ab802f00520aec13188450fee075434a82898512321a041cc790576020c014800118ae15bc5c580350602098c41e8845107e437c85687f710ce0cb45ab814b086613441448c870d3a57d425a804f09fa2f7406e81d5000a01f2219c14b2b3a02140408bb503aa001c5ee83e907b6324c63e95cf07f2215419a8382865b1adc63c8b8b0602096412f85730ae20b2454387dd0659020e014800118ae020c5ee843316ae10d463c82bb0ade0b24547818b146110d62198b5701062f7401c80290002315c2b9856f18f20aec16493e518762a3c64383f90d2e15e41348c9310861a6c44484350ed110ce0418bdd0052000462b82590ae615c42b785b30b4a01bc15f81d503ea282c2198c932b9a15e44228c870fee1adc34e8c790d2a1a244468b8b02960c0404289fd09a21c048b6488d98f2097c6468303065a27f234ac56f009657d426886639916054404244338052020c5ee81d5057e00e40008c5729d63234a80884511461fdc2198b8b0cc62ed402b89a500f9198e64682590ae215d403280b7004e012c6439361191510cea758c8d04be032c187828b865a05a2041c0290ade06b40e88575036201045ab82bf009e321c34b805b171600d413488450fee31e40a58289010900a61d683cb0052324a02dc0472b3d00a634d95848003000401483c30762320421c8c7c80530ac42b78029108a1fdc02d86970d221a546438c8d19260a5c9f28b8b16ae00d402c888d010201f426881d50b122f7202dc2b1005221143fb8083190e00f42198b8b00b60ff463e825d137e53445ab805905160a1412f8662937f0ac40148bb50002016c1fe8c7d0872320441f886718f20bfc1a08384934b051463c405b88662e2c0148083190e00f442287f7107a437c3f4800105620a1412f805b16ae01645ab8c870516198e63c82cd16ae321c2d785a5191613a426b8151137d0a2e09e80810513135c645405b934a31e4642828b0512198c003805b072a2ed463e825d29a132161a08bb525e608b460149a5866a0a2c14486af00b6323c1b78bb48867))) (q (ReplayFast.packedGroup 6 0x199e17780b3198e317c61a89f9055e33aa168c2ef01660eb41688c4f187230a419e89f90d5e2164426839108723102168c2ef006a0b4441e865f0cce098a168c2ef016642cc4fc8c73066e0b42191c2510d5a0c8c17780b3075a1c043fd885f07ba342c66c885b18a5217e17780b319d2333461e885b93f2426c32f47fb87c20f64676470184a21ab41918259059e15cc2b8856f0ff60f6435b82c70d3e0b544e2868919be4a3438090a68ff71d141fb82ef0e6f11ac0b4432385de02cc16783ad198e32f44fc8859214632ec32f8c3507ce332412c86b7058e1a7c16a89c519820c8c85346ad8d6e184422f82cf075a183c356845b0732040c19a833d06760aac0328bce8d5b117c17780b317ee0cf44fc90b310ca09445f28399059e1844307845905de032c0b4962d04da0a941548be706d2017c5d48b49058221ba128c2cf0c22183c1c7825108be116a334c32f02d1199e1578c608ccb0b2454b465d858a2a5a23dc88d18d50f06307948884e709e40b4425185de02cc128827308f630e45f38ccd18c20f9c19b8cd907824364168447b84a20bbc05983ad006a11ec0ba8be684e7094417780b3075a09cc5f38c39006605d423dc65d29820b5a139c25117ce097c128838f05de02cc019817504e6430442d89f908f6335a139c17500660e3c17780b3059e094c06583ad07820e5c47e86690cca0b5c42c87df00aa199c356826d04e63334b428cd88d5b0b3c1fc80550c22183c151836908b9199e12c86110c1a15c42ba80c9004e0e4e13b816884a30e3c17780b3059e094c06583ad0c2218342b8857504a21ab441e865f072600cc0ba847b07820e5c47e86690cca0fe41fe83fb05ae21643ef80550a2e096435e821b05560aa4064836b004e09cc620447b84a621dc860885b2bde0b5c16886dd0cce0cd419b87e700aa11ec6328c29086631ba23dc5730ae2096435e82a70d1209d41f986a118950e4e1d682ef01660944356883d0cbe15cc2b88be917b2095c1f383932182216caf782d705a22fcc36e83370d4a2f6c35e868887272fe439b83ad05de02cc356886524fa0e4c23d8bdb07f22fac10d96ab17520ab419d886e8d5b42cc86f82d705a24c84332833707260e5c1fc81751752086c5ed425184a20bbc05983ad17ee33a40ba86ad189e197c41e90b321be0b5c33283968d5b0bbc05985730ae2095c1f38d0b0782430442d95ef05ae0b4468286dd066e1a9434486b718e5094617780b3059e032c1d6860d0ade17fc19e89f910b242cc851887310ca09445f4865f17b20f9c5fc82d524fa2fb45ed928d27ca0b1c3fd852a8cbf00d415d826284a321cc85182ef0166094c1d6803302ea0f0447e839707f20ff41fd865f0cd209ac3ef805504a20ab464a851798ca31dc1f38c2884a321bc1288bad185231041b4885484a30944163826d04e63194b428c7684a32a1c64a827718ca5bdc63b41978d3e1844307825105aa065c163826d0d5a145ca0246ad993215bc2d885b30b4a07d44418be12a7e0f642bc8c5b082e283a0cbc2d504a20004059869f04a61ab4174827f009a16942d981f50d2600dc24983ad0ade2d6464c888317c207541ec857913f6325c0ba89052ba2240c4098073032d1ab616a825100021a7c42f86ad04fe01342d285b303ea15bc64c8be12a7e4292356c25701061a4c24980b304a615cc2b8832319661b8c44183df192e1cdc35682d69107326464f856f0b6616940fa8be12a7e15e410789f090bf094416a80cb0bfe126c306852d0ade16cc2d2885f03ea2f8464c8caf2a7e288242fc25105aa217c065960090bf1a7c2d985a504fe01340fa843117c2212e06585ff09361834296856f0af2281456e81d50a16334a218c0cb0bfe126c306852d0ade2dc401c8b4885ab094424d80cb0d3e0004306856f0bfe0bbc16a852d1096217c5b8850b086209fc56e804d0af22d22218cb710a16032c2ff849b0c1a14b4b0084311691217e065800105de1a4c2b785b30b4a052c42f960103ea220c16088a517e615e40ea89fa914b0bbc01b80b30a161b848574883819617fc24d860d0a5a334c5f3850b086315e4218485f819617fc24d860d0a5a15bc13f8a87009a0b045f3803919a5212e000826d10330bbc0b448038f662d8a16ac00105de1da412b808300020bbc1288693092602cc34f82530ae615c416a880317ce335c02683df0dc627e413f88ed1975200e128800105de095c04182d50ff602cc40188190296212c1ef93ef17ed212e12882570106000416a82ef0ff6212a40cc6110c1e50145a4480384ae1a7c2b9857105820ad45a48b53009a1adc3ee827e8ff70f941918be716920b0454342d585de1d142bc82d508670c8c0b442d58b4a16cc0c081f505de02cc1d6856f07e20b54107890d146e27c42198b5f19ae052c4fc90bb01b110ce2b782c12aae0ad42118b530812294a16ac5a50b6607d42b78ccd16c6550416089fa84a3000405983ad04ae010c64482cb05d2220c4d2808304a20b54219850519c206662bc8037000202cc2b7820f0332229448184d1100603643fd90b313f233f2401ca37027a0dfc0538c91148d066605988031032217c438819913f2308c5e7889b83a210d2219c0370166147444d88a52166200c4fc80df041e33a216ac037193e083c16a90ab0a390b562828caa84a32694349849305aa) (q (ReplayFast.packedGroup 6 0x17fc0c9860d070614b401c80df0ade0b8c1658c8905d2020c6728be919d2337c347810f0a1623dc18c8ab1110e062c66683ad0c1e16c43e28ab50f9e10da041c2e30196064c1c180b1010611ec28e40b199120ba41658043019617fc0c9860d070614b401c80df0632083c5fb8bf317da2f54347810f006e23dc47c90a9215a127c26889bf138203740b180b117510b8e06585ff032618341c1852d0072037c171830508f22d245b48b71041e142c18c44798196064c1c184790a2e14763d88cf28a2f032c1c1808308f7142c67d4479860a032c2ff81930c1a0e0c296803901be0c641078bf717e60c745f6868f021d0c76015814b11e623e43f687e9215a21b413280dd070e2f6c0588335058e1adc8458ba8863328d41368a3e85c733945b18be919d2337c184814b00561a3c285810f11ee23e485487f5215a23fc06e80e1000a062c03e41938d3e001c00080cb0c1a17fc37582e306321b1c85385270e1505d60ea83fd13fd00e6003800102ea064c1358038832f0c740b4403980720abc15a8c38832700e415782b5187205d401c82b7056a037c003800104b6032c30685710aea17fc0c98be719ae334c5af8033041e0d0c0218c89070614b4668868f0a16043c52188f905b642b4013887100ba2efa0c9c039056e0ad4003800116be333418a8c8882eb00e415a830919a60ba401c82b7055e0ad41568c39278e2d7a01cc039055a001c0008bdb02ea097c0c982e9060a0c248538c650a2e31bc635843f0dd61a9462f8a4b18c1064e0ba80cb0c1a15bc2ff8479032e00e423c8c6f02ea097c5ed803301be31cc15680cb075a18342ff8c6b0a5a1a3c285810f11ee23e48548815215a147428b8c77041e0f8443880e1147e317c5d8814b04ee064c5a9889b17fd11e60ba8007000209ae18c816882eb00e461482bb18c1043e36f90f680730ab406f800700020eb42b7826b006600e44f486b70646549408782bb057a2d7c9f28cd311be05d44228bcf19ee42b405881410a1603720bac56f27ca0eb434888df0dbe211c3f686fb0a163342087c6b70646549415689e90ade313c5d6810f11f2312c36f8479188a4f940ba447984aa0e4634786fa8647096c2b985710645043e0a080b10066096c2b98571215a228c0878c4504aa147406e8c532a4a1a84375868884ab1414623410f900a0d240a080b10ade4f945a78057021e14dc6234175969e0b0461c403984d60ab4003800104b6032c306856f0bfe1adc17181750722197402f825506ba0aa416d95c9214e1aa4296847919ca33b466f8309007111e62d885b3086310fc20a439182ea001c00086b705c60ab41c8847916c62dc45bc83150612429c2188b6888f305d41c8800700021adc171826b055a16cc2d282c1199a0c548538cd903ea334c668830910950e461f38b63058233320bac00700021adc171826b055a037c12d80cb075a18342ff8305041e05d41c883e10d52572412a8b7516e22d745af888913d20e0c5b38b450a5a2da41ae83490a16290a1c8c30505c6096c13995c904aa2dc43d98b7884ab15c42ba8043173905d617182ad05820e4410783050066032c1f08cbb04aa05d44f48383177e11e466843918722336223cc0b100ae21c4249912a87231ecc66943838c1a15bc2ff819685c7096c2b985710dd61a94344426b8d6e0eb4003800104d60b8c5a482c117cd0b8e12d85710aea010c32e805f05c6009a135c2ad04b615cc2b8856f02062f6418082bd169227a435b93e517522fb405881410d2e09ac42290ad01ba0654191c6eb239d0b561b08a9685a342b443b4251a21600a20ccc31502d1037e06f800700021bc412d85730ae21ac434f8688832f14ac946419597e6142c5f640df800e0004378825b01be10fc04283f281bf001c00086f104b60fdc042c5730ae24b72003c08505de0b3c06580df07b2001c1454103806a00cc5ec40df85de0b3c06580070cd1020e28294e2800f021412e8083000d036619b8382810b001c12882ef059e032c5f28085197a083c06c81690652095c04140d99986032c30685ff198a0cbc2958be2810b0bbc01982cf0166021461a80df108a42b42b780d91986053c06e84fd0a123314a8280110105037e1d6865f1975036616780b305de021461a8033075a330434b826b108a42b406f80d901b9037e2828cc2810b0f9c65d8cc9010a065c6604085806615bc94690b709fa134406c80dd0ffe1fd406f8b5d0582075404240df8ade4f9206cc14f1985001e12882ef01660eb42b7832305a203641ec83e7198e2f9462f8cbb19920cf437189f900661abc15a8859147211e4426881516ba2eec1c88a8b197e001c6058163045a090c0e881950af24f9466040d98646094417780b301b2331c62f833d13f242cc4328cbb056a0e1206cc2d106460bbc05982cf075a15bc1f0881904da09dc356810317ce335c6308cd90066083c4fc885910ba2134856826501b2037c5af814f09fa06649468cd082070c8c16886ad075a0b545fb8c73066e040a16ac32305a21ab41f082ef01660b3c2b789f910ba42b43808bdb18ee00cc10782d508f6037a380c2ef06460b44356833d01660eb415a93ef029e040c5f746ad87c20bbc05982cf0ade31946748ced199a0ad451c8b6305aa4f9466f466799b215e466842d18646094417782cf01960eb433382d12c55) (ReplayFast.packedGroup 6 0x1edcab24c5b81da553262bc0e523d5313e0978024988f41e489689bf0d1131168a285c0988303441084c358ab21b4c58c4c2d81a230b247ec8eb101e23f2616c3811bed255e4ab916091071e7c44144df8ab6137a441c2050c92121c93b88831aed30a62f08b6e9847552cb044c0386d2422a2c9cc030b25302e063844c881f10342078aca980742e449b4593a72e5484a12859297ef178c11e81bf03e12fce319918e8a87019c2d786190a8658825f7c71f2a29199e02495a28717199c1c589ee97d7120c393937297cf2a4420f89f697cb56c47424be3943a1f4450c4bddaaca2cca5edc5091c150d365ed8e4b069a3e0a5edc33706763902444d6c512fe0af479542f591123f0c6e982f51ec52f6636a8028979f540c5814bbf951e4ea25a7cb4f055e0acc5d44bbb8c0a116a5dacbb517760bfc1808e1a97774f447f94bb59ede3d441828ddc971715bc9b7950897073ecc5c582f317052e2e5c58f68976319c4aca4bad8016005407c4ba99ad60bcc6b143499f9a0d247234b4589322d125cecadd06e52e2e7d982ed1e992e0e7e482eb1fd92e065c08b8305e60bfc7704b839d8e0bb47624b819d9a3b9c5bac2eb1de92da624b84990a9200925b3c16916cb48145b28b6705da0c1c7a04b679e9e0bec7994b65a40a4d04186940895272a4c0b447e3873e1f8a521c0bb14852d8e2a485fd0e4e46b42a54b5f8d8e1a225aec62522ed2d6656e873296af1c5c3994b538d621cca5a7cb4f1efe0bac7c24b4f85fe0bcc7bd4b45892e152c0124b3f8f7e3aca56ec727004a0d9256ac011004606aca074ab5803e33fa558c63d28d92abe2af8d2495533edc5548e1b05de3f3a554c30505da37ca54acaa9152a3a42554d44d152b2a541e283b31fb12a5674983af1d1d2a4e6ed8a93152a0bbca964a9595263f2c1828df095270c1c18482f11bd52a3e00e800f01f12a2e1a08f7e950f0f347694a53802e002c0d84a4ba53a41d2523c0470092309a521c03f01f128fe2518eec85ef373417b48a5a67244d217bc8a505ee0c3cb0e42f79b9e0bdc6f34a3b8bd21d148ab4a398d661b6a51bca3714723a441de8fd694730f241d88e8e946f3d1c74e8e76946b007400780f09463531c82f8ee2945f00349d84a21876a30d2507c1e9008206a2505c1c32c1528163549280940712742af8ad893ff012cafa49fd82a20514aa449fb8cda49624f8c2d902d11cae39587812aa5271e0db85cf1a49270e00e93ce879f0f3c7838ecd079239c21e7c9c31d960f3c73749c387860f1473343d1a296270c1e883c71d95270e78783c31da527067678f0b07623c0a4dfc3a10e8526966e292ce92df180c3e2490da0d64a62482c79f196111562a4854b0e1a03f422a87c0920756b49f048fd81a2478247cc49b0c3923b60fa81ef037e0922473c807101a423447396b3043d237e0c09538914b37347a78fb505ea37fa44dcacb082d224617391ad04121862446c1fd08250bf644688911e760bf46eb4891861e0bdc6f6488d9c3e3dc417a8fd09113374c17e830f1e6d221e05e8b6c910716c4970487790ee220c7ef83b11ea1220e1e583b51e8921de7f48f47077e3f5a439c1cb09124a7a438c5b10dda4512437cc2f242e4322436c23d1705217e83192ac90bb121c56a485b8d1e00dc24f484f818204d2426c84d0292054468e484d9a82051c718484b9df2351c0a58dc6908f27dc54884271549211612d84492739210e2ed85c0903318d490a481592de371a409c2f1028a0cec4c18805a18a0e1a3ffc761226d1e763cd879d225e4db23fdcd890f5a36123f6d2b500164d9a380c8270b32593a36fc00b24e51ab638380ed0a55064ea2b81928cd317148fe429985321062333c1910312285a32fc00d24b515c63ea8a1a8a3b2ccc28bc7d5166911ee3ea8b1088f32c0c3ea8b0088d3176c18e44378ea25b321c8c7d514bd0e2e0c78a5c86c710b40c7874d1d510d5e214970a863b1a7434d9134863316ec3e54315801e029a171c623120d098e34d90b084ab48d40d641958bae43d20c9d0cf0d52564a0bac04d2b45040e99e816881bf0cac9028168816317a48ab408388fa445201cc483253d00ce2d885b30829001e0ba83ad007200cc08180830162098c41f886701be001c000819317ee0e2c1c689c717d604f40a58ba916924fdc5ea4193875a00e40198103010602c4131883f10ce210c44880df000e00044e3846919d22f0c1c5838d19b604f40a58b6327ee304a0bac0830e6d043e3618028816300cc04180b10e6e032c4d440b18066037c5ec80830072001c00083230d6e30a40cb8c3d041e02c46278343145e183c2d887c514761efc1ab8c4106c62eb2058c6c70645020e01981030072037c0038001060254945ec8c4f064602c462286c7010502c619186b7185215bc9f28b4f0296099402c884f0fee01f40ea8c3881070c8c065849b04aa18342d785ff0b4a1b148858549188e149c5598aaf0ab22aa2019c03901be001c00080cb075a18342d985ff0b4a064c1c1852d01060c5421f83e7191207d40198309150e0b1c0588bf716922fb40ca86df063a0e42058c5b10b66105c0588b69198233440ba8c6a816315bc2858add140615e433381d516f100ce2d285b303ea032c1c1856f17e62dc46798cc51a0e334c019857903aa57444fd8813058e270c63740838196)))) (q (q (ReplayFast.packedGroup 6 0x1492990c1ad28354c7693e8836a50b4a145a15275a63611622f5d2750bd54c662ab963ca17b07f485e4cb996d232e25f5c12f17d54c3e2ab94b69f5b125c7d64dc58f3e371242dc50b10b526fe3d089be982f057c60b530587c250d297ec6292749181e0189360895f177425745458c0e1512979c71d0e2e1c8c0128688926352fc49852e78ac6505a824c47f20914b862bb964895b753bc56d52dd8ef2563295fcb692bf545662dc91589273175449c420b8aa6082a833c46520cd4abe2a993229a3318bc68c4d0fa632587c0a28d0ea4cb1e1493252ab817a52e294ecd6107d2162a1b2d07906ca52b294bcd23173949962dd877f24c9082610484f322b949f645f91a2a4e755f48d147c9891e1ca20cfc48f0e4a4df40cf87c8a4b70f6c1ee90c8a4b301dc2ad815ca4830e7c87f5231833a54ba66dc71319b548760df92aea433471c0144cc18e320b8466052058c8a1e14a8851ed89e63584252819d139524ae0a9892b042147ae391957529461cca8d1c4ed23453eb633986831f592d7eb1286cf16bd46ce12689568f3b1e7c8d9419f834e067c94e4551892e12642a847298f3a1ca28f0c2431b213bb677682a117e5473e1208d90a38b11bcb3151bb8dea557c3009219226d444e56e91129bff0b646ff51a38aa646d2895c75f225545f66368168895f068c257517788a64d4c22c472d891651e4208872ca2af11bcac5512ba35e44aa8a5c72d2aa544f609792fd25e9410ead69042a25f08f46c84f45840a19247a24873913600942ed877b037e11fc20a83a3083215bc32485c1232a081444d887321ea2b2c04c929086b71c4c1ad4f458ef63d12895d6ed034a5c3c9ed9104a1f715bc8a7863515a741e456950f7821646ea87ac19d03464a72255c4ab0b2143b62af8ac6a1b34f045eb90c2a18b06749ec50c18c5e5c1a5bacee71d9a2dd40b450bb84b2096c1b84e8f8c523a3a857c70702d1417e24d905e99ef33dc32950ad8b8e154c8f64c6babd6487463550ab8c6654ca852d2970336026ca6495a9266605bc84dc02526d541d631e92aaa0bf13ac2924eef9dde0fba801c4eb08a931ce36a963118e53f66b5e91e498e71b0c0e1877b082a105c23e8c729faf38ecaf586d3216d3f4637e8528886310ec2184fcf882e56147594fc3a28a4baa7dbc7790eea1f7262dc70718b512d636584b49f6b3acc20c4b5588d62d527d9c0d310bd3eb656e8499260a00927d3c23d248d3deeaf581689ee3158403c93be9ec7064442fc85f04213d3e8d78e829e8b46542a185c09e83047c0c34f3ba0023e0a360c1bf0c9217a411d8c630d8208049944f339d66105a795c1d9029a595a26ec4bf09b92d561368b551ddf47141f640838386020a776c12d29953ace2e08d232bfd3a76235944e990f0814241931c913704bc66b46c1837e17a43bd8c8711d258248be857502fa226a304c2a103860e647018417004e2a5c16f86c10c12116a747d0ed2559308e0e1877b222a308a09cc7730c7e4b3c0dd813898bf1dec0e18c5e9d0708142418a1e9cef13042a988b9248139c6391907c93a3171c4e84e41847a480a70fc5ab0b7e561a6ffd4e7283924262608553121137ce0508aca9be30684b234ded847e41826f3c5770ea2506a6edc6332429329e0e58ca69baf18a48b590fb27491f3682183aa846f123c11b923b004a292a11bc48f0f9a04bc2df82369ba7393489e8fae8f97121c6bb47c98f961f242df95c49b9f123c1bb4dcda4ee121c2df925e9b8b121c102845c9957155c6554d89807e575c079407f9af6404c807901100fe39521adc10b06b534961958667065d347600b81bd25912d9e1958b669a17191c9e08bd721410bde17b828a9a0b1cc4777924a8bdf04342ac85ee8e5b1cb4012912e99ff450c94a4cfd80de4c3a67dc1812c7d33de3028230995b18dc6564cf38e5a554a674c48f23e9100e6748b3515da33cc53f8e830a3a285c0db81fd0baa42048e38b2b161a4bc42388771084e20cc41a91d1266e20a446b887d154206041c5840315fe0e3c67b8b2319f6581c0b44cfb88d609b4b5d83f499ef4204595921b209a2c642d585f30e1a55d2679c51d200633a45768b35132e265450b90811656121c4ab91c7120a08fc58689e1021633ac3668b1899d718f42ea934b0ab6130440d88b9271e24e2477c6e1212a23ba674d2ef2005336e085853e99af06fcb2e4cd5890e19ea668c23f29a5331e102835188fe468a189c3510625330e1578f68904b20944574cc189ea1bd265fc2871f4d32f69cd832a9967155c7304cb180165962655c0d30c5a13b4a5b96e6993315843fe4c978c26185422b4c93ad464bdc4894c8fade605a2646c1090982156c95f4c8b884a47424ffc52513fe14aa643c64927822f5cb264c7398e6005c1534c85a7ca57aa640c14b1de530d661a8a5c98c34b9cb224c35986a318263ec12f004a120c2358c7d29de4a7263fc6fd266931f6235870718f303bca0c4c738bd21b0c36a8c7298c3318428b4c6d8e0e31b2630cc6114fd31b663695eb01da10eca584c5fac62105261acc350a2e25e4ab24c358a2e317c61a4c73854e2a5c0059602986b5594b31955908de1c3439181fd161a2bb45959221021a30d49d34c6dabd6433c71d45518aa20092635d0b71c751c26344870929093186afe956498bf317c8e38b3698bf) (q (ReplayFast.packedGroup 6 0x552c479890196a65784612852928f923cea97954b16a61cccaf095cb19e21344174831711e60ad48088fbd2026403c370868f0a063c1c37d824d03d223dc75090a9224d23ce678831705d2134433380432cce3fbc7f68feb1f5e1a3c28186e10df623cc47b90b32152240424f8e4d007602dca218e930336272cb85cc1519695c1e6b58fed1bee0534a9f554bae0e0adcaa557079ad60ae47f0552faa5e3e1479682bb1f1d54beb7e952f1e915bf615882af1fc10acea9682b31e9151c602c9470adef0ae480953259bc6382415c8d1684fb09f413d866f26495bb62ed85e5216d437630190dcadcf0e2c50452a58c0a4a92b67cae9050e2c22b5fc1bf04715af6612947cad771f5459356b99efe3ef415c8d64ad6f191c02186d300c15ace369958cad4b0044079569ba38e43ba815cf9f1f920d3c81550d7abe6435ab4bc065109d5a4655f88852b2959f6a9f95d9acfa1594aec567d962e157458d4d879aca59f46c34c458d9617a4622509fa13e38f2b42d6851b0d3d5674c8f55076639f274cc3b107923a62b44d5030852286aa46ce191bc60d3c6f54c25a91a40a46128e16ac6f16acb1b430f9cb6368c1878e3cad0b359484f8d20acfb0d3c6af48438ade210a612c50520490cc61988c24acf300a4abb86cb0da612e4a46d48d0a12140c70956778bae164ab39c2471de90ace1598d6a925724ac6fb566f828e39320f6c1ed03ce1702b33c25704b6037ab30cf151e22140c78956498cce5922b2cc2571f85593e00a800d0151206685c8819216d5926ad2816aabdf095c60a87230eee191c36586d3213a24142b996492c5642dcaf7564984ae305438e909d0e2e2a4cafc8cdd0ccd57beaf785292c7b18dc605562b8eaa35f2b13c723018e598c225879f04b61c7438b86470d964274ae8915d0eaa18daaabd5cd2aad0c7631a831cac432904519837f136d587e2a98a5aac3b4d3c4a9904cac2b3e7c2818f9cac27460c1c08a88ac232c3c58092ff1665582eac6849d17b9581659696038fa22cc2b00c9d513b24bfc4d855ff937238d2afcc257225a5192972cbcd17ba56342b092e4abe71924b3955ef862e4be2ae8c723004a1c7438b9171108a2412ad7d5af2bbd573e0b0946ca00b1c8c012871d0e2e191c9799171228615cc8024a8b9516391c19b8e4295170cec54555cd82a2052c70a55cb8d621a7c36d55c993ce57163e789e49ca338f472883bd1c5156c6a848d8302923482ad7d53f06fe5652ad4d0e5082d56762848fecab2b2a8c357c7d515490a36357828cab271db42d4904cab1f0124028852ca8e300ac0405439a28651c2245c48b28715636ab18b1aab0f0b848a25579800e2e4aabbcb290fa22c921c8c39114c155be91a928caaaf345c0a780feaa9b553468b81411a41554653087cf14c52a4e1978a92a04f135c813554d828a052c6d14061814e02ac2f48060aa970ad46bd554185823e3a875c77d0f89092e116824a97d333b466f857917d10996132834321d554fe4f295398faa278a72ecd651b0a260c690434986920cf419d8e5caa5f0ad47ae552dabf20af41578d5eaa4b059477a552189a212e2a88d0291ed60544017808109a2135c7349024aa1305440a28e58aa0b058476e550184b641e2a7ecf2d1f0a0c0c7d054f18f5a3fcaa73c89f093d0b5635882c905a9449e01d849ea213148c28d844d210640d460b8378a06b1a6412d908300be30ec81a803f0542442281ac2c913d123ee02f86b718762a5c05380a309c6139c0e185c10efe2d62330c1490682449c1c388fb0cc12b465478cb893f327e400190348afb140c2be40e1806e053c2828ad101c1036e0a6850501b5538e3519282a9b729e4a6d8b1ea9a72c3c57782871545532e3919558a99341ac5ae54c1964a2ccc24e8b1aa96f2cec23a8b0ea96300fca2154ad8216296aa51d41f02421c9c2a794898c0249125e5c9b1142201e44fb49b993722f2c083810d13bd26e64dd8a7d021629ca4daca45137204344da4a45820e04245225485936e042452d505f94c21d2452e4a0189da280262ecc5d14f517ee2b592fd20be17ea500c64111a220cc45d8a00a8f326ec0698a7aa8db128c78a544f86023b3291cc03f2d353d162f081cb247259f47a2544d968e3acaa1ac6712d11506ea618b2aa8333dac1d89008a82f05f49d4540995f6127457c53fb81a2035c4ee5093a1262b2282ccb3120b22c7a9fbc2db06ee2d6c1b852ab8ade4aaa9f7ca9d29862a7a9f0d4c3165d4f4621e844108294f3e9e389bd00f6276a9e3c07700ea2a6a9d8c9e700ea2a9a93ad07924e94ebe3bf83a521c54e9608591a298b3034c54e47858f0a316214cc7850531462e54b816a840307141008a1e9fb317747ec918aa73b35ac7f684d71fd54e6e1388168a71f17442f94af5820e042457a537da5de00a29b9c025023e2d12495cd6b027e3932428c20500711c56068892a8dc71b8c02c86af069e0a3614688510e294b4e17482eb05de3b349698dc2a6db305c05b930905994dae07b8635275d4cce0069332a6c303b40b8472f89de1cba9a9c6290c5a2c8a9a0d4c3164502fe2448411017d4ce6835849b25f94cde87096a917ed313e0c58e8e817f55dc62780be9de3220c7789276852b0a545ce4b5596aa05a299ac23f12ad4a2e9458acaa66713cc9505329890e1b3c482532398fe) (ReplayFast.packedGroup 6 0x330c7cf40f581ea0ca41598375000a1c1c7ab42b3856654b47c240f586ea0dcc0b4933d091a02dc02e9327007e03d4a9181330da6123c014448d85662d3c79640df82c2037a1a9c33d070a21a443290a3216627e21a4c73928250d067f88faf1c9a3fb429b835285ab0d246e940df80ca08b4a29407f8d7e5392002c0050e661af412c807f058e1b5436b86cf135a037c43a86f11a6e00a43918c15281640144829171108a169416a80ed1816160431b42d58e6601fc36a8029000a1f646e6872304920d0203fc733000a264c03f8a9305aa5a6c0b5881880ff001439989930d7a096403f87250e2e30545d78b95152e5a6c005806b091a037cad1869f22864bcc88685732bf2572cb9882472ce605bcad7407f8e66001446c807f06c221d437890ef175e2d340348bab0ae61dfc75988578f2a00a203fc8d9000a1ccc4c980df19e2199c03f8b9510ae03b401486d32ae24a0cabb8b772c16269a42bc00500fe1ccc35e8a97132600a455f8bcd0da656c4ac680791ad501fe06f8667012633c4174804911b20014399899304b20cd438d8add0e4e15cc34188fb027a03b40148abf2aee1b4c8a292832b1a4dd403f805f187649b49fa81c322bd01fe42b807b058201fa47dc5730cce024c024800504b22f3447d892bab623b746b548f38d3e0b1c13f800b009a479464a481990322f3246cc6cb0051215e6b588571cb91f668e3821a8e531e4c05844b980165a62078d53f2bf62f3206ec7290051001600286d511e50016479800501ba0b2c4d640dd800a00fc0788fa11f0a23cc15682cb0d9e1b5c79694fd0d2205a406e813d01da490c25c803d1f39037607888f3000a0b2c06f80bb0dae00fcb3380f32bc600a49b2967d1f3d00160788d5f1f423e1447982ad11b226b46f1814b061200ac36b8f8f02d20e34136886910ce1fd43ec892b01ba1eb4002947d1f4601f4294884103aa3a1a495c4fd0a1642e47ce48d991e603c46af8f85059a23647cf81512a0a54fa46cc0f11f423e1447982ad1c86204c7bf80bb062e30fa40cd54d12551f0e0b2935a8c0f0754758458381760c5c984457d8b9a2aba1c1d40b0f8903c647986d501e226b447982cb11e615f436b80f1135a2a4cb3386cf0c0e05ac29490dd018212541c180512bea2064399817100520d9c35d8647120a1f0cae8822d0b06433409d460781e223cc36b89ad21725af22bec8f301e215f2146c059051915f64d682cb0daa5c1caab953e81e323cc07886d7184a03b42be90b9062e0ba409e82ad0daa0b2c399896b02c23bd41c6886910ce42a446c896d1e2a181c19b8fbc8c0f3f1c3038fc892db36146b28d8101fe1b8434785030df525ae612857d062e23cc36a8ca10e6519865458f5c8afb03c461280ed05d223cc36b813d055a39a4330815f0afa0e3443490a321521fd44b580592a2225b47b486071ecd19860788c2501da23cc36b8e690daa0ba433081652cc251f2330c6d71cd204f4156857d071a21a485187f512d60164a88896d1c7a3da47b385030cc125ae4b58d548afb3fbc7a48d6b1fda3fac26b857c984b23cc36a8c2511e61b540b480f10e66573c650ca8b1f7930963998c2525f130fe61f873286831c946e695fe81e3599c47986cf0daa1b5c1a0804901e20c5c65080b701e6578c014940b26ca59f480a87251f923fb419b95dea02b1f14aaf9170994323cc02480f1062e1b546504fbd80521c94aef4f5d86ea577a078c6d526da03c405d8ca180522a2ca3795de868323cc36b86d52cce037c05d8ca126b6578c01493652cfa1ccc01487251fda577cadb83411cb13b76b378fec99430b34479496b849e3602479cca11dba23cc4b5873295172a2cb57496b8d961b4cb338aa312d63d7454d89bd0156159455f902919c23c4c3d6877725e64284b5b81e9205a1cf47408a8c9583010ca1249c993921f545604edd91e632843998edd1ebb25ac55f87252bde26b406f92f91c76589a76ec6cb0da6599c551896b137a2a6c2b28f13157e3fb46c1824925c608b4a844ac18f9e2b02650c8f32b29272e0b28f148f271e4c3ca914900c1240617480f091e7328447989cb1eba569434f80431f423b745498de30e663e7c378850912021b4c7de8529092a5bb4b2c4fbd962a2c94b3c855929ad3b760b28edc9ebb26b479681651d3d32864e58c679f0a55046af4c3fa6e2309639280289397552c47996fd13960ad47ae90131912319c48095a51912404c61287ad20293096b3387570ebe4f946428c3f1849319e174813d062e057c7de8a8b1caa215c4c149cbadfa3d247f79667139653c4ad28c890eae1d7c64295251bee5674612d577131e42724e5d525120123cea9788f3184a357c0218c6718ca3e844e586d300c21e4c65049cbaa5e23cc6128d5f1f42272c743945719431eb47d149cb99120ba434f8fa112020c5c7bf8b530dc2578436d8f9d2c2a134434789ca984b23ccaa08f84939700eca7386fa91e754bcb3388f32a96272c61282b50086569436980ab014e17a400d805d1c122dbc72a814117993096549954b2cce327c65080430d3e322436980a700c2006cac349cb91e654bcaa59667184a010c678869f0cce1b4c18b93270156029c54585e900362dbc4e58fc2984b599c64f8ca1008633c434f86d3062e4c9c05380612d5e006c3bb914513972ddc38d837491e7))) (q (ReplayFast.packedGroup 6 0xa4e01495e312090716163802080d3008403482d505262ee2034c92b00d20714a9f440d8cda30fa1a0c70501ed0b560348021000a1cc416a953f125630ec245802885ab0014398855105261a6401086b700d2096436981c500be02ac61d896b0162010c01f962d0dd60d74344873d14150716002892b0042096439885512bf601a45e64073985a35aa034c069169e2d14149802104b2001435b8699172a50e40348005169e071484182d516ed01a65a78b45038a0a4c0108259000a1adc34c806928ee450c64a87c5001600543be87dd18fe03e2034c02925de0cd45a78b45000a0a4c0e28cf5004209643698abf00d20a6c0399035007e05949fa83770152103447480b10b120d0422881690a0e1afc20790e915a1114638380e32aee430cb054341a01e3fac15d8f6680e711440b7829b0da6563435b825900e605a41a086eb0dfa1ba45c19577283e123a1a0c77b0da61a645a286890e1615cca9480e501d6315c26790e5074e31148a6824680e70cd409e870701d20c7ca418341273a01cc6bd82bb1aa901a65a2813d19ea2afc61d84510d6e0aa403480550ea61a6412c8341175a1bf463f91450ae6210c2e08c4527961e545f183f7121659b4b08434185d20c7c1a0838910ca42ccb4282bd16e50716149802110022d3c2a882930042096400281c528ee2dd44e4890506ba58b413f8c47808605aa61fc6770e15272633686a5055258b400a89c896eb2d3c01080050e0a154412c81c50dfe45c43e286b722851b7636e8d16838b07140b48b4f0aa2008412c80050d6e1a640b5816d00be322461d962d12da2e1c37589cd00521c2c3699529099e07b46638246838b00140148b4f0aa2008412c8fb70da61c1cabb8293157e1bfc38286b70fba05acb1593db2c16071480782bb1ece49b4ad285e91f85200635b918a85272dd45a78b450042096400282c70d321b5436b8293100230fa149c6d50d321bf41498028987f05a40028b830d32008435b825900521c2c48291430f8a1ba4a5d947d091f123c2af8555162d30b66b282eb1aa9309658d87d516392dd600286ff0e0a2d3c5a2802104b20a4c5ec4b739eda427c79c43bd9aaa34c41de8d74969f1cc40024b3f8ae61e6c19487c6955f05b464d816a93f328642138b0e9143503c89643298c8e1132030c061065222824d3c0d323dd2066021828087070bbc70a4021800a1cc401041c5903237da07ac1c52b6901861c18da2804303d400280210d4a0f04030402180c203d4002802101820f0438289c88043008400280f500c2096c375855111b31a641494021800a0084382806101ea0f061e095592bc50f06375825b11b1008600280f500c21bac12d89c9004202ec06089a7078257ecaca43c180420f0432382b30d3245c40b687c50f36450ca1586b503da593a4e4d2ef03c1269e0b4800501ea0184977955921065654a9f83811392228672681431fd9123659f8eaa870737dc0a48e1480c303d4030800516d200a434c86eb04b61b543619145188e4f5a194c14f02823962030c0290706001407a86eb04b61b0c19188fb16e60ca4030848d063e1c1c9ed95772ba614144e4448d800a2dcc375825b0d322da48a286c306461b4c36a870b2212123404880890bd2228400e80c1197205b426781ec9143096c8bc81e111423472246c48d02c6091cb2789a703c10186369958d0d322da48a286d500c200fc4fc87072aee15845e649f996d205a45d38c2d01e127266fb8de3055e37524d3c48306f125b661e8c9f06022e4a1c1c2b3070623ee36a8abe87070b341c14133826623ec7f695cd1b0523ee0a6814f1ad50e0e15989c8826737dcae68d1680fb107c03e40f581ea04cc12b92bf01ea0e0c021813304ae001465a88fb00ba1b5436986c31912569405487dd1f6e1d5c8ed496b8daa5ca247dca8b06ea2dda1c1c133000a03d435282570daa1b0c5b48cff07062afa40ccfeb0a0a3fb2371d579193d1b761778d648cc336d470985791c350e0eaa58c66869f0bbc723428daaae2062099c00501ea00a40998b690cc20ab43db86a504ae0b2c14983830dba1bfc0b4834f0dc60bbc7bf8fcd051a3592371ce191bc637ac3718d168cc303d412b8029000a1a945b486610266012419280b705261bf407c438387063e12099c00501ea00a435295e304ae04cc37f88d9a2e255d2099c0f5000a565467a86a502d209fc0218132903335ac6fb814d1fd90d3e1a7948d05de2062099d54b2d724c941778f8481eb03d436a813290eb58b40768b7490333dfc1a18fcc826704ccb1680f5000a00a433081610b031a640028b7516d21bfc14989990faa2672247cb1b0aa62cb21c1cfaf1fe21b8c6b5413381ea1b54002813307061c1caef953f23060d3a1c1c1332c5a577ca9f8a8b1eae16041a74133903258b407a800502661bf438187072bc64f4c149413381ea20641b9962d06ea001424795e302661c1437f80b72d4a0a4e8b88382826702dcad9829302661a64a05870b0f8a16ec931481997b203d235fcc3d193e0bac00045819b0e05448154537ad26370a246ce9f1d9903d607a8abf2ab2565207ac0f505662da429b848d1516057cb16453796d203d4246834f2b5e0dfc5e689252bf50d3e7c28faf069e3fc2246cb772bbe25d4afd40f581ea4bbc55f40f586e60dd415980f52606057c08143299fda) (q (ReplayFast.packedGroup 6 0x15dc0c596e69aeb1be493d4d5faaa20f042f8845f1c1e5724b25923500fe1f3c50e8749230a5b344628a8511724b149ca823f0cae2cc458f91690c0a468c2d692cc86c706b43b383629947062c97e906311b510b62608ca2878317c422f842d078248d459e87990c7e2984593862d166a15acb068a83298607f459791e7134a209c4168b11211a234c406964509d62bc459a8b270bc6257497a8b1d01fa3ecca8f9376878310b43e783c11a1b48d459b43c18be22ca422f83c12c1a2a121e0ca630bc6530c0fe910b0c022cc406991e7105620b4464880d28220f0458f947300de02844ae80fd02a62a9c1bf8af299ff034c41388b1042251fcb284cc796462bec4468a7a998707f44d24cb5a882439a633cc2f2192126c0c08c6709b510b665a8a1b0be22c9c22f8a6101a6330c2358b03085a062458e82110ca220ac31888c91a1201fa661cca116eb05a45938a6101a626744cf8a1b027a190c0c58fb304222c7441685df0ca2246445b85ff0c02180c302824316ea414495884c3252608ac11685fd0b8250ac39f845c885b034c5818189042220b4406882b103e174c03b915326ee076c8f781b701fa2c448ca842c996b24e42f8845f0f9e554459480d3185a328691a807e95871dec0e1841694d713042e8864103761dc4b6c92548be34b4482685e10be2286c2f88a6b209a16ac2d2934f047e18cc90d89ef13ea28440fe8939238e1e7c42492712aea2834503846f087a1c340dd877124424e3c8c78a1492731f3c50e45f194d641342f0934f047e48d422f89390be2288c530961b2d9a2a0a49cca6b209a178491a85f114460eb449c4a238806299a49cd04d0bc216ac9a7823f08be24e4938846f14c253e45414939a09a17849a7823f2436117c5308b1d167a2a0c47994f900f611bc23b847515862c422f8cca121023284535904d0bc2170c2d585a5269e08fc91a86332436190c22f91c70f3e2124938957508de10f4386861909d601fc2b58a2329f246148c08a7914fa29dc46285f1098224e2511ca231482296c5128a5114ae043426087712afa1502650ca6b209a17849a7823f246a117c03f874919365b34aa84c9b8f9e2a12640ca1d0f9e286a535d1bf14d507760ee87bf247d033e5838af9163206e420f80ce98cf47040eb4a4f8f9e293a479c1fd036e23ca616c18b042220ac464918494d729ac9a7904d048616ac93b4a6b8c8618cc535904d0b4a564c8bd82430b52415c095812f27921bb49d68c67134230b2633ca6b2b264eb43218633209a16948bd82430b52415c095812f27921bb46168c458f9e2672616c4ef20961a74a8e4a6ba46a01fc9a782432436117c5358a6313ce2cf450e8b1f166218a43a49181230a062c03b855b0982475c2fb88c5037222e458996e90a7529ae91a807f269e090c826921b2aa257243e78a1b163a2cbc0c5855b188a2c7403b845f08d630b40b48a6b16213116b0d8767035a3afa61fc1b9149530b623f8399288d2dd65938967165d2dce248845c969f017c0544ad1a0ea2312535c1b901a2292e2e5818b226208424f5c18103165bac59b49c99612108c54e49938b96062c0ec48f38b96466c0c5913090eb463c5974801a1764fdc013458f8c62163a3f3c10914ed134e24d84bf09a613a458e47d9a90240f23cac1d113d6108c588442d950610b453a47299c4a364c0a58ffe8e23350c6408dc08dbb586c990418f949a27cc0c78de68d7f2874335c5891509187e91d8a4a8b1306dc0fe8629031644cc8b54581a53a2c7a245c18b276a45aa228c39d0829037611e80dc81cf13cc07390aa87831d24a508b5d0936521c58f43538c4a5ab216ac7e70e2219aa0e2c149029e3432099c14d1b3903c64f5884681bb178c900407f88062972039c9e5163a15845934069a7ba2bc2010c4d10db50016010806900ca03745d78073004201a406e806504b20d7c1b480052c5a29ac0af94d129624c9c2f3807f005251dc98b85bf28c101fe0af94b104b2534401f8a6b038a070c3944005804201a406e807306d20014078947700fe4c5a078c6a518e21bfc021944900ca09640148cb527ea3f0a039c02100d203740328baf004201a406e899304b200141af8369026633d41a9848b00525a4465a86d32b1a0b541e0816900e601e407843c1800a01a4010835f06d204cc06e8cf506a6264c245969105aa00a4369877b196a0a7412c87070fba55dca7183c100510b5601486d32b1a0584090921f10ea55dc2478be300f6360a099c02100d203744c9835309160b540998bcc878358ac97242d586a6008403480dd1326122c1af962d053a00a43bd83692d22048422886d31b16563485b83c102d20b5403d8be30bd223ca1e0ccb5004209641e0800488a301a40908353004203744c9848b06be58b414e80290ef632d412c80052756433c1e0c7070fba55dc01486d32c56103c247902286a701a401080dd038b019464a40df8c3e43b206ec6d501ba0084034806504b200140e28451078258b4a2993670052578c391925126ca5b5ca7182ab0cda19dc9d1870b01be0ba41568ecd1dce3bd478b8f110d2e0d4a228c1c50daa03740348021000a0f04b1680b702c200a42c0806508a2086a1e0d3f30e0a00a43ec83c088a34184391813a881f582cabb42d58dba35aa06ec06900420db41b486d504b2001434c8b6901b9) (ReplayFast.packedGroup 6 0x117c91a8b3705920fcc3698b1f086e592c4f34437893a2a140fe845f23ce158441688b72ce21cda1f9ca8503fa178450e86bf13d65b347478745163e1e5c3bd86d91626108c55342c98be208940678b290782117cb6f923513ce2cdcb068a1d03163ecc6c98b1e819f033c11282c908be17c431783c107e6592c91a8d9322da10dc50b8a7f16322bfc0c481b703fa174c988807b0bf110de22a84db1b0207f47478a11086e2be226dc1ad13ea29d43a884da88ab2bec53d8a13086e2c8a1f9c5f108be143c6e98455246a31cc1f944558da615dc63986d108aa26ea368c4550da2064453a46d19f66115453c4511a8362782287c6d3162a2bec53d81fd20ce0e5a10cc8cb119a22dc417850f0bee0862067d60d059214441e096df044a17c422f8d930da2033c2f886d108be48d43a747b5a2e633fa3a7cb0d15fe285c4f08b19083e01dc4d340cf9b0215dcb008fb314222be43a880ce8da32bec5098b0925fe0e5a288c3c12dbe089423685f108be47dc36886d30a221d3c8878aff142e27844d98aa101a610a48f7474f88fe072c3bd94f50bc25c248fb91952dbe190c2bb8d81035a45b43a78d8b227a48148858eb30c06106c1d287dd19821b2c344474f81562d245f693cf093a2842288c9dd162a2bec5098a9d00ee10a4a8b8397a46a2c8a164c22507820b241cb960d0b1e17c422f96a70da60fcc3a787b508ab1e640fe856b0c7e14443b981bb08ea269496789db106620d42e38ab1220620444ef84eb097e1152288c1fd13b22c1c06991e7093a1584415882d119222dc5ae87ad0a211ed62f896a70da6117c2c783f30e9e18bcb5389bb0da629e42b085f128f2163c62e845f1f6606043da874516ba232c46488b724ce22d23dad6a713761b4c53c85610b1e317436a91af14d2441403c8d892dc11d3e2b5863f0c5e277458a8b0914f6171c3cc8773259e06ec0fe8475027220cc9c884bf11a2400c5904397859208941e083970bc217c422f910b246a1804369874f13ea28345098a11142e1e640fe92cf0b8e15ac345883302721c3455884bf0a9228523a7c74f14fe2c6458681b7259e174c36a88351542207c21194668e9f062c3a787b503721d1c53c91ab08461b5453447b594ee361c583474f961229ec3a3c47529f10fce53f89e11646330c5864397859217c411283c12dbe48d46c983971362284c06986d51422284c4d88561142e127405589f700f2346c9538d8c872f48d4b6f85f10bc2117c1cb8b2313c22c3458c83f30bf31b5455043f38ba606e43b9863f2d46324c40d881d15da20a489e91e7165617d48b94397831648d41d685f108be1b5405593cf22da0fcc1ed83e5279e062c1cb85f91f66494c4de842313b117e64ed8b0701a630fa1cbc18b0c5e2c244e491e31ae6354c3a3874f072d0fce6978d3513921274583842315350e5e8fd81d703fe20741cb882921be084441e93fb18a10b261e085e10ef61e5c1ee83e907e6070c8f284170592017c35b8083054d0fce1e0822507e617c43bd85e10f2e374c1ee87452ae2190c88586d30daa17fc30085f9126624d44fa8a171426284497581fd16ba021c4628a15211a528c38c94151e6517e6ab885e10ef617c4369916d221617fc22f879707d2374c36a83dd0e8a190c26d8b23132e29fc4ca8b1925d617e459594a324c616f479945f983fa117c6ba873689b718bc94c96cd031618e44648a7b14f231742fc891510be3aec28487b487e70f043bd85e10f2e0f743bd81cb082a12242f086430daa3ccc2ff910a844b298c1e082250be22964b5396df246a27bc5128a5d036e172c1f98a510da6295c24e86d51466108c03d81df09b62904286d4a314b5077e211807b12264bdc0ef44dd89da13042a988cf116214321f9c5e10daa28cc1f98a4908524a3a1f9c77b0b96250c4a386d325d61e5c52b8745093a2d7403d80871196296c45684dd24c50d4e2e38352844b298c4db8de319460f044f787991c3218fc2f082250da648d48858a5714ba17fc300856b0b8e0fcc5248e3d14ca1d445288b5d0ee606ec4628917119e1f0425f947a87e7295c91a8a5d093a15842f085f11abe0fcc23a8a50844b38642f0864314b6521470e86d314ae4b1c460883b1c7a296c112957b036a06ec3898a51148202c43bd847d0d961064ac28aca9c7b11bc23a8a51221e317a70ec46b0da605a452b896721a24b1a70cc8dd248d357e05881c31c320fa4b1f4a65ac62299462f43f388d603dc0b480d51c3a388421c96a925724a341f94a658bc2190c3bd81c30daa357a412c5610aae299226dc5d3104a136a6f1cde3136d38663bd87971bd71d142704de383a2328c1e08dd31bc637ac91a8a5c9bd7292497f8a510da228cc03a8de78852545a6f1c5f108d603dc0b480d50da6295c2b08077246a5b8424e8a5c9bab120c1bb4dd38486491a368c77b0bc2438c3cb84430da24c34ac286311e89364e36983c09b171dec2e0806722bd357e23e8f32994717c452c43c19abe0f04269d23516690f06aa88d5f078227942f88b272c96286c22f85770b96328c58e939509a62a0cb0d96db1605328e0c58ca3258a334459780692cc9328e74781fd1505134e2e5856b1abe554459e863f0be22c9c1e089e508be4e542ef8a8303fa53e40db88f323361ef4235806f104e233c0b484d31945361e0fe8e8e9b03)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x288c0c094c70ade2c9c31a929d044e2c744828559087a21d21a2cb391436279412691c7162206e41a2895715050d160fe8d19104e20a484688e3159228f417180fd165e39c458e43198faa0ba431780cf13320c641a28a81209227e40678a810f3e0ba43db92d51b9a569c0b08dc507b237d21a2c0cf1432117c10e81fd048e471c9778b0f15de543c41988351052207c10b9121019601bc0b8431994321e7c3db824d13c64b540fe8d19104e20ac846881f269a2b24a1d846f01fa2bd45968e712b022c6c9a58b0e8627176425542c981ae07f4a638827105a4234430934d15920d1418942278c6a5312111c72306324c520c7c74d23c503de3018c8c819f063c06780f72102117c113964b06c60e5c11182c9246a0ffa164c1d10592592c84084130e9e598c4bc846f137207f48e9907f11e1104eb259081150629f44dd955912f21b543868a7314d20dfcac44223872e089c1b180cf2c9642040c785f11642277453d8b27021207f4b31955912f21b54237870d15d22a748e3822310c62c221cbc0f7044e0d8c067964b031e42042f8845f072e104c1ff920d083e42048e392ef1372136c4ef89db13b2274c2e884c1234606ec3b888ce89b707f4a6191e716162baca118826883f48348408a7d137629e467f88b923464bbc4dc4413a46a331a1cbc0f7044e0d8c067964b03a2063c2f8845f0aee331c164819123722334417888d28f208421b1ce41019d089e07b818f019e117c1cb862d06c6104c91a82271446285c53f8aff22ae598a113c18f082648d41b1839701ee033c840845f083e1784b31897908de471c8ea874509b627d41648a15141a281c0fe81bb021a518c11344dbad9a29d497f8a76883f2a0c50d961b2d99104e1b18397031e033c07b879f0be2190c5b584131436107c3ec8a230bae18c4906971125562c744f285eb1a29104eafe80ce86c71e246508789072e063c07b80cf08be107c1b181fd1bd2104c1644363819e063c07b8789083e29d41b189f4883f15dc6c0879f16d61f6436e439781ee033c0c785f115f6284c1cb8b270eee598c23796a124ee29ea1cbc5f114260e5c07b85f115f60d8e3c4836281ef03dc39b436383a215dc1b140f781ee1f32164d081059228241e0d64b13a903de1e0818f09b6035c17480cf210217c422f92ef0a22107cb258e4101ee04dc4dc874b0df236a4682874fa7c2279220fc933083e286a288c3c103a248d42888a23132a107a288c1d1019e4bbc1e084db05d242040c785f108be062c288874b03fa5b3446d8745104e42c48468b2f25e22bc2288d3350a211d2e4af841f15051446afe8b7513c90ffe2888a7e87831d2c0c784db019e420422f874f07820ffcb2592350a210ffe91a8a168783136c3a5874f019e4bbc3cf91c7031e035c17490810be2190c22f83c114ee29f44fa8a7f0ee218f42f1964b0c62496c9068b8b137604dc4dc8d9f1b4229e45bd83ff0f1e1ed23a7c0cf25de471c3c4818f01ae0ba484085f108be15dc3a7821d0df21d24412964b01ee04dc4dc8da9196a36aa412c1fd0c5a281c50a8a0d021a11c40dd9313044d1d3e97782e921020f0453e89f52c9603dc4dd8137137222b21e0ce41266a37343e58a15136203f4386855707811d2e0e8878909b6063c22f923500fe035c61644db831e033c2f8898d083e471c5938b0909b6284c3a5839689b74bbc574964b1c82277453d84db22fd1d2e8e391651611107e0679081004a30a20c7c74b0e9e033c8e393352c9648d40c785e12496475430d874514a2292441281bb13de107c9358a5c904b29fc97f89ec831f06b48e38825207a063c5334825a38e20923a5c9b70e96245c2f880cf0f3e42049778a59122a26d40dd8a6114b61ddc4944915819e1d3c2f88915144924a62769426922f033c8e38a50922b471c72095fd110640f44f98a4d14aa18c40dc928f14451d2e3a589b6904b1e24524948107161b723a5c74f019e471c3c485f121024bbc52c8825026e28945228a4914a2296c520877103761d2c2ab8471122a295c2e884c12afa4b1a48ad20d0ece3992412c0cf25de42043a7879f12ae08f493b8487040a1f2c3be962525e61b3ca8196211fce1b3441248cf88e255f23e6c2e908d910b624e862508591d3e46792470f9a592c3a748cf9946033c2f89081004a1f341209235119e1d3c2f08b6f22da1b5400c80111292253c4a6893f125202a424e855300f63632467c6d30e9f233c91a80cf21021d3c06791c714c2290452d89ef20be2944ae1883511ae31ea467d2ef019d1f3606790810e9e087465185f108d64bbc07b8137290a26dc52d87cd02d122b62ab8da68f9b155c06a8da68e9f1d3c923874f1b22328c067908112321f345158a2d1452289c41ec749010d204624e85531e391f364ab80ce8e9f1d3c11f8a248e9f033c3a785e12bfa24f449d8b6e8e9f17c423580f7019e471c65188dd136e27bc0b48a2514c2294406a95a71106109c6e2863107ba417c70846d181ae084493c8ed88bf307f4627450f9cee22c226dd07f1a31115610890631a1110de0fe909287e7232c2fb96f88783259c868935685932bf4a618a74844b46543e640cf844a0f042f8845f019e2ca41648b0507e62a143698b1f03fa419c68643f3960a58346868a1d03123424466882f2dbe46c44f342c9844a033c2f88b290782) (ReplayFast.packedGroup 6 0x534c5518b951f063ca415f8d5a87ff033c2f483e51332266c8d081bf03ea1b543698c3b1546575c88d8dde87cf156c4038809117220a48da85f727250dee0d985e9019e0b0c4cc899b234206fc04180ad20e65b9490095db07fe07ca041c083036706cc05682c9819e2e9a0d9c2c3015a033c22f862f14320b24587837b179a0f9c54081fd296e26943a381b3208d0f9e06780ad06f62f3416182c91432117c39b80d108a21d143af83e717b911460688649019e093450c8b0f037202b422f86d5157e108c1c0848b166615bc2ed8f4f29a6400476b437b819e0b0c50c82c9161e18bc056845f06f62a040fe94b723e61d1c823883316660604414965f042e2c9406b873686f7033c1618a1905922c3c31780ad06f61d143af8bdd0316231c209c6d515450dee06780ad0586286416487371336266436a8abf06f63a0c241811d0b7e1b0c209437b819e2c3c21186d50c9206e457794d312260dec43f882322d62ccc2b785db1e750b2606782c3143218bc056845f2ae21b4c5ee8b1b05922f3403b88f3222e2a0220fc0ab2de90b260678a19222e2a0412382c887cf062cacc92988593117c479818b00de53dc21b42c3815a033c01480ad0fa211ac0b482c3150a0b243108083015a44ac59b8a6303fa117c1f38b2901ae30142af845087cf1b0c4d189a107ce107c3ab875d06c9107e36191db0eea1b2c1b243e7962644ac59b85c50d8607f44d189a115e6543cb608833105241ac3698217163e032c2ac8b3105fa1d14896861d09363f4217ed1db0d964b72041c1c301060bf2164c0ad019e00a405687d1143a298c1618a8508be0b243a2875f2d9a2cda164c0ad0fa2117c1618a8514c62874235816907ce2c4c2e781fd0c42033c36a8aa708461afcb898b370302550c59486f921da28c44e782c9163e2cc45e6951315e50f9eab88b372d9a53e43a2846f235e4452161c2c308d61f4405680cf08be298c1f389e7005205a406889a31342380c0df82050c4244ac59b92e7165212ac47088e3083e22e44148af32726084466b889b09064a7c2fb818101fa2cc4882965501322c7a255c2e308a31b4c58f441f8bd205a406888e311d620a4407821119f605a48c196390e2a15742b280fd20b10f9e4d189a12c9a2f02161c0cf015a00a405687d1143a033c161824d22222c4c0dc8a6308d605a44f3862108be0f9c59b86d5154e108c4e78d6d0b022ca21f3c9e701a2292c03b93b10db22c7a161c0ad019e00a405687d11346268450e80cf05862cdc3af86c307ce3a0c241811d0b7e104e36589bf22250f9e05687d1222e2c4c36a8aa7084611ac361816915e60a94ad042c3815a1f4450e9117162606e4531846b02d2188406786d5154e108c6eb916b15ae208442986d3163e135c16183e715e50b0e1bd828705850f9e87685592aee43a459843e587ce0f948d78c8922090ffe02e81a112d50fa63bf845087bb1ccc3618c7e87b7033c54042fd81621dec1f483dd220a105c35b866483670604599965f164902b605682fd019e06cc59c8999133642820d9c0ad07b6342c0d943db815a06cc3bb91db22561b4c1f483ff182a42844c0895f12f225d44a18471037626241ed96c10afa15644c6822313210ffe36986d50bd206fcb8c81f303ea428411d80190022029a1edc5c5176d0f662bc8ef6868b097412d8dc4815b471c05643198ade176c75940ad868a06cc0568319019e2a045878a191546108c22f8a5f0b12363c59940ad836602b450689ef1b1e1b4c50b8a110b8a57f44fa92ef2ab2281c39196c10ab22852056c1b3068a18846c786d3015a29445198a57158e43b42ac8a5914b6088e2778222815b57f43bb845f07b25564938872308de02b458694f914ed02b661a8423037202b456b8a790ab229f21ecca6915425b449384397a082009c088824d1acd0d8e3ab910c868b1b540d94319abfa06ca17ec789036706cc39b42f58ad6189c46842278aca158c58a41b38366033c1c841b385d2033c317831905ea2ce40d98a832c1e279466a80d101fa4bbc3e58af10e1a1c8c8c18b2f0aba05649e188070b2a495a0d9c31923520bd458881bb019e2ce40fe899f133a1e7c317864708be4bbc57884712a1e0884419883b030220a4a638217164e032c1a2849b03662cd42b785dd044e44e44828759087a10ec97990db202906ce83591a916224bbc5788471037615ac2e281b305fa18721a2c99f133a14a47e8870322e21cc4aba42fd8c761d143d288d109d6088c597855905fa2c72111c723044652ecaba42fd933e267413386cd165e432c299876f0b450bd63ea83450632583c8d480cf13c60344587899b0f3e0814243962519aa0ba497789051aee569c57790070e1a1c8c6e29183165a1fb41ee83db07b2562459282270e062ccc17e82f50e9210046f243458faa0c648d480cf161e2a041a283190c5e033c9778aef03fa46a4587899b1332117ca878833106a20a443e8215042e467c0c080cb2b2a026c70f816b2aea49c4a2f843907ce09d48924345819e2a040fe89e31a32209c84691c325de2bba18cc0cf0632267c50d8345238e0d8c54182e9040a121c3cf80cf12ae49dc6e687cb2b4e1df40b087171b8a2d7c1ec95950f2a37d21b1c319238e2c4431781fd019e2ce450d85cf133e26743cf845f25de2bc4a8796c108e220cca7c90471052)) (q (ReplayFast.packedGroup 6 0x188c597855d0f6a1ebc2d1427182ba037c32581872c1e54fa0c7c7dd0e9609c20aec18f2bfa26840ae418f8f6e061e411815d8c9600a432596b30c96057406f818f1136580cb9b87d1030e279c2308cd701fa081432482e311c222e48d1833e831f1f440c389e70c962ddc16c8bdd031e107cb01418f8c960b645ee856f16ee1f440c389e72e6e037c2f481bf0c921014ac6818f0b1655dc87b837f0db22afa202c7d1030e279c32582d917ba2ddc10297370c920b8c47088b9274a0cfe19f957685b31f440c3815d13ce59b40c8875105b22b342ae9602830f192c0ae966d0fa21194002846d2e6e037c311823b208a12b40c382331e8240fc90e8c6d157e2c4c07e846f2c062ddcab29577083a0a1c0c887510aaa13b49978597118a14ec43d859f0b3a1012230c64b01be226cb01855d19ae04a407e84832cda559462f81911532238447188b910521b543618461055205a4a0e870d0a7e5aca20fd6b30c965cdc102948f2aee0b8c475880f0b0223ea16cc15d2cda037c32581912d665cdc2b28acd0e8a0bf20d0c5e9037e19248ca877b08fe48c409581250832009c18c81a32c8d057606f81bf0c9600e441297370fda0014ab287d10956380c3d187af11c641ac9978181220a057466b885105b231f47ab94f282bb00e4325800501be1fb4ab287d10f5e188c41284ab11c641ac997820f11d6203c2e28b770daa2afc3da96030da62bcc88b80df1c0600e458f856503421b542b28af316262a9c03c841f0b020dfc143816916520574a94870717ea1de47cf41a1934617a40df80fd0256049401381a11be24414a9d8aa682b701e40ad482581be20243258bcc901317a49b991a08fdb44ac01447b58aba042c1bf93c28ef3032c107852909362b621adc35b233a0b7a2d1c20f1599162e31a84a50b1612643aa93228b030dfc7b84571807231e2299c25d04ae0fba262ccbd066512b60df823b223a19242d18bd70b01107e311856511fa241a0e7c00b002e073a0c7c7790989037e06f864b031e46ca06fc64b0052063c06f84ad0fda192c5e6841f103e239417196b2895b192c0c78950894f0124079427184e21a2216bc6e1212a0b5a230c46118810cfe36086c321f5063e06f864b0a661e7c3da8b6b0ae2173cafe848724e237343e58957068a1e043be80fd023a047c0b093e30e1a00940c78905094e11ec0ed881b11724d64a3e8c7f095a14a20c7c7d9031206b42018e911d463a1419f8ae5031e2bc22b8c5332bfa15c23dac0df0f6a1f363ea8b028f6b57f429943fb9e363c0c1fd8f0a8a6714cc06f86230c962f8c01487b52c06107c40f88e521e61564b59441f8b9e1f4420f47b581be59b43258be30b9e00a429986230f6a55dc3e8841f103e239487986d30abe56323dac20510465cdc325948f17ba1f4497f8b128bef04746ea453381be1fb48ca80fd023e192c014966d2c065acc2ac922711c2238c45c8829236a17dc48844b389ae2c52253c7d5165d107e58281db16250b7e3b984732ca5037e3da80df0c9609344ab864b0052192c12687ed179a0b7cabb95bb01a6238c835841f253255943af86d51b962afc658921300ea352a20fc0390c960e5e3d7800485bf192c3f68bcd049a1c1c16f95650ebe1b542c593c7083d0b7e325818b2d6600e432580050aca1ebc56640df8f6a14cc06f864b094e100c60a8039090e2174b1a92771b9a255c16f8345073e16fc08b816102c624141cb919704f212cc02944a78c96129c2bb86371105129e60a80390e0e03b4af58b530a2a1f34adf84a7090e2412299c0df0c9600a206fd5fd10121ed4324864b2e6e208c41295652ae21b5455f80832aee1b4cac680df2acd020e2ed856f01065bcc8a786350a661bb497548258072192c2bb818b1fae55dc50196b290471f444d048098ae257f43f6c64b17c51f3601c944a8f6b192c01c87a28f4b034423382108f47222c0024265856e0992257c2ad2d11036e26b80da89331264257478fa78221ca216c55308591dbe318967687870f0c74c474f85d2584a3a5c7a319811cde01c945487ff033c1ff471580722b5236ec03922cd0d7e1af96968d831dd4b1546bf807244a21fac03907e90fc601c83f087ef00e41fb43ef80720fba1f6c03907d911b601c846c8ccb1484a71463b807253aa02dc03900b5024e01c80928c1352fc30441cf839e06a2313c6f11089187633791ba8413007c10445f18072338a2f5c039293916de2a88c74895f12bc8f6419f9f5a067a2dac0391ddd168e0e190d88b034f0436045438aea3472299c5b710e114463bc91d889b713f4970448b807251aa235c0392511114601c8c8286b711cc1ad43ff9b2231aa1f3c5b50a850656318819487cb18bc9c94285850a25fa1edc7a3159d0b0e2338004815b157c4ed403980720b0c05680cf16750dee2ea842f28cd00e601c80ad0367033c01440838e0e03b495240398586033c0d9912b166615ac01c83db015a2e9c0fe873701062c3c3cc903b0d1620cc38688292c0e2c94369958d0b8e04e425f84c10eda2cb201cc1b305861cdc70180cf1332266c2f480ad040a06fc8d08ba7179a18bc068837b19ae226c01c80fd165a06846f881f5154601bc04c838102a60f9cac6437b819e02b416181b30e6e0ba4041837b174e17a44cc899b23422f3406883e515de0df41ff81e90daa) (q (ReplayFast.packedGroup 6 0x273600989cc8fbb004c3ee4a2180264b72501c01325c527fe00992a293f3004cb1d49f380263f8a0e9c01303a527b600991bc93d7004c8ac49cf80264ff23e9c0130fa527260098ada936b004c96c49b3802650aa4d3c01320952696009951a9347004c8ae499f802654724cdc013291d265e0099250931f004ca05498b80264faa4bfc01321c925ee0098c628543004c150496b802642824b3c01316dd2596009912c92c3004c8bc49598026456a4a8c0132139253e0099170929b004c8a14949802641e24a3c01320f51a260098688804f004c013493f802618d42b794e8927b0bb46a7493b86ba0a9a49ac40d2afd24a67b78f79060e3d42493c5bd0b5a13a2215c41d08562c4248bc5bf0b5a1e5c014491597ce10742148a0c920f004c2dc85b300c60a8484280269157004c2e095f3045641a20aec24902ba22ac1e48a8691573c3c1ea8eca84db22ac4b2826c915739b473783b11ccd05760ae8e748ed71a84aad472faa062a92343ca33083a2942341c2bb05823532339c5a7187233641df8cba8b4f169c5108c528b4f0ec41e58cc88afb15f470883bf1c0915f61d883cb1c0d154665288ab17c114566be91db0359125e2d39726892b12547e283b11f7512561e583bf1f710ede00986c30fb9008e020950c803300641db89330b9e25ec32582570046004412e89430352037c0c4895f048e399c73683b121310ede00c849512be0edc4ce956903761b4c4c4801910460edc4ce8943299655644bc966303fa2644386897508de4d1a24ac0df12850ede3ea8019892a095c12e899912f6033c24b8515076e30744a1895f03fa24944bd868504ae007c33a825d00321d94232862f2cc655a42379221106620a4242821512ea04c40c081071ca11456067897b04ae008c008825d03524d141db8242892f266428a8999019e25ec12d825d0aa2125c2be45518482154224ac999092a14564af83b792f6008c0088551047a06a44a180cf04ae004412e8019047e08f449289330312145490d8989014a01dc1de8d27076e34b228ac2570022007c12e898d01e6034c6d68db3076e36d224ac9a1188a25ec4cc80cf04ae097460e84950a2a15f4ab489990bc2250c4bd89a10c621194ade8925209a330c4c6457d928625ecb5089328aa3364406782570046004412e81b1092a0ee228ac25b04ba2664067849788de114a1e1c3c31ea9040e12d82570a2a040a24ac6850cea1daa0e7c01304b64c1a012d3ab04f601245494015803202240f78013002a073a009d70b004a4204009972f133d092e0dd857c8027004c60a8b4526e603f4b8596a7237e48d44c78935134625844a389970c7e07f456487990037140441940138496266c49389070026006c36980a5122a12548df92351316263c5be872e84975cdc32589070da600943418687092e19cc98a92f30aa222141258958922b241c49a467f8cfe51b2483c907248e00944cd87d12996268a483c9072e3208f44cd80df2e41241e71780250e4e2da21ddc9071e0e0eec7874907875e0ed478c4903863e48da47ec4a31e2a3b9c9698ef48ebb1d7434f83f691b74a34a1e83f691a3096c98d48cf883210e420b48ad9482298c23b8a24914b22946cc83111c7d2296186830b1b5105760ae8e6e912b0bb46d785791bdd224e18282f91d1615e47d8467f8cfe0bb451f488d877e3b2a445c163168a4da2441c88305fe0c3477d48839d8e0c1c768487f9b7e370c17f8db890f746b4227943690a7177442948758fc60dda439c56f0c6a03aca5748719556224c5b24863a14e24da430d22d114914deb4993bd0a6d214e0d1949a83bf06e40ef48459f363fa415782b71eca56946bf4501a0d620a4b2b850125f920b60fe9147269920963aa8baa8fc7048484d47b583fa53623d1c5a326990f0e74b83c3078a0ebc73c47798bba433c9cb94251da90cce9cb936f06651cbe03b920e8e1301dc2d04707a0f20a840138457075249d2380c7990f8116260fe85888ddf0fdc0be83ee8b4318a40c5929923ae168446246d994a607d22d1c1b7106a207c4c9459f8bd2061c3cb95a5249116763b88c8a8b2f0a1c2388f908b17355c9ad4589a3fa1c048e945818b121ebc8c6432b803e004412b825b0a2a03cc383832a8a2f1ec46ca44abaa8e0ddc1b886bd16b657a400b9694894b486c383863313fe1ccc5a986ef0e5d11863d88d48883f04245354405949e2932151c2a5054619e400b83aa876701d40aa439588e232fa1a2ce751e32083c6e5432f8756307218cc77b0632106218ac75919b90b4e29290830a4d0b46ac882d1072909b676483b31d95020e01c80ed05a6145471d87072bd65ccc041826d16a61294adf427986660cbc13c8894830b005c18a4177830a05da19fc0390e1109de3ee803904f209dc56e86890b6e0b745ce832f053645d218ec18b106620d4414881f1e550b8e01c87e285b3010c02083f684e358cc8368b5c830f515c56081ee82bb0f2c73340df8faa09c40c3864b02ba037c2438c4d068a24143e5872305b251f43868b2f06aa1b3458e42d98bba0c72138c0df037e192c138813d030e121c66a91c725de49dc3e585ab0efa1c8c82182d912060eac6e2884f00ba07d216cc7d50c9605740c387cb0e46121c01c96352b4e471c977879f040a401c138813d19aa213c02e94012b2a145c2e295df000a) (ReplayFast.packedGroup 6 0x117475380c306ee0dc411a867b01922d6c445816a8187033c2418205143e0d642198ce704563c9476783cb1e15008e40085d90ade08142418649032e00e400c802319ae06fc52685e70c0611740d483a50752030a0d4c705252e1f72061c01910a23a9c18940238e0a1bfc2ec856f040a120c3248197064e00e400c80cf143e0d4410085bd0b7e07240618b250c0611747538023062622ac30f40238bb2008c0d44b25840a192400c86c51345200610284830c9200e400c80cf0c6e1bfc38285e7143e0d4410081ad0392030c4d186792a9e2c92061d1f1090613ec00680c30dae2002592c4330072339c1d58c268bcf47c438286ff040a120c32481970072006466b81bf0bce048c27d89a30cf21c845ce8d091a46183caa3845c8bef1c946e743598bee033c5928d1b015b0d642b180ac964b033c39885f7215e1bfc59289dd1a32089a2fbc0cf0bee333c8578b24999f1cc40cb8327019e346c247812102d60ddc66783749a371cc437f8d198072006406786d3136600a43cd90ea8ea700e400c80cf257e55da2fbc1970e6217dc19380390032033c37f87051a3234542aa8d1b08fa580c09094ed06f22abc3a94d1b8072006437f87051a2a065c1bb81212c05346685780cf0072006437f87052aee34564a795528b3718f42cd4d11819e2a8a611c0cf165927e60678b248e5b103c79e46d9819e091a35ec77b0bd2070c01c86470902526420c86bd0e5a0c6454b86d909fd1cb624090970746070cb7894990f3e1dec21880390032033c3968b6f13f21aa41458c23131609220cec19d004d0de61ba843b06f13436375870a99cf00e40678ce71601342601c8019032e54ac3ee442da45210b445d87ad29911e960c5929920c61e9267fd66d0f3e598c94a961708de1c349808afc99cf00e43e680392cda598c01c8ce715fe006421c8cf194aa27b2673ccf10b8a1e7c06f8ce7007225e4b0b91c715c22bf457b96c119f715643698af899e300e45244cef8e4a4afa673c03914e9338e4fe9549027e37f261fc69f187e2a4a66ec3a3004d3326b088a18998f1bc41734cc1944e210a623c049188d31ce2368cbc98a7314c6394cbf8d4a09fc8574cbd85862e9a65dc3eb2aba43fa65ac6130c060124028852699475384385493f836e475a322d5b91715004e31a93e709de4d7c9f48645129224fc00994d485d330e4b1a402585d200921dbc2e9286905a61db8168991b0ba49db493585d224d2431c2e910c50cce199816890f70ba443d48d191a205a2430c2e910c121c61748870991754cc0b447078e0e05a2644d35502d10cae1958168831f063c0b445718ae205a219fc33f02d1129625281688d5b1ab40b44083810605a2262c4c502d1321ea00816884ef09dc0b4440d85d21032642c2e92471320e174911a900320040b440e781ce05a2521c2e9148531fe17493d289730ba425c4c7185d231c263ec2e919dd31ee174926098f30ba48a04c7585d24daa3a5c74b02d131ce9b081688e6f1cdc0b44c6d9bfe05a2635ce9d02d1318ea55816894cb29940b446098c1205a251fca3f02d1317e643816887ff0ffc0b44c5b98b605a20f0c2e903c13176692816898af0ba48e44bbf85d22efa547c2e9151d2ad61748ab4975b0ba45d64c53990a05a25b1c2e916c5221e174888698a30ba46734a0585d22812627c2e9261122461748890982f0ba460b4a3585d228d2498c93102d11f763ee8168989b0ba48a84c4585d25b1a620c2e9245930fe174928098730ba4ad34c3585d246b2614ce3b02d11b7617486dc982b41540b44c05a95205a255ccab902d12fd6a5f81688bd717ac0b44bed85d250b22dbc5b702d1262e4c5816897cf0ba46784b99973205a214fc29f02d12f5e17492f88bfb0ba42fe4bc185d24ad25dbc2e927552e2e174937096db0ba45b64b7d85d234da5bdc2e9214d0c96192816884df09bc0b4428385d20a0a193c32702d10c861908168862f0c5c0b4431b863605a218fc31f02d103be077816885bb0b740b442e185c205a216dc2db02d109fe174827e84f70ba413d46ff8dfe05a2385c2e90e1503e617480f885cf0ba417347058e0a05a2236c2e908d9038e071816881d303a40b44b75a6c64a62076c0ed02d109e613c816896df11f4a1f42038406009a5b4c00116d20bb41758c3c96d3327c1798c30912b0e641f748939b7e0c1c6e446618cc20c141768d108cc3344c17c8d62892b2aa424a93b30cc20bbc74685791f8d125644988951b6109f624a8f351e860ed479b402584fa00925b0d0291ed20c0c7f6426996c209a2441c8831e2a3b341818ef496bf1b2c34448738de21a22009c01310e5234600988d08e0f004c3834279802609e20c7c013031d068600981a0867f004c19f4b4980264e825a2c013296909de009827685fb004c17e43dd80260f7230fc0130c3d2006009880091b3004c46c4af58026435a450c01311412b6e009965895b3004cafc4ad78026540256ac0132b512b4e0098fc2959f004c5694a87802649923e4c0130f910826009820894d7004c9944a6780262d7a532c01323d5295600991fe86cb004c1b24a4f80263bb2526c01321e92916009967e8c13004c3044a3f80263eda518c01325d528b60098c569457004c8924a29802631fa513c0132289189e00986269447004c94f485180262142482c0131209)))) (q (q (ReplayFast.packedGroup 6 0x29920c3c29b08f6339c1a195dd01be061c0fe866908be11c40dd87d52a1e088459a8181054e5aec6b093b916390a9e84688e1106e22fc153434399ce037c0c381fd0cd200e422f847b03761f443ea821f167a2cd44198837211a212441488bf11c21df42b689110302286c9c28b27054f3b8c2ca94a68537037c0c3810d2bba27c407e87d10faa2cf424295e6830f1f54541405b80721b542f481c3053a1dec67388cf00b64acc474818700821054acf847d06a23aca02dc02303861dec21880390daa17a414e80cf04920a6435e805b16a2080202dc1c3004610c414c81f50516016c467829b1d6617040be847d23250a76a2b8ac103e90a6e0e188cf0862008c01c8019053207d4145898b00b60a6c759429982ca0a2a0c3c44308720e8c39e877b03864f44467843100461b5435e85e90072006495988e9030e582402f80410b0e0f8c3ad802708320a9c14e8298854f017c39e86d5004600e400c8343054d106630c8d2309f21a221fdcea72a3252ca1eac94911a211721a8cbfd18220ec4606434394de1a2214cc1c308320a64a2682019a221f4455341978bba3b5490b913682d33e041a18fd4821f13440544023822a00e400c810f0fba1cf439f8169215e1bfc0118197019e0d4436986c123b612d41ea8b770402103c1df90171fca0ce47df43bf99ce033c1df43d5887204521dfc42917c50d460b481b2821f05a4067810e82d31cc438286ff007200640b443279ba20ed46ee41eb83d209320e6c9e113b612744ee41158e6207ac21981150e0a1bfc01182ad039a2d3208ac03900321bfc3828731022a05a64a79574822b1cc40b481150e0a42bc37f8023032e10cc01c8019019e0804014957716ee3464ac68f87147e1b0c28a92170abe1f743aa94c10e5a3cbc19b8f4a849704f4921416982d21c1437f8023086600e400c87310d6e1f7410081cd8ae61adc01c8019019e0ab415282a7139a07345d5873b0f8a2d1c42b8f3282d31bfc0b4820104961cc408a90af0046065c219832719ce0abc15d8f8b0a5e033c7c98f7d1bc23e64282833d0ea6577a125c731022a1c1485786ff19ce07ac12583510a5e3f6c1d88fe486a3339c68c92171ff20efc7ed424b8e621c148578433064e339c43b8039019e48ac6ef85052aee1d4c95b87c483d71bfc100416999ce05a40f58f8d07623e520f5c6ff055e08020b4c35119cd045608a824b2bfa05a412590af0866339c06786d3081e12d45d38bdd03223a9473f83b11d3505a61258039003207ac3aa8168850b559c587424b822a065c0678dc50051050e0a481431a2509160a38ce2826755240a88132822b10cc67380cf022a091c136411583d618ec011843300720064067811503860f241258a3f048a17a48e38f33168e2afa125c1c30c7600e406793890ece1ce47ec85dd04963acc20d84810051092e06786470051045621983c907aa07ac857802308660c9c01c801919ce033c740824b013a022404882a127b21cc491589612aea55dc24781152d91092e6738a3702d62f7c1428d1104961b4c3574285850a1a0c5f243d5804610cc19380cf07922abc04d945e8793339c067824904d90dc639888d883d700e400c87050dfe07ac0d9894f145655d20f5c039003207aa1accce7019e2864a8b8b3284972a246888a3314d22a4454e8a9b08e2092a11ac06526f106a61368ce681f73c3c4468efe804742bc01140c398922fc41ea8d028047008c01c8371018601bc1ac84330072006467380cf0e6206a49ed92bf0da60fec3a9958d17ba103c8838f7307924062061c023071e1bfc1ac843319ce00e407d83710186080416082bd1ec106a60118731019e06a43a0873f046906a61ac84330072006406787dd0d6e1b1c0d443fb947e35f21b8c70500321cf40b490d486271c9468a41c992921172011c02306b20cd40cb8433064e033c0e483130a5e0dc41fd8247049207a409e87fd099e376479f8f6111ea0b0440244cf857a0e1c4348865214642cc1278fd311ea38821fdc43306b22704673437199ce3d341a8cfdd07623f9a189c43306b23a0467342358f8a00a2100c7310072006406782010daa23640144201807200640679595257e2afa0e4c0390032033c0e4802903d728fc36187dd0f421d0a0e4c7050dfe00e400c913f129e452a0d4cf872b29008e01180df0072006406787050f922e9a064cef91b8e050471b40c39e9a3ffc1e58fe680470c9c0618023023a54da011c0c3037e008c06494970c9210cc19380390032033c2418637040a19ecb72889b024606a40f5885100a6025c0e441eb840a19242ba90ff21e2110c9a441a9819e18dc0cb84330072006467381eb0dfe1c1427d89a30cf21e14aa790370ce606a20e4c023019e030c21983590192120c44d867b025203f4b728ce7007201bc0c28a0f014e07247408f8706da55cc9d78d0883932acc5568abb215a2ada061c0c90392065c01c8483040a030caa786a12ab61e8422e41c981920d640cb84330072033c0d68e83019e339c01c8e810bee1dac48b40c98ade008c32481970072006424182050192335c0df889b0bba04a40d486790f42133c87e845c819308142418359032e00e400c80cf143e0d4410085ad161e1c1406493811d4e117439d8add06ee08ac1fd40c9819e120c1028a1f039208041a88197064e00e400c86010c06) (q (ReplayFast.packedGroup 6 0x1b3c4ac87d9080a3f84704814f2021101623384630809049691a8709024a549c09e86330e5e004439f804b134d1cfe2778633019e485429381e1095242dc99e472f89de18cc5e0921b25411cb69688221237e3202384c13d2c390a6e3a487a48443088482685ab0c661c22110d04d0bc616ac31986510cae1cb411089ef14ae28940db908114b64bbcaba91c714821c3452895c30ee24e3a110c72d246a46fc82685e300fe033c31986510d7a195c2d58467044228444fa9081142a0a6c977957524e21dc40dd8a070e1a11bc9c792ca84431d248c296cd119a08843f792868e5b48d48df904d0bc601fc06786330ca21af432b85ab210229845978a1b150618bc233818b29f210dc237810d262e2bc2384d2770bcd1af67bd90b71851133e2678a490d7a46fc37992350ecd1bee067890b16861d9a267c6bd237e033c91a84ce822b1af48df80cf18520452379c0cf121630740d6817d270d133e3b381ad0806586c2674115a46a486c08a46bda19e1af485786670a511af68678c8d176e14a208ac1150ece02acb0d86af1afd104623e841116de337422946afa79e2f2a350c47d0d7d1a463488c3118960c1c61e46918d220bfc1868cae8d2333941818c9e8b4331bc63b87b318c90b4e3198c3505a6168405d861e8cbf02ec3198c3505a6187e02589008b4330d4319852b03c241342ef85d72665145e3fd87af0a2d123603192352102033c30f9247237e492c11e86010c0a06b432f85bd098645b4334838b091a153411c870d08de1a442d089b7039a119475646919d5e3aec33d8683093a119452e468388ca296233dc46514ad16861c586910ea219ec52b8a11163e11943cc8e29028e168233dc56114b22ca450987990e111236261822d0a8e19ec24686830d232c8c2b08b18891b279c24689b68d071a0c52c856114ad1a0e341848d88ca1232341cb29163e11947d9467b9d5e3adc75e87bf08ca298a334c1ad1492275457f8afb15f250246c085611d75197e031861f248e492c30085ff0bc2190c12d854b045617043658a208c3f018c91a9081019e58340d687672c360b942fb838b1d6a1f3c2328a608bef1f3c58144cf822a3aa44858d811491018eb0e8062868b01740e741438c0253ea064c0c90286365c0a78e3082870524aea4131909a3be471b81451a8d018e09680cf00c604c40a180c1281a1314398861e8287050c2fb854a85cb298c59b92bd1609050e2de80630262033c0a184c5001a26a49ad85a9008e45a40fa8242838b2c740c2c7cf163d050e3988444826312bc2674063825a033c56f8063186a5a7c5b184cb098642e462892d70a9a03fc39889dd136e073437c84672049018e0968143018204c403182e482871a7c56f908104b6050c0e280432b4a0d140c2905b2b95061683e81851971071634f8adf210203fc4dd89b703fa0714ae4834584b6178422286f115a5071686789d5290e1dbc4ed906713c1050e36a82cb2b9203fe09980ff038a050a172cadf025a4204067825b018204c4033926305ca1b5c36386d50ed2063c32f85d70bc60d143b38a5304860f4c524465f8ae604c4033940d28b21a7c067864315ea0d244e6873f10de1244529918903ea18ee1218652868b033c2eb85e30ece294cb0d824306890b9609680c10262019c931940d28b209ac34f825b2b460b9431d833b0e6518ee34f8bb10bc22b6a172c5df13664cfc1728d908c3f1a342fbc6010bcf442c4a9917a8b4f25944df457d8542267a0a1c1431a3d15b613789a88a9f01e464c452f8b7a4a44429819c825b1c9c0968444848b14bc7fd4133848a04ca08ac115179d13e62a7856d09f235422b6c303060e35522a7cd6f1ab20bfc6c2452f861a3d3228aca9b0ac22a7227cc30d1ad5132627c887f060a513a096c121025a27c426786eb0e4e1a6426444f990fe3bd41858ec6899f033c55588712d0e012c8fc44c9ab261c2c39944af8dd6111e34c870a85cb090c3ac967a825b1c9c34f8121025a27c41728447095e1c2cadc44af84b61db43198ddb09de16bc26486a50a4e2b5c0288a4e888f096c0248adf054218cc4cd89a5216e269a222c54f29121532221c0df146510ce05b8065004d10c6150845a838b07144fe80fe8837298406f8b3888331bcc1898c34838b27f40e2433b8d6221ca193c39907d90c065878a5114ee20c441588c9265e2c3216bcb0f01be2942125c9e301be26da0f5c41d14ed04561d684af0e5d000e20c9725000604547ac87ad1eb5000e00183272e4a0c0408a950b07620f2c6138fdf04960b5c067814b1e0a07ac6bc42d78d220aec01a924284971a4415d80350495000eb928301022a542c1d883cb019e309c1d6831b148e21dc13e82bb00060b5c09e833b1ca60584782433b867620143f242d7ad8640ccb14841b1ca6197c0df8813046207a46bc400386025c9427e81152a160c6c13e86e110ee0aec34886fb05ae23dc00190a31309106e1248f0486030ec41e585a72e4a0c04523887706060bac8068fbb120611142239038883311b4b92430187620f2c1808fde882b10541e583b11995105662a83b5186d0c9e2be832686030c042be43e38d3628e21a1cf131b8e0c2c767429ba38e2832110d1c714ed061e06780290536471c1108a51030e2c2a14dc221294a11ea110c7d507f229840c387d10faa2cf459780390032) (ReplayFast.packedGroup 6 0x502457f8d9116860604b3a9319141208f453a44b59492169c53a847915c20f0425a8afd02161f3458080e715f6155c069930f2632201c458818102b259441bf849b151a2d0c57f86d72811169e58187cf160a373425a83c108f22c0c3e78b05027a339cad6885d25d249da25ac7cd160242042fb8b0488f312d423c8b00896b29241e0813d01ce2bec06984b52102051c3938b05246a29d42f392b115fe07f43008af90ad650242e389d11b0215242b088b5097e1f3c464813916062d7451d8af6896b2bf425a80e715f613b41e085571492339c32886030c622bfc2b584d514ea58346c0829118bd135631681fd1956530c3d582d2896b2bf40738afb14922be425a85e309aa59a453a44d589820f045389319217a01bc46f44b595f22bf452483c101ce2bec0698a0900ee0d4c91a8afe88f34bbcb3643c1878229d44ea8a4901be2c040739711258a5b7cb25939515f62bfc57e87672c3606b46c08af90aa63afa1e0ca4907822c04b36847907822c043cf8979299655648d28ae115fa1c34237810d19f64e9c478447988f20f062d38b050bee169c58283c1141248d457f85cb149236042b581b703fa06b40738afb0c821e64280801b103a1ef436984b513261fac57c940909aa3aea2d3d08115fa0f045048a49246a2bfc97791c715c22bdc97884712ada24b43ec401b83fa006c9a641e1818207822b8c13d2d0d14ce07396868a571c8c95f441193e2104228dc4871209143e34285a682b7156c0ad441f8ab6107a0efc5d303bd106612d841883ff218c430417783fe05da279c1612d8510ce12c84328677096c19d44dd8dfe1d2a267c715003112ee299801887b711f4a77894908ae0f6c1d286888963097439e8688895318c453f448b8ba6319a202c63d09b90ffe3388ada85a7155c500429584b65742148c4670da108e63be8b3e84430964802414580722282099c557093a04cc0a581450a1e41720a3c12f028d04fe465813f2e2d0826b188490827f232c45b88c5117212743129491027e468a0a3c7270889050698e953c826742b40a08352824b180c5dd40ef8cea095c340870b16c9039e07391bf024a27943e780ee824b03bc3e78633237e049432b8a82824b46fc3198a61024a119c077872d03a2328453081fd0c5e1e6431f85cb031647f431c874729f2466c21b8b030e8a2c4423b882b105e03f41cc8af111920fbc14885fb188e32fa092d1bf0c66298431780ef0f3218fc39681d107fe3dec356823f093613ac54181fd246a01fc2b585cb031650a48f440ef844246fc59e872d03a2039c11091bf019e03bc53189e707fe30a411f8a85036e5c145828769154e10bc8b18ca081df039c11089e70e5a08848df8a6308ce03bc53181d10f1a48d4b96807f2d9a2a12077c22114c6119c39681d1237e48d4b96866b00fd039e027934e814b1f3c58e406195ce01dc503404f809e122c14a404f809e1c2410280610906101411c4061827a0b4c0928709019e46fcb8d804f2436018410280e70e0603bc09e8133014a005c0a392350975051e067933d0c66149c62886130356116c8278aa9092a100c82f40e7824a1bf438191bf0e125c6c027921b232a039c077813d0c66190c48086c7041104968df87092e36013c90d80cf232a039c077813d0c66190c0a388710a56149412b90b70d56175c63a81158d8e2522077c7092e3604f431980cf001a03bc2458115028e049432f852a822b033c09e91bf0e125c6c90d80ef091604540278061232a039c1028011001a18cc32187030dfa0784099851b0d8e268a252cba91aa104ce0998660822b003464292690086078499e40e7827a1d3c05580f101cd03be06790af0ae203bc08a448b809e1c24241925f080b16b48264061827a0184642892a867f52b4520414789e630d409240e79c9635a40a38fe6809f013c0738295a09a08842eb84a481cf1c2409e80cf009e42bc14a80ef0656039c11681290d9e2d4c38340ef81de15b214ad1bf04421c24b8d84cf009e42bc114813d0c66033c321832b246a442c90d873316a612942d286ed06ce2ec419f404f8e1208b4114822b2e3618cc0679235009e0a54267921b027a2f0495093330c2613c4a77845905c6288c17342d9827a1aba14ac13d0e12013c5e0822b045a48d40678103052a21c499e80c103c204a452280cf020618cc90d92a10d8e325c1d48a28852b033c09e8709009e2f04081822b045208b491a971b0c66442c90d92a1216e184c64b852908b221ec6fd8bed02524904522404f8e1208a411680cf05b2013c65a8458809f1c24114822d05b2013c00880cf027a003409286fd0e0618cc321933d0a36268a092ca93189e2d9a078c84701e21e5450d404f824a04f4006800b026a004491a91bf0e125c6c31980cf052a133c027866d001a313c63d8450852b19e43368294809f116430990dd196a149c027848a85b3101491a91bf05b212a485b804f0962114216cc72f080a1c24114822d024a04f41af8011246a46fc31980cf0a4e14a430984f1192e1c0c1d086890ec60b64533873f051a1b14233905f0e52296c2ad8a568e7f46fc0678bb50e7e46fc82f473f81a24ffc1c08dde8e5f101409e800d246a46fc6278c7b08d510163848229024a04f4006800b026a0d7cb8d84cf080a305c62782cc880b46fc11087092e36133c00880cf0d8e))) (q (ReplayFast.packedGroup 6 0x942131c29f12f24204067964b246a06b413186d5064d0f867568eaf0a0a36d2193d1c72bfa0f0448a8e972c924fe4ad142638bc24754aac87170e3a098c25842c58eee1784067879f2ab21c7438b8327058a0d7623283c0858b57f44bc966308de0b12193c50f221618149e28950858b03bc0739081136e296c52c8a41144a592c08689ef02821b4c52b40efabfa04f416280e7019e491c121896b04b603bc19542cf8eae1f72162d5590e6225e409e908113725564386813707821b4c073825122da1e243db82c5059e160c193804d0daa568a193c0cf0c961f5c49190a9064e11947148e5b1b46395c0c888fe864f296c52c8a5d085a295a167c2c512f204f484089b9026e0f04b3180190da6094407380cf135a032c05d8449206627b472887450cf61a0c3d8846518322972162c0cf16ce033c36a866715250a7e36982510bc2033c14f896b04ae096c6828b66853f133c4b3425181ce18c4234922310de006452a42098bd21dec3ae81c3220a4f041cc832715860b140218c7100be1822028c7b700a22f320d5c4770281014691a95c50da657144db89e101ce27744ed81cd00a2277c10481ab118908262e389b701ce2774315892525fa15ec4d881d58e8a0bf20d5d5c52496039c4ee89e1136e276c0e6805113be033c84681ab03fa26ecb068beb1362274c0ea9601091a11fc9bf41d5a22e07520d5d5c52496039c4ee89e1136e276c0e6805113be171c302860323fa08240d5960d17d6445c4d889d303ab27640ef86d5137906ae4db87b71376018c96785f10d422762028c5c70ad618ac3cc863f09da10b42a9803b0f761c4c45c88d326a2274c8d181fd036a03f4b2e89ba807718acb8f40338b8e15ac3159351080a2314b8e400788ea1622000c6d700022dec028856f251a1844307860d0aea17fc00380ed27ca00cc01d81ab049a306c5ea8b4b180e303c0a881d5058226ba01dc0010ade4f9436b8b7b000e0c5c86780390c22183ca0295f6806700042b7921b2519001e00086d716f615bc946860d0bfe322a000c6850072001c1f580012cd61a1401c800707d60f7c128800100761bdc13982570ae60a7c16082b50b421adc34482cf0cba00cc16e89c4859f200c5bc40338d6e30ec32e836b00650a7e000868504a21da400383df07d600e429286110c1e2a74377831708b500ee66687b319b1000634282510ed2001c1ef83eb0ade16c42d9829f0066105c01d800104d60d746838caf19a612f49ff82c117722dc201dc60f0c221a1400383df007200ea14fc685000e0f7c01c86110c1e116c342825104e61da400383df009a09ac6578cd3198a0a7c3318c6e853f15cc2ba829f17290946003804d0d3e1b5c13f408d858e2f9a003c5a50b5e13a4342808d07c200e4308860f000e5a7c135845a800f001c34280390a4a327c12880010cf22f846528caf171a083c2858a5884a31a1401c808d07c21844307803b859e116a003c685011a0f8401c86110c1e116c33a8685000e023435486790dc62dfc01d900b173d00ee5cb803b09a215cc183868f17360cec2818ba1093e227c5e3408d811a154433c8001196e1a1401c8ced05da1da45fc85b304a22de48388cd9058207544fb4251811a33e42a88679000232dc342803919da0bb41928d070d1e2fe401d84d104ae53445e9898310b242a424f85031a0102362a886850a4a0944356808d2d0d1ab601c8c9f064a1ecc65742518aa21a1401c825117d21ab4046c2570aea16bc2d284e92d3e0232356c6850072095c2b785af0b4a27842748ce129a205245e142518aa219e400082ed04a119e629290d284a3154412b8325062e18342b985ff0b4a1b4c4d993f104a10236046898a8aa316bc2d284e90d0a19e435685510da2001c5d246ad8ade297233cc6850dda1b8c29280390c22183c2b786790da22c8c356876904d62a8422d83990e122e341078be08e13001c5c882b518762e22371c0390dc51b462a880070da11bb63428525007215bc3768b230dde33943d78d068ddf1bbc2858cf90f66337a377cb930f662e92376c6850dde1b4437686848ddf2e94376c0070aa11b465bf8579172d1ab606b846717251a16ad286748cf32fe45d2820f19d919d62d285af09d1149630685af0bfe1694292852709d25a7c19246718cea160c3388001265600e460982ed180d19d62368bfb18260bfc60346718b06128c60f466b8cd625b2336c041004d19ae5c682ff170919a67f6830b1e99198631c86ef02fa30741e0465f9ea630dc00143839f920e0c7f643f5894a0bfc32f43b987ea0ee41e0465f927a354232bc1a52e1918e61fb890b078112d625a88fc85e73bac78982f31d9d1896352804d04fd17ee6bb87c7198e16c473d45f7876e50822d3c6eb2d150c3e452830e896b19fc25a830505fe0bb4762932b1b7912d677082f905e636fc9958ec688f3339c00243c184122c0452480df14ea12d467f83c0841312d423c83c1027a339c2d38afd2102491c246924b246a180c30285f7047a116c104937e8bef0f040738afb027a12d43698af90ac248d457f8a4901a609546c08669254e36da2d3c0e715f60f0452480d3096a11e4570813d0a62155c08585a70cb248d457f856b09aa29d411e81ad1b0238ac9bd8db68b4f11e457083c10216039c57d8a4901a62be48d188bb118222cc40796510936) (q (ReplayFast.packedGroup 6 0x131c23680b10bd200e400c8ce7019e1b0c4f686cb0da62e9c4a492a9032e092400141978072006434484dd11a2033cac6894900460a2c06580ed2aee18bc247821917ba065c30e860515ba12441ea415d840a06fc32480c3098e11b42f480390032339c8ed86730a221dd4365815d09060f520aec0b10daa2e54afe80c3098e339c0678abf05ae067420e8f8a81871b4c21f80b10882131c23680230bd200e414580c3009639a4afa85192272147c24b962e818700e405880c3216a1b0481b40c388da10fc26380230516030c27e80ed0872598c1e1803908da10fc26380230516505c36984410daa339c0678abf174e56345ee80790322098499396bf02b909866938d291a5634e46998261067223ba061c03908da10fc26380230516505c36985e90d8610e4b3180b10daa339c06782af29ca0a8c63687270956030c2479576855f339c0678abf174e2f7420781911d2a3a241578e7e898f11b401186d50bd2339c01c80cf102e433c26384392cc62afc5d386d30a521474ad281750b222f7420781911d2a34d415b8e888a3b02c436a80392ae6568a278c6bb0e65131e2f4846d0daa008c2638039219e205c06781750b2214a431b44c7807200644f680cf174e1b0c23680230daa339c3bc8bdd03221a7cad186d312925634954868909ba131cabb89092c09131e278958e89331074113447b99ce117c53c8b19160e001c58f421999ce117c0c8849d04324ab21acc35900f62c6a17cc3271c8a0be47264415882a11ec18282f91dc111eeb478ef4882b5a346df431186223c5477d83051b910c4620a83111125105677a83091b850f9e1ef94fe876b1f84494830d06063fca0e4c2a103910c66706901f2032243c7e043019c1614145ed901a8343465423f877b0bd208140df86490ade210c3c7831907ce06842c3928a855717a40df829c836727bc06f8a18834715bca98419d87d6534c06f86ac802b033c00a802882d3068c0ce4015836600e43cf8415217e471c32380230032033c97781690d362104ac28767288a48ac4828765136a161c93b843b087a186414580ad002a13ec36f87d9048e3dec09d89b91c6505a697781b300721e7c20a90bf238e008c00c913f02d20aac36786d714560ed434487c50b561872155c0cf19ce577caca8421172a3e2ca69828708f509f6515873282d34bbc0678ce7036600e43cf84152bbe42fc8e381810046006452982ab2c36126421d848704fa0c04515816910ed0c0601c961b19ce033c34e86cf2b2a10847cd9021203a0a1c7278300893300e400c8ce7019e241436795950842211220ac03902fa10e497487c6836700e400c8ce7019e10540d984990f3e53343e389050b561a742c8851c8933339c20a81b309321d3467380cf007200641c894cd238e06444828ea90d9e108224ccce7082a033c0d98391299a471c9778eb91622106caef84711505105634d803921aa033c0148ce70d36008c01c80192b0a48ac3b2890524ee471c21d843d0516005436c826c82d305a419e83371f5507b633c8ce682bb339c067815c815b02f405640c5a0e207cc2718ba303d902b6062828a802b00e43b3879f0c8e11b400c85dd218a02b407180ed131600543e181c1098e10541668bb0815b00e43b385dd0032339c1e486b50b0e19e430c80bd297212640564015803200544c544158b8201ac9bc8cf315950ed6468843f227d0ec63438a6314a24f5452040fb99ce05ac07f86788167008c01c80cf0fb2091c7798f0d1b823b943888edb0dc202cc07d40db8d1e036a0c3c0cf030e2ce207dc33727d9000e07d83b51da60ec420a80028d6b339c067824913811ab6528828714810d2e1a58c208adb03a42b6466b98b226f232fd6cf15390f2e2ab866a876b0f2c1da865e818b031484443f381a618b44e892ad093a0fca266c75f00321d543ad8cc1099a1a22354c97125f91a1612b825b16cd09165b08245060e0bfc7bb46698cd237f2125c3c300a209243cf95390496279223cc4790cf327644db805108ca19e44f182490faa279435481890d0a26c2354c9e300a226ec1e189b7238a310a33cc9d900a226ec33a80510bcd19d61e180ef13ca1dc40dd863113c219e433a89da8d0b0f0c901879f049727644bc96170daa55648d289d3137204dc4de96ab2bc901461e1805113c2092c4db80ef13ca39044d89185119a1fbc8e3928713b1014602889e7049618c47784679936e07f43b886d7137a10948e892ef13a519d607789e50e9218cc4ee89552102277a335c62d01a64c64987818111624a12331d5cb0e6503569fd80d48cbb118c1e045039cb6140c72b460f858a0fb41e0406da68601b435a95be8c1b2c840848a7a8c132cc44f38557165103564db80d514b10cbe330832f078116960738557164d16863e78aa48b1316ac2dd84e924211546300860327e2253c3e2452581ce001228ac46714c112f63cf8028893f02ec63d863888d314544de44438bd22b4a215c3ef078110862158aa508422a42202c24907d7110c5514227819e0a12056c0390032033c05695d91336089c4fc43c380a2279a193cd9d1b460bb46cd430b8fce2c2a162c3c31d2d0a7e6b787b11ad5098e7a391a71f050946335896d060a0c2c61841cd8de21b945b340ef84a225e416280ef01ce420406795fd04c604dc4dc86d322da073472b42518da6) (ReplayFast.packedGroup 6 0x3ee23680150642003c001800712f2532c0d4846f0f3e4a5438680b3019e091c07d8187026e343c4dd418788da003c00180cf048e0054190817081f7188c00a832119ce117cac58a152d6a05c44d840b3819e091c52f8a2514b64c040b889b6801f005401c80cf001e0b1cad1800b192a2ebca3b8028801f00e40d98767019e00a400a869f08da0c84007803900321e7c48290bf0166568c36d800b001a265c0f585510e4a121c240813b01f502ce00a86d708da09bc15680390f3e42fc34f8019120a191c0d981a30642003c0678349260a51142438481139e10f4aba89b52bbe02cc07d85dd218a1aec0c385c103ca241c31a947c8367005434f80390032033c01481b3087209f20f5c0150072176436b96fe83cb1f540678a81161e308c58d877108e2252a00ac46d002a00e400381a90006006467380cf0872121c123826d19e206b20efcce7019e5a8450c41c98d7248ba0e0cdcd04361f2a0ccc6cb2ab63f3a007c00f08da0662007c46d001d06ce01c8019019e0a4a0d4d663000d003e00a80070876598a003c007019e003c027c0df174d003e0678003000e06cc007845f14be1b541f5846d00461b4c58d807b19ce06240d486490c5e47ec0eb85f51036013c587877b039646542788842809f174c59d81b90ee6077c9a88b7717d62cb2007c0cf0006001c16480df19ce06a436a80cf07d6000c0d986d306b1001e0678ba70daa001c06781810006117c5d98be3001e2afc0fe86d321825632003c0cf0006339c01c845f0daa001c0278bb30da656342e99098809f000c0678be2800f001c02741a9943210a4209404f922a07040d4804f048e0f3a0e0c0cf0de63d5436592352ab5001e8678007122a07040678b4326161a7c33395a5071634c4073955b152a0f841608a9c8383001c48a8005009f471c0074007a19e07040e485b30b7216fc34f82810092010c0df8007083a07ac0fe81ef0bd2000c00291db01de2d0c12095ed0e8a2c341e19325178a034c02786d31629001e0e08003219e29a4548800501de2d0c5538007154107262f495a503e907062f481c30d3e20640fa41a9836610a41f5416988422bdc5468425160505764b2839d07dd030e39e860e815b05740738019019e05a41db840d015a1a8c34486eb2c5a0a5c9068664815b039c0b483b702ba033c061962d015a48d4aa740ad81ce30bc5df80ac8343039c54740c3818605a20ced6a7035905a60ae80cf16ce26b40ca8047009605a20cac0bb01ce03e20b4c15d019e2d0c056897716a61b2c258860e82bb1b5462640ed8bfa1cca061c6eb01ce111a056c0cf0c71026629980cf1359016e2eb8631019e27c4644938d074a0e8c9c1819527162b145494017937e1a22007c0cf077e2afa001c00f0006026402d400f80061b5401c80171d4e003ca12843f015a11b40118ea7037a54642f483fb053207d2056c0030072005c04c80cf04920fea04cc0030072005c05681bf0bd21b5432495471d4e54640078099019e1e4c47640ad813206fc3248017000617a401c80190ef658c434d856f0d6625240d088ce8133005c0018039095a08ec1fd40178132005c3bb80390032000c34d8a03087a55d43cf86470daa033c2369585004614ac8be8a550e2e18dc65686192c9202b427d401782d2026400186d5007206745ca846d002e057406180ed0556180c3028b7282bb033c21d823304022ddc113815d0b2e4f5454240ed802e11b401186d502d206745ca80030e8a339c01c80cf0186097c86782ab03261de424882010e7611741d881fb0c2a14b49a980ed03222f72076cce708be0854415887902ba0f5a061c0230515005e23686d502d206745ca8099002e000c2f480390032033ca32831b01d2038c076898b01860a842ba81bd218a14444bb86370d360a840e489a309223d0427d419d88da05a404c819d00721b542f48003053a16f486789f100460cd43698f7b29da00e436a90cf102e0804067815d2aee123c18c419d82d2026481f8023002e00e400c80cf08be318c06580e901da262c5d382a12aee06f4862817f0da62f740c0885f08f5005e00185e9007200640e0808903ea294c3aa875b08da008c5ac80030daa17a401c8019002e25ec100800b284a033c5ca849116ee057411393d51ebe065e2388a8482d3026400184ad00b711b402d415d8932339a061c0cf18562afa04cc0c302ba000c36a80cf0bd2026447694570d8600e400c846d004627c41458047032e0aa40b493a9037a07dc12484830d9607220b4c02300061b54a2b89f1051600e400c87550eb605a456e80b706f1065e00c8a5319621d543ad836482bb11f450540c38d86000c36a846d01860a94845919500b5030e00186d5019e17a404c88ed28ae030c561815d19ce033c124820112b62ddc143822682bb0f0c67380cf07d60b5c0ce841d1aba01e4b5940998072000c36a8ac1032e05740d481e701861b0c00c80cf07860f2487f848311362144505809918d257647c38404832f1b5401c80031582339c0ae8a37032e448c0df83c8832f030c36a80cf032e2f445bb4197819e10120aec0390082567c0f481e50daa000c560879306a2339a061c0030daa17a401c801919ce033c3bb8cef257e1c8c369869b04422b0c93b81ed049204dc2cf826d026201040f280030daa00e4323869b2b0a1e4a001c15d0186))))) (q (q (q (ReplayFast.packedGroup 6 0xc3c61c89b8816b000c037807d0102420407384c5135a012c36b937b1b9a24ac4dc89db1cae135c72c408180fa000c07390810102031409b89b9016a348406c8e43056e393206cd1c71729031653489bd27de28ca05ac0030102420406295d72806039c6c480b50bc603bc323802b246a179caf8807d21c217fc0f381e91372395c7148da30a162c8c2bc83e31cbd031604080b50bc6420407780e70ca2246490685ff03ce07a403e89b9026e000c323808f1cb203643c180c481b3000c72a802b28c2390c0b4865f0a12140c46d8da2816b090c48c80aa81033734001908101ce01f49bd80ef15260d7c427805d238e037400180f11c123e3c7f08d7b2c420adc335407d8e4a1cca02acb2113ba2c9c53d8b1509be284a015c00300720154b81902f00560f0c8408725000601540158051026e26e472d4057800602dc079937b00920d9c5b34055800600e47f79029029e385c0a48e5b02a236140738f56806f08ccb43403180062d9a002c00322d20012017cbe7062d00b634d84b08057000c7f78003005a361401b902500aa00c4249802b04b201f409e802f1cb605ac02b8baf066a1ccc1b08fcb16ce094c05a8be70712262c43481730fbd00be001802d005601f40d9802e80ab000c01580651cb601540168d85006e4094018807d046604f481484d71fde05ac0b780050c9608fc5d680810582404a040c08114d21fe43fb88c310d6159c0868386806f08cc06c804b0d3a00da06cc02d005601f4017403784322b8a017c003152627a40b5402d800600b4015805f04b201f4119813d20521adc9ed8baf187640941fc81f71c2e26b45498505006e010c34f969f2b4a24ec4f482dd0d1216dc1d6839b1cb61cd40b982d1201100b6001802b00be01f427f836113962a4a015c00304663e840158d85005a4f6c812402d80063e840158d8500fa08cc7f7802d1396385a016c003205214140019013056a2a72015c0032dee000c03e8233027a00ac06c84d1005a4094119821922d900b600181a08057000c02c8031005e00b401590251ed63ac470b90cf16f60f7c869901320123f2c7f783fd066e225a06cc003027a016404087f710d61fe4461807d046640a4002864b0ad206bcab7869f204a141470b8c7d21a63fbc06c8fca835f000c09e80052c96086402c80810fe620fc3f887e900fa3dac8098b8f20621a6c0d782618da62a6a0d7c00320263dac13095c701e2196c0d74219800648d400241af87f20a3a03ec003046604f41568fef00fa3dac4d686d50d9e1b5c9419029204a1a5c01e81af1b0a135c10c81611cb6015c19682690fe62274250857704c3000c1d6901318664beca0c421980063c520d7c003035e01f600182cb1b0a086403e8a931c2e3fbc1568233027a1b5c16390b91f424094814816b09ae17f4a38902f0d2a1fc210cc00304320b2c6c24219800601f470b8fef055a08cc09e838d10d21fd436b82c721723e8481294710343135c814407d834201f20fbc0031395068600182330dae39a481290132d3e361481480050342135cb258c5114225374303407d800608cc0fb90d31f963fbc156813d071a1da443483c10fea1b5c16582c71cd236147d09013204a0cdc02c803100fa225a0fbc00316ce26b405d8f6b1fde0ab4119813d0d9e1b5c94190250d2e00f49218a4316da36140fb8e5b00ae000c758803d0d2e08cc09e80052c96389c814838b09ae09a20fbc00301da2d9a0d9c1611e2906be4e589ac81ab09b405e81b308ce06bc97780d4835f4bbc0019081026e26e4193834f05f1035600180e7210206bc06a89b91b4506ce29980bd84da1e7c323824904325a1c63f86710366148c81c8703017a2414627844b03ed06ce0018219097228d413682490f3e098424289c9009206ca130c0032d0e12e4a299535137238d471c84a3061a160c7164219800609b4124831104da092413d82610182003410c80c917da1b74233847884f7000c20a426184da1e7c1308849198e1f12130c77d0f02000c124826104320c4451485a684db000c17442618006095c12d853684bf000c16142338006149210dc00304364eea113c5a5165d088600180e70206273c65e421b800619a417f83051bb1086600182490991085607380030586250a100c0030ae62da412d81fb8dd61a220fbc24903c907be001866083db000c1cb408b80060124141866f04f6281412b84b501760b9c0f683c10116009c1e983bb02fa3c020f6d32b140a07b40f783c1078e3bca0f7d32b140a07b418383c1078e3c320f6c0031e323c9c1838efc83d7000c33f41e580062e020efc003093e02ca0d9c0030492220a0d7cc35018217f434641a9800618e20d1c003183a10aa0c3c003008e18e207dd2ff160d033e00188828073000c0024023800600e436a8be70c7212ec36580231afa1b04513800316ce073405d83dd16d9008e00180390daa2f9c31c8661019e000c36a803917ce2d9c3658639008e03ec01183ee81f7000c3308639065e5b2c0d740cf8162537201cc6cb0daa02cc13f8c4d007201341f840b3800626b201cc6cb0daa3134007802387420cec39940158006251c22982050921003e5498003800611b40114003802a00e4ad28002800f5ad45414003801e001c0d48487001e11b4003879f252a1c340d4846f2996000c00a8321019e02cc07d81df1501) (q (ReplayFast.packedGroup 6 0x491c552421b80fa492c2d0407d946601f454d80e7153a2a9c0778aa521022a7c10d866b137a4abc550856f0c620f2c1b38a68843728cc553807d1536039c54e9081153e154cb2589f7246a5b8c550407d81ce28cc5538a9d0c5a03bc55289192102483454f8aa127fe13b42e4828d04361bdc3d8807c851b4834550856b21022a7c31e964b272a27dc534929903fa5b3446487a711a9086e54e84ed0cd626f495d855714d24cb411e818b13ed085e77e83d91cd5078e147823909ae0be20cec03f008602ca042c08501ce31ca042c0b30e06096c3cd92f307b901360b081e480070134001819d006202144f8419da15e021632e823280071b0c36586d3009a006404280b306421bac1918a270d12067432185e1025a491c91a8797000606b452981e32591067601c804d010a0c841ae86d314b2295c52f855f043627c2042c6d5009a0f04042819d08ca00e20cec2170da60f0491a819d054a19ec58c819105190a963699235033a085c01283c108ca0a341c5964b078632c46c48079015e0ef4b188c94851b0ba415782bb05490676517819d2065085e36980cb07822a6c54e8217051a48d47b18aa0842f18b41e08aa307d6157c2e68a690c9a07f44718829051a085a042c025056629641fd86d314ae009436a8a33010a01e41e1964b174d021652c83fb0da6295c36a8a33004a10ac398831f087202147ab8c91182a325221cc54f0ffa0f0c2af964b14bd10ae026843087f71b54026802507f610ac218c9f1006110ae3698a57146627bc03d87310856153c3fe83c30abe154c2868a5e8857021401f8b4e87f70094159c0ad174d0a362328a3281f70f0491a838a809b1b5402680fb077603ec4f8404d851a5694026428d87f6178407d90af0c62194436a8592809b10ac1fd80fb064a0134b53828d0169013621586d52892013407d90af251a1b4c19283c108620e2c14e83e109660aca218c38b054510ae36a80fb078242bc1fd86d30ede11941e086d30cf628cc52e842b016a592c4f7807b1bcd10ae2a7868287f70094162c3c100720aae2328ba681f702b41fd4085863e4c9c1ba4025803203ec3bb80ef0c8e0f04a65955912f2598c38e87170da61e5c36a8731005a021452a82ab035a0b14867802515b214a4b1e83ba85571e5c016854305560b149d480b285571e5c155817515b25094ad293f902d623b207dc5e50bd2176c2e1877701de0f048e395fd0f3e25e4b0b8039199210ac58c80fb142110ae3cf842b16562bb42f78a7e885711944f7875125fe55542ac8b0a8843141410791e8883b406480f850b1c150fb65b683ec87f70f04231803883d733d40f540c3863607c43cf83fa8007000c061431180060c4220ac0030ad90ed600183b48827000c34244118006183a207c00309490fd600183f484a3000c128440d80061a421c1c00307050a7e001829e87c3000c1f043b980060ee20e6c0030399082600182088687000c1a1440580061af2200c0030a2d0ff6001841087b7000c1ed43fb800617ea1f8c00309f10b9600182e4824b000c09243ef800610c21f1c00318b50f7e0018c3e87af000c24a4245800609121eac00318bd0096001802487a7000c614432b80060caa081c00302050cce001833287a3000c43843cf80061c1a13cc00304f10f360018c888793000c262428d80060a321dec00307790efe00191768777000c62e43b180060f421d1c00325790e5e001885c871b000c5c1438980062a2a1c3c0032c690de600183d286cf000ca4a435f8006565a1acc00312150d4600194ee869f000c9e242c580060b121a5c0031cf50d260018ff68673000c5c343318006141a197c003173107e600181f8865b000c9bf432780062aa2190c0032c590c6e00191888633000c4a3430f8006386a186c00320590c260018e12860b000c7e342f980063faa179c0031cb10ba60018e7c85af000c7b342d180063552164c0031b690b0e0018eb48567000c75642af80063a4a152c0031d410a8e0018d30853b000c75742998006327214ac00308b10a4e0018456851f000c7f6428b80063852141c0031a2d0a060018dc284ff000c6c1427d80063bd2137c0031a8909a60018f0684a7000c6fb4239800635aa0fbc00308b507c6001845283cf000c7e441b3800635920d7cb1b01be295a0d0c0df165905ce0018205090611620b4c0031e25052600182f281b7000c25a40d98bc607c2063ca61085e27ba062c401069502d61e18051137642044ef89b701ce277497791c713a626e44ec867508e21ed4328883724fa276a057c003056502064a7913a80fb000c04089ad00060204057807d2102039cb43937b098a00fc6e689b91a41020600187330e3a1c5c03e8081210203bc073864704ae02d49cd876904de4bcc482894d078215cc0638a9326f6270cb1494bd0c621d9c9d480c5090e26e2062c0030189031e84080ef01ce031c11c86310ece0a52062ce5f1c520f3472a40b580061ccc03e908101ce00acb438a930bfa30e44dc8da306123932057c733000601bc03e80812102039c05780c506625a1c05a40c580062a4c163937b151624ac4e940af800648d4037807d0102420407780e700560314869928d015e1da4146876713ae1b5c4ed9027205902be00185fd198e02bc61c80d51372395c6d180db1cb10316001807d2102039c05a96870bfa) (ReplayFast.packedGroup 6 0x184004805502ee02d412180f703fa03642f180b501ce4d4c07781b5166a2c8c20f8a712632547c58641b5816a039c07781af164e107c0dc40f7a102039c07780f682ef420407380bd01de0184004964b080605dc53d81b514f905deb2580e701de05dc0da8b2714261d243c381b9a38e2c220dad64b01de24240c5883d143505de84080e701de2cbc5908a152daa109c8e38b0a80ab420407380bd01de018400480552c9645a420185ab22f6180c3e287c70e1a11bc0da8177164201c450a417783fa45a42d5917b0c061f1c23787c50e4a1c342e1964b01ce03bc0bb8b2714262ba40db91f30b021e2c2f94177a2d216ac8bd86030f8a1c34b2580ef02ee59940c58a1a836b2a0c53d8a7d125e51a202ad08101ce02f407780610012015407bca8314f651e453e92af14fd015605a908101ce02f4077800903fa015406ccb2f16422cac0698561093a504446488b480ab02d405e80e726a603bc0048055166a06bc59340558012130405e80b503fa039c9a98061083e137c02a8a71217a4c640d7806f036a060406c8a1680ab02d484080e701de002402a8b090caa1e0c07b41af81a64c3c24e88b1292102f605e800882ef45a4b6985ab22f61c344b740bd81ce296491a8a5d2102296c2a984c101de136453040a5a7be2ec435b869f0d110206514968680c305dc05280bd24ee014472080ef070e121c10285bf0b621e0c92f80fd010206bc03092ef148101863cf800901aa27c45728061140e4d2c675882115d620345f9937715d106be5308af101aa27c2040c4870b7e0e1c92f80fd0f06014472080ef06a20e5c00481af14c2286c58880d50ba601dc0dc82e103aa202c40f91532412264c0c08b03010201fa0eac07714c24ddc0e2c0e7164d06be2d885bf090e497c3c186470b560cd411a80fd00a239040778009035e01f435780f101560dfc6ae9077050e420458541af890e0d4453540bd890e1e7493b8d77090e16fc2d88cd50f06191c2d5823514be02f40288aef070e030407e839700121c34391813520862cb402e92e90a7e321c460807d101e056a0c2c07900f905deafe8dcd090e0d444ab826d0a36058438286cf0cc602ca052c0df0c9657f41c840098012276c0d780a52c962842052c1af0012276c0528a79047e05dc92381c482ef06bc00489db014a4cd453c40a5814a2c540c2833514ae08740bb8b1903b60754038c18b0c8218bc9a6904700e2006a0edc18b0b961904317950f08e220cc823801b20d61ea42bf40a581ce06ba038c8330f522432004c071163e02940d7800914f2076c7d38a1083b705dc58c8a5703b62be40c8813d03a206b436a82d9015619ec15141db82ee2c640d78185001229e40388b1f2c1a28442e581db160e324c36a8a9a83b7002488b8a7882ef48d40d740818bae18c486487ff09621ac40404071801229e40d780711c822842038ca5700e22c640d780e7162a034c0778b1d001229e48c28c2d119a19ec3f78af9194e4a1c5834071835e039c840800914f215bc3188366801306bc52b8009163201c40bb858f163a1f3c58f80e721022c541e58b1682ef06140838a57043a0cd40bb950f11e2075658391c729b505de57c867b14ae07f40d788331052479c0738b1480e3002458c81af043a04f48f04009830a041c52b81fd130e18a40ea8a11036e172c564818b223220cc41a8437105241ac40f965725fa47344c980d10d260f1c9e3807100122be43b48177071e16d20eaca570c5215ac0fe8641030a06bc4c481d5163a03bc58f9645106620a43cc83e505ea039c2758b1505a6464458b819109ba2be49f4896505f907563e78b1f035e295c0739081162a4aec58b418595ce06149778b1e830b061453c81d50f9e2c7400181af01ce2c5466889db1422295c88b8b0703b6488c58c41db8372034c317818b0daa01f416c88c70f5e292a0eac18514f259a40d7418583aa276c0d78185163a03bc58f87990bc2295c0fe86410c5e000cb25904d1422528c91a8b15162e2c64276856b0036234c23a8827160e581c5fa41d5835e061458e821d14ae262409e800301ce2c5406992bb162e1c9c92387330d961b54121844300fa1bfc1c084672d0e094a0c2d2ef030906be6128a5704c22c1c0d78a7916360754573950f106a207c1468a110b9e076c57c821b2b190a364c481d92b1909868e3958c84372c6c3ea8b1d0eee1e7c94a89890e2e1c742878b5e83ab2c6c977956280fb01f44b481d513ee2afcaca81d992d600920eac07d2b2a01f40ea94cb157d075603e8aa3153e07542ac826083ab01f455183eb14d228cc31181fd153e07544de81d1048e06dc4e3922708de2384472908d103e2b2407e86d31536076454e83550e1a221484841d9a85e173c311927f1326076424d8aa1030230020eac1b70aba4d7451e407d946601f43e78aa50436039c54e81d5246a2a840c586d3137a2a6c14683f28423062c3178827116223145ba8210854b062c1f9428d81ce11a20eaca330436039c1528469153619ac4fb89bd00fa25a41468a6903fa039c54e862d25761f3c54f8aa5246a2a842e3849d116a23240ea857a851b27dc03e823d05190a9603e86d30b41086e073807d153a0a3451982a5154201f43cc87b70c7e08fc120821b14d227dc0fe85cb003647f42378407151a0abe1cc831a854b18c410d428d8f9e))) (q (ReplayFast.packedGroup 6 0x4bc5888083002a279409c9395150504e65888083143601cc597800715e22984086847102722c9c0ed8141166a483400441399622039c041ca1b00e62cbc00a89e5000e2bc45308b390836091c2e78a832d825ac42aa8b03164e097c0418c52825f2c440398b2f002a27940038af114c22674097824104762ce4541810d2a1e20cc153906b164e4ee4004924d166a00e412f87af11f23dea097cb1100e62cbc00a89e5000e2bc4530899d025e2ce420d8a83021a543c1538b2702722cd492693b9001104e62bb825f18a504be588801513ca22a4593891901b301cc597800715e2002402a96dd167903362bb83ad08ca1d443b3830c80e700544f280cd00e6298406c8a8303fa1904b258a1b025e2c9c09c8833105214043d3919a827329840038af12a1e4d3458884770267471c59e412f8c6613bc9a7904d0b52152c07e81611592149c99c8832819b01cc09780d91506001c5788a6116721714b609219162101ce06c8a8300e603340044073966a04bc06c8a83002a27940038af114c201cc50d91cf16721734b608b11238e00544f280731436473c1a34073825e0364541800715e229840398b3d08ee271c91a8b3880e7174c09780d91506001c5788a61246a01cc59c412f825e0364541801513ca001c5788a612c9648d450d8b350316172c3149081167a11dc073934d29f220b4593883320d61082097c12f00122ce42af8b27044600a2097c0d9019a2a0a06cc01513ca4b1420d40cd819a2ce491a800715e2033459c9081167a11dc3cc80e7164e190400a89e514c22cd400d964b143503364ce89972a89005600a8b3901b203342b18565164e04cc00440cd800e2bc400a841b150629840fe8b390c4604bc00485cd18c25b04066412f81b2005459c812f164e04ce1339544825f298400a841b150607f459c8623000e2bc408388e701a605641bf80f78dae01f206cc00715e2005420d8a83020e04f41248b39165e04dc2ae8e3680e75b0403940cd967a01ce8e38b1080a3486c004401580a204f40038af114c226740738b270c5a034c0668a83048607f408385e301b2155c0398b2f25261b5c840806300fa2cf41bf9645106620dc414880d0426479c0a9818108ca01bc58191e50d9a1b144d983a100290366066813d00a2298454182430bc6001c578810703fa039c59380d30c5a03648408b3d2c8a11dc419883728ea20a4406837d06fe084c8f3815500fa0604232806f160647943b4849128be398206cc13d000e2cbc09b8bc909a9033653080e7164e034c028800715e208f450d812f019a2cbc08584ed01b201849068b35042222e4ad587ca81b3001c57880cd165e042c09780d91622039c5938b3d00d211cc3b99357117e247438040cd80a208f450d80cd01b203dc028412f81b201440738b27027a155c0398b2f01ef42042ef86512562416c2ff822d0456482c0e4831a81b3014411e8a1b133a072c02b80cd0bbe19442ff80d9044e4a4c905877f136503660669235166a19442ff85df14c2039c59380d3027a267406c84c320b6482c9cf8a8705161a643d88e2281b32984069800715e22cbc034810b09da4d5c45c8210819b29840738b27027a002403982a509a5016e102847f07320a4a02bc0610ca2180c5b5405194c2364459a934f12322c9c00480d309b5001e9be800714c2039c593862d00a22a0c0a38b2f19a2279402b8651001204cc59a85d701a6120c8fa8a1b0ba601dc880849b0b1a060489a84ed044e0a44498805a80af29840738b2700a22a0c0a38b2f09da33444f28227090647d450d86030c620f5459a818b0521014653080e7164e4bbc59e821d00a2279491a85e7166a180495d856b165e1c9c031895d0a920cb400484bf08fa171c09c8b1080a329840fe80e7164e4bbc59e964b246a286ca518b35019a2cbc0c585cb12120024328879900e247f4345846f16060abc588400794c24bbc59e800700a24df40738b2700ae0f0c06c8a831df23ff41208a1b019b18fc3df87b9246a006c59a405794c24df40738b27000e4bbc59e813d01a603342228b2f00ae2a0c241837713e25a1c70087bf1bf10336530937d01ce2c9c0698051000e4bbc59e80fd019a2a0c0fe94750f7e3ff2066c0fd14c24df40738b2700a24bbc59e848323ea04bc50d8b2f019a13b445c853d0f7e3fd2066c0d3100e22c492c91b7277e594400480fd00de126c2ef888f24bd015e987970080a34bbc01481c514c24bbc59e8799000e18fc27e8051150607f491a8b350ad6015cb2594a314362cbc0db801b0a02172c3de88330fd614d4564405793ca179c0399431044d014627e800719a20144039855720a62cba003ca6101ee2a0c0fe8057164e001c9778b3d0c5a18fc3938b2f09da14543cc96070532033207bc057000e4df4668968714c22c9c06b851504a5015e073937c800f1c345308727165e015c07383e308362ce400389e480af29843938b2f13e21c349778b3d164e015c06c8a8301ee15542a98b3900121e643458b1108fa0cb432840f794c2036454181fd09da18b49778b3d0c7e03dc5fa8b110ee611d46548799123503de5308b0308ca0a3a06cccd10835015e5308b270e4e2cbc39089f10e1a26744f280d30aae4894541848302e60f343d089490fba00c4007805704e6089205ec72b090a52646364055a46a420407380bd01de) (q (ReplayFast.packedGroup 6 0x1a7c02986628237029407390d301b618042a68719258a4fa4302860304ae420409740b784ae1a7c08d8688814b036c07390d300921804b4380f3016e153438c80a501b618049f486050c06095c840960d025f1a7c0a0411b87fe1da451c40a581b618042a585bd0b52153438c93e90c6217fc12b801921021a7c34480a50daa0ffc1dd40a58d3e095c3218007147202943b4876717562ef43ec9407069a3f1206dd24b01ce194408d812f09ee036c05a81470596129c07f41478d3e1b6cae5951481b7046c09784f50c2a184c073865101b61a7c925825721024b145f786db059605ac869814182821a22097d2450a95046e328869f2496095c00c80e7022a1c64ae5854522f604bc08d8161001e17f420a857c825f045488585e322f6039c38f87190d3e190c2a28257048608a44d1411580321cca052c2c70149036e00c95b880a7095c18c83a9031d006600c8163025d0066398844500a604840968159003208b40738115064213cc097860101b61522097c731088a05640298121003208b42f341158e621114029812102b2006411685e700a604b491a86030c0a04541f381f6822b1cc4300854902b2111400c822d00a6048406dd291048502b620783f505a20bac0d9405380321cc40ac8445045a42042489235015a014cb2585e30bce5174a06816303624792029d08100a602b491a8767000e06b43e782e4815b014c00c873102b211141169081092211bc95880e7246a1a641cc811524c6152438586010c26185488581f70b86178c06d80ad2d022252056c39901fa001c03f955126a602b208ac0190e620564222822d210212441cc805308de4ac400480fd246a1a6432185a90b7a16bc8858a390c06181430d8125069e001c08a80630ba25544b258403015b2d54462908d11e2326a029c0190e620564222822d2102124491a924b0c02180c3028549069e16f402981730be1014e3bd85e10d861b5432180ad03322eac3ee4019834600640bb814702c61cc4300854909964fa430280e7256248d4a4b84450d320d7c196870b025e036c0608053079d068e0d186d502ee051c3028603246a1a6407384510bd6169c14a41a3828e1cc430093e925621a6436d81470c020d4419681738e6215242dd93e90d3204b4375896502e505de0738731088a05642798103028e18042a485bb27d2181430186990346592c090817704a9068e0a386050c06068cb0680630529068e0738731088a05642798103028e18042a485bb27d2193c3028603246a1a6412181ad227a05de14a86eb02e612c418d4173822a26fc46841638e6218042a484cb02b24ac4222923502c605dc0b981e924b905ce1658173035105de398844501ce3d5c0ac81630c02152426592b1014e02ac021960d00c60c820b9c6d50596421c20841478e62056495884450d32442c2d485e324c6051c02e81630156497436382cb035212c42084147a21616a40b9814729da179a0b9c731221616a42a486150c26498c2f1924b01ce4ac491a9497088a1a641a882950526420c06d908703de05dc2f3817313fe014c12a839910aa0b3403e80f104c505de34c910b0b52498c06d924b0bc61cc42a486132562111496280b5091a016c42a82cd00fa0b6407896c482e7442c2f1924b01ce1cc49589235292e11142f389ff00a609541cc8855059a01f4078888882b345a48bd85a92925054e2d6822b22d1050e2b082a4828307dc14a83a5092104e61d083ee825f04b484141158dd60b9c0f0800d003a32e206dc0e70e1609aa061ca1313de11941f040b988ee1e8a04ec00700fe326c3e78a63143a06dc919408582be05948b4814322f501b601881a3017648d40d480e7008e40ccb258dfa8003000430286110c16185c03685210d461bf404e832104422242036c001254a0004073809d00da0814050406d8002030c042809d0062085439985fd0c0a185c02589eb006202e430581cd16fa081c150896100da4d0c01184cd2be9030e00080b90c3d02765bd8085810a039c5ec40858002030c04e8b7b01b600c45ab869d0109036e061809d16f6000429086a30dfa021419040c388261484081409d813a1bf438b80010c2e185437a867d0cee19bc30586110c0a113c22683650185028612380ce813b1a740008617129e1f14979808506e200c41ef86d7062a42da045c97f07d1021630b860b0c22181418988908003036c042808b1882000404990da8117021404580a0810b022c04280db0d46027412b811481b7022c04e800f01b60004355825701ce1b5436b90b7005218d420c83291209036e04580b2813b2dec045809d014103660fe859c81430ce4059825121b502760458b7b010b0c8407380850979022e0738521011602745bd869d00622b5c36184bc813b148404580e70daa104c4c7802881171484045840d000315bc00090b68117148428c851f0c32024c62081f88107036c067831101162b7a039c09d001101a61b18b5e802b02840044007802a279404180072c964862003c083025e03640398b2f000e48d459a91c700d2039c593842d02671b5c004412f96721f4409940d980fa071450d8073165e00544f2800715e2298406c823f150607f4978883309a641ac414818b156217b494c40d980e62cbc5308d91166a24640048553240d020e00a89e5162204bc0418139150608fc9a78b2701b2) (ReplayFast.packedGroup 6 0x32c400c80a1006202b4036804b0e6248d405d86b708d6011c05740bb86e60dd42418a6c815f1a244a48138814300c4190804d014202b638183408143000c190806d00960206361801680db31fc195404da5de00c4190804d0e621a6402580cb0052190cb258cd101ce48d4223829700fe01a400486d70ca2177c48c85ff02c205941ba8589182a57b2034c0070b9201b2030c6d30011013619080310e620134b0c8161248e4bbc4118998809b00c436186990006012c00bc965144e005a025c0310cee1a0433e87dd0642012c02680688097012c0e6848506ed012e034804b039a19f43408677064200c437f8a29175a0184154808080c32f6436a867d00c219bc91a876303510206026837480c3012c01880a10aea05ec0be80ad00c243c4049832f010102b6340867d006219dc19080a10a462a3c3ee40a18642011c03481cd0d0221d424280a1015a00a40508681006219f433b87dd0c86073419080470d0201a43f18375009600c4373867d0cee19bc1008bad110e0aa41f78631075631e412090a4815b00c40e68321008e1a0403487e306ea012c33b86ff175a1b5415440a18dfa00c2034c03100d20c82040c6e70cfa0efa034c67d0d0219dc04086fe80c300c437386e90cee19bc10083310c31012e33e86770cde1a045a2803100c2012c37f8a29005248d42fb4061839a19dc337832107b611f4103837306ee061c219404b8d42000a01bc03105ba008e059803100460fc405d80ed1905008e01880b30176008c02583d1006e03e2011c06900c2008a034c06900c200c405980bb01ce04b2034c0610062077c014806100de003c1da806901425bbc233905e80c301bc00780ad006202cc05d80af0ebe1d843ac806116da2d0c0978009082600a497996372ae9018605781150eb21d84037800f015a103420980930c6a195c0308585025e00244f989270d662b3a030cb431ac202840308c72822b00c405980bb2d0e31ec31a8114815f01bc00780ad028200c405980bb0d361b4c3b19441210e1ce417380af01ce0fb20a0c009025f135c122412d96da0fda076c165019d02b61a48307015902be4248028815b0d2417f8f74811b18a48329330806f00041e9400f801e02bc01b8219052d00de057800f0072039c3988037009233d4046812d21a6315c36a838906ea01545de4037807202bc0738699006e002468681e3015a0e3407684d705d60b5a01bc00f007200dc057923501ce2a3cb2594dd0da617dc0d44037806e003a08acb432e1a093406740af84661ccc007812f006204545be80af01ed04be08a800f025b1b5c5f341158056003c0048115009242e40f182f10072065407681b2822b00240078e6907e200ac08a81e281db0c1426b81e6801f04bc007812d01da05aa097c233025e0c84352812d076e00e491a964b2ade050400486d30dae1d8c31283d700fd05061c181e30282135c14182ef0365050618482ef060904be11984ae825b0294096812f051e0534129412f82a2052c145412d847209fc0a78282819305b406480a48257059c68780a4824f07ac0f2411b837e03ca08ac2450606135c16b40ff884e1dc4ae1883511ae1e4207dc18b127d03ce07a8202816b03c413440a5816a0f0c8e3824a8133177c00440978ca20022034c06900c1021655a810280d3121c034939513321b3448240698da6018e3ea800680a70c0420e40198032014c0348063016a02140594063812e002409e806900a6006407380a505ee018cb068098814b177c261939f0b15026609e806900a600640738099279a4d6c05940998266025e268813d00d2014c00c80e7014a026404b8d8905ee58340314097812e0f2204cc05300320262052c4d1027a596c059406981f6002491a80530032420407380690b8617842f1800700fe02cc06580b7016a4b14036c7cf14c628745948a8503161274a674069814a045400c805301661c6405d806d0a8e16f407d80090e3e48d412d908101ce442c301860500d202d4246806320662fdc92f84490772259405bc0f3000d01a600c80a5025a045402980b317ae1c6426585bd0e3e48d412d908101ce4b144c5964b01fe0b8c237849100d202dc03f40ff878209540bf802d06b101b60298019016601b488591690c024a6a036c01900a602cc05281150e3e018c38c910b22d218042a5822d063600b403640fba46a014c00c80e70986177ca43933f009602ca079c07f0f9e036e5318a1d02862ca2061c7cf000d02de00387cf14c628745948071150902a605a81850011029602980190061014e06180b50152029402980db0c024fa431886030bfe095c00c864301fe003c399869f0182123403187190bfa0e4c095815316920f3c05b8cbb0b56189a061c0a900a6036c31880192c96030c36a800f02d60304322876907821d9cb0d825507160b0c3d88ec08187592c06d80a9014a002402980e70c624a3400c807d001e1ccc331869f06761c642f083ff078205d407d8357018502a606d860101e6152c26580a881e70174054c043014a0b2c054964b014d029602980e701b618c494686010032177c927948700ba010c16595a522d2003c21a8e03039d014e07380db0c624a343008053249e3d5ca43405381b61804073804900a64bd4093812101e5014e07390d30092095c052811b18ae05844ff924701b618049f486050032)))) (q (q (ReplayFast.packedGroup 6 0x2ca43cc82df06b6247403e88bf19b641bc00440d58026039c00d85e3011a08f4317833500c614c4b25958326f606fc05280d301aa364459b814f020f041c45d414f8aae042c32193a52916002425f86591736001c2e0874928a23892083c55701a613b445994910a26126c37b881481ab1e64097916f05bd023619a801b00c614c4009964b014a039c09b808d066a006c03185310026592c09b8491014a039c06a8471020e2ca438987990d15041e0858cb281ab006c03180132c9602940fe810b01ce2c24589862d09da1c4c3cc859b2c85023619a8491021629dc53d81071965018e00980630012006c073801916422c2c0a780ef12324834b258007047a2cac0528a7d0b925a743a480d303fa16741e0808d00fa060406a85ea829f018c004801902822cc20a3d2470185018e0318013028e00645984147802604e626880548137026c05240638026006c03180d9ac960292031c0e700322c842b080d3027a006c268833500c608f4ac1937b1b222cac99b92c080c71edc07380191642034c09e8b0b08e61e6419a8137137229f424881fd2a1e1a2c6d29475106e0cf4b438cb106fe2034724807d02aa0c5c67e401b8026036400c813900c62cc458584730282002400d92351655006e00987990c7e00640738b210286006c0528a7d025b5b7c06140638272004c06c80e7025a2c24594877308e61e6438987c1123a247c45f883925e229ec3e78063000d04b609c801301b2006407384ed028e2c4c0a68009246a2cdc0ed8a85272a029430480d3021604b407b414d8aa648d4b718b36828f004c3cc8713028e0504004820b246a2c320a3c7990a7200240a0c6d3018504e600980d90032039c5068a1d142628543cc85390012006450a871301ce284c3cc868b05be27d448e9395117e0294097c5572865036600981391266015448c80d9025e090a06cc0130272015448c8a0d01de001c11f86d713ea036403e4139802603bc003801900aa48342019185118a233484687ef01f2260458592f114ee04be366851a825b0ecc403880b1172207c29d85952d45018eb6f80a50da6018a08ad3cb08a1041e239819681f30744003928700fd03b6233800e81d743fc09d40e582d6029206fcd91002502ee91a80128163006400940af9d9e0bfc77c40ad81ce004a055ca7d08ea2cc2040c0d30d525242031ccdb0011013e3b480250fa61b240ae404d8482029201cc64b0025009616e804a803b1dfc021801d074e2b52009c04d0003013c540800104da1e7c102834f090e241438291c70382018c00980252b2a00e43d88b0f1f2e109459c406380260094aca800125de577c8e38287161d00960278001133229ac012404f8026000497795df238e2c3c23881bb0102266459c804f0ee22cb4031870d072204343b881bb08e21ed436b938f0011018e009800125de577c08680390dae00242e8806328fa323c2338390810300048e38013161e02045968999009d0206009800125de577caca95c3106a21f48cf8b38804b004c0128a8280c71304939404f94ca1c8c4cb82232aea1ccc49a85bb24c60dc2026c01300c500963ea8a808027000400980251b1e133caac871d0eee009438b850f12a1004e000802503b2342c12e89990da60e5c97794cb0012257c4a1899112ea4ee44c0400180260a1402780a5000226640268b77005200e43d7808101561b2c36986d50d86002455f8bd100f202b45ee84e12aee02bc2318d71053e0f043ab8a28815f00a401c80011332020436586c309ba2e9c00b835c815b55c441283c10d12118c26e40ab8052004c142877b009e01343698bd90156070c05886c3152e105c016808100722e9c23384dc810301345bb804f014a00045968b3b00521b4c0048cdb1182203c47d804d16ee013c0ad80a4802700e4009804f014a01345bb802901020dfc47d408180022cec1fc804f014a00044cc804d16ee00a401c81ed174e1e9c2338bd9157e534c1ad8b2d0d862e5426e89651f11013e0008b3b058a02045ee8999009a2ddc0148039174e119c056877b0da6445c0048405150255dc23b8071009e2f8c26e85e9146102b601486d5009a2ddc0008b3b050a11cc01c84670f5e1ec4162808117ba26640148abf29a602b45f18809150212443618b951f4a0b3c1ca40ada53222044894081812600044cc804d005200e42b785db0ebe55c45d386d50d86534c80087b108ce1ebc7d487050dfe005a027c001009a2ddc59d8b2d0e2610b2009c2ab07810006014806110460134014803909a2013c2af85650ab255dc052960309de541c9f480130002197404080eb01ca28b41508b8b073e04944d3401380261012040c0010cba14a47e88703002d013e0408be3009e1fb4162404f815a013c5d940ad81022f8c5ee8bd9157e2a64475880f11c2423401485e909a201345bb8039015a2e9ca8782850162070c3a286c3159a09c40c0820f2aee07cc0fa840502ca01bc54b8c451e623832056c04d16ee02945e8810725d9020601488fb00520204142807b015a43cc47280af078255c45ee881f174e037c4c981b7176502be40f807b0852075c0c48ba6815b188c5d340818c422b1a036c2730e0a00c2026c02918e6000c4f880a1009a1c6c37f8732809b095c34f8080808f011c1e0804d0642039c4e180a1006248d414b93a90df5011e026832101ce) (q (ReplayFast.packedGroup 6 0x491c0108106803b00a400e802f00cb350469e82b51a8500be00e82ad005225f401780651dae36ec0a580a480cb0adc02fc2b91de50076014801d00be3b6c00e805f23963b2a02fc02900be3b5c15d8ec280bf0ad41588ec6803b00a402f801d17fe301c15a8c0e80bf0ab4805869f020e05945a98020803b0ab401780432b4a007402f804b068a032202fc2ad021e0174064401dab4a024c156802f2d3e010c805825b005203dc064805d068a012c051805f02f21acc030800700ca03c4063842f003a006c0468a0680cb3bcc7868f091b823c2c34780e110b6006c451896280bf569402182ad005e03241a2804b018203dcb4f900b04b601940e3806100bd0196ad2804b0192017407b810b01260ab4b4f869f00521acc2e0806100be00741cd8a87011a03aa02fc0f1016a3bcc7868f091cde3704785868f041e0382025c19b037a07ca016d247002500a60168065055a00a4ad2969f0d6e2a5c02f804318760964017900b12760b6c045808c80530ab40168065014e1adc54b80290095029ead2969f0d6e2a5c61d8259073a0e6c204827680cb04c435b8259055a27a460194e5024e07c435f83a50fba0eea025c02d055a012c032812b19ea02f2032c02d0d3e1adc12c82ad00ca27a460194e5211607c419683db074a0e641508175219e064c9cc8379042e2bfa025c02d0d6e0ab461d8a972d3e2fd4ad2402d8d6e0964156802d1812301c7638ef3057e350461d805f152e059c09380310642012c34c803f139a05ac1fe80e3014e041c0b1416b807e070c4bf80a301c500b635b816700621a6412c82ad02d604c454b804b0d1230ec014802d073a0ec41e0416b82ce00c434c82ad0d6e096460194e5211607c4025840b005a1a241d883e90781059e15689e9019205ac0b38361063e1cca0b5c2ad13d21adc54b8131826205520b3c0cf0d321bac3858125a69e004a05ec27d0f623bea014c1f1024e11f41b580bd06d2096435b8c3b192a002c095812502ce0b0415e8ecb2b461a7c67a83191292185437a80170042025c014416784de350c15d8d3b19ea11820b2c5e10025058e08585c0808b0114096416182a6047496d415f8ece0b0a0aec089012206fc08e80f2827b491c0034009a6760022053c13d014d028e09e80a2826b04f409a415b827a0a220acc13d048504de09e8136814b05c4052415782da02920aac16f0149025604a80a4813f027c052407380e60292090c1210149047608e80a482a708fc052415182be029208bc1170149046608c80a4823f047c052411182220292071c0e3014903a607480a4829f0594052408981120292048c0910149044e08980a4818b0bec0624033893a00ca057c0af02d104fe2e3813e810318b4040414d8c5a06ba0a0c56107e5049e093827a825f169c13540a789a2029a096c4d1096d00262748008812b0254004409f813e0022085c4e30011041e273800881ef1394004408f811e002205cc67d07fd0236209827880d737ac98540559172423410f91a303762c2200dc013003203dc03580550036023450a8241235202e2046c055003602348e38b30811b023402a8a7d003611dc3e7800701ce4c2c590875f00e22caa07bc05501ee041c00c8afd142a5c14b50800708ee03bc5984107ac9601aa07bc08d00aa035600c8a7c80d70064052808d00aa0cd453e89b9026e07f40358b2b01aa2bf407b8a1504862b240db85cb063a38da07bc08d00aa29f40fe801b23522cc4b2287cf1066001c41480e70412590459040d583fa5a7423291d30b3225ca035c0a500aa0cd44c88643003615bc31885d701aa28540e180f715fa11940838b310f0612041a589ab28b63ed40358df30a5d041e046805514fa07f4b22883301ce20a48f38b2081ef46a455e80cc81ab175c318808d03a218ea046c055003602340589117194e033600387cf166102e60a38b30811b004c00c801300aa006c0468ded025a2cc2046c05515fa023450a8013014a119457e818901ce2c8491a80d308aa2caa046c01323ee006a031c73700f901560098055011a001c03187cf0172592c91a8403143a46140a688c5001242349ca92f1150902e604680070f9e015403184fd0a62029430480d5001202e491a83c1019a2cda06ac08d000e018c02a92bb1936034c3e7814d255e24e48978b368173015404680630bbe001c27e86430a62006c052810b01a6155c3e780b91792465426a8a848173268400d8335026e4dec0e58b9b293e016c366894881532a1450e842f23190236046801b01de0154b2596df249648d4369800926161d1404384a9166e285c08681aa811b0154052810b01a61b5403e837f0da602942ab80a90012055c8ee91a280ab039c04680a5246a2c8cb258a1300aa4e5453d810d159220cc369906b230a001a02ac0e7246a2c8cb258a130012015459487cf000e1b54b6f807d14f601ec05c408d81ce018c594808d0012336c460880f0f9e001c36a815b00f90236073806302822ca2031d1c700370cd400d80630a62004c073964b014a042c046805501de483400393532c1a04dc06a8b0914f607f42ce80f681ab13b4069855717920bcc26a87af0f4e1ec453f96fb0b920834996408d866a006c03185310026592c05280e7011a08f4ac1937b0c5e03545848b13020e04ba06ac01b0026023411e81bf00c6592c05280e701aa) (ReplayFast.packedGroup 6 0x3ec503808700e5007e00d8005001e049457480131b222bb40168007014a032c07680e301d2006401e8155255e04ec04c80670011003e00781250196004c6c88005005a57c48b4840301324bbc034400f824a004c6c88005003e119c0079247010a055c08c81130052178c048804a8053001c233800f00de009c20180d70df21d2401585f7061d007e052801f013e00a2013ca7b142623cc591401f814a01bc0ab80fd006a04940098d91000a007c02c80131b22009c5918b2b0aa600ba013c027006e168c56440379426204450a402794fa42b453d401f808a04b407480a4800b004c00f8153269e007c00280cb007e004c0a99247000e009c08e931e804f004c00c801b15d200f4957805a800b004c00f81531b22009c0028037003601ac5728ae9248e02cc0038769251a01f4212805280d704740ab405b813245a2013c01f004e00fe00981531b22001400d8aed132a04740aa803f02ba17842014027803e004c0a98027027900fe0a9815719ee038c07481d2804f007c02d80050026054c00d803f24764b7c07e811d023e045c088897515d200f401380e9014a01bc8568094807f1f3c00f801302a6006c01f806b02a900fe3e7801f0026054c00d803f02ae01ae08e822f22c22bca01fc789003e004c0a98d910026007c0a9815101ea001418f832501d2038c00d8705007e009c12c897528de268201fc08902290016009815308ce003c02d808500d6055c5d6803f01e616b4002406b8026054c02d8d91248e001c03585f708ce003c00d811d02a207845768749064d01ae0428467001e00ac0ce86f900ca08dc707405b8026054c9a7405180a2004a00fc01f00af5834009401f80ae001c00f801301ce00dc035801100b6067c49c405b802600dc02d80e70022067c3e78b1280b7004c073801100321f3c0cf8b3100b62ca2035c01301ce006400d8a0715d22b9401e805b8aae17540098631012e4d2c03b94de803f001c01b801b0806007c503916515c9007e20180070026039c3a4801f08ce034414d857114260c3c37c85f70055007e009848313e2301403680970026039c00887c90026039c05b4011803e00445a0810280af004c00c80370092015c36a807d00e21d7c035805a80e3004c00c804901ce006c0388a0715d22b9402d8075084618c4245809680e3004c00c804900d701842ad80790ff9016e00980190092039c00d8a0715d22bb4040849d00c1015e36a815b00c100de88b8036808f119c5fa403780ae12240098161000e01ac0e594770032039c31787cf134228745988b290baa034c02d809701b601dc20191010bae126c61789370f0a0fa401b876103f6011a02dc60300b500de00980e71652034c0038a1d0baa006459889a10c86025c06d8077080644042b785d70ec21d6424d89370d6600dc34440578026006c02b8bbc80d7004c00d823d223e02fc0a38af280b3026c014404b8096009a024c03d00b2012400140598082004c2f4804d22d10126024803d142a01642f080e71642018491a924b22d22cac0a98a7d00e217e423784671809016601c8b2c8093004c0208a150bc2039c5908061028601dc59596eb0c621d7c0d386d5226a056ca90840101da1c12021c041142a08740ac8d9101ce018459581431641010601e80030026010453e81fd007a03bc2c78b31015a2cac59080d300c201fc2b0849d0086016445a806b11920c2c5ae87af1985010601e8991034208f406e804910da010408d808f00ff06945958181028202b45904043807a03bc43680590086017e0738b2080b301bc03c80ed00fa1da439b86c9004a0512021c04304122c2a024c5e1047a04a409180dd10da012c336404394fa02acae0908f26ed00f600d8aea806300b401840358242055a018c02f000e004c8bd80e7003245a430185ab01321f3c018801b006a1f143928ae90aa62baa01acb290aa62cc2018d61f14b100be0178ecf00863c7401a8149003a093c41f88670642032c01890af1df21a5c01e8013070a3644af8924722d2490c03f801b0132136c52c4043806a00bc018832101be0a5a017cef9005e012402183251e42351c02f80290ed2007401a8eeb02d23c2c1638edf066e016457083c7078a0ebc7928e731e0654641fc8c2080bf3be4017802901060c9402f408380523c8416580351dd6020c00e81690262351c1b7836d1e363b7c02c80c51e15020e77c802f00521da479183c105960b1c3ed82651dbd017e1658042806b017c01a804300930b2c0144035806a017c1a189f0806b017c0648ef900be010c00e802f0052371c1658ecf016600d40248f1d0d2e490c02f804301820174058813480cb2ba400d8a5880bf3be4017831f1e421ec40b44049808600bc85793da8087212c052402f805204cc01480ad005e079406786eb0d9e1c2a017c0ad00be00a40218311010600bc02482752a41010e056805f025e1a9413d80492a420194176804280cb3ba426b969f1a7d017e0b480af060e0bb4790812f1dd500be017830700875a7c007402f9e3e5a7c26b8d48805301f400ec01d005200bc15b82c11db500be00e802900be3b5a00ec02900ca0ab400e8127005e00c41908731215e004c6c891692be245ec92385ab0b5a3d5c30186050f8a08c404e402f855a010c0178cf50192017400991692be2043c083402f8d3e0ab45a9801322d2))) (q (ReplayFast.packedGroup 6 0x404082800f2b06007401980770ba600dc001862b000e007c24e8909085a04fc2bd818d03061c3c16a400d806602b4018801d00ae003c00d80130032009401084ed000200bc8d188c1001a20ec00f80370b1e000c008802b0e2655ea018c0310067018401b4031815a004c00c80250042000401791a300ee174c45e889923bd003645c849d0b8e00ea003c0ad002600043af96eb185e1b540d3803d015a431a000c0310072001c0a98000800f003c0068013000e00dc026801d0032009497791c70022008c91a80ff003d00360068001009a0072006c00d002602b400c80ef00420044015801b004a1e6438984ed021a55ec41b883b117e2484ab08540801b02b40db89790026006491a80210036009400f806100661eec216400b8016003409a403daa4204b435386310bae3644200913703d2056a01bc0070f9e006a01ac0c100ba04d2017c0210aae0092002c005067d00b6002905e805700144564029800a2372013c005128500960028a5a804700145284021800a296200fc00514b9007600289ee803700145314017800a251200ac005128100460028a40801f2894002c01301ce004c91a800507821194008801d001e004c00c80050782006c00f87670092000c00b8aed01b215ac0c880d309aa0b245398a2f14a604d4ac14011803a003c00283c10026007c008830f01a6036400a4011800a0f0400d961b0ea2004200fc00500ca2ca400180c2803b003c00283c1002603bc003961b0ece0c3c00e80d901a601945918ce90b925a7453d401d800a004c0778767078200560d683a30029003e00283c1001e06b41c58015002e001c3a6815e802f005400283c10026006c0018a070b96005c92381532d3a29ca00bc01b000a004c0018ae9003201241e0838b035a155c14e4015800a006c201801180062bb2007c0cb0026036400c80050782006cb06800f2b36001c001856b002e29ca007ca7f26822caa002c01301ce0044007857101a2119c1458005001e15842ad801e800b0044076800f01a2119c00280510ae2094c1c0807d050200540ac40118026039c00980110032003c002801b00c2001c3e7801d25de29cc57492bb00790076007800516622ca495d8a84802f006c57484d50079004600980170c62175c00780050042005c00990c90eb22d0c2eb86310ffe007400780e72a42004419986c70fb900760078013002e18c42eb856f000a190c00d807d003a05642c78657034a001c3ff80ad2a4200441c9936f064200643e789f1181624145794021834a05643294017801e0014009801714fe171c00c80e714fa29ec2ad80d3093a4b0c1a981410e8a01e40c08062802f005c003802100fa003c03c80130036039c01187492ad6007c574841f17ea2c22011c01301ce00645918a711655008600b8007001e004c00c80e70bd606040108b2326322caa010c01301ce00642e8800f03fa001400d89d10e92461c00f860d15d243e4462804700a9005e36a801700fa00840078079015a008a010c00f00f2004c53880208047003c59185c7003e156c8ef81dd114d005e00980ef002e039c59440218032010a00bc01301de003c00b8a1d166e053400c8040802f003c00b800503a205640098019004201242ab802e8043005c009800f000a07440ac801901a600bc010855703fa29f2010c00703a2004c6c8923d0805005e007800503a20564009805b002e001c00780050026039c00f84df14f5007e009801900bd005e00980e700c2174c009800f000a03bc4c68a7b00ca2ca40fe80171612588c00c8048802f003c03b800503a20564027804702b609ba007c013246a0094009800f009a005c2018007015a00143a4801f14f6284c3c396cd008e2c2200fc027004a004c007804d002e100c00380ad26a6008400f80050052461446687ef01f22fd45898a7703fa008a014c027002e001c009800f009a24e2013d2ef004b004c007804d002e100c0038005003629cc50380250e921e1c8e38ae4804b004c007804d002e100c00d8a07000a29cc0fe80ad15d2001c9a9801f15e6008e2b591850f322b4200bc01700c100860098017013202b4007804d000a03b40a7809f0042018401440218c6207fc01183210dd6328a00bc0ad003e004c007804d000a005c23380ed0c5e01bc0a7802114f6284c01381fd036e174c2eb863122aa4c440c08b430ffe5482010c46701ae154c1454017801e007c0128013009a006c00b8a07000a29cc0db80ad15d2154c010800700f6174cb4191df15da22bcb7587ef2331008603d85d329be0dea00bc02500421bfc38292ef002648d4007804d000a00ac361924b0c06181400b402b800e100c3e78749015100862098025055a004c5a987330e3610c413980210d12178405c402580fa00ac55c807d0ed200ac012800f005a032c056801f00260134002831f0142004c91a8403000e01a4957898d0e4a2362015c013246a006c0158aec805b004c00d802d005648d4576402d98d601f2015c01f015a006c5748013001e0134503818b1211005e1a78016803f004c007804d003e006450a401f803e02c402480cc803f004c007804d01de001c00f81fd036e02ec2019185247a48cc46280cb00de423410f80fd01c9007e009800501a9003e0028013003636440929353001e29cc5748aed003e01bc009801b0032491c01e80070e92) (q (ReplayFast.packedGroup 2 0x64000800502b202b46e6838724ee002c01a85bb001100160568001002600640028007246a02648b4800301de00b404b8603004a00842768027005e015c014813705e639943d889fb1cc617dc3ee8739238e49bc0dd8022800f004c09c8003815a005c00a80210026006401280010036003407e80050212) (ReplayFast.packedGroup 0 0xc9778013000e02648b48003246a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39868 : (runProg 6 (evenMask 217) (s39868,get4 s39868 0) p39868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1595 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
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
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3159 := (m.upC 61 0 [60, 63, 57] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [40] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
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
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h32 h62 h64 h78 h88 h92 h93 h96 h104 h116 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39868 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3378,(R Z7683 u88 88),(R u1 Z3 1)⟩,⟨(R u109 Z657 109),(R (R Z4956 u32 32) u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1365,(R Z6240 u16 16),Z1365,Z1365⟩,⟨(R u109 Z2315 109),(R Z6979 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z164,Z3579,Z164,Z164⟩,⟨Z933,(R (R Z5272 u32 32) u96 96),Z933,Z933⟩,⟨(R u93 Z1611 93),Z6414,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2517 113),(R Z7196 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z304,Z3830,Z304,Z304⟩,⟨Z1107,(R (R Z5612 u32 32) u96 96),Z1107,Z1107⟩,⟨Z1950,(R Z6666 u104 104),Z1950,Z1950⟩,⟨Z2770,(R Z7344 u16 16),Z2770,Z2770⟩⟩,⟨⟨Z459,(R (R Z4474 u32 32) u96 96),Z459,Z459⟩,⟨Z1213,Z6036,Z1213,Z1213⟩,⟨Z2193,Z6849,Z2193,Z2193⟩,⟨(R u107 Z3042 107),Z7499,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3436,(R Z7764 u92 92),(R u65 Z30 65)⟩,⟨(R Z747 u16 16),Z5030,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1417,(R Z6280 u16 16),Z1417,Z1417⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7016 u104 104),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z187,Z3637,Z187,Z187⟩,⟨Z982,(R (R Z5376 u32 32) u96 96),Z982,Z982⟩,⟨Z1755,(R Z6460 u88 88),Z1755,Z1755⟩,⟨(R u113 Z2553 113),(R Z7248 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z336,Z3886,Z336,Z336⟩,⟨Z1138,(R (R Z5761 u32 32) u96 96),Z1138,Z1138⟩,⟨Z1988,Z6739,Z1988,Z1988⟩,⟨(R u120 Z2820 120),(R (R Z7384 u16 16) u104 104),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z499,(R (R Z4586 u32 32) u96 96),Z499,Z499⟩,⟨(R u93 Z1287 93),Z6090,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u43 Z2224 43),(R Z6891 u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7535,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3491,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z821,(R (R (R Z5105 u32 32) u78 78) u96 96),Z821,Z821⟩,⟨(R u93 Z1498 93),Z6318,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7085 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3688,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1006,Z5411,Z1006,Z1006⟩,⟨(R u43 Z1789 43),Z6506,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2617 113),Z7288,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z356,(R (R (R Z4149 u32 32) u78 78) u96 96),Z356,Z356⟩,⟨Z1154,Z5882,Z1154,Z1154⟩,⟨Z2022,(R (R Z6767 u16 16) u88 88),Z2022,Z2022⟩,⟨(R u113 Z2937 113),Z7419,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z547 107),Z4791,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1317,(R Z6132 u92 92),Z1317,Z1317⟩,⟨(R u107 Z2241 107),(R (R Z6922 u16 16) u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3237,(R (R Z7591 u92 92) u104 104),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3531,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z898,(R (R (R Z5154 u32 32) u78 78) u96 96),Z898,Z898⟩,⟨Z1536,(R Z6362 u92 92),Z1536,Z1536⟩,⟨(R u49 Z2495 49),(R Z7146 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z273,Z3758,Z273,Z273⟩,⟨(R u93 Z1077 93),(R (R Z5511 u32 32) u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1863 u52 52),(R Z6578 u104 104),(R Z1863 u52 52),(R Z1863 u52 52)⟩,⟨(R u49 Z2688 49),(R (R Z7320 u16 16) u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z381,(R (R Z4216 u32 32) u96 96),Z381,Z381⟩,⟨Z1187,(R Z5992 u92 92),Z1187,Z1187⟩,⟨Z2062,(R Z6800 u104 104),Z2062,Z2062⟩,⟨Z2992,(R (R Z7447 u92 92) u104 104),Z2992,Z2992⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4862 u32 32) u96 96),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1342,(R Z6186 u88 88),Z1342,Z1342⟩,⟨(R u107 Z2274 107),(R Z6949 u92 92),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3322,(R (R Z7643 u88 88) u92 92),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3393,Z7701,(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4981 u32 32) u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1397,(R (R Z6248 u16 16) u88 88),Z1397,Z1397⟩,⟨(R u109 Z2320 109),(R Z6992 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z172,Z3585,Z172,Z172⟩,⟨Z957,(R (R Z5330 u32 32) u96 96),Z957,Z957⟩,⟨Z1615,Z6424,Z1615,Z1615⟩,⟨(R u113 Z2521 113),Z7208,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z309,Z3859,Z309,Z309⟩,⟨Z1111,(R (R Z5664 u32 32) u96 96),Z1111,Z1111⟩,⟨Z1959,Z6696,Z1959,Z1959⟩,⟨Z2779,(R (R Z7355 u16 16) u92 92),Z2779,Z2779⟩⟩,⟨⟨Z471,(R (R Z4554 u32 32) u96 96),Z471,Z471⟩,⟨(R (R Z1225 u32 32) u56 56),Z6046,(R (R Z1225 u32 32) u56 56),(R (R Z1225 u32 32) u56 56)⟩,⟨Z2201,Z6854,Z2201,Z2201⟩,⟨Z3052,(R Z7510 u88 88),Z3052,Z3052⟩⟩⟩,⟨⟨⟨Z35,Z3452,(R Z7783 u104 104),Z35⟩,⟨Z752,(R Z5066 u78 78),Z752,Z752⟩,⟨Z1427,Z6294,Z1427,Z1427⟩,⟨(R u45 Z2336 45),Z7044,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z191,Z3653,Z191,Z191⟩,⟨Z986,Z5382,Z986,Z986⟩,⟨Z1770,(R (R Z6469 u88 88) u104 104),Z1770,Z1770⟩,⟨(R u113 Z2557 113),(R Z7255 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z343,(R Z4050 u78 78),Z343,Z343⟩,⟨(R Z1142 u88 88),(R (R Z5767 u32 32) u96 96),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1992 u104 104),Z6751,(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2828,(R Z7399 u88 88),Z2828,Z2828⟩⟩,⟨⟨(R Z506 u78 78),Z4620,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1299 93),Z6102,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u107 Z2228 107),Z6897,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u62 Z3165 62),Z7562,(R u62 Z3165 62),(R u62 Z3165 62)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3498,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z827 u78 78) u96 96),(R (R (R Z5117 u32 32) u78 78) u96 96),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R u93 Z1503 93),(R Z6328 u104 104),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7099,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z244,Z3710,Z244,Z244⟩,⟨(R u116 Z1025 116),(R (R Z5433 u32 32) u96 96),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u107 Z1827 107),Z6526,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u116 Z2663 116),(R Z7296 u16 16),(R u116 Z2663 116),(R u116 Z2663 116)⟩⟩,⟨⟨Z363,(R Z4154 u78 78),Z363,Z363⟩,⟨Z1158,Z5962,Z1158,Z1158⟩,⟨(R Z2043 u104 104),(R Z6775 u16 16),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R u62 Z2958 62),(R Z7425 u88 88),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R u107 Z556 107),Z4798,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1321,(R Z6145 u104 104),Z1321,Z1321⟩,⟨(R u43 Z2245 43),(R Z6928 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3261 u128 128),(R Z7599 u104 104),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3547,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z907,(R (R Z5198 u32 32) u96 96),Z907,Z907⟩,⟨(R (R Z1540 u29 29) u32 32),Z6372,(R (R Z1540 u29 29) u32 32),(R (R Z1540 u29 29) u32 32)⟩,⟨(R u49 Z2502 49),(R Z7175 u16 16),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z285,Z3763,Z285,Z285⟩,⟨Z1095,(R (R Z5543 u32 32) u96 96),Z1095,Z1095⟩,⟨(R Z1885 u104 104),Z6590,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u113 Z2713 113),(R Z7325 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4274 u32 32) u96 96),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1191,Z6002,Z1191,Z1191⟩,⟨(R Z2075 u56 56),(R (R Z6819 u88 88) u92 92),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨Z2996,(R Z7455 u104 104),Z2996,Z2996⟩⟩,⟨⟨Z602,Z4870,Z602,Z602⟩,⟨Z1352,Z6198,Z1352,Z1352⟩,⟨(R u107 Z2278 107),(R Z6961 u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3326,(R (R Z7650 u88 88) u92 92),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3403,(R (R Z7735 u92 92) u104 104),(R u65 Z22 65)⟩,⟨(R Z692 u16 16),(R (R Z5012 u32 32) u96 96),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1407 u92 92),(R (R Z6256 u16 16) u92 92),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2324 109),(R Z6999 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z178,Z3602,Z178,Z178⟩,⟨Z967,(R (R Z5353 u32 32) u96 96),Z967,Z967⟩,⟨(R Z1623 u96 96),Z6440,(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u49 Z2529 49),(R (R Z7228 u88 88) u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z328,Z3868,Z328,Z328⟩,⟨Z1115,(R (R Z5669 u32 32) u96 96),Z1115,Z1115⟩,⟨Z1966,Z6718,Z1966,Z1966⟩,⟨Z2804,(R Z7363 u16 16),Z2804,Z2804⟩⟩,⟨⟨Z478,(R (R Z4562 u32 32) u96 96),Z478,Z478⟩,⟨(R Z1275 u29 29),(R Z6062 u92 92),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2205,(R Z6871 u104 104),Z2205,Z2205⟩,⟨(R Z3076 u52 52),(R Z7523 u92 92),(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3460,Z7792,(R u1 Z39 1)⟩,⟨Z772,(R Z5075 u78 78),Z772,Z772⟩,⟨(R Z1434 u32 32),(R Z6302 u88 88),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u109 Z2356 109),(R (R Z7056 u16 16) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3671,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z991,Z5391,Z991,Z991⟩,⟨Z1776,(R Z6480 u88 88),Z1776,Z1776⟩,⟨(R u116 (R u113 Z2602 113) 116),Z7261,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨Z347,Z4076,Z347,Z347⟩,⟨Z1146,(R (R Z5773 u32 32) u96 96),Z1146,Z1146⟩,⟨Z1996,Z6755,Z1996,Z1996⟩,⟨(R u120 (R u116 Z2867 116) 120),(R Z7405 u104 104),(R u120 (R u116 Z2867 116) 120),(R u120 (R u116 Z2867 116) 120)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4741 u32 32) u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1309,Z6114,Z1309,Z1309⟩,⟨(R u107 Z2233 107),(R Z6905 u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u64 (R u62 Z3173 62) 64),(R Z7571 u88 88),(R u64 (R u62 Z3173 62) 64),(R u64 (R u62 Z3173 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3506,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5128 u32 32) u78 78) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1510 93),Z6340,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R (R Z2482 u104 104) u128 128),Z7119,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨Z261,Z3718,Z261,Z261⟩,⟨(R Z1063 u29 29),(R (R Z5465 u32 32) u96 96),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨Z1837,(R Z6542 u92 92),Z1837,Z1837⟩,⟨(R u116 Z2669 116),(R Z7303 u16 16),(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨Z372,(R Z4168 u78 78),Z372,Z372⟩,⟨Z1162,Z5972,Z1162,Z1162⟩,⟨Z2048,(R Z6781 u88 88),Z2048,Z2048⟩,⟨(R u62 Z2965 62),(R Z7432 u88 88),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z565,Z4805,Z565,Z565⟩,⟨Z1325,Z6160,Z1325,Z1325⟩,⟨(R u43 Z2250 43),Z6935,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7608,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩⟩,⟨⟨⟨Z146,Z3555,Z146,Z146⟩,⟨Z922,(R (R Z5212 u32 32) u96 96),Z922,Z922⟩,⟨Z1589,Z6388,Z1589,Z1589⟩,⟨(R u113 Z2508 113),(R Z7179 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3774,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1099,(R (R Z5548 u32 32) u96 96),Z1099,Z1099⟩,⟨(R u109 Z1924 109),Z6620,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2720 113),(R (R Z7332 u16 16) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4330 u32 32) u96 96),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1195 u88 88),Z6014,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6827 u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u43 Z3009 43),Z7464,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z613,(R Z4915 u78 78),Z613,Z613⟩,⟨(R Z1356 u92 92),(R Z6212 u104 104),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2305 45),Z6967,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3351,(R Z7657 u88 88),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3420,(R (R Z7748 u92 92) u104 104),(R u65 Z26 65)⟩,⟨Z696,(R (R Z5016 u32 32) u96 96),Z696,Z696⟩,⟨(R Z1411 u92 92),(R Z6268 u16 16),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2328 109),Z7006,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z182,Z3620,Z182,Z182⟩,⟨Z971,Z5362,Z971,Z971⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6454 u88 88) u92 92),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u116 (R u113 Z2549 113) 116),Z7239,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨Z332,Z3881,Z332,Z332⟩,⟨Z1128,(R (R Z5755 u32 32) u96 96),Z1128,Z1128⟩,⟨Z1976,Z6724,Z1976,Z1976⟩,⟨(R u120 Z2816 120),(R Z7368 u16 16),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z485,(R (R Z4570 u32 32) u96 96),Z485,Z485⟩,⟨(R u93 Z1281 93),Z6076,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u43 Z2214 43),Z6886,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7528 u92 92),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3465,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z776,(R Z5083 u78 78),Z776,Z776⟩,⟨(R u93 Z1493 93),(R Z6310 u92 92),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2382,(R Z7064 u16 16),Z2382,Z2382⟩⟩,⟨⟨(R u65 Z225 65),Z3680,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z997,Z5402,Z997,Z997⟩,⟨Z1780,(R Z6488 u88 88),Z1780,Z1780⟩,⟨(R u113 Z2612 113),Z7270,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z351,Z4120,Z351,Z351⟩,⟨Z1150,(R (R Z5780 u32 32) u96 96),Z1150,Z1150⟩,⟨Z2017,Z6760,Z2017,Z2017⟩,⟨(R u113 Z2921 113),Z7414,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4761 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1313,(R Z6124 u88 88),Z1313,Z1313⟩,⟨(R u107 Z2237 107),(R Z6917 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u64 Z3213 64),(R Z7578 u92 92),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3521,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5149 u32 32) u78 78) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1516 93),Z6352,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R (R Z2486 u104 104) u128 128),(R Z7139 u104 104),(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩⟩,⟨⟨Z268,Z3735,Z268,Z268⟩,⟨(R u93 Z1070 93),(R (R Z5470 u32 32) u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1858 u52 52),(R Z6562 u92 92),(R Z1858 u52 52),(R Z1858 u52 52)⟩,⟨(R u116 Z2674 116),(R Z7309 u16 16),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R Z377 u16 16),Z4200,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1168,(R Z5982 u88 88),Z1168,Z1168⟩,⟨Z2054,Z6789,Z2054,Z2054⟩,⟨Z2982,Z7440,Z2982,Z2982⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4839 u32 32) u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1338,Z6174,Z1338,Z1338⟩,⟨(R u107 Z2270 107),(R Z6940 u104 104),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3317,(R Z7634 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z160,Z3566,Z160,Z160⟩,⟨Z927,(R (R Z5268 u32 32) u96 96),Z927,Z927⟩,⟨(R (R Z1593 u29 29) u32 32),(R Z6402 u88 88),(R (R Z1593 u29 29) u32 32),(R (R Z1593 u29 29) u32 32)⟩,⟨(R u113 Z2512 113),Z7191,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3816,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1103,(R (R Z5608 u32 32) u96 96),Z1103,Z1103⟩,⟨(R u109 Z1936 109),Z6646,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u62 Z2754 62),(R (R (R Z7337 u16 16) u88 88) u104 104),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u65 Z434 65),Z4420,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1199 u88 88),Z6022,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2175,Z6837,Z2175,Z2175⟩,⟨(R u107 Z3033 107),Z7484,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z617 u92 92),Z4944,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1360,Z6226,Z1360,Z1360⟩,⟨(R u45 Z2311 45),(R Z6974 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3359,(R Z7671 u88 88),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3380,(R Z7688 u92 92),(R u1 Z4 1)⟩,⟨(R u109 Z659 109),Z4958,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1383,(R Z6242 u16 16),Z1383,Z1383⟩,⟨(R u109 Z2316 109),(R Z6980 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z165,Z3581,Z165,Z165⟩,⟨Z934,(R (R Z5274 u32 32) u96 96),Z934,Z934⟩,⟨(R u93 Z1612 93),Z6416,(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u113 Z2518 113),Z7200,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z305,Z3842,Z305,Z305⟩,⟨Z1108,(R (R Z5614 u32 32) u96 96),Z1108,Z1108⟩,⟨Z1955,(R Z6668 u104 104),Z1955,Z1955⟩,⟨(R u120 Z2772 120),(R (R Z7347 u16 16) u104 104),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z463,(R (R Z4476 u32 32) u96 96),Z463,Z463⟩,⟨(R Z1222 u32 32),(R Z6040 u16 16),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨Z2195,(R Z6850 u104 104),Z2195,Z2195⟩,⟨(R u107 Z3044 107),(R (R Z7502 u88 88) u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3437,(R Z7776 u104 104),(R u65 Z31 65)⟩,⟨(R Z748 u16 16),(R Z5061 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1421,(R Z6282 u16 16),Z1421,Z1421⟩,⟨(R u45 Z2333 45),(R Z7023 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z188,Z3639,Z188,Z188⟩,⟨Z983,(R (R Z5377 u32 32) u96 96),Z983,Z983⟩,⟨Z1756,(R Z6464 u88 88),Z1756,Z1756⟩,⟨(R u113 Z2554 113),(R Z7249 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z340,Z3889,Z340,Z340⟩,⟨Z1139,(R (R Z5762 u32 32) u96 96),Z1139,Z1139⟩,⟨Z1989,(R Z6742 u104 104),Z1989,Z1989⟩,⟨(R u120 Z2821 120),(R (R Z7385 u16 16) u104 104),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z500,(R (R Z4588 u32 32) u96 96),Z500,Z500⟩,⟨(R u93 Z1292 93),Z6092,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u43 Z2225 43),Z6892,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7537,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3493,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z824 u78 78) u96 96),(R Z5107 u78 78),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R u93 Z1499 93),Z6320,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7086,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3696,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1014 u52 52),Z5416,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u107 Z1815 107),(R Z6510 u104 104),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u120 (R u116 Z2659 116) 120),(R Z7293 u16 16),(R u120 (R u116 Z2659 116) 120),(R u120 (R u116 Z2659 116) 120)⟩⟩,⟨⟨Z357,(R (R (R Z4150 u32 32) u78 78) u96 96),Z357,Z357⟩,⟨Z1155,Z5956,Z1155,Z1155⟩,⟨Z2035,(R (R Z6769 u16 16) u92 92),Z2035,Z2035⟩,⟨Z2942,Z7421,Z2942,Z2942⟩⟩,⟨⟨(R u107 Z548 107),Z4792,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1318,Z6134,Z1318,Z1318⟩,⟨Z2242,(R Z6923 u16 16),Z2242,Z2242⟩,⟨Z3255,(R Z7593 u92 92),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3540,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z904,(R (R (R Z5156 u32 32) u78 78) u96 96),Z904,Z904⟩,⟨(R u62 Z1537 62),(R Z6364 u92 92),(R u62 Z1537 62),(R u62 Z1537 62)⟩,⟨(R u49 Z2496 49),(R Z7159 u104 104),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z276,Z3759,Z276,Z276⟩,⟨(R u93 Z1082 93),Z5513,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u116 Z1873 116),(R Z6580 u104 104),(R u116 Z1873 116),(R u116 Z1873 116)⟩,⟨(R u49 Z2694 49),(R Z7321 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z384,Z4220,Z384,Z384⟩,⟨Z1188,Z5994,Z1188,Z1188⟩,⟨Z2064,(R Z6806 u88 88),Z2064,Z2064⟩,⟨(R Z2993 u126 126),(R Z7449 u92 92),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z592,(R (R Z4863 u32 32) u96 96),Z592,Z592⟩,⟨Z1343,(R Z6188 u88 88),Z1343,Z1343⟩,⟨(R u107 Z2275 107),Z6950,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3323,(R (R Z7644 u88 88) u92 92),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3394,Z7703,(R u65 Z19 65)⟩,⟨Z676,Z4985,Z676,Z676⟩,⟨Z1400,(R Z6250 u16 16),Z1400,Z1400⟩,⟨(R u109 Z2321 109),(R Z6994 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z173,Z3598,Z173,Z173⟩,⟨Z958,Z5335,Z958,Z958⟩,⟨Z1616,(R Z6426 u104 104),Z1616,Z1616⟩,⟨Z2522,(R Z7215 u88 88),Z2522,Z2522⟩⟩,⟨⟨Z310,Z3860,Z310,Z310⟩,⟨Z1112,(R (R Z5665 u32 32) u96 96),Z1112,Z1112⟩,⟨Z1962,Z6702,Z1962,Z1962⟩,⟨(R Z2785 u126 126),(R (R (R Z7356 u16 16) u92 92) u104 104),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z472,(R (R Z4556 u32 32) u96 96),Z472,Z472⟩,⟨(R (R Z1226 u32 32) u56 56),Z6050,(R (R Z1226 u32 32) u56 56),(R (R Z1226 u32 32) u56 56)⟩,⟨Z2202,(R Z6857 u104 104),Z2202,Z2202⟩,⟨(R u64 Z3059 64),(R Z7512 u92 92),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3454,(R Z7784 u104 104),(R u1 Z36 1)⟩,⟨Z755,(R Z5067 u78 78),Z755,Z755⟩,⟨Z1428,Z6296,Z1428,Z1428⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7047 u104 104),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z192,Z3654,Z192,Z192⟩,⟨Z988,Z5384,Z988,Z988⟩,⟨Z1772,(R (R Z6470 u88 88) u104 104),Z1772,Z1772⟩,⟨(R u113 Z2558 113),Z7257,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z344,(R Z4052 u78 78),Z344,Z344⟩,⟨(R Z1143 u88 88),(R (R Z5768 u32 32) u96 96),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1993 u104 104),(R Z6752 u88 88),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2831,(R Z7401 u92 92),Z2831,Z2831⟩⟩,⟨⟨(R Z507 u78 78),Z4624,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1304,(R Z6108 u16 16),Z1304,Z1304⟩,⟨(R u107 Z2229 107),Z6899,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u62 Z3167 62),Z7564,(R u62 Z3167 62),(R u62 Z3167 62)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3500,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z828 u96 96),(R Z5119 u78 78),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨(R u93 Z1506 93),Z6334,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨Z2435,(R (R Z7108 u88 88) u92 92),Z2435,Z2435⟩⟩,⟨⟨Z247,Z3712,Z247,Z247⟩,⟨(R u116 Z1031 116),Z5435,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u107 Z1828 107),Z6528,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u120 (R u116 Z2665 116) 120),(R (R Z7297 u16 16) u92 92),(R u120 (R u116 Z2665 116) 120),(R u120 (R u116 Z2665 116) 120)⟩⟩,⟨⟨Z365,(R Z4156 u78 78),Z365,Z365⟩,⟨Z1159,(R Z5966 u16 16),Z1159,Z1159⟩,⟨(R Z2044 u104 104),(R Z6777 u16 16),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R u62 Z2959 62),(R Z7427 u88 88),(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨(R u107 Z557 107),Z4799,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1322,(R Z6148 u104 104),Z1322,Z1322⟩,⟨(R u43 Z2246 43),(R Z6930 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3262 u128 128),Z7601,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3550,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z908,Z5201,Z908,Z908⟩,⟨(R u93 Z1550 93),Z6374,(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u49 Z2505 49),(R (R Z7176 u16 16) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z286,Z3764,Z286,Z286⟩,⟨Z1096,(R (R Z5544 u32 32) u96 96),Z1096,Z1096⟩,⟨Z1890,Z6592,Z1890,Z1890⟩,⟨(R u113 Z2714 113),(R (R Z7326 u16 16) u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4276 u32 32) u96 96),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1192,(R Z6006 u104 104),Z1192,Z1192⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6820 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2997 u126 126),Z7457,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z604,Z4891,Z604,Z604⟩,⟨Z1353,Z6202,Z1353,Z1353⟩,⟨(R u45 Z2299 45),Z6962,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3327,(R Z7653 u88 88),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3412,(R Z7737 u92 92),(R u65 Z23 65)⟩,⟨(R Z693 u16 16),(R (R Z5013 u32 32) u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1408 u92 92),(R Z6258 u16 16),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2325 109),Z7002,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z179,Z3606,Z179,Z179⟩,⟨Z968,Z5355,Z968,Z968⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6442,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2530 49),(R Z7229 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z329,Z3875,Z329,Z329⟩,⟨Z1119,(R (R Z5671 u32 32) u96 96),Z1119,Z1119⟩,⟨Z1967,(R Z6719 u88 88),Z1967,Z1967⟩,⟨Z2807,(R (R Z7364 u16 16) u104 104),Z2807,Z2807⟩⟩,⟨⟨Z480,(R (R Z4564 u32 32) u96 96),Z480,Z480⟩,⟨(R Z1276 u29 29),Z6066,(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2206,(R Z6872 u104 104),Z2206,Z2206⟩,⟨(R u116 Z3080 116),(R Z7524 u92 92),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3462,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z773,(R (R (R Z5078 u32 32) u78 78) u96 96),Z773,Z773⟩,⟨(R Z1435 u32 32),(R Z6304 u88 88),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u109 Z2357 109),(R (R Z7058 u16 16) u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3672,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z992,Z5392,Z992,Z992⟩,⟨Z1777,(R Z6482 u88 88),Z1777,Z1777⟩,⟨(R u116 (R u113 Z2603 113) 116),Z7262,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨Z348,(R (R Z4082 u32 32) u96 96),Z348,Z348⟩,⟨(R Z1147 u88 88),(R (R Z5774 u32 32) u96 96),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1997,Z6756,Z1997,Z1997⟩,⟨(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R Z7411 u88 88),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z511 u78 78),Z4745,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1310,Z6116,Z1310,Z1310⟩,⟨(R u107 Z2234 107),Z6906,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u62 Z3176 62),(R (R Z7572 u88 88) u104 104),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩,⟨⟨⟨Z87,Z3512,Z87,Z87⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5132 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1513 93),Z6342,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R Z2483 u104 104),Z7126,(R Z2483 u104 104),(R Z2483 u104 104)⟩⟩,⟨⟨Z262,Z3719,Z262,Z262⟩,⟨(R Z1064 u29 29),(R (R Z5466 u32 32) u96 96),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨Z1841,(R Z6554 u92 92),Z1841,Z1841⟩,⟨(R u120 (R u116 Z2671 116) 120),(R Z7305 u16 16),(R u120 (R u116 Z2671 116) 120),(R u120 (R u116 Z2671 116) 120)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4172 u78 78),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1164,Z5974,Z1164,Z1164⟩,⟨Z2050,(R Z6783 u92 92),Z2050,Z2050⟩,⟨Z2970,(R Z7434 u92 92),Z2970,Z2970⟩⟩,⟨⟨Z573,(R (R Z4816 u32 32) u96 96),Z573,Z573⟩,⟨Z1326,Z6162,Z1326,Z1326⟩,⟨(R u43 Z2251 43),(R Z6936 u92 92),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u64 Z3270 64),(R Z7612 u104 104),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨Z151,Z3557,Z151,Z151⟩,⟨Z923,(R (R Z5225 u32 32) u96 96),Z923,Z923⟩,⟨Z1590,Z6390,Z1590,Z1590⟩,⟨(R u113 Z2509 113),(R (R Z7182 u16 16) u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3810,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1100,(R (R Z5550 u32 32) u96 96),Z1100,Z1100⟩,⟨(R u109 Z1925 109),Z6638,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2726 113),(R (R (R Z7333 u16 16) u88 88) u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z406,(R (R Z4332 u32 32) u96 96),Z406,Z406⟩,⟨(R Z1196 u88 88),Z6016,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6829 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u43 Z3018 43),(R Z7468 u104 104),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4918 u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1357 u92 92),Z6218,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2306 45),Z6969,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3352,(R Z7658 u88 88),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3432,(R Z7750 u92 92),(R u65 Z27 65)⟩,⟨(R Z697 u16 16),(R (R Z5018 u32 32) u96 96),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1412,(R (R Z6270 u16 16) u104 104),Z1412,Z1412⟩,⟨Z2329,Z7007,Z2329,Z2329⟩⟩,⟨⟨Z184,Z3632,Z184,Z184⟩,⟨Z979,(R (R Z5373 u32 32) u96 96),Z979,Z979⟩,⟨Z1731,(R (R Z6456 u88 88) u92 92),Z1731,Z1731⟩,⟨(R u116 (R u113 Z2550 113) 116),Z7241,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨Z333,Z3882,Z333,Z333⟩,⟨Z1129,(R (R Z5756 u32 32) u96 96),Z1129,Z1129⟩,⟨Z1979,(R Z6725 u104 104),Z1979,Z1979⟩,⟨(R u120 Z2817 120),(R (R Z7371 u16 16) u104 104),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z488,(R (R Z4572 u32 32) u96 96),Z488,Z488⟩,⟨Z1283,(R Z6078 u104 104),Z1283,Z1283⟩,⟨(R u43 Z2216 43),Z6888,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u109 Z3143 109),(R Z7529 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3467,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z808,(R Z5087 u78 78),Z808,Z808⟩,⟨(R u93 Z1494 93),(R Z6312 u92 92),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7065 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3682,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1000,Z5403,Z1000,Z1000⟩,⟨Z1781,(R Z6494 u92 92),Z1781,Z1781⟩,⟨(R u113 Z2613 113),(R Z7272 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z352,(R Z4122 u78 78),Z352,Z352⟩,⟨Z1151,(R (R Z5782 u32 32) u96 96),Z1151,Z1151⟩,⟨Z2018,(R Z6764 u16 16),Z2018,Z2018⟩,⟨(R u113 Z2924 113),Z7415,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4774 u32 32) u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1314,Z6126,Z1314,Z1314⟩,⟨(R u107 Z2238 107),(R Z6918 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u64 Z3216 64),Z7586,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3522,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5150 u32 32) u78 78) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1517 93),(R Z6354 u88 88),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u49 Z2490 49),Z7141,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z269,Z3737,Z269,Z269⟩,⟨Z1071,(R (R Z5472 u32 32) u96 96),Z1071,Z1071⟩,⟨Z1859,Z6570,Z1859,Z1859⟩,⟨(R u116 Z2678 116),(R (R Z7310 u16 16) u92 92),(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R Z378 u16 16),Z4206,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1173,(R Z5984 u88 88),Z1173,Z1173⟩,⟨Z2056,(R Z6794 u88 88),Z2056,Z2056⟩,⟨Z2986,Z7442,Z2986,Z2986⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4859 u32 32) u96 96),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1339,Z6178,Z1339,Z1339⟩,⟨(R u107 Z2271 107),Z6942,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3318,(R Z7636 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z161,Z3572,Z161,Z161⟩,⟨Z930,(R (R Z5269 u32 32) u96 96),Z930,Z930⟩,⟨(R (R Z1595 u29 29) u32 32),(R Z6404 u88 88),(R (R Z1595 u29 29) u32 32),(R (R Z1595 u29 29) u32 32)⟩,⟨(R u113 Z2513 113),(R Z7192 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3817,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1104,(R (R Z5609 u32 32) u96 96),Z1104,Z1104⟩,⟨Z1939,(R Z6658 u104 104),Z1939,Z1939⟩,⟨(R Z2757 u56 56),(R (R Z7339 u16 16) u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4430 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1202,Z6029,Z1202,Z1202⟩,⟨Z2176,(R Z6839 u92 92),Z2176,Z2176⟩,⟨(R u107 Z3035 107),(R Z7489 u88 88),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z618,Z4946,Z618,Z618⟩,⟨Z1361,(R Z6234 u16 16),Z1361,Z1361⟩,⟨(R u45 Z2312 45),(R Z6975 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3372,(R (R Z7674 u88 88) u104 104),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3388,(R (R Z7691 u92 92) u104 104),(R u1 Z8 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4960,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1385,(R Z6244 u16 16),Z1385,Z1385⟩,⟨(R u109 Z2317 109),(R Z6982 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z166,Z3582,Z166,Z166⟩,⟨Z936,(R (R Z5276 u32 32) u96 96),Z936,Z936⟩,⟨(R u93 Z1613 93),Z6418,(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨(R u113 Z2519 113),(R Z7205 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z307,Z3847,Z307,Z307⟩,⟨Z1109,(R (R Z5616 u32 32) u96 96),Z1109,Z1109⟩,⟨Z1956,Z6690,Z1956,Z1956⟩,⟨(R u120 Z2773 120),(R Z7351 u16 16),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z466,Z4512,Z466,Z466⟩,⟨(R (R Z1223 u32 32) u56 56),Z6042,(R (R Z1223 u32 32) u56 56),(R (R Z1223 u32 32) u56 56)⟩,⟨Z2197,Z6852,Z2197,Z2197⟩,⟨(R u107 Z3045 107),(R Z7503 u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3439,Z7778,(R u65 Z32 65)⟩,⟨(R Z749 u16 16),(R (R (R Z5063 u32 32) u78 78) u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1422,(R Z6284 u16 16),Z1422,Z1422⟩,⟨(R u45 Z2334 45),(R Z7025 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z189,Z3641,Z189,Z189⟩,⟨Z984,(R (R Z5379 u32 32) u96 96),Z984,Z984⟩,⟨Z1768,(R Z6466 u88 88),Z1768,Z1768⟩,⟨(R u113 Z2555 113),(R Z7250 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z341,(R (R Z4010 u32 32) u96 96),Z341,Z341⟩,⟨Z1140,(R (R Z5763 u32 32) u96 96),Z1140,Z1140⟩,⟨(R Z1990 u104 104),(R Z6748 u16 16),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R u120 Z2822 120),(R (R Z7386 u16 16) u104 104),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z501,Z4592,Z501,Z501⟩,⟨(R u93 Z1293 93),Z6094,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u107 Z2226 107),Z6893,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u64 (R u62 Z3159 62) 64),Z7542,(R u64 (R u62 Z3159 62) 64),(R u64 (R u62 Z3159 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3495,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z825 u78 78),(R Z5108 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u93 Z1500 93),Z6322,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7095 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3707,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1018,Z5418,Z1018,Z1018⟩,⟨(R u107 Z1818 107),Z6518,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u120 (R u116 Z2660 116) 120),(R Z7294 u16 16),(R u120 (R u116 Z2660 116) 120),(R u120 (R u116 Z2660 116) 120)⟩⟩,⟨⟨Z359,(R (R (R Z4151 u32 32) u78 78) u96 96),Z359,Z359⟩,⟨Z1156,Z5958,Z1156,Z1156⟩,⟨Z2038,(R Z6770 u16 16),Z2038,Z2038⟩,⟨Z2946,(R Z7423 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z551 107),Z4793,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1319,Z6136,Z1319,Z1319⟩,⟨(R u43 Z2243 43),(R Z6925 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3258 u128 128),(R Z7595 u92 92),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3545,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z905,(R Z5158 u78 78),Z905,Z905⟩,⟨(R u62 Z1538 62),Z6366,(R u62 Z1538 62),(R u62 Z1538 62)⟩,⟨(R u49 Z2499 49),(R Z7161 u104 104),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z277,Z3760,Z277,Z277⟩,⟨(R u93 Z1083 93),(R (R Z5522 u32 32) u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u116 Z1879 116),Z6586,(R u116 Z1879 116),(R u116 Z1879 116)⟩,⟨(R u113 Z2708 113),(R (R Z7322 u16 16) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z390,Z4232,Z390,Z390⟩,⟨Z1189,Z5996,Z1189,Z1189⟩,⟨Z2067,Z6809,Z2067,Z2067⟩,⟨(R Z2994 u126 126),(R Z7451 u92 92),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z593,(R (R Z4865 u32 32) u96 96),Z593,Z593⟩,⟨Z1350,Z6190,Z1350,Z1350⟩,⟨(R u107 Z2276 107),Z6957,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3324,(R (R Z7645 u88 88) u92 92),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3395,Z7728,(R u65 Z20 65)⟩,⟨Z677,(R (R Z4992 u32 32) u96 96),Z677,Z677⟩,⟨Z1403,(R Z6252 u16 16),Z1403,Z1403⟩,⟨(R u109 Z2322 109),(R (R Z6995 u92 92) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z174,Z3599,Z174,Z174⟩,⟨Z959,(R (R Z5342 u32 32) u96 96),Z959,Z959⟩,⟨Z1617,Z6434,Z1617,Z1617⟩,⟨(R u49 Z2527 49),Z7218,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z320,Z3861,Z320,Z320⟩,⟨Z1113,(R (R Z5666 u32 32) u96 96),Z1113,Z1113⟩,⟨Z1964,Z6713,Z1964,Z1964⟩,⟨Z2787,(R (R Z7358 u16 16) u92 92),Z2787,Z2787⟩⟩,⟨⟨Z474,(R (R Z4558 u32 32) u96 96),Z474,Z474⟩,⟨(R (R Z1227 u32 32) u56 56),(R Z6054 u88 88),(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,⟨Z2203,(R Z6863 u104 104),Z2203,Z2203⟩,⟨(R u64 Z3065 64),(R Z7516 u104 104),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3455,(R Z7785 u104 104),(R u1 Z37 1)⟩,⟨Z758,(R Z5070 u78 78),Z758,Z758⟩,⟨Z1429,Z6298,Z1429,Z1429⟩,⟨(R u45 Z2338 45),(R Z7053 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z193,Z3656,Z193,Z193⟩,⟨Z989,Z5385,Z989,Z989⟩,⟨Z1774,(R (R Z6472 u88 88) u104 104),Z1774,Z1774⟩,⟨Z2575,Z7258,Z2575,Z2575⟩⟩,⟨⟨Z345,Z4056,Z345,Z345⟩,⟨(R Z1144 u88 88),(R (R Z5769 u32 32) u96 96),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1994,Z6753,Z1994,Z1994⟩,⟨Z2833,Z7402,Z2833,Z2833⟩⟩,⟨⟨(R Z508 u78 78),Z4692,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1307,Z6110,Z1307,Z1307⟩,⟨(R u107 Z2230 107),Z6902,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u64 (R u62 Z3169 62) 64),(R (R Z7568 u88 88) u92 92),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3501,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z829 u78 78) u96 96),(R Z5124 u78 78),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨(R u93 Z1507 93),Z6336,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R Z2457 u16 16),(R Z7109 u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z249,Z3715,Z249,Z249⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z5444 u32 32) u96 96),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u107 Z1830 107),(R Z6534 u92 92),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u120 (R u116 Z2666 116) 120),(R Z7298 u16 16),(R u120 (R u116 Z2666 116) 120),(R u120 (R u116 Z2666 116) 120)⟩⟩,⟨⟨Z366,(R Z4162 u78 78),Z366,Z366⟩,⟨Z1160,(R Z5968 u16 16),Z1160,Z1160⟩,⟨(R Z2046 u104 104),Z6779,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2962,(R (R Z7428 u88 88) u104 104),Z2962,Z2962⟩⟩,⟨⟨(R u107 Z558 107),Z4800,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1323,Z6156,Z1323,Z1323⟩,⟨(R u43 Z2247 43),Z6933,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3263,Z7602,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z139,Z3551,Z139,Z139⟩,⟨Z920,Z5203,Z920,Z920⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R Z6378 u104 104),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2506 113),(R Z7177 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z289,Z3769,Z289,Z289⟩,⟨Z1097,(R (R Z5545 u32 32) u96 96),Z1097,Z1097⟩,⟨(R u45 Z1892 45),Z6594,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2718 113),(R Z7328 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4280,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1193,(R Z6007 u104 104),Z1193,Z1193⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6823 u88 88) u104 104),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2998 u126 126),Z7458,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z609,(R Z4904 u78 78),Z609,Z609⟩,⟨(R Z1354 u92 92),Z6206,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2300 45),Z6963,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3328,(R (R Z7654 u88 88) u104 104),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3415,(R Z7739 u92 92),(R u65 Z24 65)⟩,⟨(R Z694 u16 16),(R (R Z5014 u32 32) u96 96),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1409 u92 92),(R Z6260 u16 16),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2326 109),(R Z7003 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z180,Z3608,Z180,Z180⟩,⟨Z969,Z5357,Z969,Z969⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6444,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2531 49),(R Z7231 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z330,Z3876,Z330,Z330⟩,⟨Z1126,(R (R Z5753 u32 32) u96 96),Z1126,Z1126⟩,⟨Z1969,(R Z6721 u92 92),Z1969,Z1969⟩,⟨(R Z2809 u56 56),(R Z7366 u16 16),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z483,(R (R Z4566 u32 32) u96 96),Z483,Z483⟩,⟨Z1278,Z6068,Z1278,Z1278⟩,⟨(R u43 Z2212 43),Z6879,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u116 Z3092 116),(R (R Z7525 u92 92) u104 104),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3463,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z774,(R Z5080 u78 78),Z774,Z774⟩,⟨Z1437,Z6306,Z1437,Z1437⟩,⟨(R u109 Z2360 109),(R Z7059 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3674,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z994,Z5396,Z994,Z994⟩,⟨Z1778,(R Z6484 u88 88),Z1778,Z1778⟩,⟨(R u116 (R u113 Z2604 113) 116),Z7263,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨Z349,(R (R Z4084 u32 32) u96 96),Z349,Z349⟩,⟨Z1148,(R (R Z5776 u32 32) u96 96),Z1148,Z1148⟩,⟨Z2003,Z6757,Z2003,Z2003⟩,⟨Z2893,Z7412,Z2893,Z2893⟩⟩,⟨⟨Z512,(R Z4754 u78 78),Z512,Z512⟩,⟨Z1311,Z6118,Z1311,Z1311⟩,⟨(R u107 Z2235 107),Z6908,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u62 Z3183 62),(R Z7574 u88 88),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨Z88,Z3517,Z88,Z88⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5135 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1514 93),Z6344,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R Z2484 u128 128),(R Z7128 u92 92),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z263,Z3724,Z263,Z263⟩,⟨Z1065,(R (R Z5467 u32 32) u96 96),Z1065,Z1065⟩,⟨Z1844,(R Z6556 u92 92),Z1844,Z1844⟩,⟨(R u120 (R u116 Z2672 116) 120),(R Z7307 u16 16),(R u120 (R u116 Z2672 116) 120),(R u120 (R u116 Z2672 116) 120)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4188 u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1166,Z5976,Z1166,Z1166⟩,⟨Z2051,Z6784,Z2051,Z2051⟩,⟨Z2975,Z7435,Z2975,Z2975⟩⟩,⟨⟨Z579,(R (R Z4828 u32 32) u96 96),Z579,Z579⟩,⟨Z1327,(R Z6170 u16 16),Z1327,Z1327⟩,⟨(R u43 Z2252 43),Z6937,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7630,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩⟩,⟨⟨⟨Z158,Z3559,Z158,Z158⟩,⟨Z924,(R (R Z5237 u32 32) u96 96),Z924,Z924⟩,⟨Z1591,Z6392,Z1591,Z1591⟩,⟨(R u113 Z2510 113),(R Z7186 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z296,Z3811,Z296,Z296⟩,⟨Z1101,Z5567,Z1101,Z1101⟩,⟨(R u109 Z1930 109),Z6640,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2731,(R (R Z7334 u16 16) u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4382 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1197 u88 88),Z6018,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6830,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3028 107),Z7470,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4927 u32 32) u96 96),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1358,Z6220,Z1358,Z1358⟩,⟨(R u45 Z2308 45),(R (R Z6972 u88 88) u92 92),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3353,(R (R Z7661 u88 88) u104 104),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3433,(R Z7752 u92 92),(R u65 Z28 65)⟩,⟨Z724,(R (R Z5020 u32 32) u96 96),Z724,Z724⟩,⟨Z1415,(R (R Z6272 u16 16) u104 104),Z1415,Z1415⟩,⟨(R u45 Z2330 45),(R Z7010 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z185,Z3633,Z185,Z185⟩,⟨Z980,(R (R Z5374 u32 32) u96 96),Z980,Z980⟩,⟨Z1742,(R Z6457 u88 88),Z1742,Z1742⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z7242 u104 104),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨Z334,Z3884,Z334,Z334⟩,⟨Z1130,(R (R Z5758 u32 32) u96 96),Z1130,Z1130⟩,⟨Z1986,(R Z6732 u16 16),Z1986,Z1986⟩,⟨(R u120 Z2818 120),(R (R Z7377 u16 16) u104 104),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z489,(R (R Z4578 u32 32) u96 96),Z489,Z489⟩,⟨Z1284,(R Z6080 u104 104),Z1284,Z1284⟩,⟨(R u43 Z2222 43),(R Z6889 u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u109 Z3145 109),Z7532,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3488,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z810,(R (R (R Z5092 u32 32) u78 78) u96 96),Z810,Z810⟩,⟨(R u93 Z1495 93),Z6314,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7073,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3683,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1001,Z5407,Z1001,Z1001⟩,⟨Z1782,Z6498,Z1782,Z1782⟩,⟨(R u113 Z2614 113),(R Z7280 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z353,(R Z4124 u78 78),Z353,Z353⟩,⟨Z1152,(R (R Z5787 u32 32) u96 96),Z1152,Z1152⟩,⟨Z2020,(R Z6765 u16 16),Z2020,Z2020⟩,⟨(R u113 Z2928 113),Z7416,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4789 u32 32) u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1315,Z6128,Z1315,Z1315⟩,⟨(R u107 Z2239 107),(R Z6919 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u64 Z3218 64),(R Z7588 u92 92),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3524,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5151 u32 32) u78 78) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1518 93),(R Z6356 u88 88),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u49 Z2491 49),Z7142,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z270,Z3741,Z270,Z270⟩,⟨Z1072,Z5482,Z1072,Z1072⟩,⟨(R Z1861 u52 52),Z6572,(R Z1861 u52 52),(R Z1861 u52 52)⟩,⟨Z2681,(R Z7311 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R Z379 u16 16),Z4208,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1185,Z5986,Z1185,Z1185⟩,⟨Z2058,(R Z6796 u92 92),Z2058,Z2058⟩,⟨Z2987,(R Z7444 u92 92),Z2987,Z2987⟩⟩,⟨⟨Z589,(R (R Z4860 u32 32) u96 96),Z589,Z589⟩,⟨Z1340,Z6182,Z1340,Z1340⟩,⟨(R u107 Z2272 107),Z6944,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3320,(R (R Z7637 u88 88) u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z162,Z3575,Z162,Z162⟩,⟨Z931,(R (R Z5270 u32 32) u96 96),Z931,Z931⟩,⟨(R u93 Z1609 93),Z6406,(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u113 Z2515 113),Z7193,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z300,Z3823,Z300,Z300⟩,⟨Z1105,(R (R Z5610 u32 32) u96 96),Z1105,Z1105⟩,⟨Z1943,(R Z6662 u104 104),Z1943,Z1943⟩,⟨(R u120 Z2763 120),(R (R Z7341 u16 16) u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4432 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1204,Z6032,Z1204,Z1204⟩,⟨Z2177,(R (R Z6842 u92 92) u104 104),Z2177,Z2177⟩,⟨(R u107 Z3037 107),(R Z7491 u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u45 Z622 45),Z4953,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1362,(R Z6236 u16 16),Z1362,Z1362⟩,⟨(R u109 Z2313 109),(R (R Z6976 u88 88) u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3373,(R (R Z7675 u88 88) u104 104),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3392,(R Z7695 u92 92),(R u1 Z9 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4969 u32 32) u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1386,(R (R Z6246 u16 16) u88 88),Z1386,Z1386⟩,⟨(R u109 Z2319 109),Z6990,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z167,Z3583,Z167,Z167⟩,⟨Z941,(R (R Z5317 u32 32) u96 96),Z941,Z941⟩,⟨(R u93 Z1614 93),Z6422,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2520 113),Z7206,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z308,Z3854,Z308,Z308⟩,⟨Z1110,(R (R Z5663 u32 32) u96 96),Z1110,Z1110⟩,⟨Z1957,Z6694,Z1957,Z1957⟩,⟨(R u120 Z2776 120),(R (R Z7353 u16 16) u92 92),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z470,(R (R Z4553 u32 32) u96 96),Z470,Z470⟩,⟨(R Z1224 u56 56),Z6044,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2200,Z6853,Z2200,Z2200⟩,⟨Z3047,(R (R Z7506 u88 88) u104 104),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3451,Z7780,(R u65 Z34 65)⟩,⟨Z750,(R Z5064 u78 78),Z750,Z750⟩,⟨Z1423,(R Z6288 u16 16),Z1423,Z1423⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7037 u16 16),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z190,Z3652,Z190,Z190⟩,⟨Z985,(R (R Z5381 u32 32) u96 96),Z985,Z985⟩,⟨Z1769,(R Z6468 u88 88),Z1769,Z1769⟩,⟨(R u113 Z2556 113),(R (R Z7251 u92 92) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z342,(R (R Z4012 u32 32) u96 96),Z342,Z342⟩,⟨Z1141,(R (R Z5765 u32 32) u96 96),Z1141,Z1141⟩,⟨(R Z1991 u104 104),Z6749,(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u120 Z2823 120),(R Z7393 u16 16),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨Z505,Z4596,Z505,Z505⟩,⟨Z1296,Z6096,Z1296,Z1296⟩,⟨(R u107 Z2227 107),(R Z6895 u104 104),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u64 (R u62 Z3162 62) 64),Z7544,(R u64 (R u62 Z3162 62) 64),(R u64 (R u62 Z3162 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3496,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z826 u78 78) u96 96),(R Z5109 u78 78),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R u93 Z1501 93),(R Z6326 u104 104),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7098,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3708,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u116 Z1019 116),(R (R Z5421 u32 32) u96 96),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u107 Z1819 107),Z6522,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u120 (R u116 Z2661 116) 120),(R (R Z7295 u16 16) u88 88),(R u120 (R u116 Z2661 116) 120),(R u120 (R u116 Z2661 116) 120)⟩⟩,⟨⟨Z360,(R (R (R Z4152 u32 32) u78 78) u96 96),Z360,Z360⟩,⟨Z1157,Z5960,Z1157,Z1157⟩,⟨Z2041,(R (R Z6773 u16 16) u104 104),Z2041,Z2041⟩,⟨(R u62 Z2952 62),(R (R Z7424 u88 88) u92 92),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u107 Z554 107),Z4794,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1320,Z6140,Z1320,Z1320⟩,⟨(R u43 Z2244 43),(R (R Z6926 u16 16) u104 104),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3260 u128 128),Z7598,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3546,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z906,(R Z5180 u78 78),Z906,Z906⟩,⟨(R u62 Z1539 62),Z6368,(R u62 Z1539 62),(R u62 Z1539 62)⟩,⟨(R u49 Z2500 49),(R Z7173 u16 16),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z283,Z3761,Z283,Z283⟩,⟨Z1091,(R (R Z5542 u32 32) u96 96),Z1091,Z1091⟩,⟨(R u116 Z1883 116),Z6588,(R u116 Z1883 116),(R u116 Z1883 116)⟩,⟨(R u113 Z2712 113),(R Z7323 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z400 u88 88),Z4252,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1190,Z5998,Z1190,Z1190⟩,⟨(R Z2074 u56 56),(R Z6812 u104 104),(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨(R Z2995 u126 126),Z7454,(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z596,(R (R Z4867 u32 32) u96 96),Z596,Z596⟩,⟨Z1351,(R Z6194 u92 92),Z1351,Z1351⟩,⟨(R u107 Z2277 107),(R Z6959 u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3325,(R (R (R Z7646 u88 88) u92 92) u104 104),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3399,(R Z7734 u92 92),(R u65 Z21 65)⟩,⟨Z688,Z4996,Z688,Z688⟩,⟨Z1404,(R (R Z6254 u16 16) u92 92),Z1404,Z1404⟩,⟨(R u109 Z2323 109),(R Z6997 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z176,Z3601,Z176,Z176⟩,⟨Z960,Z5346,Z960,Z960⟩,⟨Z1618,Z6438,Z1618,Z1618⟩,⟨(R u49 Z2528 49),(R Z7227 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z323,Z3866,Z323,Z323⟩,⟨Z1114,(R (R Z5667 u32 32) u96 96),Z1114,Z1114⟩,⟨Z1965,(R Z6715 u16 16),Z1965,Z1965⟩,⟨Z2801,(R (R Z7360 u16 16) u92 92),Z2801,Z2801⟩⟩,⟨⟨Z475,(R (R Z4560 u32 32) u96 96),Z475,Z475⟩,⟨Z1254,(R Z6056 u88 88),Z1254,Z1254⟩,⟨Z2204,(R Z6870 u104 104),Z2204,Z2204⟩,⟨(R u64 Z3071 64),(R Z7522 u92 92),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3458,Z7791,(R u1 Z38 1)⟩,⟨Z767,(R Z5074 u78 78),Z767,Z767⟩,⟨Z1433,Z6300,Z1433,Z1433⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z7054 u16 16),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z194,Z3660,Z194,Z194⟩,⟨Z990,Z5390,Z990,Z990⟩,⟨Z1775,(R Z6478 u88 88),Z1775,Z1775⟩,⟨(R u49 Z2588 49),(R Z7259 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z346,Z4072,Z346,Z346⟩,⟨(R Z1145 u88 88),(R (R Z5771 u32 32) u96 96),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1995 u104 104),(R Z6754 u92 92),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2839,Z7404,Z2839,Z2839⟩⟩,⟨⟨Z509,Z4735,Z509,Z509⟩,⟨Z1308,Z6112,Z1308,Z1308⟩,⟨(R u107 Z2232 107),Z6904,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u64 (R u62 Z3171 62) 64),(R Z7569 u88 88),(R u64 (R u62 Z3171 62) 64),(R u64 (R u62 Z3171 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3505,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5126 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1509 93),Z6338,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨Z2474,(R (R Z7112 u88 88) u104 104),Z2474,Z2474⟩⟩,⟨⟨Z258,Z3716,Z258,Z258⟩,⟨Z1042,(R (R Z5464 u32 32) u96 96),Z1042,Z1042⟩,⟨Z1833,(R Z6536 u92 92),Z1833,Z1833⟩,⟨(R u120 (R u116 Z2667 116) 120),(R (R Z7301 u16 16) u104 104),(R u120 (R u116 Z2667 116) 120),(R u120 (R u116 Z2667 116) 120)⟩⟩,⟨⟨Z369,(R Z4166 u78 78),Z369,Z369⟩,⟨Z1161,Z5970,Z1161,Z1161⟩,⟨(R Z2047 u104 104),Z6780,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R u62 Z2963 62),(R Z7430 u88 88),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z559,(R (R Z4803 u32 32) u96 96),Z559,Z559⟩,⟨Z1324,Z6158,Z1324,Z1324⟩,⟨(R u43 Z2249 43),(R Z6934 u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7603,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩⟩,⟨⟨⟨Z141,Z3553,Z141,Z141⟩,⟨Z921,Z5207,Z921,Z921⟩,⟨Z1572,Z6386,Z1572,Z1572⟩,⟨(R u113 Z2507 113),(R (R Z7178 u16 16) u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z292,Z3773,Z292,Z292⟩,⟨Z1098,(R (R Z5546 u32 32) u96 96),Z1098,Z1098⟩,⟨(R u109 Z1918 109),Z6596,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2719 113),(R Z7330 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4312,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1194,(R Z6008 u104 104),Z1194,Z1194⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6825 u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2999,Z7459,Z2999,Z2999⟩⟩,⟨⟨(R Z612 u92 92),(R (R (R Z4911 u32 32) u78 78) u96 96),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1355 u92 92),(R Z6210 u104 104),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2301 45),Z6964,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3339,(R Z7656 u88 88),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3417,(R Z7741 u92 92),(R u65 Z25 65)⟩,⟨(R Z695 u16 16),(R (R Z5015 u32 32) u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1410 u92 92),(R Z6264 u16 16),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2327 109),Z7005,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z181,Z3613,Z181,Z181⟩,⟨Z970,Z5358,Z970,Z970⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6450 u88 88),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2532 49),(R Z7238 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z331,Z3880,Z331,Z331⟩,⟨Z1127,(R (R Z5754 u32 32) u96 96),Z1127,Z1127⟩,⟨Z1975,Z6722,Z1975,Z1975⟩,⟨(R u120 Z2815 120),(R Z7367 u16 16),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z484,(R (R Z4568 u32 32) u96 96),Z484,Z484⟩,⟨(R Z1279 u29 29),Z6074,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u43 Z2213 43),(R Z6885 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7527 u92 92),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3464,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z775,(R Z5082 u78 78),Z775,Z775⟩,⟨(R Z1439 u32 32),Z6308,(R Z1439 u32 32),(R Z1439 u32 32)⟩,⟨(R (R Z2381 u78 78) u126 126),(R (R Z7062 u16 16) u104 104),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨(R u65 Z221 65),Z3675,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z995,Z5398,Z995,Z995⟩,⟨Z1779,(R Z6486 u88 88),Z1779,Z1779⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z7266 u104 104),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨Z350,Z4100,Z350,Z350⟩,⟨Z1149,(R (R Z5778 u32 32) u96 96),Z1149,Z1149⟩,⟨Z2006,(R Z6758 u104 104),Z2006,Z2006⟩,⟨(R u49 Z2902 49),(R Z7413 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4758 u32 32) u78 78) u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1312,Z6120,Z1312,Z1312⟩,⟨(R u107 Z2236 107),(R Z6911 u104 104),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3211,(R Z7576 u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3519,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5148 u32 32) u78 78) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1515 93),Z6350,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R (R Z2485 u104 104) u128 128),Z7138,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩⟩,⟨⟨Z267,Z3733,Z267,Z267⟩,⟨(R Z1067 u29 29),(R (R Z5468 u32 32) u96 96),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1850,(R Z6558 u92 92),Z1850,Z1850⟩,⟨(R u120 (R u116 Z2673 116) 120),(R (R Z7308 u16 16) u88 88),(R u120 (R u116 Z2673 116) 120),(R u120 (R u116 Z2673 116) 120)⟩⟩,⟨⟨Z376,Z4192,Z376,Z376⟩,⟨Z1167,Z5978,Z1167,Z1167⟩,⟨Z2053,(R Z6787 u104 104),Z2053,Z2053⟩,⟨Z2976,(R Z7438 u104 104),Z2976,Z2976⟩⟩,⟨⟨(R Z586 u16 16),Z4835,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1333,(R Z6172 u16 16),Z1333,Z1333⟩,⟨(R u107 Z2269 107),Z6938,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u64 (R (R Z3289 u32 32) u56 56) 64),(R (R Z7633 u88 88) u92 92),(R u64 (R (R Z3289 u32 32) u56 56) 64),(R u64 (R (R Z3289 u32 32) u56 56) 64)⟩⟩⟩,⟨⟨⟨Z159,Z3560,Z159,Z159⟩,⟨Z926,(R (R Z5248 u32 32) u96 96),Z926,Z926⟩,⟨Z1592,Z6394,Z1592,Z1592⟩,⟨(R u113 Z2511 113),(R Z7190 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3813,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1102,(R (R Z5588 u32 32) u96 96),Z1102,Z1102⟩,⟨(R u109 Z1931 109),Z6642,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2734,(R (R Z7336 u16 16) u88 88),Z2734,Z2734⟩⟩,⟨⟨Z429,(R (R Z4384 u32 32) u96 96),Z429,Z429⟩,⟨(R Z1198 u88 88),Z6020,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2155,(R Z6833 u104 104),Z2155,Z2155⟩,⟨(R u107 Z3031 107),(R Z7475 u104 104),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4942 u32 32) u96 96),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R Z1359 u92 92),Z6222,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2310 45),(R Z6973 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3357,(R Z7669 u88 88),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3434,(R (R Z7755 u92 92) u104 104),(R u65 Z29 65)⟩,⟨(R Z746 u16 16),Z5023,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1416,(R Z6278 u16 16),Z1416,Z1416⟩,⟨(R u45 Z2331 45),Z7012,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z186,Z3635,Z186,Z186⟩,⟨Z981,(R (R Z5375 u32 32) u96 96),Z981,Z981⟩,⟨Z1754,(R Z6458 u88 88),Z1754,Z1754⟩,⟨(R u116 (R u113 Z2552 113) 116),Z7246,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨Z335,Z3885,Z335,Z335⟩,⟨Z1131,(R (R Z5760 u32 32) u96 96),Z1131,Z1131⟩,⟨Z1987,(R Z6736 u88 88),Z1987,Z1987⟩,⟨(R u120 Z2819 120),(R Z7379 u16 16),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z495,(R (R Z4580 u32 32) u96 96),Z495,Z495⟩,⟨(R u93 Z1286 93),Z6086,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u43 Z2223 43),Z6890,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7533 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3489,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z812,(R Z5094 u78 78),Z812,Z812⟩,⟨(R u93 Z1497 93),Z6316,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7078,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3684,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1003,Z5409,Z1003,Z1003⟩,⟨Z1784,Z6502,Z1784,Z1784⟩,⟨(R u113 Z2616 113),(R Z7281 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z354,(R Z4126 u78 78),Z354,Z354⟩,⟨Z1153,Z5867,Z1153,Z1153⟩,⟨Z2021,(R Z6766 u16 16),Z2021,Z2021⟩,⟨(R u113 Z2934 113),(R Z7417 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z545 107),Z4790,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1316,(R Z6130 u92 92),Z1316,Z1316⟩,⟨(R u107 Z2240 107),(R (R Z6920 u16 16) u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u64 Z3220 64),(R Z7590 u92 92),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3525,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z883,(R (R (R Z5152 u32 32) u78 78) u96 96),Z883,Z883⟩,⟨Z1519,Z6358,Z1519,Z1519⟩,⟨(R u49 Z2492 49),Z7143,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z272,Z3756,Z272,Z272⟩,⟨(R u93 Z1076 93),Z5487,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1862 u52 52),Z6574,(R Z1862 u52 52),(R Z1862 u52 52)⟩,⟨(R u49 Z2682 49),(R (R Z7314 u16 16) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z380,(R (R Z4214 u32 32) u96 96),Z380,Z380⟩,⟨Z1186,(R Z5990 u92 92),Z1186,Z1186⟩,⟨Z2060,Z6797,Z2060,Z2060⟩,⟨Z2988,(R Z7445 u92 92),Z2988,Z2988⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4861 u32 32) u96 96),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1341,Z6184,Z1341,Z1341⟩,⟨(R u107 Z2273 107),(R Z6947 u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3321,(R Z7641 u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z163,Z3578,Z163,Z163⟩,⟨Z932,(R (R Z5271 u32 32) u96 96),Z932,Z932⟩,⟨(R u93 Z1610 93),(R Z6410 u92 92),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2516 113),Z7195,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z302,Z3825,Z302,Z302⟩,⟨Z1106,(R (R Z5611 u32 32) u96 96),Z1106,Z1106⟩,⟨Z1946,(R Z6664 u104 104),Z1946,Z1946⟩,⟨(R u120 Z2764 120),(R (R Z7343 u16 16) u92 92),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z455,Z4448,Z455,Z455⟩,⟨Z1207,Z6034,Z1207,Z1207⟩,⟨Z2178,(R Z6846 u92 92),Z2178,Z2178⟩,⟨(R u107 Z3041 107),Z7492,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u45 Z625 45),Z4954,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1363,(R Z6238 u16 16),Z1363,Z1363⟩,⟨(R u109 Z2314 109),(R Z6978 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3375,(R (R Z7676 u88 88) u104 104),Z3375,Z3375⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39868 ok39868)
