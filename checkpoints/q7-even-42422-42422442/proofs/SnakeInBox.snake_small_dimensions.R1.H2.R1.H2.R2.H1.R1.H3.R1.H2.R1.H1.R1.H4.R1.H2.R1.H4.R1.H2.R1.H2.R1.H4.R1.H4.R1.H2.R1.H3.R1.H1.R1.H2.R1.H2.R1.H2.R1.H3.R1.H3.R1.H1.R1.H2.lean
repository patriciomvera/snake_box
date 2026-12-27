import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s30136 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 57349) (lf 57349)) (node (lf 1062952877965025450) (lf 9371900865823608832078) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 1679437) (lf 7674584203072756809742) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 129754720993336) (lf 15772246187) (lf 15772246187))) (node (node (lf 2885804043) (lf 837761893560336424) (lf 2885804043) (lf 2885804043)) (node (lf 7852236851) (lf 1098994319367241776) (lf 7852236851) (lf 7852236851)) (node (lf 132505178595529) (lf 6936804515414115024916) (lf 132505178595529) (lf 132505178595529)) (lf 132507192074449)) (node (node (lf 303139) (lf 109955995140142) (lf 303139) (lf 303139)) (node (lf 34638710399019) (lf 6567788562548890320904) (lf 34638710399019) (lf 34638710399019)) (node (lf 1007643) (lf 6494019617145101828134) (lf 1007643) (lf 1007643)) (lf 9187586568371679461560)) (node (node (lf 128104984289445) (lf 116560715481146) (lf 128104984289445) (lf 128104984289445)) (node (lf 125907840344261) (lf 936838887815544844) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 7674647272159237783600) (lf 15369543845) (lf 15369543845)) (lf 3326257))) (node (node (node (lf 1335443) (lf 1080971124227833896) (lf 1335443) (lf 1335443)) (node (lf 61027123585067) (lf 1144046255204073568) (lf 61027123585067) (lf 61027123585067)) (node (lf 1062963875027697860) (lf 8560081961807954444302) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 130307497500845) (lf 114361960628286) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3288457225) (lf 92365419708456) (lf 3288457225) (lf 3288457225)) (node (lf 31339772796967) (lf 14161510460) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762089264516544363790356) (lf 130851816718356) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16846332147)) (node (node (lf 1026915284114751620) (lf 13825065006) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1126004373065261234) (lf 6936777487219280986120) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 794719) (lf 97867675353126) (lf 794719) (lf 794719)) (lf 14093884496544902398014)) (node (node (lf 25841543503883) (lf 112156629106752) (lf 25841543503883) (lf 25841543503883)) (node (lf 98531217785703672605851654) (lf 846770192460890124) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266164902) (lf 8560172052492199690288) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195205))) (node (node (node (lf 13221666949) (lf 109964249595968) (lf 13221666949) (lf 13221666949)) (node (lf 35737416605737) (lf 116010422517772) (lf 35737416605737) (lf 35737416605737)) (node (lf 131405532717255) (lf 114358739402766) (lf 131405532717255) (lf 131405532717255)) (node (lf 110621361578709332567638062) (lf 8781713142954398154832) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 945853788350218387) (lf 9371900844932887904296) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 135801968418983) (lf 765686706262343688) (lf 135801968418983) (lf 135801968418983)) (node (lf 974871) (lf 6789194542823244169252) (lf 974871) (lf 974871)) (lf 134706416615636)) (node (node (lf 1035927981061849222) (lf 954863182198341686) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 35738356211759) (lf 8560226073697495678984) (lf 35738356211759) (lf 35738356211759)) (node (lf 1876163) (lf 6936768498711723900970) (lf 1876163) (lf 1876163)) (lf 3350935)) (node (node (lf 33538393350187) (lf 16643981376) (lf 33538393350187) (lf 33538393350187)) (node (lf 99135754527527676485877768) (lf 1071953475719790604) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789404873) (lf 6936804531906789441586) (lf 132506789404873) (lf 132506789404873)) (lf 3375457))) (node (node (node (lf 1122313) (lf 13691805772) (lf 1122313) (lf 1122313)) (node (lf 7717969971) (lf 14161182740) (lf 7717969971) (lf 7717969971)) (node (lf 5436465225) (lf 8560036929110215540756) (lf 5436465225) (lf 5436465225)) (lf 62129856946281)) (node (node (lf 3825377289) (lf 116559775957036) (lf 3825377289) (lf 3825377289)) (node (lf 8120639543) (lf 8707502788712033533960) (lf 8120639543) (lf 8120639543)) (node (lf 729173) (lf 7674692301558441803812) (lf 729173) (lf 729173)) (lf 16577781943)) (node (node (lf 57728185999397) (lf 136351656640566) (lf 57728185999397) (lf 57728185999397)) (node (lf 11806208975238779568176) (lf 1071934784021839884) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047258149) (lf 104465013653546) (lf 7047258149) (lf 7047258149)) (lf 3227941)) (node (node (lf 59927477723173) (lf 136352864600136) (lf 59927477723173) (lf 59927477723173)) (node (lf 128107132035209) (lf 1062953972912341004) (lf 128107132035209) (lf 128107132035209)) (node (lf 8855486620552901755048) (lf 129754318340146) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3342697)))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (node (lf 34637904994347) (lf 1144027563506270286) (lf 34637904994347) (lf 34637904994347)) (node (lf 59928820162573) (lf 7674593210272011567118) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429734148749317144652) (lf 7674728343549600366652) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 111062084075659) (lf 92365419561000) (lf 111062084075659) (lf 111062084075659)) (node (lf 4094107685) (lf 950367285460631602) (lf 4094107685) (lf 4094107685)) (node (lf 131955422773452) (lf 101165002326036) (lf 131955422773452) (lf 131955422773452)) (lf 132507057856689)) (node (node (lf 1351843) (lf 6442975278) (lf 1351843) (lf 1351843)) (node (lf 94905178124558541550665770) (lf 7231889363602151653384) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2056413) (lf 6567833615037838524454) (lf 2056413) (lf 2056413)) (lf 8523833459)) (node (node (lf 101716705222793) (lf 1144016568389992506) (lf 101716705222793) (lf 101716705222793)) (node (lf 125907571875973) (lf 1098968476816801804) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274567) (lf 97868346441776) (lf 7047274567) (lf 7047274567)) (lf 3359035))) (node (node (node (lf 2483101701) (lf 13086752814) (lf 2483101701) (lf 2483101701)) (node (lf 61026049777679) (lf 136355548954736) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695823) (lf 6789203537927871021070) (lf 1695823) (lf 1695823)) (node (lf 1080994218401956012) (lf 130854635290686) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 5435924489) (lf 1144006672785080360) (lf 5435924489) (lf 5435924489)) (node (lf 93696104730989123407757334) (lf 1098994320709419076) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704738771093) (lf 6789149506826970382372) (lf 134704738771093) (lf 134704738771093)) (lf 16846315699)) (node (node (lf 88858040197222780681601030) (lf 1144030862041055278) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1548349) (lf 8781451894593591590920) (lf 1548349) (lf 1548349)) (node (lf 12986944728738600517712) (lf 103365233573926) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 140204578889919)) (node (node (lf 90068884478223274941366282) (lf 113256140750912) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15503843527) (lf 1044928579017981964) (lf 15503843527) (lf 15503843527)) (node (lf 62129454227529) (lf 8707800048277673082928) (lf 62129454227529) (lf 62129454227529)) (lf 3293511))) (node (node (node (lf 2617319431) (lf 1335360) (lf 2617319431) (lf 2617319431)) (node (lf 4362477609) (lf 116011630624780) (lf 4362477609) (lf 4362477609)) (node (lf 1071971074416656582) (lf 129751902421006) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 140203907735783) (lf 8781713156148537688168) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14295408787) (lf 139649252048936) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651925158) (lf 846751500762972168) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2023641) (lf 8707655926492527198244) (lf 2023641) (lf 2023641)) (lf 8121147447)) (node (node (lf 22542605918217) (lf 1144014369366474806) (lf 22542605918217) (lf 22542605918217)) (node (lf 69823216705591) (lf 9003074032256896827400) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892547) (lf 8560081977201117233194) (lf 1892547) (lf 1892547)) (lf 3244301)) (node (node (lf 24741897609229) (lf 918844281589432392) (lf 24741897609229) (lf 24741897609229)) (node (lf 110514274869385) (lf 936846584397053964) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108608430249) (lf 8781496953679609561138) (lf 128108608430249) (lf 128108608430249)) (lf 3490145))) (node (node (node (lf 110512261111943) (lf 14228414548) (lf 110512261111943) (lf 110512261111943)) (node (lf 133603213598867) (lf 1098994318561935396) (lf 133603213598867) (lf 133603213598867)) (node (lf 53331750395977) (lf 8560054943508725055508) (lf 53331750395977) (lf 53331750395977)) (lf 62129856913457)) (node (node (lf 1261056277933637640) (lf 136350985551916) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 466985) (lf 6272559592575707807752) (lf 466985) (lf 466985)) (node (lf 8120901705) (lf 104464611000356) (lf 8120901705) (lf 8120901705)) (lf 13872496543863466033208)) (node (node (lf 57728185999369) (lf 954865381221597242) (lf 57728185999369) (lf 57728185999369)) (node (lf 1441187618913452080) (lf 792714901499052044) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7852564549) (lf 107763548586026) (lf 7852564549) (lf 7852564549)) (lf 3211559)) (node (node (lf 103915728511147) (lf 113263388508236) (lf 103915728511147) (lf 103915728511147)) (node (lf 8560226109437932765320) (lf 1044949469739221004) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449976939) (lf 103366441533496) (lf 7449976939) (lf 7449976939)) (lf 3309933)))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 1597573) (lf 1597573)) (node (lf 26941189316623) (lf 1117009263874277460) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323595) (lf 7674611224670521081870) (lf 130306155323595) (lf 130306155323595)) (node (lf 13429720636300764741676) (lf 8707800054874742849596) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1171471) (lf 9150404808059149271080) (lf 1171471) (lf 1171471)) (node (lf 7852204069) (lf 950367285863284792) (lf 7852204069) (lf 7852204069)) (node (lf 1745107) (lf 8707745989688981749780) (lf 1745107) (lf 1745107)) (lf 1085498367919587504)) (node (node (lf 1351717) (lf 918844280247222318) (lf 1351717) (lf 1351717)) (node (lf 105016045559979) (lf 93467615510536) (lf 105016045559979) (lf 105016045559979)) (node (lf 137453719142602) (lf 7674638259462424887334) (lf 137453719142602) (lf 137453719142602)) (lf 17114816747)) (node (node (lf 6789194545579406164104) (lf 139650460008506) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8412670172896167502018) (lf 882796790993436684) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577798375) (lf 8781478938181588418608) (lf 16577798375) (lf 16577798375)) (lf 3375425))) (node (node (node (lf 4630618117) (lf 1597486) (lf 4630618117) (lf 4630618117)) (node (lf 3288719405) (lf 950340894362599432) (lf 3288719405) (lf 3288719405)) (node (lf 100949364644900102929465358) (lf 101164599672846) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826572574799) (lf 127556503011396) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1225023082331226120) (lf 8855337967672552390696) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 135802102669491) (lf 15570985064) (lf 135802102669491) (lf 135802102669491)) (node (lf 8117540287063797563540) (lf 6494019616045590200356) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 7852679253)) (node (node (lf 100616656707719) (lf 139646433230894) (lf 100616656707719) (lf 100616656707719)) (node (lf 4362575917) (lf 7231970428395444469768) (lf 4362575917) (lf 4362575917)) (node (lf 876645) (lf 114360350015526) (lf 876645) (lf 876645)) (lf 140204511772862)) (node (node (lf 129204227498123) (lf 14227767360) (lf 129204227498123) (lf 129204227498123)) (node (lf 1646665) (lf 801737494051029004) (lf 1646665) (lf 1646665)) (node (lf 66527500509225) (lf 8707908134668730171440) (lf 66527500509225) (lf 66527500509225)) (lf 3457359))) (node (node (node (lf 11208302727) (lf 918844288233209928) (lf 11208302727) (lf 11208302727)) (node (lf 91882494649641645491191848) (lf 1728524) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1071970524325265550) (lf 6493992585651732906004) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 140203773452495) (lf 134155988795496) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 450583) (lf 100067101294636) (lf 450583) (lf 450583)) (node (lf 9076653868811560468630) (lf 1071931485486940168) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728663) (lf 6936777502612443775012) (lf 1728663) (lf 1728663)) (lf 16712130803)) (node (node (lf 57727649128487) (lf 9150503894947532996662) (lf 57727649128487) (lf 57727649128487)) (node (lf 140200551866551) (lf 738668406630367244) (lf 140200551866551) (lf 140200551866551)) (node (lf 1925283) (lf 6936777505910978658346) (lf 1925283) (lf 1925283)) (lf 3457297)) (node (node (lf 59926403964941) (lf 927851480844189768) (lf 59926403964941) (lf 59926403964941)) (node (lf 119311039013061) (lf 936849882931986444) (lf 119311039013061) (lf 119311039013061)) (node (lf 136904835899561) (lf 104465550524466) (lf 136904835899561) (lf 136904835899561)) (lf 3195235))) (node (node (node (lf 900812293645844612) (lf 1597536) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1089973376418857106) (lf 950367284655325222) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6510223437) (lf 7231916391796985692180) (lf 6510223437) (lf 6510223437)) (lf 62129722499121)) (node (node (lf 1810581) (lf 100062001020974) (lf 1810581) (lf 1810581)) (node (lf 136901614297257) (lf 6493992579054663139336) (lf 136901614297257) (lf 136901614297257)) (node (lf 16711885013) (lf 8560226089090658467876) (lf 16711885013) (lf 16711885013)) (lf 136905775554745)) (node (node (lf 128104447402149) (lf 1144016568389730362) (lf 128104447402149) (lf 128104447402149)) (node (lf 1630403) (lf 1062930883167813644) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 8707908131370195288106) (lf 16443580645) (lf 16443580645)) (lf 3195179)) (node (node (lf 130304812884139) (lf 13690994764) (lf 130304812884139) (lf 130304812884139)) (node (lf 1663051) (lf 1062977062656868364) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 8707800052675719594040) (lf 16040960235) (lf 16040960235)) (lf 3375473)))) (node (node (node (node (lf 1597575) (lf 92369916002344) (lf 1597575) (lf 1597575)) (node (lf 61026184060943) (lf 9372026969911710318676) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306960662733) (lf 6789194530728616263694) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307900154029) (lf 129754989428796) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 113259295359110) (lf 7822257249148155150376) (lf 113259295359110) (lf 113259295359110)) (node (lf 7852236821) (lf 950367286131720252) (lf 7852236821) (lf 7852236821)) (node (lf 1744981) (lf 8707908119275567382548) (lf 1744981) (lf 1744981)) (lf 1085497268139327664)) (node (node (lf 774711505958748292) (lf 112156629106734) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 105015911276715) (lf 8560081958509419560968) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241820749) (lf 6936777503711955402790) (lf 6241820749) (lf 6241820749)) (lf 1144052310303654074)) (node (node (lf 8560118009301034123400) (lf 1080973869248479296) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8412670172895966150788) (lf 11140382732) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911047) (lf 103365904662576) (lf 16040911047) (lf 16040911047)) (lf 3506497))) (node (node (node (lf 10000343173) (lf 13087719478) (lf 10000343173) (lf 10000343173)) (node (lf 62125695688745) (lf 116008409006092) (lf 62125695688745) (lf 62125695688745)) (node (lf 114912858300559) (lf 107761669537806) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826438291503) (lf 134153572876356) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1812127763) (lf 112161460944936) (lf 1812127763) (lf 1812127763)) (node (lf 101717107859607) (lf 16376291444) (lf 101717107859607) (lf 101717107859607)) (node (lf 974937) (lf 8707628904894762926116) (lf 974937) (lf 974937)) (lf 1117027414004498644)) (node (node (lf 819747502366670982) (lf 837769590544482358) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1564735) (lf 103363220307976) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 130853024677926) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195139)) (node (node (lf 8633913990596238000266) (lf 786496) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729259970569) (lf 882802288551657484) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751456828358694338600) (lf 9003074054247129382960) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3359063))) (node (node (node (lf 13355835527) (lf 13423370312) (lf 13355835527) (lf 13355835527)) (node (lf 16107577516) (lf 950360686377500692) (lf 16107577516) (lf 16107577516)) (node (lf 62127843434573) (lf 9002749779680795328532) (lf 62127843434573) (lf 62127843434573)) (lf 1144046262788374734)) (node (node (lf 1237127) (lf 109962706092076) (lf 1237127) (lf 1237127)) (node (lf 8120639543) (lf 6272532570977943535624) (lf 8120639543) (lf 8120639543)) (node (lf 1108004269683425430) (lf 7674674287159932289060) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 17114783987)) (node (node (lf 31339370061861) (lf 116560447045686) (lf 31339370061861) (lf 31339370061861)) (node (lf 35738356260921) (lf 846754799297871884) (lf 35738356260921) (lf 35738356260921)) (node (lf 1876069) (lf 101166478721066) (lf 1876069) (lf 1876069)) (lf 3490073)) (node (node (lf 33538393350157) (lf 1080973869248675912) (lf 33538393350157) (lf 33538393350157)) (node (lf 119310502109321) (lf 936852081955274764) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789159081) (lf 114361155321906) (lf 132506789159081) (lf 132506789159081)) (lf 3178857))) (node (node (node (lf 1006739467) (lf 16644595832) (lf 1006739467) (lf 1006739467)) (node (lf 3825623061) (lf 950360688256548912) (lf 3825623061) (lf 3825623061)) (node (lf 7583965257) (lf 9002803822876323872788) (lf 7583965257) (lf 7583965257)) (lf 13577312604388730732592)) (node (node (lf 1237135) (lf 954865381221548078) (lf 1237135) (lf 1237135)) (node (lf 136351858475176) (lf 7231862342004387381256) (lf 136351858475176) (lf 136351858475176)) (node (lf 1007709) (lf 127554355527716) (lf 1007709) (lf 1007709)) (lf 136904835801273)) (node (node (lf 101716168335497) (lf 927843784262795322) (lf 101716168335497) (lf 101716168335497)) (node (lf 97926681079912863791333380) (lf 792723697592205324) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 130853293113386) (lf 15906676933) (lf 15906676933)) (lf 3359023)) (node (node (lf 130304812884133) (lf 139651667968076) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980235) (lf 15972810764) (lf 13758980235) (lf 13758980235)) (node (lf 16846282987) (lf 8707908139066776682552) (lf 16846282987) (lf 16846282987)) (lf 3539313))))) (node (node (node (node (node (lf 90117) (lf 3506553) (lf 90117) (lf 90117)) (node (lf 1062952877763674276) (lf 1080977167783559246) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 42336231399437) (lf 8560027918612425900046) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 130854232637496) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476787339) (lf 92363272077352) (lf 11476787339) (lf 11476787339)) (node (lf 3422855189) (lf 14161412144) (lf 3422855189) (lf 3422855189)) (node (lf 132505178579145) (lf 7010591491709087449108) (lf 132505178579145) (lf 132505178579145)) (lf 132507192074417)) (node (node (lf 319523) (lf 112155286831150) (lf 319523) (lf 319523)) (node (lf 33539064487979) (lf 91268592222216) (lf 33539064487979) (lf 33539064487979)) (node (lf 104576584825608356753915930) (lf 6567806593440074252326) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1121531562716496056)) (node (node (lf 101716168319113) (lf 1080966172667281466) (lf 101716168319113) (lf 101716168319113)) (node (lf 112713432342661) (lf 1044925280483049484) (lf 112713432342661) (lf 112713432342661)) (node (lf 9003074085041038983332) (lf 8560090987698906873904) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3506485))) (node (node (node (lf 7158066364012550996100) (lf 13087604776) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049810447) (lf 16643981408) (lf 61026049810447) (lf 61026049810447)) (node (lf 1062970472298815690) (lf 8707655914397899292686) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1080994218402152652) (lf 127556100358206) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 5435940873) (lf 1080956277062369320) (lf 5435940873) (lf 5435940873)) (node (lf 34638441930791) (lf 12617244732) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726248130400632852) (lf 134150351650836) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16443662515)) (node (node (lf 1368103) (lf 116554675683374) (lf 1368103) (lf 1368103)) (node (lf 1126004373065261226) (lf 7231925392399170682888) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 778319) (lf 7674674288259443916838) (lf 778319) (lf 778319)) (lf 14093884496544365527102)) (node (node (lf 58827026571307) (lf 1117004865827602496) (lf 58827026571307) (lf 58827026571307)) (node (lf 13893181639) (lf 855777391849848844) (lf 13893181639) (lf 13893181639)) (node (lf 1908841) (lf 8707746005082144538672) (lf 1908841) (lf 1908841)) (lf 3227973))) (node (node (node (lf 13221798021) (lf 116561319460928) (lf 13221798021) (lf 13221798021)) (node (lf 4362477613) (lf 116010825220108) (lf 4362477613) (lf 4362477613)) (node (lf 113813078204559) (lf 8781695092272004923406) (lf 113813078204559) (lf 113813078204559)) (node (lf 110621361578709332299202606) (lf 129756331606096) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1220629) (lf 1080956277062631464) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 792708304429219848) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038938879508502) (lf 6936768495413189017636) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 136355885383892)) (node (node (lf 1384489) (lf 100062001102902) (lf 1384489) (lf 1384489)) (node (lf 69823350956087) (lf 114358336749576) (lf 69823350956087) (lf 69823350956087)) (node (lf 1876131) (lf 7010555475006696325162) (lf 1876131) (lf 1876131)) (lf 3514795)) (node (node (lf 26941055131661) (lf 1144050653250650176) (lf 26941055131661) (lf 26941055131661)) (node (lf 99135754527527676485861384) (lf 1098975073886666764) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789404841) (lf 8707691962986127622194) (lf 132506789404841) (lf 132506789404841)) (lf 3408225))) (node (node (node (lf 335881) (lf 13826023502) (lf 335881) (lf 335881)) (node (lf 102816619585683) (lf 950356289404665892) (lf 102816619585683) (lf 102816619585683)) (node (lf 62128917192783) (lf 91269397528596) (lf 62128917192783) (lf 62128917192783)) (lf 62129856946257)) (node (node (lf 1261038683465875464) (lf 11543511084) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 4362543145) (lf 8781289765007005958152) (lf 4362543145) (lf 4362543145)) (node (lf 6510288969) (lf 8707709969688055742500) (lf 6510288969) (lf 6510288969)) (lf 9372063017957968363702)) (node (node (lf 57727112224777) (lf 139650191573046) (lf 57727112224777) (lf 57727112224777)) (node (lf 1441187619047702584) (lf 9529573388) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852630117) (lf 7674728333653995716650) (lf 7852630117) (lf 7852630117)) (lf 3309861)) (node (node (lf 59926403915789) (lf 139651399532616) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906121) (lf 12751192076) (lf 128107668906121) (lf 128107668906121)) (node (lf 9150634525732254580904) (lf 130853829984306) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3178861)))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 1138821) (lf 1138821)) (node (lf 26941189349391) (lf 131955220676686) (lf 26941189349391) (lf 26941189349391)) (node (lf 59929625468997) (lf 8560036925811680657422) (lf 59929625468997) (lf 59929625468997)) (node (lf 13429734148749317144620) (lf 8560172059089269456956) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5167489035) (lf 1080956277062221864) (lf 5167489035) (lf 5167489035)) (node (lf 4094107669) (lf 1062965522482430002) (lf 4094107669) (lf 4094107669)) (node (lf 131955422773448) (lf 9002857866071852417044) (lf 131955422773448) (lf 131955422773448)) (lf 132507057660081)) (node (node (lf 1368227) (lf 131948912050222) (lf 1368227) (lf 1368227)) (node (lf 94905178124558541550665754) (lf 7674611221371986198536) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1728715) (lf 6789194543922755797030) (lf 1728715) (lf 1728715)) (lf 8523833451)) (node (node (lf 128105521225897) (lf 131953878499386) (lf 128105521225897) (lf 128105521225897)) (node (lf 125908377247941) (lf 11006148620) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274535) (lf 7674674293757002055728) (lf 7047274535) (lf 7047274535)) (lf 3391803))) (node (node (node (lf 4630585349) (lf 116561319460910) (lf 4630585349) (lf 4630585349)) (node (lf 91277957943850287122169870) (lf 139654083887216) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 61028197523471) (lf 97866064740366) (lf 61028197523471) (lf 61028197523471)) (node (lf 1067481769849749676) (lf 134153170223166) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5436219405) (lf 7527172394363048755240) (lf 5436219405) (lf 5436219405)) (node (lf 105015777091763) (lf 14161576004) (lf 105015777091763) (lf 105015777091763)) (node (lf 134705007206549) (lf 7674593222366639472676) (lf 134705007206549) (lf 134705007206549)) (lf 9224480056519836713138)) (node (node (lf 88859811120685952419553314) (lf 131948912312366) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4362575931) (lf 9002812823478508863496) (lf 4362575931) (lf 4362575931)) (node (lf 1585320401457348696) (lf 104464745218086) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 140204578824383)) (node (node (lf 90068884532266470469812234) (lf 1080977167783411776) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13893165191) (lf 1062942977795899404) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642313) (lf 8781587024572645507120) (lf 66528037642313) (lf 66528037642313)) (lf 3424585))) (node (node (node (lf 2617368583) (lf 548928) (lf 2617368583) (lf 2617368583)) (node (lf 62126769446953) (lf 127557509644300) (lf 62126769446953) (lf 62126769446953)) (node (lf 936862535504150670) (lf 130851414065166) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 132507192058063) (lf 9003074085033454960744) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14295408773) (lf 918828887084220460) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651925142) (lf 882780298318807048) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777815) (lf 9002803831672416895012) (lf 1777815) (lf 1777815)) (lf 8523800691)) (node (node (lf 57727112241189) (lf 7527172402059630149686) (lf 57727112241189) (lf 57727112241189)) (node (lf 69823216705583) (lf 129751499767816) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892515) (lf 8707655929791062081578) (lf 1892515) (lf 1892515)) (lf 3293453)) (node (node (lf 59926403964965) (lf 8855355999663247949896) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035271) (lf 1044932977064558604) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803301) (lf 9002857882564526833714) (lf 136905372803301) (lf 136905372803301)) (lf 3514795))) (node (node (node (lf 92368171745412) (lf 14227767363) (lf 92368171745412) (lf 92368171745412)) (node (lf 837769598262853778) (lf 14161313828) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 62127843418185) (lf 8707628896098669903892) (lf 62127843418185) (lf 62127843418185)) (lf 62129856716849)) (node (node (lf 1261056277933621256) (lf 139649520484396) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 991289) (lf 6493920521460625080328) (lf 991289) (lf 991289)) (node (lf 729161) (lf 7674728330355460833316) (lf 729161) (lf 729161)) (lf 13872496543862660726840)) (node (node (lf 97318121824421) (lf 102261024358458) (lf 97318121824421) (lf 97318121824421)) (node (lf 565315) (lf 882786895388639244) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 8560226092389193351210) (lf 7852564517) (lf 7852564517)) (lf 3227943)) (node (node (lf 130304007577771) (lf 116561923440716) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262138234951729288) (lf 1062963868517138444) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315742763) (lf 104465953177656) (lf 7315742763) (lf 7315742763)) (lf 3342701)))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 1138823) (lf 1138823)) (node (lf 61026184060967) (lf 14227865684) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886871749) (lf 8560054940210190172174) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429734148748914294828) (lf 9002947960054632546364) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 5301985295) (lf 100066832859176) (lf 5301985295) (lf 5301985295)) (node (lf 7852204053) (lf 1062965522885083192) (lf 7852204053) (lf 7852204053)) (node (lf 1728707) (lf 107762072190996) (lf 1728707) (lf 1728707)) (lf 8892402629997261095088)) (node (node (lf 88255274378863047984037892) (lf 109957605818414) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 103916399648939) (lf 6567833598545164107784) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810525) (lf 8560081975002093977638) (lf 1810525) (lf 1810525)) (lf 17114816699)) (node (node (lf 8560118009301034123428) (lf 918844280247222336) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7822338331541218279556) (lf 936839987327189004) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257863) (lf 101166881374256) (lf 15638257863) (lf 15638257863)) (lf 3408193))) (node (node (node (lf 2483200005) (lf 900827140072210486) (lf 2483200005) (lf 2483200005)) (node (lf 62125695688749) (lf 1062965519663857672) (lf 62125695688749) (lf 62125695688749)) (node (lf 100949364644900102929432590) (lf 7674692289463813898254) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826572574767) (lf 9003074065242245660740) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1225023082331209736) (lf 109962437656616) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 105015777091751) (lf 1099008065611399276) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834406036) (lf 6567806592340562624548) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8121131093)) (node (node (lf 127005875314855) (lf 16107044910) (lf 127005875314855) (lf 127005875314855)) (node (lf 1423172670715281452) (lf 7674692286165279014920) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 876647) (lf 127554489745446) (lf 876647) (lf 876647)) (lf 140204511707326)) (node (node (lf 837764100167843978) (lf 1144030862041055296) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 57729259987013) (lf 828759092217905164) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751488355205487820872) (lf 8781695110963702595632) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3490127))) (node (node (node (lf 13355786375) (lf 954873085252239432) (lf 13355786375) (lf 13355786375)) (node (lf 132503030833321) (lf 14161133582) (lf 132503030833321) (lf 132503030833321)) (node (lf 1712209) (lf 6789140490831622602772) (lf 1712209) (lf 1712209)) (node (lf 9372026984762366017742) (lf 130857722298476) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3691175943) (lf 102266124582956) (lf 3691175943) (lf 3691175943)) (node (lf 1515577) (lf 9126903816) (lf 1515577) (lf 1515577)) (node (lf 2023623) (lf 9002812838871671652388) (lf 2023623) (lf 2023623)) (lf 17114800375)) (node (node (lf 31338833174537) (lf 112162400469046) (lf 31338833174537) (lf 31338833174537)) (node (lf 17114325179) (lf 765690004797243404) (lf 17114325179) (lf 17114325179)) (node (lf 1990851) (lf 8707664936990316838954) (lf 1990851) (lf 1990851)) (lf 3522833)) (node (node (lf 33538393350181) (lf 8855365006862502707272) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107132035269) (lf 1062950674377408524) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108474212521) (lf 8707746006181656166450) (lf 128108474212521) (lf 128108474212521)) (lf 3228003))) (node (node (node (lf 109962438189190) (lf 16107724912) (lf 109962438189190) (lf 109962438189190)) (node (lf 8929061901273685835922) (lf 1062965521677123622) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7583965261) (lf 7674638249566820237332) (lf 7583965261) (lf 7583965261)) (lf 62129454063665)) (node (node (lf 1810621) (lf 12214255662) (lf 1810621) (lf 1810621)) (node (lf 12416630952) (lf 6567779555349635563528) (lf 12416630952) (lf 12416630952)) (node (lf 16711885001) (lf 8707800041680603316260) (lf 16711885001) (lf 16711885001)) (lf 136905641238745)) (node (node (lf 101716705222823) (lf 109963645616186) (lf 101716705222823) (lf 101716705222823)) (node (lf 1663171) (lf 9932275724) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 127554758180906) (lf 15638241477) (lf 15638241477)) (lf 3244331)) (node (node (lf 103915728511141) (lf 1144026463994642508) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302231115) (lf 15570108428) (lf 5302231115) (lf 5302231115)) (node (lf 16846266603) (lf 8781587028970692018232) (lf 16846266603) (lf 16846266603)) (lf 3457393)))) (node (node (node (node (lf 1204363) (lf 900827139132686376) (lf 1204363) (lf 1204363)) (node (lf 34637770743847) (lf 139652204838996) (lf 34637770743847) (lf 34637770743847)) (node (lf 130306960629957) (lf 6936768483318561112078) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057823949) (lf 130854501072956) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1006739465) (lf 102265856147496) (lf 1006739465) (lf 1006739465)) (node (lf 7852040213) (lf 1062965523153518652) (lf 7852040213) (lf 7852040213)) (node (lf 64327672045637) (lf 127553281785876) (lf 64327672045637) (lf 64327672045637)) (lf 1990771)) (node (node (lf 1026915284316102818) (lf 13690830894) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 138001528610987) (lf 8707655911099364409352) (lf 138001528610987) (lf 138001528610987)) (node (lf 14832804045) (lf 7674647266661679644710) (lf 14832804045) (lf 14832804045)) (lf 2089087)) (node (node (lf 8560118009301034107016) (lf 1117002666804314176) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1630279) (lf 792726996127137804) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 8707718983484380266544) (lf 16040911015) (lf 16040911015)) (lf 3522881))) (node (node (node (lf 11074084997) (lf 1144021519950659638) (lf 11074084997) (lf 11074084997)) (node (lf 4362477615) (lf 116009482878988) (lf 4362477615) (lf 4362477615)) (node (lf 131405666967751) (lf 8560226076996030562318) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826438094895) (lf 8707908152260916215888) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10134659219) (lf 9371864816135868874792) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 639585914816921608) (lf 135802102669479) (lf 135802102669479)) (node (lf 729111) (lf 9002776810074652622884) (lf 729111) (lf 729111)) (lf 136355885498596)) (node (node (lf 1035927981128999074) (lf 837769592691966006) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 35738356244535) (lf 104462731952136) (lf 35738356244535) (lf 35738356244535)) (node (lf 1892581) (lf 134151559610406) (lf 1892581) (lf 1892581)) (lf 3227907)) (node (node (lf 1053944578863022218) (lf 139646433230912) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 57729796874249) (lf 936845484885409804) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751488355205487591464) (lf 129754184122416) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3424599))) (node (node (node (lf 11208417415) (lf 1144024269602144328) (lf 11208417415) (lf 11208417415)) (node (lf 16107577512) (lf 950367283447365652) (lf 16107577512) (lf 16107577512)) (node (lf 5436465229) (lf 90169885884436) (lf 5436465229) (lf 5436465229)) (lf 1144046262788341966)) (node (node (lf 1499287) (lf 8855355984270085161004) (lf 1499287) (lf 1499287)) (node (lf 4362543159) (lf 6493893499862860808200) (lf 4362543159) (lf 4362543159)) (node (lf 1777753) (lf 8560118002699601379364) (lf 1777753) (lf 1777753)) (lf 16577880247)) (node (node (lf 26940786647049) (lf 12214599734) (lf 26940786647049) (lf 26940786647049)) (node (lf 35738356260913) (lf 936826793187459084) (lf 35738356260913) (lf 35738356260913)) (node (lf 7315726437) (lf 7674692304856976687146) (lf 7315726437) (lf 7315726437)) (lf 3244315)) (node (node (lf 59927477755949) (lf 13422559304) (lf 59927477755949) (lf 59927477755949)) (node (lf 128106595131529) (lf 1062952873400696844) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835670185) (lf 8707908135768241799218) (lf 136904835670185) (lf 136904835670185)) (lf 3211625))) (node (node (node (lf 1812045835) (lf 17046986878) (lf 1812045835) (lf 1812045835)) (node (lf 7852204083) (lf 950363986791481392) (lf 7852204083) (lf 7852204083)) (node (lf 7584096337) (lf 96766955749396) (lf 7584096337) (lf 7584096337)) (lf 132507192107241)) (node (node (lf 1564823) (lf 102261024309294) (lf 1564823) (lf 1564823)) (node (lf 16644513960) (lf 8560027915313891016712) (lf 16644513960) (lf 16644513960)) (node (lf 761883) (lf 129753378816036) (lf 761883) (lf 761883)) (lf 1121531563521933528)) (node (node (lf 128104447402121) (lf 113262180548666) (lf 128104447402121) (lf 128104447402121)) (node (lf 97926681115941660810297348) (lf 801730896981164044) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 134151828045866) (lf 15906676901) (lf 15906676901)) (lf 3178801)) (node (node (lf 846773498580123812) (lf 954876377143345230) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 15772278987) (lf 16375513100) (lf 15772278987) (lf 15772278987)) (node (lf 16040943819) (lf 127555697705016) (lf 16040943819) (lf 16040943819)) (lf 3252619))))) (node (node (node (node (node (lf 90119) (lf 3187075) (lf 90119) (lf 90119)) (node (lf 1062952877965025444) (lf 1117005965339394126) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 59928820162629) (lf 8781388847497343172622) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 134152767569976) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 900812289283047464) (lf 13624270987) (lf 13624270987)) (node (lf 7852154917) (lf 950360688390766642) (lf 7852154917) (lf 7852154917)) (node (lf 1080978823360118984) (lf 8707691946493453205524) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 132507191877809)) (node (node (lf 352291) (lf 113254932676654) (lf 352291) (lf 352291)) (node (lf 34638576115755) (lf 6494019600652427411464) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810643) (lf 8707628905994274553894) (lf 1810643) (lf 1810643)) (lf 1121530463204868280)) (node (node (lf 128105521160357) (lf 1116994970223116346) (lf 128105521160357) (lf 128105521160357)) (node (lf 125908377215173) (lf 1062939679260966924) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 8707664940288851722288) (lf 1892455) (lf 1892455)) (lf 3359031))) (node (node (node (lf 1089541) (lf 11544059948) (lf 1089541) (lf 1089541)) (node (lf 34637770711055) (lf 1144050653250650208) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062970472097464516) (lf 8781442890692871716878) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1080994218402152620) (lf 9003074061943710777406) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 5436219407) (lf 1116985074618204200) (lf 5436219407) (lf 5436219407)) (node (lf 34638307680295) (lf 14161526846) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704738771141) (lf 6272640672762163413028) (lf 134704738771141) (lf 134704738771141)) (lf 16846348531)) (node (node (lf 30239724216359) (lf 1080980466318344238) (lf 30239724216359) (lf 30239724216359)) (node (lf 1126003273486450858) (lf 8560090965708674318344) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1040479) (lf 8560118003799113007142) (lf 1040479) (lf 1040479)) (lf 14093884494345342271550)) (node (node (lf 90067113590792198824411146) (lf 13690830912) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15503794375) (lf 882798990016725004) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642343) (lf 107763951239216) (lf 66528037642343) (lf 66528037642343)) (lf 3293509))) (node (node (node (lf 882795696851320965) (lf 131954482479168) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 62126769446957) (lf 116011093688332) (lf 62126769446957) (lf 62126769446957)) (node (lf 131405532717199) (lf 127552879132686) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203907735787) (lf 130855843250256) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5704425491) (lf 11275075624) (lf 5704425491) (lf 5704425491)) (node (lf 135802505322663) (lf 801715503818178568) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777875) (lf 7674638258362913259556) (lf 1777875) (lf 1777875)) (lf 2023543)) (node (node (lf 26940786663461) (lf 1116992771199598646) (lf 26940786663461) (lf 26940786663461)) (node (lf 69823350956079) (lf 8707908112678497615880) (lf 69823350956079) (lf 69823350956079)) (node (lf 1925351) (lf 7231916403891613597738) (lf 1925351) (lf 1925351)) (lf 3178765)) (node (node (lf 59926672416811) (lf 17046683712) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912455614661) (lf 11811553292) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835915977) (lf 9002839868166017318962) (lf 136904835915977) (lf 136904835915977)) (lf 3440993))) (node (node (node (lf 598025) (lf 116561319559252) (lf 598025) (lf 598025)) (node (lf 133603213631667) (lf 950357388916310052) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510223439) (lf 6494019607249497178132) (lf 6510223439) (lf 6510223439)) (lf 62129856946225)) (node (node (lf 1261056275651919880) (lf 1144008871808598060) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 532537) (lf 78074452492296) (lf 532537) (lf 532537)) (node (lf 8120967257) (lf 9002857874867945439268) (lf 8120967257) (lf 8120967257)) (lf 2039929)) (node (node (lf 31339370061833) (lf 918836583665762362) (lf 31339370061833) (lf 31339370061833)) (node (lf 1441187619047702576) (lf 738671705165299724) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7315693637) (lf 8560172049193664806954) (lf 7315693637) (lf 7315693637)) (lf 3326245)) (node (node (lf 59927477723149) (lf 927853679867445324) (lf 59927477723149) (lf 59927477723149)) (node (lf 8560262142083443769540) (lf 1062957271447273484) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150666052579047833768) (lf 134152364916786) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3195245)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 61026184060971) (lf 136353267253326) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928551661581) (lf 91268994875406) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016382146554406048989228) (lf 107764756545596) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5167751181) (lf 11274666024) (lf 5167751181) (lf 5167751181)) (node (lf 7852236857) (lf 14161428530) (lf 7852236857) (lf 7852236857)) (node (lf 131955422757064) (lf 103364025614356) (lf 131955422757064) (lf 131955422757064)) (lf 132506789224625)) (node (node (lf 1400995) (lf 524334) (lf 1400995) (lf 1400995)) (node (lf 94905178124558541550600218) (lf 8560054936911655288840) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2056403) (lf 6936768496512700645414) (lf 2056403) (lf 2056403)) (lf 8523833403)) (node (node (lf 128104984289417) (lf 9372026955618059157562) (lf 128104984289417) (lf 128104984289417)) (node (lf 117111747289221) (lf 765703198936973324) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927719) (lf 8560118009296671146032) (lf 7449927719) (lf 7449927719)) (lf 3244349))) (node (node (node (lf 1409392645) (lf 131954482479150) (lf 1409392645) (lf 1409392645)) (node (lf 91277957943850287122137102) (lf 139654620758136) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364644900102929465414) (lf 7674674275065304383502) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080994217999302828) (lf 114362363281476) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 5436219401) (lf 7822320299542938452008) (lf 5436219401) (lf 5436219401)) (node (lf 101717107957927) (lf 14161674320) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470204565) (lf 8560036937906308562980) (lf 134704470204565) (lf 134704470204565)) (lf 2007157)) (node (node (lf 88859811084653856798556166) (lf 136347495694382) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738222026797) (lf 97865662087176) (lf 35738222026797) (lf 35738222026797)) (node (lf 1585320401457315920) (lf 107763280150566) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 140204310388927)) (node (node (lf 102815948431499) (lf 13825065024) (lf 102815948431499) (lf 102815948431499)) (node (lf 15503777927) (lf 1098971775351734284) (lf 15503777927) (lf 15503777927)) (node (lf 66528037642281) (lf 9002947953457562779696) (lf 66528037642281) (lf 66528037642281)) (lf 3490121))) (node (node (node (lf 9597689991) (lf 1597504) (lf 9597689991) (lf 9597689991)) (node (lf 7583703081) (lf 129756532932620) (lf 7583703081) (lf 7583703081)) (node (lf 1071971074416656526) (lf 134149948997646) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 140203907735759) (lf 129757942218856) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 116558232961156) (lf 11543101484) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076626847213796245654) (lf 1044909887320064008) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728711) (lf 96768029491236) (lf 1728711) (lf 1728711)) (lf 8523800679)) (node (node (lf 31339370061863) (lf 109963377180726) (lf 31339370061863) (lf 31339370061863)) (node (lf 69823216672815) (lf 130851011411976) (lf 69823216672815) (lf 69823216672815)) (node (lf 1990891) (lf 9002803834970951778346) (lf 1990891) (lf 1990891)) (lf 3326221)) (node (node (lf 33538124898317) (lf 112163608428616) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912455614601) (lf 1062947375842476044) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789388489) (lf 103366038880306) (lf 132506789388489) (lf 132506789388489)) (lf 3539297))) (node (node (node (lf 109960357789828) (lf 14228676692) (lf 109960357789828) (lf 109960357789828)) (node (lf 1089973376620322978) (lf 950356289538883622) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 5436448841) (lf 93468420816916) (lf 5436448841) (lf 5436448841)) (lf 62129722695761)) (node (node (lf 1270046982567772170) (lf 100059853537326) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 4362543145) (lf 8707529810309797806088) (lf 4362543145) (lf 4362543145)) (node (lf 991321) (lf 8560172045895129923620) (lf 991321) (lf 991321)) (lf 13872496542763149099064)) (node (node (lf 101716168335525) (lf 1080966172667019322) (lf 101716168335525) (lf 101716168335525)) (node (lf 581699) (lf 936830091722391564) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 8707800044979138199594) (lf 6778560549) (lf 6778560549)) (lf 3326247)) (node (node (lf 103915460059301) (lf 1080976068271931468) (lf 103915460059301) (lf 103915460059301)) (node (lf 8560262142083443769480) (lf 1071971067906097164) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8255299691) (lf 107764488110136) (lf 8255299691) (lf 8255299691)) (lf 3162479)))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (node (lf 34637904994319) (lf 1144030862041153620) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510062301381) (lf 8781415869095107444750) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057873101) (lf 114361826410556) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13892706443) (lf 7379535391378320605224) (lf 13892706443) (lf 13892706443)) (node (lf 4093943829) (lf 1098994319904112696) (lf 4093943829) (lf 4093943829)) (node (lf 1990867) (lf 8560226080294565445652) (lf 1990867) (lf 1990867)) (lf 1085498367919390896)) (node (node (lf 95119098552453) (lf 13422362670) (lf 95119098552453) (lf 95119098552453)) (node (lf 138001394393267) (lf 7231916385199915925512) (lf 138001394393267) (lf 138001394393267)) (node (lf 6510321749) (lf 8707655927592038826022) (lf 6510321749) (lf 6510321749)) (lf 16846315707)) (node (node (lf 8560081976655523119240) (lf 927851479636181056) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8412634141899923931268) (lf 1044926379994693644) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257831) (lf 7674692308155511570480) (lf 15638257831) (lf 15638257831)) (lf 3440961))) (node (node (node (lf 4630683653) (lf 107214598307894) (lf 4630683653) (lf 4630683653)) (node (lf 35737416622121) (lf 1098994316682887176) (lf 35737416622121) (lf 35737416622121)) (node (lf 114912858300615) (lf 103363622961166) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129856700463) (lf 129755526299716) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1204243) (lf 9371846801737359360040) (lf 1204243) (lf 1204243)) (node (lf 105015777091735) (lf 15839420524) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002017000365523092) (lf 6936741473815424745508) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 136905641320661)) (node (node (lf 127004935774343) (lf 16643981358) (lf 127004935774343) (lf 127004935774343)) (node (lf 12685107373) (lf 8560136001704948105224) (lf 12685107373) (lf 12685107373)) (node (lf 843843) (lf 9003074048749571244070) (lf 843843) (lf 843843)) (lf 140204243271870)) (node (node (lf 1053944578930204834) (lf 131948912312384) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 57729796874309) (lf 846773490995822604) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205487820840) (lf 127555160834096) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3375445))) (node (node (node (lf 10134610055) (lf 109964249792584) (lf 10134610055) (lf 10134610055)) (node (lf 11879678120) (lf 950349691261059092) (lf 11879678120) (lf 11879678120)) (node (lf 44535523156041) (lf 6936714443421567451156) (lf 44535523156041) (lf 44535523156041)) (node (lf 1144046262788374758) (lf 134156257230956) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1237139) (lf 11543248940) (lf 1237139) (lf 1237139)) (node (lf 4362543159) (lf 6051171642093026263048) (lf 4362543159) (lf 4362543159)) (node (lf 1630359) (lf 97867541135396) (lf 1630359) (lf 1630359)) (lf 16712130791)) (node (node (lf 57728185999399) (lf 927841585239539766) (lf 57728185999399) (lf 57728185999399)) (node (lf 17114325175) (lf 792711602964119564) (lf 17114325175) (lf 17114325175)) (node (lf 1990819) (lf 97867943788586) (lf 1990819) (lf 1990819)) (lf 3408153)) (node (node (lf 26941055082509) (lf 113263120072776) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455598217) (lf 1071957873766367244) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803273) (lf 107764085456946) (lf 136905372803273) (lf 136905372803273)) (lf 3309923))) (node (node (node (lf 109962438189188) (lf 1144046259834699888) (lf 109962438189188) (lf 109962438189188)) (node (lf 4094107699) (lf 14161330214) (lf 4094107699) (lf 4094107699)) (node (lf 62128917192777) (lf 8560081965106489327636) (lf 62128917192777) (lf 62128917192777)) (lf 13577312605488510795824)) (node (node (lf 14832607381) (lf 102258876825646) (lf 14832607381) (lf 14832607381)) (node (lf 136351858475176) (lf 6789140484234552836104) (lf 136351858475176) (lf 136351858475176)) (node (lf 136354006204616) (lf 9002947946860493013028) (lf 136354006204616) (lf 136354006204616)) (lf 136905641238713)) (node (node (lf 97318121824393) (lf 918836585008037946) (lf 97318121824393) (lf 97318121824393)) (node (lf 1613893) (lf 747687700647411724) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 9003074050948594499626) (lf 15638241445) (lf 15638241445)) (lf 3309867)) (node (node (lf 130304007577765) (lf 131955086458956) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893214411) (lf 1099008059235991564) (lf 13893214411) (lf 13893214411)) (node (lf 15906726091) (lf 9002947957855609290808) (lf 15906726091) (lf 15906726091)) (lf 3482023)))) (node (node (node (node (lf 1335435) (lf 918826693899681832) (lf 1335435) (lf 1335435)) (node (lf 25841409253391) (lf 1117024657037197408) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854109071898132676) (lf 7231916388498450808846) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057823917) (lf 134153036005436) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3288457229) (lf 900812289283194920) (lf 3288457229) (lf 3288457229)) (node (lf 11363716799950966112276) (lf 1098994320172548156) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 64327135043605) (lf 9003074038853966594068) (lf 64327135043605) (lf 64327135043605)) (lf 7852679219)) (node (node (lf 8412490009117514285188) (lf 954876376337989678) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 138001260109995) (lf 96766150443016) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810645) (lf 8560090982201348735014) (lf 1810645) (lf 1810645)) (lf 69827243663423)) (node (node (lf 1400875) (lf 13422362688) (lf 1400875) (lf 1400875)) (node (lf 5302198343) (lf 801734195516096524) (lf 5302198343) (lf 5302198343)) (node (lf 16577781927) (lf 104465416306736) (lf 16577781927) (lf 16577781927)) (lf 3547567))) (node (node (node (lf 13221568645) (lf 12483584058) (lf 13221568645) (lf 13221568645)) (node (lf 62126769446959) (lf 116009617113100) (lf 62126769446959) (lf 62126769446959)) (node (lf 114912858267791) (lf 8707800029585975410702) (lf 114912858267791) (lf 114912858267791)) (node (lf 110621361578709332567834670) (lf 8781695128555888640080) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 12013707411) (lf 927833888658145320) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841255) (lf 666607512983797768) (lf 105015642841255) (lf 105015642841255)) (node (lf 974919) (lf 93469494558756) (lf 974919) (lf 974919)) (lf 136355885498580)) (node (node (lf 1035920284480454790) (lf 102266795671606) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 35738356244527) (lf 8707745983091911983112) (lf 35738356244527) (lf 35738356244527)) (node (lf 1925349) (lf 6567833617236861780010) (lf 1925349) (lf 1925349)) (lf 3252619)) (node (node (lf 1417261) (lf 16107044928) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485877828) (lf 1044931877552914444) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751488355205353373736) (lf 130853695766576) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3359067))) (node (node (node (lf 13356032135) (lf 954875284275494988) (lf 13356032135) (lf 13356032135)) (node (lf 131953275011240) (lf 1044951121959649300) (lf 131953275011240) (lf 131953275011240)) (node (lf 53331750412361) (lf 6494001592850987663380) (lf 53331750412361) (lf 53331750412361)) (lf 1144045712696983758)) (node (node (lf 12282159239) (lf 112161729380396) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023607) (lf 6936615357632695353352) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510288981) (lf 9002839860469435924516) (lf 6510288981) (lf 6510288981)) (lf 17114783975)) (node (node (lf 57727649128485) (lf 1144014369366736950) (lf 57727649128485) (lf 57727649128485)) (node (lf 35738356228145) (lf 1044913185854963724) (lf 35738356228145) (lf 35738356228145)) (node (lf 7852597349) (lf 8707709972986590625834) (lf 7852597349) (lf 7852597349)) (lf 3178789)) (node (node (lf 59926672416781) (lf 1144024264971386952) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107668971721) (lf 1071960072789655564) (lf 128107668971721) (lf 128107668971721)) (node (lf 9150666052579048063176) (lf 127555295051826) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3228009))) (node (node (node (lf 2885787659) (lf 17047249022) (lf 2885787659) (lf 2885787659)) (node (lf 4094058533) (lf 950367285326413872) (lf 4094058533) (lf 4094058533)) (node (lf 114912858317001) (lf 8707664924895688933396) (lf 114912858317001) (lf 114912858317001)) (lf 132507192107217)) (node (node (lf 1564815) (lf 1080966172666970158) (lf 1564815) (lf 1564815)) (node (lf 1531963) (lf 9002749773083725561864) (lf 1531963) (lf 1531963)) (node (lf 1007699) (lf 130852890460196) (lf 1007699) (lf 1007699)) (lf 1121531563521933496)) (node (node (lf 101716705222821) (lf 954865382027067450) (lf 101716705222821) (lf 101716705222821)) (node (lf 97926681115943859833552900) (lf 846766893925957644) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 6936777509209513541680) (lf 16443547845) (lf 16443547845)) (lf 3211569)) (node (node (lf 8707709976289488486564) (lf 8855392031758801862734) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893197963) (lf 81373390077966) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 8781713129760258621496) (lf 16040943787) (lf 16040943787)) (lf 3408249))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941189349415) (lf 13825212494) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388872717) (lf 90169483231246) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722466349) (lf 104466221613116) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13624500363) (lf 918826688060964904) (lf 13624500363) (lf 13624500363)) (node (lf 7852154901) (lf 950362887414054962) (lf 7852154901) (lf 7852154901)) (node (lf 114912791199944) (lf 9002839851673342902292) (lf 114912791199944) (lf 114912791199944)) (lf 132507057856721)) (node (node (lf 417827) (lf 116553870213166) (lf 417827) (lf 417827)) (node (lf 94902964506261946789871642) (lf 6567806576947399835656) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1810635) (lf 93469628776486) (lf 1810635) (lf 1810635)) (lf 2056315)) (node (node (lf 128104447385737) (lf 12483035194) (lf 128104447385737) (lf 128104447385737)) (node (lf 117111478853765) (lf 1071946878649925644) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 9002812845468741419056) (lf 7449944167) (lf 7449944167)) (lf 3424567))) (node (node (node (lf 872488965) (lf 13087637548) (lf 872488965) (lf 872488965)) (node (lf 61027123585063) (lf 17046683744) (lf 61027123585063) (lf 61027123585063)) (node (lf 1062970472298815684) (lf 96766553096206) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 8855504637150434525356) (lf 129755123646526) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3288440841) (lf 11274813480) (lf 3288440841) (lf 3288440841)) (node (lf 93696104730989123407855638) (lf 1062965523690389572) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311307415701) (lf 6494001601647080685604) (lf 119311307415701) (lf 119311307415701)) (lf 16577880243)) (node (node (lf 30239724199943) (lf 14227767342) (lf 30239724199943) (lf 30239724199943)) (node (lf 1126004372998078634) (lf 8707664918298619166728) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 12986944728738600517712) (lf 101166210285606) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 140204578889967)) (node (node (lf 90068884532267570048622626) (lf 1144026463994478656) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 13490512007) (lf 936842186350477324) (lf 13490512007) (lf 13490512007)) (node (lf 66528037642341) (lf 8560226095687728234544) (lf 66528037642341) (lf 66528037642341)) (lf 3342661))) (node (node (node (lf 1105927) (lf 524323) (lf 1105927) (lf 1105927)) (node (lf 7583703085) (lf 116011227922444) (lf 7583703085) (lf 7583703085)) (node (lf 131405532684431) (lf 8781713106670514438158) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192090831) (lf 134154378182736) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 696341) (lf 131952670539816) (lf 696341) (lf 696341)) (node (lf 7010591510958326464662) (lf 828737101985054728) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777863) (lf 8560081973902582349860) (lf 1777863) (lf 1777863)) (lf 8523817079)) (node (node (lf 31338833174565) (lf 12214337590) (lf 31338833174565) (lf 31338833174565)) (node (lf 34638576148527) (lf 127552476479496) (lf 34638576148527) (lf 34638576148527)) (node (lf 1990887) (lf 7674638261661448142890) (lf 1990887) (lf 1990887)) (lf 3195149)) (node (node (lf 33538124898341) (lf 7600977402648716738632) (lf 33538124898341) (lf 33538124898341)) (node (lf 128106595147973) (lf 882803388063301644) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835915945) (lf 101167015591986) (lf 136904835915945) (lf 136904835915945)) (lf 3473761))) (node (node (node (lf 4899282953) (lf 1080980471888609364) (lf 4899282953) (lf 4899282953)) (node (lf 133602945163411) (lf 1062965521542905892) (lf 133602945163411) (lf 133602945163411)) (node (lf 7583965263) (lf 7231889370199221420052) (lf 7583965263) (lf 7583965263)) (lf 62129856913489)) (node (node (lf 1261056277933637652) (lf 131952938975276) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 8120705081) (lf 6124985639985762959368) (lf 8120705081) (lf 8120705081)) (node (lf 794713) (lf 103365099356196) (lf 794713) (lf 794713)) (lf 66528306077753)) (node (node (lf 57728186064937) (lf 927843783054721082) (lf 57728186064937) (lf 57728186064937)) (node (lf 1441187619047669808) (lf 765693303332175884) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315693605) (lf 8707746001783609655338) (lf 7315693605) (lf 7315693605)) (lf 3162407)) (node (node (lf 97318390292645) (lf 8855365009061525962828) (lf 97318390292645) (lf 97318390292645)) (node (lf 7969930299079227113608) (lf 13153894412) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150666052578913616040) (lf 9002857885863061717048) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3244397)))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 1335429) (lf 1335429)) (node (lf 34637904994343) (lf 139651802185806) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912724082885) (lf 6494019603950962294798) (lf 114912724082885) (lf 114912724082885)) (node (lf 13429734148749316948012) (lf 8560226102284798001212) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 9887797121270128132100) (lf 819747495453573160) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3825508373) (lf 950362887816708152) (lf 3825508373) (lf 3825508373)) (node (lf 696403) (lf 104463537258516) (lf 696403) (lf 696403)) (lf 1085498367919587536)) (node (node (lf 1466531) (lf 139646432968750) (lf 1466531) (lf 1466531)) (node (lf 105016045559987) (lf 8707628889501600137224) (lf 105016045559987) (lf 105016045559987)) (node (lf 2056395) (lf 7010555472807673069606) (lf 2056395) (lf 2056395)) (lf 17114816755)) (node (node (lf 128105521160329) (lf 136351925076026) (lf 128105521160329) (lf 128105521160329)) (node (lf 125908377182341) (lf 792724797103849484) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040927463) (lf 8707691961886615994416) (lf 16040927463) (lf 16040927463)) (lf 3350935))) (node (node (node (lf 2483134469) (lf 1335342) (lf 2483134469) (lf 2483134469)) (node (lf 1450033) (lf 116007603634184) (lf 1450033) (lf 1450033)) (node (lf 100948774286038799349235726) (lf 9002839848374808018958) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 8707908145663846449220) (lf 1957999) (lf 1957999))) (node (node (lf 1225023082331226124) (lf 900812290893873192) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 101717107957911) (lf 1062977069569114216) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002018649834406084) (lf 91270471270436) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 66528306159701)) (node (node (lf 88859811120682653817520134) (lf 786478) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4094124077) (lf 101164197019656) (lf 4094124077) (lf 4094124077)) (node (lf 843877) (lf 8560226090190170095654) (lf 843877) (lf 843877)) (lf 140204511772910)) (node (node (lf 129205167038635) (lf 1144027563506122816) (lf 129205167038635) (lf 129205167038635)) (node (lf 8486430125394151096454) (lf 11408850956) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129453998121) (lf 114361021104176) (lf 62129453998121) (lf 62129453998121)) (lf 3359055))) (node (node (node (lf 10134560903) (lf 139651063988288) (lf 10134560903) (lf 10134560903)) (node (lf 7583834161) (lf 134154579509260) (lf 7583834161) (lf 7583834161)) (node (lf 1071971074416623758) (lf 6272631656766815633428) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 140203773485263) (lf 130857453863016) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1237015) (lf 9150404810258172526636) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 1062924286097981448) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023635) (lf 6789203550022498926628) (lf 2023635) (lf 2023635)) (lf 8523800631)) (node (node (lf 26940786663433) (lf 918834385984782390) (lf 26940786663433) (lf 26940786663433)) (node (lf 12819325111) (lf 134149546344456) (lf 12819325111) (lf 12819325111)) (node (lf 1925315) (lf 96768432144426) (lf 1925315) (lf 1925315)) (lf 3375377)) (node (node (lf 59927477723179) (lf 9371864833728054919240) (lf 59927477723179) (lf 59927477723179)) (node (lf 128106595147913) (lf 11945787404) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789388457) (lf 8707718984583891894322) (lf 132506789388457) (lf 132506789388457)) (lf 3162467))) (node (node (node (lf 900812293645844612) (lf 1335392) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1089971177395601554) (lf 950362886608748582) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62128917192781) (lf 6567833605142233874452) (lf 62128917192781) (lf 62128917192781)) (lf 62129722695729)) (node (node (lf 1548437) (lf 918834384642424878) (lf 1548437) (lf 1548437)) (node (lf 8120705081) (lf 81372987424776) (lf 8120705081) (lf 8120705081)) (node (lf 14564368585) (lf 107763145932836) (lf 14564368585) (lf 14564368585)) (lf 136905775554793)) (node (node (lf 92919941079177) (lf 12482773050) (lf 92919941079177) (lf 92919941079177)) (node (lf 1614019) (lf 1044916484389896204) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 114360618450986) (lf 15906709733) (lf 15906709733)) (lf 3162411)) (node (node (lf 130303739125925) (lf 1117004865827766348) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443753096) (lf 13959299084) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449960491) (lf 8560226100085774745656) (lf 7449960491) (lf 7449960491)) (lf 3342703)))) (node (node (node (node (lf 1335431) (lf 92369915854888) (lf 1335431) (lf 1335431)) (node (lf 61027123601455) (lf 131955623329876) (lf 61027123601455) (lf 61027123601455)) (node (lf 130306155323589) (lf 93468018163726) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057873069) (lf 127555966140476) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13892706439) (lf 7600896320263237877800) (lf 13892706439) (lf 13892706439)) (node (lf 7852236837) (lf 14161477688) (lf 7852236837) (lf 7852236837)) (node (lf 1728659) (lf 114359142055956) (lf 1728659) (lf 1728659)) (lf 1085498367650955440)) (node (node (lf 125905692598437) (lf 927853678659469358) (lf 125905692598437) (lf 125905692598437)) (node (lf 138001394393259) (lf 7674638242969750470664) (lf 138001394393259) (lf 138001394393259)) (node (lf 6510321741) (lf 96768163708966) (lf 6510321741) (lf 6510321741)) (lf 16846250171)) (node (node (lf 8560118005452542083208) (lf 109957605818432) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8412670170696942895236) (lf 1062940778772611084) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577847527) (lf 8707709976285125509168) (lf 16577847527) (lf 16577847527)) (lf 3473729))) (node (node (node (lf 4630814725) (lf 12215148598) (lf 4630814725) (lf 4630814725)) (node (lf 3288719401) (lf 14161084424) (lf 3288719401) (lf 3288719401)) (node (lf 131405666967755) (lf 104463134605326) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826438324271) (lf 130855037943876) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 3422724115) (lf 918826689403387944) (lf 3422724115) (lf 3422724115)) (node (lf 135802505339063) (lf 15973638254) (lf 135802505339063) (lf 135802505339063)) (node (lf 729159) (lf 7674611236765148987428) (lf 729159) (lf 729159)) (lf 136905641205973)) (node (node (lf 127005875298439) (lf 17046683694) (lf 127005875298439) (lf 127005875298439)) (node (lf 12685099180) (lf 9002857859474782650376) (lf 12685099180) (lf 12685099180)) (node (lf 876611) (lf 129753513033766) (lf 876611) (lf 876611)) (lf 1148555360443678910)) (node (node (lf 1053936882281627786) (lf 136347495694400) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 44535120437257) (lf 855780690384781324) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807456308923179341512744) (lf 8781713125362212110384) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3391829))) (node (node (node (lf 11208351879) (lf 1080973874818842696) (lf 11208351879) (lf 11208351879)) (node (lf 131953275011240) (lf 950356288330924052) (lf 131953275011240) (lf 131953275011240)) (node (lf 53331750412365) (lf 7231862348601457147924) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080995317913796814) (lf 134156391448686) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12282159251) (lf 7527172396562072010796) (lf 12282159251) (lf 12282159251)) (node (lf 466999) (lf 6124958618387998687240) (lf 466999) (lf 466999)) (node (lf 2023575) (lf 6936804524210208047140) (lf 2023575) (lf 2023575)) (lf 16712130743)) (node (node (lf 57727112241161) (lf 113261912113206) (lf 57727112241161) (lf 57727112241161)) (node (lf 139650796044470) (lf 828740400519954444) (lf 139650796044470) (lf 139650796044470)) (node (lf 8929278100447367282850) (lf 8707691958588081111082) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424537)) (node (node (lf 59926672416805) (lf 116561655005256) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107668906181) (lf 12348489740) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803241) (lf 8560226096787239862322) (lf 136905372803241) (lf 136905372803241)) (lf 3342691))) (node (node (node (lf 1138699) (lf 16644333688) (lf 1138699) (lf 1138699)) (node (lf 3825623077) (lf 14161362986) (lf 3825623077) (lf 3825623077)) (node (lf 6510223433) (lf 8707655917696434176020) (lf 6510223433) (lf 6510223433)) (lf 13577312605488242360368)) (node (node (lf 14765490324) (lf 900822184887795758) (lf 14765490324) (lf 14765490324)) (node (lf 16644513974) (lf 6936714436824497684488) (lf 16644513974) (lf 16644513974)) (node (lf 761931) (lf 114360215797796) (lf 761931) (lf 761931)) (lf 136905641107641)) (node (node (lf 128104984289447) (lf 112162668904506) (lf 128104984289447) (lf 128104984289447)) (node (lf 46734412161093) (lf 765702099425329164) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 129753781469226) (lf 16443613413) (lf 16443613413)) (lf 3326251)) (node (node (lf 130304812916909) (lf 136353133035596) (lf 130304812916909) (lf 130304812916909)) (node (lf 15772262603) (lf 15838576652) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 114361557975096) (lf 15906726059) (lf 15906726059)) (lf 3506545)))) (node (node (node (node (lf 1597579) (lf 92369916264488) (lf 1597579) (lf 1597579)) (node (lf 61026049810471) (lf 16107044960) (lf 61026049810471) (lf 61026049810471)) (node (lf 990906280989769924) (lf 7674638246268285353998) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 132507057627309) (lf 107764890763326) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5435940877) (lf 954855485616947240) (lf 5435940877) (lf 5435940877)) (node (lf 1499191) (lf 12617146428) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 129752305074196) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16577896691)) (node (node (lf 1026913085091496068) (lf 113256140750894) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 855787295844221098) (lf 6789203534629336137736) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1810637) (lf 8707664934791293583398) (lf 1810637) (lf 1810637)) (lf 14093884496544902529118)) (node (node (lf 32438747504683) (lf 927853678659469376) (lf 32438747504683) (lf 32438747504683)) (node (lf 6912811079) (lf 828755793682972684) (lf 6912811079) (lf 6912811079)) (node (lf 15503777959) (lf 7674728336952530599984) (lf 15503777959) (lf 15503777959)) (lf 3178821))) (node (node (node (lf 11074183301) (lf 13087752250) (lf 11074183301) (lf 11074183301)) (node (lf 7583703087) (lf 116010288283660) (lf 7583703087) (lf 7583703087)) (node (lf 131405666967695) (lf 8781587005880947834894) (lf 131405666967695) (lf 131405666967695)) (node (lf 110620845065368920025317422) (lf 127557308317776) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013723795) (lf 113260972589096) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841239) (lf 738665108095467528) (lf 105015642841239) (lf 105015642841239)) (node (lf 581655) (lf 6567833613938326896676) (lf 581655) (lf 581655)) (lf 1117027414004498644)) (node (node (lf 8486322021408760414342) (lf 918834384642506806) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 69823350956091) (lf 107761266884616) (lf 69823350956091) (lf 69823350956091)) (node (lf 1990885) (lf 6789194546121779052586) (lf 1990885) (lf 1990885)) (lf 3293443)) (node (node (lf 26941055131685) (lf 1144046255204073536) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135164195684672269221896) (lf 1062946276330831884) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136905372803303) (lf 134152230699056) (lf 136905372803303) (lf 136905372803303)) (lf 3318163))) (node (node (node (lf 7305658333200028598407) (lf 13691543628) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3959873587) (lf 1062965520469164052) (lf 3959873587) (lf 3959873587)) (node (lf 62127843434569) (lf 7674593213570546450452) (lf 62127843434569) (lf 62127843434569)) (lf 1974385)) (node (node (lf 3825393673) (lf 113261241024556) (lf 3825393673) (lf 3825393673)) (node (lf 3825655849) (lf 8559928836122088685576) (lf 3825655849) (lf 3825655849)) (node (lf 5973385289) (lf 101166076067876) (lf 5973385289) (lf 5973385289)) (lf 17114783927)) (node (node (lf 31338833158153) (lf 131953610063926) (lf 31338833158153) (lf 31338833158153)) (node (lf 35738222010417) (lf 1062927584632881164) (lf 35738222010417) (lf 35738222010417)) (node (lf 7047258181) (lf 103365502009386) (lf 7047258181) (lf 7047258181)) (lf 3195173)) (node (node (lf 33538124849165) (lf 131954818023496) (lf 33538124849165) (lf 33538124849165)) (node (lf 119311039013001) (lf 12616957964) (lf 119311039013001) (lf 119311039013001)) (node (lf 9150666052579048063144) (lf 9003074055346641010738) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3309929))) (node (node (node (lf 5033271307) (lf 94569274638376) (lf 5033271307) (lf 5033271307)) (node (lf 4094058517) (lf 950373882396278832) (lf 4094058517) (lf 4094058517)) (node (lf 132505178595533) (lf 97866467393556) (lf 132505178595533) (lf 132505178595533)) (lf 132507192107185)) (node (node (lf 12751913102) (lf 12482723886) (lf 12751913102) (lf 12751913102)) (node (lf 34638710399027) (lf 90169080578056) (lf 34638710399027) (lf 34638710399027)) (node (lf 1007691) (lf 134151425392676) (lf 1007691) (lf 1007691)) (lf 1121531563521802424)) (node (node (lf 97318121808009) (lf 8855392020763685584954) (lf 97318121808009) (lf 97318121808009)) (node (lf 117111747322053) (lf 882795691481792524) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547813) (lf 7231925414389403238448) (lf 16443547813) (lf 16443547813)) (lf 3244337)) (node (node (lf 1062946280693907620) (lf 116562057658446) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8634004080183119200394) (lf 6493992582353198022670) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250155) (lf 9003074058645175894072) (lf 16846250155) (lf 16846250155)) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p30136 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d7a7e4c7850f213f1e0738fc59f2e1e52257c491095d3d4e2488f529f871f343cd83688fe71fd43f94fc18daa16fc37d4fbf89b21bec2ea83ae9d571b7c7558f8e9f7b08d41a283669f7704941544fb9890239f2755c71306a23aac7db47fd8ffa1ba27b5c5251ed53ede06d80fe9f5f0fd428847c99f5e1ba2164c4e50f910b1e16384d705913ed628483209e9b0d447a64fb38d8e0cfc7b54ebd9eb20d923fec5bd0ff920262488ebc8f1720243c54785901a1e123dcc80d0f72130a7d8c6d90dba155a7d7c29901cd3aee7bb83669007124475d479b8f3a1e6a3e4ce650f921f2c40186b30dd13eb611d83669f5720443d8c7f50f613ea603280e89cd71b2416c8e6a9d573aac1914fa7852603927d2c4950a213e8e2ca85e09f43125c24880cc9f3f01940724f9d852e33523c3c8010f0d3e6e0738f998f8a3e5e40087569f2b1b5436885569ed30d0c7b48f6c9eb33d644054f938e221c3c2ab4f91892a1c3c3554f8f8e260d4c39b44b3892212ca257c37f095d3e362b786249f1712442574f898f961f227c3c0bd04d501d606c83a709b101ce039800900e93d7e2e58f5e9f0b0b6c1b34f098b1e15bc7844f8384be37327c0c23d06cd3dfe32286490aad3df616b82a68f6f138424787b69ef739947bcc3631eef1f243e587989eeb13cc2ea87029ee71f047b8c80d10153dbe3568f609edb149436783430e413dae3908f69901620343c883629ecf0d1c6e84f6587460fb27b0c4e1091e14540638f609ec7123c26e8f6189463a0c73247b78946039c3aac7b710121d527afc6d30b7e155c38886450e5d3d7624886b71d0e155a7adc7c90f96200a7acc80d0f213d5e27886fe822700dc0894f5589de14742584f538a360dfc2584f5185de13b4074459d8b3e167426c4f4f8bfa19527a6c7131e631b7c3984e8b82163a2c15d84d90b3e3cc2745c10b02760bd436a8e8a8eb31f2c3ac4f4b8aee18aa7a4c58f032d3d1e27984d89e8b17dc0da4f438a9a18927a0c6890ade16540bb85de9e7f043c15e859502ee04ea3f5c10f0fd53cf62f882029e7717bc111808103513ce62ca81771dd93cde02a84d89e6b163c32a4f33810208740d44f3180ba04f2797c083036d3cb61b5840d06f93cae3b7875c9e53043c354826e8f4b1efc3d24f278ece1d72792c10f0a7e09ba791c3a507d93c860fb85770d761b0437b851d0962144477b85f50c553c7e0c58f108c2317ac3084f1d874e008a78dc07d011d3c661b5849d06f53c5e08785450a9a050400a82729cbb17bc72e4f15821e004c00d81410a8e09ca789c65f0c453c4637a82fa9e1f197c2ef4f0d89de1362785c3c70bc13c2633d85e09e0f0ab41794e8b8b3e1362382c0411d151bf637e84c90e091f763fd87dc9e0b17c43124f03876210047654747900e1d1a780c7730e7a3a9277fc54d0ca91ce639c80069dfb15ec3124efb8bfe144277cc36b0ad212741be4e5f8212397a77bc41b0826144277ac50f0845047e0848575023d3bce2bd8ef18212047a1ccc36f07313bbe02e84d89d4f17ac082807d081a3a9a776c05702793bae09c813b002615140dd4ee98afe046e084811a9d4f3a9c0d44ee7806201f42068ee59d7e18323f5c0bd1d6d1d063a087ea8ecf20143b34ee380fa103475381aa8ed704240218581023d1cf639e876a8faf14e43a087d69dc311142884edf86e201642238599075d069e2f581a69dbb188c76dc5f30bea144207ac0f50a213b663b388050ef53b5e2ab8023026e155c01186e101ba0b3a76ac01b035a09c2769c6a30d753b463b48771900e1dc2762c16b02123b4408e853b0a7a3b12768c009001604f42a281b69d9f17dc0db412182120482766c76f0e893b2e1b780430b020e52764c36f008616041cb4ec7821215d408d476f900a1dba762c13d002606da213c4cb059d1086213850708413b0e1b783990046147c1fc84229d8300540664ebf811e1fa43a5c7bf0e953af62778ebb8a3a12ca75cc7490f471fec3d14eb78d4609c275ac07d03a2023a08cc10902313ace08480430b020472758c7e70ec31fec3b04eaf8c02021c0dc4ead8e8a023a3e9c73d0fa614e2755c0831d5317f40db4ea78c1a18b63b788050fc518a6314853d0c593a96082804b043a04b2751cdf71d4338541ac8e209d3b3a747284e9f8092162c0964e9d9caa198472b499b85ca266a74dc0870a213a662628e97810a144274ac0830bee06ea2f3c3670ffe20043ca45e58bce14ec2f24ca5820604040828ca4878f0f5c1e384d89d2717f432b4a47948e1362748c72d0cb13a3e2ff81b69bf33a3c33986711bf13a3e6c6866d1b1d3a36743865287df1c5c38a855687d30fbc26383e89d170dbc256857d07313a26084858102413a1e2fd85f90a213a161fd85110bf21142741c7c30b7b20243db45bb8b7a14bc2dd4e8187fa11423d9c4d90e5214423a1c7430f6539fe1d183f508fa112a73ec3a3089d39ee38987329cf31c4c35482708cb717f40dd46598cb6151432c4e77836e17fc73ac6010a2139ce2f5860a9ce3035407f4e6f8ae21772736c2e706560d8a735c25f054d0a7612f832b053939a62768e6785c21ba2732c52109ba1454295494585ca0b5c4a24e638a4211ec273852c9cc3145c29084710a4f139c2934e5f807e048272ec10504420c040d34e5b817a09ba72cc1010225) (ReplayFast.packedGroup 6 0x1ff2869c377094143463748f5b9eb614a2867c6a70e61433627687bd1f2e1bac26080e6a1971a9c72d50c98d46396a747c3211d1e0c7a863c00b036d431613e8de4a18706bc2ab50c18eb2039a85fc3a309020fb285ec47b1ff942ee1c380cb1ea942e63a0860c9017202c3e050b789e617541f250b58c661c92859c23f0c6619da858c083004542be21f848a9dfb17dc77e50ad8e1a0d2c39050ab818e42a616b80e6a14f11fc22650a586e61442851c7cd21431d4c058509f8a2a14a284ec64d0891426e2c78f92a133135c07f503d869640f284bcf930e5d42563008087036d424e36386e8a12317242e98556a11f17c42ab508d9eb639a2845c713064142262ed8702a10f147c28850858a3e107a0adc15b1b253a9e0318ea6a1071e9c3b250819b4a127463d507f8bae1bf283ec6510c9e155a83dc579072941e61418bcaa0ef013404c507586ea10923c6c7d30f1939be2b88e6f20e7151c35d50718afa0e42837c3f9084941b67c4852aa0d71a8435d506987461122833cf891ff941961ce8f44a01f145426e846906ee402a251d00f0945418e1cb8579084541863698702a0bf1b4c397505d84ca1aaa2e8c5d10aad416e1fa8450a0b316041cc5057874612223fec7fd094541563548e5aa06740cc40850238902408a829c0db0dbe0d54165502986ea030c25843c389d61ab425a8375078640a41df5051897e03a2827c50f0849413609986e10b41412e36b8702a09300f403650478dbe0d5439b5045812203fa821c04d00d941061a9903f8e261cc23dbc0c70f6d3cce27380c71e6540f63198722a0770bac073903989821ba281bc4d30e0540d601e84208eab1d5407144ff89fe1c7a819c7b1086140c6363871ea05f0c74288502d8a8e1ae2815c0831d5140a625f86e701d1409e25f83bea04b1b1c39044459d0e11141ff4fd385c23f4a811c3a30895408606882d701d1407e1fc841ea03b034417080e8a0370e74217473b8b6a1cec3ed5019807a0e4a80bc5770c4940561fb8510900b03744024e839d06127a809cf730a554046250900f8b7a1f0c2954f338a2a3cca806c4331f561c8a805c4a10b7a1f0c29447438e861fda804c0d50045401e2738520a00b15f41ca46c387ea112235ec6c30a7e1af2801c3f3085d40062b08e589e6714a43e185bd1e65030606a80c09fcb166c0a04fbb9d0e195a376c73f0eb50ef63de83bd0dda0dd435684b49ec73d8c0744e8980863a227b1cf971ec51bb62d586ec9ec71f142904f5d8f8214821dec7ab0f7a16ac1de84bd0dd53d161f9842c9e671acc2514f2d80820e52775c633069a1c92771c4110a21001e00387489dab1b5c3804ec387460f92753c2df1fe13a7e01c803d096139de06e880d80a61362403c38b1f15201606b80229003010476147ff8d6a3d723fdc5651dc51fd60868e768fdf1b3c7dd47ed8a2a3d8a3f2c1d11d4d0a7616a829c8fc30a647f241138ada044a3eac10d1dd51f460868f448f9f040c79947cb8aca3cb200ec01d1da914b60ab8e9e834f04140d34129820604a2290c5210a5904b6081812c8257040c09541a9820a06a20d2c105034906ae08281aa86f30dac1bc437b86d60dea1bec36b06f910be291842e8947123c251449f891e127a390c5250e411c8e29287228e3f149438f44338a4610ca216c523085910c629184308f5b1f2c3d640078ff6001a39dc8070e751ce640387388f43201c3d0475f900e1d7a3dfc8070fc91d463fa87508987200426147bd90021ffa281c80d0a051e2640687888ef320343bc478f8f1e1fba3ddc78f0fc11e9e3c787a687431efc1d04539900a14e23d4c8050fd914e63e785388eb71f5429c473b8fa214e2281c7bd0a05130e3dd84c287431ea41d040ed8eb603b2003c73b000d3ffe2c5812f820604ba7fec4e70a5314842944ffb8d4602fc157826e895f13bc28d84ae8e4b14943924e698d9239a27c3c10f1f0d3d562488f549df300d477c4f3b820a3cea797c10d1e5d3bb60858eec9d2b043474a4eb7821e3ada7fcc59b1d253a3e0868e8e9cf3043c73c465b821a196a1c8c36f07210e5e1b783968d57125435540c1892e030208ec109023904fe085813e8283042c0a041b3821a06ca09ec10b027904ee085813a8273042c09c44b5892212d2258c49109610ffe1b983fe87270dbc1c9439586de0e521d7c371075d06ee08681ba836b04340da41b9821a06e20dbc10d036d09c6087827084e7043c139426f821e09ba135c10f04d509b6087826c9cb7043c72d4ff7869e3eda79cc10b1e713abe0868eae9d8b079c7624ff5874a13627f9c0391d8201c27f8c0d10a4f139c29080e91f32149a7f7c3f508453fb62ea86fa9fd7018c0714fcf818e3f3a7f4c5910bc53f9e1d184d89fcb0a4c14d8cd69fc70d3c06d82ca9fc312745404fdf8aea1782295c5210a553f3622e8fcc9fbb0f340394fdb9f2e03a27eccf5906cd1eae40087aa9faf3e6407147578eae20043ca83629f6714943868fb290172034292880b0e413f56386852506921b3c3904fd38d921baa798c3551e61128624784a09fa33f1c1b44fcf8d661eda7e6c39d07811d3e3d7874e9f971b4c37f473f800e1efc39f4ea9821a3aa2767c06301d105a60b48afe8f3b02cc3a9c79d0ea51ebe40687ae81d7043476740e381d612ec0714fbb869a3eea7c8c6fb1f22)) (q (ReplayFast.packedGroup 6 0x916125824510fd3f261b38fc9054d3f3e198824306d1146628c8fcea43f03240658022a43b0cfc7ec9118a437170c2e78f92a43333248778d4aa42f1acc4d85215837214f4090521386e2124c26c50f98036125c87c52118c0e19d2907c18507a60112906cded1c0210345eb520b978612745b44d459a8a07740e18d669a8b368c0e88d44a4130ff40445207899e125413882cca31335bc6ec83031c293eae3928fab21f5441629e91048ffb1b7c36c826e8a4b13b406387fc89fb14947b887b909fa4092869c51921a537e60f191889bdf37e46f744458a0e1112313c5f70c4d45fe0e1917e93a745dc4e9517988c645e2775c6cf1dd546362fb918ca3270a4c8c950ef837e43ba508c4ed14213f4e2768fd2861315f4184516f87fa45ba8a0c03b2281481604181b2a03f147c80f41138202044a901c1eb0fa11f2e01887ca8e6f1a9c2a685470cae1aa439b500b89ba145480551198e1a0cfc812444d889e11341d59118a4031b7436c8f931efe1cca786c4911e1947fe248851d23fb1444222c085088938f61b785530a82147471e51fb9ada36a40e08e10a3f3139c2708864a3ef209c430860710e547d6359886ca3e713c48954e3d8d763e2a71dce3b1b4e199471e51f182fe0472293c0630a4d47be088914b03c2455a5e9d16903f92e7e5d98bd3038a2e7a85bc36f06e242da8f6c4f123d7147425851e989e212c28f3c0db059d189e0f586269d8745d431185f30e5d14062408ec2861312b41cb43078612140418345d18b8e17428f2c9a108da265a417c82f1062155a8edc1b3036a002c8ed51e391d618ec46f51e1821e043419251df8c06155a296c1030a5947761b38f590e49476e29e811ca3b33f0c73251d78b2a04ea8eacf270251474e2ba81870076047209fc17b027d47463d487d884bb1a2412e47e58aca1f9209fc59500a204fa8e7c07d239b17ac0d451cb921a271431d89ac924318c449051c98c76282a8e3c057027147162f4860ca387014409e51c180a204e28dfc051237b165409e51bb8092468a8dcc53d037546de0ba91b580a246ce2cd813ca363012409751af8eba1d9c09551ad8bde06a28d5c6692353161c2db51a7809608a48d151a58e7a04b28d1c58d0259468630c8556a33f3a947688f3aa33b020c32d509f89ba427a8cdc5b723331eec3b651978cbe19628cac59b1dd9464e145828f19c946462798070a31f00a472c518d8af607bc315518b8bee07ac79751898ace46148c3ceb10c19442e2c38561221646160178e58a3070f5476551818a5e14cc306517f80fa081c0d4517d8c761c8a8bdc63508c610c24e9c9d3139611744f3517788de45da8bcc45908be27228bbc46308ea271a4e9c45708d2274a8bac5f10c4545ce64b8cf7051e37da8b8c64b075211228b7c095011145b61ed8573007a0e5a81ec56f0aee1bea408c4e30a411ec6386903c896f147c07b442d9022204c3d88f89085a12dc294516b976a330c0f18d96a2d308140da5167807a15cc1ed83949bdf37c46c5866f1bdd45962fb857b03de189a8b1c7f30f8d45861d885dca2bf457c6cc8ccd03be2f128afd15f19ce07545ef515f83a607645c5515d8c9a121c34c4d1d87620de2580cd1d02c6052c5804d1d9a3a0524592515ba2b632f45d781df1abd456e8ac81cd038e2e2a8acd14d19cd452e8ac914b1742072c5be514b83a2452a8accbdb19c607246ae5157a2ae07340ef8cb8a2af2eac0e38b84a2ab07447085153806600dc0178b6aa2a30c0c6b0514f8ea61f328a6cbdf0392357a8a5c1e3196945266c48d9304f609e413b8dbf18f643a466651478212043465e5145850a328a7adcccd1716077467d46eb9eb61baa8a1c5fd036945060bf8118a27f15ec72f4b7ba27e2dec0df8bb0a27f07240e18cbe99672e7469e81d5196544f62bd811aa27713942955139886213dc29451378e661cd436e8f92a26b145c294501d8a2e11bc2944589812e025401143a189ce11dc03285211f3240721b6c36d0b120e843ef85b6a2671a6421f8690a26300fc25a512f807e010c258512d8a7a195a895c51d1f1544a627680e6a24f1a8c892c5770d75433e13686a9219d448e35d857d096144862848322a23f16740a0511d89163d4c244511b9ce203fc26a80d9089644661fe8022a22f113c88ac4d501fd3d4e2778f52a22717d41ff5111836e17f42fb8694a0ab0c8c82a831ea21f3ec439a50e188ee4382886cdaf014e2fba885c5b722131eec3b251078e1a202a882c54d0d7d440e0328b428f9314ac3e287bd1f2e1f22251c515094544068418378a1ff10fc24450fd88ae43ee1f98430a01303648044a0180ca038a494ca010c6a24a287cc3ff0a2143de3888736a1eb2f0c0e48d4ca1e71d843a44e9583f63a5410250eda1da43d48798d4103be2e6a87ac1bf03aa074c5d050f3838e07245da50eda1da330c5bc81cd196143b68768b7703b232d2878c1bf03ae074c6ae50ef838e072c6cb50ed838607045be50eb837e07545d64ec180123b02874c03f21cf15fc09050e58016006c06650e380820e62870c0650a4d437e27c852aa1bb0f741e584d8a1b7164c2c884d89423139c50850c588fa107a7ced0c521b63e746e650db85020a1467350c599fe431470e480b901614a2735c0d11cd543667cd8e60a1af034407350d5817a03323fec6b30a32) (ReplayFast.packedGroup 6 0xc4c0f681b90a9a09c2756c40d1d594d4e013855b081a419e1dc83789dd70c6432d4c8783de4912640d0671dd5314e6408c87052e314a93ac2e506c5434e2fb8f2ea0bb03440738362900f1adc2788806893f137424f4f178db641722fac4130be9137e26f90d28c03180493a4f15857a0c6478a8f1703753efe7e08fbe8f93139c3e44ead80623ab23fdc1050ff5109e2138702a6a3091c058452785d2149a9a7c3a908a14d3634b84170d21180e1fb8602a6971a8c360489580c6225281bc4c7206d128e26e828b051a128a9a4c17704b5204623b8810a68f0cd425b534585ca0b5c4a34f9b9f3614829a1cf53075d4d062bf86c09ed30b547b44b7d83ba2df285ecf8921794cfe05e9264a67b01944565333895a4cca99dc0c714354ce618782cea66f15dc36052fd81362f7a45ac065116949b61b9836f08494906132926c9f4f3e9c0744c1f96b6029c60f5239892e12541375139a47238527e5c713214a108c20f85791f4926663698fcb0df6175c17947ef8c76119489c42df85be1fba23ac3f52481117623a845d133111d623a92fca527018c94953358baa0fa2833d06710254cce80b8424a5270b7c07446478e2e191c1fa847f25261b0a998c47b265f3ddc290532d9bda0ee46fd532b81362cea994c4cb05a14c9e14382a6a64b0bbc1de532387f20222990c61f084610841fb927504060804129876aa14b124c852531f839a353a98ec2e71ed54c6e2328994a633166432b5317884a10841fa848aa62b32f467d81d117154c4e197896ea62315f421252ed88f61482915c6b32455127e28a849ea14f0fd4853438d871a12c2866cde91c02073c6ac4f6388ee01947b144af9ea61fac25743bd89ca16ac97684750f8a43341de530f8c5e19d2986c4d300bd4c2e2db837926131e843ed5211848e4842983c3f508fa41a2982c3f50ca23e92981c06501614c068b88fa4a5e3143c21184830a1e4bc407b4fa58aae0fbc7d252ff8f5e42763e08ffc9a5f0fd423f909c88bb11d422e4b41968233c40a48d2ea5fb118c4ca52fb8c76242a97cc3a909b1491e28b9246a403480439852f78a2a031c359903a88bb11744d5490188d2240297ac57907314bce08c876b019612d2978c4250613010418452ef8262017a976c4750a4112ce258900509654bae8368798a5d300fc08c52a189ca4a82973cf771cc94a863c887991ee23e2495052e588821442971c10f02160b4233bd1630ced4b86087810d063d4b7e01f9220a5bb15e42bb8f8aa5b7151431252d98aa2189269fc605173e07440ee8d3e9e6f016479b52d787e2108a96ac23b11994a8e4b992a312ed4a8686f9024a0c7418c20f424584764a82120c245118e090447352d388ee02ca866c0c321994b467e28368a0cb115483252cf8ed61082966c32b130d4a4e2668510a1770dfc7a9901f21750d8611e8360a17742ec949921ea5931af4287850920d60e2c96452cb8c3e108a964c5770839434627290d0a07312ec81c443b88761362801c45720054ab61f992aca58f24ac326891e91cb090c47252c5978a2c7404d8c26a5871b847fa52c1849e24aa95fc6db09b14af611d824911114aee19a80f6a57315e41c84f1d9e3a0faa95bcdd1191e0a0c67447438d66284a374c2e70e85179e2f386e8a56b0c8c959c60107fd4ac61278368a55f0b9c37452ad88b610ba955c2af09b13c761b88f1c8a4b11cc11f8524a55302345fb52a781de200a952c0c310054a8e1bb8980a543093c499529f8f2a0d9a94ec06512014a6e74d87f491871b2416e86e88497230c495824b1111230e11a823d118539a628480f681cf1b2427687910f2a1e143de8f97054e39a414380e6a18349d42884783a1821e0a94cc5430aaa1aea94bc0150262037475b82d0a52b18742bf81fea0e714ec8395293900a49ca948c50b08a14a3e3598a16a51b05041d4859b08a14a2e2cd8198a4cf14ec933528984fe3772943c1eb0c5141660219058a50b19f43975283807e3bc2940c519142549fe29e853f0e3149f605e82708dc71a7c35d853b0dc549ee09c813b00b6167293cc3d51d3e0e5293bc607048e02345df4df38cca37ca93ac087037549ce1d38f0ca4e317dc0dc526f821204340fd4cdd84fa3372936c10f04c63b5a935c4c909960b326fec713064537c66c78dfd0cd637c22fac5790bea188a934c5f70c45499e2a28622a4cb00fc06642cb8992132c16552638d421c62930c53d0a9a1aea92fd2492249497635087190a7a41aa92dc04d00d549660fa8628a4af379c14a8cdca4ab151c09e5253832648940cd52518dbe1cd2927cd931c0619a46fd524d8d4648a2925c5770af212d2924c53f0a9a188a923c3f308ae18ec2168724a48b15ec0905243835a0c8a910c57f1de1202628e8809244149061d58450a47f1474288523d87463c3291dc51d2247448c4014e678d9213947335239852a33da91bc65d0d2d48d630b8556a4671324213515da2ba1a42918c0d121b140ee272852b0f8a1ef47cb903aa0af0fac82b83e8a45f0244228522d8af2438a915c6c91ccd1e763e684710f393a0e23483771d0614a2914c57f0d75489e8ba90f70c4522c603288b08a330bac28c522580a20502910cecb09693ece23891348e870cac7d945258c6a48843a186748a3314942608518a44708f43638633068a4772910c63521f5))) (q (q (ReplayFast.packedGroup 6 0x507e1aa9250a83b44bc8734e759cea0c9a979c3f70849348e0bd91be99b31b542df8702995732ac6c58d23028a3362655d2f3198a053465552f3828e056468842df81a20b7a833c4f12095349601590668e9f13c4381443380ca0e74049846101621d3c2194d0b9a4a0574685509b8da64e4484d8730a52700e406650e180820e4a3aac0c70ea9372606892929afb11c47534d519dd24bca68cc35511d5266646a82f111a20344412882705a60d4c46983370656097c6a889990d5a3464a0e88e09aa3034427984f111b2238428a90e09a330bc435b86b51efe09b482f8dc9036a354410f820d1a3205cc6be44df818e137aa0ec5150f6d506e187826ca833157c1da866706f24c242d954178be219fc80b54158b0e16dc3ec8767043e14b2a09c7a90c7d466e0ab919aa8230054138519b8b160ee401585651bce14b4303919a9e3306f408c4035806a3c62a07c1bd1d115036024858b02ae04baa05c1bd00760462a04c1bd2281501e1ea806c9f4705dc7d15405862a0cdaa01c58b233150060c482faa3e300ec8f853ff807a41ea9fec54d0aee1b0428e8edaa7f7134c37d53f98df61b5c368826e84bb062c12e53f78a9a1b029fac57f037a13c4090851d225d4fce930862aa7e305f437e53efa61216ea9f6c54d0c554fae72f90e70d824d7c252912ea7d30ec403653e7862a4f96354827081cf0344073508989e61b5c1789088a107420c08947b585de487226fc7b509bd44c60219130a7c7402426c500d8c7640329f0c70d0e453e463698f90a7bf08ec1b250b5a5420d9a846c6c721694196846913a8f6b1ed43d79064a7bb1b4c81f53db85de37a29eccfc501c54f5e3699040a7ab092405843c388c2406a06fc3c30186038c07286e701bd4f4e3178722a7a302bc7fe53cf8122027407f833906c9491e1a29246a79b3d8c7c09045819e4112969c06525a54b9e973939d86564e722fdc5fb07fd4a7e7cb929ea79714ec2c786c10df54f262798fe6885b145c22b842ca78f13cc1f653c5887e1962890c57f25060c7c89086a30ed64d7a9e1c10f02160b1a833c55f20cd4e06389835306453a962c685ef043e4e023e7c7670ede3a9429987ce96834f0c655815716814f0e08881631681466609691990b69358e5a68e4f077238da392c6c70e492c2e6b183b916151bae36386ea99d70ee467553c18ade188a9dfd3990d1d4ef670d8d5f043e34a27ebcfd70a554eee1fc8098a77317ac03e808f1d9a06a29dbc49504e14ed611f890ca3eb47d443c53b3810a026275cceb9011d4ec60e88cb0a5b714ec96d5319a42e2702947d28f1451495e3598926a1df136474393189e8f0c6c94d4ce39e9a06d48a1872e998717842ef86d71e8d32d665a90f121de350265accc319c6071465a4dc19bd2339c0a38d2898a71a0c9cc47e198a61f8492b4ccf852e333a66bc28119a5334666b827b0522334266bccd7050a37029d7c1811d8d33964858ce4a75b1a049cc4f27805246c47938e58a7570c5c94d538b82fa4e2a9d4c1f322814e9e01c818924b53a2e745927aa74b0c4c13853a38ace078c8c253a1842618fa819c63b012640cc38f4f458f5e3dc47a284bd0e3d45f6552927b1a5510b631d83f3085a45f29cfd2eb06c941b625c906ca4eb139c29587cd0f3649d29cec33f06c5405680a8556a737017409e53999ebe1c3c82f501389ca404c88c531d8d8e4c72997c2e509ce4cbc1b15397817603329cac61b0aad12ce74f84b2a72715bc37e4f019e021f3a9c8c6d30e694e3e2ca8eeca3bf124c24a850b0a1a477a99ec06326794e362b983969d170ae4745538b83e6046a0d5c07d0bd606aa9c4c0091de109760fb825ca2af004c005806aa297452c8ab81e5039e2dda9c3c66523894e1633191c4a7071db43bb9381825a00140d450d785b6435a9bfc64d1f62425a7d4c4eb1f514df63e08f710f611d563aa84dea6f70aac1355379a6f20a3c1418dc6a6f3322413b8c7ea6ef4dbc9bad05709194dce9b9937518b609fc66a5375852a09f463f537399ce32341418dcca6e32ce41dc8e0ca6df13cc24646ef8ae21bbc35d536d87f61142485c249049a242a9b5c015003602629b4c6690cde394a8a7c40d1bf11bae27286ea815f453c05741a5834a3b4409553679de6080408c5365a6ca36d43338daea6cb19ac3348e3ea6c71a8c13652cb8a3e0fd423f92caa2d7156c2c583bb0cda16da6f3c55f0a5a0de43d087689b9706240354dc5810606ea672c88b049e220a5bed16b16f933768fe9098897712ec25f83c081bf13ac25f80df078106e62ff81b899a733746698dcb0512371266eccdd19ca09dc6f34cdd84ea33729b0d3611ee644629b0c4e50a4110c63d78f7108614abe27692aea6bf1b048f486baa42b07b4189935504e2006c90a535d8076047a8a9c15d2309336e02582110259315e8a98c5716ca00d45bf4c57805a00c462b4cc19982336c0a88ca8a2d74d748b581d303aa2f6a8b5d35d177e077c8b5535d83c2078c0eb8bb496fb4d745be8b7903ca45aa5bec1db16f94d766648b8503b2338a0dac5ff036949fe350927f0d814d6e6518e05051e33fa981c491092a1b0285ac34521693e0623b930289ff0d047c04431886610c425e84fea6b33d3436f81bb0bfe1cba8eec63b068a08ec8ee535786d61da43d0873901160de29aac00d0016) (ReplayFast.packedGroup 6 0x13f636384fca03b11cc9084525812614927d4c4d1240d1fee2f587fa86fb00dc1be4eef8282016c7774f858a76151c36a85c70e9f1d3c3604f178e2a3c5a689cc6503922da2685c51f0a3a0e62663c56d2202044a001c0050006475472c4cc18ace3962105c20b01024732656c283050e33fa1c6c51b071932a68408dbe994f198c7014825994e2094660814d02aa331a653cca71a1605640b08d12994f32a46538167195920960a2814b10493b66597814919bd21f629e93f690c7451462d485d993e0a0c6f0485b8ace463a41dcb8f178208a45aa482b84a23b64095480b87620eba3dcc561038e058c72e8f2b231d144e28d9332891f38fc72186611c890a7614e887087431b2406887b8853b0a74289851d214a1c1c24786e51c7a13bc2658f8509ca218c00f801908ca02642908ff701fe1f0419c8f71204a216c1d0883a8a27123c27288630a9e154c2a485410a264294383882b0d8e21344368515105e0d14232880a90573e1443e45139f0a21f428f884d091e1b1c431882b091e144c00f80190b62139429587c50f7a48ac41c482b90ba491c4154f859f0a135c8204f8586a6007c00c90ba891f123c438487589ce13fc7bb901c90af10c484e483f8da63e3a40dc67d17de02746d7448f909a21e4247883f053a218c2a785530a92150443e8861103620e485f882e909f157c39d483fa7ae0a72419c4f307d51c7e11d852386823e12247c86308ca21e414e836f09ce1c7c28f8857214a1c1c24784f11186428406185210f82148c7b8885b10663db442045238f8a3e5c7cf80d11071123e14e8019003e21642d88863073a0a74291881110ae139c41c87c51f2e1f040688fa9107e0b6c2478842907f034416d87b90d9e213a38fc879053a13cc84390a109ce218c232851f10ae429438385210f823dc438f895f10ea3db4422471f907221f431886cf0e3d0a7614e883ea10f120c85b48c38a3647a242bc71306e6124c843482180c64f5240dc01f003216c604c8ff68b5b16b42d585b1104116b642b85ad1035074e6ad8d4703a632da3c1c24f06cd0a76431884d053a230c438846526c21e0c43e48c390e20a7442688631072119419d82dd0d92139429087c10f8a1e143de8f971186034499390d6853b0a7443c517f99f62fdc0e48d76a297357c6cc81c51c31451e1aa8fb6853b0a744264e8389ba3a0a89dc06510b144be8f7914a999f334c8978ccf19a144be669828d19a103d61b9849301e910b619f912e853b218c14e82fd0a9e154c89d870d067e1c64852851f10e221842168830a2770a7443e512f8e1a18c4391512981362ce214ec29d0f0620e282ec36f06e6147c20e478386aa007c00c80db21750a7619d82db053a21c41958f7a853b21b436984f12426033c82e912901860dbc8f986ad268a21c441c829d09ce1e0a894c36f23d542ee04c80fea153061c9ae50a18dae417606d92129f9b143426c4eb189c63f324d7c5e90ace182c758918e815f02bc294464392620cf44c44641935e18d448745338c8214cc3214fd5a25e047a7e2c1f31dd13e6630e92349efb3b6c7c640358aba0ee401a4eab8afe4d2a74fc1e723e139de0c192209cdb17ac8bf4d8d813a30d268cc0c314f70344854499983ea4eba442c06300ca2212475c0d105c244a47cc913a91d31c348128f732275239e081858d0fad238e084810f19aa04246738303228d23860ac8d1689ff0b6c27f48df847a3af23c3cfd5101e1e1c1a486cf1ef9234e06888d291bb03f461341a58b16069246cc3671f8a3ea2469c06509d60b6c468d29f01d1209e73b8e9f00d51d560328754904b051c6c647ef86ee3692164c6d70bae0bc4381424185de488a116c06d0329039e47182c9045a23544cc824111ce039c468887f05da1fbc27380db08f60d5429080ff0f9a018c04890a0845b235427380e711a22334164899911ce08f423d85210f9a1e6c11688d31d560b943f7422d89ce2354164899911ce11ec29087cd0ea61f047b8877901ce234406d88cd047a0bc436b833d0f62346407f82cf04b202440918f8114f608b446c863509e63f9c46f42c991aa23a417788cd01ce234416488d3047620947a688ea904b0d1485a42c991d2233446a833d05de139c07388d1104e209411d8367243a1e5c3cc88eb1a321d447c486df279a39942908e6111b2238422990bb11b9039e47188d505ae0b2447586cf0686477423d88e713320b24475834305ae23a407392d506cd0b2616b92e723c648f447482c901ce41744708e6d0652124428e88d327021c4c94d52e78d9223a491ec99911ce0b5c46684ff0f323e247314f7d81a2097c7be51e38682233285fc6cf248d266647182e5217e1b4c8f19041119a234c19b832b1c0e37a41aa899905e5478e19c903f11a60cf446650bfa17e23328eec0d109ce148499787c10f8a1e147cb82a704fe435a85fc8eb05ca1fbc46883430d9e034447184e704763d8c8ee836711b2237c3ca84f30baa42fc7cb806120411fbe46688eb068a1b5c47184e701b6478c4698ff7012208ec1b387910f2e1e643d787511f121fbc7c08e6511be236491e88e0a3c723ac1a284e725ce0cac386939d11c23dac3c884c11ee21c8c8f1923d1ec62362a12c4f110053aae46a88251d560ca4a11c2e506d150861a288cc9d7b3af4391475585ca1d527cfc4eb1f3d)) (q (ReplayFast.packedGroup 6 0x38546fb8289051633dc96f8c969eef13e49754783a5da3ddc3c14cdd8e260d4c8208cdd1cf5513e1278fc29fb33db416d8fd89fb70924176806306ca3dac3ca84c109723f6a9d9d0b723a924864908a0f0c6a24da490c6331241110e02c84cd0a22110c9d95083a1060df2878c26f24721aa42884fd79672339c0b18e169b0f2f7c70c81d11abd223e17282d7111d33262738fd699670bac4a241d383a632cc0e38cc8996743c46704a699966371c66a82911bc9299614d8d8694ab2954532828714d132cea278cdf050a38125bdcb7b196551fe5fa828717994c7e0e181d11b0a0a1c6dc4bdb898e13242d048e182ca366498f8bc482cb2f6c6af81d9175d056e0ad8d2b0412341a0adc207041e35820a6c14d02b604fc0b28d93028a349a0b2c14711c1053666f8ccd02ca053457f813f195d48660ad8cdf199a059457f415b82b62cbc0ac8b1c82b7057c0ad50f183a607046624cc99ab606fc6ca4cb586e20dcc224829c996332d48788cb10382076c65c4cb19992073c65850f1996a43c40f092188d7f151c2df86bea8fb17f432e53fb898e4feaa3dd0c7023951e637a85e2a8ef002c9104d3f8d2a163c34c4bdb838607045ef4ba19a7e2e84a3b81c317b551de5d08d5d03b22eaa5d0c1db03ba07145d04cbb8aea15ec89946ab8aaa1b6c01182670d552e165c28cba8a531394294547587ea45c2a38c1dd1a79353663281dd16cd2eb66a68bad03ba35d2a29c29317ad483e90781c303a231da907cb69038a2dc25cfcb9f241d5076a0e8f8aa83706fc0ea8baea76351c46664f358be219ec79a4cbba8a632ec0f193b099772de40e58b9a97132e240e18cba9e5701f479593a2a6f34de4a0d8c5aa8e71b5c16754719a9e07245e2546f9b76078c5e2546d971633340e18cbc94f3077453c535ba6b651aea3582910526316aa35cc890536337aa34c25f1ba145268a48d5903862f5aa33c1711d8d51968868b42a8c7070c5b95461845e02b40508c1ea8bf08bc7ad81d703aa2fda816c53b2059428e23d90a31cc5517623d8678a8b701348ab80989e5302547404eff8a8e3bfa0d2c31f1e520c8a001c21b00060692a2cc6d30e61515e287872b08a1515628d84f11f154036049900ca8a72e146648d4b03922efa7e4c23b06823f22a28cbcf19aa07246aa544f84ee09ec67f489185da2242467c2ef05b6233a66ec4cf19b951368fe80fe9fdb13cc3698feca8971a8c85d5449899e3a1c7ca505189d61eac7cb9051077d422e1a9908aa88f013421f9442a38b19848e254458aca00c41bc544381060262448c891111e0b84452489185b60bbc44854418ac2058c72c543f8bde087c0d4543d80fa05240e491daa8774c0c37d543989e20e5aa1bc51b1f5d50d627884d8a867146c7f75431856a1362a17c57503021782a16c57b03f2397a508c4e1142150ae67482771ba150a63f0927d199d509e70394271b99443e3368e009eff1c3c3888f7f221d509e1828d5ea837337c13c8cd4a76f4b7c9db53f782660b3a9eac4f123321adc37d4f6784be3d9a9e6ceed05a146662b985711f1527fe4ff864d142d3bbe2ce8eee8423012c2c582112331447e02b911ea76f1dac2bf935ea73b00fc08f535d84922232999c34111fd4c9e24b93b6a0db1c3419f83631ed641b43cc530594ea29ac0a48a36a0330f5480c52e794be2acc24e8aa6a58319942f4840d0c19336e0a88cdaa56707b418891429e573cac8e651758cfa45d229bc53703514a7e2f791ad0cd2161c3bb878f0c7946b610691aca48f12542489340a47f061408f4cdb8b16336a91ec03d25e948d62b0814b0b1616da918c3b100e5423e2c7908ea45701446e54de78772379a847c495092615bc84752238cfe48762f88656a37f05d48df5213892a125c1878270a0c7142c248850520c60e4a908c4c50a21365e28d842297b707045ed4d41837a071472f8b669a7f34fc6a08b9b039e2ed26a0c1e503a2350269fcbbf1a9607346cb4b9f9a7e2e7c0e18d56a41f34fc6c74b85970a07540ee81c319712e165bb8b85037e2eaa5bbc1c503ae2dda3a3c7d90fb61d9c3a38fff0002023a905c5772605481e29d853d0ca9272e23b847b139547be248923ea32734ec7288157169d3d6615a82b71f99335e239847b1391334e079851099a3134c3968448880b10145f38e2d081238d2221c4cd08861442645cdf71c2a0a347234405880a390c2038bf6880b10142068bee98b335646f68e010ff62f5a391c3671eb21c8a62ac51f08451f863f08c59232631541488c8a999f333c6688cd2999f335c6674f3d8caa3d3c79e51e98a0a03da62cc7e123260a241468c58a3c716347934ed1881a331a0d3c1291da2069a8edc5ef043e476a8eec5ef043e01f48edd1bb1da206a28eac31b0a21454e11d92c0a28b482c5dc48d985ca2362416c377167d20a64168845047e20a2416c24f047620b2880c3b906f5436634290fe9bcf00ac6f34f6389d63d8a663c037198d43060f691da9afb145c6be4ce38dbe338a85fc1d522a53a0e28b8e829f53125c7d447fb83a21fea1bec56d06f9082e0e2820a9dfb07bc77e50bb8556506a377c69f0ddd111628584449cef00ec73b50b7810e4aca403c51b100d3efe14e8fbea14b193c98247c985d61f2276bd3c31dad42762fe90c0a10f139c86c508189ce48c2812c18f241d) (q (ReplayFast.packedGroup 6 0x11ac4f24225a9da08941fd89b513da237c8a98d9904b609640de89831c2a11b449589d893070fec4da822511be454c6cc8259037a096c24683b11257422416e93db1439237e4c18a210e1a26d47b4895e87f7237c70a898513120e8c4ae822522a6190c6cc8e0704b642241b280fd0f2230d473e844b1ee20fec300892b0caa357c2cd94fa930b26144e44989844a111a4c2c46b19ad257623989a0927752dc4c4833b12b9237e24682251542111c06d88df0dae4dbc7f348df888e12341d189b922a6190c1b28e070f223dc449588df211a0bbc6f482b71e1a285428c89f891bf237c4c2492b926223ec88c892c888f0d5c70386432a1a24ec4844225844a26d44f689831256454c19e8d991c0e096c12c8355037a257c16a8de905ba0ec423694ee85bb050c0c5818902fa05cc70b8b3919ce34a42b0918f221248d2112caa105ba1b4c1128e15136e036c1aa941f01fe111c26c847309e627224dbcaa1136e268448c89c9295e13cc70380fb1fcd26de2398e14844b0b743698aa1091a4dbc7f380db01f603e411242dd85ba38544db83551c0e11cc4d08975067a24624dbc4731342543c4f742dd85ba036ca0f835529090b7624682dd1c0e089404b90ff0e6a1ccc36e8711028237149de8909024e23c2112ce0701fe426461a8e7109ae0364328873102821c3c6948273044a53846e642dd874603f407d8c352a2226dc8a982dd1c363ca49b682230376357a16ec33907462a843968fe71e1a136c1e88a2312b6284c3ab82dd093a38324dbc943136e0b84a7e5511921224b4a87c2ef29f94fb6a87863327d9543e5048635126153b62448e1529da27b422d8a02a9db122470a847329d954364c4895d068e24c2a85c08d17bd54266cc9507813a2f7aa82c073113a2ce2448c89105f237a2a81c2fb1bd154061598d2893bb28541bb89dca9ff019445754fd85ee37a2a7dc21d1a5153e661a94f7813e2f7aa7ac1c917bd53ce8db8d28a9e3180428849fd8c5227f470c54ef891a3852a76c48913ca119c70a49c9891a272423c8e14a9d74bf459c4efb8c023bea6e0cde919ce37040af91b7167153a687f8e1a93fb287c4fe89f09d9b3b348d64f438a7e3d0aa73c5ff0e31409e03284eb0f563e5c81354e5837a0962a71d2dd2975538615288f0a7db18c448f50758a7e4fb2303c60713490fc61f89074913b0194031889c935726ac97dc6330c6224124d5d2fb1355537e1a588eca93b0fbca4e493b86960d3449d5027a04e3e7a7f1c6db04ca3f8a7d5c63b08b6024c7d5501b8126406aa6ed0a9167152be093833d127523f647e895ea7ef1b849fb488b9b120a0c666412786760d0447d40d3824e034a154c40d1c31034e06982a88bcf08ec44542dd8d920b742f34235846a242aa4ed0c306454bc630f92f0a74316349d04f2782923c9a226ccb508991afe29d86bea38b156c8e24f2b83963caa5bbc1dd16ed44062af9100a2d7055c8b554458e265272a20c029288142fe20694448c93158485f44e98c921914326829d0aad037e27480dea6af009c9ab4f21a4163c8240dc67f103550560ab9414a77f32d49df52f18a124bc29d5c33527550e8627683a08c8752bc32153eb8afe4faa9f9c57727e52d060308b40a96352c449b833d1321536e7cc8202a9b3027457252b185ca4ac2a6bcd9d013a30daa6ac2e501c54be637092f8a9a710f426c501b87e6406a9bec37106e64df2a68cfaf1f75237e50e88df1449406e22a901aa99f2864073535d84764d72413c491104d47268e48932a99b4dac73854cba2c642caa64c06305da03a2a63c23b124d53163428e14a91f193482f4f799ef2398297fc6d7291d40561f79014a1fb115c97f90fca9630d14a584fc79ed60d8c26084b91f8d530e24892dd1db9530616882f11d1552fe225829ca97b436c37d54bb9db618927dec2ed00c64f647de48df8e1a237aa5cc6d50da23e62a5bc343067e24ea96ac24325a952d626584d70df514062ea84f30a0152ce178907ea95f0d14a57548fa91e3fda7bbc2db1eed4e6e26c859d273552c619f88fea95f0cfc47d54ada1961362a55cc97194219ac63d48df8c660d1446f54a98c9a3ee28d0c62123410d76703835d1bd1529e82094a729414b4616d92d121ad524e1299492a94f1b7474954a59ce209ba8f3c6df06aa479aa51c7330e223712a50c3531cf5426684c8734a93f41041a99098a93b0d4c19354198b0e5062a4ac5472929526e7c9905e91fb0cec47e54998b3a3bb247ec34111f9525e63d8f871b1145ee049917aa92b153432b475785b61d5c86b54938c3a173c34c4fc9847613b4177834101a21b241b38fc90bce1e547cb828721ad52461a188d2a107420c716548f888613624fec60701cd24a61d2865c924b2f145b180a517dd2476494892513fa18cc48e4a198c0e285a494c9291431249631d8631124952362a585510cad522e369903d1d853fae1748feaa913143c190535188f24d42a43c5d70d2d48062c787029eff3dfc9004783836a417a272c4e50f054f7e19e93dea90b10fc07f54838a12143c20f48e986aa3dfc7984825869623a20a6c14d10494e5630a9394a90315d42bf8700a6fb114414e52eb8122428a7ecd11508a13dde1a184e706c63ddc7b44813a6fa398a407c4e71eda0b6c7ec80d1101e204c7cb8f8901d202b42904c8b9916) (ReplayFast.packedGroup 6 0x10340f18cc71fae0524694807b81363ce461a405f97be017c6cc878f00f6383401e80b880f71e3c02f8d9917be03b403d439f837a4912076c03b0173027403fd043186901ee489865f073e2f7c3c7805f1b3201d4673915f0ada04fc3ae87630eca1d7c3b087a90e961e943dd877d01563854343867d090e385c70d842902ba161c8d585b50766138c04e8c35153e2a8c40887c10f8a01ec28b8403011603f470382170a6609449b086c70e3a130c28180b901d901ee018809d186a2a7c551808f06fa01ec03f85150a0603f42f68e07042e18fa09fcce7022619240a18159028a385c6f48d290ade04fc2ca85e3055a1bd47ce439f97be1e3c02f88f11c2a244c1cf8d99090e363401d804d2266061c037439f922623c45ef805f0f1e018403a8ce7040a38642068d9903ba235c271865f1c2a1594243809d102210a461a87c5087e44cc3d58e1b0b4617a496083c11bf21f8c1cf82372825244e47894ee91f705bc8da48d38b1e234a478cbdf00be23660558d9891a7061c7ef48cf814e36623c7c05f0c131e3c6cc405f8c12017c9ff8e0d0c122f7c46c805f0d16385446986891c2e12e401883b50abe027c1bc8c350f4e462c489874d1abe339c0e4808e80bf236432f860917be38644788e150d0a121c70d85e91226339c0f188fb1c1a00f4802807320864124129818900be23546f4907f119d244e0bf807291f72f7c8a7814300e523c6469845300ea23c4347809f08ee119461a89c701fa19344888e07139e0d144c948f1831a01ca46cc60917be01d42468e1511a6272a304cbdf167223643048e190d1618f2304c65f167202a470a868d0d0a386c70b8b390c1238347658ce71fae078c4d746098bd2156c20693530f4a1fa43044629837a18a225cc07d00f212e46af48e581522ce246ccb3917be123431e48d38812101c70c93ff1c192336204840d1c2a22f61ea8e0c9163386ca1e8d2891432ce46738fd7029215bc7d18d289123386ca238c348c7b02a470a4235846a01cc31e8b388f1f2ce40538bde8c7b093c45845ff97be02ac70a442b9abe07445ef422585ce266a02fc29f112237a40a18009008e037409883ab1a52017c0c6817f1c2e339c7ff87690ebe044c7068291200a387210cc9431212049445040758bfe086431e89b9085608941a792e11fee036c55092bd1b3209543c786d70baa13cc9cd86fb00ea42847f392c305a2510c132912129b51e3e172950288570d3c4dc8e071e9a1e3c16494b3211213c48388e0d12560d14215478f9c0e3d3414f88d3117a36643c788cd1bd122f6472824328411e3e0a1865f031605cc0c4817d1c2e34a459c8ce70b1646c43b687bb0f1e48d41d883bb1c2a1a2c34284871c32386c21482270bd218fa444c3b1090d18f64dc85ff043218f44448aa1044a13cc93d8d2912b624bc09288c4911322f42eb8e170dca197c469888902862a840b9818902fa34a459c8ce70b1601242b085b528061f643b3812f0682381c07e8c35043a357c18c8f4701e24dca469c2531b3208ec4974889a5aa36622ffc21911123fdc7a685ff136a24244dd895d0c6653a470a45ff8bfe0d3c7038f4d01b60a7c4fe81bd22a636644488de9119a1b5c84482cf091a4d240ba8e151c2e2ce41dd898513b12336466834505de24b2466c2e7144922460c4817d031605cc59c8ce71c2e34a42b0858b1e4d22264fe81bd0bfe222437289b922a6366444888bd85ca37a2448c143031205f40c581731672339c70b8d29288215842c587650f7616e41d883bb29dd22264dc863d85ca53f22ffc25b0496366225cd18b186910ae4ee89f285bb10fc749424b849626d412688a0844b01cc59c806329fd086610c82251b320b742ff82dd137612e448442ddaa0e30d2112c225043210ac16e85ff8c86111a16ec22f05ba26ec25cc96b0696111e07e8e068857089410c822f05ba111c06d80ff097230d421585ff29ee38543428e1b045234a40ba94ea8bff01cca75442b986a024c117833906ca1e447b8842b141225e488c870d215a281475e86c51eea08a4a8044b9986a268404989a908565414129950b11a910ae61a848129ee385216ec44711f624c4484833f0e1a24241b2931d0f221e544968f711f2e1b5c39084c109720b747ba908905a63b3c44442dd91b2244a10cc2250cbe086406d8355228e507c79886df1c0e19348ce870f25c6357c27482dd0856385486c867d1b32452c95e823b119a045c0fe442b88560cf44ba845b12f110ae48c845b258d0b7648489a11352082422d94c51b310866112821905ba03f47038127824e52bc47842dd85ba0e86a848c3485bb086411782dd186a0e84a5780930856255446989d0885730d43268e1b044608a46af8d290c0211441d5928c874323ec48985ff11e10b7661a821929520ec438d865f074252bc0498e0712f2255407d82db1bd210ac129817305ba34a40cf82291abe450c70d442b92aa2a8444888bd0da613cc0928eef1a510e86117865f153e2a8c47d891911e2247c19d845b06ca38543c8868b0d0a1a3470c8e1b1c2e17a42ad842b0b0e0e8431e8983a3a216ca10cc90912d6250c1a38e0701fa30d404989a90c9a52a470d89972a0a086411480651b3234a40ba8b389257246448983771245237e9b88e168bff0cec46942a99c1a0aa45ef446b8bfe37121fdd17913a2))))) (q (q (q (ReplayFast.packedGroup 6 0x510c9838072828b38541f08072825b18b49c2407b99ce159c70d8bdf025a01ec694412d8292463c3ae87672376469c113811d888e30d203dc07b00ff17b45ef8d991b1a075c03f81bd02ca366203fc1d7025a182401d805f17be105c70680311b32100408e8e1b0d62385c2af81451abe01f404784c30e920ec439e88fb1a52336c03f41458c12047470d8bdf0806366208ec1d7025a15ec304803b00be2f7c20b8e0d006210642088d9908022a8409f8d5f03de04740c1871d23aa48146c6413f80fa3b34047412d83ae017c5ef84171c1a00c43048d990802339c8af856d025a1d243b087a31a3a04fa096c12d1c36075c02f915f17be105c70680310c123664200809d011e30d403e94471abd04b60eb805f22be339c5ef84171c1a00c43048d990802051470b815d0cd219242c38cc70eba1d8c3af83b10ece1d2c3be809d011e30d4002807d1abe03f42fb8e07042e04b41288d2906ba3cbc0bc861f046905160eb805f22be339c5ef84171c1a00c43048d9908020f8409f875d0ec61d9c3a5809d011e30d400280fd1c0e085c0bd8d29028a468a0bdc17b271d075e6cc85ff1c32224470b855b1b3219bc0eb860900be10045ef81dd0426386c47d8d2902a2162c3ef8d5f0807511c6c642139c32017c30481d711222f7c2018d9903ba385c33784010bd2161c8e287e30ece1dbc3d488b11a5205441098cdb1d4a4e840968c351abe10a40239442916300ec028816f00dd100e3048d99080622f2448c1d721521822358c3e10d61075e6cc81d70bfd1f7e2f5820721724e0a0ebce191b32339c0eb805f08022f7c102802f0fbe34a44488e170cde05743248df90ec617a42f5874b1c36357c04780771d511f7e0178d9903ae159c304805f08020514660875d0eca1dbc3a08e6d0fbd224669186088fbf02749c388911abd1f4e73f86568f4b4754902478fa6e2349498480748e3b36641ae88d482cb434c0b246b18d02234a000c5610b1648d43ec87db0ece1d7c09680011cb114ce1598e0685770aec26c420da4b630d2076c471139502e6103858b0b6e1eec9c140758cc246a202fcbdf00be02e4706820d0af203b41ea8e1500ea14cc46c407581723834106857917be339c03a81bd0392357c2fb862a80eb02e470680ed22ce385c5ef805f07aa3854106803d00ea23642b08bdf005e12e435887490ec239640b0814b1bd248ac69446b188e2023a076cbdf1672233c05c8e0d01da08340fa8e8881db2f7c59c820d119e339c5ef8b390d6202a40768e148d63339c59c81c91abe462c313c09b1869083605c8e0d00be0ec45ef8e19041a0f5401e9167119a385431388d902fe1daa357c07d0bd63234306802d1d7d189e70b8e191c2a19b45ef8ce703c616cc6948627040a1a6446d4627813e30d40ba925a8b67052c91a91092745083670c8bdf1672233c05c8e0d17be017c10685810086342c59c83b115420b0c70a83d31c2e156c97e8c3521b2386c33085031abe5054694816b0ed5140e0f384e381061fd2161c8e517bd083659c88cf19ce078c59c83b111ca38541e98e171fae026c61a90d91c36198488540b980be2f7c05c82c30076140c6cc84031c320e7c02f80b907620b0c2818bdf1b32100c70c85ed07c2385c2af845300620dac03a86271abe041403e84c30a2e027461a84e31c3619a410685ef0b0e46b494f87730fba1e8c3e991ab0b660dec36581670d5e4342313c03b190d17b62ff8d9888070ec44668565217e07743d280ab098602743f48e1500fa30d42018d5e8a070b0c05c85031c32178e2bd853383ea47c2281c2c30172017c1d88bdf119a140c70a83e11c2e502485f87a50fd2159426191c500f2386c86c8c348a07140c0de81d123e2357c29e8f2f013e30d2281d0bf0f4a1fa42b284c3270a01f403c8e1b1abe30d41d9c1e720550b0e05c8bdf00be0ec4673856d076638641618d99015638541f08e170c9205743b287bb013a46ac61a8e1b09c719f487f42c397be017c05c83b31c32339c16181c91abe462c61a809f1c2a1a2c94342c397be017c05c83b31c3212e4673856d076201d426184071c2a1a2c1e683e107be122470b92871abe138c70d85870a062a8402682c3028605840a58de91a523bb409c82b90b390b0e2f78aa102261d743b3876f1d4a06a4694822102ea3bb48e38e0705861672281ce1b0bde15b40808bdf00620dac61a84511e76141c3b980f70f461f4c061837b0d621fb2271d0d9236e30d4694814b0f9e1d7408944c380623ae41bc43b399ce15b401883b1119a42fc0f18cc70f4a1e9c3f4874d011e01f403c8d5f186a100c70a80ab07663662201c3e1288e385c8e28e1a8767050c67381e3119a4e1470d91b71b8234a417d825b0296175470b40b997be2ce4467805f01720ecc201868b24b1100e0fa8402876702e459c8bdf0062017c1d88e190aca103485f87a50f4e1f7c3a683b3037a07446af8ec51a52100c2618e1702ae162c04d85b7186a19848158e1a89871a340c0825688070dd49d783e88767026c0478c35015201f470a8d5f21b203f476281e71c36381c6948227119502e659c8bdf00be0ec467380b91c3202a470a868b0c5203b625c80ed1c2e51043ae876f013630d486c918b1c36357c07e85ef1c0e08840d440ed8d1615bc3138d5f0136122461a843f1e7222c205ccce71672) (ReplayFast.packedGroup 6 0x1dd641f87828e9f1244a1a474b874a0ea4243471d9c2233840f18bd88d63245c232891888c311dc23089e48d5f533c4f54649a20a40b432e463d80f2130a316c40d0985189e2c585b48c13163c7a745ff8d6a3d5a2f6c5470b2e4f2a2f3c5e7046e242a2f3c5e71145178e7c286fc8a67475484e44b9a01203fa223c5970cb910ae18e86a904e510a61e9839688071a8418d94e687670bc4825437d900a0b321aec6d705e50a8e267850d0e5d095e1218844844f3b0403542178b42425a106c6fd20be1b4c387874e80ff0194459407b8ace461c42d405f8772331a025c3b1072900de2b89478800b01fc0258005006e07d433f857b1e0900de025807f000a017c2008ce700f6050c1068b39236e34a40a58e171e120ec41f083db1c2a383410b80370ada0de46af87a70e9a2f7c0aec1c902b9083667385f10cfe01840a48fd7114234a42c78f390fa501ee6738005009601fc02f840100f62ce41068e15042e357c5ef802f039205743a487611cb2044c2b08e0d1c2e06341ed8f08842f001403f918b29f10836002804b00fe017c2008aa1082e10647068bdf0202357c0e4816582ba43cc08941018be219fc0f587d125361c4c903862480f701ec70a80a917bd01ee0308ce7000a017c20084171c1a2f7c2b6807b1abe07240ae90f3231d01ee0028bdf00fe462c8948c34800b01fc02f84011c3201ec70b855b17be001410b814302022ce40b28e15084219b42c08eb31d3e4a0c0de86af1abd0596025807f02022ce48db8d29000a085c0a1805f1c322f7c200868502ca083461a8d5f00f208740e891cd0eea1d2c75a8031117a01ca10bc00500be01fc0258e1900f6385c5ef855b0802040459c91b702fe00ec694858b042e3854210866d0b023acc74f81bd1abe17ac780860d186a1f9c02687dd00de0ec42db4217a36e34a40bf868502ca30d41068d5f042717ac0e88f00841b079c12b4165887e516a080cbdf0c7a04046948bdf0c4e01fc025868500be386403d8e1717be009c002840115424f141d98d5f1d6a1d2439e87a30a5a349410d8e0d1c0e103c20a872b0a21040603f804b17be00140b591950c4d001603d8e17009601fc67380051fae052ca79400580be01fc0258e1900f6385c5ef802f03c610049d1875d0ec61d9c3a5815d011e357c03b800500f2196c61a81011c2a02a459c91b7009a40d407e8d291b96381c7ff82a31bd1040634282dd278a165c820407b80f601fc0258143018b1a0c12d407b80be01fc0258bdf0b1e1a0c70c807b19ce15d40c0942f0202357c0628b390d620f6c21040c580be100401380c50e923ad2080c1e70bfa51ea062c3b10f4642fc0548e0d07a6385203dc05f00fe012c5ef858f0d06386420081e3005e4e8c3b1874b02ba023c6af80791d2630d421f94331c2a1084054916d1671012e03f805f080201ec02585e31672031470b81011a522f7c04d8c3523164ef46f38e0d082e18f2080c07f00f6012c2f18b3903ea05ac5ef80a9042e3852062c07f00f62664025c07b00fe339c0b2804b186a462c8a6404b99ce084c70b820d1a52052c080807b1c3601fc02f84010096469c3b487a117be12e40179129013e385420b8e0d06d60df40628738841b339c0b2914d19ce083403d807f231630d45ef912902ea085c04f8e14842f1a2c12b421382ca339c109914c82cb339c02f8401042e385c2b082271abe0594694814b17be08d60ae90f32309059603d81651672386c2f7820d00fe017c200817510fe05846f48bdf097205743a2876f1e7606a461a82210a66471a0b2c05f080251043b1874b02c9089e6738217041a01ec6738e170ac201fc02f840101d62f7c009800b00ee00bc04787490ec239647eb81611b9637a210bcce7041a01ec03f86890426085c0a18256842f357c70d887f031a05dc59c8d29287a2f7a109c07f00f61a24673820d0bee3e32062c499016a03149498c8c841b01ec70d807f00be10040de81eb0c3e2f7c6af84b90bde05743a487450ec21dbc0d48f3b277a30d479c8e170ac246140bdc14304b501ee03f807b02f606f48a08e1903ae339a0bdc07b037a386c70c820d08562ce470c807f00be10047628d290426385c2ad815702f62f7c11382170c4d089e20a863c842f01fc550850284274ebc03f420d99ce386403d81d783c62f7a0bdcb390f1e38320a2c51f1f5d01ee70d8e1900fe017c200807b1c2e47143f187e70ede1e8c0a2817b1672075c694820d1abe50fc03e8bde841b05fc74f81e70afe160470e8e0d1df24ba464641d7807605fc7628d5f1e7608320bdc1451c36017c20091c50fd21d2c3f387a30fba1f8c3b3807f15423494706817b1a52055c8b5852d234e38549de8227186a103c20a81e70f4a381a0bdc07f00be10047628d5f17be01f4013808e828b051470d416597be05760178f1a828b017c20091c50fce1d84673944116721fa43a587dd0fc61d9c33085e9028a34a40a59235234e044c1d88c351c1a0134824414599ce510459c807f00be10040ba91c117be00bc6fc808f02c201e46f48c35055a4e9c9b9407b9c3201eca6e807f17be386c02f8401004e05140c081e71d8d01ee70c8e1b00fe017c2008ce717be00bc03d81459abe01f404787450ede3cec8e68c351e724ef203dc05f00fe386403d8b3917be06340ae8c35013e05120aec18d009a)) (q (ReplayFast.packedGroup 6 0x95c249837104b221948fc80c705ca4b441b48fd1106a1e5406786d71f2e136407184f300ca215212cc0f5003e0ca4073825704b206dc4334259803e0ca473187cd0f364ac20dbc51509c20b947e1852a803f153c2a086250a9e007c0db80e704b22e8207ac36f0022153c2a0862523da47cc09090330a9e150431280e706e60cdc07a8513062e47dc8bf50498d1619fc65a50438a3e49b281ad26d083e11fc31250338a9e007c0db8202997f2e84100c20101cd314665f8ccb050e314212bc24704ad40667868ffca01b21c423888608407080c89780e686170cec12f83630f221e643c48f89061614aa802d1ef21c93fd628e87ff10053f7e19593de9faf1f147d5cf9701a242aa7d1c2d721013d76273806508ee20443e287bd0f563e5c06f90929d3f145c66444a389460d9a500c2e5018e280227bc4ad26f10c2e27d84f9061510c623284e708623d7225ec465068a215c27c84f7201a12f48194d2380ca204423b8d228cd308bc3348e3a8c4f0f241ec84d882ab05543134e75821a430a724cb47029234ca720c6610cc638fa6dbd3651b7a393c3398e449b6736dc6d38db10cc636ca6dbce410cda199c6db4e419cea36a271dce3b0cd619c472446698cd219cc7204bd19d3e02740528bd09d3f30b40558b5696832d045a144579d3e115a1ffc54525f20ffa7c6c3f708453e160f28dba9d1307446a74b1f9d12507257ac4d3059d000e2b08002829b05348e0921893b31b54900462d8aca18b243fcb1f04fa2bd2076c0ed10fe276423689ec909f0d347d543c180ca0f0442783be9ed34b14551caa30142029c5b14f659a4e2c0c0af8cae8e871d0c5114efb9df606ea7adcccf1f0e1f82134cab91556127453041a5834a0fbc011832104d252727abd1151d0212e2738c4f31ce13d1e0a38afe9e5f33e46fd815f168d3c6e6c483031a9d3c3628b851513d53c260638cc89e03261c4ad8787144d2f4e29e811717a53bd610081bb28ee45a2767d1511ba13b366ce8b3b014e2f8a75fcb4f167e12745774ebd882e081273fcfb1207d069600d81a48f1b09bc667470b83ba365233bc6770a551c26384870b0f1909361268e7e9d4b0d3c97048578126215a74fc477263539fe11f88829cfb38841808d6e9ceb19846d54e718daa3fd2709ce7104e13846031824d2145382e03090a281ab4b8406a9009034b06b40d24e09892250da42bc4650c76215a5e9c61d17a502be23880ae8c83197c320478382961e0a000c14b0001178e01e94068b8f171c2f1413f838604fa407c343101d35062678d4096ef07745bb495da4f24062309c955223511560a4861287f70fec22a40758ab601d206ec0dd25dd1b46368895c8bff1b442ff4df981b64bfa6ebc1bd2291000e0a580028e2f1c5c73a4d41898a50ea5bbcd4116ed373690593fc9b83145c87e46ab8aa61aaa5c4d0eb171108460a882109b1b05248f14d5b9f0a41ca694c5a30975248649091c91455348e82887c49a3b18ec2194cdb80c6229a66bc465133d3346a2f946f1eb5330e9d8941b28d9078e5d781e3197925fe7bd897e998331dc6d1849d1b7130d608690b101fd30ce24884f127351dd68a18774983713c437d4bc98a3e53425dac9a51ea626725b6c06501bd02be28b808d015d264e23b847113252d560e18d7696a72ff46158283180d2cd60c4870294c72f145318dba96673fdca524b3195562ad42068a50954753645694a9f967e2b4c2068b4a94c710346d24a2582962c0a510c70d1f8d28761ba9026942b313404e8dbe941302740558c40940b2f8c71080ab1b3918d611f8635086527f6032847916850c36386830c93e728fc0e48a6293570bac4d14641935619024eec96f0f0e251a4e9c7871281274624894e2939f2db41418bc893970a0c6eb49c981362f424e3c5450a8e1c624ddc1bd066d26de15b9430935f0cec999499b814a02ac55d499581522d52495c07d0fa523ee47d8c3f01522d8247dc0a301362fb23d3c7a7174e028c5a947a7813602a460842bb8f4e24aa15cc2b9057511a6063900a88af268447d846908ae26524ccc02b2201262626384d32079261622d8471135124064818901121125e624a870f0a661cc222ac9d313b227b422a8a028a671cac2994943817e09aa495ce0f16660ee470443fba2ee0fea489c92b1226250a4bac03b1de1257627886b50df525561b88373297d24ae4958b589287306c04f8d949263462c9be85f7021a3ec47c7920292572ed40528bd8925310e485b491381560274619490b889233441d4909691f7265c22a89a8842f3ec410b48f18aee4e4a113c039044d23960b885751147228c8eb48db8d3e48a246cc13b027214ec9c4434b869626ea451c595237a0174451405f82c6017a3e7c1bd036d184e0e587ce8c1f183c298861291af135c98648d58e5e180c7d848d387724fbc69248cf9ab645545ec48cd876212323e7c7cf0eba216a406c04f1019046608d81190a7a431a465c4f109e63b2245ec5091de922ce284904e8ca73a1c2cb87270ca522c627993c71eca24a2451c05b1985228627980728bf317e432a48918522384a43fc47919ad21162c080431de2094c09047e980ca22aa3e9cebf23891e9e3d38e0b07762cc23d4c07d09851e9e1da83b716691e962368471115d1e3e15583568f07162c2b085b5221246123bece7b2945) (ReplayFast.packedGroup 6 0x4490f4805802220122e8c0110ba1229600890909123004483e47ff80221ffa447c0111ebd21ee0088fb0908700447c9455780223b5a1f7c01107dd078e00885568047004401141cba2fe4c540e581e28e3b150c96c41698e3a210c0f081e517010586797816902c2058c597416982d2337a43cc2971c0921de3f0805501f200e426b84cb0dfe32cc06acbd71862026c597405581aa3d6c3f08ccf1cb61c5405e80cd23de015484a820281ab004402a8f5b199e080c18c80d490e721cc4488ce090e70a241468cf488bb2d0c4e48c2c834b0ba444740558022152c7ad87e1199e02f472d8715019a147402a91ef099644ac2a685470a7e13542688ef720f618ac924845d03f60c6485b81a51f721204027867b07d911760f580fb0645015600884d100aa3a5c011433588ba265c4d4845f1369035e9bc86b50a3a152c4e8833526c63adc36b80d70e06530c008849121b64682438c01109b24f8c07c808890df15dc9a5486d85d60b944524869999a364c13b8d8890cf33346c982911b7d219653e8fe114ad218e077935a90c335ec636849d1ad1217e53b8a830386294242cccff03922fea42acbf319f207246b948538a36230c89284b490a3166c91141539eca3b640a98f46909f004466c8f98909b313c0e18b64909321240e394f49093339c0e68b8a83af075c6738b8b03ca33ea0ebc84903ae3862424c1e103be2fda421ccf303be2faa420c841175a1fbc24e8d4c908307140e89144907b20f4420827916ee3192420d471173920f690781c503a209e45d84839973e20d413c882e906f153493091ed0d8120b641688371b860a1c6ff4837905a0a4c13c8dde906b36145e681c31aa520c613c8bcc905f483c635482d993a31f413d8c84905320b4414845b08ca27b2416c46708e611ec4f24829940611c44f348239b9a3d2a40acd0103ba2e323f7cd4517491b1668a8da31bce36c233bcd591c0207445eb45dd94b22a541438a848aab2e2487a8cca8aa31b4c36b83568a97152c424454f8f0634822a5c67701de21bc084810f0a961774434454b8a3a152c41e8677065221bc2aa810b021e153c7bb8837069e036c16884c90dae448a2a5c677065221bc2aa85510a96005c17e84e705ca0c2c41b854901b652c438c887b1ef61ba43868fc720da3dac43488770186145c36291ef10be1d3c1fa93428cef19dc41e87ef01860424087881525323e7240ac32b102a20dc36b854901b64b8c43d82e50672288240ac32b021e3e0a3f7c109021e4dca33bc67723c21c1c97083390aaa15442a585431d4a20dc41782d51eda205435cc79b1f5919de2a0887a8bbb031c63f8c5b050a1fb22d6cd37043e394a2a9d44f25d90cb60cf832d1abd153e086810f288a21ea2a4c6df0216043c1aa80db05a1150638991e08a271a2c1014501995a218a24fc0ef09270434084926f21da039a0fec1fd1962039a0d9ceaf036a40140d944698d9e213a1b9c53b22590dc6048882086df004408690b0853b44f465f4259866a039a008c46904b2004414e8861109a38f428e84ef10e240341778e6110b23d8c3e284c10f7a1eac7cb8b6d255d0a76426829d04b2004471e84ef0a3611a442c8871264a21ca14ec29d2596096414e836f06e6153c2a0851b20690966426883104b20a741b7837306e2152443688610476124c228895520461a143f7885889270044438886d0a9239943e185bd04b22184238823b0a2602449e891f510e2140424f840d09251526438846904b221b4439886108de3cca234c01110f1096612c8831053a4b2c0738231053a096423f905d002247d428042598a9e150482186250802004412c846910f2154c00885410d7215242ee8e5117f616b40a1887306de38e42af81bd0b5621042618cc7049e01f467f8dbf03ce35ea289c51510d9140600885530a821ae48248dbe892700442a985410d723952234c01123e90cde6a78dbd0442367212bca1517f503d65318ca913d5007e38693d280230044438401981fa4e42008c0110032007c07a806d053a095c23f8859227611dc5a1425786de095c2788861214247b441c80c31f45095e42684e71e1a14ac3e28f97003e03d412b8851140227aa12bc86d0022006400f80f500da0dbc12b80651059095e00f885901eb0a741b785008167031ca6a401f90e603d4270887108f64bb43e387f301661814414801f0cea0964317937d012244ec85140b3a08620a400fc87101ea138497687cd0ea6145423d801f037a0cdc249862f0cee156c12b80b30162024403c8955091a0ec428984c308d1144e206846884af21c423d80f509c21454249862f0cee168c12b836f00c2019482b8858892721c412b836f196a4df424680912146384403090570bb6208a19bc87101ea138497687c70fe611ec1b7945d0cea168c3178cb526fa4ddc0488e0a81eb21c427392ed0f8a3e5c19b82590926210c12780f489270dbc46180c3109a44eca6a433790c2095c1b7884d10da47b417280c32102428441c4259853a0dbc1b9851f2189095e426887309e6216427884f3049e03d4008801900da019423c825726de2d0a12bd0430c0a21c423c8065049e0a741b983711cca428c3e380910fe64c3c22840f5853a0dcc1b8885310ca019423c8e6321461f1c04887f308a22554317848d0cea1814821401f909a007c19480f501ce))) (q (q (ReplayFast.packedGroup 6 0x1bd43788577241607c42a583570ec241fc8f686b51ea60e342fa8ba105e621c42cf83ad045905960fc80ef04b212bc280857724160d540b283350c46498c771433583f203bc25785010a9a186499b9057090905961aa80d702260bc40fb81f901de096425785010dea0ce4169907b02ca153430c933720ae0fea0b2c50124160cd432c85771116152c0f186b502ca3b0c2f343358a8a151c9339263266e3bdc8f6411381de07e4257850124be1af47a9851f0802044c83d857720d6482c0fb888b1f5e0cd44f49152895f096407780d703e207e40fb9327095e449c44282ab21760d5c2a386a70d5249245e4872e910b30b475c907d0412091448644af83ee07e40f880d701de09647d582f105620ab4155932701e633946a78c2d1b3a345c2bb886f0dee086c76e84af104e221458e4ce582b633927d5d32704d609b435492490a3e3ebca4a905f06ae5332433c24f047e26e443389069d8733f4a5582831bc5394667c8c9b0536394275cccbd18da0a6c6bd4c2d999a31ec14d8dbe8227035c089925e90cf139c73287c51f56251a0acd32702b108f6125847b0bcd0596194891d26ca287c7bd89bc82b32a3453582851571035e0ac81f901de035c9bc415983f230b412c81f103f207dc35e935b14d2219c993927d0d5208f49248ef71c0a35ec67f8e3917f610040ac8164985b1474077935b26f2492c76947618da63b0c2a5920b266e151c3508bc9185912c67eb8ffc82bb00bc0ae441980623ae477c4113882e10040f881f903ee106435e84b10ec208f471c8d7b19fe2fec089807d198e1d741d8876f235a395c8578256847b4a3c98c823d24ae24d23b0cccd178a353c0b28da48963050c17d44198822106420b862101de12d4258906b2421057603e815d0e921d143b0876f1cb214c40d44ee388323b8a840c6a326bd360630e854b26961a8c76984f101cd222e4458c7a841b152c43d872f041a41aa639ccc51b020a0c639507fa4be1bdca454de58a3a1244077924b1db931fe07785008dbf1b7c16845018a02335463f8de481af4d6c478934b09e2035a83ece2b19d20a6c647507b99ee325c1418dd8a0eb33dc723829b192d31fe14d8c7ea0af147427794c293d311ec4f4861f20ad27a623289e8a0e311c42398a1ea0bb1244278838d189d415e2328a0aa09f086c8cd50499aaa0a0c63650439aaa0a146bd4a21855628823a1c6bd0e86381281ad339059940ce01d9481024140ae27892a6a0473b6c2bc862a87e3139c2a943c38c9a507a1dfd40f08490e763e287ab0f821ebc03283c3073a0fc41df438d81960e3280bc55b0b16055c2db5015a8c2307c04d8bbaa01b15ec3125009974210926cdcd9b1a2a086c6a546118aca184271dca5103b22a0a6d9c67922c614825e1cbad1b7207445e14cc19a7a20d40e88bb09083210466046699b6619a43378e3aa00b2e243a74ff58d121bf27f0c5c325153f462af83b50b0e4c2a7e1cbcf16e60a1c5fd4fb998f636241438dbe996f32dc5c081c319890a766b48be7039233ba0dec1bd05391abe0de86ae836706f40d94f05837a3c12427c1bd20e91c760de871c81cf213c0734823837a208a271c1bd09c535460de8d509deb3bd40734c9d993a039a58fc1bd163d2f4e5e980e69d2b3a540734ebd9d7a039a7d8d24301cd1dd60de87749f4b06f496d49d1837a274208cc1bd02313d0e0de8f42974b2e940734ba19742039a7ccc1bd297503ae0de80ea9f2b524c0734f93837a519a79ecf3d01cd3e460de92709efb06f47be4a95952a039a7c1c1bd25d13b1e0de8ec69eff06f48694f65837a4faa7afc1bd28093d6e0de93f29e9706f47a54f57837a505a7a3d2f101cd3cce0de93ae9dd306f47744ce3837a338a0dcc1bd037106d60de81b49e5f4b2c0734ed9837a425276bc1bd21cd3ace0de90169d1f06f47474eafa642039a754d34701cd3a9695d80e69d2f4a540734e7f837a4a6a73ac1bd227d1f460de87d09cbf06f48e94e3d837a450a708c1bd2055382e0de8ea89bff06f489e4ddf837a44426e1c1bd240936b60de90e89a9b06f472f4cf5837a3aca00ec01d01cd33ce0de8eae8c33186407341f983f2039a0fac1f501cd045608a80e6824306f409041f783ee039a0f9c1f301cd07c60f880e683df07bc07341ed83da039a0f3c1e701cd07ae0f580e6835f06bc07341e983d2039a0d8c1b101cd046e0de811a84ab06f412a46178c2e039a129c25301cd187e30f80e68c5706f43154205840a039a0ffc1ff01cd188631080e6822f045c073461d8c3a039a0fdc1fb01cd18960de86248feb06f43fa41ad835a039a670c0db2585332e27080c70ead32d66d68c7305363312251c7cd273e1e6c251470197121c02658c20f23350a7608c829c995b17f40f14ca98dae2014167401180223fd264ec0111ce932160088f568b1300442c44c7d802239fa61ac0111869085e00882169217004448548d580222352629c011226d0df6008837c989f00449f144b9802212e2616c01129352f360089014974b0044a5c4ba1802246825c6c011272923a600888e8971300447ca4b77802251225b6c0111efd2a560088f98950b004484d4a7d80224022510c0111f2128560088c52940700449cc4a0180224eb24f6c01126fd279e00890a4939300447d249b580224c024d4c0112481265e008921a92ab) (ReplayFast.packedGroup 6 0x684659922903420b4c7f189ba90db1f3c41c483190622dc2411c823107b3b5c005886c904718140d08dad0afe20f46d686a3281e1bb23adcbcf04f22dca0d0ced70016503c6d6857f106e1f3c6d6940f0dda1a8c0d046eda68247b4914452d8a5a1db43dd858b0abe0ee46f392770b6d1b1604686c484c3466c5cc41a3945e14420d0c823120206846608e891046503c0d08d4506d6041c7748885030a05b476b803b004a36b44178d4b163634546d880b700fa0ee4024858b0abe1bb439f935704c214b40d1875a920323e40ee8b5491f32ebc0e28bf69187132499448859dae002c4118b9f10db503c6d6857f106e1f3a433ca4314f22a4a411c0f31eca1a84a0788230afe36b48408ed7001603ac43383271375219e4dd834f05ee375a411d20b01e63d94350884f1f5e15342a38dad281e17d477485d713763b8c34b93d70cb91fbea30899a8beb17d43148f4311864cda3c7c51f10451d860e288150fde2e8c5d48cb115811bb677481431dae00eca0781a11636368c68a8db100923ffc2af83b926ad189e2c78cac8beb498475941a19dae00ec5618dad16d200940058ee9281e2ee41b58bbf0aca189c2a6869b0d462ec40838279016e2ecc0c2816d177a2e3c2fa80490b161f3c5cd85eb03421bb2313cf650a3a4d022fdc183281517d673b940f1586466c5dc430b86560c2a2f3c4370bf50ba6174886c8b6b3b64211454f824645f2259d42b1bd507de5bb869083e3086c79541659d0e417a06bc65b26b101760f8805d01ae18742a58259094a03fc0798b6d00ba4c9c0b280d70c3e185c0fb821123fa1444042911308721a5a252c0db12850996079844284231aa438c40e999d203a471141f985e61bf20f8c05d03f2035c187937b0c2e42ec35481f10c3e152c30e854713da03cc87c41f981ae01746c081f910c501c61d8807083e307e402e830f06ae0aac06b8d8110c5059602e8165094a07c4187878e83e3129406b854b04222a540b2868700ba187c0f881f903ee281413284af85e6175c17b433782b60cda132c6a90d461a9c24a82af055a099407780ff20ea30b4079844302b6136437c82fb0bb252c448044a583f2035c02e854b04222a5435188628423035c02e861d03f2151c2e185bf0d76096493e82fb26b5059606b867b00ba187430b81f90a9621ec5018b6d02ca1cbc89386a924fa42ec9ad416590f63e3a098c0db069e0b42074cd2b0f062f8a073c6f709521af202ec0ef01ae187432f81f90a96059490580e90dca2e9407393370a8e1a840988b6d250a1cbc33d937900ba12bc10884a5139e12cc3c189cb192912ce62f82831a3512965c0809d01fa3002108c4af01ae187c07381f90a9603a45d2813102ca4cdc350872f0cf607dc90585470c3a2db49bc805d094a065491e86e50cbe12cc2a780ab16fe2dd42af821101fa2d422a7c0ab170512ce0fc80d70c3e039c2a580e9174a04c40b293370d421cbc33d81f72416151c9bc805d094a065491e8c5702861b9432f84b30a9e41e45b7454f8ac239643b287bb0b6a16ec2c583b5172112ce05584af81ae039c0fc854b01d22e940988165266e1a84397867b03ee482c2a3861d16da4de402e92850dca197c63980fd0b3e12bc2a787830965167e5bc809f17fd153e5b48283176112ce63a82831b0512be684828318b91296098816501ce4cdc3508f3103f20bcc9bc445b93d611c422d89fa80bb152c37b8e8b05e20504004801300ba313a098c25902ca035c07393370a8e03a4372920b0cbe07c40fc81f726f2222c37a86f702620b247458485197a33e46578151040e2232242c48516e6326c3c18c62890b0a0c5e7854f1bb904c61ab8131256e12141418bcf1bba02743c18c2b1a4203e488f4485997a33541828209018e23e2098cc5b16e6326c3c18c63244a029c57740e784b207dc06b86170c3e18740b2920b01d2152c35a8a95026213c407382f303e207e4242867d09d2192c2cd835711164adc83d815b0d6226142388642890b035c07491ed0a3a07dc30f861d02ca482c2a586b5152a16fc27881f90d2e25740ca859d07f703e47b44363868e0d344b841318b7e13c42a580db19c2401497c8599090e1a5a074c16501ae187430f861703f207dc12c83fb26f20bec16980db0d7a449434f906b0182482c356854b1e6204c4168833901fa3da428e806101d247ac31384b281d3136c27780e9137227044e28f5d133903a619483630f2a1e643de8f971f1203a481c89e11022288a098c0db0a3a05e409882b3045a03fc2528e99008a008a1fdc2f726f10e36052809f15850cd60519014856b307c0568994847b515c243416583f21402089cc51022631bc1428c7882270a0c53240d7895e03bc0fc8501241615dc06b92491dba147499b40d781ae07e425780ef0a02059408992b704b20bdc37b86f10aee482c0fb888b03e2152c30c851f045a135407c932320ba219c47e89bc845b03fc26c844324c6210c2cc8c5282cb044c0fc84af01de1404905825901ae059428f80db01fe08b437886f7298108b62bb912520d61af417d869f0a22382494b93ba82cb14049248de5266d044e0fc84af01de140490581f71116035c0f8854b02261bc437b80c1045a0ad4178816509b245bc9e483ab00e6008c022823d20f6105c246422d83ee07e406b80ef04b212bc08985010dee)) (q (ReplayFast.packedGroup 6 0x109428682a103ce29dc192862d0d0329245228a4106064a8a316c50d03ce0c9453b84cf09a2068c16684910b8a3b243088a990c5a2a42308c031081a1842150c94b099e13440d182cd0a16141424885c51d9210943408867115a36b4150874d03ca09ec54e474d892217147648a4912a60ddc4a646119d6a1d343a0861092971414609850b0a0a12442e28ec9084a252c0f991e89297068c26784d1059a3ccc4a580c714b1252e16b8a33018e12442e28ec914b62974518840d0772252a519c0c7147122b652181e5151d219e54381e514811a0653781e51479068e0be84910b8a3b244338ab303e63f149d48f831d8e295c3408a5f0a1a142c24a8497099a133c2688505098a292454581a314964e94187826f055a29dc523904f14791a0624885c51d92125424b8aa70d0228cc9738aaf04de0ab41dc8a7302ae22b252fcab302fa07cc78c800b271614f40e887cf14ed295e7c18495092e09c486086811516074453b48679bfe07d22eec5dd1536074452245c58b8a124482c8867281e142c282805d08460f540f98c1e949b09149da89bc90cf1714021849120b2125c06684b685c30b844a3462d951229c418182a1127917760e781cd1499171660a8c510b8a00ec2ee8ed7073e17ec4338a5f14ae28e41498a4e8bbb31441d88495092e1414559924700ba07b453b8ea504e21774545862d0d012ace62891e89553143424a849706460c941a7826e8b8b131426683eb0aea0f9c6288c151802133c268850501ee17140908ec71f2640942ec85db1552219c65990351f512aa68b2885e94bf219c52f82931565295e30281dd10ce295c1498a80951728e4527828714811a0652f8ab3050e2a2a2eecaa914b60a1c54445c58212131426683eb07ce15d42828c5101ee01740f686811d4a305460085dd0b8a477c87f8aa3150517762ba849509221b0424b827118ba1772340c6810b82477a2eec2e905f6177262ec18502e23ea46598a9698a3124424b9264983f294454180a7146d3056248849724ca13342628c1507d60f9c3468c198302096a316c07d0c5930562828c13a75203da600cc0117a6120c28584cd0a0a1314212839f00760fac7998c119dfa217a600c50b0a0a109402e84b7007e3e8425b4bd38a16141420f4bd183021c0a082c103020a041c6814bcb94d61442373ccdf19fe1b9c67c47e18fc202f46674afb95f6071c5864bc788e223125ddc6f909b20abc4a14bb3982a304c3338c10877f3b645ba83be974b203403541b9837214425d1cbeb039a35b25c8d32300452e165c28ba903ca35c25c2c1cf039a2fc2533ca9b149a077c53345138a2607ea5c0c5f70af618aa5bec1cf17ed06d676c81b50a21046e78c811b001a3c925bac0eb0016321a5b8cd991f0a2f125b7cec71bfe1a4231dc68d0d0e0812218c63b08612dae0b18a6a90730d0c1b387910f323dc47c490df1ed9191e7f786471071262616d8eba9217523c287864d277e11244c4890a96ab196471b4b29a7b20d9a592c0db069e3fdc1918321009a098c61a41658e220592591c6671fa105760e4815c962717ec8194235839208d2583d3c319511c062a58700906f14f441b43ff8a160ffa57cc25317a52bae9b381fa95d345a40fe47ef88a61fba1b1c34106c50e36051838c91d31524474499b8d52266a313c10d0c4d2b165c281fe957b3acc02e4a939e9601720fdd0ed03f529e615890ca9003043c35181e28fbf152c4004151838a1f7a05cc151017125e636c89789217242c629483586b636ba325c64b1069299619f870d05ca031c1958fc6840b2df41024a2fa16e40ba4fdcfe10cb927b622384d893d3098c17b49cf8c3e10824e5c3b507762c240e38af8936b1a7c35d499b863a539a4cacbd11766306404f8d8a910b01341b7486d856a2d0c4ca838d15b50cd61a28fac856b0cd415a483987ea186c4da42c38586385241ac3a91063170c82648239f2207ba3c7cbeb03b62eea2fac18d04b506866d6857f1dae3ba4a07803b10462214981883913d24d0435088350bea06843c78aec8beb1b940a18c770bea213c32f85d70802266a0d0cdad104627a475593410a9a06841698ed7001620c4759886c906327a49a08eab104606846d689cb080220c24e5c8851dd2175c32f88350dca208c0a1940f1b5a272c64888d31931272e4f493410d4220e42bf93030f1d20d64f493410a9a3aac41181a11dae002c13c89cb1d661f3c41a49cb9b5a3ba4a078823110a27a47559341034209e44e589ed139e20c642780a71061273e77481a1110a175ca0789e91d5609e44e586e50286273a4f6c6e5028636146bf85f5109e197c2eb840111a6360a4e5c9cb13d34fd444249cb907215fc98188231dae00ec7559341164e1a843c7c78f0a2120e644286e503423ba40a18ed700760094005940f1b5a15fc28390811eca20e42fa884f0bae100420889cb04f2273c5a18b13164a2c8c562941903862ca47058b06939f09e4200865f139e360c4698d7e939f197c20080a71796234c5e349cb9dd23b5c01d88851b5a503c41c85f50bae141c7b2884f0822100432f86e50286002c34b8e0b1336272c4e788d318ce070c5b549cf95d2070c55e49cb98d2070c5b7499b98ea2bac4698c70932b1fbca308b429073141c2bf8dad281e420441181a105a620e2480c2d712bd20e676c8838910b) (q (ReplayFast.packedGroup 6 0x7560ea84d8837333cc0dc486583b22b3a0edc1db03ca2b0a426cd47039e3652090c7cf0a7a0482420c6b5284920be9d58600905b0fbc2cc8fcc902b06ec32d90f68fa708540dd47b7804e4ee23cfc51f0c511e1e9938a5c8ec31dac96f92210dda002492a473b803a06ea36fc21d1e551b1601787d28d5f2c240e88aca8d3b139c7cd42bf86520afc4d88cdb1489190e238899323b227aa2cfc0db26d603f49f282d08ad3258c18589908a7326144d04431812610c2296cef7204511062a58edb1bfe15ec22044b197d62fa43308bec802313c42cc8010893b0b944c5895f0617139c1854441a7ee078a20cc4410cb90d2e3218909069625aa205c96d0f0e26fa1f8c96913a626ca1d7c32907e10dee077935b26f20de62b88ed28623147c5e642bf9ef23dec4f5427b8ae63c2a130c05921ba10f41d742338a9a006c0dd41dd86aa077210ace9b03fd046e03e811a841f0afc4a142099fee384a0eec0db0dbd075676f80fe82af147c212411b881a1062015c55b0cde162c01583b9202e1f643ed87670f4246c41bc837b01a2102c3db4107845e517c0e288f917ee041c0ed8bf917be384495981a116c62f8ca078bfb02ae046c10a8be7024214fc2ba921517e62f3c13d8bd70bf605b41308ad2838b08bc0ee81d9038638646bb81a11caa071401f9355147107160ee81d91c3208bc0d08e55038635dc090853f242a378413d8e010bf6029c5a54107a8be08bc47c8bf70cca17a40ed8bdf0342503c5fd8be70ac60dac0ab81430236048429f8575242a2fcc5e78587020e09ec34e8bd70e7614e40c186b30f3e2664569411b807e046a0abcf191f06046e9aa8fc28233147484e41138a2a13742584035806a044ca728cd0806b503ca7281a1022626ec07780f3096a00d41898fc31376539408980ef034203cca0784b5006a0c5c08c81dd0342503c25a83bf0d5e219473f41199376539408980ef034203cca0784b5006a0c4c188882d0bf6046408d882d028606140b681d5038a2d247258d351c66055c71241d5814e2bb20e2c2871ba6376c68f8dcf164e055e107852c823736e463b82871b0900d64dd940f034204440e28bc303aa046c4178035263e0a4c1878d8f0bf6127458d8d9b0aaa1b1208dd40f1a8a06844dd81c5178621040e887cb18ca1e7c14382930ece34f45cf830f0bf612746a18b05102a055c763811b1a920a7ca0641578bf62c14a078d450ad2050c0c28d490a5a50340ab8341242d07560d081c51786503c4208bbf17362da45dc8a19050e0a4c5d88b9f061e17ec24e8bb715862e3c10d8de70aaa2ef20e2d40f03420754119920f038a51fc5f28bf5061e0a4c5f08b9f041217ec567849d172e053c2968bf10aab0614763449d855a05b408d423383420754a078bab175a2d9c1438293173a2e7c18785fb04663b1c08d82ad0ec108ce0c2816d0ec107560e181dd0465044ea72811301e606fe8068c111db5044e31494e5137603bc0798a8114aa15544f98f7d1f3215e49258113062a3b8c7d7901f037e32d40ea8b790b3e02a483b8af083ab0a6c68941bf81de12740ea81bf05362d9a24ec0ef29ca32dc0558b6516fe2e0c24e8673142d044e2aa811316f60a14143884c94ab53944dd80f3150203bc1898113151229540ea8a8a951326ec07983171cfd2a063148a810aee3e62543cdcd157916e62888bcb053629820abc3b90b16219c2dc40359aea32e4a078d670ad200d463582331f0635740ab828d219908ce6ba803501de31aa0abd40f1ace17ec1198b0e806b503c6b3856905260a1c6ab8d530bf62c3c1198ec7023635c414f82ad006a34143cf858b02ae1d9c8d84233828606140b6817d1ae234146a583b90b1614b443382330b6d2a06285930324164c42539d375084a4c5c1fc8f1c93e729dc4f981bf038628ea2f9c5f30e3129c62a586b50d6e40141d681e294df29bc57b8afd05022bca537ca6f16560a5c5904a6f84fa0a1459b41fd821204340fe4a5fa56a144252ec99b0a21296e42c8d7a94b313a43484a5799b2078a45ace7b0e6217c443d48af80c622d2455c8af08e222aa527cbf31716052c5cc4a4b99ee077c5f742f585ea1e363f0878c93070cc4989463f8b0e119423b89830c7d29260ef8a50948f3d7c7904a458a2a3c22521c99323c9290667c8caf02ae2bfa51ec4f106bb1bec1ae86fc947337841438c9e946b355463682871af528ce28e8d509463031c7f5494b85a6069417480db28e522b667e8d7903922fe244ac0ff16661292433c7db0f420234692474d82fa2f42340c18d166918b68548e770e0518464ce832b12e5177657485fd0be207f2267c06511290a862fe869084d32a0451a80a7149d068e2e284911d92068c13484910a1614142128b3113d509d655a840d1555068e0d18505054203da0d1c1a3285a482c54b8a6105262ae2134c275099e482c24885c51d9209a2267c275054339d40fa42758922125c93291e9054209d40d184910b8a3b2424a8497099e13440f993a5242609bc53b82cf03a205ac5248a391dd2127452742a184ea12442e28ec918a23aac9734275956a142c28284910b8a3b2421281a30a1a0a840b58ec514ee18b419285dd0d02184454c8a8904ea2a42308cec50c2229da340c4910b8a3b24340462d83e63e0c7e281d115150a864a580ef0a16141424885c51d92) (ReplayFast.packedGroup 6 0x25e429980ef2246132c07f44b38cb64d6417b43638ffa4dec398424b845a1af412580f3038a07b40ac83178c021e1c77d85110e1e0072125c1c503da08b435e8c7e845b03bc0e281ed00ba07a412584910a3a509442086b7062e4de437a822d01d10c5e0e2801d1df5092e0e281ed00ba07a41b18691062e175c2e582850dea12bc37c824a86c71b940e281ed03d2467432d8013003612cc1358fe526f2140444583490dea02741b144b38cb6002c009919d038a07a47b4806d2112455a18bc1c500ba07a42a58a030d210c4e57f80a7171507164dd81c5107a3b644dd8317062647bc43e87cf21ca09ec0798e7e890b002c50c44438a9617fc2788a5687f7147c1df41c581de0fec18981ed16ea110c0e28fb9034603cc9d5444386263f0a205c6990d2a3e5431343fb862631fa1a5c5fd18f90986534935b06263e1a104c34903d24de428086f10dea1bdc13d825904120bcc129818902e609849bc82f304a608bc1698259256e049c486896f1ece251a093c32906d21e647c488fd1cc6049a130c0f304b20d5c07d80fd09b209842cc8fbb0e564b92130c6e500ba098404d8c17181a312ca1e8c0682cb4de428086f10dee09ec12c816504130bc41a581dd0411059602e81ff01e6140413d825902ca153435087d282cb222c1a480ab20f601740ff80f326f2140437a827b04b2152c1fd80e90d6e059411681e3223a06ec1d488911e510fee4458349013a01740ff93790a021bd4372825910fa1b0429d81bb1b8a004c0a0836380ba301c6228c490cde12121a4cbcf17160a0c5b942bf89a62e242be8832850b4de49a5935a84cb00e40358073044e013c93986d301d106560ca82f6845b152c52c41958a3a099436993d509e21bec12c86d104da152c248819503da08b40b281e301de03ec07e91ed018229c47388b910729065628e86d327aa1b4402e854b158a065414284e911223fe2142c1950da613c4248873501f63bba116c1f3030a060c08b82650a96096428e84911ed20bdc0b284f10da623e407c822c84cb0bdc074c25901d20d5c12c84f104c903a612c84f101d2099636b83b304121c0a074c2590a3a13c4368805d0a9609b415f8e271c463744074865f0cda19bc7108d9d03e633a425992b7050a0bcc06480cb1c5606242568a7281d3096419480e9143e24044af840b1eee0c2c4c640e9857e13c4372826504a607cc07442bf84b209d613a82bf12c60cfc49e42bf84ea2524a6f893884eb0d8c13a89c5069223d213ac93b05aa0d0c2b4426580ba1b4415f869104b21474248827504ca4edc562426580ba1a4415f854b0da21adc248851d09e2133c3ff8e8713b2401413283fa8833017456242bf80ba1a4434c82590a3a13c436884910a961bec51e8e8716ee1c6408b880723de08542f34275a9ce4272132c25304b2147402e849103063a1c38c811915890826104824b0dea036c36b86e513760afc0f981e9088621f493f82650bda09d426c932701de09ea13ac4cd0832334a132d27f1376017432f80db0d1e09d426c939b1fba0984132854e84eb01749818ab5156229ac5288a77156e15f401782751255110e4dd824b04120afc0f9805d0cbe1bd406d86d70a961b94248851d0e9e209c61984cf0d1e09842a794d30b3e110a2a7c0db01fe03bc15584851716026c60342bf80ba1bd406d86d70a961a4415f851d0e9e133e2cc87fe857f1bd402e86910d321b5c43e85ed057e3da432e848100e50afe06d80fd232a46741688e972695082612586f50dae1b9410489bb057e3f14316854f0afe4c0c36b80db09b203cc2218f6888074da46dd86610cde36f215fc05d01b603bc079827b06960b4412d8ac5057e100c4178bca857f096c445805d090a0afc1418de10cde37721a5c0db27350afe64d805d193e121412d866f111509ee5468a6b05062982104c2d301b60a7c35182ab264e08241568eb7001a4884006925b065200d402e827b1fce4daa13dc1d504c2227445784cf0e1a0cfc7b58ce91a56388c36685611e4d09865698b4d16062bfc5a38b4b0cc21e0a125c0db0dae1bec81580ef137601741a5824b01fe0afc9938bbb21b6098413d84210c861784076857520e9190e02e8421080a27ac1e78fe71d7e20a483a81f322190afe06d80ff0dae4e3c168424b80ba0b4c06d8339055614040f9876b1f72092c28f84250842142c86e931684970afc125434b937603bc1a582ab0dae1bec2ea80fd00e63da40f9850086971b5c7e080db01fe4f3406d86d70df6175407f8fc113760174077902b05a60ca49938bbb03aa098402c86951f7e08bc0f98f2f20fa41d4321834a95130aac2804a81807e48fa52ecc9f1942198464d42a1854232fa52ac57713e528e600d87f4943321f43e749f38bee1892467c10716e1073e4678ba303ca073c5d349d383024fc24dfcceb168526ce6038cf701462bfa2a7c5090d424eda074c54f01d1052e5208b0113660a0c0a58c9a93672c041418c6102c62b9a4ccc0ef26f1264e7288a4123260a6c0b18aee930b32bc14d8d3a92d72fdc3378bf292d338d43378e309187026c6204583a8b214243698b6d27aa4e449ee88c30bba1a0c3428fed0b06080c45e865b00160e4a461c6d328b21c3c28493dd272204245b6888f27aa2be42bf86fb03f203dc93e8ec12366230a47cd4590a121b4c9ea8a851835)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1740ff818d018a046402e812b03fe0634096804d006e00f41ed806e806f046402e812b03fe07b4346865f025a013479c818d045e10141058d77197a35e46838d6f1ad215942f49385229e1f9c0a387a31ab242fc3e593a70762126475c86bf006d082e02e8405084204642a583290416085c443890312321ac417191d908ee27ac488916f12aa3d5210bc05d04a216b403e85eb042d094671b821f1a59085e2b280311dc9082e7218e451c5a34c410f87e483db046402e812b0bea07fa096c11900ba04ac0ff818d04b61a340f691bf0416046460b8c071882312c606807d0ace1024096943e8417046402e812b03fe063412d868d013e03bc83a8f1f22e507b602e8c49013e390a0aac119197a410c6bd8eb9017a0a446ac9293280229e460d412b825600ec91090a902aa070e450835c82ab04ac9d481ed05d2085a095d3a90232060c10b812b1a9e027460b804d01de31b414982791af635540aa85e3015635ba0aac6a301de1bb2095d3a90306085c0b78143007606a402e90a9025605546da8d171b76162c2f582610ab6084c13a8c270c1a1d049c1821b01fa36720d4c39f0389055632f816f275204ac68b90a91b6a162c03e814300ba36ec125855b042619b46138daf087e43fc245840107620f542618da482574ea485481c300ba082c095865f0496055433786731c8601749d48183042e027462480ef087e327c88e829304f239547558de082ab197c0e1805d00fa393473686710ede38fc04e8c45087e122c75683d512d104ae10582070386017403e93a90306085c0a190a9050a393404e858b189209440d491ad0a62394c0aa840105ae101421f8487076216dc3ec87bb0ece1e0409542518ee61dbc39e877b025704ac16a825082ab162c175825110561dfc16c87dd02a90bae17382d50e8e055216bc05d21524ea420091830d3241c472142858416081c0e193a90306085c0b781432152098473687730eee1dbc39e87410ef6094416a812b0a5e09d48c0420b8386017403e93a90306085c0b790a9023234cc69b866f0ab617ac13082750c1a1f8c3b791cd0416056c07e8c0c84eb17ac0e8840108123b2c8c183b11c7e34c405c8dae84c342a40e8814302de09846d28e311a5a156c73682070ee61dbc3ee877b02aa0b9c128426183a217ac2b28ee6845b38e41498c92842f04646c98d59038601740ff8e01007642a46fd866f042e3bc43b5853b1bda1f9410391c31a4d085e700855b0cde17ac0a1816f1a4e162c05c815107621004765920c842b514c5b941ed83060bea0f4c18312e9071608c8107820e36ec7448bc482cb28d47e181c31f7104660e2825902ca085c10a81191e02256c4c390cf067651a208cc21705ca04640b283af093a287a0b2c217042a046419481e902ca287c4c580db01fe4674172925120da28aa0b2c21501b603fc077919d02c907a606d8215023203fc077919d24a209840b28a1f145214541168a1682cb085c0e281ed00ba07a4125824f02ca09d2130c217023207140f6805d03d21b94130824b049e09d66168379111509864c586e91455085e10b89b902ca098428e82751382251c06d80ef050a145c17583bd17690a160e28217128e05944e082751372085402e81e901fe4674175847b24a2100c37589c484eb04644de426182ca04640e2805d03d21af498c8e55137a36fc3328e57233a095a119c6d7084d05960e281ed03d203bc0798165264e0c5a10bc9b9053e08544ee896f138a433c0e28217023226f402e81e904be36246f086710225085e1308233053e085410b83f084c30b5c14f8119038a07b402e81e905ee0dec1308e011b2637ec9b1866f1b8e097c4b64233853e08541198217a19e03bc10b423385ae0a7c10a81c501d209d46f586f52055085610a8285136207141198285128e04640f480c712de097c5269496850b0ce410a8233050a256c19482e51ef62562142c119067208541198285033a0ca416a84cf0a6625f412f83070f16248c3c983608a670ce41948cca899f0ce410a82d506520c2c7bd8980850b0ca450f895f120226f4185897e846708540e281ed01de12cc43e8233050a4de429f873a846707140f680ef046607a41558164846707140f682150d7a08cc07784b395124d6a119c2150d7a07140f6826101de140413582332175085e0e281ed03d2059210ac51d092207140f68601042a085c07480ef23de0c5c2674217842a0714300851d092207a42a58533283e3bec8f783170026002c0d880830e5212cc27893d50e06210c179819500da05e41d28216896707140f681e905ee32cc4348c31013a2f5a125c4031c9e39343328db4842b071428e849103da07a410a831701de0592116c60101de47bc42094e6842b07140f6837b0c020bec17b82ab0a9e07140f6837b02320bdc15586010a3a12442a5853326b2411c0d8870f114a39bc63f4119838a07b402e81e90a9608b412584910a3a04642b484b3042a167c3958691132e0bea2cfc24b09221474116859f023115a608c824b0a3a124411685690b3f3bec17b80130016006c06d8c348ad307141168119049618040f683570556153e07791ef099f497428041198496124411681c503da01740f4837b0d2204640e2822d03da092c28e8491062e133c92e8a68899f07140f4805d045a07b41bd8691233a092c28e84910c02) (ReplayFast.packedGroup 6 0x3d407982ad025903ce07a80ef02aa00dc0f9805d0d5a00cc08c80f316222bbc5698b031696049c01693b908022a7c404905881e703d40778155006e07cc02e86ad023203cc0a1876b0236053c6a78bc51b76298c09387b681e703d407980ef02aa00dc35680350232040c91f8185001a44c4021811b02ce28d443082ab27ce0d8c44c889f11820cfc6b04167809203d414f80f301de055401b81f300ba1ab401a812702521da43b687710f42059c5288fc316e62fdc5f382af05564f9c13885630bd60dac77c869b11ce1004a268bf882cf01f405391cd1b75049e10d82071f720aac6ce411b80ba04646838d3718c62e6408d8d2c820707cc08181271a2d040e14f86ad0206059c1558fc3014e3ee2081c1190205059e02e81470ed21efc3b88159014e2fdc4b585631ce505665e28dbb1b3a01f410d91cc828f0124094940d040e36d207ac0ef02aa00dc0f986ad00660bcc0a18115030a05b40ca80f5025b3f0c7dc80a700662bbc1438b2c81eb03bc09680f303e6017401a803302324c9c135826d0d361aa407a8b11163a2bbc5698b4b040e00b40a393b920b22a7a07ac1f3023203d4081cd4f014e2eba07ac12d0092040c0f9805d01ea2fdc5f98bc512d6158c2f5858b040e500c9c187d70d6621aa07ac0ef025a012407981f300ba009c03e80f50802051c0478e4d1b761d242c58207234903d60f9805d0d5a416405380f4828f10047d793b9040e08749b58c26825b07cc0198d171606049e0538b98806f1ab4077850100da00dc076c1731e0d00de356815500ba01b4077850102323ae401b803502b200cc096816701da41f4093829f055e0ac40a3899302922e2c67d802727721004206840919de41d41e3868d0919051e02481290ed21d7c3b881470ad6463a0a3cb8b239e33ea093c22f05a600d4179826b128609b412986a7299a049c17b93c9253903b603680ef0a0203cc01a8159096642ec10782f30a8e1a9c3548253028e0d5c397949517920bdc21b93c901da41d20b3c1190d5a03bc75c821b043a41f407e8bfd0536301a0aac035137504b64c28c6282570ec479640d59dee4bd201ac0ef006a096408c8c6d01aa316c0e48b7281ab035401a8259006604640778c6d15de2dcc0d181d1193e02a42bd8c970d161e7c7cc40d584b201b406a942d0389035601a8259023231b4a318c7a806b096401a80d5034201b206ac0d5006a1af437280c304b2046412a81430256503c75593411e6605f4096815502ce197c0d488d3077210042dd884f0fb619dc3d082790eb64d4c6f041a980662cbc13c8b2c82cf539412c41559bda09e46ea412d9bf609e46ee412b84b209540a180d5006a21f40618119025621bc99b920b15263acc7ab86a108023b8c77b868920f60a7462b8855164622b2095c2590232072a01ac1670256035412c8033065209540a18035281e3ccc0be89d302d628446598e05165e2f5c6f687431bf6349c98c932d0abe219c2c585530b6d00d6095825904aa050c0b3815501860464280803726b63ae4096830f04ba05cc17b907d1ca22614372855d0092086ca01865f0069059e09581550186096478b834f01b603cc01a82550d16059c01b812d20ea02a414d8b8a82cf068c0be84408257055406182590232217c661812b035215ec18a8009001603cc76d862b1f5e16c40aa8259018604ac18a811910be330c2bd81a9001a03cc76d862b1dc63ebc01a854b061e22d46ff826f0a8e48dc12c8119198600cc2aa85d702cb32cc062415584b2071408c81cb281e030c17e80350cbe09540be8c59052608b46bd8e550ff62fea06ac0c304b20464248851d01aa12d4a078501062a14b40e540d58a3a124406182590066046401a80d5108247b47b2806d03961a2c296831528a20d2483d828301522bfa06ac2590a3a00cc08c815514663d9458f81a1249a236c0b5817d0d42132c1668327196603f406a415584b200d4019811900da072c89391250d1651443508283064e03f44d941478a2216e455c412b82320592062cbd7165e01be0538d92806f00cc57f8aef05362d3a019c033006e04645d78bd700de4ea401d90a9178a06a45f9805d17ee25ac0628b9902de488437e82e8818b156c2f58167040e162c9c187410c1501be01b803317ae04645c58291051e09dc5fd8b73179e02f475b806f03960962037cdcd0aee0314543403381de00dc0378033007642a42fd81e91cee14fc7e182fb06ba0964a089190806700dc0778b7302322e2c1a4829b17f61a8c0368033148e072a019c03701de0d245b98b8b05362fec019806f00da1a8c85d8be3171604645d782f31e3e0a7c1568bf31732293c2c59001043646ba036c11900d901be08c8189030601b66618418806f0464037805d025607fc0aa8189028e00dc0e1806d04120bea0e1c18904ca50020aac12b1332051c037806d8d4603bc12c8eb726c60054006806b00da422435e84ef2475051e08c806f00ba04ac0ff8037028e06240e182fa828f04ac431412d8232296a062d12708864d2a037c12b0232072c6618255031201bc6e685771ab620044cc406f82560464661825502ea06240e5806f0cfe22b4345865f006e21547fa8155039221642f78caf0dce33dc2ae821f0c7e24b2037c12b0232072c661825503122a1c43140378256046401b8cc3031a095201bc12b0232)) (q (ReplayFast.packedGroup 6 0x2d2a15dc7131169001e00382ba864f001c2c142a9800e0aa2192c0070a250c8e003884c8543001c15041fd800e07f2190c0070f190c7e00387e0862f001c5374315800e1772187c00722b1073e00381ce860f001c5544305800e297a161c00705850bd600382f485d7001c59242e3800e18ea16cc00711bd0b5e0038eae837b001c0de42cd800e15020b4c00702d101560038054857f001c43b42af800e0cb214ec00710910a4e00388728523001c249411d800e0472147c0071de90a1e0039428850b001c6fe4283800e2be213dc0071d2909e60038ebc84ef001c7d84275800e244a137c00729110806003820084db001c645426b800e2baa132c0071e790986003942684bf001c65f425d800e422a12cc00711c5074e00381d284a3001c7a3422d800e4ef2110c0072701086e0039372842f001c7474215800e39a2109c0072271083e00392e08417001c8f04209800e4622103c00723f5081600390548407001c7ce41ff800e3ed20fdc0071d4107ce0038ea283e3001c70641ed800e2f720f0c0071c350766003820283af001c64641d1800e2a8207bc00701ed072e00383228393001c19041c5800e34320e1c007159107060038b588357001c19241a9800e0c7a0d3c0071abd06860038adc832b001c5ef4171800e38520b6c0071c2d059e0038de882bf001c59c4159800e38720aac0071b3105460038e06829f0cbc4c3414b800e23820a4ce61011a1e720a3c1db1635023e0478007028e1c2c5ec414783ca1e3a047c08f1b5207645f5402d800e00b46c3412d9ade07345f74129800e0e82093c6db03c5048e9f68a1e82370fe42884119800e383c6b581c719e1041600381fa8207001c8ad405b875a136402d85a081eb180c0f140f3800e12da077c00722be187a076c0ed01de0edc58881c1163903be6d281c11ad103b66d781c11add0016003800481d3001c10240e1800e339a062c353097102fe00381af016a422a05cc685278902de1d88308816b15c4400408f800e3862037c00722bd01b62a581e280bb19f49a7848680931e944558477116d00de0038a6703c2079451d403580824e32019c00703ad00b60168d7703ca2eba016c1cd16f900ae00388ce804f13c406640118a9621f411382be800f03bc019815500ba00440f9802b000e2d2c0538dba800f00ac01a803700de055400880f503e60174013876b24421bb401680250d46029c08c81051a9e31ec5318da51a2e362403e8eb506d6012405b8006804f03d40f9805d0232050c0c2808f005a009c0538d4f14c6345c0368eb4805b0174019811916222bbc58e8b03153e081c01693b8811f061408a80f50afe07cc0198119011e2c445778b1d16062d1c2f58207005a156c33793b901721004025408f822a03d42bf8d0b030a050c98181f30066046401380a71a9e36d468b807d0b16476c1098dbd184e01b404780a9080236bc1ca8399088a0f440ca8511076641aa036c1191a9e01743a487450e7a1dbc0a381590356097ca258d88805700d40aa801103e6017403782d3006e00cc08c8ad3175e2fdc5e28b990bd6053c036818512d62fcc2ad858b005602e40a88f0317cd01b60aa801103e62f140198ad3006a2e640a7805d17ee00dc03780f505a61dac7888be700562fca01ac03700de055400880f502da1d82014c3b91ae500460aa805d00de00dc019811900da00446bd8b4f19fe2fec2808e5501da34ec22a814903e2313407e907c802301b4037801104f600a401a80b5195d00d6014806d002209ec0378035016b05cc74586f705f500d6690828318c500a60aa8011069201740918035016a4adc07e8b53017e00a436f885c817f00cc04d8afe816b01740198119016a32f457f8cfb19aa086c0248305054a069a05ac02903e2217201ac01100de00cc0a18f11029500a608c90488023055402e806f006a00cc08c944b26c60ab41588029197a2e2c57f8cfb19d232bc0138011043615f49dc840d19dd00a6037803526c60ac4156944b02aa0174019811900522c445698b4b16762c0c008802f043615f454f93b880530464037803526c60ab46528eb7016a0ac414f944b02aa01b402e80291a0e34dc5cc8567002215c42be8d331a5a058c206823480231a8c7fd944b0a963b4c36086f501d21d3c0089390805300a40aa805d023201240a480bf1aee2fdc713807d043604a43b487710a6e1ce205fc149009200a40aa806f0ace216c79387630a6a162c39f8f1f023235cc03e8bf280df00d44dd805d00de00cc08c80bf00da03146368aef18b6327c5b9815f0ace3cac11a80a9013610048b98bfd21b203f46508221191d031603780bf00660a3c0708afe817f01bc0f980c5006e01bc07980f50dde15d40f980351da64d2c9b18eb70de614747ea80bf02e20b3c01980fd1ed103d60f9803301e903ce0f9803301e603d65a78dbf014e2fea079c03501e63aac926906726c503ce0f980c58eb60314053803303522bba062cc7b04f23622037c037006638140aa806f03e60312037cbd700ba38040198b2f0232356401a937919be4d8c75b85670036003403680a9013645cc61880fd1bd601bc0b082351e56100411090d91c0501be1bd8f39160d00de01a89bb006e00cc0378b2f052603bc577406f806e03bc10a946b03e603cc149806e81e7029c63d403782aa00dc0f986ad01de) (ReplayFast.packedGroup 6 0x22f42bc8cf520d6080a0a6c0931f82086c098c4ad0d81024e279943880bb3f047918308809312442e28ec8806b0064061801100ba05447f9803506ba1bf426d82d300fe012428f8f2f0c3e04c40a680931f7a08dc8e584331359024e5138a1b141e11dc84f8093073905364938a45125d04c646488a7111a22fc9ae8d1c80ff053403f4049a1c2054402482d9153e2d3c30e829725062bfa024c9eb167e2d3c24d89a513f2246c16489f0806b004402e8ff321ca16fc01a939d05c6273c098868905861014024814d15fe0a5c5a7414d80ce0542024c0490fd22d0a098c54b01d2041430b8a9503763c5c179814d009209b202ec4f30baa0d72008cec100224cdc2a3813d0c3e48b42bb92df10fa439432f8227073e06ec1928105266a19fc3448151036e001c5a0805d14850046760887d21ca4b7c0ec81bb073e14ec09e857d0ae214fc11380111cb60c6411986f701e2076400c899b0dca197c6fc8ab1146e4c1459888d315550046760839f0a7604f42be8571044e4b7c35680c302621b5c378801100e6069443f932d02a10e7e11392df10fa1ab476080c30d824d2c2a3813d0a962e24098c13105e601cc0d28f7510fe4cf43f6806311890e561f48150823b0d6408e4315a94e0882186c6591c890a8e1fa906902a108962d785a90469067e12f81050af6188a0a8c19f12e624544ce8315061a0064112832b067a059c0a8835505ed067e186899d0546067c4f1801913c10c364ef8915133a276c273830d266213fa1b2c989200d0d261959422861b25341868315833e278a186c9db1cc61f343cd8f310e26267448a8fdf12e50a3e231842d1ee6401a0cfc99d0692067c4ce89db051e0c541ca419f933a276c3088973067e0d943c887990f123e2427392ed200e14ac73089df08ca13ec4e689d5061a24540cf8f2e86f7031c1728b28851f267414789e085cf0b941bd428f8546276c374828f068a23da147c2e725420a3c1b34395929a0b542738839069308ec48a43278a2a0b2218ac9db062a275c28a82c912290c567fb80db0dae152c4ed874f00b20b5c4aa8095122a10c44ea42d78a3a03da164c34509ba399411d84a285470a8c4ed89e305de2454157c345047642d2151cf4d129a3f2448a429b906a3882147c23b11ed08f61a781ca841b411c8ff914684030b6c41c41b38d0e06ca0fcc135026e0be20ebc1f903ad02fe05f80ac83f30a6c0ac41e19a660ee469641d582aa029c0ca41bd84fa37620dbc8a700ba05b416c80e1032a442c0f041b383e2057c1db8170817f0a5c14a8ca2815b33fc070829918b501760fc92cc80334f5c02e80190da602fc2eb8703015a152c0d9828316da06dc07e810504be060c33e886c836f006436980bf0bae1bec2a5805d03660a0c27486b507664d8c3228703015a37140dd90e50436060c7b441b3815a06ca02ec0190da602fc2eb86fb015a152c41f939120be0a8c34886970e1e1c4481e81e300ba06ce3ba814a80bb143c12880fd01f639c402e40bf815a152c00c86d3017e0bcc0d986fb037a06dc9c8905f0d221a5c3878f5904a21d2c54a41b780321b4c2a580bf05e606cc37d8f4d015a19140db903d017e23a417941bd99c6052a0dbc3151dd20a3a0d9c6f50b96288454240bf8a9600648308a030cf602b4074854b00324184501888f0a9a19ec36986ff19b202b40de8201017e0a3a056c0ad0032152c50a82c90da61bec06d83551e62507c1e188e9228e14340ea86850afa516c1f4411d8a7211c466b40ad80321b4c2a58a150e060bcc129800506624f5c9894073834a0bcc0b3401980e6006405693d7259902b603984f11426031c00c84db0da602b44c38f4d207e256c19c8756815b02b400c807309e2284c06381d705fa0e5449781b3055d02b6056807309e613c408e862f13e2276c50984df140d0476039801909e613c441f92cd13e2276c5098377018e07c487081d6815b131c0564073898e01cc056d48f0c9a143c9c880fd08a101ce056945906724f5c00c84f309e206dc0398331072901ce2788019015a417ca2c8339023a01cc32f89ff0126249a0dbcf0d03f249d2056d3d7003213cc27884db036e3c340fc852b0f9a121c3cd817108b6031c1729423015a33220dbc50927ae006427884c5072a08340db8981055e249a0dbc01927ae13c41ca8331098a1424106814b045e06da106c363037107e619589810c220cac1a4897680e7145493a4019a7ae0064989800480330064039851f05ad01ce2a58019121613cc22b80728033152c50084f309e2131c0fc887d0dee083419386852722417c12880190479083630e867d041907e62a58a0109e61b4c0fc83270c3a187c9428b6d1086143c07e805c864f13cc348915d062a232c0ab860104bd07e62a58a010d16094c193835503f101ce03984f309e24ae40b88e2d0c2226c41bb89a480e713cc039915d0bae1be4136407389e6094c44e807316850e56262851f0c3e0b5c1b18efb04be076434288451166417a150c61705410dee12783450c660d9c391879909f242f21b5c36b020a295407443799c7607421b5cdad281e0dac1bc851b077d0de66d6940f06d6121476b436b84be3d0c4299336869752841a9834b04410d8e87280f686c30fcc8bd43499d060a64807433b9d260762197c10d02050cb62088cf304bd0ca65fb8c490136))) (q (q (ReplayFast.packedGroup 6 0x158c4bd90030736226c41882831085158e15787110e1e143c8a3809112de20842a489870ac6078c141889a8ac7192c8b88881090208ec7c045098c5e19341138dc10506225a0eec2af12de093ca0f8f310a121c3c0ee454f865e34ba157c96f055e261a2a0c76b23d64b7c89542af931e264417782af11fd0f9e1d3806907cd07764c3847b228e4674317865f0cea03dc302825f03b249f40ee825a8a730fd427f45378b46126c2eb84771022532c0ce4071901a136403883c88a6b3cbc0ce4533833a13a428945318c3e0672297c57d072d14b64c180048a0b141407b42d5930e14b416d80d105aa3d8c4c1822b132200644c786c925ee1f244c0851712ee187c1bf83f1084114b64c382d50a5a14bc7e488fe8a5f00644c7452d930e3ddc4c8451580320672289c481065e0f92281c2530339115e197844e85ab067423d824f135e0d9213fc49b048b0d441978150833b09fc4af819d143e26f451582e505aa262c1a7824512660d141578d9d1bd628a4178825a85ab26f4172819d145609fc4af86e906561c3419f8a291fb6059c17888c684ff06744de8a1f145608ae1a186cf05aa139c7bb880f04fe437a0cec19d06aa257c1a98457131507760b581dc833b144c50f850308ca11c411591470a9206744c589f5143e26f407982e50656282c8ec8097012a255450b4503833a262c2818513848a26f2281c9bd143e401c3e6879b069102be12180ae845706744c589bd0456257a22bc9bd04570c2c50f419d8e263cc44af8221033a39ec31789bd05b6034450f84e7048a24cc29183410f22115c4688779014608aa27fc32f08950c5e18c83168817094c20544fb88fe191a0a6c10d029913e678d815489eb068c28141ff83fe1c5a06bcf4d01ad106e26e841a8237147c08d448b892e28e215dc20f0575100e282840287630ec424544f3876213d21c8c3b107210e5e1d8839687270ec41c943ed876217920a8c3ed02a10f961f2815087cf0f9c0a84387870e054223ec47d02a11206240815087a70f4c0a843d587aa05421bfc37f02a10e0e1c1815087af0f5c0a843cd879a05421e4c3c902a10f161e2815089df17640a844e98baa054226fc5c902a1133e2e08150870b0e140a84381870205421c4c38902a112de2e68150896b174c0a843cf879e05421f1c3e302a10f761ee815087970f2c0a843db87b605421f0c3e102a10f461e8815087bf0f7c0a843d987b20542259c4ef02a10e9e1d38150874b0e940a8435189e60542142c28503560d4472d44b1924233f222dc45b1685128e52081639c92058c512449d899a4a4224dc5db02a10cee90e833a89272f8c9958c36891b19c43318d90890f1b7426c448585624aaa20eccdf052a322202aca6900aa52b2201c50b00921072076c0ed00090ed658583b507762c221dbcd6b1aca0edc58643e987d20544242848708062c5a243c3b507762c52242c3e902a2369c58c83b71b41051e0a38004825b00b4345812c8907105c97a4463949605c20e3c05d1db2421208cc00502320fa40a88b0b038e26fa22dce3f077238b2203ce4d16960ee471a4323813612c201bc1a3006d099e002826706460edc67681c71ac90c8e57d800484cf272c00241db866200120a3c14703b62192103c323040d00ee36d803b0036099c0f4837c827f3e5c828902901c500c63438d5917ae37b46c98e031bee00c4203813e88af0d7450f445580de2e0401541d78c5200ca056c0ad017e075a221cb7503dd07567b48f7f03de0c4c220827d03aa057a220cb2d1b12029c5e743138626333212ed4a1293e0974820864d26d61ff2219c9b91fe2251a0fbc4f10a3a1b443818a9503ed0af618c8500856704ec15982bd14d110b65a283b71c5d0be606d94b505f1109e419815088371454808441995ca30e41dc8c4483c30784581440985f60ba49968b2e8807367c1dc8da687e70a046ec41c1814602a40e043eb87d605421f8c48302a10936127824c8243020c0048120878f1dac07443c3a6d603321dfc0e90aee0ef216cc89108a106ce0d982d8877b03a4934810480d301a40a843af818603da1d1c1f508410e861aa80bd04e24c9c73c87371dc2411a1cfc05d1e5d0d7675d9006865f0e8c0a841b19b8620540d88dc4863f017430f42a7a792054213fc0d10f821f143c28f97054e09fc53d430b85b60c2a18bc1af035a26a2184c12320162472164c10b0587002400980570971001e00381cf170a0ed41dd86af167908ce35e86aa829b17dc3e78f7f0016006c226407f80ba053403f837f0706187c07980e904a606de066803505f60c7a03fc05d0c3e05340798f2f008203a40ec8c5520c60e5c12983f90c02129c4aa80d9069601fc18b8319097201646279005088e3fa4347414d829a0c24079414d80ba187c0a6837f1e5e06dc34788b10c9106de2ea86bc829b147c0a6830901ed05361bf80190d790176a078233036e08cc20d86150af2105c0a6940f058601bc164835d065e2e241f780f70082024c340805c86bb1f4408142c9846615e4a07806f0cfe0b244988102859308cc20b940f0206266c964820285871a24037426d984e027c6d74233a81e00ca113c72b16d9053667a814d082e0954074414d99ea053401981b7882600cc20d8ef7179629240e8414d99ea040c45e857919ea043407587d100160fbc38a831d029a) (ReplayFast.packedGroup 6 0x34c45a18d6f17de3914a1e8cf68127032c248801d0a8e152c89284a9095a1b5480f8955075a313a00ec5470a760074360851b084212b407b401d803a108202dc2931be90076049805b0b1e164c36185470386152c2a285d10b22137c00e819d0a76147c074818b031a04c40ec8c5501ee180423c81ad0a1601041cb8955094e3cdc06e8cb308b904c6002836b08be05a2049c05b0b1e151c0e1854b0a8a174426f801d033a14eca0784030302061408a81a1072e315465980f307f2129c40290da80b704c4a0781c3022a100c00e819d0a76147c45e84231fde03cc1fc809300b6166c2cb859902e6129c1cb80cd267e0f640e0936b10d907060f3817d035649ac00c8cb30412443c6fd41738a96313a02dc1310386100c28f842307f203cc00e854b03ba05ac5ed817300b5024e2a2853b0daa024c380817d0306097c436936b1e6e0dba0b9c19d0a8a14ec2a58b890b2e1b8417b8cb3026738046538df68263070c099851f003a151c29d854b015a04c472d927d0dc23d342118fef0382142c32c8bdb00b504ce2a381330b3607740b983208387007412d81c283db01041f683d721b60dfc9cb405b808214ec2d0805b03d900762a38d3f003a16fc83985c304aa4b3c056820324fa0bd42a2853b0a9610840ec807f0082500418b401d803a1a3a0f6c3a512aa0e5a0e0c4210026006c1fc8d970fbd007669f8421108a076402e82530a8e151429d854b0262007477581c10cb641cc17a80ad04c601fc02094010aad04c62a3853b043604c410141c19a7e1084422853b0382024c2788041269602b20e0c5ed1f8207041bf41c3878e10820e0c0b701e506866f8848d1be6362a0bbcc3f1876198461e40ab80724fa203dc65f04b5019e033807a814b093c11f8904813f114c0ce847908ce11cc23d81a102ee02ac052809f0382198c33381c317e217d45df41c388ae070c12d8bbd147e15bc451883b123d070e0a181ed177a0f6c25a8187177204140e18b7883db050ca72817503d606345ca8ba90b1a467a0e0c09f014a07b45e0825b02fe06245c3828917a902ae229819d034205dc23981c116c202ac612825b29ca05fc0a1818d180a310c3368561188e08d40f58bb2838306743318c49033a199c335845308f206840bb84730382096c61341c18286070461083db030e12d460e810517fe070e4f98cc68383050c0ce94e502ea05fc0f5818d1766300c5ae84cd181506860ce8453038202a405182b511f6096ca7286630cce2d7c5ae81f503162d441448b5682ef06740d081c30cc6199c0bb809f071a2b3c566825b29ca07d40c58abf05122b1a0bbc19d0cce198c3f7847315b62aec5708adf04b653940f581f502ee050c2328ad515ae133610f815c83872b4404f8ae28343070c04f81a088cb2b0404f8ad8885f094c90e88511e910f96466848906a20cbc62743a19e86274499b426785c2251208cc11904ce0e521cec3a502a10dde32f94e486e311e422d436b866226b21b4c19d07d611e4466845a865b092c348819c861f207c238881c85db11b423b89a085ab13bc0ce42498656229a121cbc7117107763348693033906e60d48018819f1ad42569008815f13a40ce4019815e0064031889a815f02bc00c889a815f25bc1768987015e077452286d71302033c09f80db0e9e1194197897a827f139c12482ed200e0d743e287cd06723e5c3a994c9208a2082067c24905da11dc4088f6306ba1f3406783390ea60dc407f4019815e04fc00c81dd05e206e44b2851f01e60b54121897085ab00640ce81b911ea08fc09f896501e6030c28f89871cc61f1c3f987c508f618cc218867512ce18141fa8fef02ae287423e41b9837203cc05781dd0a3e00640ce824f130e11ec178824305ca52c41ae4243a28e0e8482941b9827e25da096c50701ed0066057812d027e25dc00c89871e5e0cb44c8412d827e02bc16a801912ee0b5402e851f015e07742eb86d7025a0d441f883e5203e0e5426681b913062c4c187412d83ba0b544c388110f9a1d4c23b896f1322090c7c08091025a206c853832d92f610c447f412d930e20443e6875304864b4c7c0879b08ee017428f8425084233cc19680db025a4f3a16ac0af03ba067412389871cc61f343a982d506d60ecc1b4849a86d70b540ce89871cc61f343a98247015e0d441b4d2d303ca001216ac13f12ee06744c38e630f8e1fcc3e6875308f6139c12380af03ba0bc46d986750b4618bc16a8991076640dc318835112f601949a883f5245d0b560ce8247130e11ec2738db30b4604fc4bb80af03ba0bc416a8ed529ca0daa16ac19d130e398c3e68753015e07741a8806526a202448a3413f815e04fc1a8849b07660772157c0c323d904fe4b7846d00ca13ac05789871f661f1415783771302147427882e5027d0abe4b782e51a450a0e36b83510e0502be05781dd927a0b544b740af92de0abc8a38091130e02bc0ee828300ba090c4c782ef073a1d443cb898306d10e764b782af1f020fc42a7897b08ca2084058889b00c213bc1ca428383ba0abc0578987228e0244079861f1e5e030c28f84e712de263c4bd82ef08ca1a7480384bf0f820e743d783f125ae10ba0eec987033a398c3e387f303b902be4bb82af1e620abc2a4898712de139c8a38091015e3ecc3e387f303ba067423887cd0ea620843e087af0a12)) (q (ReplayFast.packedGroup 6 0xc404b836f017a025407884971df6072466e81ff091600bc052813304b606dc09bc0350d7904ce07f802f0062025c078836f0916025424b8efb017a07fc66e81c9014a496c0ea80e8814b1c5404b836f017a02940748127a66e080a052c715012e0dbc05e826f012208bc8c58253033a049c03085f51b964fa419781330bf2171c05241338892114c05887510f8e40644dc82e51c0237ec3308e02824f094c0ce809706de02f424b811d03160294101870501ce1bc41b494d306e20cba08ec10d014a17442e386fd032e40dc382814105960da2052c6bd040502166f583011ab101665e280a91639011e76682ff088100c607f936b019a00be07880ff0122124406480cb0a9616240238031091220a45f7808519ee118c017811d1c8a0164082888528c90166710819d04b6050c02c80a4823b513432c87131cf211ac1048018814b38840b8862f18a619040f993a703162d0c71f8e410f72390c0f58d6e80b305c42ac83731cb239143ae876f1cba35bc02c81bc810b20a4244819d014a0214a7280cf822e096a042c4891de202140c0817f02420e52052c1711b5e519414d80a5047e42a4481890926ca3702042cef10912067424884ad094e012ca618085019e459c0c28181000a3b34a32811d0341033e6db817d02fe05ac4e9813302a22bd46594085a89a43bc39386588063011c06480ff0a96032c2c4849101e200c425684a7010a2db4049804b019e1dac42284ef054204c409b8165200a136417b86e1024d05961d283c5246d04de27789fb03321a5c2ce911f078a4afc0f1413192ba0f244f68696819f152c2c4820300b205cc082867f0d12094c9fc925b2932252c17d84a31c0635646938bd723ba2cba042c5810af207641018059810628bc77d4031808e032407f854b019616240788085006214ec29f85cb0ae246642e7857509923bb417d82cf05e900c62a58491012600c40418efb06de42dc0d7830500b240bc4e48715200a170c35d939d040500c60b986870cf61a24502826b020a13bc0c290a9036600c408e9464810b0324065849101e203fc0678085012735342718102810b03fc07880c90196152c06780470922024c76d8131009a496c442895527d2094c08280850966060c8f78f8b1ab607dc83541318192152c0658589024212cc7c583eb00b20e944aa81e3010a1a848f741219112116c2368460812703fc2a580cf0b1212440b98083110a3bec1b790b7035e0c1402c89c90e2a4014839912b0966024c444840a819f1244016861d025e496c0498f8b0a821adc0ec840906de01641f5409389e21024259402d89c6040c2bd802c808f152c07880ff0126011c403838b0c3641bc210895507e201340678409025e00cc090802c825f094c08b80e8819f15d417140478126032407f854b0196162424880f116da04dc0b9804701061fd477d836f095a129c0d78f37088e033c2c883ef03c61a9c0e440cfa69a1a3c0f3840f205e080a023c0cb012603fc064854b026e05cc5b684010b12124407880cf026247cc89584b3116641bc212842112aa0fdc0238057009a1fd477d81c9025e0b8c0748253081104be0b9865f1de213d40a181650a8e16142e18e5b03c20a7c09787690f7e183c20341658a9619740f186911e2e06140b2417384be00b40ec82531de104de30f8d4d1efe040a098c0930a96032c064849101e203fc2548f3712aa30d408d901f20de094473a8324819f152c26484d31f1626d434f90050daa2e349794093819203fc2a580cb0b1212440788093026e04c406784d302e63e2c4da900507ee3b6c21241738cb206741bf84790762248472240cf8192152c06585890262124426c8f3712aa021406784ad06fe0ec440594bd0111033e248811b0a963e2c80f906f074241ac1d883a5019d04c60ce854b09e2129c2598479076204c480f916112aa013422d4137833a03242a580cb0b1204dc0b984b308f20ec4490830c82e70e2c2a584911e6e4b748378954826f0e2c2a584c909a64b748cc906f084225541d8804d07d5024e06480ff0a96032c2c4849101e2024c7dd8c530e6a1ccc1c584c925ba22ca049c0c901fe152c0658589092203c429d86dd18a61664877874f09660ec4044c01d0a8a14ec312819d02620dfc20080890b2a166c6db81f503d611e471f8bef19ee08946b740898262129c00e85450a7606741bf80cb092202242c8858f01ba11e4049880d28c9024e9f49464811304c4253801d0a8a14ec312819d06fe104c04980cb0922152c09b895502e636dc0fa81eb011203f423c93e91c4238fc722817119ee35bc3dc8b4282e706742cc817305ee11e47238171090a0fca0b9c19d08f2391c0b8828d1bed05a66598dc71c0a0a040b34137833a152c00983ad026e165c40684d9100a32cc17b8dfb165e0eec6fb41378b421b8423c8cb3026b0bdc6fb41318126032c28d8491003a151c2a5841f28aa407ca418f8b07ea255426484b3026204d45ed8137033a19643988169088653c406b831905ee29a20b4c285003249f423c8208826f007430f867f1bbe052a09ac547026a07e409b8ef3064104c628d80931f1612cca2a8499003a151429d84010b2a163c06e8169033a18941f68131028642a423c908319ed05a62c7861f01de170c5b7413181ba067423c946481bb1a240ce862507da11e40fa81eb031a) (q (ReplayFast.packedGroup 6 0xc407c851f01b2134405380bd14fa255401f80391ed2080c35e80110fea040a008c253002102f628f800b20de407c34583f101734fa47b440a78006132c01880f901b2135c26a84d10082017418f8c4f00be046c99183f104a24fa47b481e704a61a34042c2f914d1017e28f800309ae135426884cb084222f4020811b0392313c77d810903b1015e084871d03b100de07c8002805b13a424082448043126c1f54003800a00dc07880ff0042002c006803f007200b466e8041000614345358a51060e28dc55581c903be02a4053856d24722ab4541829f03d602e45988ab700be36345588f3914e9000e07f80f10042002c006803f007200dc0168041001200bc0018085017a015c4948511205e1c5410b8203266e1b0435e812f0069015e02b8297023a1af43fa80ea823b2fec5a780a91c8d03ae01a8253290d02f601080ff01e2002c006803f007200dc0168009005e1114a268e0b205e1c5404c8203087e1af43608f95006902d63048058810b026404281c90e2a080c0eb81af033a00c41df86bd04b604742e886f70de2534c02c408583ae06bc0ce902f1252016404280b5205a1bcc1ff90c8810b015c0ce8059278203a412d818b0115015e5c58aff015233da001c03701e203fc010800b001a00fc01c802d19ba0bf40208009005e06a40e582050d52143c0ec886f1db6041408180310132015c76e93c104b615649038143053e040c0428003055a022c67f828d19bd022e14488788007022c5818aff1676000c5a3408b817a33e467e8cef195e087c8ed8b8b0116379a05ec2971cae363469d4085997a0a5c6bd405986e20e5202bc1d9152a0c948b8402d803214b4002802d00ae09c42a38efb04f6076492482530d12092477684a280af006477d8047808e3b3a01bc021007200fc020800b001200c401780f101fe00dc0ec81030c321884002809907ea107c21f8c5300ae00b402c8510805b0064993802c80b3498c108820280af03fc0108009001600bc020803f007203c401b809907ea107c21f843d020a0764081861f04b6188430c8031039608144e48133209900de01b918b00de0c4c3108005231617dc0188dc501320fd44e48547266e075414b8269205d00de21283f50131008607880ff000a047c041802109c603ac01b8378804303fc078802f0042021400c811f00b205640ad80571fde4dac18a88850cb22fe45a680a91c89015e0ad815900b203fc078802f0042021400c811f000a059402b936b017a11f421f8de30a5e0a0472b4057810a00640b280310b1230d444283150762015c9e283d31c52049c7298b4d1a72393c86a81e70ab6162c6f18cfd054a3c9a0b2c8b321aa07220b1ccc71c6d056e07f803101e200bc0108085003213ec1e1415980b203fc078802f0042021400c811f035e00c4061862f0efa049c0f3815908423fbc1ba936b110a048c347857300fd048e48e841b0245056601790d501fe03c40178021023e021400c805902b218bc09381e7039222cc2be820282b3114c04280190c5e1df406190d5039222cc1ba839708fa0fc418441338a1a1c5409983ee824f03a4196933f0aea072445e84291165016607f80f1005e00840428019023e00140f5861f0c420aec0ce812702b2056c31793651b5e11e423d805927da0f3c361415b83d607bc6668a831dc60c7413e8d8882b3093c9da41278042187c0ce862101fe03c4017808500320aec08f81eb006200140938bc517c62fe41ad823f278a242423d8bee824f187c31081eb03de00640d780f102b20fd42c489c9017a151c0934159a6d619644428dbd014e2d3208fc02101fe03c40178085003243540d440a58ac208d2049d3e908f9021617e808503a2024c0ca82fd080209840d387eb267e0a740ac810503b2047c070408585fa10040428be3014a35840e683031ba21fac99f8e2b020a0764674811f8ad6187c0bd8234814b2a94049c0831df5021617e8085010643540168efa810b0bfc18090d51aa900c6087810d041e00641308031008f0c0417f8d548063043c086820f00323b3c1304021805e0084066402d951a0bfc5524021805a029407f8031012e00bc07880c30042125c05e81a9003209840238093020a13e40b7818302b602141af828d120e1fb44844093812606a400c82611306094c0bf8162812706a400c82611306045c08281d91b9605d404288f1058e32ca023c1a9003209844c1804704a60674049853d0a7e045c0ec92f50ade047c466843f087210f41f5851109921cd438c409383520064130804721c606a400c82611306094c049818102c5024e0d4801904c2260c12980950126058e76e81d8823f082423c8394812706a400c82611306094c0ce817d02d602141638cb3206e0da4264835107ca0dc2016c0a501fe00c4078925b02c6162424b811f005a024a0b1c10b0212127c10781d9045e096c00c868b04b20594344816282cb083c00c881f1032205c18781fb067a0d7208fc0a5005e02f413581a904b6006401a826105d20bec04240a581fe00c404a8097005e03c41b78497091602f477d81ff19ba072438a80a520b2110c27a811f02ca4e747789207065905960ce8443021a045c64e83a902660cb49e2859b0b2e136416881410b8e0d440c1837082830bdc6598dee8267174426f84f321b5047e8998cbb023e170c64e40a581fe) (ReplayFast.packedGroup 6 0x1261c98391001646e2021c00301d100de26f839c805f36dc0ce402382da19bc0aa4003800600bc01b802f0006010c2c08d0b00923b742c080431a1603dc001802f0c2e07d48c6810900861604685905900a6012c259876b0092008c036c0d91ed1008e0258d0b00d20f24011803522de03ec26c887b026100de2c080430096342c3b5804909de3b7200ec01d033900be017810900861604685800320b2014c02584b30ed6012401b884503ce06040b5806d01064824197802311ae313a041c19d091220a41ce8b431f760382036c4b300da12240a884d5019a03da036c58900a7032407b4037805e000c2c080431a16012412f80370026014c04b8f6880a742dc07b8efb23aa00d201bc25f005e000c82c85810086342c08480f700da2552017c00320b21604021804b0966342c3b58049021205fc0c3816f03d2460c03483c904be077407b85fd0e0a25540648701010e06b40418e9b27ca112c4ca80370cb232cc39582c68007000c079401d8cb2092a001c0031d820dfc2538053002616040218d0b0092042453e802f01fa007420783b10a220eac23a808509b10076029819d00063b041bf8479094e12b42c080431a161dac0248109016a0fd41fb8413003a02e44068b4310da3eec0c080e08173067443d8b891c863a348b08e411c8902d60848c5503ea1864436818703d22034380808918aa043c28840858d4a02d2029c00301e63b0406c861f0ed6094c7978003094e097c2c080431a1601247b4818700a6013c008803b081e1a6201dc4d90a2247543d98084800716040218d0b0ed6042407b8003072e255401d82530c3e097c04180b88077010c001803b27d227f40ce40d981f2033201dc0430b02342c08480f700060e5c25389550092105c9f4803b09aa135c06c83f90212079c43840d98212036201dc1090086160468580f700060e5c4aa84170076042402185811a1603dc001839701b3255412f806d81063da201dc1e7019a4c8a001c0430b02342c08480f7018601241ba837f267e4e5c06c819d00760f4420b840f07a60f1423e851109b2000c00286a50e524d0405a8e9d02460a046f1403b8086160468580f706fe4e5c06c803b03ea01b4080410f8d4a2e82080c0430b02342c07b837f272e21b4066c0fd000501b60ce876b0b020124084818707b20f2477b84d90d4a02d46db403b80861604685810901ee0dfc9cb80d9033a03341b1876b0092315400e806d1fde22f41fb810102fe061c0b783c9007605045c483d909b104060ce80cd0202060424d923f04be08cc7498cb3034104060ce949526d6027c5a180e1864605da06cc76b04a6187c1f884ef0d3101b600e842307ee01b205ec481033902ee1a98018816b3a1c2cb81e2814f026c053828101fa30a2053c09b01fa30ba049c395076a0eda042c6a529cd00de0868227138e51f201ac03500320214086800309ae135426884cb012600dc01f8efd189e06b4a72802a806f024c01b80350032527c042810d014e000c26b84d509a2132c05a8c4f190a06b49038f05006502d6049819d006e00d400c949f010a029c0208039017602d488b40bb810a00dc01c8f690082024c01a8019293e03c4053800301b6135426884cb01763f6482d826f06d2432412d818b057d02ee08084370c1210941b44093806e03c4042810d014e000c06c80db021e3da405d803f012502ee30986851909024e268800b01961fd40f58253026e03a415f825305e500d600180f905fa0214053800301b6135404980350239024e17e8f87012500d600184d109aa0364053808505fa03c408f803501b602ec08d865b213a38f412d800b0856079c0a180bd27d20f5409080e105fe2f8c6748e271da2387a070c0e103e20aa46634121979e33546f08ed11ba902f605e800482370bf4053800309aa1344078811b0109047e086810f1ed20474342811a823b1804225411b9d023bea087c03927d2120430940358006029c04280f10069024e09480eb05fe047201ac5f71b8a036406d80bb09ae135426884cb0c023bec0da94f10896002c0f5842b006a024c7b440858006036c1028943010a0062053c00301b6017c05382050031029e02f800305fa1294042c04704c1017e00180d92886004485b800301b2036c05d84d709aa134426580f10a2210ac01a805f014e124c08d81e703d6094c09c80850d060b8c39a810f080a12bc0a98893110e0d3445d410f8e0a12bc534408589aa132c08787050109046e12a811b00660604a07810e82371a24811810f82420faa053c03900d6372c129817f0d0200cc7ad8a6880bf00d40868829091205c47108bef1bb2310417f809b00322d0c01c8c4f29ca06b201ac10d02523da4075811d00720bfc627801908aa06b2008c00301b2036c05d84d10022043c07c805f14fa2554020803f0072129444a82050a8e147c20080c31ed2527c3fa947d03d6108405383f104a60b8c01a8408814f096c25883b10286331c0918e3680bf046c21593228023001400180f90a3e0044053932300be03ac08e82ff003206b401581bf00dd0476a6b8be281d730ac6c4809d179d017e00180f90a3e0044053932309a2046ca7281ad03d6006402f88b307620f5405ec49305fe30ac5e7809b1659029e01884d114fa010401c8f69000a53940538047808e06e2053cefb03d622cc0e440118006))))) (q (q (q (ReplayFast.packedGroup 6 0x147c00084530802017c07d80fd008a07ac12d815720de050c28583f70c02331c1a9834f0612255406584b31f1604041d386e3189d011608880e9082200ee7b483df079a021c01d40298222041406680f300260fc4000840104b6050c66380d9187235a45f3822302b9009e08a80448027147c066800100ce0ec41fa84250c4203cc01a80fd005200e49f48017075601e4028801508ea03ec30c80131dfe009c0f591d5010f2944529804d813a2a0a013c3f50a3e27242cb80f3006a0d3c04381ab105a009c35d804c810f03cc01a834f07ea147c878404d85ee05a2009c0130cb6067432a8f35009a29dc5588d4114ea294c2d5821d126901e61fa945705b212540a24029819a03cc01a80fd0186147c000806707620fd42128605033a114c5518f6903ea07ac04a80290b4619e43fb87590f5a019425d8f9e8053100404180290b5216bc11a80c080cf033400084010cbe187c07980eb04a61a143469231006a358c20380fd0bd2020c20c91c50fc61dbc79d802903ce0254033808700f22b4a075c0cd0002187c079815708fe097c300861f01d2097c01a825d01fa0c647b4812901d648c407c818328fa356c140825682032554538945481f3187c0749231030e0cb2066c0b729ca1a2c01980b729ca01741f8868d0d165024002840703ca2fcc060cad307722f9a014cd6900522c4205bc14b07f601ba05acda5163a0ee46da4099862e0df2040c61f008501de12f85b5008501d6a4f801880ab000c1d1405386e652542c78627243a014c210404380861082029c00303b1012630f869480632e242c885de805f3cd42c7872b0062210a012c51f0c323e3200dc8fb0f4e006c8ed808100fa2d6a00dcc0901362e4a008d23107b50036267819c80131a5c017400180120034001800104b603a2000c009000201241e2801100360bcc36b80db0e9d006e0088009009200041c383d3078a0f44001904b0922069402a84ad083a01ca008c049001200041c3838509220f141e8800305f6004400d8ed300a9006e001800100120bec0088049090214741bf8387070a124400681d900a642dc18b93e50a21004627b8a68801700c42c484b88013000c02483d507a60034000837f0a3a0764004819701ee1c1401a8f1504050026024800106fe000c00680e904a612240ec810d078a0e1428e84910012043c07b8e85006a03ec80240098002012424883c507a20bdc4db810f1f6d000602483d300060044004853f0afa00041018e5124fa00d41a78e5a8003012400880090afa14f400680b507aa000c00083251b8a002c18c80350159002e06c8500800314ec32f80e9025e1a1404a8329000204f415982c88003002c5cc8bf916c608a4000400b8b66442c69c4009809212041f8865f001a02d41e983d500060e6407480090016009434282530132020c04a90010eca1eec91a801b0ac216dc2c38e528037156c2db80750b0a04f469c401180920f141ea83d10036122420a840f016e03cc00880fd01f6021401d401b801a01241e983c507aa0f44001847d0036438c1cc80cd00ee0024005800f018203e426c80ad0d3e1b02060c0e904b60764228865b1fee0d2c7f28f4f032e17b417b4095980e2bfc04d8b8a803701241ea85430712006c24b85890109006e02483890afa150c29f83d5001a0f4c1e283d1000602540609207228e527c062801b04e6080a062cc4f0e5a12e2060c00300920f441ea83c507a600342be8389012a150c642845103b2180418c8202812b150c29f843f0b1202541968c4f04b603040568e5b040503060628197058a0b0406040c585620adc060c0350181015602a935a808f26e44d88113128d003608e8483001a105c9168049020212040028579078a000c0668215018a0ef4924845103d603f402381cb04e1047602481010902105c2bc83c5021e188c08dc5f126d9043e28e80d901ed040602483d5082e122434581010906000c7b4827b01fa02e2080c009001602647b440e19c4638a43308e26819b141c87180f6818b15e48ba40b580920f4c1ea80030946000c02483d107aa0f141e980b4816f000c20b81d8816b050c0b080b515622dac51b40b5857249ea03bc49121c61412026c9c70a2101260268077009202dc28e80b5000603a47528579025502de00183910c3a03a205ac04900ee013400180e9064a15e430b804b007a37147b4404980ee013434580b7016a000c02481d8816b02dc02680b500621a1434580771112000c248851d03b20314025800b1df5031629e838f1b8a321205bc0b500ee000c05c83910afa02da05cc51d006a3a9205bc393008202b205ac04d0d1601dc00180b50a3a0e4c1c881d90016010429e857d057a06ea05ac04d0d0a1a3434580771112000c05a850b07fa02dc77d81d8816f0134345800303b203dc18c80b7040502d6129800303b203dc07e8041016e1274228804b23aa4fec29f82fb050d01de0268003082e1054207827905c61a14129804f01fa48c400181d90802021404191d51df601dc032808795a62bfc5a586c51699013e01a80f6809b114c1d888cd082e105400181d9010e3a94020804d006a0fd407e808523a901360d6810d07ea4fa4026804f08ea03fc062831b240e47bc1cb408781ee030c0ce8375000a0064195902713721f14731408594a228dc04d8a5281072fcc622809b168d) (ReplayFast.packedGroup 6 0x4c03b4019802600fc02681d9023e3152006c019001a012429a804d007e00ca026c0130302095402a4049803200340098049009a02140f485310546053472f80ec809b003402481090032004c0fc8575019a100c0a24049803203bc074400d8a96016c029800d0032004c0448049013a01340378e5f01da004c7bf886c813b003400c805300b60224024801303710126009805d00910226044805d0a06026602e800300260094918807e811300fc009842080b7004c2b785730841014e00c80a70026014c2ba857300de06e2029c0a7010a163c0fe81c9002651f432e81070049003628f801900a600640f7800d00b6152c066405b80320b540f7800d002604ac02d8255007e02242a6809903ce10841bf916d00fd026600c803f05aa004c96781d88113069c07a405b802601340248dff01dd014e0f7800d0026029c04281fd039251f432e8ac508063a1a00cc01900b6163c009851f004a014c02f83f5035a04f200cc05b0032027c06c813680b7006402bc057005211e4009842106fe45b41bb82470026051c43680a91c222efc3318bc080af015c01d856f032a06641bb885f03a900ee0ec8f3304bd00660098019048e0ddc53f803b03a6081c0848575032a06640ea403b80320ddc009808f005315bc0e1401b802605c40098df700260a2467b4019813202240f5805b0032147c00980c1025600ec01480fd1e7e027420f83f5003502762b78619171207ac01484132422027435186fe813b186404e40c18c3203042a5809d8ba201ea044c51f0266004c06c8daf17de0274620405b8a3e04cc00981f52152036443640198a3e02640098089083e520c1fa801903d63d0401d80fd0037004c03d81e500a6050c00d8b428033004c0448bd3013215bc00c824d03e2068465580dc803304140098089290604ac28f841f07ea407c09980990ade016c0fb85910b2a064483b8039132a0064659405b8286004c80f80dd00b6255425983e681bb004c2008cc5198e367a02dc6bd0026093c98c805a8113147c09980990c3215bc20980890a96037407b81308113010400981f701120e5a07bc51f01ed04c62b78013049a3c3c53f81ec81bb01ec28f80990ade063406e842f02823cd206ecf410826147c30c856f0026037407bc4df02610266009804303ca147c07b80d917de230c5a1401981320062040c0810339082e32f833a80a7197c029404980920672018c65f006102e605c80188413197c87f42058cbe30620ffc65f119900b6016819c80af197c02b41fb8cbe12220fcd475033907b632f81ec813f197c04f41f78cbe45820f8c65f07d9022632f808883df12dc0ce41e9863e06720f2c65f0be9078e32f8368838f071c0ce41df8a2606720eec39f0339075e32f83be829f0bf40a741b185fa06c20eac3110031074632f83bc839b197c0eb419f8cbe067a03fc07f0339017602e819c839708f400c41c986960062077c0ef0339070e32f89f28383072400c41bf8cbe52320dec2eb003106ee4f480188373273c0ce41b785fa208a0dac2fd094906ce32f921c835f197c31441ad859a00620d5c2fd0aa106a632f871c834f327400c41a584ee00620d1c65f1791068632f88a28333197c7d241978cbe23920cac65f1e85061e32f82dc82f70bf4a584177a96606720b9d4a1003105b69d9801882d323a40ce41658cbe481a0b1c65f04c9058617e8dc482bb4f5c00c415b85fa46720acc65f1db9055e110801882a7197c9e0414193ce006209ecfcb003104de754801882673a9400c413193920062097c65f24cd04ae1058018824f0bf484e41238cbe489a090c2fd24b9047e17e8600823b197c92c41138cbe4922088c65f24bd04067fb801881f30bf43ea40eb9e9a0062067c2fd19e503361f78018818b197c74940c18e2a0062053c6830339021e33f819c810b19ec0ce40838c9a067203ec5d7033901e632f865680cf0bf40dd405f8cbe1952026c69503390116347819c807f1a240ce403b83960062014c1ab0031007617e8356802f0d3c00c400f802e003c9f4401381e600a401a80fd008a033400983f10a96007401480f3007e00d407d80fd2646147c01d83df079a0f84026819d08fa136402f825f0c42186477181e917121a94329924f0be60d3c659405f80260fc42a5801d005203cc01a80fb01fa147c01d817f04b5013602284d9090e031436c872917422354067832c808b294452981a3009900ee0668001007622cc0fa8f688077033400083f1033a11f42008f69010a00140fa851106520fdc022808300761964748825b292a0d541a990ef02fa49f425983510d7a32cc5eb80a7165d01161e583dd030215d401884d8807719842ad8d791c6e1ea45fc4029803a00a40798013006a03f404a80cd000210041f08cef171632f467c807d0abe130a00ec0cd01e6004c23e83f10a3e000401a80fb01fa00ec0ab860106a601140f3801d07c23da2022c02900260334000840119de2e2c6038cfb0aca18f201dc0cd007500a60888029019a03cc009847d07e200042008035008a0764082825b0286331c5aa80cd000238dc555872b1dc5011606680f3006a03f407d80130a3e011401dc41103d600ea022c0cd01e600d40888029002611f41f8851f000210040ab906f01d2142c77d825b06a6050c32c8162805300a406680f30186152c009847d07e2)) (q (ReplayFast.packedGroup 6 0xb401e80708077001c008803b134a27044a3847106a23e8c952804680771b1c2738011006614ac3e287bd0f821e14486894705c210c406882df069a41947e980d309fa15741b6400d80761c1c027800d23de015e0038011134a270428c89b0801b001c00880330e0e00b40068061007a013438689a508e206f4024d345086500ee02b8011006602f401d845309ce14ac3e080490099015e0038011134a11c402784ff01b2391c0b88299192d01560b881611cf9013e0278053802226b2027c04d002200cc42b890c809b00444e24049a3963d144d6403b800e00444d3899f10ae240a018c47113490046018803b002214741958331026500c6172803b00620044024816700e60bec15580130435012602280108077076c00382e5018600c401a8339007608bc5948063118a090c1ae403b8022032c018826b009a012401d404d806a03f40944049800e00d419c801105ca030c018851d09220cac9ae816d1652019405e403b802200d407e80c300624d7401d4031800e076c28182e50062012411d804d0186036415a892f1d3e246a026c2d700210126008851d075e00c40ed8503002200ec06c8c7a807700ec1958274807700ec19c80b880770b945948061009900c617281db0a0600440008031096647ac0618035067200ec594806100d900ee11d892f03b600040088031096647ac01a833901b2030c22982e50d3a4cbc068832b020223ca018c0110a3a0ebc03281db05ca00440718f970f2a1f14408892f04760d9c19c833d017100460038053002200ec4f58049009d00460038053009e139c786852b0f9a1e6c0088a1b124e0b9419a4011806200440298a2d009e0c9c49a4031809e11c409f805300622324193888c806300c4027807d05e21d541a88f6f1da900c60038053009e00c4008896112a625644b1875500aa255c25e88f280ab001c2738f0d0a561f147cb802d00c202ca029c0110062014c28a896080a7001c02784e71e1a14ac3e087af002214544fb847100a62834041941e80a7451c04890fb0c5e507a027c011144614545138011144600c44ad804f118a0bc4509892f068a0b9453280c7002e00d4641404f942624bc1a2823b00c60dea018c04f00a6284c2708515144e24bc003834313e2034416d84690476281ca48803111a1014e003804f09ce3c3429587c51f2e145486b822b2675013e003801114462844786852b0f9a1e6c38f89348023015400384ed1e1a14ac3e6879b00224bdc4ac871f124d0046003804f05de13b40ed80551e1a14ac97b80530f9a005c3cd8927066a286c10a81a500210156003805480a7001c1958f0d25ee49d419e8926809f001c02782ef09da00d419c801706aa014c786852b20261f3435c893680a7289c497823b0f69013e00380c3006a0ce402a800705de014c2768f0d199214ac47580650f821f0c3e6804f12a625643d785bd0f360b5484384a106ce12fc1ba80a1255a0e5405e895680a7001c0298055a50227c2029c00700c20bbc2768f0d199214ac3e287cd0f7a3e5c3cd8f5120724bdc14c94c72845013e003889312a611c409f404d9b5e2c746ce80a311b90126193891a808b14740274043800e0d5410680350e1e48ea01fc007123500ee00389f88067001c28b89a480630184016402f81220402014c19b032601449f4401981d627e2009c4f10a81004606b8156801b0d44299400993e2001e0038013001214c4040842100aa140c0ec810d001a17f400881dd01e6315404c8035023e14ec05d865c8023004c00380090a6210841c18381010201540ec800d0bfa043428181dd18aa016c03f850b023e01d42238010801b001c0048531002600340224011a4620f645d240098022002402d809e8013002403d8013001a093400893651b550026008805b013e050c003800d00261004004848f17de38fc02a81eb19ee02946b74011802600645f780111b5e016c0244011802600640b88011000e015403d8025831233dc1448df680372e2c1448bd68033004c23d847908ce016c0374011803200440794019800e0034009800300b10046009800d00220e54020837f0702147c00c9197037e082c1ce84c5006a072439580d5024e076200cc01300b614e2008c4790026440a003c0b706ee017412a800d0026071c008811901260e540b58007010e116c0f08d6308ee087c4974011816e09540bf8013038e040a006c013001a006c0088019005e023c62a803b019e015a00cc0110036003400980190085004600d800d002600c401281b9005202040ec857303160434008807e8063006c009805d084100be0c582548037003400d8531007e1554077401b803600342b78019001a00bc018818f002100c602d8f68805f0a440098025001a407c0798bd300b63da40c7923107c60f3c01c8031189d00a60068a8101e5006e2b7800d048e066401481a9032a006c12a80331506075200dc18b030a330a00cc18b00f5003600c800d003611ec017814f000900be00c801b08ce11ec5038053009a004c012800d00ee006400d847900f605840ec84b509be0a8c017854b211e068a03bc019003611e4233847b002601be29c8a068037014c026801a80a7014c02dc0d901e5014e009892504da01260098a088067091c00981551b5e11ec0a74019801a00640198019002607a40778531203e06dc0a540338a3e) (q (ReplayFast.packedGroup 6 0x102008c00d0ae2008c8398041030a035a006c00d042a04b401191ef0d79003601180e7011e1af48399261092212ac17b802d006a010c00b89b7002204840068511086a03b2011c02b000a1bd4011805700b20b5c37886f700ba17b403880d303b20134042857d01c60004122405d80ae008c37886f700ba01c63a6807a80bb1bd402e404d81a61bd4026405d819e0a5467c8cfd00e633ea02cc023031201ea02bc6f70de2008c05980d30046021c37a807b0312013600c80588047008c015c57701264cdc981851d0151008e074802b00061bd473b805d0dee0cb48f585ed1d5620dc02b8023009a02d403892891935013637a832d0dee013202bc6f51b76393402b8e430116503c000408b8dea39dc02e832d0dee47ac41b84070bda01361f5832f0099017673b86f5010e36b400c83e901160e5402b805d08590066077801881671d3496f409582fe01ea045c45b072901b606481eb088633340aa80d7052e36fa02fc6bd0116025201fc2e52419008671380fd065100660768001065e109a004c009003201e40168365068200fa00fc5a30195006600f80190012139c01685210f9a1e6c3e28f9701de03b4197807905ca3f3c1a4835d00020ce401080b900bd00861a880b314620184010806c801b123c00640e181c20032003c00704120032011c023001903ce102800c8097001c02540ef800e07fc00640ed801a001c0fd40e586c20032071c0070721037e1bb800c80b3016400640dd800e078c00640d7801a001c0eb40d5801a001c0e840d3800e073400640d1800e067c00640cf94ba0032066c24d0019032e6d9800c8193001c0d7800c818f49dc00640c5832e003203dc07b0019030e0c3800c818300340038606817b4bec00640bb9026003205bd0a3001902c60b2800c815f058c00640ad90ea0032054c00d000e0562053c00702a60032052cc810019028e80e800c81430034003812e813f1494006409d801a001c0914099801a001c08e4093800e044c006408f801a001c088408da1660032044c7b10019021e0038704810b03140064083a32e0032040c5a7001901fe2d2800c80fb398c0064079849e003203bc633001901ce330800c80e319bc006406f800e3c4c006406d800e22e202fc00713d50176338800c80b7116400640578ce60032029c46f00190146239800c809f11ec006404d80f20032022c67500190106787800c8077001c4d2403784720032019c23f001900be33c800c8033001c4a9800d000e00cc17789f109ca246c120833d0031007e003802d003e00bc4fc803713ee001c006914706aa507c17784ed13e2154c075815b1cf900de00389528067001c4fb402f801a001c00f802f12a20904477402f807e001c006802d068a090471089ef1026005a00fc0070066131c26d835109e227ac01b8007003e00ec477401f801a001c032824f003e00bc31a803d13c900be003800d049e246448b90a3051e00ba00fc007001a00b412780411232148485187c101223dc4080844f067e007a020c00d049e0d141bd403d801a204c01790a2806f0034019835100ca093c003800d12a627e44f892eb228d00ce003800d005a093c019895313f2451c04880d913e2428c09f806100ca22e410a80370936091482380c5072a082c0d981cf000500ee003800d05ce253a019c007005a254c4f8813f11720ecc29b891a80630184032827e805b0034003847b08e627c2008c05f001b001c01d800d0d5a00440168f61134a26c44a3851d075e3e8a016c02d0a2a00444e2803b001a1ab47b080111362001c01680db00621b5c28a81430076139c00880330a561f143d587c11ee21b94022874f0672005c1cd93e10e1a472c4d2884710962434390832f08e218e431b86cb078100c6003803b09ce004401680330a561f343a987c11ee22694453847100c63a9c4a38515138a243411b80b10122040485684c10a4d00b60038011007600c400380570076139c00686ad0022401c3e287bd007a26ac4d190932072399c4d38f63005a24fa01ec03b00ae147400686ad0a2e00f41d7903a807b00444e0403b802226e2016c4b300850036008800d137100a61698432801b139c00880330a56003401480650f8a3e5c810894680530034016803d00ca00440198029246200ea01ec06500220524118890c805300340328011006600a401dcb4f02be0a3414c8cc88053140c01d8007001a019400882ed09ce00cc29587c51f2e1eac10180ad018600d401c80e5055634a4014403b801a140c01d817701b6045408b93e902d2025c08080ff0672095c003806500220bb427380330a561f147cb87ab26323e9c28e84c101be441c4e1403b800e00b4006806500220bb44448b43007a00ec698805102de05e49f4803926b500f6003801105da02345f7403b800e00344448143005a0a7c00882ed09ce00cc29587c50f561f043d785031b5e00ec80d80528077019400889051056162c758402d800e00444d2400d800e0044018800d005a451c79880d9042900b60088947001a00b43698351015e1bea016c4e7002200cc29587c51f2e3464003802d053e0bdc9ad402d853e00444048046801b0044019804d0a9600ec00692f713622434259912b100610c44128041019226b42c48100801b0034026803b0a16004448689c108620d440578ed50dae26b40ef82f101b6) (ReplayFast.packedGroup 5 0x29a006c009003a01445f7800d002a310404d8b4300d2004200ac00f001201445f780791b5e05c400e800d09fe3104096809b168600e400a806a801b0024007805100f236bc0b8801101b203f40f9817d001a02fa00ec009001e014403c8daf00f605c40328b43002b02540124013880a0022007c0091372005428b801300f60144117802d001e2714486807d0f821ebc07289ad006202dc04891470091005600489b90a2e004c03d80df00a200b4007801500c205d40c489c523ce0122009c043137200ec00980e904be007401686d300820d540d8914680270024486803300a61814273801f0012004c4868605013e26b405080330076014c28b803700c202dc0489147003a00a49294037805a00640188b16803b00244a38053005a000c7d182af008d0056077849b0031004e0048013019a014406d802d0dae004454180148027012c0048041005a00740d58051019a004c6888a6d01f60052009c013008203e409d80a11589007600e810b058604e200ec0cd005a00743698041038a343c18082ff1a0234240d881b501fd004e02088d9002601344a3890d006e229a026c009005a2364009801d0da603ec02880cd1a2229b400a40138012004c016804d00aa1b4c10c8053213e13743e287c71f2e1fcc02c8605088615ec04e80090432014c07e80cd008a01744418dc911d9017610f8229181d0166004876b019a298a02ac00f121e22a40928948809b241c44f81251281012e4a3890d024a229a009c01300590076020800f121e22a400e8949006f00dc1a38d0e80770024064803a8087003c4e24041801e27140ae802c8077037c063402d93820024016800f00a2271401e804102e6055c03a8651018600ea020c009005a003c4e2803d128e01444dc85170a521f043c2890d068e39aa01ec00900a203aca0f8355228e193c21f8054805b00b44dc403b84ce04d2016c009135a39843e087af01ca243200ac0ef054e03b2008c07b019a36ba007c02d007600f4032871b001203bc0288b43155a003c0088c9701e200e405580150756113474280b100de012c2024011801203bc02881710516084c0088df68077002401e80ef00ca014406c80971686325c918803b27d20454109403d808226e400488a7121a35f4031803d128d0106004805100820014423884b1372270427391350f821f1c7b887f3121a01dc05d808d014640c403f80810e120cca01ec0330079010600489b90a2e01441a8849b0766251c052890c8077002406480c1255100b600480510e3603b405e80831c890026004803a80571324269802382a2000406e4011830648c2006c00d0ae2008c008818b20e6)))) (q (q (ReplayFast.packedGroup 4 0x7641ac801f0ca20044012802997c6103470f4025801a03ec396843a803f3ca40b980e100ce03f49b6401b80f60cbc0028605014207d40f58011002a005c01e81570036009400f802a804b1cbc39a80fd28ad007e0078175065608b200dc00f125e0c2c47940178012003c03c8017125e24dc73084e704021f34479879b00360d9c16982ef050624d200dc01b001d005e004800f00f201dc5138e61015a1f344b1879b002e0d9c00dc33902f600d410a81ca802f003c16982ef050628b200ac009001e003403c8453008a1fc43fb87f91ee23e243cd8e61125e148c4ad803d144e0d1404480171c510046004800f001a01e4229862f087e02bc02291470fee1fe47c4879b1cc2256c38f892e800f0cac00b40058022001c002807b01e6062c00d4011801e001c03c8bc4800f003c00683d30b4601e4229801f0022001c0128605002a458c0174025801e002403c8a62802b003c0048079014e15bc2fb80d51506031407e8e61066e24ba008c00f0012007c00a800d07a601e41978c1d081a0044611401f8012005400683d307c20cbc00f8c39081a0044194401f8012003c006800507a6168c03c8453021e01ec24d818b1422007c0658605081a48341ac80fd1c3d007e0048a130a32288a00ac009001a0f4c1f0832f0122026c54f80118236) (ReplayFast.packedGroup 3 0x7d40f587f70ff200447c4879b002a398400b892f007a148c4ad4007801e0024002800d00f6000400d82a9003e001c01a8215004205ec1ac81c1034a48340c48019004e06ec0054021801200a471340078012003c00d800d000201ec0038189007d001e004800f001a03f419c801b065e001400f800700020aa403c8019004201cc01182d306ce1e443cc8f711f12398451387251445008e002832f004612cc006801900bd001e004800f00020aa403d809502d605f400c8023241a32cc0039232803f00240068005000200f400f801905ee32cc906401f801e0024006800116620aa403d832f000a0f7c0c4817f241a)) (q (ReplayFast.packedGroup 2 0x3b46d74005809e0014503400180760002003c079001d001602d80088003003c004800d0002001403c800714c6002c03680d1002e17c46de400b801e0024006800100f2001c5318291065e002c03680d0801714f42f8811b01fa314a003c009001e0034000800500f2114c0038e3117e61034726802f0142) (q (ReplayFast.packedGroup 1 0x21c64b4009800203b4002803b000e000c0048cf702e20a5c10982891c8e325c6fb8057011d002600080ed0025000e04c80030025001e0008005000e) (ReplayFast.packedGroup 0 0x4077801c800300040768007000a00ec0b8800319ee002414b82131c8e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30136 : (runProg 6 (evenMask 217) (s30136,get4 s30136 0) p30136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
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
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  intro h8 h12 h16 h26 h62 h64 h70 h76 h78 h79 h80 h87 h90 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u96 := (R u80 (R u79 (R u78 Z806 78) 79) 80)
  have u112 := (R u80 (R u79 (R u78 Z807 78) 79) 80)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u79 (R u78 Z648 78) 79) 109)
  have good : Claims4 f s30136 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1145 u70 70),Z5842,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1943,Z7076,Z1943,Z1943⟩,⟨(R u113 Z2726 113),(R (R Z7765 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z5329 u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1314 26),Z6486,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2081,Z7248,Z2081,Z2081⟩,Z2872⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5542 u87 87) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1468,Z6795,Z1468,Z1468⟩,⟨(R u45 Z2311 45),Z7489,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3102⟩,⟨⟨Z1028,(R (R Z5741 u62 62) u126 126),Z1028,Z1028⟩,⟨Z1769,(R Z6940 u70 70),Z1769,Z1769⟩,⟨(R u113 Z2558 113),Z7637,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4300,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1163,(R Z5865 u112 112),Z1163,Z1163⟩,⟨(R Z1992 u70 70),Z7113,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2779,(R (R Z7807 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨(R u8 Z359 8),(R (R Z5377 u96 96) u112 112),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1362,(R (R Z6598 u64 64) u128 128),Z1362,Z1362⟩,⟨Z2177,(R (R Z7291 u64 64) u128 128),Z2177,Z2177⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z934 u90 90),(R (R (R Z5570 u62 62) u87 87) u126 126),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R Z1515 u77 77),Z6830,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7521 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z1045,(R (R Z5763 u96 96) u112 112),Z1045,Z1045⟩,⟨Z1807,(R Z6962 u70 70),Z1807,Z1807⟩,⟨Z2626,Z7668,Z2626,Z2626⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4556 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1212,(R Z6058 u70 70),Z1212,Z1212⟩,⟨Z2034,(R (R Z7162 u64 64) u128 128),Z2034,Z2034⟩,⟨Z2811,Z7837,Z2811,Z2811⟩⟩,⟨⟨(R Z455 u77 77),Z5407,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1401,(R Z6718 u70 70),Z1401,Z1401⟩,⟨(R u43 Z2224 43),Z7424,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨(R Z988 u87 87),(R Z5666 u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1577,Z6869,Z1577,Z1577⟩,⟨(R u113 Z2509 113),Z7569,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3328⟩,⟨⟨Z1097,(R (R (R Z5786 u62 62) u96 96) u126 126),Z1097,Z1097⟩,⟨Z1862,(R Z6979 u70 70),Z1862,Z1862⟩,⟨Z2660,Z7688,Z2660,Z2660⟩,Z3758⟩⟩,⟨⟨⟨Z141,(R (R Z4644 u62 62) u126 126),Z141,Z141⟩,⟨(R u26 Z1258 26),(R (R Z6230 u64 64) u128 128),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R u8 Z2056 8),Z7210,(R u8 Z2056 8),(R u8 Z2056 8)⟩,Z2841⟩,⟨⟨(R u12 Z579 12),(R (R Z5497 u62 62) u126 126),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u12 Z1423 12),Z6744,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u43 (R u12 Z2246 12) 43),Z7455,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,(R u107 Z3045 107)⟩,⟨⟨Z1004,(R (R Z5705 u62 62) u126 126),Z1004,Z1004⟩,⟨(R Z1647 u64 64),(R Z6898 u70 70),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u49 Z2526 49),(R (R Z7611 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3491⟩,⟨⟨Z1113,(R (R Z5814 u62 62) u126 126),Z1113,Z1113⟩,⟨Z1882,(R Z7012 u70 70),Z1882,Z1882⟩,⟨Z2677,(R (R Z7729 u64 64) u128 128),Z2677,Z2677⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1150,(R Z5846 u112 112),Z1150,Z1150⟩,⟨Z1959,Z7089,Z1959,Z1959⟩,⟨(R Z2755 u62 62),Z7776,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),(R (R Z5335 u87 87) u112 112),(R (R Z244 u70 70) u77 77),(R (R Z244 u70 70) u77 77)⟩,⟨(R u26 Z1318 26),Z6506,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R (R Z2099 u72 72) u112 112),(R (R Z7256 u64 64) u128 128),(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,Z2879⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5546 u87 87) u96 96) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1488,Z6811,Z1488,Z1488⟩,⟨(R u109 Z2316 109),Z7501,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u45 Z3117 45)⟩,⟨⟨Z1032,(R Z5746 u112 112),Z1032,Z1032⟩,⟨Z1773,(R Z6944 u70 70),Z1773,Z1773⟩,⟨(R u49 Z2578 49),(R (R Z7642 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4384 u87 87) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1167,(R (R Z5869 u62 62) u126 126),Z1167,Z1167⟩,⟨Z1996,Z7118,Z1996,Z1996⟩,⟨(R Z2784 u126 126),(R (R Z7816 u64 64) u128 128),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u8 Z366 8),(R Z5381 u96 96),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1385,Z6646,Z1385,Z1385⟩,⟨Z2197,Z7401,Z2197,Z2197⟩,(R u113 Z2937 113)⟩,⟨⟨Z957,(R Z5576 u87 87),Z957,Z957⟩,⟨Z1519,Z6836,Z1519,Z1519⟩,⟨(R Z2457 u16 16),(R (R Z7538 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3250⟩,⟨⟨Z1065,(R (R Z5769 u96 96) u112 112),Z1065,Z1065⟩,⟨(R u107 Z1827 107),(R Z6966 u70 70),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2640,Z7674,Z2640,Z2640⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4582 u62 62) u96 96) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u8 Z1218 8),(R Z6074 u70 70),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z2043 u111 111),(R (R Z7169 u64 64) u128 128),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2818,Z7843,Z2818,Z2818⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z5417 u62 62) u126 126),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1408,(R Z6722 u70 70),Z1408,Z1408⟩,⟨(R u107 Z2229 107),Z7430,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u43 Z3009 43)⟩,⟨⟨Z992,(R Z5671 u96 96),Z992,Z992⟩,⟨Z1585,Z6879,Z1585,Z1585⟩,⟨(R u113 Z2513 113),Z7573,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3375⟩,⟨⟨Z1101,(R Z5791 u112 112),Z1101,Z1101⟩,⟨Z1867,(R Z6986 u70 70),Z1867,Z1867⟩,⟨Z2664,Z7702,Z2664,Z2664⟩,Z3762⟩⟩,⟨⟨⟨Z177,(R (R Z4686 u62 62) u126 126),Z177,Z177⟩,⟨Z1299,Z6342,Z1299,Z1299⟩,⟨Z2060,Z7222,Z2060,Z2060⟩,Z2847⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z5506 u62 62) u126 126),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u26 (R u12 Z1427 12) 26),Z6751,(R u26 (R u12 Z1427 12) 26),(R u26 (R u12 Z1427 12) 26)⟩,⟨(R u43 Z2250 43),(R (R Z7467 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3075 u64 64)⟩,⟨⟨Z1009,(R Z5711 u96 96),Z1009,Z1009⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z6905 u70 70),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2530 49),(R (R Z7617 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3500⟩,⟨⟨Z1123,(R (R Z5821 u62 62) u126 126),Z1123,Z1123⟩,⟨Z1886,(R Z7022 u70 70),Z1886,Z1886⟩,⟨(R u49 Z2682 49),(R (R Z7740 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1154,(R Z5854 u112 112),Z1154,Z1154⟩,⟨Z1972,Z7101,Z1972,Z1972⟩,⟨(R Z2759 u62 62),Z7783,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z300,Z5360,Z300,Z300⟩,⟨(R u26 Z1322 26),Z6542,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7274,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2888 u128 128)⟩,⟨⟨Z883,(R Z5551 u87 87),Z883,Z883⟩,⟨Z1494,(R (R Z6817 u64 64) u128 128),Z1494,Z1494⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z7506,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,(R u109 Z3145 109)⟩,⟨⟨Z1036,(R (R Z5752 u62 62) u126 126),Z1036,Z1036⟩,⟨Z1778,(R Z6952 u70 70),Z1778,Z1778⟩,⟨(R u113 Z2603 113),Z7649,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4416 u62 62) u87 87) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u8 Z1204 8),Z5962,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2020,(R (R Z7136 u64 64) u128 128),Z2020,Z2020⟩,⟨Z2795,(R (R Z7826 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z5386,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1390,(R (R Z6686 u64 64) u128 128),Z1390,Z1390⟩,⟨Z2203,Z7411,Z2203,Z2203⟩,(R u26 Z2956 26)⟩,⟨⟨Z970,(R (R Z5580 u87 87) u112 112),Z970,Z970⟩,⟨(R u26 Z1530 26),Z6849,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u49 Z2491 49),(R (R Z7556 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨Z1078,(R (R (R Z5777 u62 62) u96 96) u126 126),Z1078,Z1078⟩,⟨Z1837,(R Z6971 u70 70),Z1837,Z1837⟩,⟨Z2648,Z7678,Z2648,Z2648⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4592,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1223,(R (R (R Z6098 u64 64) u70 70) u128 128),Z1223,Z1223⟩,⟨(R Z2048 u111 111),Z7190,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2830,(R (R Z7848 u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(R (R Z5452 u62 62) u126 126),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1412,(R Z6728 u70 70),Z1412,Z1412⟩,⟨(R u107 Z2234 107),Z7435,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u107 Z3028 107)⟩,⟨⟨Z996,Z5684,Z996,Z996⟩,⟨Z1611,(R Z6886 u70 70),Z1611,Z1611⟩,⟨(R u113 Z2517 113),Z7579,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3395⟩,⟨⟨Z1105,(R Z5797 u112 112),Z1105,Z1105⟩,⟨Z1874,(R Z6995 u70 70),Z1874,Z1874⟩,⟨Z2669,(R (R Z7711 u64 64) u128 128),Z2669,Z2669⟩,Z3767⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R (R Z4704 u62 62) u112 112) u126 126),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1305 u90 90),Z6374,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u8 Z2064 8),Z7231,(R u8 Z2064 8),(R u8 Z2064 8)⟩,Z2856⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R Z5527 u87 87) u112 112),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1448,Z6781,Z1448,Z1448⟩,⟨(R u107 Z2271 107),Z7474,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3082⟩,⟨⟨Z1019,(R Z5716 u96 96),Z1019,Z1019⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6913 u70 70),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2550 113),Z7623,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3519⟩,⟨⟨Z1130,(R (R (R Z5830 u62 62) u112 112) u126 126),Z1130,Z1130⟩,⟨Z1890,(R Z7027 u70 70),Z1890,Z1890⟩,⟨(R u113 Z2708 113),Z7755,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4274 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1158,Z5859,Z1158,Z1158⟩,⟨Z1983,Z7108,Z1983,Z1983⟩,⟨Z2770,(R (R Z7793 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z5367,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u26 Z1326 26),Z6574,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2155,Z7283,Z2155,Z2155⟩,(R Z2892 u128 128)⟩,⟨⟨(R Z930 u90 90),(R (R Z5561 u87 87) u112 112),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1503,Z6824,Z1503,Z1503⟩,⟨(R u45 Z2334 45),Z7513,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3153 u126 126)⟩,⟨⟨Z1040,(R Z5757 u96 96),Z1040,Z1040⟩,⟨Z1782,(R (R (R Z6958 u64 64) u70 70) u128 128),Z1782,Z1782⟩,⟨(R u113 Z2613 113),(R (R Z7659 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4508 u62 62) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1208,(R Z6034 u70 70),Z1208,Z1208⟩,⟨Z2026,(R (R Z7157 u64 64) u128 128),Z2026,Z2026⟩,⟨Z2805,(R (R Z7832 u64 64) u128 128),Z2805,Z2805⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z5395 u62 62) u126 126),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1394,(R (R Z6710 u64 64) u128 128),Z1394,Z1394⟩,⟨(R u43 Z2213 43),Z7419,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z2993 u126 126)⟩,⟨⟨(R Z983 u87 87),(R Z5653 u96 96),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1572,(R (R Z6855 u64 64) u128 128),Z1572,Z1572⟩,⟨(R u49 Z2505 49),(R (R Z7565 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3319⟩,⟨⟨Z1093,(R (R (R (R Z5781 u62 62) u96 96) u112 112) u126 126),Z1093,Z1093⟩,⟨Z1853,(R Z6975 u70 70),Z1853,Z1853⟩,⟨Z2652,Z7683,Z2652,Z2652⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4616 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1251 u72 72) u87 87) u96 96),Z6194,(R (R (R Z1251 u72 72) u87 87) u96 96),(R (R (R Z1251 u72 72) u87 87) u96 96)⟩,⟨Z2052,Z7200,Z2052,Z2052⟩,(R Z2837 u87 87)⟩,⟨⟨(R u107 (R u79 Z556 79) 107),(R (R Z5479 u62 62) u126 126),(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨(R u26 Z1417 26),Z6735,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R (R u107 Z2241 107) u111 111),Z7447,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R u107 Z3037 107)⟩,⟨⟨Z1000,(R (R Z5696 u62 62) u126 126),Z1000,Z1000⟩,⟨Z1626,(R Z6892 u70 70),Z1626,Z1626⟩,⟨Z2522,(R (R Z7596 u64 64) u128 128),Z2522,Z2522⟩,Z3437⟩,⟨⟨Z1109,(R Z5807 u112 112),Z1109,Z1109⟩,⟨Z1878,(R Z7003 u70 70),Z1878,Z1878⟩,⟨Z2673,(R (R Z7722 u64 64) u128 128),Z2673,Z2673⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4724 u62 62) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 Z1310 26),Z6454,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u8 Z2068 8),Z7236,(R u8 Z2068 8),(R u8 Z2068 8)⟩,(R Z2866 u64 64)⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z5536 u87 87),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R (R Z1464 u76 76) u96 96),Z6786,(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨(R u45 Z2300 45),(R (R Z7482 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3098⟩,⟨⟨Z1023,(R Z5733 u112 112),Z1023,Z1023⟩,⟨Z1754,(R Z6934 u70 70),Z1754,Z1754⟩,⟨(R u113 Z2554 113),(R (R Z7631 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3536⟩,⟨⟨Z1139,(R (R Z5837 u62 62) u126 126),Z1139,Z1139⟩,⟨(R u109 Z1925 109),(R (R (R Z7035 u64 64) u70 70) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2718 113),Z7759,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3863,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1146 u70 70),(R Z5843 u112 112),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1950,Z7077,Z1950,Z1950⟩,⟨Z2731,(R (R Z7767 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z5330 u87 87) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1315 26),(R (R Z6490 u64 64) u128 128),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2087,Z7249,Z2087,Z2087⟩,Z2873⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5543 u87 87) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1471,(R (R Z6805 u64 64) u128 128),Z1471,Z1471⟩,⟨(R u45 Z2312 45),Z7490,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3103 u128 128)⟩,⟨⟨Z1029,(R Z5743 u112 112),Z1029,Z1029⟩,⟨Z1770,(R Z6941 u70 70),Z1770,Z1770⟩,⟨Z2574,Z7638,Z2574,Z2574⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4308 u62 62) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1164,(R (R (R Z5866 u62 62) u112 112) u126 126),Z1164,Z1164⟩,⟨(R Z1993 u70 70),Z7114,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R Z2781 u126 126),(R (R Z7811 u64 64) u128 128),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u8 Z360 8),(R Z5378 u96 96),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1365,(R (R Z6599 u64 64) u128 128),Z1365,Z1365⟩,⟨Z2178,(R (R Z7292 u64 64) u128 128),Z2178,Z2178⟩,(R u113 Z2928 113)⟩,⟨⟨Z936,(R (R Z5572 u87 87) u112 112),Z936,Z936⟩,⟨(R Z1516 u77 77),Z6832,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7525,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z1046,(R Z5765 u96 96),Z1046,Z1046⟩,⟨(R u107 Z1815 107),(R Z6963 u70 70),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2628,Z7669,Z2628,Z2628⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4568 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u8 Z1215 8),(R Z6062 u70 70),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2035,Z7164,Z2035,Z2035⟩,⟨Z2812,(R (R Z7839 u64 64) u128 128),Z2812,Z2812⟩⟩,⟨⟨Z459,(R Z5408 u112 112),Z459,Z459⟩,⟨Z1403,(R Z6719 u70 70),Z1403,Z1403⟩,⟨(R u43 Z2225 43),Z7425,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R Z2998 u90 90) u126 126)⟩,⟨⟨Z989,(R (R Z5667 u96 96) u112 112),Z989,Z989⟩,⟨Z1579,(R (R Z6873 u64 64) u128 128),Z1579,Z1579⟩,⟨(R u113 Z2510 113),Z7570,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3337⟩,⟨⟨Z1098,(R Z5787 u96 96),Z1098,Z1098⟩,⟨Z1863,(R Z6980 u70 70),Z1863,Z1863⟩,⟨Z2661,Z7693,Z2661,Z2661⟩,Z3759⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(R (R Z4668 u62 62) u126 126),(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1292,Z6302,Z1292,Z1292⟩,⟨Z2057,(R (R Z7214 u64 64) u128 128),Z2057,Z2057⟩,Z2843⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R (R Z5501 u62 62) u112 112) u126 126),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u26 Z1424 26),Z6745,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2247 43),Z7457,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3047⟩,⟨⟨Z1005,(R (R Z5707 u62 62) u126 126),Z1005,Z1005⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R (R Z6900 u64 64) u70 70) u128 128),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2527 49),Z7612,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3495⟩,⟨⟨Z1114,(R (R Z5816 u62 62) u126 126),Z1114,Z1114⟩,⟨Z1883,(R (R (R Z7015 u64 64) u70 70) u128 128),Z1883,Z1883⟩,⟨Z2678,(R (R Z7731 u64 64) u128 128),Z2678,Z2678⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1151,(R (R Z5848 u62 62) u126 126),Z1151,Z1151⟩,⟨Z1960,Z7090,Z1960,Z1960⟩,⟨(R Z2756 u62 62),Z7777,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u8 Z251 8),(R Z5336 u87 87),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u26 Z1319 26),Z6518,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R (R Z2100 u72 72) u112 112),Z7263,(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,Z2882⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5547 u87 87) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1489,Z6812,Z1489,Z1489⟩,⟨(R u109 Z2322 109),Z7502,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u45 Z3119 45)⟩,⟨⟨Z1033,(R (R Z5748 u62 62) u126 126),Z1033,Z1033⟩,⟨Z1774,(R (R (R Z6945 u64 64) u70 70) u128 128),Z1774,Z1774⟩,⟨(R u49 Z2579 49),Z7646,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4400 u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1172,(R (R Z5871 u62 62) u126 126),Z1172,Z1172⟩,⟨Z2015,(R (R Z7127 u64 64) u128 128),Z2015,Z2015⟩,⟨(R Z2785 u126 126),(R (R Z7817 u64 64) u128 128),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u8 Z369 8),Z5382,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1387,(R (R Z6650 u64 64) u128 128),Z1387,Z1387⟩,⟨Z2200,Z7405,Z2200,Z2200⟩,Z2942⟩,⟨⟨Z958,(R (R Z5577 u87 87) u112 112),Z958,Z958⟩,⟨(R u26 Z1520 26),Z6837,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7545 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3252⟩,⟨⟨Z1067,(R Z5770 u96 96),Z1067,Z1067⟩,⟨(R u107 Z1828 107),(R Z6967 u70 70),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2645,Z7675,Z2645,Z2645⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4583 u62 62) u96 96) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1219,(R Z6082 u70 70),Z1219,Z1219⟩,⟨(R Z2044 u111 111),(R (R Z7171 u64 64) u128 128),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2819,Z7844,Z2819,Z2819⟩⟩,⟨⟨(R u78 Z503 78),(R Z5423 u87 87),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1409,(R Z6724 u70 70),Z1409,Z1409⟩,⟨(R u107 Z2230 107),Z7432,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u43 Z3011 43)⟩,⟨⟨Z993,Z5672,Z993,Z993⟩,⟨Z1587,(R (R Z6880 u64 64) u128 128),Z1587,Z1587⟩,⟨(R u113 Z2514 113),Z7574,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3378⟩,⟨⟨Z1102,Z5792,Z1102,Z1102⟩,⟨Z1869,(R Z6987 u70 70),Z1869,Z1869⟩,⟨Z2665,Z7703,Z2665,Z2665⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z4687 u62 62) u126 126),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R Z1301 u90 90),(R (R Z6346 u64 64) u128 128),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2061,Z7223,Z2061,Z2061⟩,Z2850⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z5508 u62 62) u126 126),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u26 (R u12 Z1429 12) 26),Z6752,(R u26 (R u12 Z1429 12) 26),(R u26 (R u12 Z1429 12) 26)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z7468,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,(R Z3077 u64 64)⟩,⟨⟨Z1016,(R (R Z5712 u96 96) u112 112),Z1016,Z1016⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6910 u70 70),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2531 49),Z7618,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3501⟩,⟨⟨Z1125,(R (R Z5826 u62 62) u126 126),Z1125,Z1125⟩,⟨Z1887,(R Z7023 u70 70),Z1887,Z1887⟩,⟨(R u49 Z2688 49),(R (R Z7747 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1155,(R (R (R Z5855 u62 62) u112 112) u126 126),Z1155,Z1155⟩,⟨Z1975,Z7102,Z1975,Z1975⟩,⟨(R Z2760 u62 62),Z7785,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u8 Z310 8),(R (R Z5361 u62 62) u126 126),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u26 Z1323 26),Z6554,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7277 u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2889⟩,⟨⟨Z906,(R (R Z5554 u87 87) u112 112),Z906,Z906⟩,⟨Z1497,Z6818,Z1497,Z1497⟩,⟨Z2329,Z7507,Z2329,Z2329⟩,(R u109 Z3147 109)⟩,⟨⟨Z1037,(R Z5753 u96 96),Z1037,Z1037⟩,⟨Z1779,(R Z6953 u70 70),Z1779,Z1779⟩,⟨(R u113 Z2604 113),(R (R Z7651 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4480,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1205,Z6014,Z1205,Z1205⟩,⟨Z2021,Z7139,Z2021,Z2021⟩,⟨Z2796,Z7828,Z2796,Z2796⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R Z5388 u62 62) u126 126),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1391,Z6694,Z1391,Z1391⟩,⟨Z2204,Z7412,Z2204,Z2204⟩,(R u26 Z2962 26)⟩,⟨⟨Z971,(R (R (R Z5582 u62 62) u87 87) u126 126),Z971,Z971⟩,⟨(R (R Z1543 u14 14) u62 62),Z6850,(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u49 Z2495 49),(R (R Z7560 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R Z1089 u87 87),(R Z5778 u96 96),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1840,(R Z6972 u70 70),Z1840,Z1840⟩,⟨Z2649,Z7679,Z2649,Z2649⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4600,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1240,(R (R Z6166 u64 64) u128 128),Z1240,Z1240⟩,⟨Z2049,Z7192,Z2049,Z2049⟩,⟨Z2834,(R (R Z7850 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R u43 Z532 43),(R (R Z5462 u62 62) u126 126),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1413,(R (R (R Z6730 u64 64) u70 70) u128 128),Z1413,Z1413⟩,⟨(R u107 Z2238 107),Z7442,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u107 Z3031 107)⟩,⟨⟨Z997,(R (R Z5685 u62 62) u126 126),Z997,Z997⟩,⟨(R u79 Z1614 79),(R Z6888 u70 70),(R u79 Z1614 79),(R u79 Z1614 79)⟩,⟨(R u113 Z2518 113),Z7584,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3399⟩,⟨⟨Z1106,Z5798,Z1106,Z1106⟩,⟨Z1875,(R Z6997 u70 70),Z1875,Z1875⟩,⟨Z2670,Z7714,Z2670,Z2670⟩,Z3769⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R (R Z4716 u62 62) u126 126),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1306,Z6386,Z1306,Z1306⟩,⟨(R u8 Z2065 8),Z7232,(R u8 Z2065 8),(R u8 Z2065 8)⟩,Z2859⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R (R (R Z5530 u62 62) u87 87) u126 126),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨(R (R (R Z1460 u76 76) u90 90) u96 96),Z6782,(R (R (R Z1460 u76 76) u90 90) u96 96),(R (R (R Z1460 u76 76) u90 90) u96 96)⟩,⟨(R u107 Z2276 107),Z7475,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3092⟩,⟨⟨Z1020,(R (R Z5723 u62 62) u126 126),Z1020,Z1020⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z6916 u64 64) u70 70) u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z7626 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3521⟩,⟨⟨Z1132,(R Z5831 u112 112),Z1132,Z1132⟩,⟨(R u45 Z1892 45),(R (R (R Z7030 u64 64) u70 70) u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2712 113),Z7756,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4280,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1159,(R (R Z5862 u62 62) u126 126),Z1159,Z1159⟩,⟨Z1986,Z7109,Z1986,Z1986⟩,⟨Z2772,(R (R Z7795 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z5371 u62 62) u126 126),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u26 Z1327 26),Z6586,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2172,(R (R Z7286 u64 64) u128 128),Z2172,Z2172⟩,Z2893⟩,⟨⟨(R Z931 u90 90),(R (R (R Z5564 u62 62) u87 87) u126 126),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1507,Z6825,Z1507,Z1507⟩,⟨(R u109 Z2360 109),Z7516,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3211⟩,⟨⟨Z1041,(R Z5758 u96 96),Z1041,Z1041⟩,⟨Z1784,(R Z6959 u70 70),Z1784,Z1784⟩,⟨(R u113 Z2614 113),Z7663,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4512,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u8 Z1209 8),(R Z6042 u70 70),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2028,Z7158,Z2028,Z2028⟩,⟨Z2807,Z7833,Z2807,Z2807⟩⟩,⟨⟨(R u65 Z434 65),Z5396,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1395,(R Z6713 u70 70),Z1395,Z1395⟩,⟨(R u43 Z2214 43),Z7421,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R Z2994 u90 90) u126 126)⟩,⟨⟨(R Z984 u87 87),(R Z5658 u112 112),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1573,(R (R Z6862 u64 64) u128 128),Z1573,Z1573⟩,⟨(R u113 Z2506 113),(R (R Z7566 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3321⟩,⟨⟨(R Z1094 u87 87),(R (R Z5782 u96 96) u112 112),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1856,(R Z6976 u70 70),Z1856,Z1856⟩,⟨Z2653,(R (R Z7684 u64 64) u128 128),Z2653,Z2653⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4620,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z1252 u72 72) u87 87) u96 96),Z6206,(R (R (R Z1252 u72 72) u87 87) u96 96),(R (R (R Z1252 u72 72) u87 87) u96 96)⟩,⟨(R u8 Z2053 8),(R (R Z7201 u64 64) u128 128),(R u8 Z2053 8),(R u8 Z2053 8)⟩,(R Z2838 u87 87)⟩,⟨⟨(R u107 (R u79 Z557 79) 107),Z5484,(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨(R u12 Z1419 12),Z6736,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2242,Z7448,Z2242,Z2242⟩,(R u107 Z3041 107)⟩,⟨⟨Z1001,(R (R (R Z5700 u62 62) u112 112) u126 126),Z1001,Z1001⟩,⟨Z1627,(R Z6895 u70 70),Z1627,Z1627⟩,⟨(R u49 Z2523 49),Z7599,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3445⟩,⟨⟨Z1110,(R (R (R Z5809 u62 62) u112 112) u126 126),Z1110,Z1110⟩,⟨Z1879,(R Z7005 u70 70),Z1879,Z1879⟩,⟨Z2674,Z7723,Z2674,Z2674⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4730 u62 62) u126 126),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u26 Z1311 26),Z6462,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u8 Z2069 8),(R (R Z7237 u64 64) u128 128),(R u8 Z2069 8),(R u8 Z2069 8)⟩,Z2867⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R (R Z5537 u87 87) u112 112),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u96 96),Z6788,(R (R (R Z1465 u76 76) u90 90) u96 96),(R (R (R Z1465 u76 76) u90 90) u96 96)⟩,⟨(R u45 Z2301 45),(R (R Z7485 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3099 u128 128)⟩,⟨⟨Z1025,(R (R Z5736 u62 62) u126 126),Z1025,Z1025⟩,⟨Z1755,(R Z6935 u70 70),Z1755,Z1755⟩,⟨(R u113 Z2555 113),(R (R Z7632 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3545⟩,⟨⟨(R Z1142 u70 70),(R Z5838 u112 112),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R u109 Z1930 109),(R (R (R Z7036 u64 64) u70 70) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2719 113),(R (R Z7762 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3866,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1147 u70 70),(R Z5844 u112 112),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1955,Z7079,Z1955,Z1955⟩,⟨Z2734,(R (R Z7768 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z233 65),(R Z5331 u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1316 26),Z6494,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R Z2096 u112 112),Z7253,(R Z2096 u112 112),(R Z2096 u112 112)⟩,Z2876⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5544 u87 87) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1477,Z6806,Z1477,Z1477⟩,⟨(R u109 Z2314 109),Z7497,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3104 u128 128)⟩,⟨⟨Z1030,(R Z5744 u112 112),Z1030,Z1030⟩,⟨Z1771,(R Z6942 u70 70),Z1771,Z1771⟩,⟨Z2575,Z7639,Z2575,Z2575⟩,Z3572⟩⟩,⟨⟨⟨Z35,(R (R Z4362 u62 62) u126 126),Z35,Z35⟩,⟨Z1165,(R Z5867 u112 112),Z1165,Z1165⟩,⟨(R Z1994 u70 70),Z7115,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R Z2782 u126 126),Z7813,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u8 Z363 8),(R Z5379 u96 96),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1371,(R (R Z6626 u64 64) u128 128),Z1371,Z1371⟩,⟨Z2195,Z7398,Z2195,Z2195⟩,(R u113 Z2930 113)⟩,⟨⟨Z941,(R Z5573 u87 87),Z941,Z941⟩,⟨(R Z1517 u77 77),Z6834,(R Z1517 u77 77),(R Z1517 u77 77)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7526,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3236 u64 64)⟩,⟨⟨Z1063,(R (R (R Z5766 u62 62) u96 96) u126 126),Z1063,Z1063⟩,⟨(R u107 Z1818 107),(R Z6964 u70 70),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2633,(R (R Z7672 u64 64) u128 128),Z2633,Z2633⟩,Z3639⟩⟩,⟨⟨⟨(R Z87 u70 70),(R Z4576 u96 96),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1216,(R Z6066 u70 70),Z1216,Z1216⟩,⟨Z2038,(R (R Z7166 u64 64) u128 128),Z2038,Z2038⟩,⟨Z2815,(R (R Z7841 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u26 Z469 26),(R (R (R Z5410 u62 62) u112 112) u126 126),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1404,(R Z6720 u70 70),Z1404,Z1404⟩,⟨(R u107 Z2226 107),Z7428,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2999⟩,⟨⟨Z990,(R Z5669 u96 96),Z990,Z990⟩,⟨Z1581,Z6874,Z1581,Z1581⟩,⟨(R u113 Z2511 113),Z7571,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3372⟩,⟨⟨Z1099,(R (R (R Z5788 u62 62) u96 96) u126 126),Z1099,Z1099⟩,⟨Z1864,(R (R (R Z6981 u64 64) u70 70) u128 128),Z1864,Z1864⟩,⟨Z2662,Z7695,Z2662,Z2662⟩,Z3760⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R Z4676 u112 112),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1293,Z6306,Z1293,Z1293⟩,⟨(R u8 Z2058 8),Z7215,(R u8 Z2058 8),(R u8 Z2058 8)⟩,Z2844⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z5502 u112 112),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u26 (R u12 Z1425 12) 26),(R (R Z6747 u64 64) u128 128),(R u26 (R u12 Z1425 12) 26),(R u26 (R u12 Z1425 12) 26)⟩,⟨(R u43 Z2248 43),Z7459,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3052⟩,⟨⟨Z1006,(R Z5709 u96 96),Z1006,Z1006⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z6902 u70 70),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2528 49),Z7613,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3496⟩,⟨⟨Z1115,(R Z5818 u112 112),Z1115,Z1115⟩,⟨Z1884,(R Z7018 u70 70),Z1884,Z1884⟩,⟨Z2679,(R (R Z7732 u64 64) u128 128),Z2679,Z2679⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1152,(R (R Z5850 u62 62) u126 126),Z1152,Z1152⟩,⟨Z1962,(R (R Z7094 u64 64) u128 128),Z1962,Z1962⟩,⟨Z2757,(R (R Z7781 u64 64) u128 128),Z2757,Z2757⟩⟩,⟨⟨(R u8 Z263 8),(R (R (R Z5338 u62 62) u87 87) u126 126),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u26 Z1320 26),(R (R Z6530 u64 64) u128 128),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R (R Z2101 u72 72) u112 112),(R (R Z7264 u64 64) u128 128),(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,Z2885⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R (R Z5549 u62 62) u87 87) u96 96) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1490,Z6813,Z1490,Z1490⟩,⟨(R u109 Z2323 109),Z7503,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u45 Z3121 45)⟩,⟨⟨Z1034,Z5749,Z1034,Z1034⟩,⟨Z1775,(R Z6946 u70 70),Z1775,Z1775⟩,⟨(R u49 Z2588 49),Z7647,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3601⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4408 u87 87),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1173,(R (R Z5872 u62 62) u126 126),Z1173,Z1173⟩,⟨Z2017,Z7131,Z2017,Z2017⟩,⟨(R Z2786 u126 126),(R (R Z7822 u64 64) u128 128),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u8 Z372 8),Z5384,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1388,(R (R Z6670 u64 64) u128 128),Z1388,Z1388⟩,⟨Z2201,Z7406,Z2201,Z2201⟩,Z2946⟩,⟨⟨Z959,(R (R Z5578 u87 87) u112 112),Z959,Z959⟩,⟨Z1521,(R (R Z6838 u64 64) u128 128),Z1521,Z1521⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7551 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3255⟩,⟨⟨Z1076,(R (R (R Z5772 u62 62) u96 96) u126 126),Z1076,Z1076⟩,⟨(R u107 Z1830 107),(R Z6969 u70 70),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2646,Z7676,Z2646,Z2646⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4584 u62 62) u96 96) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u8 Z1220 8),(R Z6086 u70 70),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2046 u111 111),(R (R Z7172 u64 64) u128 128),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2821,(R (R Z7845 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R (R Z5429 u62 62) u87 87) u126 126),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1410,(R Z6726 u70 70),Z1410,Z1410⟩,⟨(R u107 Z2232 107),(R (R Z7433 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u43 Z3016 43)⟩,⟨⟨Z994,(R (R Z5678 u62 62) u126 126),Z994,Z994⟩,⟨Z1590,(R (R Z6882 u64 64) u128 128),Z1590,Z1590⟩,⟨(R u113 Z2515 113),Z7576,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3380⟩,⟨⟨Z1103,(R (R Z5794 u62 62) u126 126),Z1103,Z1103⟩,⟨Z1870,(R Z6988 u70 70),Z1870,Z1870⟩,⟨Z2666,(R (R Z7704 u64 64) u128 128),Z2666,Z2666⟩,Z3764⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4688 u62 62) u126 126),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1302 u90 90),Z6354,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u8 Z2062 8),(R (R Z7226 u64 64) u128 128),(R u8 Z2062 8),(R u8 Z2062 8)⟩,Z2852⟩,⟨⟨(R (R Z639 u14 14) u15 15),(R (R Z5522 u87 87) u96 96),(R (R Z639 u14 14) u15 15),(R (R Z639 u14 14) u15 15)⟩,⟨(R u12 Z1430 12),Z6760,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u43 (R u12 Z2252 12) 43),Z7469,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,(R Z3078 u64 64)⟩,⟨⟨Z1017,(R Z5713 u96 96),Z1017,Z1017⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6911 u70 70),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2532 49),Z7619,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3506⟩,⟨⟨Z1126,(R Z5828 u112 112),Z1126,Z1126⟩,⟨Z1888,(R Z7024 u70 70),Z1888,Z1888⟩,⟨(R u49 Z2692 49),(R (R Z7753 u64 64) u128 128),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1156,(R Z5856 u112 112),Z1156,Z1156⟩,⟨Z1980,Z7104,Z1980,Z1980⟩,⟨Z2763,(R (R Z7786 u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨(R u79 Z341 79),Z5364,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1324 26),Z6562,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7278,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2890 u128 128)⟩,⟨⟨Z921,(R (R (R Z5557 u62 62) u87 87) u126 126),Z921,Z921⟩,⟨Z1499,Z6822,Z1499,Z1499⟩,⟨(R u45 Z2330 45),Z7508,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 Z3150 109)⟩,⟨⟨Z1038,(R Z5754 u96 96),Z1038,Z1038⟩,⟨Z1780,(R Z6954 u70 70),Z1780,Z1780⟩,⟨(R u113 Z2605 113),Z7654,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4496 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1206,Z6022,Z1206,Z1206⟩,⟨Z2023,(R (R Z7144 u64 64) u128 128),Z2023,Z2023⟩,⟨Z2797,(R (R Z7829 u64 64) u128 128),Z2797,Z2797⟩⟩,⟨⟨Z406,Z5389,Z406,Z406⟩,⟨Z1392,(R (R Z6698 u64 64) u128 128),Z1392,Z1392⟩,⟨Z2206,Z7414,Z2206,Z2206⟩,Z2975⟩,⟨⟨Z972,(R (R (R Z5584 u62 62) u87 87) u126 126),Z972,Z972⟩,⟨(R u78 Z1553 78),Z6851,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u49 Z2497 49),Z7562,(R u49 Z2497 49),(R u49 Z2497 49)⟩,(R (R Z3262 u111 111) u128 128)⟩,⟨⟨(R Z1090 u87 87),(R (R Z5779 u96 96) u112 112),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1849,(R Z6973 u70 70),Z1849,Z1849⟩,⟨Z2650,(R (R Z7681 u64 64) u128 128),Z2650,Z2650⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4604 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R (R Z1248 u72 72) u87 87) u96 96),Z6174,(R (R (R Z1248 u72 72) u87 87) u96 96),(R (R (R Z1248 u72 72) u87 87) u96 96)⟩,⟨Z2050,Z7193,Z2050,Z2050⟩,⟨(R Z2835 u87 87),(R (R Z7851 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u107 (R u79 Z551 79) 107),(R (R (R Z5471 u62 62) u96 96) u126 126),(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨(R u26 Z1414 26),Z6733,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2239 107),(R (R Z7443 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u107 Z3033 107)⟩,⟨⟨Z998,(R Z5688 u112 112),Z998,Z998⟩,⟨(R u79 Z1617 79),(R Z6889 u70 70),(R u79 Z1617 79),(R u79 Z1617 79)⟩,⟨(R u113 Z2519 113),(R (R Z7587 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3433⟩,⟨⟨Z1107,(R (R Z5800 u62 62) u126 126),Z1107,Z1107⟩,⟨Z1876,(R Z6998 u70 70),Z1876,Z1876⟩,⟨Z2671,(R (R Z7717 u64 64) u128 128),Z2671,Z2671⟩,Z3773⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z4720,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u26 Z1308 26),(R (R Z6398 u64 64) u128 128),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2066,Z7233,Z2066,Z2066⟩,(R Z2864 u64 64)⟩,⟨⟨(R u78 Z716 78),(R (R Z5532 u87 87) u96 96),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R (R Z1461 u90 90) u96 96),Z6783,(R (R Z1461 u90 90) u96 96),(R (R Z1461 u90 90) u96 96)⟩,⟨(R (R Z2294 u76 76) u112 112),Z7477,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3093⟩,⟨⟨Z1021,(R Z5727 u112 112),Z1021,Z1021⟩,⟨Z1731,(R Z6932 u70 70),Z1731,Z1731⟩,⟨(R u113 Z2552 113),Z7628,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3524⟩,⟨⟨Z1134,(R (R Z5833 u62 62) u126 126),Z1134,Z1134⟩,⟨(R u109 Z1918 109),(R Z7032 u70 70),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2713 113),Z7757,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4282,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1160,(R Z5863 u112 112),Z1160,Z1160⟩,⟨Z1990,Z7111,Z1990,Z1990⟩,⟨Z2773,(R (R Z7796 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R u8 Z356 8),(R Z5373 u96 96),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u26 Z1330 26),Z6594,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2175,Z7288,Z2175,Z2175⟩,(R u49 Z2902 49)⟩,⟨⟨Z932,(R Z5566 u87 87),Z932,Z932⟩,⟨Z1510,(R (R Z6828 u64 64) u128 128),Z1510,Z1510⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7517,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3226⟩,⟨⟨Z1042,(R (R (R Z5759 u62 62) u96 96) u126 126),Z1042,Z1042⟩,⟨(R u43 Z1789 43),(R Z6960 u70 70),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2616 113),(R (R Z7666 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4546 u62 62) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1210,(R Z6046 u70 70),Z1210,Z1210⟩,⟨Z2029,Z7159,Z2029,Z2029⟩,⟨Z2809,Z7834,Z2809,Z2809⟩⟩,⟨⟨(R u65 Z440 65),(R Z5398 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1397,(R Z6714 u70 70),Z1397,Z1397⟩,⟨(R u43 Z2222 43),(R (R Z7422 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R (R Z2995 u90 90) u126 126)⟩,⟨⟨(R Z985 u87 87),(R (R Z5661 u62 62) u126 126),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1574,Z6865,Z1574,Z1574⟩,⟨(R u113 Z2507 113),Z7567,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3322⟩,⟨⟨Z1095,(R (R (R Z5784 u62 62) u96 96) u126 126),Z1095,Z1095⟩,⟨Z1858,(R Z6977 u70 70),Z1858,Z1858⟩,⟨Z2654,(R (R Z7686 u64 64) u128 128),Z2654,Z2654⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4628,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1253 u72 72) u96 96),Z6214,(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨Z2054,Z7203,Z2054,Z2054⟩,(R Z2839 u87 87)⟩,⟨⟨(R u107 Z558 107),(R (R Z5486 u62 62) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1420,Z6739,Z1420,Z1420⟩,⟨(R u43 Z2243 43),Z7451,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u107 Z3042 107)⟩,⟨⟨Z1002,(R Z5701 u112 112),Z1002,Z1002⟩,⟨Z1630,(R Z6896 u70 70),Z1630,Z1630⟩,⟨(R u49 Z2524 49),Z7601,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3488⟩,⟨⟨Z1111,(R Z5810 u112 112),Z1111,Z1111⟩,⟨Z1880,(R Z7006 u70 70),Z1880,Z1880⟩,⟨Z2675,(R (R Z7726 u64 64) u128 128),Z2675,Z2675⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4732 u62 62) u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1312 26),Z6466,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2076,Z7244,Z2076,Z2076⟩,Z2869⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R Z5538 u87 87),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨Z1466,Z6791,Z1466,Z1466⟩,⟨(R u45 Z2307 45),(R (R Z7487 u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3100 u128 128)⟩,⟨⟨Z1026,(R Z5738 u112 112),Z1026,Z1026⟩,⟨Z1756,(R Z6937 u70 70),Z1756,Z1756⟩,⟨(R u113 Z2556 113),Z7634,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3546⟩,⟨⟨Z1143,Z5839,Z1143,Z1143⟩,⟨(R u109 Z1931 109),(R (R Z7052 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2720 113),Z7763,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1149,(R (R (R Z5845 u62 62) u112 112) u126 126),Z1149,Z1149⟩,⟨Z1956,(R (R Z7081 u64 64) u128 128),Z1956,Z1956⟩,⟨Z2750,(R (R Z7775 u64 64) u128 128),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z239 65),(R Z5332 u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1317 26),Z6498,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R (R Z2097 u72 72) u112 112),Z7255,(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,Z2878⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5545 u87 87) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1487,Z6807,Z1487,Z1487⟩,⟨(R u109 Z2315 109),(R (R Z7500 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3105⟩,⟨⟨Z1031,(R (R (R Z5745 u62 62) u112 112) u126 126),Z1031,Z1031⟩,⟨Z1772,(R Z6943 u70 70),Z1772,Z1772⟩,⟨(R u49 Z2576 49),Z7641,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4364 u62 62) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1166,(R (R (R Z5868 u62 62) u112 112) u126 126),Z1166,Z1166⟩,⟨(R Z1995 u70 70),(R (R Z7117 u64 64) u128 128),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2783,(R (R Z7814 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R u8 Z365 8),(R (R (R Z5380 u62 62) u96 96) u126 126),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1383,Z6638,Z1383,Z1383⟩,⟨Z2196,Z7399,Z2196,Z2196⟩,(R u113 Z2934 113)⟩,⟨⟨Z953,(R (R (R Z5575 u62 62) u87 87) u126 126),Z953,Z953⟩,⟨(R Z1518 u77 77),Z6835,(R Z1518 u77 77),(R Z1518 u77 77)⟩,⟨(R Z2456 u64 64),(R (R Z7530 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3248⟩,⟨⟨Z1064,(R Z5767 u96 96),Z1064,Z1064⟩,⟨(R u107 Z1819 107),(R Z6965 u70 70),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2639,Z7673,Z2639,Z2639⟩,Z3641⟩⟩,⟨⟨⟨Z88,(R (R (R Z4581 u62 62) u96 96) u126 126),Z88,Z88⟩,⟨(R u8 Z1217 8),(R Z6070 u70 70),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2041,Z7167,Z2041,Z2041⟩,⟨Z2816,(R (R Z7842 u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),(R (R Z5413 u62 62) u126 126),(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨Z1407,(R Z6721 u70 70),Z1407,Z1407⟩,⟨(R u107 Z2228 107),Z7429,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u43 Z3005 43)⟩,⟨⟨Z991,(R (R (R Z5670 u62 62) u96 96) u126 126),Z991,Z991⟩,⟨Z1583,(R (R Z6877 u64 64) u128 128),Z1583,Z1583⟩,⟨(R u113 Z2512 113),Z7572,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3373⟩,⟨⟨Z1100,Z5789,Z1100,Z1100⟩,⟨Z1866,(R Z6985 u70 70),Z1866,Z1866⟩,⟨Z2663,(R (R Z7696 u64 64) u128 128),Z2663,Z2663⟩,Z3761⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4680,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1296,Z6334,Z1296,Z1296⟩,⟨(R u8 Z2059 8),Z7220,(R u8 Z2059 8),(R u8 Z2059 8)⟩,Z2846⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z5504 u62 62) u126 126),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u26 Z1426 26),Z6750,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R (R Z7460 u64 64) u128 128),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,Z3067⟩,⟨⟨Z1007,(R Z5710 u96 96),Z1007,Z1007⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6904 u70 70),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2529 49),Z7614,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3498⟩,⟨⟨Z1122,Z5819,Z1122,Z1122⟩,⟨Z1885,(R (R (R Z7021 u64 64) u70 70) u128 128),Z1885,Z1885⟩,⟨Z2680,Z7739,Z2680,Z2680⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1153,(R (R Z5852 u62 62) u126 126),Z1153,Z1153⟩,⟨Z1970,Z7095,Z1970,Z1970⟩,⟨(R Z2758 u62 62),Z7782,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨(R Z272 u14 14),(R Z5353 u96 96),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u26 Z1321 26),Z6534,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7271 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2887 u128 128)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5550 u87 87) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1493,Z6814,Z1493,Z1493⟩,⟨(R u109 Z2325 109),Z7504,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 Z3143 109)⟩,⟨⟨Z1035,(R (R Z5750 u62 62) u126 126),Z1035,Z1035⟩,⟨Z1777,(R Z6947 u70 70),Z1777,Z1777⟩,⟨(R u113 Z2602 113),Z7648,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4414 u62 62) u87 87) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1201,(R Z5954 u70 70),Z1201,Z1201⟩,⟨Z2018,Z7135,Z2018,Z2018⟩,⟨Z2787,Z7823,Z2787,Z2787⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z5385 u112 112),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1389,Z6674,Z1389,Z1389⟩,⟨Z2202,(R (R Z7410 u64 64) u128 128),Z2202,Z2202⟩,Z2949⟩,⟨⟨Z960,(R (R (R (R Z5579 u62 62) u87 87) u112 112) u126 126),Z960,Z960⟩,⟨(R u26 Z1524 26),(R (R Z6847 u64 64) u128 128),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u49 Z2490 49),Z7552,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨Z1077,(R Z5773 u96 96),Z1077,Z1077⟩,⟨Z1833,(R (R (R Z6970 u64 64) u70 70) u128 128),Z1833,Z1833⟩,⟨Z2647,(R (R Z7677 u64 64) u128 128),Z2647,Z2647⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4588 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u8 Z1221 8),(R Z6094 u70 70),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2047 u111 111),Z7189,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2827,(R (R Z7847 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨Z512,Z5451,Z512,Z512⟩,⟨Z1411,(R Z6727 u70 70),Z1411,Z1411⟩,⟨(R u107 Z2233 107),Z7434,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u43 Z3018 43)⟩,⟨⟨Z995,(R Z5682 u112 112),Z995,Z995⟩,⟨(R u79 Z1610 79),(R (R Z6883 u64 64) u128 128),(R u79 Z1610 79),(R u79 Z1610 79)⟩,⟨(R u113 Z2516 113),(R (R Z7577 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3392⟩,⟨⟨Z1104,Z5795,Z1104,Z1104⟩,⟨Z1873,(R (R (R Z6991 u64 64) u70 70) u128 128),Z1873,Z1873⟩,⟨Z2667,Z7708,Z2667,Z2667⟩,Z3765⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R (R Z4702 u62 62) u112 112) u126 126),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1304 u90 90),Z6366,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2063,Z7227,Z2063,Z2063⟩,Z2853⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z5524 u87 87),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u12 Z1432 12),(R (R Z6763 u64 64) u128 128),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u107 Z2270 107),(R (R Z7473 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3080⟩,⟨⟨Z1018,(R (R (R Z5715 u62 62) u96 96) u126 126),Z1018,Z1018⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6912 u70 70),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2549 113),(R (R Z7622 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3517⟩,⟨⟨Z1128,(R Z5829 u112 112),Z1128,Z1128⟩,⟨Z1889,(R (R (R Z7026 u64 64) u70 70) u128 128),Z1889,Z1889⟩,⟨(R u49 Z2694 49),Z7754,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4258 u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1157,(R (R Z5858 u62 62) u126 126),Z1157,Z1157⟩,⟨Z1981,(R (R Z7106 u64 64) u128 128),Z1981,Z1981⟩,⟨Z2764,(R (R Z7790 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨(R u79 Z344 79),Z5366,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1325 26),(R (R Z6566 u64 64) u128 128),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7282 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z2891 u128 128)⟩,⟨⟨Z922,(R Z5559 u87 87),Z922,Z922⟩,⟨Z1501,Z6823,Z1501,Z1501⟩,⟨(R u45 Z2331 45),(R (R Z7511 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 Z3151 109)⟩,⟨⟨Z1039,(R (R Z5756 u96 96) u112 112),Z1039,Z1039⟩,⟨Z1781,(R Z6955 u70 70),Z1781,Z1781⟩,⟨(R u113 Z2612 113),Z7656,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4506 u62 62) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u8 Z1207 8),(R (R Z6026 u64 64) u128 128),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2025,(R (R Z7151 u64 64) u128 128),Z2025,Z2025⟩,⟨Z2802,(R (R Z7831 u64 64) u128 128),Z2802,Z2802⟩⟩,⟨⟨(R u1 Z414 1),(R Z5392 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1393,(R (R Z6706 u64 64) u128 128),Z1393,Z1393⟩,⟨(R u43 Z2212 43),Z7417,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2986⟩,⟨⟨Z982,(R (R (R Z5586 u62 62) u87 87) u126 126),Z982,Z982⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),Z6854,(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨(R u49 Z2500 49),(R (R Z7563 u64 64) u128 128),(R u49 Z2500 49),(R u49 Z2500 49)⟩,(R Z3263 u111 111)⟩,⟨⟨(R Z1091 u87 87),(R (R Z5780 u96 96) u112 112),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1850,(R Z6974 u70 70),Z1850,Z1850⟩,⟨Z2651,Z7682,Z2651,Z2651⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4608,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1250 u72 72) u87 87),Z6186,(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨Z2051,Z7195,Z2051,Z2051⟩,⟨(R Z2836 u87 87),(R (R Z7852 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u107 Z554 107),Z5473,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u26 (R u12 Z1416 12) 26),Z6734,(R u26 (R u12 Z1416 12) 26),(R u26 (R u12 Z1416 12) 26)⟩,⟨(R u107 Z2240 107),Z7444,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u107 Z3035 107)⟩,⟨⟨Z999,(R (R Z5691 u62 62) u126 126),Z999,Z999⟩,⟨(R (R Z1620 u87 87) u96 96),(R Z6891 u70 70),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u113 Z2521 113),Z7593,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3434⟩,⟨⟨Z1108,(R (R Z5805 u62 62) u126 126),Z1108,Z1108⟩,⟨Z1877,(R (R (R Z7000 u64 64) u70 70) u128 128),Z1877,Z1877⟩,⟨Z2672,Z7718,Z2672,Z2672⟩,Z3774⟩⟩,⟨⟨⟨Z194,(R (R Z4722 u62 62) u126 126),Z194,Z194⟩,⟨(R u26 Z1309 26),(R (R Z6446 u64 64) u128 128),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u8 Z2067 8),Z7234,(R u8 Z2067 8),(R u8 Z2067 8)⟩,(R Z2865 u64 64)⟩,⟨⟨(R u78 (R (R Z722 u70 70) u77 77) 78),(R Z5533 u87 87),(R u78 (R (R Z722 u70 70) u77 77) 78),(R u78 (R (R Z722 u70 70) u77 77) 78)⟩,⟨(R (R (R Z1462 u76 76) u90 90) u96 96),Z6784,(R (R (R Z1462 u76 76) u90 90) u96 96),(R (R (R Z1462 u76 76) u90 90) u96 96)⟩,⟨(R u45 Z2299 45),(R (R Z7478 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3094⟩,⟨⟨Z1022,(R (R Z5730 u62 62) u126 126),Z1022,Z1022⟩,⟨Z1742,(R Z6933 u70 70),Z1742,Z1742⟩,⟨(R u113 Z2553 113),(R (R Z7629 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3525⟩,⟨⟨Z1136,(R (R Z5835 u62 62) u126 126),Z1136,Z1136⟩,⟨(R u109 Z1924 109),(R (R (R Z7033 u64 64) u70 70) u128 128),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2714 113),(R (R Z7758 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4294 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1161,(R (R (R Z5864 u62 62) u112 112) u126 126),Z1161,Z1161⟩,⟨(R Z1991 u70 70),Z7112,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2776,(R (R Z7802 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R u8 Z357 8),(R Z5376 u96 96),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1360,(R (R Z6597 u64 64) u128 128),Z1360,Z1360⟩,⟨Z2176,(R (R Z7289 u64 64) u128 128),Z2176,Z2176⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z933 u90 90),(R (R Z5567 u87 87) u112 112),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R Z1513 u77 77),Z6829,(R Z1513 u77 77),(R Z1513 u77 77)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7518,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R Z3232 u64 64)⟩,⟨⟨Z1044,(R Z5761 u96 96),Z1044,Z1044⟩,⟨(R u43 Z1792 43),(R Z6961 u70 70),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2617 113),Z7667,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4548 u62 62) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u8 Z1211 8),(R Z6054 u70 70),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2032,Z7160,Z2032,Z2032⟩,⟨Z2810,(R (R Z7836 u64 64) u128 128),Z2810,Z2810⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5401 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1398,(R Z6716 u70 70),Z1398,Z1398⟩,⟨(R u43 Z2223 43),Z7423,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z2996 u90 90)⟩,⟨⟨Z986,(R Z5664 u96 96),Z986,Z986⟩,⟨Z1576,(R (R Z6868 u64 64) u128 128),Z1576,Z1576⟩,⟨(R u113 Z2508 113),Z7568,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3325⟩,⟨⟨Z1096,(R Z5785 u96 96),Z1096,Z1096⟩,⟨Z1859,(R Z6978 u70 70),Z1859,Z1859⟩,⟨Z2659,(R (R Z7687 u64 64) u128 128),Z2659,Z2659⟩,Z3756⟩⟩,⟨⟨⟨Z139,(R (R Z4642 u62 62) u126 126),Z139,Z139⟩,⟨(R u26 Z1255 26),Z6218,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2055,Z7209,Z2055,Z2055⟩,Z2840⟩,⟨⟨(R u12 Z573 12),(R (R Z5492 u62 62) u126 126),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u12 Z1421 12),Z6743,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u43 Z2244 43),(R (R Z7452 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u107 Z3044 107)⟩,⟨⟨Z1003,(R (R Z5703 u62 62) u126 126),Z1003,Z1003⟩,⟨Z1636,(R Z6897 u70 70),Z1636,Z1636⟩,⟨(R u49 Z2525 49),(R (R Z7604 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3489⟩,⟨⟨Z1112,(R (R Z5812 u62 62) u126 126),Z1112,Z1112⟩,⟨Z1881,(R (R (R Z7008 u64 64) u70 70) u128 128),Z1881,Z1881⟩,⟨Z2676,Z7728,Z2676,Z2676⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5325 u62 62) u126 126),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1313 26),Z6470,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2078,(R (R Z7247 u64 64) u128 128),Z2078,Z2078⟩,Z2870⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R (R Z5540 u62 62) u87 87) u126 126),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨Z1467,(R (R Z6792 u64 64) u128 128),Z1467,Z1467⟩,⟨(R u45 Z2309 45),(R (R Z7488 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3101 u128 128)⟩,⟨⟨Z1027,Z5739,Z1027,Z1027⟩,⟨Z1768,(R Z6939 u70 70),Z1768,Z1768⟩,⟨(R u113 Z2557 113),Z7636,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3547⟩,⟨⟨(R Z1144 u70 70),(R (R Z5841 u62 62) u126 126),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1939,Z7070,Z1939,Z1939⟩,⟨(R u113 Z2725 113),Z7764,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30136 ok30136)
