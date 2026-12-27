import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s19744 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131951999451166) (lf 57349) (lf 57349)) (node (lf 35737416622125) (lf 134151425392676) (lf 35737416622125) (lf 35737416622125)) (lf 990910679573102740) (lf 3440927)) (node (node (lf 1400971) (lf 113254932774958) (lf 1400971) (lf 1400971)) (node (lf 12886393000) (lf 6936768495413189017636) (lf 12886393000) (lf 12886393000)) (lf 15101296848) (lf 3408225)) (node (node (lf 1261056275853262856) (lf 1008911876090331200) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 106115691372703) (lf 8781713142954398154832) (lf 106115691372703) (lf 106115691372703)) (lf 16040943819) (lf 139651063988270)) (node (node (lf 57727649128487) (lf 114358336749576) (lf 57727649128487) (lf 57727649128487)) (lf 7969930299079227113608) (lf 16443654372) (lf 864774696439644184))) (node (node (node (lf 7158066364012550996100) (lf 102265856147496) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 106114751766697) (lf 134151828045866) (lf 106114751766697) (lf 106114751766697)) (lf 135254427353238) (lf 3391797)) (node (node (lf 113810124955783) (lf 8855274924974350483510) (lf 113810124955783) (lf 113810124955783)) (node (lf 138001528627387) (lf 103365233573926) (lf 138001528627387) (lf 138001528627387)) (lf 7315726437) (lf 3309935)) (node (node (lf 12550627475) (lf 131954281152576) (lf 12550627475) (lf 12550627475)) (lf 106115691421873) (lf 69826572574799) (lf 1597516)) (node (node (lf 128104447385737) (lf 130851011411976) (lf 128104447385737) (lf 128104447385737)) (lf 12322920481182758551622) (lf 13872496543863466164312) (lf 116558433779736))) (node (node (node (lf 13221798021) (lf 123156577386536) (lf 13221798021) (lf 13221798021)) (node (lf 4094058533) (lf 1458226) (lf 4094058533) (lf 4094058533)) (lf 15101272217) (lf 3547567)) (node (node (lf 12013707411) (lf 8855392018564662329398) (lf 12013707411) (lf 12013707411)) (node (lf 4362575931) (lf 8707709976285125509168) (lf 4362575931) (lf 4362575931)) (lf 9003074085041038983332) (lf 3383707)) (node (node (lf 104464276209806) (lf 15033172044) (lf 104464276209806) (lf 104464276209806)) (lf 954873085387358340) (lf 62129856946225) (lf 711652307095502872)) (node (node (lf 59926672416811) (lf 93468420816916) (lf 59926672416811) (lf 59926672416811)) (lf 53331750412361) (lf 1720444884832141374) (lf 864777994169073694))) (node (node (node (lf 4899282953) (lf 123156845821996) (lf 4899282953) (lf 4899282953)) (node (lf 11437512784544503578646) (lf 134155988795496) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1810525) (lf 3440975)) (node (node (lf 3691192343) (lf 927843783054819386) (lf 3691192343) (lf 3691192343)) (node (lf 35738356146207) (lf 9002857882564526833714) (lf 35738356146207) (lf 35738356146207)) (lf 108807751456828358694338600) (lf 1080971123556745246)) (node (node (lf 1026915284114751620) (lf 14228062292) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 57729259970569) (lf 132507057856689) (lf 83567984361496)) (node (node (lf 11879686309) (lf 6494019607249497178132) (lf 11879686309) (lf 11879686309)) (lf 132505178595529) (lf 3293449) (lf 102265185058846)))) (node (node (node (node (lf 1106053) (lf 94569274638376) (lf 1106053) (lf 1106053)) (node (lf 4362477615) (lf 97867675353126) (lf 4362477615) (lf 4362477615)) (lf 974937) (lf 3178789)) (node (node (lf 13624500363) (lf 13825065006) (lf 13624500363) (lf 13624500363)) (node (lf 1531963) (lf 6936777502612443775012) (lf 1531963) (lf 1531963)) (lf 1990885) (lf 3514795)) (node (node (lf 14563877013) (lf 7822347334334842257472) (lf 14563877013) (lf 14563877013)) (node (lf 140200551866551) (lf 130857453863016) (lf 140200551866551) (lf 140200551866551)) (lf 1941613) (lf 13087719478)) (node (node (lf 57727112224777) (lf 90169080578056) (lf 57727112224777) (lf 57727112224777)) (lf 8560262142083443753096) (lf 2023543) (lf 9371810764144247308312))) (node (node (node (lf 2483200005) (lf 8265006128515753967656) (lf 2483200005) (lf 2483200005)) (node (lf 105564995944616) (lf 104465416306736) (lf 105564995944616) (lf 105564995944616)) (lf 8120901717) (lf 3408183)) (node (node (lf 113260302033034) (lf 7822284278442500816950) (lf 113260302033034) (lf 113260302033034)) (node (lf 105015911276715) (lf 6567833617236861780010) (lf 105015911276715) (lf 105015911276715)) (lf 7315693637) (lf 3252619)) (node (node (lf 1548437) (lf 139650862661696) (lf 1548437) (lf 1548437)) (lf 565315) (lf 110620845065368920025317422) (lf 15033172003)) (node (node (lf 8560081976655523119240) (lf 134149948997646) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12322920480632667160590) (lf 1693419988264484952) (lf 131951596797976))) (node (node (node (lf 2617368583) (lf 11275272232) (lf 2617368583) (lf 2617368583)) (node (lf 7852154917) (lf 127555966140476) (lf 7852154917) (lf 7852154917)) (lf 761883) (lf 3293509)) (node (node (lf 1220629) (lf 1008906380142968886) (lf 1220629) (lf 1220629)) (node (lf 12953559227) (lf 8560226095687728234544) (lf 12953559227) (lf 12953559227)) (lf 16577798375) (lf 3539327)) (node (node (lf 319523) (lf 17046683724) (lf 319523) (lf 319523)) (lf 5302198343) (lf 62129722695761) (lf 7600770210677578252312)) (node (node (lf 33538393350181) (lf 127553281785876) (lf 33538393350181) (lf 33538393350181)) (lf 7583965263) (lf 140204310388927) (lf 10603577374))) (node (node (node (lf 110511187370119) (lf 837769590141796398) (lf 110511187370119) (lf 110511187370119)) (node (lf 12282388631) (lf 1933420) (lf 12282388631) (lf 12282388631)) (lf 15101305045) (lf 3391829)) (node (node (lf 10268893319) (lf 8855392020763685584954) (lf 10268893319) (lf 10268893319)) (node (lf 34638576148511) (lf 7674728343549600366652) (lf 34638576148511) (lf 34638576148511)) (lf 132506789159081) (lf 92369915854888)) (node (node (lf 88859811120682653817520134) (lf 1144037459111116896) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 99135754527527676485861384) (lf 1085498367919587504) (lf 1143997876691910680)) (node (node (lf 15906218149) (lf 6936777493816350752788) (lf 15906218149) (lf 15906218149)) (lf 131955422773448) (lf 3440913) (lf 8265006123018195828766)))) (node (node (node (node (lf 1138823) (lf 954855485616799784) (lf 1138823) (lf 1138823)) (node (lf 3288703017) (lf 1359910) (lf 3288703017) (lf 3288703017)) (lf 974871) (lf 3162407)) (node (node (lf 1171471) (lf 15033172014) (lf 1171471) (lf 1171471)) (node (lf 33539064487963) (lf 8707709969688055742500) (lf 33539064487963) (lf 33539064487963)) (lf 1990887) (lf 3178857)) (node (node (lf 3959644179) (lf 8265096213702441074752) (lf 3959644179) (lf 3959644179)) (lf 1144019871287656606) (lf 110016382146554406048989228) (lf 12886237248)) (node (node (lf 11879653543) (lf 7231970428395444469768) (lf 11879653543) (lf 11879653543)) (lf 13893197963) (lf 7986896951) (lf 83570937397272))) (node (node (node (lf 10000343173) (lf 1008898681950797864) (lf 10000343173) (lf 10000343173)) (node (lf 3959873587) (lf 129754184122416) (lf 3959873587) (lf 3959873587)) (lf 6510288921) (lf 3391803)) (node (node (lf 5435940873) (lf 7822320307239519846454) (lf 5435940873) (lf 5435940873)) (node (lf 138001260109995) (lf 96768432144426) (lf 138001260109995) (lf 138001260109995)) (lf 15638241477) (lf 3449251)) (node (node (lf 1302559) (lf 116561655005256) (lf 1302559) (lf 1302559)) (lf 1663171) (lf 140203773485263) (lf 1144037463741677664)) (node (node (lf 90068884532266470469812234) (lf 103363622961166) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 1071971074416656582) (lf 8523833403) (lf 756691601904173086))) (node (node (node (lf 13355786375) (lf 11543101484) (lf 13355786375) (lf 13355786375)) (node (lf 7852236821) (lf 134153170223166) (lf 7852236821) (lf 7852236821)) (lf 1558312547454107674) (lf 3408201)) (node (node (lf 14295408787) (lf 12214796342) (lf 14295408787) (lf 14295408787)) (node (lf 1564735) (lf 8707908134668730171440) (lf 1564735) (lf 1564735)) (lf 16577781927) (lf 10939990040)) (node (node (lf 1400995) (lf 123159127523406) (lf 1400995) (lf 1400995)) (lf 13490512007) (lf 13577312605488510795824) (lf 9371657641756916432920)) (node (node (lf 97318390292645) (lf 6272631656766815633428) (lf 97318390292645) (lf 97318390292645)) (lf 62128917192781) (lf 140204243271870) (lf 100066161770526))) (node (node (node (lf 900803497552822404) (lf 900822184887795758) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12282290327) (lf 91270471270436) (lf 12282290327) (lf 12282290327)) (lf 1585320401323098192) (lf 3359063)) (node (node (lf 10671546503) (lf 9371954898024021098554) (lf 10671546503) (lf 10671546503)) (node (lf 69823216705567) (lf 134153036005436) (lf 69823216705567) (lf 69823216705567)) (lf 1080992018976014504) (lf 13087604776)) (node (node (lf 1035920284480454790) (lf 17046683768) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 119311039013061) (lf 16846332147) (lf 8855256894083166552088)) (node (node (lf 34637904994347) (lf 91270471270436) (lf 34637904994347) (lf 34637904994347)) (lf 64327135043605) (lf 3522835) (lf 927828389892030494)))) (node (node (node (node (lf 1204363) (lf 1144006672784932904) (lf 1204363) (lf 1204363)) (node (lf 4362477609) (lf 107763548586026) (lf 4362477609) (lf 4362477609)) (lf 1777815) (lf 3162411)) (node (node (lf 5301985295) (lf 837769591349788726) (lf 5301985295) (lf 5301985295)) (node (lf 94902964506261946789871642) (lf 134151425392676) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 1925283) (lf 3178861)) (node (node (lf 1532059) (lf 9371900858127027437632) (lf 1532059) (lf 1532059)) (lf 1441187619047702576) (lf 131957302050988) (lf 13423108168)) (node (node (lf 97318121808009) (lf 107761266884616) (lf 97318121808009) (lf 97318121808009)) (lf 12249052440094493458500) (lf 17114783975) (lf 113259898847256))) (node (node (node (lf 1351813) (lf 8265096200508301541416) (lf 1351813) (lf 1351813)) (node (lf 1089973376620322978) (lf 103366038880306) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 15101272277) (lf 3440961)) (node (node (lf 1225023082331226120) (lf 1144014369366573110) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 9224227824150619963546) (lf 114360618450986) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 15906676901) (lf 3187075)) (node (node (lf 1288063580368977934) (lf 13422755912) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 97926681115941660810297348) (lf 1144046262788341966) (lf 1335416)) (node (node (lf 1053944578863022218) (lf 129751902421006) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 1712209) (lf 16846315707) (lf 8264898036627138740254))) (node (node (node (lf 11208417415) (lf 109962706092076) (lf 11208417415) (lf 11208417415)) (node (lf 1387172460931350548) (lf 127557308317776) (lf 1387172460931350548) (lf 1387172460931350548)) (lf 2056395) (lf 3391821)) (node (node (lf 954846693886673028) (lf 105565599039546) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823350956091) (lf 9003074054247129382960) (lf 69823350956091) (lf 69823350956091)) (lf 66528037642281) (lf 107212987285534)) (node (node (lf 774711505958748292) (lf 1008922872817385556) (lf 774711505958748292) (lf 774711505958748292)) (lf 57729796874311) (lf 132507192107185) (lf 9371702677753190219800)) (node (node (lf 11611234469) (lf 8707601874500905631764) (lf 11611234469) (lf 11611234469)) (lf 6510223433) (lf 3350935) (lf 7600896314765679738910))) (node (node (node (lf 900812294652502148) (lf 954868679756480558) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12953510041) (lf 8707628904894762926116) (lf 12953510041) (lf 12953510041)) (lf 193520556769360) (lf 3539287)) (node (node (lf 1261021641035644936) (lf 7822320312737077985344) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 69823216607263) (lf 127556503011396) (lf 69823216607263) (lf 69823216607263)) (lf 16846266603) (lf 105564055535662)) (node (node (lf 26940786663461) (lf 96766150443016) (lf 26940786663461) (lf 26940786663461)) (lf 128107668971721) (lf 16846315699) (lf 7822257240352062128152)) (node (node (lf 61026049810447) (lf 107763145932836) (lf 61026049810447) (lf 61026049810447)) (lf 12544308436063486509076) (lf 3473689) (lf 113260301500446))))) (node (node (node (node (node (lf 90117) (lf 10604183582) (lf 90117) (lf 90117)) (node (lf 3288719405) (lf 1343524) (lf 3288719405) (lf 3288719405)) (lf 1098999269854716052) (lf 3473695)) (node (node (lf 1663115) (lf 123151745384494) (lf 1663115) (lf 1663115)) (node (lf 12886392984) (lf 8707655926492527198244) (lf 12886392984) (lf 12886392984)) (lf 106994141370981130044981282) (lf 3440993)) (node (node (lf 1261056275853246472) (lf 105561169952832) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 140200686117047) (lf 129756331606096) (lf 140200686117047) (lf 140200686117047)) (lf 16040943787) (lf 954870335600754742)) (node (node (lf 57727112241161) (lf 127552476479496) (lf 57727112241161) (lf 57727112241161)) (lf 8560226109437932765320) (lf 16443654356) (lf 8265006119719660945432))) (node (node (node (lf 1409359877) (lf 9371783751342576058408) (lf 1409359877) (lf 1409359877)) (node (lf 132503030833321) (lf 1392682) (lf 132503030833321) (lf 132503030833321)) (lf 1777753) (lf 3506485)) (node (node (lf 86871016292486) (lf 837769594302578742) (lf 86871016292486) (lf 86871016292486)) (node (lf 103916399648939) (lf 104464745218086) (lf 103916399648939) (lf 103916399648939)) (lf 7047258181) (lf 3457393)) (node (node (lf 12550627467) (lf 9372026958916594040896) (lf 12550627467) (lf 12550627467)) (lf 12953575601) (lf 69826572574767) (lf 13826023502)) (node (node (lf 11879653513) (lf 90169483231246) (lf 11879653513) (lf 11879653513)) (lf 12322785372643846045710) (lf 1693419988264583272) (lf 8855446045267516456984))) (node (node (node (lf 1006706695) (lf 9371954888128416448552) (lf 1006706695) (lf 1006706695)) (node (lf 4094058517) (lf 104466221613116) (lf 4094058517) (lf 4094058517)) (lf 14564270233) (lf 3178821)) (node (node (lf 12013723795) (lf 116560447045686) (lf 12013723795) (lf 12013723795)) (node (lf 4094124077) (lf 103365904662576) (lf 4094124077) (lf 4094124077)) (lf 7449944167) (lf 3441023)) (node (node (lf 104464276177038) (lf 1144037459110920268) (lf 104464276177038) (lf 104464276177038)) (lf 1026930679425286276) (lf 62129856913489) (lf 6715326495137909162008)) (node (node (lf 33538124898341) (lf 96766955749396) (lf 33538124898341) (lf 33538124898341)) (lf 5436465225) (lf 1720444884832075838) (lf 86866519244830))) (node (node (node (lf 40134926082057) (lf 131952938975276) (lf 40134926082057) (lf 40134926082057)) (node (lf 11437512784544503480342) (lf 1900648) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 6510321749) (lf 3457359)) (node (node (lf 3691241495) (lf 12482871354) (lf 3691241495) (lf 3691241495)) (node (lf 69823350956079) (lf 103366038880306) (lf 69823350956079) (lf 69823350956079)) (lf 128108608430249) (lf 10940039198)) (node (node (lf 30239724216359) (lf 139652204838996) (lf 30239724216359) (lf 30239724216359)) (lf 57729796874249) (lf 132507057660081) (lf 927825091356901400)) (node (node (lf 12685025453) (lf 8707628896098669903892) (lf 12685025453) (lf 12685025453)) (lf 132506252353743) (lf 3326217) (lf 864777994974527518)))) (node (node (node (node (lf 1138821) (lf 819747494782418984) (lf 1138821) (lf 1138821)) (node (lf 62126769446959) (lf 103365233573926) (lf 62126769446959) (lf 62126769446959)) (lf 729111) (lf 3195173)) (node (node (lf 1417355) (lf 1008922871206674478) (lf 1417355) (lf 1417355)) (node (lf 34638710399027) (lf 8707664933691781955620) (lf 34638710399027) (lf 34638710399027)) (lf 1876163) (lf 3539297)) (node (node (lf 14563877001) (lf 8265069192104676802624) (lf 14563877001) (lf 14563877001)) (node (lf 140200551866527) (lf 130857722298476) (lf 140200551866527) (lf 140200551866527)) (lf 62129722662989) (lf 12483584058)) (node (node (lf 57727649128457) (lf 91268592222216) (lf 57727649128457) (lf 57727649128457)) (lf 5302231115) (lf 8121147507) (lf 109961363914776))) (node (node (node (lf 4630683653) (lf 105564391079976) (lf 4630683653) (lf 4630683653)) (node (lf 131954281685164) (lf 107763951239216) (lf 131954281685164) (lf 131954281685164)) (lf 5973385241) (lf 3424567)) (node (node (lf 113260302033030) (lf 8855301946572114755638) (lf 113260302033030) (lf 113260302033030)) (node (lf 105015911211163) (lf 6936768498711723900970) (lf 105015911211163) (lf 105015911211163)) (lf 7315693605) (lf 3375481)) (node (node (lf 1810581) (lf 13422395464) (lf 1810581) (lf 1810581)) (lf 581699) (lf 140203907735787) (lf 15033720928)) (node (node (lf 25841543503883) (lf 1163278) (lf 25841543503883) (lf 25841543503883)) (lf 131405666967755) (lf 1693419988130267224) (lf 10201530392))) (node (node (node (lf 9597689991) (lf 1144006672785539112) (lf 9597689991) (lf 9597689991)) (node (lf 7852154901) (lf 129754989428796) (lf 7852154901) (lf 7852154901)) (lf 1007691) (lf 3342661)) (node (node (lf 46730922074131) (lf 123157516910646) (lf 46730922074131) (lf 46730922074131)) (node (lf 12685107373) (lf 8707800048277673082928) (lf 12685107373) (lf 12685107373)) (lf 15638257863) (lf 900827138058944536)) (node (node (lf 352291) (lf 954876378753957966) (lf 352291) (lf 352291)) (lf 98531217785703672605851654) (lf 62129722695729) (lf 8264852997332330070040)) (node (node (lf 59926672416805) (lf 129752305074196) (lf 59926672416805) (lf 59926672416805)) (lf 53331750395977) (lf 140204511772910) (lf 1144001175226794014))) (node (node (node (lf 110512261111943) (lf 100060658843694) (lf 110512261111943) (lf 110512261111943)) (node (lf 16577388723) (lf 1949806) (lf 16577388723) (lf 16577388723)) (lf 1843421) (lf 3473749)) (node (node (lf 12282175639) (lf 954865383637680186) (lf 12282175639) (lf 12282175639)) (node (lf 69823216705591) (lf 8560172059089269456956) (lf 69823216705591) (lf 69823216705591)) (lf 1080992019110461640) (lf 878301994170105896)) (node (node (lf 100616656707719) (lf 139653010145376) (lf 100616656707719) (lf 100616656707719)) (lf 114912455614661) (lf 8892402629997261095088) (lf 6863008534118911098904)) (node (node (lf 15906349229) (lf 9002812830075578630164) (lf 15906349229) (lf 15906349229)) (lf 131956429430990) (lf 3457297) (lf 105563719991326)))) (node (node (node (node (lf 1204359) (lf 1008898681950552104) (lf 1204359) (lf 1204359)) (node (lf 4362477613) (lf 96768432144426) (lf 4362477613) (lf 4362477613)) (lf 1540295949652901910) (lf 3211559)) (node (node (lf 2080497671) (lf 16107044910) (lf 2080497671) (lf 2080497671)) (node (lf 67624059232307) (lf 9002857874867945439268) (lf 67624059232307) (lf 67624059232307)) (lf 1892547) (lf 3211625)) (node (node (lf 1302683) (lf 8855392024062220468288) (lf 1302683) (lf 1302683)) (lf 1581121) (lf 132507057873069) (lf 13087801408)) (node (node (lf 97318121824393) (lf 7674692286165279014920) (lf 97318121824393) (lf 97318121824393)) (lf 1053955576127045770) (lf 8523800631) (lf 10201169944))) (node (node (node (lf 11074084997) (lf 11274911784) (lf 11074084997) (lf 11074084997)) (node (lf 63225610002451) (lf 130853695766576) (lf 63225610002451) (lf 63225610002451)) (lf 8120901705) (lf 3350935)) (node (node (lf 5436219401) (lf 109963377180726) (lf 5436219401) (lf 5436219401)) (node (lf 7010609527555859234970) (lf 8707664936990316838954) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 15638241445) (lf 3473785)) (node (node (lf 1288046537603203086) (lf 9371900862525073948744) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 1613893) (lf 140203773452495) (lf 16107462768)) (node (node (lf 102815948431499) (lf 104463134605326) (lf 102815948431499) (lf 102815948431499)) (lf 936862535504150670) (lf 17114816755) (lf 6715371534432717832222))) (node (node (node (lf 10134610055) (lf 100067101294636) (lf 10134610055) (lf 10134610055)) (node (lf 7852040213) (lf 1556542) (lf 7852040213) (lf 7852040213)) (lf 1810635) (lf 3424585)) (node (node (lf 10268876933) (lf 139650191573046) (lf 10268876933) (lf 10268876933)) (node (lf 35738356244535) (lf 8781695110963702595632) (lf 35738356244535) (lf 35738356244535)) (lf 15503777959) (lf 10201096216)) (node (node (lf 1466531) (lf 131955220676686) (lf 1466531) (lf 1466531)) (lf 1646665) (lf 13577312605488242360368) (lf 756688303369289752)) (node (node (lf 11879686315) (lf 6493992585651732906004) (lf 11879686315) (lf 11879686315)) (lf 6510223437) (lf 1148555360443678910) (lf 9371765731446508404766))) (node (node (node (lf 900812293645844612) (lf 102262634922030) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16577388711) (lf 6494019616045590200356) (lf 16577388711) (lf 16577388711)) (lf 1585320401323098192) (lf 3424599)) (node (node (lf 12282224791) (lf 131953878499386) (lf 12282224791) (lf 12282224791)) (node (lf 34638307647519) (lf 114361960628286) (lf 34638307647519) (lf 34638307647519)) (lf 7449976939) (lf 11544059948)) (node (node (lf 8486322021408760414342) (lf 90169080578056) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 128107132035269) (lf 16443662515) (lf 819738703118647320)) (node (node (lf 34637770743847) (lf 93469494558756) (lf 34637770743847) (lf 34637770743847)) (lf 12544308438262711230532) (lf 3375385) (lf 10603823134)))) (node (node (node (node (lf 1597579) (lf 6863008542915004121128) (lf 1597579) (lf 1597579)) (node (lf 62126769446953) (lf 114360618450986) (lf 62126769446953) (lf 62126769446953)) (lf 2023623) (lf 3244331)) (node (node (lf 25840603750411) (lf 7600896327959819272246) (lf 25840603750411) (lf 25840603750411)) (node (lf 94905178124558541550665770) (lf 6567833615037838524454) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1990851) (lf 3195245)) (node (node (lf 10671579283) (lf 8855446067257749012544) (lf 10671579283) (lf 10671579283)) (lf 175926223028272) (lf 130307833233580) (lf 13423370312)) (node (node (lf 128104984289445) (lf 114358336749576) (lf 128104984289445) (lf 128104984289445)) (lf 12249124497688531386436) (lf 17114783927) (lf 8265096191712208519192))) (node (node (node (lf 1613957) (lf 116559507521576) (lf 1613957) (lf 1613957)) (node (lf 1089971177395601554) (lf 127555295051826) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 14564368585) (lf 3473729)) (node (node (lf 149538950479880) (lf 8265069186607118663734) (lf 149538950479880) (lf 149538950479880)) (node (lf 9224218816401005428890) (lf 9003074050948594499626) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 16443547845) (lf 3219847)) (node (node (lf 10551816850382935736334) (lf 139651399532616) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 125908377215173) (lf 1974385) (lf 1597560)) (node (node (lf 1417261) (lf 134149948997646) (lf 1417261) (lf 1417261)) (lf 44535523156041) (lf 1144052310303654074) (lf 92369580261406))) (node (node (node (lf 1122313) (lf 11543347244) (lf 1122313) (lf 1122313)) (node (lf 1499191) (lf 129756331606096) (lf 1499191) (lf 1499191)) (lf 1663131) (lf 3457357)) (node (node (lf 1237015) (lf 900822185156345914) (lf 1237015) (lf 1237015)) (node (lf 35738356211759) (lf 129754184122416) (lf 35738356211759) (lf 35738356211759)) (lf 62129453998121) (lf 819744752982736926)) (node (node (lf 1026915284316102818) (lf 123159530176596) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 57729259986953) (lf 132507192074449) (lf 94568200896536)) (node (node (lf 130303739125925) (lf 9002749779680795328532) (lf 130303739125925) (lf 130303739125925)) (lf 7583965257) (lf 3482023) (lf 7822257243650597011486))) (node (node (node (lf 2885804043) (lf 105561169854510) (lf 2885804043) (lf 2885804043)) (node (lf 12282306713) (lf 9002776810074652622884) (lf 12282306713) (lf 12282306713)) (lf 123709823844560) (lf 3359067)) (node (node (lf 10330573011789929414664) (lf 900825486644019264) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115691405495) (lf 8707908152260916215888) (lf 106115691405495) (lf 106115691405495)) (lf 15906726091) (lf 13086851118)) (node (node (lf 22542605918217) (lf 97865662087176) (lf 22542605918217) (lf 22542605918217)) (lf 119311039013001) (lf 2007157) (lf 837753101628162072)) (node (node (lf 34637770711055) (lf 114360215797796) (lf 34637770711055) (lf 34637770711055)) (lf 134704738771093) (lf 3490073) (lf 116558836432926))))) (node (node (node (node (node (lf 90119) (lf 1144001175227400222) (lf 90119) (lf 90119)) (node (lf 3288719401) (lf 93469628776486) (lf 3288719401) (lf 3288719401)) (lf 1098999269653250196) (lf 3490079)) (node (node (lf 11476787339) (lf 622638) (lf 11476787339) (lf 11476787339)) (node (lf 12215189656) (lf 9002803831672416895012) (lf 12215189656) (lf 12215189656)) (lf 1892581) (lf 3473761)) (node (node (lf 10268893321) (lf 12885524544) (lf 10268893321) (lf 10268893321)) (node (lf 140200686117023) (lf 8781713156148537688168) (lf 140200686117023) (lf 140200686117023)) (lf 16846250155) (lf 1008913531129298998)) (node (node (lf 26940786647049) (lf 134149546344456) (lf 26940786647049) (lf 26940786647049)) (lf 8560262138234951729288) (lf 134706416615636) (lf 864774699392434200))) (node (node (node (lf 2483101701) (lf 864783492532666408) (lf 2483101701) (lf 2483101701)) (node (lf 132504104607917) (lf 97868346441776) (lf 132504104607917) (lf 132504104607917)) (lf 6510288981) (lf 3522869)) (node (node (lf 927828394254614662) (lf 102266795671606) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 103916399648923) (lf 127554489745446) (lf 103916399648923) (lf 103916399648923)) (lf 7047258149) (lf 3482023)) (node (node (lf 1269909) (lf 12885884992) (lf 1269909) (lf 1269909)) (lf 12953559217) (lf 62129856700463) (lf 14228414548)) (node (node (lf 15637815465) (lf 91268994875406) (lf 15637815465) (lf 15637815465)) (lf 12322920481182758551566) (lf 1693419988264583256) (lf 1008889887468552216))) (node (node (node (lf 2617319431) (lf 131952670539816) (lf 2617319431) (lf 2617319431)) (node (lf 7852236851) (lf 107764756545596) (lf 7852236851) (lf 7852236851)) (lf 761931) (lf 3195205)) (node (node (lf 12013756563) (lf 9371900852629469298742) (lf 12013756563) (lf 12013756563)) (node (lf 4362575917) (lf 7674701315354766327856) (lf 4362575917) (lf 4362575917)) (lf 7047274535) (lf 3473791)) (node (node (lf 855771350710796430) (lf 16107044940) (lf 855771350710796430) (lf 855771350710796430)) (lf 1026937276495052932) (lf 62129856913457) (lf 7084261376612771282968)) (node (node (lf 59926403964965) (lf 103364025614356) (lf 59926403964965) (lf 59926403964965)) (lf 62128917192783) (lf 1720444884563640382) (lf 954849988058660894))) (node (node (node (lf 79791760605869319544422404) (lf 11543707692) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12819292339) (lf 130857722298476) (lf 12819292339) (lf 12819292339)) (lf 6510321741) (lf 3539279)) (node (node (lf 10268893331) (lf 7822347331036307374138) (lf 10268893331) (lf 10268893331)) (node (lf 69823350956063) (lf 114361155321906) (lf 69823350956063) (lf 69823350956063)) (lf 132506789388457) (lf 13087522846)) (node (node (lf 88858040197222780681601030) (lf 131956428636256) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 99135164195684672269221896) (lf 132506789224625) (lf 83570937151512)) (node (node (lf 15906250925) (lf 8707655917696434176020) (lf 15906250925) (lf 15906250925)) (lf 132506252353737) (lf 3375377) (lf 7600923336363444011038)))) (node (node (node (node (lf 1204357) (lf 837761893560336424) (lf 1204357) (lf 1204357)) (node (lf 7583703087) (lf 127554489745446) (lf 7583703087) (lf 7583703087)) (lf 974919) (lf 3309861)) (node (node (lf 1417349) (lf 14227767342) (lf 1417349) (lf 1417349)) (node (lf 34638710399019) (lf 9002812838871671652388) (lf 34638710399019) (lf 34638710399019)) (lf 1876131) (lf 3162467)) (node (node (lf 972861642219094152) (lf 927847084408291392) (lf 972861642219094152) (lf 972861642219094152)) (lf 140200551833759) (lf 62129722466349) (lf 13087752250)) (node (node (lf 97318121824421) (lf 96766150443016) (lf 97318121824421) (lf 97318121824421)) (lf 7181279307) (lf 8523817079) (lf 927825091357147160))) (node (node (node (lf 4630814725) (lf 109962437656616) (lf 4630814725) (lf 4630814725)) (node (lf 131954281685160) (lf 114361021104176) (lf 131954281685160) (lf 131954281685160)) (lf 6510288969) (lf 3506487)) (node (node (lf 927828394254614662) (lf 864791192066850870) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 138001528610987) (lf 8707655929791062081578) (lf 138001528610987) (lf 138001528610987)) (lf 6778560549) (lf 3408249)) (node (node (lf 1810621) (lf 113263120072776) (lf 1810621) (lf 1810621)) (lf 1614019) (lf 140203907735783) (lf 15033172035)) (node (node (lf 90068884532267570048622626) (lf 9002803819577788989454) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (lf 131405666967695) (lf 2056315) (lf 1143997876692516888))) (node (node (node (lf 10134560903) (lf 139649252048936) (lf 10134560903) (lf 10134560903)) (node (lf 4093943829) (lf 134153036005436) (lf 4093943829) (lf 4093943829)) (lf 614427) (lf 3293511)) (node (node (lf 5704458261) (lf 131953610063926) (lf 5704458261) (lf 5704458261)) (node (lf 12953559213) (lf 8781587024572645507120) (lf 12953559213) (lf 12953559213)) (lf 15638257831) (lf 954870333587488792)) (node (node (lf 1351843) (lf 116562057658446) (lf 1351843) (lf 1351843)) (lf 13893181639) (lf 62129722499121) (lf 711652312061558808)) (node (node (lf 59927477755949) (lf 134150351650836) (lf 59927477755949) (lf 59927477755949)) (lf 62127843418185) (lf 140204511772862) (lf 6863008537417445982238))) (node (node (node (lf 110512261243017) (lf 1008906378532012078) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819292327) (lf 1998964) (lf 12819292327) (lf 12819292327)) (lf 1810645) (lf 3490133)) (node (node (lf 10671546515) (lf 116560715481146) (lf 10671546515) (lf 10671546515)) (node (lf 34638576082975) (lf 8560226102284798001212) (lf 34638576082975) (lf 34638576082975)) (lf 1080992019110461608) (lf 864783498371137576)) (node (node (lf 819747502366670982) (lf 16107110512) (lf 819747502366670982) (lf 819747502366670982)) (lf 114912455614601) (lf 1085497268139327664) (lf 7084369463003828371480)) (node (node (lf 8707709976289488486564) (lf 9002857866071852417044) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 131956429430984) (lf 3522833) (lf 9371810767442782191646)))) (node (node (node (node (lf 1335431) (lf 92367030173736) (lf 1335431) (lf 1335431)) (node (lf 62126769446957) (lf 97867943788586) (lf 62126769446957) (lf 62126769446957)) (lf 1777863) (lf 3227943)) (node (node (lf 3154370575) (lf 983086) (lf 3154370575) (lf 3154370575)) (node (lf 34638576115755) (lf 127554355527716) (lf 34638576115755) (lf 34638576115755)) (lf 1990891) (lf 3309929)) (node (node (lf 1269907) (lf 954868682172563520) (lf 1269907) (lf 1269907)) (lf 1441187619047702576) (lf 132507057823917) (lf 109964249628744)) (node (node (lf 11342766217) (lf 8560136001704948105224) (lf 11342766217) (lf 11342766217)) (lf 59928551710789) (lf 17114783987) (lf 1143997876692156440))) (node (node (node (lf 13221568645) (lf 8265069178910537269288) (lf 13221568645) (lf 13221568645)) (node (lf 133603213631667) (lf 134152230699056) (lf 133603213631667) (lf 133603213631667)) (lf 5973286937) (lf 3375425)) (node (node (lf 149538950201352) (lf 1008906378532192310) (lf 149538950201352) (lf 149538950201352)) (node (lf 9224227824150620029098) (lf 8707709972986590625834) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16443613413) (lf 3506553)) (node (node (lf 1288063580369010710) (lf 123158724870216) (lf 1288063580369010710) (lf 1288063580369010710)) (lf 46734412161093) (lf 1144046262788374758) (lf 16107724912)) (node (node (lf 837764100167843978) (lf 114358739402766) (lf 837764100167843978) (lf 837764100167843978)) (lf 1071971074416656526) (lf 17114816747) (lf 6862945487022662680606))) (node (node (node (lf 11208351879) (lf 102266124582956) (lf 11208351879) (lf 11208351879)) (node (lf 1387172460931465236) (lf 114362363281476) (lf 1387172460931465236) (lf 1387172460931465236)) (lf 2056413) (lf 3457353)) (node (node (lf 14295441557) (lf 864793388137316410) (lf 14295441557) (lf 14295441557)) (node (lf 35738356244527) (lf 127555160834096) (lf 35738356244527) (lf 35738356244527)) (lf 1908841) (lf 13087473688)) (node (node (lf 3020234789) (lf 13825409102) (lf 3020234789) (lf 3020234789)) (lf 57729259987013) (lf 13577312604388730732592) (lf 7084306412609045069848)) (node (node (lf 130304007577771) (lf 6567779561946705330196) (lf 130304007577771) (lf 130304007577771)) (lf 7583965261) (lf 3162371) (lf 7379535385880762466334))) (node (node (node (lf 7379454317793297612932) (lf 12482723886) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 9076653868811560468630) (lf 6567806592340562624548) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 193520556802136) (lf 3473751)) (node (node (lf 12282159239) (lf 12483231802) (lf 12282159239) (lf 12282159239)) (node (lf 69823216672815) (lf 134153170223166) (lf 69823216672815) (lf 69823216672815)) (lf 7315742763) (lf 100066497314862)) (node (node (lf 1035927981061849222) (lf 91268592222216) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 114912455598217) (lf 16846348531) (lf 100065759117336)) (node (node (lf 25841409253391) (lf 96768029491236) (lf 25841409253391) (lf 25841409253391)) (lf 12544200349672429617172) (lf 3408153) (lf 7822347315643144585246)))) (node (node (node (node (lf 1335443) (lf 100066832859176) (lf 1335443) (lf 1335443)) (node (lf 7583703081) (lf 127554758180906) (lf 7583703081) (lf 7583703081)) (lf 1630359) (lf 3326251)) (node (node (lf 43433863667727) (lf 7822257256844736544822) (lf 43433863667727) (lf 43433863667727)) (node (lf 94905178124558541550665754) (lf 9002803832771928522790) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1990819) (lf 3244397)) (node (node (lf 10671579275) (lf 1008911877701107776) (lf 10671579275) (lf 10671579275)) (lf 175926223011888) (lf 131957302001836) (lf 113262784528460)) (node (node (lf 11342749833) (lf 127552476479496) (lf 11342749833) (lf 11342749833)) (lf 12249124504285802504266) (lf 16577781943) (lf 8855392002071987912728))) (node (node (node (lf 11074183301) (lf 9371900844932887904296) (lf 11074183301) (lf 11074183301)) (node (lf 1089973376418857106) (lf 129754318340146) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 14564368537) (lf 3506497)) (node (node (lf 10109040946669330530323) (lf 113261912113206) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 9224227823600260169882) (lf 8707664940288851722288) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16443547813) (lf 3416479)) (node (node (lf 87421510402190) (lf 14227767372) (lf 87421510402190) (lf 87421510402190)) (lf 117111478853765) (lf 62129856946281) (lf 17046986878)) (node (node (lf 26941055131685) (lf 90169885884436) (lf 26941055131685) (lf 26941055131685)) (lf 53331750412365) (lf 2089087) (lf 9371702681051725103134))) (node (node (node (lf 2751668233) (lf 113261241024556) (lf 2751668233) (lf 2751668233)) (node (lf 11437260579116744491030) (lf 130855843250256) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 2056347) (lf 3359055)) (node (node (lf 1677910035) (lf 7822320309438543102010) (lf 1677910035) (lf 1677910035)) (node (lf 35738356211743) (lf 130853695766576) (lf 35738356211743) (lf 35738356211743)) (lf 66527500509225) (lf 878301993499017246)) (node (node (lf 8412490009117514285188) (lf 9371954912317672259668) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 57729796874309) (lf 132507192074417) (lf 837753097467314200)) (node (node (lf 12684992683) (lf 90169885884436) (lf 12684992683) (lf 12684992683)) (lf 7584096337) (lf 3514795) (lf 8264979101420431556638))) (node (node (node (lf 1171595) (lf 12885426222) (lf 1171595) (lf 1171595)) (node (lf 12953395353) (lf 93469494558756) (lf 12953395353) (lf 12953395353)) (lf 123709823844560) (lf 3318163)) (node (node (lf 1261056275853262868) (lf 109964048269376) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 106115691405471) (lf 8781695128555888640080) (lf 106115691405471) (lf 106115691405471)) (lf 15906726059) (lf 1335342)) (node (node (lf 57727112241189) (lf 103363220307976) (lf 57727112241189) (lf 57727112241189)) (lf 128107132035209) (lf 8121131093) (lf 102264782405656)) (node (node (lf 61027123585063) (lf 127554355527716) (lf 61027123585063) (lf 61027123585063)) (lf 134704470204565) (lf 3522841) (lf 9371900839435329765406))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 139648580960286) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 62125695688745) (lf 96768163708966) (lf 62125695688745) (lf 62125695688745)) (lf 729159) (lf 3522847)) (node (node (lf 13624270987) (lf 139646433067054) (lf 13624270987) (lf 13624270987)) (node (lf 12886278296) (lf 96768029491236) (lf 12886278296) (lf 12886278296)) (lf 1925349) (lf 3490145)) (node (node (lf 10268876937) (lf 1144019866924712000) (lf 10268876937) (lf 10268876937)) (node (lf 105015911309471) (lf 129757942218856) (lf 105015911309471) (lf 105015911309471)) (lf 15772246187) (lf 12215148598)) (node (node (lf 57727649128485) (lf 1114120) (lf 57727649128485) (lf 57727649128485)) (lf 8560262142083443769480) (lf 16443539668) (lf 105563317338136))) (node (node (node (lf 4630585349) (lf 7822284270745919422504) (lf 4630585349) (lf 4630585349)) (node (lf 132504104607913) (lf 103365904662576) (lf 132504104607913) (lf 132504104607913)) (lf 5973385289) (lf 3359031)) (node (node (lf 113259295359110) (lf 864791189114060854) (lf 113259295359110) (lf 113259295359110)) (node (lf 138001394393267) (lf 134151559610406) (lf 138001394393267) (lf 138001394393267)) (lf 7852630117) (lf 3539313)) (node (node (lf 1548443) (lf 1144019866925072448) (lf 1548443) (lf 1548443)) (lf 106115624304816) (lf 69826438094895) (lf 14228676692)) (node (node (lf 15637749897) (lf 103363622961166) (lf 15637749897) (lf 15637749897)) (lf 12322920481182758518798) (lf 13872496543863466164312) (lf 123155503644696))) (node (node (node (lf 4764803079) (lf 9372026945722454507560) (lf 4764803079) (lf 4764803079)) (node (lf 3422855189) (lf 114361826410556) (lf 3422855189) (lf 3422855189)) (lf 1007709) (lf 3227973)) (node (node (lf 801725406134829203) (lf 8855446061760190873654) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 106115557187757) (lf 107763951239216) (lf 106115557187757) (lf 106115557187757)) (lf 7449927719) (lf 3506559)) (node (node (lf 303139) (lf 983116) (lf 303139) (lf 303139)) (lf 1630279) (lf 62129856716849) (lf 711652309108768792)) (node (node (lf 59927477723179) (lf 104463537258516) (lf 59927477723179) (lf 59927477723179)) (lf 6510223439) (lf 14093884496544902529086) (lf 1008893184392413214))) (node (node (node (lf 92919001325703) (lf 139649520484396) (lf 92919001325703) (lf 92919001325703)) (node (lf 12282388647) (lf 134156257230956) (lf 12282388647) (lf 12282388647)) (lf 6241820749) (lf 3375445)) (node (node (lf 10671562903) (lf 8265096210403906191418) (lf 10671562903) (lf 10671562903)) (node (lf 34638576148527) (lf 104466221613116) (lf 34638576148527) (lf 34638576148527)) (lf 128108474212521) (lf 1144021518340046878)) (node (node (lf 88859811084653856798556166) (lf 15033368672) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 99135754527527676485877768) (lf 1085498367919587536) (lf 10200924184)) (node (node (lf 12684992677) (lf 96766955749396) (lf 12684992677) (lf 12684992677)) (lf 123159329751240) (lf 3408145) (lf 7822284265248361283614)))) (node (node (node (node (lf 1597573) (lf 92364077383720) (lf 1597573) (lf 1597573)) (node (lf 35737416605737) (lf 134151559610406) (lf 35737416605737) (lf 35737416605737)) (lf 581655) (lf 3326245)) (node (node (lf 11543855236) (lf 123153356161070) (lf 11543855236) (lf 11543855236)) (node (lf 33539064487979) (lf 97867541135396) (lf 33539064487979) (lf 33539064487979)) (lf 1925351) (lf 3309923)) (node (node (lf 3959676955) (lf 113262583201856) (lf 3959676955) (lf 3959676955)) (lf 1144019871287689374) (lf 13429734148749317144620) (lf 105564055633984)) (node (node (lf 11342766245) (lf 9002812823478508863496) (lf 11342766245) (lf 11342766245)) (lf 15772278987) (lf 8121147447) (lf 1008889885857775640))) (node (node (node (lf 1122437) (lf 9371846801737359360040) (lf 1122437) (lf 1122437)) (node (lf 1466419) (lf 127555160834096) (lf 1466419) (lf 1466419)) (lf 8120967257) (lf 3359035)) (node (node (lf 3288457225) (lf 105565330604086) (lf 3288457225) (lf 3288457225)) (node (lf 102816351084699) (lf 9002803834970951778346) (lf 102816351084699) (lf 102816351084699)) (lf 16443580645) (lf 3424633)) (node (node (lf 120958896783508) (lf 954873080219074632) (lf 120958896783508) (lf 120958896783508)) (lf 1630403) (lf 140203907735759) (lf 15033983072)) (node (node (lf 90068884478223274941366282) (lf 96766553096206) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 131405532717199) (lf 8523833459) (lf 139648178307096))) (node (node (node (lf 11208302727) (lf 94566053429292) (lf 11208302727) (lf 11208302727)) (node (lf 7852236837) (lf 1540156) (lf 7852236837) (lf 7852236837)) (lf 1007643) (lf 3375433)) (node (node (lf 10268876947) (lf 9372026953419035902006) (lf 10268876947) (lf 10268876947)) (node (lf 105565801365676) (lf 114361021104176) (lf 105565801365676) (lf 105565801365676)) (lf 16040911015) (lf 10200834072)) (node (node (lf 1368227) (lf 1008919574282502222) (lf 1368227) (lf 1368227)) (lf 15503794375) (lf 62129454063665) (lf 86871619387416)) (node (node (lf 59927477723173) (lf 1212436) (lf 59927477723173) (lf 59927477723173)) (lf 5436448841) (lf 140204511707326) (lf 819741998700740638))) (node (node (node (lf 756688309476966532) (lf 12214255662) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 16577454263) (lf 6494001601647080685604) (lf 16577454263) (lf 16577454263)) (lf 1843297) (lf 3539285)) (node (node (lf 12282159251) (lf 123157785346106) (lf 12282159251) (lf 12282159251)) (node (lf 69823216705583) (lf 114361826410556) (lf 69823216705583) (lf 69823216705583)) (lf 1080992019110232232) (lf 1008913530189774888)) (node (node (lf 1035927981128999074) (lf 139654083887216) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 128106595147913) (lf 16577896691) (lf 819738700165857304)) (node (node (lf 26941189349415) (lf 134150351650836) (lf 26941189349415) (lf 26941189349415)) (lf 1744981) (lf 3391763) (lf 109961766567966)))) (node (node (node (node (lf 1597575) (lf 11274666024) (lf 1597575) (lf 1597575)) (node (lf 7583703085) (lf 103365502009386) (lf 7583703085) (lf 7583703085)) (lf 2023641) (lf 3326247)) (node (node (lf 5301854223) (lf 17046683694) (lf 5301854223) (lf 5301854223)) (node (lf 67623924949035) (lf 9003074047650059616292) (lf 67623924949035) (lf 67623924949035)) (lf 1925315) (lf 3342697)) (node (node (lf 1269899) (lf 116561118134336) (lf 1269899) (lf 1269899)) (lf 175926223028284) (lf 131957302051044) (lf 927851487487967304)) (node (node (lf 11879653541) (lf 103363220307976) (lf 11879653541) (lf 11879653541)) (lf 59928820162629) (lf 16577880247) (lf 927825094175735832))) (node (node (node (lf 1220741) (lf 113260972589096) (lf 1220741) (lf 1220741)) (node (lf 837769598262853778) (lf 1441840) (lf 837769598262853778) (lf 837769598262853778)) (lf 8120901657) (lf 3408193)) (node (node (lf 149538950479886) (lf 12214435894) (lf 149538950479886) (lf 149538950479886)) (node (lf 9224227824150620029082) (lf 103365502009386) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15906676933) (lf 3539321)) (node (node (lf 1288063580369010702) (lf 131954818023496) (lf 1288063580369010702) (lf 1288063580369010702)) (lf 97926681079912863791333380) (lf 1144046262788374734) (lf 1144046259834699888)) (node (node (lf 1053936882281627786) (lf 127552879132686) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 1071970524325265550) (lf 17114816699) (lf 7822176178857304195102))) (node (node (node (lf 13355835527) (lf 105564659515436) (lf 13355835527) (lf 13355835527)) (node (lf 1387172460260261908) (lf 1605700) (lf 1387172460260261908) (lf 1387172460260261908)) (lf 1810587) (lf 3539273)) (node (node (lf 14295408773) (lf 8855301948771138011194) (lf 14295408773) (lf 14295408773)) (node (lf 35738356244511) (lf 8781713125362212110384) (lf 35738356244511) (lf 35738356244511)) (lf 66528037642313) (lf 1144003925751349272)) (node (node (lf 88255274378863047984037892) (lf 139651802185806) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 40136939708425) (lf 132507192107217) (lf 92369177608216)) (node (node (lf 103915460059301) (lf 6936714443421567451156) (lf 103915460059301) (lf 103915460059301)) (lf 62128917192777) (lf 3252619) (lf 837756397210255390))) (node (node (node (lf 900812294652502150) (lf 927847081589604398) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12953510057) (lf 6936741473815424745508) (lf 12953510057) (lf 12953510057)) (lf 193520556802128) (lf 3490135)) (node (node (lf 1253401) (lf 139650460008506) (lf 1253401) (lf 1253401)) (node (lf 69823216672799) (lf 114362363281476) (lf 69823216672799) (lf 69823216672799)) (lf 7449960491) (lf 102265520603182)) (node (node (lf 1384489) (lf 93467615510536) (lf 1384489) (lf 1384489)) (lf 128106595131529) (lf 16577880243) (lf 837753098675372056)) (node (node (lf 61026049810471) (lf 103365099356196) (lf 61026049810471) (lf 61026049810471)) (lf 12544308438262711230484) (lf 3424537) (lf 8265069173412979130398)))) (node (node (node (node (lf 1597587) (lf 9371765736944066543656) (lf 1597587) (lf 1597587)) (node (lf 7583834161) (lf 129753781469226) (lf 7583834161) (lf 7583834161)) (lf 2023575) (lf 3375413)) (node (node (lf 113810124955787) (lf 8264979114614571089974) (lf 113810124955787) (lf 113810124955787)) (node (lf 105016045559987) (lf 96768163708966) (lf 105016045559987) (lf 105016045559987)) (lf 8929278100447367282850) (lf 3342701)) (node (node (lf 12550660251) (lf 123158187999296) (lf 12550660251) (lf 12550660251)) (lf 12953575613) (lf 1957999) (lf 123158389325900)) (node (node (lf 15637749925) (lf 129751499767816) (lf 15637749925) (lf 15637749925)) (lf 12249124504285802504260) (lf 1144050111280365750) (lf 954846691940007960))) (node (node (node (lf 13221666949) (lf 1008898683561574440) (lf 13221666949) (lf 13221666949)) (node (lf 8929061901273685835922) (lf 134152364916786) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 15101272265) (lf 3522881)) (node (node (lf 10134659219) (lf 8265096208204882935862) (lf 10134659219) (lf 10134659219)) (node (lf 1548349) (lf 97868346441776) (lf 1548349) (lf 1548349)) (lf 15369543845) (lf 3359103)) (node (node (lf 104464276209814) (lf 123153356161100) (lf 104464276209814) (lf 104464276209814)) (lf 125907571875973) (lf 62129856946257) (lf 17047249022)) (node (node (lf 33538393350187) (lf 91269397528596) (lf 33538393350187) (lf 33538393350187)) (lf 5436465229) (lf 1720444884832141422) (lf 94568603549726))) (node (node (node (lf 4899151881) (lf 116559775957036) (lf 4899151881) (lf 4899151881)) (node (lf 11437512784544503578662) (lf 1704016) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 137453719077018) (lf 3408207)) (node (node (lf 2080579607) (lf 109963645616186) (lf 2080579607) (lf 2080579607)) (node (lf 69823350956087) (lf 134152230699056) (lf 69823350956087) (lf 69823350956087)) (lf 108807456308923179341512744) (lf 1008913529518686238)) (node (node (lf 1026913085091496068) (lf 131955623329876) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 44535120437257) (lf 132507191877809) (lf 864774695634190360)) (node (node (lf 15906218155) (lf 6494001592850987663380) (lf 15906218155) (lf 15906218155)) (lf 123709085573321) (lf 3547567) (lf 837756400163045406))) (node (node (node (lf 1269899) (lf 13422362670) (lf 1269899) (lf 1269899)) (node (lf 105565331456152) (lf 6567833613938326896676) (lf 105565331456152) (lf 105565331456152)) (lf 15101296856) (lf 3375457)) (node (node (lf 10330573011789929414664) (lf 927847081589702720) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 140200686117051) (lf 127557308317776) (lf 140200686117051) (lf 140200686117051)) (lf 16846282987) (lf 1597486)) (node (node (lf 26940786663433) (lf 107761266884616) (lf 26940786663433) (lf 26940786663433)) (lf 8560262142083443769540) (lf 134706416615636) (lf 9371783742546483036184)) (node (node (lf 1450033) (lf 129753378816036) (lf 1450033) (lf 1450033)) (lf 1098999269854716100) (lf 3359007) (lf 123155906297886))))))
set_option maxRecDepth 524288 in
private def p19744 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19622fbcba30d0e1a0c34486b10d6a17dc62746558d4a103432a8366989f10dc03184dd189d31ae0738bfc98d3163c2d24c67886e018c26e8c6582022dc42d4413581be04d22edc5db0629318e1eb855298c32df418d44038192100a329c6b10ca5317e5f380f8989f313c0804c238b62308a35fc6c10d7e170262ecb830b51316e2d882eb0b2617025dccbb9081610245964c59885e16c41788bb898af163c2d44c5589ba018419a836898a70c345b9464f8cba193a61fcc3f063931462be8b8e989f10442d44af9866a2be2626c65d0bc9140e0a885029897037c07e4c4980ba0402623c2f71631311627885f88cdb1a2433645ed8c8217b2621c0f916af2f942f4465d8d821972081c15116ad03e6081840b01f130c617a8c309883189c31a4c3f81fa30f65f2863898771a2c61cc63f06391a8e35286a2968f166c5a38bce986f0b8c18d4c358c6a0c6a619c63f063530c60b18262985f0b5c06f8b7f862e2dfc5ca4bcd841202545e68318968f16dc184811f168e30b260ec2f116592fde21b8bf68c0b30742d245ff85f202542ff81390d82181433f868908ea1b1c22385c0985b03cc615c11f0289304660885a4981310bc60445ff8bfe1afc09a8c29889e17025fbc0fd16e216925bac2fb16e916865fb85a0965b2cb409a4c2788aa115c15b4c2586122dd2611c58d05b22e82610c135183f2dfc18d4c1d966e1ab2318c261053a18a435e8630983700bc04746278d82189a60cc46b0883110423f4ba988da2ea260bc463163a30562be8b968baf16942eb86268ce31b043388412982716542cc849e9823094407e4c0f97660c6a606c44f174d302e1f2847b887e11ea5c8c4630afa2e4231fc6410c7d302658e86870d121ad4603c57d0b493016104831a98071b14331c6a50cc5300602f810097ff163c5924b47968e0ae25fec30b16512fee21984d70b5103ee06680fa9777044c5dd4bf980be26025fbc40d06cd2fd602f80fa97e7107c5f8c2fd16512f0631a863d0d821a242ff8687178204d25f7cba301be1a2c09a86078c82181a547c24f151d2fb63008beb84c218ae358862a97d303f45f3c68317cb1ac42fb4be388d6100a5c0cb8102692f8631a863d0d821a242ff8687026a2f7e224847497bb1b043138260973f0b7c5cf8baa96fb2df435f4bdb860a173422e813e97af03841748bd6977b043c239867f0d82037c1768bbc97b30c1458d4bbf977e17fa5ebc43117ab043c5e9cbc702692f462da85b3093d2ec63028bb106312f3e2db830b0ba52f3631e8b87026d2f2e34486869793030411b4bc7965e03f203cc0df172901de03b800900f12f162db82ce9787147c2a94bc1881611d2296c20b063514ae295852d093d2efe360867e977b17fc09a4bbb860203cc09f4bb988ea19fc36085ff0d7e2e2a5c7c42b171d2ede58e8bb5862e2ece3438bb18d1218f25d7c67f175b1b0435f4bab8b260b7c2e04ba981aa04ba5d3c59305ee17025d2c30701e62ca25d1c43108e92e862e08b9f8d7e1b0431a8316973b034c0678020973703cc58d4b9988d611fa5cbcb3907ed2e5616b810f02692e4e11882548cd30da433486518d7a19425c8c42507ee2ce458e4b8f87ee03f45c6c6690d7a17d25c5cb3302692e2604b80b8970f1a243024b858b4a2e0e34386890d692e0618b8b7f8bfe2df6360863482af00b40ab4b7b88762de6236840096ef10dc08044d38102140a268c4d309a210825bac5b716e7166c2e64b718d6a17ee34485fa96df12d428d4b6d89ee07e403d81ae96d7014c2104b6980f607d40d74b67810a06da324c67d0c912d96308860896c7132424f46998a7a1a625b0c32907e20ce25afc153002608ea5aec53b09d91aa621d842087fb00fc1fe412182460484010461b896605822ebc6c10d55175630d85d71689001e2ea80068d3b1aa434e45fd8202177e2ef85fc8d3313cc261869882bf05340af46998a1e120c34c86b90d19057e259815e96b705340af4345865a0d120acc14d0072079c0ac469f80aa05c2247c16d02de004424781b882b705340ad45d98bb21a7a308c6b90c2118560a68041097e057a2ebc5d70c2906b627a81ac89f7145c27cc4f909f6117a5acc5730b012d5e27e81b682c305340b04b55865a010425f83428c331ae430c4b5388762d462368402969f15cc11e4b4d832e2d2e0a681589693053402084bf02b92d1e04285038a0606da28ec469087211f228cc519090e14725a2c14b009207d40b34b438bca02ae36085fe815302a400880aa968301142628166967f022422f45dd8636176e35786b10c71141635986b50bb6177432a85fb06ce103c07f44f18d4a1952277c4f1090a13ba20ac11302790e2628281b687070e2420a838287fb0cb41fe84bb06892cf60a684bf02c1140604a8b3c89ff140427f845e967b1d0404c87489677045408b802096731a0459bc6bd0cd12cd61c5839887230e441db4b338822170229cc5b70b9d14de29c848f0a6d2cc60808b2f8bfe1b042f94b2d8b820ad630286890d8d0ace15a845d05652cae16083169653047c09f4b2785a62c961188260964701b41c24b2184620b0412a4b1f886e169258ec42508c611d258dc113027d2c660718134962f11941e98398962b0f74589c43108f12c4623283d308e310c4238407f80fe020c22f4b0f818208ea586c14702ad) (ReplayFast.packedGroup 6 0x293c53682450afa354c46288c312c635dc3fd4be997d22c426bdc0e101f9356e5268d5b147d35e646187fb05ee258a6bbc0e11a2a09826b8c2771a8235dc40189711ae223426bbc27d02320bf409f8d7581da353a6b9c0fd17ce11d26b8c2c90b26038c17b8d1504c2293c1228d6f8b0629b26b6c4291ad715f42338cd69ad30cd41fa48c58b1a163c4624d678b4a35965c184729a8309f416482ff1a8203046a74d638b6e35042e68577161d35862b98b0e871309f41648119064e088401b80d90032030415b83890565357e02f89849ab709045004a399ab628e26aec3e30901356e12489f68207077c0814d5992c223443d58803112a10ac0708bc71a3d355e22484471659353e01b80d89953353c3d5466d8cda234c65487ae8cdb10a42c68cd70b4a119c3558bad116e316c47146238cda188a6aac43f08fd354e2be87a09aa311fc18f8419027d353e468897111ea353662d82eb17d70384118859317d5352e3d088c312c6258447680e10b1e316c175823117d72fac3614d49869a0f841c34d4787ba11da6a2c2dd01c6350e5f083169a8304646854d0d9a1a11d269fc33d01ae2dea695c0a9012a34aa4d9c0a905e602544d94d3d8d7e19fa69dc00b00e134e629185c49a6f083429185529a6b083405c4d3385f22142698c5b105de1702697c081036d34b6623867e9a570bb44d94d2986aa169a693c2f91a39349623184729a472efc58e4d2180be135c6524cb785de32da68fc2f31a3b025409c4d1b85d23466087867f01562c6268bc2ed026d3456316862b170e30363618c0c9773043c17885b11771344e25c8d1180720582687c58d0b4934365c18c7c8ceb19d432483368a67166c2998d029a1716dc15b4d0980ba33cc35a85fb0201341e04b80b49a0b025c0994d0386062f442e64cd5821e3352654c58f01c232a2307c64b0c1d047608e809f027930560718c149a03025c6464cff87e6320c1cf4ce399c604ca67ec4910b0133ee30386b699f32f2c23a4cf78ae2160267ac5b70ba5019e03380e9021933ce26c85aa99e3112c1ce445187161142677c03b06811abe1a486ae98ab118c21283cb066a315263ac34918e9168603084dd0b4133b65df8472978702440578bc3076d33ae25f834499d3163c6044ce781ce1052672c6630d09338e20783a299c30ba40878b1898f703a463d4cdf85d22ffa66ec42501922da266dc40119b300ec6564669866a119c33483f499af18141fb4cd585e204d2669c0e101fd334601d8342993f2f9464f4ccf81421052666c07d011d332e20f813e99230f846484cc9866603242004cc7886a15ec2028333193332641b24cc58b360c342e94c15821e3052661c0df18eb025c63a4cc1861632fe2db85cc997b198c3014cbb886203345b44cb9966e15f41f94cb78a46170a65ac0fd196710442d24cb1971a03e2657c44b0b7d32b603f808e995717cc623c0ab175a30366068c46995315f40668bf69917322c57b4ca78562117a652cc8f16e2315a651c03100e132860428502993f18043308c74993b323c5b88c7c9937001c30440fb885603ea64cc40f0201325e2078364992b16c4649c58d0b81100e2bd8402875f13fc1d7839299230d341d94c8f81c20402646c3490745322e01a834081df03d40774c89815619fc23a4b3996720fca643cbaf08e932161fa8b370d0211d2641c65b0cd52da62318b6898b30e9c60185c298ab0fd459b868108e530c607680208b0f12ec1a145838b0e12242c14c158b620ba45964bbd87160e8a5cbc4a516192da660a847296832cdc3524b3d972e11ca360c0ed018d0a4e14984508d7b12c41a146bb82022f9434184788d7302ac358c67f08f11abe1c583a08d4b15f41fb469b8a460bd42e2405180a21082077c0ef0041141621a85048d2f043c62c468f884e3152346c59318611a262188bbc8cfb00e459e4157895a055a247c151091d19ee0a48b688c83060c5a041ad829606b20b2c14902c9059e0a48166835f052c0d741b1829606c219bc329066d0ce61948338817b190405e46258c8218922f8c6890be1191635d86448c171aec30546798d761a6a32dc6a50cb517ae35285ea8c9b1ac432646778d621aba2f7c6bd0bdd196635e86588c431af431044518d821142317c6c10c5d18ce31986968c9718cc325434b8cfa0d2a2f0c67d0bc1120e35c8482800f1ae400344838d1a120a33ac68f0905114633d8450882719d420946738cf2104a326c673082517c633b8412869719341a540bd8be202f22f7c5ef017930762d8810f183905a60a48168818715cc0618269047532060898c7f81ce04fa63ec58f163d2f260a98bc896db052c5b64b6782a22d9a34fc14f0d3d134e0a884d2969f054c5a7438982a20e220aec14d02b905ce0a7817282eb053c0ba41b582a206d20b8c14f02e105be0a7816e82db053c0b6439386620e4a1a0c32d06810d0e1968342837305440dc41b782a206da11ec153047908fe0a9823e8477054c11d423782a608da11cc15304712c3e0a98b0e985b0c1c6164c7b80422e74072810c98ab0f3c62a4c7988d6302a5c7c463171d31de08c812e869f0d3c2104c75826631ce22683a298e3004c06c4c6f886204045f3847098db17f43454c51861a2e6a276c49109d9313e0668c508d3b0d3421046878a22191e34e86468ca30d2459a83650ca2)) (q (ReplayFast.packedGroup 6 0x13c0b647b38f661ef4179881e8f670be417a87b28527164c60a429185220a4a0c9c193009e363626781709b1701140b44d8980fa0292692c4251a49361e0b38d7789be18cc30b425f85da043c6bb425d84be104412e4d7d837a2d9e0128b0c83b712e40ed851a83ab13f40ea8b669af30dd45aa4d77812e0f1c35c81369aeb149c2e14d7386920f041d145258a4a0f141d24d07877e341a1c4c427071132de21684788d33128434c46c58b6232da1d0c6c50d8e198c5e583a1080e11ca258c08103710dde01a84b106ee0d0a6b2c0d508012cf61a984ea957b10bc1e88d669567109459e4a978bda1a2a542c03916951896023828484b319bc312825894f729ec54b81c115092aa614a8a22951735942d44a7f885e136462e847494eb29d453f8abd037a2a2a53fc1c1038a29fa53acab31552072c53a4d5f88d210e423f4d5b885e11d26acc46508e5355e23283d108e53546050809f0041352e05789aa9a5b024406d813c9a4710c41ec805f08f22f9c6474cff8d2a137a66fc03d00821002669c46d07fd332e071858f085e0bdc6ab8ca99a5a11d2201c67717ca100a1cec39d0d01328e0648c9b88da0fe21b4c43709ae017c0808c4506d131c621b80fc986310dc6904403886e100c63e4c1788960e82201c40301f92fce25a85808aef08e42bc85770b992f6e2c084bb08012e4e22a845705712e3e182832694a300dc01d8400949b304c2e84a3f88da2c6c51f8113083203c40a0840100fa00ec01049cd807235da4e3c2e915e923a603e80a68d83122411c43f78b622a3a1abc11f0281026e6918b18808f23a4360827d0136169c02383570afa118c06683f7166e1ab433785df196927163d483d10f251dbe2be8a6c86af1b04023846311d215f413e809b0b4e09dc1ab84730d0619dc2d2858f0ee90d5e67483d30edd011e13e809b11d21b04023827706ae169c4e282ff060a230c3fd872911d92716462831f0f42230c6a580e107f211845218a4e86af09dc46188e906ae0b24476872904621fec51f823714810d5e13b827d008e1b04474809b0b4e27144618583138e0d5c3fd82f311190d5e0898357025d27163d088c301c2163c39287270b06352c164811907f2271c22a84611af20ae45218b1b147e273404089c501e20084129803913ed290e23a86830cee2f9460848e991d225824e3c9c71486094452848e984fa1eac3608463084a09dc06688d101c235ca360c09b11d2259a08dc11b0d8103b60768bf091d323a413e809b0f4d273608982c905fa2fc42c1814101e203b44e68a4d00fa00841268039140123a604d804711d2256a51fc0ed163523a62be88e8931f044c09748e9819a160c4e648e58b6e2fcc2e648dd875a0faa396c38b07491ca63bc872d19c119b60788c308c530b445ff45ef86ae11fc20b841917b50d5e22b8455060a332c18285cc84af13c42094255866a295a04dc27704fa011c12b86290cda026c214858f0bde11ac1fc857d04621ca406680e10b0609541ab861f0c4e2ffc1748d550fdd1ca62be84290b1e1e4c2338729066a181630283f28ef3038c66f472988d635543c5409b88d60fe42c1857d01361df2336c0470bde1fec12b80e30c52163c023846b07f23554394866d11b91cb65c3862c8e5311ac23f842309020ee412b80e30c52011c1fc827d0e521de402f8c8f0be602ac32e8c7511ca357469088e88e53095c07186290b1e19b6118810f05d209843168b87163118a64b0827d008e095c2f7846b07f21eac066842b11ea3564401425593d6095411b82bf0be30454097425784ee234413b8257118517be23581131aa204ba1fcc119059204ba1c4c467066a33fa12bc57d008e09f413b85830eea026e06689cc808f263c13b827d1952011c46185a70192305c465404784fa32a42d3866d0712032451f804712b623b45eb87a0808f09f40bb80e30b1e2e3c39487a70e5a23bc2be8231021e0ba45ff86290c5a188459b85ef0bf62e1c2f888911726095c1fc8cd30276026c0ab8027008e326a5c7c46301c615f41fb86670c4e2e3c66f877c947f1fec3ff8d7d0e9d263e13e846b08fe108c6aa866d1952160c638827707122f240648ca3131e356c3be87751aa628fa6adcd5b118622cc2be8d5e9ab735d44768d5b126135d62c780df0afa0d5c51f88de931f1f443f087ef0e9e1fec118805f0afa263a6acc10f05d22f1e0718bc7163119b613e8d590cd9188e1fb862304a932a6336827d04ee0e2406488f511a21eac654896717ae200c6accd7517b132a613e82770cda0324235847f082e10645ed8d588cdb0e2413e82770cda32a251fc231147d19b613b838904fa03243368d4a9a53163c2c688d28cdb15f43364ab5837a072c0e48ab49583070c0e28ac098e3002463848bf897a05823cdc57d117d169e217879a86af0d5c333866f166e19c42ef86ad01fe0d6c2d34bd381be2f4a1abc3f906ae03fc2f985df0ce21adc694435786ae0d8433886ab0b4d361622384749b0717145d784728f3710a421b879a8997119c1fb44c9899613242104b9385862e4a6c0c3cd0cd135fe3cf843112b10e7632c839c9ab7017c118897a947328e46ad4d7d81c215f45c74d3d88c60f74547cd3d08e528e651c8245151d35de25c81e902c135c60708bfe9a83090450143899ae2350413e82c904ee160c1c482d105fa) (q (ReplayFast.packedGroup 6 0x1a0c055865d0cee2f9408085a50b46016c206858d09aa35242c0889b12ae0f4c661489b8b2e12742488d0290d30b2408c82fb1bd91a862df86a10efe119421784750cfe02ac1e988690b1a2ee446348698f4215f42c187af0efa0c0c57a82ed0ecd1dfe2178465184a1ebc1e9876b8b1a11cc33f80ab1bb61d9a3b4c2ed11191a86588868317ca16fc06f8d7f189e09dc41d45bf8b7e1dd45bd833b16a6119421784750cfe02ac35082c90b0233dc434856f0ed61732350c43b16a62dec199833b0af6119421784750d02196433f80ab0d421da46ce82ed10dd1a862c08cf70ae61a823b4c0df08ca10bc23a868317ca19dc33f865d01560f4c08085a50b46016c20684d51a92330c44d46a182320adc1688135089a2c5a2dfc775118614a61e98cba89870bbc547449f8a26127a1c6c77f119e0bb43b4409388ca11d433f8bad1bc20be406f86810cb202ac1e98b17166a1134225838d026616fc3388093098606d435085288b9f115417f85cf064e2e4c11284d2922734c43e448cf8efe378c3b448c79bb61d72460c77d0d2e1eba455c2ff197d21a645287d10d2e234a3b5c2d11b3a1f343b588691143037c68e46299b6218a4450891b1156032406a8b69122522ae21784651902039c1e984730d0619dc46088ab0b1e2b942d58aef122522864b288a10b1e10bc23280e717b236e464082d111e6248c4b748a181ce2f646dc8bbb19020b4446388a1119e28fe232842f0b1a248e2d888d787a62a3a460cba51182235a314cdb10c522482460c42f05a20c346d689228c5318a44b288c1126e348c3d4479d8afa2ce2314c9650c52230421780c90f521dc60708be88c531dc4314857b16a6257a3b8c57d0c5102fe08980bf163518a62178465177636f43ce862901921dc42c785a50d6a2f2c6f440bf828201f405f477197761dc4399c42f08ea1a0c33b8be5196918a621783f91182163c2d286ab0c4e1ea439a873312be23cc0708629147d23065dd88cc8f3b11b43ce88c118fa1ad45e58b109b7b0fbc5dd86249b6337ac4904b6987a62da255dc0d51aca11b421e8dbd1b622ea401d84bb15761604034849d167537c619a8af696730f2c19a8b3908e52cfe2db8b3f057137be19984049bd725944008deb0f5209e423288cd0b1e10bc23a867f0156338447982c902322ea4604895e9bd725942178b110cfe1a0c0558be51ba2312c4af80c9193637aa6f6ccf70b0208d415b4deb91e6367417688929bd30f4c6ac4de78af6379621e8dbc9bc7043c04a81369bc32fbc2e04ddf97ce2e8a6eec4650d2d376e17c8095151e376622781369baf0b046114dd581be30726e9c63b0bd602da6e8cd690822313a6e7c20b0b1a148c1718d9e983f02541708c1f027137361c58097026632f41d14c41863631041304dcb858230ba608c0df0b1a0b946088dc381562eb46e14dc9858a084c18e4ba185ca2e042278ba0974f038407e8bc70be6113c5d68ba69b8f043c16b8c2099e3111c6784c118c6a304418b4c4f88ce313a6e2c0d101ae0082608c4370d5617cc60846bf8b1a0b9418d8c210c6a113c35f4dc385ca36fe649844f0269318616c8c611b6d2cbe16b80df1b3a2cbc5bb4d4f81562eb409b844f1925319621b8c6498f7353c0974aad95062b045564c078afa245a56cc32f0841154628685509577359421e85871b792abe20c8c7a94f729ec55781cb037a2aea557cad9038a2aba12cc25909952bbe236843d1b7d2b96221810d00da0a02147cab915ca0a3c57745ab8852301a2d1c5a3081216aa334c3cd09ae19a26e0c5c518061cb22ebc58f0bae1de236ec58f0c091b6e36d86dd004101a60748069021936fe6b28dbd097629441a146058866119c19a857d0c0936f606a8b509b77166c2ca823a9b0310fc6b5c3df08f935a621b80cd1ad503c62338d68817f03c405f80209aff10dc6244d7d884e360264ec4371939329621b8ca4810f114c0434669884e19a25e6c2e117991a6e2c9869a9567118c55941db89fa076a68fc1851af9239618588e4958306f45604c8f8b4e35fa62bc0e31a3d0d2e21b8c56865710dc64741b586560d2a0abc0850369051e0a381569b73039c5f8429b88720a6a6dbc5b105b2324a60bc521182e170a52cc4ef07da29625e8c5990b2a2f4429585ce875f11b422f8087810e0eba69ac05f1a6936be196849b091611b46d74d73871635ca6dac57d0e4d342e164811905fe342a6b2c46d1ac936ce21c846907fd36c6196849b091610f46d7c58107fd36ae2dd845e95fb01b46d54afb95f62b242a08afc96d310bc5b44dad8b1a0fda55ec465157936ae196832f08860e12637c2f117152c8e02e8c6e85570aac22f471d88860cb419784e916451c5e19787158b3636aa1e0c3c1077a0f2c38b43c18e3a0f0438a4d65887a35921cec465077a0e2c1ce8d249b5703ac2104da982c208845ad429b88d2100214cc29b089e0a6235cc6b902712fbe223844f17dd369e01d8da5896e0d126d1c6fd0dfe127a6d0c0990ff119060a981510575040e0408102829305243204d9f86362df42e2415d890e05725b2c081036905965b281649b3b043c09a4d9b89660684019815c8c1b17843064d99809e05ca6cbc4f5035d319606f8c649b2b21f44948527121d133e267816e9b2701540b64d91812e21da279c4f30a21363e0278170982b) (ReplayFast.packedGroup 6 0x112c1cc425980c6256c049806104f2232c2c780e30b561aac313877911de0bfc1fc8c27045e098417988908423012c051409380c60184164858304f20c7c4ad88ef119615f44e3406380c209f46b28abb10820b3430a886102aa08441928a8680c3024c5f9825900c214ec23587a11aaa1e2c677804709de018a12cc46b1aaa011c12c4227808233aa031c4d715f10186031855b08d61ea463c822709021e2c3ab80770aca1374030899c8ab7037c03181ff08d6197c2ad895f108a01746bf85f909e217ac3478937087e360423e895307722e222adcc7904b301dc12c855a8cbf018c1138dd112bd018e031846b0f521e8463c8d5d0852119c240878b0f320ee419a838b012e0d241d18cb90cbd096602e898680c7011c12c8bf70b1a018c6b4895e80c7037c21b846b18f201dc2ad867105920fe419380c905a20bec677875d00c621fc34688b28ce316346b480df183a23b22adc82d071b017c4c34259808e11ac6aa807704b221142778c0d126d0966235847f082e22ac0238d5509020ee46ae838d04b21dac3124063866a018c4cc4259808e01dc21b82bf059a0c7c31285d10ab619c4606885902aa15f40668258981b1374031899c871b037c410882d071a20da5fbc96f109a31e402e8077130d1556286855497e71e9c0498bdb9ba2256a049cd5f01252dce6948c1d14b31ca44694587818208f2049c3130262024c29d85870af611b452c832507aa297c52783ed087634fc1ff833b049e36a45014a598f4e037c21b83130262024c23683d514b209dc4658d21126a10ec201860118ae224252cc53b1082136410e805d14b228bc516837d12f1161e6af8b7280b305b40b7805909a10a6e21c8be30b0e0a6a5ecc4bb19a12dce5ec80c9062604c404987a7086e037c6848b731082163c13b88ca8d530c8c529435186a21aa25ecc46d07f20c4c09880930f4e23bc21b80df0e523424465827710810e7e2868a6887370e6c222839e97ab31f467d8ce08d7b0dcc35e4ba7886e037c6844b85823216dc15c48c5930e22c66a58a368ebb231406f875d130e2e9c02f88b096e7037c5fb4b69890e12542c04b51812e0e8a29cc53917e516ee2b885bb090e33da58bc04b00dd2bd61818b72868b00ec1a2493381be34123bfc59b0ba11a860f285188a73122424a8516871b043c350425f87160ef429383a10b89024e049825f0a720e34064877f04b624cc547cccb0f5d0e36049825f0a7203243bf838c94fb0ef46ac477f81c62c445f38c708a731e9c049825f019210dc3bf8a7d0a7225aa53ec25b12670b2417f8d628eff097c04980c901c631c42f980ab19c223ba29cc2f7174d097e049853912661dd431480930a7224cc3bf825e91830204047425f926610bc12f8465118124ce21780c916221a0c5f28c4a836706cc15c45398f4e024c314893314fa309429c852f10da02a404a89aa94fb024c4b580c901be10dc07e85f30156349c4484933819223bc06f843711220bb45ea435b897a2d6a049c0930ffe0d6c0498629126621a2346cd150d1926ce25a857e92671e9c49982ff0a7214bc4d98890926710dc071858f12d60bdc5d38d151266098433b824b18f924ce3008c0c92472adc55881c914f9244e30088c797ca35fa434c72911dd0d6e04987ff01261e9c049862911960d6c181859b184a1744477852f1a5622421adc86912d616346b480df086e256c1ad8935079e017c08085f90bd602d404a889090d325ac477879d8b1a37523b5c303064d1a861a48dcc8b7f11b4294cbdb16a10d6e5a98b7b067621a2049c09306b61d3c2c7842f08ca03842948d690d4216fc239867f0c4e1f845ff82e70f9116fe1e587ee8a5310bc2948b530af616fa1adc093085e0d6c3b5879d1ab20f2c3c5479d8b1e19fc34186270cee1de42d5877d19361e823b5c42f08ca1dac2bd8b531aa51dae23a86830cee1da62c7842f0b490d6e071858f04b610bc588867f0d0602ac33b8be519c20d2c195876906b6237c64d86248ed32c44341867718fa15ec12d8b530c4906d60da8cfe8ebb24cc633883c8a730bfc29c45bf88ca34321c6c42f08ca11d433f80ab18ae33843ae4093812618a42df842f08ca1f443f783cb0d1211cc33f865d175a0e3435088070fc2163448946a199361fea1c6c3030b36174428f852f0d5e1fe2049c6290b7e024c3ba878b0d42119421783cb08e619fc05588c7085e0e3412fc3030b361df42e887670a5e097c3cc46a188ca0f2c612842f0ed61eba344c42f08ca1e72338c303184a294c3b488ec812718a434485bf0d42248c588868317ca037c217810100be024a1adc35b0ce1024e2368b110d0619dc217893b0b1a16942d4857b1bde024a491cb110d062f9406f842f020219fc0558c2500be237c43f889b85da3672350cb110d062f9406f842f0202374402f89308d1316fc350846d07f2119445983cb114a1a2443745bf8b7e1d3c2df87d112462d4c5bd832d0676226c2bd842f100e2c442c68b849137226c2c0492392461fec6b4858d100d248e181859b0ba21fec2978cbb077a1fe2294c5290ff5246e077869c919f37444b146a18eea37444614697819a15f426545bf88ca16fc350843b16a62dec196833b10d2233c34b48c78b1a10bc2328475177219fc1e980ab118d1a5e3be85810d2e226c3d748cf8af610bc06f8b110cfe)))) (q (q (ReplayFast.packedGroup 6 0x318a5f1c06110612f7e67c863c8f3710bc3cd4bbd81c60b7409c479b8c6a18f45d68bcb0f35175e214857d0bad086e26c821b0aa52dae0a9815105652cae1a483bb06c92bbe237806095cb12dc25a83fe94ff163417c8de08267037c5988132919f015c5b5486d81be038c3ba479b9b0a324a369c2dd01c630820aec039010207640ae81b68d9f2d0c05c46b7812e2222357c2010ecd106e6ae852f07c6114c22a83b10836172a34cc3bb0d5d16a633f8bdf1659045e08b86990b52045c4a4469998ea2212344c19d02b116a62d48699022e15ec2be893d1bca1a2234cc5a9022e2f8c47143519a7e0d446e2468d885e359a344c8e31b961e4a2d4c117184a221460688b68b1330e435b4551881632ca08bc11700c210bc23284750d1618fc2c485510636082443a455185c221d21f9ca37130e061450141178aa201841898465085e11d434186770d1618fc5f283f3023211b4344811715de16a418b85af85ca0b8444b45a988ca10bc23a868317ca19dc34086590cfe2eb415f82c5025e0324625878b0f5e1b3c36983cb0b1a0b942e28c930b5216bc34c8cf08d1334a41418de70b49045e1f981170192035462587af0b1a0b942d2831714a609141328a408aa30184232842f08ea19fc31386830cee1a24345863f17ca0fcc2a8831705c230944374689885e1a322a8c46d02320afc0978ba90192312c3b384dd85c230121f9c3f309ba23b408782d700c211945e0879a87e7018421484dd0afa154434483f311bd1376473806108ca10bc23a86830cee19fc31388cf10da13741f9893089bb119421784750d0619dc61289630b1a09ec2d484dd10750fce0308465085e11d4345863f07e629fc3cd806107e629fc217857d1ba215443be4a7f91ce233e232842f08ea1a0c33b867f0c4e1e844368dc3184a233a473c5830edd0fce2c1806108ca10bc23a868b0c7e0fcc536857d0f3723b42c4c2d71655107610c831a87e7160c0308465085e11d434186770cfe189c1f98a6d0aca10742be886c883b09ec612857d1076258c2c68a7e87e70184232842f08ea1a0c33b867f0c4e1e6c2c4886d00c2119421784750d022cdc35280c906262b9420e844311ce01b42748385066615f41f948e786260a022c4c465085e11d4345863f04f630942c4883b12c60864172831a8b130ee466e80eb088604341b684210b123022445c3bd177921b621788c30d1b163c16e80e304c21a34422c42f1a8916ae2c785aa8f3701843bcc3d314bd1a3612285a48ba70e2c5f940618ba6306403043f38852119c1f945d391ce1a3403085d30af637943bc80e30eba15f4445477980c215ec6f2879a8ba7239c34685d301c621122e9ccd70ef221b42e9820919d5335e208858f0ba5239e66b868d00c233cc2bd8de50afa239c087888b05822f32679ccd70d1a2f8c4774cd7984a335a613cc2708bd0e66333866b175a196c1cc85c099d7102c2ee4cd792d61a3463a8890869f16741a74813841208644094cc3837632b265cc59b061233d265ac1631121319e2be895a8ec702543b14bf78cee16aa3b1c0970ec52f8e08782d7058215442058b8092370e2c04b8bf28aa30b5c08782c116562e045fb863880c301845f1891a842b08542a842b5856a324a5f1cbe30536319c3be8b7105362f8c3d7876718eb0b9410480950636353c31a4c67821e0b045e6876698cb13642d145dd8bba1692613c5b7167e0ae4283c50707252cd61df8b34983f082405b4c0d8412038c60f4bf78cee32ca5f9c3bf07452fb61e7838b1a012f8e14d878697bb037c5e3c75d11250da6165812e85370a6c5b8836884d309a42104ba188722f8a14dcaf905352c6610a82c50639271e1e780ba85372c645d080df0536032463885f31b86037c4e34ba19822233a5bdc5e501712c6657c836916322dc66128282853711ac14d4b1981be10dc47e8b1912510a6e21c8a5105352c6602f81010be61a3c17c887c95f310fc5cc4ad98b1a2e821b4c3691b96037c55dc75d10e9271e3ae889692a7022c077465598ca19542fc436981be10dc23588d9021e374448b843906d223f4605892107aa254c48780971b9a04cc206860117ca19dc07e85a5019215ec5f1495388d635aa1b4c0df086e017c1e7810106d217cc49080ab0cba31d428e83e3121d0da61b48953066615ec6d94953886e017c26b810116e2168a2e9c75d10d916662cc85d292371e9c34680df108b1d74448477985c20b74436475d8412307a347c0ab175a36fa346c061123d020e22f8083072519c606f8bc71632090c5f6465f8b1e10dc31a86390c4e19dc5f2826118fa092c07e416b891a12742c040f5802605ac07a8b4f04e9173e2428cfc822f10ec5bd8b53067636bc5b4858119ee12742b78d3f0b9e045c59d835181de0d422e7cd3f087611b422f807f12360e4a031c48b09361602030c0611832018a2b2c57d12bd134626881728897124c24d859f15b1096624d8497066236aa049c48b092613aa031c06300c20c4c04986290896256c12c84290afa03242658b370d5a33cc13e88408127018c04980610896256c214857d04f2232c634858f0d5635b431380c90ef223bc2e783f88ab710a466b444b80c6256c4b5858d089603246b6444b8126018c2c1895b0afa2bc42c6806113de090c13c85ab11961aac07182f717b9084603e82108733) (ReplayFast.packedGroup 6 0x6ec0198b4a9bb70c940d182289b0f0134082806e809305f426280491b0d37660e28a229b8f0d4c66844bd837612f46884dc38c8a18cc19b850d09bd34d64f989ff038e27da61ccd35039e30e269aca1f0386292a656c1a3020e0a1a62fc129138128f6192822893972da428d4495892a146a4e1c2a70376272c51e8a67025a049c4e184f90a35299e62f81bf1a69270e0948a67138606f44de4a67896a299c51a825313e92f4e1a9807094cf06f45014a3d939606ec1538a1313e6072450b8129025a049c4e084f90a3612d41298a2093972734153c1bb15262f4c50f81bf037a292c4ff8129025a00e44e58cad011e22fc00c8a67054e092c51e4bd3837607340e581c113e6285c01c8129025a023c6568019117e0a9c5e98a14854f0a9c2bc823c97a727041258a20952706ec5098a31038a071c4fa8a27007204b40478cad003204a44e1803917a6344445f8489146a08f45494bd38252270c01c82a7117e1b26512824b1469195606f843709ae0f6c02f86551801197e02f83db09ae0c6c31c865317ca0d9e1b38c008c1f038432f440381c2100a256c2d7021e2f4a1d3c6070d92180c33180970a420e9a0a3c4ad0672183c0a34db780aa029a6cec02f00e135d602f83c301693566336842098b3149c62c43f78b260fda676c2090631337623680d519d9333e104879b06353036606831a994f105400b801b014d113e2c6844e855f0abc6534cc78aa231c205cc219017132c666380c901f129561a98335079e33bc52a4ca9812a0be409b4a97952e11da643c2e304bd2f4e0668bd28d7f037c35f48ab9abe18921d0c465077a0e822e3c2ef0a4e16c42e34537875a14da3dac7b505da0bbc3de47b58f6a0be441144f79b7622aa251c4a319b9131e08f85b706160ae20d7c4c709ee07dc0d745c58b1a17122ccc16f099e166262fca13144e070c4fa4c29961e15e422f4bb581d2333a5bfcc5f08e92cce16087e0966303546544b2f81c6371a415c21d10550da608c836895c336d439d4ac190062aae2be87fa9527092c5124a91980e24922b2c56512d913fe2be888c87570b8416a87e0872713fc1d583929503017c5974a7794ee2ad45608aaa94ef2a0454881c114ed06ce02e842b16623672090c021024206ca05fc037017d0e86293838b074235d2546cbdf06312a262188bb508e927b61608b7e93d7342433f49e9885e321c6db49db8c6a2ccc5e08bad081230a24ebc307190119ee0668cb088a30ef46ac84510cfd19d619486748bab175433d49d5872e0d7c19b41ad8c3206b214ac295142d06c627a81b0848f12cc01c8b5a8487090c12389e9049e09044f5424393aa090c549824b1511090e1218251151927564ea89d7048a276a4f4c24713d209244f6424784a609341238ae089e714fc2794dbf8c2e18740d7c167000a06ba6deca53064228da6d8c45d0289300621a8c009b5719fc5d686c491d3012c4744da987de0cd4677897e996332c40784d9f85ca11141048c349ad7035464d4aa994a62aa45204d67939e091c5204d638036003c0474d4f802600640534b0b8a8a152c5854a8b885e2a2a6a5c3d318062a5e54b80b69a9315cc11c4d45894213141b1854909bd34e62518149066e19143094d3593ee06f450b4085810a06e2613c5b7184d0d9e205840f06cd34c66c084ee9a5734845d78db69a4310bc23c4d098cba2eb41d34ced99020c7c4c74caf8066057a0a0c11302810fc650089bd07e227e2131c59304c5300e23283d308ed11462328450889f0b8c69c444d87b634d21fcc2db0a5903b61e98ced18ad035e08982fd01da0b241fc8c7b01ae02fa1d3c3a7074a103465743a98a4e0b8c1048d9e827304e409b840f0822113422783a91806171a4efc24d049e09044ef8a9d1ac22a6a66ec361066d336e070865f062d32f608782d7026d101e16b840698e704e409b840b19b92f0e1708872880f31cc33f84068c4b1894141408788b6021a078c42701e101a62218068948710c452140b181622f0a654c46d19b5168621b8d08886710cc2d0465187761942222c2f9088931be0878bad015616c46374445815634ac6544407812e0f1c6908479089211142038137197a2d42695c0951bb1349e1e38c729a470f6465b4d21878e11dc639867e956703345594b3385ca18d431e8be1175a2f2c6c28b3299532eb405582f91666349a60bc971165a23425f7c5c5081a305a5d1c4311a8904d62f98be501561a0c09a41018be604022e1c2f90a462fbc2e186c7170f2f2c5c381359746112409a4b2d8862037c17b859319522fbc2248b2c98e719740558097027204dc2078c729a3b037c09c4d1781922d4a352c42f0d491a3e3418be51a1916a65f780df085e163434785a8983f025460f4d0d885e312a682c24b04c132262328c891965340e2bd8de5180d340616e831a99ff32cc4284cfd81be371a67dc57d129933e61ee847899e70b0c46c45858916126c2c24cf18afa31a2352c4630d4933ae2be88c299c713a41bf46bb902e231c341455587b2017c35d4217842e1552659c10f1965337622484728ba3166c18185d099af0e2c04b8ce29967025468b4c9381be313a12fc46504bd31d62be8abc97a32f442e64c6388c603342be87328c8304643204c39838a285a610ca0302f22842606c63d179632da604cbd3189611246ef4bf389ae)) (q (ReplayFast.packedGroup 6 0x56c43388650b1a0adc42a8dd50f7e08bc42b809b1776214a15bc15b10ce026c4298ba50f7e34cc150875b0136214c5d284ad0f7d08be432815b10ce0a843ad822f18221efa117c09b10a6162c432822f02b721442de809b10a6056c15b885706062dd442a82ed14a5056e04d88530f7e056c5cd42b785421d6c130c0df0eb908be6eb886681372194150875b06b22184218822f0f7e12cc42a810f19c20ba45ea8bd70c0202ac09a809b0af6032433b867f0656217c5a9834b08f20d8c42c422f85421d6c117835510c108be117826110ce0bd442842618906215c11782d10282096c472857710aa055c554422f88660a843ad80e10906215c08984310946219c2f084790cfe189c5d683a704c2170442a822f0b5a0bf416482b689470c14529448386260a8412d82828867163c432435985421d6c1aac865086e163c0708483180230c402f85df10c63294339834910ba0f8c28e835306b20d546458980874f038459242a1874e214c60c88610542109458e86830cee33c443243a7983221842198857074e1efc43284a709460c1c0ad8d2b10a9129e60c85e110c1128e1d38c810f7d10ce1d38bbb0f7d0e9e1508c1910c22c7433f80ab074e10cc42a84a3054230644308b1d0d1619fc27084a710a110ce1508c1910c22c742c8867e85433064430885f087a0a843df885b07a6300c33f80ab0cba16ec42a843310ba349c04b838b16a20d1c6b58857177a0b94429871510cd10ce60c886105421efc42d8c030cfe217c2198859087a178c4338c4710a603ac34e8597087a03542df45e385421efc60c886110b6300c33f80ab10be10f42198859069a1c541d345bb9832218415087bf10b6300c33f865d01560f4c232885f0866216421e810f1772338466b886710a621741a687148b2302ac67f42a18542217a219cc1910c2348c6f2857b0d06194c33b8865183221841ec842d086631a4404827b10a50a8623680d51bca10f466e8c81131e2cc41508bc50b75128e6b584a289672184259875a874f0e9c42944b398c6217c3df875b0b22215c06f84b28b231efc6af88610b2217861e9885a8b23357c430875b086e11e43418be519763434651885e84c7038c68a82628b172e9442a44e190ce11144284139879204e2268cbad0cba14841e48bee89671d7442844ad895a2194030885a895b037c5c384310c5a302443280c9019a217c2688857096612b440444d188623024066885f08da032406f8be11b960c5c42a82bf18ed12ce64d885517fe09dc42944ad8862037c09a8c48894f18fc42b8209094e1efc170831a894f215c3798b47057e0c72251c85f11ce21921d3cc5710a104e61728521074e025c09c448395f22162226c09105a20502209c43517e90ffe186877e853f025c1e1834901be327c600413b81be025414f813a874b337c45f43398c4e2c9a14fcb43089903b623280ec84730cd4328423393e2061c50641f7830a27c20dac03101b106ae0708c0082b30bdc2c980e10b6208c40ac419981c231220c8c0cd0d4903fe5c680fe826701740878132831b10ac256416980be19ea0acc10f02b1056e433830d0f7d056633886308293357c023402b853e08e2011c02b004607040e38dd90a1206ec0a48d35148a289c0cb8b488297108413984d08293280c0a4867d145500ae01181c11bb206ec0ad802b140605246f38a2e8293065c0ac4007829601ec02180068057056c01181c11bb206ec0158361029205640cb819d12f105264fa8ddb12e5011621e83fe8057056c01181c11bb200ac022815913e90116015815b037628f2015c15b004637640228027005608cc0a481c1033205a20a4c1c1035625e2022c0230382376402284c503ee065c6ec8045098a0642022c023038237640a4804503ee052402281bb036a06344d28039199906d66ec8149008a06460c889f0829305dc0a48023038237645a281b4846704a44de41b5836a07de4fa818f140d06d60cb8a02829312a43098dc30c2d01160bb80450292008c0e08dd9037605a40da81ab833a27d2022c177004613d40e0814b1bb206ec0d581f503ee07cc0228169138606d60cc89a3005e33320b4c973032e25e2022c4a9065201140b486910d261a5430884830c8a17846c589d509460ce403280e10b2214341ca842b016e17942f5865d074a06d42094169808a12a419484e109be351428684a30cea190c325858b0c22001c2f18d8b00ca038411980b704c218ac2f4415b804607040e38dd90a1206ec69a8a270072056c0bb8199033606344be8a49141605240fa8ccd134d05262628361004e12a469c81490a1a35da0adc5091bb208ec69a40239bb206ec4f98023142e00e40e68b4d1425008e3248a19094e37644f981bb097a056c0ce819712ee008c62f415b944212a41a98b4b02b6003401e8033091212cc4e08977143a2814321861102d128160158b608c9337644f9861b837619f2253cdd913e6129c0cb8dd913e608ee0dd8a8482d3092c50a823b04b6099c5028045098a060c0b444a79bb227cc0dd80391696284c0e68a17025237644f98de312ee27040118b551431008e0dd8dd913e600e450988bf1442129c01186490d2a186a6f3c4b31a21186e0bb818f033e281450e84c506c2152c26f4023804606ec6ec89f3007222fc51084a716c20d8430d8a1c9bc737644f98de1833a) (q (ReplayFast.packedGroup 6 0x169c212842b0f49161626285d48aff2b9c55b81f315410a56573829515c514ae2d985b50a5629322aac32f00de028c29783b68a6b10bc21289608a670f74466413b85da04ea296c4390a51144621e85288a0f0b6c43a44ed90320bdc3d844e188c61a320afc19f02bd130e252817d098a137a259c35300ed06d608381b4895b09b460a42ad890a121c29a40a3802e006c05142438486099414040138026006405140658c1a0192155c2ad0555128e2cb8b62893f025435b449b8412111404a8b7a892f0c0464041438122050a241c07d075a36da238c55f11b9114617289da889710d42aa442d886e35ea0a3c02d028d107625489d4863f1194259402b84ca00aa019c033063d02260448506880f10c45f443c588621dc21e0c5330ba1085e1ea8216877b10c4604412382462cfa1d0c43118950a962f285eb01561a146394165843e1b4c18d84490c7a2f2c6a34005879e0f6c2884003800a000c0b28b0c818b0a940628b4e870329a429e8a62860727143d183d50f1d0a5e24484ec83eb2ff420f8bce83730274170813680df06e418181f500de1cec14b8381193636bc064843b07821c8436a84650d1e11c21c0c73b052e0c0c3918db50e4e1c8436a83bd15650a5e14b806f085a1cea181c1f500de04c439d87230036005c052849b091635ac2bf8db508390a5e60c859103ea11ac1648119003e31ea0dcc71300de045c39d406f80de1c340dc872f0dca2e9414b83030832003c00f846b1b5e0364007801b06d2023a181c6e517fa1cec372844b087e108c14b872316520b4436a87090dfe34a438d873f01c2149c1a4864d0d86171214bc49f0dc906e637281b900de1c3417e801b002e029c1ab423d883236ba0fac06f0e1906e603786e50e1a06e439f873b0e4616343908713190e1bfa0dccbfd083e33020d9c68b0bda02d20bac20902e30b6c18d40b980ba02e2037c06f0e7502b62c6842f0b62130a03ac30518fd01be1c082890e460e842038075015a11ac037859109020ee40b88259024e358c1128047064e1bc416881b282e30a240b8830302e906ce0dc81f50d96037c0d941f586921b54270872083731b3404b813282eb1644312417188d611fc20b84190936007c24980171156052411e817104e902b639783a1085e0f14144801f093608fc520810f02621c8c24b801b0926005c0dc80ad02ea288c4d58a11052e07d422886fa878b0e8420383810512125c24d801f00360f1418181b9047a2aa21e2c6d50e7e0bc42d440758e6a1c8c03a83c50742101c690867f01561b5444d84970936124c2458da280eb01d4397409389ae1c6a03ac381080e11ac196800f002e295c6aa809314c6052403a898706c21c6a20ec0971351101e00b83a10262006c0528723012e0cb46b2858515c226a21d0c6e507021c8c00d80171776101c053814106020c1424187090e5e1c8439f82eb0741101e1c08113051211ac2f7825887030e042038af90e5d101e20e873b0e261c8c2178407078e12b424f84790cfe1a2c31f852d09461b842c5c21f063514b616b8d268947003c00f801b002e0b441698c810db5101e20e873b07021c4c391852d08861c5c21783c708f234ac3458737043e128c20386e68a5b1b5439d842f0e261c8c1e384790cfe02ac6958079083a1cd439d842f0e261c8c1e284790d1618fc29686d90e261cec2178723078a11e4345863f0a5a3144380452d85aa14b220ec5ad0e461c4c39d841d0b160f1c6958c510e7d16b6389873b022e1b922c5c3810b16107439d83810e260cbc2218c790e3a1c5437787310432318220ec3810e2610742c58c790e3a1c143778219093e2cbc36f458b80de1cba20ec73b0e261c8c20e84ad8e120f1c169858f085e11e433f86830c4e19dc5f28c690daa03846828d7a883b1cec1c087130e461c7420e84ad0c7a2f2c1e38d20895b0b4c18d82190de110761968d65001e007c00d80170e061bac23183c7043211dc345863f0946107416b86da80df0cb4007832f002e10fc2c583e500dd128e64082d1186510b6030871e87030e0438d8591001e005c60c8071065a1c9c256897f066a1c821c0c71b0e5e1c84391842d14fa19fc32e84a31ae501be0378380826710dc0994591887236ba2c5c32d065e10fc1f28ce289c3043c06f8dcc89a30c3462980f31b6112ce2128b38895b1b5402f871a894f043c49944a381321bfa24fc0e7194d120e2d8873e834306846574433987234d21d3c2c905650cae28a849e863f06741ad4301874e0cac17e8301060a0c7c43a8891112e21bc62d86c717962c5466e8766863f0c7c44943a7863e224c182889705fa0c0416883a710ea21bc44685b10b26109469e43a791220cae180830505a20cac44a889710de325436186771abe16ac446432b85fa21d207fc42701fe03c218fc32b063e0e8e2358d5c863f044c195831f027a10645cc436788d6120218fcd4f0656306418f8d5f08d631ea1acc349066a0e2c595864f0745095e1a4825716550cae17e832b10e90d560708c7117ce356a195c32b11223374180830505a2225427f8355192a225a1aac42f0d8619dc634886e86570c143b3889706020b44195886e86971b045ad425f85ea097a195cbeb18b50ade10f82df09a230d2150c05f09ae0f6c5fd86b30d6a13c42fd8366845f0cd4563415b8a6e29aa04dc2a10eb6) (ReplayFast.packedGroup 6 0x2c6215bc53b0a32087c237809b063a130c10a839f1291085631d86a30792087c29082b71ba6085404887f3185a22da34ac2cb057e1bac235809b12da1eac1098c0b063a24e431d85eb0d291bae165846b08de0afc04d8213063a18ec2f584c30c0a1ebc4b78c0b0d2a24ea302c46b0b1a1bac3d48c0b173210e430246eb857e0b2c04d82130d9b0c7431c8be50cee0a0c5d28d5f0d991ad635a89ba8dcf200c6e588f48db7311407c44a7894e2d0c36d46e58da61eaa370c2cb01350d0e4018939128e25541a189608dbf1fec3f787f30ff210a411c44a5894a005c6ce44a59b3a1294004801500960d6236dc3c91711102647687a10f3a1fea080c0df1baa0174637840902011b663368b1a8c97192c49346cb8fc61b2c481469792f228bc0c489f48a0b0f6c26b805f0a0a2fea1abcca106ad021e2358086859f06ec167445f886e1a5a0a0c4671669021e08985b7061607d422f808702811b4e3c980610e9d1b3656087fb019a331a0dcc4370d9a30bc4008ac10ff6033410f8c3f082206e2366c8f30fc223b406f821f019a30fa11cc46704711b2e2c680611baa2352348c58d0c0a308c4768dd111c518163c587a10c0a1e4a325c7ed00c2241a323c64b0e89130e03086b70f250d8e47d83cf120509ce1b184c284e309c4139460b877e0f4c48544f3885e03b2261caed13260d8457443b3865e0cc41d944a5802234ea006c00d046d0fb60408c1a82b310c40ac43e987a620920dbc1bb036d01461a983ec809b0134028436387d22bac1b1899087d30d741af899486f7127c3e443598cda10520a2c66d02890d0e04b8358835f18640d7414b809e00bc0a5433786a60fa20b3c353068500b6279802d0c8e0cda000c18703de129426284c30d221a4c308860b02ce0004586427384e610820a5cd8700e60db41bd814a8c6707bc26284df0c6636fa363c1bb0a310f9e1a983e68d83220c030888e811f06ec04746bd805e2c5a35bc0df00c22b644a446b58d6a02546c846b58fca02643e0467d97c620fa30fc61f0fb5192e3c080610f090a2e4b2864b128109063c7874b00c21e920fec28b03fa06f4120441380be10d43298be50825198e0118a4a845706ec1154495891212521d2c43d0cfa0e9402246038f5214343c944db89b6260a209cc970825176e29383bf013237022d2c099077516260dd81bd1a2627da12ec25d0d550bde2ed8c68837316242d2409d83720274331860284c70bdc13140d79b72035a08fc5b7023d16b601285ac883b009c20e46b380761af2354c3ef14a91a961a98da88d3f0b8c667439388a60e4a14dc0f7053501262528048896b12d44e5465f843e197a34ec7af18461df2331c66307751a6e6e788748d2b017c1e180ba8d1f0eec6268d7487770e2c1dd4601865e0cc4300416585ba05921ddc3bb191919ee32e85d28ceb082444646738d362df41fc462395ca13ea213c885116e058c41943b3876601ba1acc42707760d6230fc7d5066a1f5a12ec6270c5e09722eec50d128d15561048213109d107e11185dc857b3304185841f1855047e185811f0579102e5038a2f030625e214cc3310aa9097612e81ef05310ce61188b210c46187c2058409067119c64f38bc9157d149604c85248caf35ec61e83f88c9f047405080208bbb1454272856c8ba3082421b82db01c2163c18d85d10bba18e45f2824b1af502d662180b48bfb17f432b464d83ca29a2325c50d013504ee087813a8c9317ac05d425f8b26097a295c52b17a115de21785768c8b346c67c464398de19fc67c840b08123072318c2d519d9185e62b8bbf19f1184e08183c08c1b09446874601876e01ba2cfc2df08620c5c2cf8b9e8b9b36ac58a459f888e2f7a2bbccf91766162a2b7c21f18750bf6160810f1799035e06b82c905fa2daa27bc05f188602ea1e5c3cb196d13b60e3809a898310c45bf445788ae0aea22ec56f0b3d094e5368253139d0f06533892287630cbc19883b100dd071e53b83c1038e06fc0e68a78838f2a0c0e38a72878329dc55a81cf15590a2e14589d28723308451b434f879a0cd41cd42ef8046287a176c42f08e50a2e0fe81c113b109060e289e483fb278c4f081cb13a107ee17f8a5283a30c9c16381d317090076176801c82b72ebc34d41379abe306406c401f813e0e4200ec095021e04dc5df8d208027004c6af86a9064a088460c8625003a205c42682ef05f21eec5d28820803b357c112822115ea160c22a845d1aaa120463d84ef19de0fa400e801f03c2079426083c080271aa419183250442056c13c8a4f03fa36e427685b70b32284440b81f303f6288c4d581d10026280c27b824083fb07f4306880b101a0bac40c41fd8aee2904145882082b7088414282210d5218043098225064a0c8c0ad87b50b361734527845508ba16cc097858703c23504520415b83fa13b430b88470f7a1d64421884b012a037c1ee8c631356112c41e815b105e1a7c138843b069d185e17c87ba8c27088440b41fd984a0a120adca1114be07f40ad460d8c1a0bbc173881e8c1b206c17a88228c0308845dd82848483090452044ed8f6613b440545fb813231622f1c0e70219178633f8c02836706cc69245d58b6e0af22e8c20905b631022e2c53f0a8e28c22e0c10f05ae2f0418b45bb8ae600aa2dac4350ca62f9464c45ad894a062458645a7991e))))) (q (q (q (ReplayFast.packedGroup 6 0x14cc40e88c308c606121cfc58f0e522aac40087fb07ba13821a5c01b11ea006c452827d0036163c410835711e50bce1798a9b001b00341a54357885e136462e8cf885ff335406f891283f3081454f848f099e364c5588add03f226ba163c16315390616346858f030a2332091c697024625cc0c589fc81af26fc0c089c88037006c16380d685f720b43ab829f106d0b1e163846b02320234097832303a60e9c060813681af0b1c06b82fb064d074623786e481af006c06b8c190509006e0e8801a85e7277c537416f82de05b42488b5e8037006c14cc7ff128201844b342638cfa1ee200dc01b03a32eec6dc81d08037006c131829910063094403858d01ae1eec163805d149e1fcc23283d309820944346429984c6006c06b8c2501be10c414c8849102e21342c685fe8533037c14c8187128d0a6606f81871afe252444282f90269098e00d82790ece1d3c3c98c2503f61eba0c3c465030d08f66ef83a08037006c07b81d181ae0a1200dc01b0eea35ac45b88d108ca33ac0e88d290479074616382ff03a1006e131801b0e9e201c6b5859310061fec56087f308c608f61e9868c8037035c00d88491996213200dc2851ad614d411e80ed00362522131c2ff0b6e035c2cc82630f921d3c3dd880302c635ac5558583154d098e06b82631092205c279883284c70bfc2db8599050a35ac11e82f302c62a8a11ec89519d222320fdc4450bc1061e1e98b22830b10bc67584d908e62e0c2d1401b84c6332c0b188948023006c0084121830225d2008c0110016006409041238d2e061c0c2898281af0524091804708da2fc411e80d68247048c0fd880312ce09f413b8c170f5507ee13b827d0246011c0fd87ff008e09dc13e812303f61d3c3e887f3193603241e241fb8442326c06481fb077a0e842f98be5175a1a0c588888514fe14620fdca8f0ee9048e13b8047058e0bfc5b58123053214ac685846d197e122458783d68247048c40181230ffe011c13b827d0e9e1f442c780e110021fcc2328abd06ae15ec3f78b530192101a091c12304ee234444a82f303f5048e13e8277008e048c110c0611281048e091846d085e0b1c08c812f01920e845f28683162211e41ee8944824711b417f8221058e048c64d8d0b0232034461483031b7633d41c987750f521d9c1cf82f31589146644382f3117104865b5812089e31ca445b44c7991221ba261ccb30ecd11a62918d8288a32bcc1468ab8882714f456643d7882e1654294435787ae135c54541f583ea0d5c263414b832a052a000c1bd00010ce61608338881311a429644038876100a1cfc20d0ecd0d96172836486870b941a1439b9622251a1c4c3c711fd0d9618c83438c6a11440558bad0892111c5c542b7861a320211cc05f1961080e169831683732f342248a8c827706ec2aa40fb8af6345a066c02314d1027604e82cd013604ec04e80fb03722be41b383b91abe17bc23780cd00c22b043fd87ef100214341c4413b813a0b2407d81b915f217bc60c8945110a1fcc3c9892b0276238a0dcc09d059a026c0dc80fb083602742f78d5f15f2306411c809d1abe11bc03080cc837303ec04e85ef0836357c05481b901f602742f7841b1abe24f40548583019a127c2be89a88373160c56087f10f86080c04c832513590636030879682af017c328409d9abe02744928343013a306407d8b7110061eac47a818d12c102761a1809d183203ec0dc8b71183211bc15f8156837324143c387eb1926245a0abc1b90da502762358c1901f6106c6058343056e3064141834301f6106c2c18c250152027454886b4813b106c2358c0b1832055c1b2878b0efa1d3c3cc809d0ecd0d961b280df189e253414f893086cb1fbc1b1c1690ff5055e0ab87f2868703ec60c8c5105050c865d88c56856f24e41a1805f0f5508e63a787ef1006017c36f409d821e02720abc92b128e24144718a810f2504e621a85fd165503fe0be898a81f7357c07f80fb019b30644a387ab12c211ac57c82cd019a10ac2408939013603c41dc805f066a19ac11c865b12aa0e6c1f185dd12d903fe60c815712c6055c09c87af15f235a4066893b0822017c07f415781f60adc5cc8419059a0b2404d815708110ade09c846f00c204e42c680fb17320b3420c809b02ae35a43a7415796360b4418082031b7904e64a4813901f60b243c9879d11c504e607d858302722aac53641399732106416682c91636105419081571386026a07dcc191abe0adc09c878515f223ec02f8363120624542158335019a03c4335866f09e2177c1b2840f01f504e615b87871abe04e415b839f0536130c209892889871f9c5cc843f094a0e3447c44138b1a04e415b8d69073f11bc4a488d50b1a1b2c5cc8113083210e409f893d05a232545fb86c28597104c2f4839e856f0adc16587aa873f017c4e342cb856e04e457c86e7094a261c02f8938856f04e415b82bf0d390ade09c82bf1abe11bc35b82cb15f20ada165caf90d210ade403893b094a0e3210acdb317420ccc06486db165504e609c89250272357c6038d6e82730854165846b02721eac4a38955013636046e48213127218ec02f83cf0c910856165809b042a14ec28c82b70c0629a215bc2bf08de0b2c04d821309860afc3664215857e11bc26181390c0a25bc1d1895682730afc1658695056e25c404d8139042a) (ReplayFast.packedGroup 6 0x82c34286a30436154c5f986f109aa1c6c57e8cbb0da9028e397873b085e08dc1d88601077211cc33f868b175a18fc39a844f0e7e028c1ff83f90e1108de23187268463004c6b140fd81fa198a112c01b08ed087639783d30e41008e0118a4b142e1624513420384620b042be85ab04ba0bda0ccc2d3040608c431a863d0c5e2f2c0cc8474841b0b4c2c54207815e02cc35c420586860b9418b41f99ace280a0fac42f1b59066622484470539061e1e384311a121ac20c2c30b03e904060ff81010265058e06a898e82b726740bd8aa482b30774697414982922b24568853f15a505260a485490a862b5a0a4c413159504ce57d85470a9a2c12080c5450a9e2c0207eca93037e0bba07dc0fb0392073c51840fb93ea07344ff4045887a185466f835b008903b60ad8cf8815b1b3c68e4077811a254a03ac2f50bb501a61ee846880bb01a45d4404798ce259a00ec4650d19006e23284631279004e1668013044a00745c781131776006c02e804704fa0524236808b025e096404680c901a201d403b8327060202b40768967119625ac3958d291ae219b41ac862b0c9e1b0c2e3895081db03b446888d3147e22da076c43101c203f42f98be50c4e1a0c6b8839a815b229447183c511dd01de3d787ab0efa1e9c51f879280eb0b34009822505a20c9a02ec2cd0026089400e8bbb00360a140898bbb1902337460c849719ce01d416885831b2601dc056805d1082232c6338205058d02b646888490462058c10282f31585017629a80771a52017442688330b62061a02ec58300b901de2c188f5104201761028132803b0174009801b015a03b413b827d029201dc3f0874f003a1f4203bc0fb00ee06144b340fb88de01dc07d87ab12e2056446840fb90da2dca076c84910421eec42682f101da21042358d5d18322be417d40ed999616a440e82790ead02b600d80ad04ee09f40a480ed10061f843a787ff0fa210bc07087c905ce2ffc3168bcb1bd21fca076c14904ee006c0768967030a23ba076c0fb04fa09dc08087ab11a2251c44a843101d904062178729098e13c207dc277003623d4452842f10ea03b447140ad8026017411282cd003620843dd88490e521dac40e407791ee1df44778b2d1149017600d80ad00ba25c440188f500ee04043d5407784f20a4c468405d815a01dc403858d03321d3c3f98d690ff601746af87fe80bb017423283d30bee130434680fb0fdd06662c6801b0fc216c413c81f90fa210bc3f982eb030f119446b41858e52232a03bc0ad00ee061413c8199040e0bfc06f81871291081e3d78ddd0f250616056807702ee0614142419980c21b4c17f8948830b07e452c8ddd09e101de00d807704f21df447180df030e018203bc01b11ee004c4528ccb00c207e403b8776815b004c11282cd0ed605dc00d8199030a23440568894833305dc3e480ad0fa1061600d8013044a0b343b58199030907e660c8220833328dc102872910dd06160bb88a510ea02b60b181f880d3035469f806880ef10dc03b87dd0f9a01742358d5d18f2357c070858f0fb21f543eb861f04ad01de21b806100ee11ac6ae8c7911b60a7c4704077913e23c46558198803b3534403401380ee004c00e8bbb059a006c05688f511a22124118804708da08dc52040ad82262eec0bb82851902337403a82d111ea25b4468894712ce25c423283d10a6a0fda009c07706260d2c00e81850026044c5dd82cd0036081c312846d064e04bc18283010192293c056821d041a232c4778d4d12d508366948abd048a0834338421d916e238c6a68948815b1e9c3be879306061ebc23280ac840f044c5dd827d19ba01d44208833107634a463a4185803a05dc5dd8313050a320466e849719ce0c8c2c18d930266081c1a5413395be2a7c0b18cea80ef0074031cc1917760524142401d8036018c13c8277003a04cc235880311ea25b43d5884900ba087425389551b0224e403b84ef09b504ce00e806304ee09e4401896712da1eac42480df086201746368b14803b00746af806304ee160c099876f107504ce031801d030a11ac00d829702661fec4008aab18ca1ab459b845f0fe504ce13b80df0266025c1a884d90b42298c6988cfa86a3160c2b28a6c852f23b43f088f30afa2e9a0c2c27908de1b4a00ec18500c609dc00d8313003a088611087fe803b007440087bb162a0d5c3418411118d007606f8297003a0d2e3148944803b037c1ee8b15003a1aea14bc821069623ca0c2c18500c609dc13c801b0eae1e9c3be86d10e9e1ea436a864309b21ebc531808b0b360a5c277843b06a216fa0c2c06304ee09e42c18185073e319c3ff8965174e21021cfc39f18c61fea1cfc0df18c620ec4af834b9afe2f9c58a41859aa629b2031c34b11a206146af834b1006006c031834b0f56259c47a8ce1015619fc1cd434b830a357c1a587d100360d2c46688cb114a0f7400e886e86970d2c6af818486970d2c3ff834b003621a21a5c34b030a11b41cf8801162a30c434184030fdd0e7e236801b0e5223cc58a8c310d06100c46f434b80c6006c3d3874f085e1ea4322877c830b1894031c2cd030a37946b28ba901aa05ac03184bb011a3344034c0691675061660c8184846f2f242f88236830b061400d88ef12ce232c3ff85d712b5061613e834b030a234440185350c8a25b20c2c39f19d6)) (q (ReplayFast.packedGroup 6 0x18f45d68bcb1b0a2eaa0e7ca4f14d2073c50141b7810206da15fc0f119060d3a023c3ef008d06e62588092829f053c0dc416388da058a12ac2cd03d5085621a8214841f0f3c1654205830218ca09fcc19027e018c3a7846b18161fbc3f98363027e018c60c88030a3a0f8c102413f88d6302c0318c1908de1b9409f8939128e017c1e7849b112904fe030813e82af115422b413f8fe6367c442406380de03242358d5f08fe12042208419077210540488063027e1e8405ac05f016904fe6af806318f224c2031c20f00c6055c12a8c791256044c235847f083204fc1688d5d18f20afc2c6892d0bb621fa15fc46b088231e43c58c79127611ac23f8419082a024424083b9084601bc0648c7918a221fc45982091af62d5c05b425588d601bc01b8c79088212946af834104aa11ac220838d0f25083e037846b08fe106420a809118f211042528d5d1abe032410782bf18f224e215fc2bf071a1e4215fc0f10cce19741dd879700be1a92107c79f125e24f4347894a82af24940ab8d5f122d055e63c8429041e23f44948905083630642338335121e055c3c3420f98f223f42c6806f019231e410789050e22119c0788335017e0b441cc4205857e0b0c1028766858716341d442bf91121fe4130879884eb0dec24f8da084a714043b18740841f24141e788fc840b30443e4420192ea25e40bc8972837301f402a8020833315b41c9856882df0b040cc40c587f6160a061c0c30ae60314015813e82b3099c0b740fb81f61822087c253140502761ee83c9013a1fdc087890a82ab0b2416c413b8586121c0ac410f8276055415f85c108ca04ec08782bf179a221209dc13b02ab027408b8966827704ec0dc82050dc20554100820f04f6045c40a4155840a06e409d82bf06ca1b846128971085e0c7431e827b1796213458e847502aa258c23082f1140504ee09d811711a106e613a82bf11ea10bc43a82e10371081617f82050262027414c420586060bec17082bf040a0c4c5b8889686070c0c3d7813b184a1dd2181c2bf05ca0d0c18c86af0dc10c0627c84b704f90bfe04e88ef022e1dec5e182fb857e10c406f8d4282770bfc15f82fb02761b8416e80e31702112418b863d179611dc1e988e285ff038c16e89ec85f7038c16e89ed02761b8413ac09d11dd04ee17d813b057e211413a889482770afc17d884502750bee04e889104020afc13a40c7818e00820dcc209037108e62bd8de51581052625084c50306137a099c239027904060a481010a9604ca0ddc6c913cd06160dd8184813706ec24a407780ee026a008c0110135004e009809a85ef06ec66642f383760fb2145c1bb05150bc60dd83a485df193404d42eb883e026a16cc1bb16c90926124809a85a706ec25a42cd83762dba163c1bb19b10b0e0dd8d10856b0da404d429d8376230214bc1bb1b350a560dd8502852706ec26941e983d2026a0b0c1bb02c107ae0f5809a83cf079c04d41d983b2026a0eec1dd013507860f0809a83c7078c04d41e583ca026a0efc1df01350236046809a83af075c04d41d383a6026a114c1bb04510a16289809a8447088c04d427d8376146a13cc515013509de15a8ca884eb0b6c19041fd8852080a0e5c08b03f906be1df85db081a17ea07dc611035d017607d8a4b13ee072c513400f801e017203bc00f00ed09760078d5084b3003c6ac4257801e0d620a2c00f0289092e00784a28493003c1954239801e19b205fc00f017d08c60078aae845f003c6e240ef801e03ba0fec00f1739071e0078c1282d7003c59d4021801e00820a9c4ff1129047e67588d081e7003c36c40a39406070c511408b81161c4424e81fd0e1603cc36880a3023e1b8c12b811902a2054c16882e50baa1cf208fc0a301e61b4424e8c8104960b4412440a38252028a079c0a30252071c079872518c61ce2079c0f30dc6037c0e3816b16a6112c38c40f388da07f438580a3057e071c24e814f02a6047c2cf8707060e03cc13a84170a5107f605182bf038e08c436884311b960664371870703fa08bc39e423181ee096437182310472127412b4259893a0b5c11c82578492092e23685108493028c15f81c7176e1c9211cc1c7019203543928b910e7108de31f8c0484630b4416982d505b208c464086d6846307f437a422f9bae1ce210eca0314820924536421b8ade33e208fc15102a6047c39e41c7838e1caa0fec59b029e054c18680f304e907b62db8640838f0274051c49d029a12340a985811471024e0f684ec8117024c009849d093212342c0851b0116004c04d8151029a054c53a8a7b049604a40fe4093864a022e009809b02a2054c04982b30146022c0a8815305661bdc0a8814f0afd028e161870a81270c8c009809b093205440a6848d0a36071a045c01301360b0c0a88153052901d6045809a80df11ac04e898e802f164c03a400f8e76003c19687211aca36bc23685910daa10ec397821d16221c6c2258683082219dc3298be504722c7a007c06f01463064007801708d63604038848b0926086c2758735045e08c402f899d01261cea118c06f014611ac6c0871a845f028c60c86d4843701bc1d180a384621c4c37f806f065a0cc419780a30e4e1c84104821b076e0ecc648855f045e1c6a10dc72f0e420f4c104823701222a5a051c0a30a3e1cbc39d842f0e4e1cd43908d5707a2) (q (ReplayFast.packedGroup 6 0xbc663c82028027004c17843e9802620aa16cc01305b10f8e009864a87af004c32341ef802607ba1e8c01319590f2e0098a908793004c681429b80260a6a1e3c01310510f0600986f8877b004c3764229802608a2116c01304590ede0098906876b004c41243b3802623fa1d8c0130fc50ebe00989028753004c45343a7802624021d2c0130e1d0e86009890c873f004c484439d802621da1cdc0130fc90e6600989188727004c454438d802624421c5c01312290e26009890e86f7004c490436f8026245a1b6c01312490da6009890486cb004c413436380261e021acc0130f0d0d5e009878286a3004c3b6434f80261e221a5c0130ea90a1e00982868657004c494430f80260c3a189c01310f90c4600988788603004c3af42c780261fa2158c0130f810a8e00987ea8507004c3a242358026249a0fcc0131159073e009891c824b004c46c409b802606f40e78235062101260098282807f07e430d809b043a043c092803f0092026c163403f807e161c2bc8cc280930ac4180804883f3026c30d83fd03ab04bc0fc811502322d3a0e1c46d0545026e009846d08d6114c195809b032e142436385590ac60ed407e82c50626247c482839d121d065e195804d0257065c11d409b85ee0134009832b08da026c4e681d5136603f40958da70626070c12783f086570c8c011c02300510c8e08189c286430e0c101430594c6297c1ae8a5680db01b410142e3802621ea101c2e311be21fc182820306560c84160878b12720b5466d8c5111650c8619087ee84070c843f782e311be3204168832b056e058c1828c19126a14d449c893110fe080c459432186420c12079c07501e50b8e171893b060a0c8c49c4343811a03ca0b5c09102d50cc661e842c865f303c589432d85c22282195c2e312750c963078d00843710bc160821a85c70c14171832b06090b8e09f82e312710c1600988fc85c70c9449a8dd7060a0b8c43843058f360c1418d432b926e24e46e7887e864f0b8c58e8209181d0c9649a832312761a7c43f432386460c2c640878b18a222cc2e8887e8647045c3f74321822e24e218cc0c9025d0b2e04682ca8457004c1154305841221c217fc113198a0ebc26842fb85fe0bea0b9c26716be05ca0b5c1130289031e0b580c685ff093c12689ee85f72a640eb825113b90b4e00982ff07a60e2203cc7a10ff601e447642cf8026247a15dc013115d0a06009828084ff004c13f42b980263652159cc190f250a7610482e1181909ce1c5852482530c7c1288c54824f04a40144013802609cc093804c84e7004c01c8127053a0332001c00304e50536001814c8547000c182400f8006003a147c00305f5055e001815683db000c0f641638006058a121c00317090046001801083e3000c61341ef8006090a0f5c003051d06e600181b883cf000c5c941e380062ea20eec0031489075e00189f68127000c049412f800604ba0e7c003057106f600182ba836f000c15941ad80062ada0c2c003132d05860018af082bf000c4d8413b80062b0a051c003014504b60018a468253000c30941058006282a07ec003149d030e0018184813b30643d440738006292a02ec0031491008e001803902c2121c0db8022809b000c0e74049800610ca014c05d00070124094807303ce01cc0f18a03146e04ec5118073013a07ac0268029130e07e41f985bb1a92294c12d826703e2284453484ab1a3e182430c80031b2d0276094810e80e70b3c026c129139e01cc2c180c901fa0132039c0c90dc211b403984050c36043a039c6e102760b4c066404d809a1b82038cce50795013609d80cc8093004c09d80cd139a0122014c6890052004c024c325027600ae511804d140500a6014815f009201cc143826b025a1a24501813b144615cc015802f0252068c51b81bd0dc201c2039c6890052057c0248a030276288c13f8d4903461b84026c1bd146d0126344812903f10086017807d004100a60af8689025200a406181f8805300a4140810502161a2401781290276288c50181f904ce0994135804d1422294c210807303e60d4c1b7834d06da298c6c48a5f13560274024402982be1a24094813b02ee068c0ca81a704f6288c51b8a63139e280c0fc8a11005206f45cb8d4903de07ac3048289035a29a20afc1290d12043a0aac15f16122c1c2a08ad4827707740aa81d702760b3a0ebc129097a055416782a303f104ee18c813b03ad0c66151821c82bf2c2c56d853d0a962b7201ec03d02bd053624684990a2e0532189c2c5122d0c1603a822f05f503d65818aff0a962b3a038c5730b0603d4294843b00e10c0e0be858485ff182c48041878132061a0a8c43102dd019612e8256804b00940328b66829b05340a88092801f37946b2800f17b10bee0978a5102d50bde01c82f685f3071c2e542f1858a33ca16fc3d3017617ac3428c0283072a54538818313110b661f48828859b0b043be402180960082165c0750041049e09383250026040c4e680a2824f049c09489cd0c26004a093c103024d0b261338d9884ab32d44654127802603f44e683c1024e04b427c825481fb2734087402381fa008a0e1ca210386280207ec0fd059207240df89cd13e50b2650981c3139a27d2051c0a3149d061e293818684ef0be413b40ef81de108213bc4450cfe356c224844704ed0b0e16f831b0c6a) (ReplayFast.packedGroup 6 0x2842051ca5f0a76028c534854914c6069411640a383ca01361b38a5f009a00441ee86c7051629a2026c36701fa297c02683cf07b20fc2026c0a3009a00fc1798320814703344e680a2805b12ac1cb802c809b00342b0822903360132006c00d146d03560b383048073090c04e4023838a15b4008400d8646008c00482a701020a5400680db0057104c0084023801203bc011802b005213f4363827d09ca0352011c02301de076c25c803902ce04040df80d6820328641ae835f143a0a5c4bb40ef825a0d4c0e681bf14b6076c50d40d783ba0a5c00140d5896e0fdc0ee835d0391002606b800901de0f640808209077a0352080c80f0dd21aa4408800f09662fe43a940ef81de0824409880f0a3a1aa440840ef878e0ed428e86a906c9035e0048a5f00ba0b64104881307a6203a06ac3b50d520d94007834b09662fe202ec46b07d9013e27a81c0801b06f42e28a330a9a2992004c177001a002402e8247009d01ce65c809c80bb00341c881a10011013e100804f02f605fc4fa404f801a07dc503400d82ee00241238009099a05dc6c783f2801305dc004800d024601741198073009e3634080407382060034091800900ba08cc0eb800d0012017411980ef01a901760c0817913f9003606b805d001a01cc0ec81d701a901ce006800900e605dc01c835b0706062c0928a6081af05dc11d405d8012003406b8033020a01740908125848a28ea090c181048a2822006c00902ee056406b8033001a0416507818114c100360bb800900722d6c242800d020a035e06b818b02410416244848502e5035e506817f130500360048177001a0b2406b825100bb04140c0805c801b041c1434009945e00242058a0702fa27d4019840302ee0574509805b001a04941328ba51452090c0f988970f920b94189412582ee09fc2138c1905be0952006c13b013a00341468265145100260bb80ef001209b406a815d0246013c6c681030203052c06d400981de289409d8177182a05b4091800906b60fea077c17704ce063c60a812281b704042b5801081ab2aa40db809c817310c410c8b13065e1a0c34582d117ca17b462480b901b6050a04ec12501aa045c04e40d581de229406a8125013a072c2c787e100c6004410f82a107de04d20b5c08d00ea05ac54b413588d601bc23e80c9077210b42fc8be50bd618e405b844d06350276077812501aa228c0e5809d0fbe018c0378d5f0022032447588730856195a04ec12501de228c04e80d481df23d40778125022e1f82077cc51024a03bc47788f7027e004434d88f4825710c406f85af17c204d418d820716ed03be47a88f70d3e21d2075c59b01dd00d601a834081ab1df406a8c1911dd03563be80eb0116003c0d98583024a075406a810f11ea04ac13d857d146a086441041b380b611bc09281cb1146045c44c87cd07a6339c0b1809103662272075c46f0efa04940e588a501d60756045800f11d903ae47180d501d6075418f82f7021907562be88f481ab032417e404581aa11b402281d485fb2e4447a40138026000a0e5c1cb11de23b467488f483970c2c47781cb0efa038447a858f1486119447141cb83960bf40b1877d11ea174443a42fd8fc20bf44778ba3108a1dea185c25b00cd0bf612d81cb00cf022c0338280839723b44778507176d049e1f0834d06fd038e1118010813b038455d4011813a00444b2837b12de224c34f896c80230dec07180fd00220c2c0934151976a072a008c0e318a20044479837b01c632043d488cd013a05444b2401181c632043d4809d12ca004462880c9119a0f144a2409d813a038c089806f17320d9c064841907de0ee409e8091016906be1f78b98830716c40d740e386f6038c479880105fa224a071c18301c6309446640e39002038c5e3407980f20dba0ccc45b033107f617381fc87ef0fe402e435387ee04b20e0c54b0381026e2dc809a830b10940c242f385e6074a095c12b03c1063e0c7815886830d4c1a0438786a613ba101c38704050dfe1bf8202867b0cf410143e187c2080a1b9c37304050dd61ba820286d70dac101441389d2080a208c4e304050cee19d8202867f0cfc101437d89ce080a1bcc37904050dc61be820286c30dc410141898876080a05fc08b017d060e1bd8801030630645ee87a8830725944b6880112de09dc449415b86c2266a07fc18302b6062407f43e587ca080a202c2c10b81100e512813b07f7091451a426984d609a20e4c1c913f10fe64fe81c9145d0fde4fd81c914590d8657f836115ed0fc616283a687bf0b14001439f87be080a1c6cbe50b6a332407c425f927a0e641c68393073e097c18843e99406093c536438585020adc14342f78886080a0ebc1950959071651b8a5f0a9e298a0deca5b14ba150451641ad823206f20c2c4631909049e16088f280e704ec0c2818b00b9000e093812b0006040c026400380e6000c115812680e7075c03981c50359000e01f81270ac61584001415f870a080a093c13b030a049c05782f702bd081610f83e8838307042508204870706144bd824513090d0e1e58a6c83db12a41cb86870839077609681dd06ba0172001c3830006080a061cbbf162101ae03582028023044c0978455061607b4061801106850d361a6820280cf11b4033428f8b060582033c0d5087a019c14743ef887e080a1f6c47b0405)))) (q (q (ReplayFast.packedGroup 6 0x44031808305060d8c1808c030cfe02ac62b809906a1020e031801101061d1c3a08c030d1618fc04c81750e85020e04181170ec9020e031807307a6045c3c8407385c202541528c1e80c7002c1204035815226aa008c00b0f4e1e4c601867f0156130c3a7400b806a30640398063001600441e180e50152094c4da400b806a020c04b80731832018c07280110786017c4cd800b1369020e03187f300e600d41df8a5e806b01cc03180e50112020c3f8805d079e017c28e899b0fea00d46f8408381ca255404480e508de018404183b28113306403180e508de1d240c6878c80e701cc03180e50ff201cc237808900c203944aa408980e6022460c806301ca1e343f8808384c22202039c063029e1fcc0a78c1900c61d3c04180e900be02240a78135077211ac03180e108720e3431c86610b4a1a6428f80fb058201cc40340fb826a018c18b82d10efe1f2a070c083029e022409a80e900c605a43fe80990b062b0407d8160810703a402f8089029e04d4031815d0fa203a402f8089029e11ac07281ab01c217cc2fa81390cba188419983350b4a059c21c8b79042a03242bd8b210105059e03187c482bb20143e980e1193a04e42bd8333066a36cc3fe414f81d20d24044813508de025c0a7891b00c20a7c3328607197a2ef460c87ad01321dca0a7c2b3053e03a2044c0e91832018c072808907620ecc14f836281130394044846f00c6053a044c0e900c602245f685a5056102260748c1900c611bc33285ed01120f5c02f8d068113018c15140838112020c04c8d610285056e04c894882b30674140407180e20eea0abc0ef007105560a682c6829f0e6c03083a0829b0e9c03081ce81870d6415180c31135027629d88dc8113022404e41018a760402016c2890059014629d8050829714ec19b401185e200420a4c53b07d5004e1448012828b14ec59e404d8a760132093c1270021050e0d6809c828331ac04e4087810e027203cc28900f1026e04d809c827f14ec0a64135827e0042031c0630021049629d86c682470ad404e411b83e2027208cc53b0c45045614483aa810b0a2404240ff8a7614da07dc289166503ce4eb809c81b314ec29c40a78a761a82052c1e70139027e5fe809c8133309404e40838b6e027203bc52f0021019e08c809c80b30a241874055860e0272005c04b17a6002c0524053813202541cd404f85820db2020c053119e13240e3824b08b9008e04b82b0803301041b08b99000900565d2809c800b0014045800f050e0014020833b06d60d8401180150116012403b82690842165c2c0821c802b09ec0334005800a00641a2848d000a030400a804f00820dd41b083b90666098c112868b0bda0434064818506ca1edc60f8810800b008c2c1803b021e001406c4019868a123424480750076160c020837506c208c4086827b161e008c10e40158046010400a834509760cfc2468487003203cc02a821c803301040278019068a0cfc02c83e101220ee419981ff044602dc2f385eb0cb21a1411288351062050441c4059891a044c03a813280ab024c15481b880330fac1a28041067e12ec246848902260dac1b0802300aa016415684d1057a020c00c823f0439020e12c85c902890166011804106c20dac25d833f00aa1234089801f02650156246848904ba027c12c8055021e2c3c10e405584d609bc05f811a802b369c0f28041067a00541f08011096e013c1b983750046077c23688c500b201540a7811509f501560d4820515622b544c68a87153e2b7407d85ac802b008c020836106ea0dcc1f585630076369446280a9050a01f4236811302c6029c041801500aa233c0d485750492167413f405991ba11c42ab8092809f01041b98375004603fc020817706d60d8413880588083008c0208123009e049403a8dc704f212ec23680930d660664157821c824b048c02080231b8e121c13c81b882470104111804f1b8e12ec6f2828680830104028404f80760d02020c03b1abe0d02011c615008212fc0b381e903b20784091853b082615b46bc8023118a120c0928a2314d2298c0278a10824b2b6c56a8ab1131a2a7c0a484a109ea1a4c33c850e82470494091801103c207a40aa80f511ba04d207ac12101e904d60928123002207a40a1814b026a04846bc8b028297152c2a68aff136e35e4057899c8287049400881e102422b3c6bc88b1131904d64dc80af133d04966af8226824712fc020816706e60002090c3d507ba2502044c08902320aac0f8410587c20042081c157013904061c38a6281df0c2404e40e987ca0042051c0a3064103961d18010806300c45e940db8a7608b206bc47d14be0f6c1f740d5868e057a060c0e901ca0b2a059c53b0455028e1ed815a809b00440af83db00a2056a016c2cd06b1008e0aa85690021003614982a68013160c0874005821e030410e400194be001451b800d001202cc4c3802f005a298c0e280230022077c0f482eb1446280c06a8001032a2842016ca370166069c4c34005809a0794534804d014603f452f81e103a6280c51184f5000a261c0f6824f14ae29b41fe802c800b01340f08a0300ea028c008822301fa00144d582110d7a23a40a8802d849a273a002ca69009a074c51184f503c2280c25580a30022297c06b8a6b0ace2db41bb861d14ae1764002802c81af15740c98a630606) (ReplayFast.packedGroup 6 0x30c189401d8006002400882a301be0db4002832b01fa1634521401b83122de2005c00518061a0c33b800b0af60024001836d18fa0aea008c009000a00f400d8003000a10c4005857b00122c4c3418677003a0ebc68785510ed20edc2258011075100760018005003611b4089800b0af6119400e83190e650016004800480230624008401b8b06002e004800b059e002400d800314da017c03180fd00060944260402180120da200dc009007a008c00d8c510012008415d402394be041401a800900a6008c1ce40218006096c07b8048803b00241b6401b8002041400d800900060c4c0c38388803700241954017825a021422840098012000c07b82868013000c0458017001211b400580750036019c091808d0192034411780010772006400e802100b601ac07c84f717ca08243418d2301c21f1a010c00908da005c045801b024603240718075045e0004033808d01a2006400e88c50772000c04880a9016a041200ec00b02660194010805707ce0624039401b858203f200bc213058a0f7c0d1813a8013005c001801d0862006c23a868b0c7e00244b1802f11190026004801712e200741938894802f002400b88d100060074218801b08ea19fc32e8009128e0f4c015802d12aa01dc1ff402d89a20244396851f07fd00ae00e8009000610c400d84750cfe02ac40180df172a026200ec0090016259a00bc003001203dc00589670b4e006c23a868b0c7e05d444a4009805a000c21b801b08ea1a2c31f8009002e230c0ba888c80130024045801d00060f7c016801b18c600ac49e805507a62234104816a805b000c005802c80570b04001801b18c62a2416a888c80130024001843701ee002c110801b08ea19fc340868b01562cdc31f85830322372408787fb00f207640ab812a80130324001843700160024110801b098211d411e805f0cfe1fcc32e83d3080e297c20781050ff209d444540098012000c21b80bf05a20154186802b003611d44f4868b046e225a015c00b12d622441048c6080130324001800b007e02fc168802d000600fc00e84370036130423a835500be19fc340868b001222dc461865d166e18fc015840707ea0c6c2078333015e174c1908105117900fe001800b0442006c1aa823d0fa10076001800b003a00b65ed8940803b016c00184370036130423a86830d1619dc5f2863f16ee154400b82510cea0c7200bcc6300050026001881d116e0f4c05c40038016000c0048017005a108c01f816305ee006c1ec84730d0619dc0238a5f07ce007407e860d139d011e0048003007e058c01682f7008e0e2c1d783cb063d011e004802d007e0bdc1ec800302c6006c6738091152e082444a403f8f56005c0238008805b005c004802d007e011e1ac869f0ecd00fe3d5802d802e002400181631902006c2c182d101fa00fc079802d14da14d408f82c30412054a016c0030012005c0b1801b19020b4407e803f01e6160c140802d05f606742f1402d8006002400b81630036320416880fd007e03cc6738091003a00b201fc04f058207d401ec3d306d100be1048c36805b005c2de800900160b4c12f8d25057227ac1c4401d81ce04740a84017803a005c1ac401d802e0cac001816300120adc1b482bb07960db41e9858f0039005e0048017005a2524601868b0c7e000c64082d1180a225a016c0090006058c15b81410a6a160c160816f023e058200bc01700121e4c3b38c030d1618fc0168630802f005c04c87ae802f00243c987670eea300c10482db181d004618682ff017e16cc2df400980161e9c001800902120bdc08580051902058c005858307be004414081ef04ca078440981ba802309ec00589670016256c4a086dd119500260018c810012339c03e81630116178c01780e70096031c13285830502067408740098012339c069808b019e0974064800519020b440b180e7001624fc4ac894f111e00444648c5101e6060c4b44011801624fc233801712d2027c0238338801300140b1800b001209ec4ad8ce701a6022c067825d01920244005857d002222d4441858f0b5607f42ad86ab0282111c5d68bab128500462be8429001635b4265840d0b1e199c33d88ba801303240028c8105a2058c0058281070a204c07982c118c20c544a1895d0c6e119c2148b40800b002c16740038022020c0448003000a0b0411c87f310060f4c00e858d0b1e201c04c87d0800b000c11c800f051d000e041800f00361014041800f00060bdc1ec80fd053a223409488848007020c00780050b06000c087808b024603040ec8103014a04341328158800b160c00283e901f9001606780c9000a06d401e80fd003614d400484750cfe1a2c32e863f09ba00fc04b888b00e2035201fc009111a04a45c8812712a9002649e8b91128d000e1628003020e000c6f0810e800b00fc005800500120ccc06481850ef224f2004c2270011038600586c0801f022c007408980160a62041c00b02aa020c1718083054602241d78c030cfe02ac62b81f881130a8c04183af180619fc0558cb301320ebc0fd823481070a8c04185830685020e217800f03c60f041d28c8900cd01ce015815e80c711941b4401180160044031835705060d3c1b181fb0601018e0058241002201cc1e9806280e7004403987510e821a7c3a6407380e61d9a031c7950e8e1d8413b87908023)) (q (ReplayFast.packedGroup 6 0x19ac03a86d10bd6002200dc0450001003e000800b18320102003c001008a0004005801f00be001c00788070036200a003c003012a001a007c0011006015c00e87d1001e0262003c007015900060d78000803f30640e8400180020082002c20f0009003e08a800e803b0214007401b8106003a00cc0610009005e078800480270cd40024011807e003a006c02f0009002e0168004800f0b8400740038016003a000c00f000200fc51b400181660004001800d073e0d340f081d3001e001400c803f077202940bb803b002203f414c82ef14ae298c5018a2308ca300c6a580350652009c1ca81470b5a19fc345804300f618240128619000e06c406e80cb02220a4405e4011800a003c01f802305be02ec3d3889101121792001c071032e0034000839f002e003c00280010026006400d803f073e000c16f801c800700041cf8071001a0d3402d80310832000c20a809d14d500360148011069a00ac03a801f016a0032015c00f00020dc401583df011900ae00880bf00020ee41a6839f09aa0de4015809104ad00ae0078005007e02dc6a585eb0bda224431d86a700aa05c403b896b11960234075401d92b61e9c6e889668023003c000837107be003c002800109aa00fc1cf834d077200ac0e9803308220df414c84650096352c16f86850d460044023851f08b2116c1c7801d0dc61f2417c8055100d007604a86fd1b46007417c8a5300b2026a019c0a5005700ac0008371118900ae0078005000200fc1cf80911a960a62011c00f000a00fc16f87fe803b003c16882e505ae00e444b4017814a00f4028803a802b01bc00280c9017200ca007c36d003a005c2178015001e0cac04c82bb01820c4a00ec00506da018400b4015800a0db400b8aef000a005400b81310046053200ac017009a003c60c814d003a0d3417b832b002a1c5415d401d86da007400b8c19029a036c00a827b0575005e1b6804f05460134007832b002e00ac0a0804880570014026800f0656005c15d802b059e119417686830cee19fc313831305ce1da46b883c906b1005e002802b01320ffc18684d10a620eb400b404f800a0134007846f1832014c1f18235069e01bc0648033003a017c0278d5f0731014e1518c19009a01bc62880c90066357c1b68359000a017c03183930b1e029a026c04d08d6120406c81ae809b0b3c0028389180619fc32e80d5062500860108004807b0144043403b85ee01b40184015800a0ba468c8c02801f00ec007836f002a30641674015800a00ac00a8d250cfe2eb40298312802b0054026803b007a0db407982cf062609dc151404d98320d6201ec03b059e00142328313057607ec2c982f5054601a40b1842506dd00ee00a83588063080c00c815e802b00545cc804d0226106409e80050b7a00542358481009a01f401d807900de03dc5cc8d5f07de036402f80a1006226844cc803d066a0c4200ac36d086e0b3c00a82bb015e0c4a00ac04d002a025c189404d86da01340aa82a301520c4a026c00505360a8a022c005005a01060288a5e80670e7c02e40218056030a002c00506d1006e6698db300a20622009c013095e006c0d285cf004100a60d280a48037160c00984af0b9e033c0c4846d0042067c52880730126020404781a716d202fc46280410385004e022801307fa031404580730b06006c01480e107a2028a014c0d700a20d340268033034601ac01481c28037004c2c180d1006e04da009c0730b0611b400d84bd0052004c033812e8037160c039807f008a006c07081a3014612ec5ac8cf701be02aa00dc0510032006a055c0e103a607ac0a1407f88d6160c2048439080215c403f803b08f9011614380450b05004e11481a3002500ee00c803b011d0226055832c810f0d3406b4009816e02440994005810e002401f800501121e4c19782db110902260438009016224f40b180890fe502c60438425018e2524043800902de02240a087f2810f250407187f318320394004806f010e1e4c4a380c9066202c2072c949018f0024063888481c7002416e803f18321e4c19289468187035c52f4009801222dc3c98c191282251c0618c19128e250407980990fe6252413b888480070e0400140e181ea000a04ec09d0005037e090800281b70404001405180a2000a06cc14b0005035e0a4800281ab09cc00140d381ae000a059c0b30005028e0518002819f0514001404d809a000a063c6730005030e10d80028183185c00140bf827e000a05cc2bf000502d609280028163083400140af81da000a054c5c3000501a60348002814f141400140a581b6000a04fc1190005025e2e680028113059400140858cbe000a041cdcf000501e607f800280ef085c001407381b2000a038c0a70005018e334800280af30c400140559a6e000a029c6c50005013e6be80028097351c00140478162000a01fc21f000500f62918002806b142c001402f8a1a000a016c3cd000500ae1ea800280432d74001401d89ae000a008c5530005002e10580028013251c0018009043e0014005806f0226032405f82d10b1618e431d8be50bd631c469680b68017000c004846b0002087c00587f30d7e195467e8949073e019c077811a80171f3c130886a801322dc0018947128215dc4428dcf05aa056a002c3b90001000e010800b000a000c07b801108ca002400e80990047) (q (ReplayFast.packedGroup 2 0x40058767000a1f2403780c909ed001600d800308de006444a4003800e006c037803708d6044c00080d301b2000c21c80d1013e022c0328081019a01d2001c005000e000400d806f0192003c001800b09ee1e82002c0070002006c23580d301b201bc01b80c9001e044c001800b002a004c00b800d000a) (ReplayFast.packedGroup 0 0x4400d8c190006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19744 : (runProg 6 (evenMask 217) (s19744,get4 s19744 0) p19744).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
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
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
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
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h28 h62 h64 h70 h78 h80 h87 h90 h102 h124 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u41 := (R (R (R (R Z6289 u16 16) u64 64) u80 80) u128 128)
  have u105 := (R (R (R (R Z6290 u16 16) u64 64) u80 80) u128 128)
  have u47 := (R (R (R (R Z6291 u16 16) u64 64) u80 80) u128 128)
  have u111 := (R (R (R (R Z6292 u16 16) u64 64) u80 80) u128 128)
  have u92 := (R (R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80) u128 128)
  have good : Claims4 f s19744 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5308 u62 62) u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1203,(R (R Z7305 u16 16) u80 80),Z1203,Z1203⟩,(R Z2203 u105 105),Z3463⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z5559 u87 87) u102 102),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R (R u92 (R Z1461 u90 90) 92) u124 124),Z7425,(R (R u92 (R Z1461 u90 90) 92) u124 124),(R (R u92 (R Z1461 u90 90) 92) u124 124)⟩,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3759⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z5763 u102 102),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1604,Z7837,Z1604,Z1604⟩,(R u113 Z2719 113),(R Z4420 u87 87)⟩,⟨⟨Z996,(R (R Z6773 u16 16) u80 80),Z996,Z996⟩,Z1885,(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z5013 u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5371 u62 62) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1238,(R (R Z7330 u16 16) u80 80),Z1238,Z1238⟩,(R (R u107 (R Z2241 u105 105) 107) u111 111),Z3564⟩,⟨⟨Z344,Z5659,Z344,Z344⟩,⟨Z1496,(R (R Z7538 u64 64) u128 128),Z1496,Z1496⟩,(R u49 Z2523 49),Z3824⟩,⟨⟨(R u109 Z663 109),(R (R Z5784 u62 62) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,Z1653,Z2795,(R (R (R Z4644 u62 62) u102 102) u126 126)⟩,⟨⟨Z1031,(R (R Z6882 u64 64) u128 128),Z1031,Z1031⟩,(R Z2017 u47 47),(R Z3073 u64 64),(R (R Z5045 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5410 u62 62) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u26 Z1312 26),(R (R (R (R Z7352 u16 16) u64 64) u80 80) u128 128),(R u26 Z1312 26),(R u26 Z1312 26)⟩,(R u107 Z2275 107),Z3620⟩,⟨⟨(R u65 Z440 65),Z5694,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1520 26),Z7656,(R u26 Z1520 26),(R u26 Z1520 26)⟩,Z2574,Z3881⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R (R Z5830 u62 62) u102 102) u126 126),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,(R Z1779 u102 102),Z2844,(R Z4923 u87 87)⟩,⟨⟨Z1099,(R (R Z7175 u16 16) u80 80),Z1099,Z1099⟩,Z2054,(R (R Z3234 u47 47) u64 64),(R Z5225 u87 87)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z5501 u62 62) u126 126),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R Z1383 u28 28),(R (R Z7390 u16 16) u80 80),(R Z1383 u28 28),(R Z1383 u28 28)⟩,Z2329,Z3683⟩,⟨⟨(R u43 Z522 43),(R Z5725 u102 102),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1580,Z7703,Z1580,Z1580⟩,Z2652,Z4240⟩,⟨⟨(R Z934 u90 90),(R (R (R Z5860 u62 62) u124 124) u126 126),(R Z934 u90 90),(R Z934 u90 90)⟩,Z1853,Z2879,(R (R Z4971 u87 87) u102 102)⟩,⟨⟨(R u70 Z1133 70),Z7215,(R u70 Z1133 70),(R u70 Z1133 70)⟩,Z2081,Z3357,(R (R Z5266 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5325 u62 62) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u8 Z1209 8),(R (R Z7309 u16 16) u80 80),(R u8 Z1209 8),(R u8 Z1209 8)⟩,(R u43 Z2213 43),Z3488⟩,⟨⟨(R u65 Z239 65),(R (R (R Z5570 u62 62) u87 87) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1466,Z7435,Z1466,Z1466⟩,(R u113 Z2508 113),Z3763⟩,⟨⟨(R u92 Z607 92),Z5768,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1611,(R (R Z7847 u64 64) u128 128),Z1611,Z1611⟩,Z2734,(R (R Z4508 u62 62) u126 126)⟩,⟨⟨Z1005,(R (R Z6792 u64 64) u128 128),Z1005,Z1005⟩,Z1889,Z2999,Z5020⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5377,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1248 u72 72) u87 87),(R (R Z7335 u16 16) u80 80),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,(R u43 Z2245 43),Z3574⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z5666,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1503,Z7567,Z1503,Z1503⟩,(R u49 Z2528 49),Z3854⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (R Z5788 u62 62) u126 126),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,(R u49 (R u1 Z1688 1) 49),Z2810,(R (R Z4701 u62 62) u126 126)⟩,⟨⟨Z1038,(R (R Z7066 u16 16) u80 80),Z1038,Z1038⟩,(R Z2022 u47 47),(R (R Z3077 u28 28) u64 64),(R (R Z5052 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5415 u62 62) u124 124) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u26 Z1316 26),(R (R Z7365 u16 16) u80 80),(R u26 Z1316 26),(R u26 Z1316 26)⟩,(R u45 Z2301 45),Z3639⟩,⟨⟨Z459,(R Z5699 u124 124),Z459,Z459⟩,⟨(R u78 Z1548 78),Z7673,(R u78 Z1548 78),(R u78 Z1548 78)⟩,(R u113 Z2603 113),Z3886⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5837 u62 62) u102 102) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u43 Z1789 43),Z2852,Z4930⟩,⟨⟨Z1106,(R (R Z7183 u16 16) u80 80),Z1106,Z1106⟩,(R u8 Z2059 8),Z3255,(R (R (R Z5233 u62 62) u87 87) u126 126)⟩⟩,⟨⟨⟨Z176,(R Z5521 u87 87),Z176,Z176⟩,⟨(R u92 Z1389 92),(R (R (R (R Z7394 u16 16) u64 64) u80 80) u128 128),(R u92 Z1389 92),(R u92 Z1389 92)⟩,(R u109 Z2356 109),Z3708⟩,⟨⟨(R u107 Z547 107),Z5739,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1584,Z7776,Z1584,Z1584⟩,Z2673,(R Z4258 u87 87)⟩,⟨⟨Z960,(R Z5867 u124 124),Z960,Z960⟩,Z1863,(R Z2888 u128 128),(R Z4978 u87 87)⟩,⟨⟨(R u70 Z1140 70),Z7239,(R u70 Z1140 70),(R u70 Z1140 70)⟩,(R (R Z2098 u72 72) u102 102),Z3394,Z5272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5334 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u8 Z1213 8),(R (R (R (R Z7319 u16 16) u64 64) u80 80) u128 128),(R u8 Z1213 8),(R u8 Z1213 8)⟩,(R u43 Z2224 43),Z3498⟩,⟨⟨Z300,(R (R (R Z5579 u62 62) u87 87) u126 126),Z300,Z300⟩,⟨Z1472,Z7457,Z1472,Z1472⟩,(R u113 Z2512 113),Z3793⟩,⟨⟨(R u45 Z637 45),Z5774,(R u45 Z637 45),(R u45 Z637 45)⟩,(R Z1623 u87 87),Z2757,(R (R Z4582 u62 62) u126 126)⟩,⟨⟨(R u92 Z1020 92),Z6849,(R u92 Z1020 92),(R u92 Z1020 92)⟩,(R u109 Z1931 109),(R u43 Z3015 43),(R (R Z5033 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5392 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u26 Z1255 26),(R (R Z7339 u16 16) u80 80),(R u26 Z1255 26),(R u26 Z1255 26)⟩,(R u43 Z2249 43),Z3591⟩,⟨⟨(R u8 Z360 8),Z5674,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1510,(R (R Z7577 u64 64) u128 128),Z1510,Z1510⟩,(R u113 Z2551 113),Z3861⟩,⟨⟨Z724,(R (R Z5805 u62 62) u126 126),Z724,Z724⟩,(R u113 (R u65 Z1723 65) 113),Z2827,Z4708⟩,⟨⟨Z1067,(R (R Z7144 u64 64) u128 128),Z1067,Z1067⟩,(R Z2043 u111 111),(R u45 Z3121 45),(R Z5194 u87 87)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5429 u62 62) u87 87) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1326 26),(R (R Z7375 u16 16) u80 80),(R u26 Z1326 26),(R u26 Z1326 26)⟩,(R (R u45 (R Z2312 u41 41) 45) u47 47),Z3653⟩,⟨⟨(R u78 Z492 78),(R (R (R Z5705 u62 62) u124 124) u126 126),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1572,Z7678,Z1572,Z1572⟩,(R u113 Z2616 113),(R (R Z4114 u62 62) u126 126)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5845 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u107 Z1819 107),(R Z2864 u64 64),Z4936⟩,⟨⟨Z1122,Z7189,Z1122,Z1122⟩,Z2063,(R (R Z3262 u111 111) u128 128),(R (R Z5256 u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z5533 u87 87),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u92 Z1394 92),(R (R Z7410 u64 64) u128 128),(R u92 Z1394 92),(R u92 Z1394 92)⟩,(R (R Z2456 u47 47) u64 64),Z3716⟩,⟨⟨(R u107 Z556 107),Z5746,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1588,(R (R Z7796 u64 64) u128 128),Z1588,Z1588⟩,(R Z2680 u124 124),(R (R Z4308 u62 62) u126 126)⟩,⟨⟨(R Z985 u87 87),(R (R (R Z5872 u62 62) u124 124) u126 126),(R Z985 u87 87),(R Z985 u87 87)⟩,Z1874,(R u113 Z2924 113),Z4998⟩,⟨⟨Z1150,(R (R Z7293 u16 16) u80 80),Z1150,Z1150⟩,Z2175,Z3410,(R Z5285 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5339 u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u8 Z1218 8),(R (R Z7325 u16 16) u80 80),(R u8 Z1218 8),(R u8 Z1218 8)⟩,(R u107 Z2230 107),Z3517⟩,⟨⟨(R u8 Z310 8),(R Z5655 u102 102),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1487,(R (R Z7488 u64 64) u128 128),Z1487,Z1487⟩,(R u113 Z2517 113),Z3810⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z5778,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,(R (R Z1649 u16 16) u64 64),(R (R Z2784 u102 102) u126 126),(R (R Z4614 u62 62) u126 126)⟩,⟨⟨Z1027,(R (R Z6868 u64 64) u128 128),Z1027,Z1027⟩,(R Z1965 u6 6),(R u107 Z3042 107),(R (R Z5040 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z5403,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1302 u90 90),(R (R Z7344 u16 16) u80 80),(R Z1302 u90 90),(R Z1302 u90 90)⟩,(R u107 Z2269 107),Z3616⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z5686 u102 102),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1516,(R (R Z7622 u64 64) u128 128),Z1516,Z1516⟩,(R u113 Z2555 113),Z3866⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R (R (R Z5814 u62 62) u124 124) u126 126),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,Z1755,(R Z2838 u87 87),(R (R (R Z4722 u62 62) u124 124) u126 126)⟩,⟨⟨(R Z1094 u87 87),(R (R Z7169 u64 64) u128 128),(R Z1094 u87 87),(R Z1094 u87 87)⟩,Z2049,(R u109 Z3150 109),Z5203⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5479 u62 62) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u26 Z1333 26) u28 28),(R (R Z7383 u16 16) u80 80),(R (R u26 Z1333 26) u28 28),(R (R u26 Z1333 26) u28 28)⟩,(R u109 Z2325 109),Z3672⟩,⟨⟨(R Z509 u90 90),(R (R Z5715 u62 62) u126 126),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1576,Z7683,Z1576,Z1576⟩,Z2646,(R Z4200 u87 87)⟩,⟨⟨(R Z930 u90 90),(R Z5854 u124 124),(R Z930 u90 90),(R Z930 u90 90)⟩,Z1843,Z2870,Z4951⟩,⟨⟨(R u70 Z1127 70),Z7198,(R u70 Z1127 70),(R u70 Z1127 70)⟩,(R u8 Z2067 8),Z3328,Z5261⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z5545 u87 87),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u92 Z1445 92),Z7419,(R u92 Z1445 92),(R u92 Z1445 92)⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3724⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z5755,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1592,(R (R Z7826 u64 64) u128 128),Z1592,Z1592⟩,(R u113 Z2712 113),(R Z4382 u87 87)⟩,⟨⟨Z990,(R (R Z6767 u16 16) u80 80),Z990,Z990⟩,Z1880,(R u113 Z2937 113),Z5006⟩,⟨⟨Z1164,(R (R Z7300 u16 16) u80 80),Z1164,Z1164⟩,(R Z2179 u41 41),Z3436,(R (R Z5296 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5310 u62 62) u124 124) u126 126),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u8 Z1204 8),(R (R (R (R Z7306 u16 16) u64 64) u80 80) u128 128),(R u8 Z1204 8),(R u8 Z1204 8)⟩,(R Z2204 u105 105),Z3464⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z5561 u87 87) u102 102),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R (R u92 (R Z1462 u90 90) 92) u124 124),Z7430,(R (R u92 (R Z1462 u90 90) 92) u124 124),(R (R u92 (R Z1462 u90 90) 92) u124 124)⟩,(R u49 Z2505 49),Z3760⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z5765 u102 102) u124 124),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1605,(R (R Z7839 u64 64) u128 128),Z1605,Z1605⟩,(R u113 Z2720 113),Z4492⟩,⟨⟨Z999,(R (R Z6774 u16 16) u80 80),Z999,Z999⟩,Z1886,(R (R (R Z2995 u90 90) u124 124) u126 126),Z5016⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5372,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1240,(R (R (R (R Z7331 u16 16) u64 64) u80 80) u128 128),Z1240,Z1240⟩,Z2242,Z3569⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z5660 u124 124),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1497,(R (R Z7545 u64 64) u128 128),Z1497,Z1497⟩,(R u49 Z2525 49),Z3829⟩,⟨⟨(R u109 Z664 109),Z5785,(R u109 Z664 109),(R u109 Z664 109)⟩,(R u92 Z1656 92),Z2796,(R (R Z4668 u62 62) u126 126)⟩,⟨⟨(R u92 Z1032 92),(R (R Z7053 u16 16) u80 80),(R u92 Z1032 92),(R u92 Z1032 92)⟩,(R Z2018 u47 47),(R (R Z3074 u28 28) u64 64),Z5047⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5411,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u26 Z1313 26),(R (R Z7362 u16 16) u80 80),(R u26 Z1313 26),(R u26 Z1313 26)⟩,(R u107 Z2277 107),Z3632⟩,⟨⟨(R u65 Z446 65),(R (R Z5696 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1524 26),(R (R Z7659 u64 64) u128 128),(R u26 Z1524 26),(R u26 Z1524 26)⟩,(R u49 Z2576 49),Z3883⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z5831 u102 102),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,(R Z1780 u102 102),Z2846,Z4925⟩,⟨⟨Z1100,(R (R Z7176 u16 16) u80 80),Z1100,Z1100⟩,(R u8 Z2056 8),(R (R Z3235 u47 47) u64 64),(R (R Z5227 u87 87) u102 102)⟩⟩,⟨⟨⟨Z161,(R (R Z5504 u62 62) u126 126),Z161,Z161⟩,⟨(R Z1385 u28 28),(R (R (R (R Z7391 u16 16) u64 64) u80 80) u128 128),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u45 Z2330 45),Z3684⟩,⟨⟨(R u43 Z531 43),(R (R (R Z5730 u62 62) u102 102) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1581,(R (R Z7704 u64 64) u128 128),Z1581,Z1581⟩,Z2664,(R (R Z4246 u62 62) u126 126)⟩,⟨⟨Z941,(R (R Z5862 u62 62) u126 126),Z941,Z941⟩,Z1856,Z2882,(R Z4972 u87 87)⟩,⟨⟨(R u70 Z1135 70),Z7223,(R u70 Z1135 70),(R u70 Z1135 70)⟩,Z2083,Z3359,(R Z5269 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5328 u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1210,(R (R Z7311 u16 16) u80 80),Z1210,Z1210⟩,(R u43 Z2214 43),Z3489⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R Z5572 u87 87),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1467,Z7440,Z1467,Z1467⟩,(R u113 Z2509 113),Z3764⟩,⟨⟨(R u92 Z611 92),Z5769,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1614,(R (R Z7850 u64 64) u128 128),Z1614,Z1614⟩,Z2746,(R (R Z4546 u62 62) u126 126)⟩,⟨⟨Z1008,(R (R Z6805 u64 64) u128 128),Z1008,Z1008⟩,(R u45 Z1892 45),(R u43 Z3002 43),(R (R Z5027 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5380 u62 62) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1251 u72 72) u87 87),(R (R Z7336 u16 16) u80 80),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,(R u43 Z2246 43),Z3575⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z5668,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1506,Z7569,Z1506,Z1506⟩,(R u49 Z2529 49),Z3858⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R (R Z5794 u62 62) u102 102) u126 126),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,(R u49 (R u1 Z1694 1) 49),Z2815,(R (R Z4702 u62 62) u126 126)⟩,⟨⟨Z1045,(R (R (R (R Z7067 u16 16) u64 64) u80 80) u128 128),Z1045,Z1045⟩,Z2025,(R (R Z3078 u28 28) u64 64),(R (R (R Z5054 u62 62) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5416 u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u26 Z1317 26),(R (R Z7366 u16 16) u80 80),(R u26 Z1317 26),(R u26 Z1317 26)⟩,(R u45 Z2309 45),Z3641⟩,⟨⟨Z463,(R (R Z5700 u62 62) u126 126),Z463,Z463⟩,⟨(R u78 Z1553 78),Z7674,(R u78 Z1553 78),(R u78 Z1553 78)⟩,(R u113 Z2604 113),Z4088⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5840 u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1807,Z2853,Z4932⟩,⟨⟨Z1108,(R (R Z7184 u16 16) u80 80),Z1108,Z1108⟩,Z2060,(R (R Z3258 u111 111) u128 128),(R Z5234 u87 87)⟩⟩,⟨⟨⟨Z177,(R (R Z5524 u87 87) u102 102),Z177,Z177⟩,⟨(R u92 Z1390 92),(R (R (R (R Z7396 u16 16) u64 64) u80 80) u128 128),(R u92 Z1390 92),(R u92 Z1390 92)⟩,(R u109 (R u78 Z2359 78) 109),Z3712⟩,⟨⟨(R u107 Z548 107),(R Z5740 u124 124),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1585,Z7777,Z1585,Z1585⟩,(R Z2675 u124 124),Z4268⟩,⟨⟨Z970,(R (R Z5868 u62 62) u126 126),Z970,Z970⟩,Z1864,Z2889,Z4991⟩,⟨⟨(R u70 Z1141 70),Z7246,(R u70 Z1141 70),(R u70 Z1141 70)⟩,(R (R Z2099 u72 72) u102 102),Z3395,(R (R Z5275 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5335 u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u8 Z1215 8),(R (R Z7320 u16 16) u80 80),(R u8 Z1215 8),(R u8 Z1215 8)⟩,(R (R u43 (R Z2225 u41 41) 43) u47 47),Z3500⟩,⟨⟨(R u8 Z305 8),(R (R (R Z5582 u62 62) u87 87) u126 126),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1473,Z7459,Z1473,Z1473⟩,(R u113 Z2513 113),Z3794⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5775,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,Z1625,Z2764,(R (R Z4584 u62 62) u126 126)⟩,⟨⟨Z1021,Z6850,Z1021,Z1021⟩,(R Z1939 u102 102),(R u43 Z3018 43),(R (R (R Z5034 u62 62) u102 102) u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5395 u62 62) u102 102) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1270,(R (R Z7340 u16 16) u80 80),Z1270,Z1270⟩,(R u43 Z2250 43),Z3613⟩,⟨⟨(R u8 Z372 8),(R (R Z5678 u62 62) u126 126),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1513,Z7584,Z1513,Z1513⟩,(R u113 Z2552 113),Z3862⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z5806,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,Z1731,Z2830,(R (R Z4714 u62 62) u126 126)⟩,⟨⟨Z1076,(R (R Z7151 u64 64) u128 128),Z1076,Z1076⟩,(R Z2044 u111 111),(R u109 Z3143 109),Z5196⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5452 u62 62) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u26 Z1327 26),(R (R (R (R Z7376 u16 16) u64 64) u80 80) u128 128),(R u26 Z1327 26),(R u26 Z1327 26)⟩,(R u109 Z2315 109),Z3654⟩,⟨⟨(R u78 Z496 78),(R (R Z5707 u62 62) u126 126),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1573,Z7679,Z1573,Z1573⟩,(R u113 Z2617 113),(R (R Z4115 u62 62) u126 126)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5848 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1837,(R Z2865 u64 64),(R Z4938 u87 87)⟩,⟨⟨(R u70 Z1124 70),Z7190,(R u70 Z1124 70),(R u70 Z1124 70)⟩,(R u8 Z2064 8),(R Z3263 u111 111),Z5257⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z5539 u87 87) u124 124),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u92 Z1395 92),Z7411,(R u92 Z1395 92),(R u92 Z1395 92)⟩,(R (R Z2457 u16 16) u47 47),Z3719⟩,⟨⟨(R u107 Z557 107),(R (R Z5748 u62 62) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1589,(R (R Z7807 u64 64) u128 128),Z1589,Z1589⟩,(R u49 Z2682 49),(R (R Z4362 u62 62) u126 126)⟩,⟨⟨Z986,(R (R Z6764 u16 16) u80 80),Z986,Z986⟩,Z1875,(R u113 Z2928 113),(R Z4999 u124 124)⟩,⟨⟨Z1159,(R (R Z7294 u16 16) u80 80),Z1159,Z1159⟩,(R Z2176 u41 41),Z3432,(R (R (R Z5290 u62 62) u102 102) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5352,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1219,(R (R Z7326 u16 16) u80 80),Z1219,Z1219⟩,(R u107 Z2238 107),Z3521⟩,⟨⟨Z314,Z5656,Z314,Z314⟩,⟨Z1488,Z7501,Z1488,Z1488⟩,(R u113 Z2518 113),Z3811⟩,⟨⟨(R u109 Z657 109),Z5779,(R u109 Z657 109),(R u109 Z657 109)⟩,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z2785 u102 102) u126 126),(R (R Z4616 u62 62) u126 126)⟩,⟨⟨Z1028,(R (R Z6873 u64 64) u128 128),Z1028,Z1028⟩,(R Z1966 u6 6),(R u107 Z3044 107),Z5042⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z5406 u62 62) u126 126),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1304 u90 90),(R (R Z7348 u16 16) u80 80),(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u107 Z2270 107),Z3617⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),Z5688,(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,⟨Z1517,Z7628,Z1517,Z1517⟩,(R u113 Z2556 113),Z3868⟩,⟨⟨(R Z750 u47 47),(R (R Z5816 u62 62) u126 126),(R Z750 u47 47),(R Z750 u47 47)⟩,Z1771,Z2840,(R (R (R Z4724 u62 62) u124 124) u126 126)⟩,⟨⟨Z1095,(R (R Z7172 u64 64) u128 128),Z1095,Z1095⟩,Z2050,(R Z3153 u126 126),(R (R Z5206 u62 62) u126 126)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5486 u62 62) u102 102) u126 126),Z141,Z141⟩,⟨Z1360,(R (R Z7384 u16 16) u80 80),Z1360,Z1360⟩,(R u109 Z2326 109),Z3675⟩,⟨⟨Z512,(R Z5717 u102 102),Z512,Z512⟩,⟨Z1577,(R (R Z7684 u64 64) u128 128),Z1577,Z1577⟩,Z2647,Z4206⟩,⟨⟨(R Z931 u90 90),(R (R Z5855 u62 62) u126 126),(R Z931 u90 90),(R Z931 u90 90)⟩,Z1847,Z2872,(R (R Z4964 u62 62) u126 126)⟩,⟨⟨Z1128,Z7200,Z1128,Z1128⟩,(R u8 Z2068 8),Z3335,Z5262⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5548 u87 87) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u92 Z1447 92),Z7421,(R u92 Z1447 92),(R u92 Z1447 92)⟩,(R (R Z2482 u111 111) u128 128),Z3733⟩,⟨⟨(R Z587 u16 16),(R Z5758 u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1599,Z7833,Z1599,Z1599⟩,(R u113 Z2713 113),(R (R Z4392 u87 87) u102 102)⟩,⟨⟨Z992,(R (R Z6768 u16 16) u80 80),Z992,Z992⟩,Z1881,Z2946,(R Z5009 u124 124)⟩,⟨⟨Z1165,(R (R Z7301 u16 16) u80 80),Z1165,Z1165⟩,Z2197,Z3437,(R (R Z5301 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5311 u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u8 Z1207 8),(R (R Z7307 u16 16) u80 80),(R u8 Z1207 8),(R u8 Z1207 8)⟩,(R Z2206 u105 105),Z3465⟩,⟨⟨(R u65 Z232 65),(R (R (R (R Z5564 u62 62) u87 87) u102 102) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u92 (R Z1463 u90 90) 92) u124 124),Z7432,(R (R u92 (R Z1463 u90 90) 92) u124 124),(R (R u92 (R Z1463 u90 90) 92) u124 124)⟩,(R u113 Z2506 113),Z3761⟩,⟨⟨(R u92 Z599 92),(R (R (R Z5766 u62 62) u102 102) u126 126),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1608,Z7843,Z1608,Z1608⟩,(R u113 Z2725 113),Z4496⟩,⟨⟨Z1001,(R (R Z6777 u16 16) u80 80),Z1001,Z1001⟩,Z1887,(R (R Z2996 u90 90) u124 124),(R Z5018 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5374 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1242,(R (R Z7332 u16 16) u80 80),Z1242,Z1242⟩,(R u43 Z2243 43),Z3570⟩,⟨⟨(R Z348 u72 72),(R (R Z5661 u62 62) u126 126),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1498,(R (R Z7560 u64 64) u128 128),Z1498,Z1498⟩,(R u49 Z2526 49),Z3830⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R (R Z5786 u62 62) u124 124) u126 126),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,(R u92 Z1662 92),Z2797,(R (R Z4686 u62 62) u126 126)⟩,⟨⟨(R u92 Z1033 92),(R (R Z7054 u16 16) u80 80),(R u92 Z1033 92),(R u92 Z1033 92)⟩,(R Z2020 u47 47),(R (R Z3075 u28 28) u64 64),(R Z5048 u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5413 u62 62) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u26 Z1314 26),(R (R Z7363 u16 16) u80 80),(R u26 Z1314 26),(R u26 Z1314 26)⟩,(R u45 Z2299 45),Z3633⟩,⟨⟨(R u65 Z449 65),Z5697,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1530 26),Z7661,(R u26 Z1530 26),(R u26 Z1530 26)⟩,(R u49 Z2579 49),Z3884⟩,⟨⟨(R Z776 u111 111),(R (R (R Z5833 u62 62) u102 102) u126 126),(R Z776 u111 111),(R Z776 u111 111)⟩,(R Z1782 u102 102),Z2847,Z4927⟩,⟨⟨Z1102,(R (R Z7179 u16 16) u80 80),Z1102,Z1102⟩,Z2057,(R (R Z3236 u47 47) u64 64),(R Z5229 u87 87)⟩⟩,⟨⟨⟨Z165,(R (R (R Z5506 u62 62) u124 124) u126 126),Z165,Z165⟩,⟨(R u92 Z1387 92),(R (R Z7392 u16 16) u80 80),(R u92 Z1387 92),(R u92 Z1387 92)⟩,(R u45 Z2331 45),Z3688⟩,⟨⟨(R u107 Z542 107),Z5732,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1582,(R (R Z7722 u64 64) u128 128),Z1582,Z1582⟩,Z2667,(R (R Z4248 u62 62) u126 126)⟩,⟨⟨Z957,(R (R Z5864 u62 62) u126 126),Z957,Z957⟩,Z1859,Z2885,(R (R Z4976 u87 87) u124 124)⟩,⟨⟨(R u70 Z1137 70),Z7234,(R u70 Z1137 70),(R u70 Z1137 70)⟩,Z2092,Z3392,Z5270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5329 u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u8 Z1211 8),(R (R Z7315 u16 16) u80 80),(R u8 Z1211 8),(R u8 Z1211 8)⟩,(R u43 Z2222 43),Z3495⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R (R (R Z5575 u62 62) u87 87) u126 126),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1468,Z7442,Z1468,Z1468⟩,(R u113 Z2510 113),Z3765⟩,⟨⟨(R Z613 u80 80),(R Z5771 u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,Z1617,Z2750,(R (R Z4548 u62 62) u126 126)⟩,⟨⟨Z1016,(R (R Z6828 u64 64) u128 128),Z1016,Z1016⟩,(R u45 Z1898 45),(R u43 Z3005 43),(R Z5029 u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5388 u62 62) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R Z7337 u16 16) u80 80),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,(R u43 Z2247 43),Z3578⟩,⟨⟨(R Z352 u87 87),(R Z5669 u124 124),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1507,Z7574,Z1507,Z1507⟩,(R u49 Z2532 49),Z3859⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R (R Z5800 u62 62) u126 126),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,(R u113 (R u65 Z1714 65) 113),Z2818,(R (R Z4703 u62 62) u126 126)⟩,⟨⟨Z1064,Z7116,Z1064,Z1064⟩,Z2032,Z3105,(R Z5055 u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5417 u62 62) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u26 Z1324 26),(R (R Z7368 u16 16) u80 80),(R u26 Z1324 26),(R u26 Z1324 26)⟩,(R u45 Z2310 45),Z3649⟩,⟨⟨(R u26 Z475 26),(R (R Z5703 u62 62) u126 126),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u78 Z1559 78),Z7675,(R u78 Z1559 78),(R u78 Z1559 78)⟩,(R u113 Z2605 113),Z4100⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5841 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u107 Z1815 107),Z2856,(R Z4934 u124 124)⟩,⟨⟨Z1110,(R (R Z7186 u16 16) u80 80),Z1110,Z1110⟩,Z2061,(R (R Z3260 u111 111) u128 128),Z5247⟩⟩,⟨⟨⟨Z187,(R Z5527 u87 87),Z187,Z187⟩,⟨(R u92 Z1391 92),(R (R (R (R Z7397 u16 16) u64 64) u80 80) u128 128),(R u92 Z1391 92),(R u92 Z1391 92)⟩,(R u109 (R u78 Z2362 78) 109),Z3713⟩,⟨⟨(R u107 Z551 107),(R (R Z5741 u62 62) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1586,Z7782,Z1586,Z1586⟩,(R Z2676 u124 124),Z4274⟩,⟨⟨(R Z983 u87 87),(R (R (R Z5869 u62 62) u124 124) u126 126),(R Z983 u87 87),(R Z983 u87 87)⟩,Z1870,(R Z2892 u128 128),Z4992⟩,⟨⟨Z1143,Z7263,Z1143,Z1143⟩,(R (R Z2101 u72 72) u102 102),Z3399,Z5276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5337 u87 87) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1216,(R (R Z7321 u16 16) u80 80),Z1216,Z1216⟩,(R u107 Z2228 107),Z3501⟩,⟨⟨(R u8 Z308 8),(R (R (R (R Z5584 u62 62) u87 87) u124 124) u126 126),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1477,(R (R Z7482 u64 64) u128 128),Z1477,Z1477⟩,(R u113 Z2515 113),Z3799⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5776 u124 124),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,(R (R Z1647 u28 28) u64 64),Z2773,(R Z4592 u102 102)⟩,⟨⟨(R u92 Z1023 92),Z6851,(R u92 Z1023 92),(R u92 Z1023 92)⟩,Z1949,(R u107 Z3037 107),(R Z5035 u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5398,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1293,(R (R Z7341 u16 16) u80 80),Z1293,Z1293⟩,(R u43 Z2251 43),Z3614⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),(R Z5682 u102 102),(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨Z1514,Z7601,Z1514,Z1514⟩,(R u113 Z2553 113),Z3863⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (R Z5809 u62 62) u126 126),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,Z1742,(R Z2835 u87 87),(R (R Z4716 u62 62) u126 126)⟩,⟨⟨(R Z1089 u87 87),(R (R Z7162 u64 64) u128 128),(R Z1089 u87 87),(R Z1089 u87 87)⟩,(R Z2046 u111 111),(R u109 Z3145 109),Z5197⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5462 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u26 Z1330 26) u28 28),(R (R Z7377 u16 16) u80 80),(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,(R u109 Z2316 109),Z3656⟩,⟨⟨(R u78 Z498 78),(R Z5709 u102 102),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1574,(R (R Z7681 u64 64) u128 128),Z1574,Z1574⟩,Z2628,(R (R Z4116 u62 62) u126 126)⟩,⟨⟨(R u26 Z894 26),(R (R (R Z5850 u62 62) u124 124) u126 126),(R u26 Z894 26),(R u26 Z894 26)⟩,Z1840,(R Z2866 u64 64),Z4942⟩,⟨⟨Z1125,Z7191,Z1125,Z1125⟩,(R u8 Z2065 8),Z3317,Z5259⟩⟩,⟨⟨⟨Z191,(R (R (R Z5540 u62 62) u87 87) u126 126),Z191,Z191⟩,⟨Z1412,Z7412,Z1412,Z1412⟩,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3721⟩,⟨⟨(R u107 Z558 107),(R (R (R Z5750 u62 62) u124 124) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1590,(R (R Z7817 u64 64) u128 128),Z1590,Z1590⟩,(R u49 Z2688 49),(R Z4374 u87 87)⟩,⟨⟨(R Z988 u87 87),(R (R Z6765 u16 16) u80 80),(R Z988 u87 87),(R Z988 u87 87)⟩,Z1876,(R u113 Z2930 113),(R (R Z5000 u62 62) u126 126)⟩,⟨⟨Z1160,(R (R Z7295 u16 16) u80 80),Z1160,Z1160⟩,(R Z2177 u41 41),Z3433,Z5292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5361 u62 62) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u8 Z1220 8),(R (R Z7327 u16 16) u80 80),(R u8 Z1220 8),(R u8 Z1220 8)⟩,(R u107 Z2239 107),Z3525⟩,⟨⟨Z320,Z5657,Z320,Z320⟩,⟨Z1489,Z7510,Z1489,Z1489⟩,(R u113 Z2519 113),Z3813⟩,⟨⟨(R u109 Z659 109),(R Z5780 u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R Z2786 u102 102) u126 126),(R Z4624 u102 102)⟩,⟨⟨(R u92 Z1029 92),(R (R Z6877 u64 64) u128 128),(R u92 Z1029 92),(R u92 Z1029 92)⟩,(R Z1967 u6 6),(R u107 Z3045 107),Z5043⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5407,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1305 u90 90),(R (R Z7349 u16 16) u80 80),(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u107 Z2272 107),Z3618⟩,⟨⟨(R Z429 u41 41),(R (R Z5691 u62 62) u126 126),(R Z429 u41 41),(R Z429 u41 41)⟩,⟨Z1518,Z7639,Z1518,Z1518⟩,(R u113 Z2557 113),Z3875⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R (R Z5826 u62 62) u102 102) u126 126),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,Z1772,Z2841,(R (R Z4730 u62 62) u126 126)⟩,⟨⟨Z1096,(R (R Z7173 u16 16) u80 80),Z1096,Z1096⟩,Z2051,Z3211,Z5207⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R Z5492 u62 62) u126 126),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R Z1381 u28 28),(R (R Z7385 u16 16) u80 80),(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u109 Z2327 109),Z3680⟩,⟨⟨(R u43 Z516 43),Z5719,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1578,(R (R Z7686 u64 64) u128 128),Z1578,Z1578⟩,Z2648,Z4208⟩,⟨⟨Z932,Z5856,Z932,Z932⟩,Z1849,Z2873,(R Z4968 u87 87)⟩,⟨⟨(R u70 Z1129 70),(R (R Z7201 u64 64) u128 128),(R u70 Z1129 70),(R u70 Z1129 70)⟩,(R u8 Z2069 8),Z3337,Z5263⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R (R (R Z5549 u62 62) u87 87) u126 126),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u92 Z1456 92),(R (R Z7422 u64 64) u128 128),(R u92 Z1456 92),(R u92 Z1456 92)⟩,(R (R Z2483 u80 80) u111 111),Z3756⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z5759 u62 62) u126 126),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1601,Z7834,Z1601,Z1601⟩,(R u113 Z2714 113),(R (R (R Z4414 u62 62) u87 87) u126 126)⟩,⟨⟨Z993,(R (R Z6770 u16 16) u80 80),Z993,Z993⟩,Z1882,(R u26 Z2962 26),(R (R Z5010 u62 62) u126 126)⟩,⟨⟨Z1166,(R (R Z7302 u16 16) u80 80),Z1166,Z1166⟩,Z2201,Z3439,Z5302⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5312 u62 62) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1208,(R (R Z7308 u16 16) u80 80),Z1208,Z1208⟩,(R u43 Z2212 43),Z3467⟩,⟨⟨(R u65 Z233 65),(R (R Z5565 u87 87) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u92 (R Z1465 u90 90) 92) u124 124),(R (R Z7433 u64 64) u128 128),(R (R u92 (R Z1465 u90 90) 92) u124 124),(R (R u92 (R Z1465 u90 90) 92) u124 124)⟩,(R u113 Z2507 113),Z3762⟩,⟨⟨(R u92 Z605 92),(R Z5767 u102 102),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1610,(R (R Z7845 u64 64) u128 128),Z1610,Z1610⟩,(R u113 Z2726 113),(R (R Z4506 u62 62) u126 126)⟩,⟨⟨Z1002,(R (R (R (R Z6778 u16 16) u64 64) u80 80) u128 128),Z1002,Z1002⟩,Z1888,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R Z5019 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5376,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1245,(R (R Z7334 u16 16) u80 80),Z1245,Z1245⟩,(R u43 Z2244 43),Z3572⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z5664 u102 102),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1499,(R (R Z7566 u64 64) u128 128),Z1499,Z1499⟩,(R u49 Z2527 49),Z3832⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R Z5787 u124 124),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,(R (R Z1675 u80 80) u128 128),Z2807,(R (R Z4688 u62 62) u126 126)⟩,⟨⟨(R u92 Z1035 92),(R (R Z7059 u16 16) u80 80),(R u92 Z1035 92),(R u92 Z1035 92)⟩,(R Z2021 u47 47),(R Z3076 u28 28),(R (R Z5049 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5414,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u26 Z1315 26),(R (R Z7364 u16 16) u80 80),(R u26 Z1315 26),(R u26 Z1315 26)⟩,(R u45 Z2300 45),Z3635⟩,⟨⟨(R Z455 u105 105),Z5698,(R Z455 u105 105),(R Z455 u105 105)⟩,⟨Z1547,(R (R Z7672 u64 64) u128 128),Z1547,Z1547⟩,(R u49 Z2588 49),Z3885⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R (R Z5835 u62 62) u102 102) u124 124) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1784,Z2850,(R Z4929 u102 102)⟩,⟨⟨Z1104,(R (R Z7180 u16 16) u80 80),Z1104,Z1104⟩,(R u8 Z2058 8),(R Z3237 u47 47),(R Z5230 u87 87)⟩⟩,⟨⟨⟨Z175,(R (R Z5508 u62 62) u126 126),Z175,Z175⟩,⟨(R u92 Z1388 92),(R (R Z7393 u16 16) u80 80),(R u92 Z1388 92),(R u92 Z1388 92)⟩,(R u45 Z2334 45),Z3707⟩,⟨⟨(R u107 Z545 107),Z5738,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1583,(R (R Z7775 u64 64) u128 128),Z1583,Z1583⟩,Z2670,Z4252⟩,⟨⟨Z959,(R (R (R Z5866 u62 62) u124 124) u126 126),Z959,Z959⟩,Z1862,(R Z2887 u128 128),(R (R (R Z4977 u62 62) u87 87) u126 126)⟩,⟨⟨(R u70 Z1138 70),(R (R Z7237 u64 64) u128 128),(R u70 Z1138 70),(R u70 Z1138 70)⟩,(R (R Z2097 u72 72) u102 102),Z3393,Z5271⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5332 u87 87) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1212,(R (R Z7318 u16 16) u80 80),Z1212,Z1212⟩,(R u43 Z2223 43),Z3496⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u102 102),(R (R Z5578 u87 87) u124 124),(R (R (R u70 Z296 70) u72 72) u102 102),(R (R (R u70 Z296 70) u72 72) u102 102)⟩,⟨Z1471,(R (R Z7443 u64 64) u128 128),Z1471,Z1471⟩,(R u113 Z2511 113),Z3773⟩,⟨⟨(R u45 Z634 45),(R (R Z5772 u62 62) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,(R Z1622 u87 87),(R Z2756 u62 62),(R Z4558 u102 102)⟩,⟨⟨(R u92 Z1017 92),Z6837,(R u92 Z1017 92),(R u92 Z1017 92)⟩,(R u109 Z1930 109),(R u43 Z3009 43),(R Z5031 u102 102)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z5389,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1254,(R (R Z7338 u16 16) u80 80),Z1254,Z1254⟩,(R u43 Z2248 43),Z3589⟩,⟨⟨(R u8 Z359 8),(R (R Z5670 u62 62) u126 126),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1509,Z7576,Z1509,Z1509⟩,(R u113 Z2550 113),Z3860⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z5804 u124 124),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,(R u113 (R u65 Z1720 65) 113),Z2821,(R (R Z4704 u62 62) u126 126)⟩,⟨⟨Z1065,(R (R Z7117 u64 64) u128 128),Z1065,Z1065⟩,Z2038,(R u45 Z3117 45),(R (R Z5056 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5428 u87 87) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 Z1325 26),(R (R (R (R Z7369 u16 16) u64 64) u80 80) u128 128),(R u26 Z1325 26),(R u26 Z1325 26)⟩,(R u45 Z2311 45),Z3652⟩,⟨⟨(R u78 Z486 78),Z5704,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R (R Z1567 u90 90) u126 126),(R (R Z7677 u64 64) u128 128),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,(R u113 Z2614 113),(R (R Z4113 u62 62) u126 126)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5844 u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u107 Z1818 107),Z2859,(R (R Z4935 u62 62) u126 126)⟩,⟨⟨Z1113,(R (R (R (R Z7187 u16 16) u64 64) u80 80) u128 128),Z1113,Z1113⟩,(R u8 Z2062 8),(R (R Z3261 u111 111) u128 128),(R Z5250 u102 102)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R (R Z5530 u62 62) u87 87) u126 126),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u92 Z1393 92),Z7399,(R u92 Z1393 92),(R u92 Z1393 92)⟩,Z2435,Z3715⟩,⟨⟨(R u107 Z554 107),(R (R Z5745 u62 62) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1587,(R (R Z7786 u64 64) u128 128),Z1587,Z1587⟩,(R Z2679 u124 124),Z4296⟩,⟨⟨(R Z984 u87 87),(R (R Z5871 u62 62) u126 126),(R Z984 u87 87),(R Z984 u87 87)⟩,Z1873,(R u113 Z2921 113),(R Z4994 u102 102)⟩,⟨⟨Z1149,(R (R Z7292 u64 64) u128 128),Z1149,Z1149⟩,Z2155,Z3403,(R (R Z5283 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5338 u62 62) u87 87) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u8 Z1217 8),(R (R Z7323 u16 16) u80 80),(R u8 Z1217 8),(R u8 Z1217 8)⟩,(R u107 Z2229 107),Z3506⟩,⟨⟨(R u8 Z309 8),(R (R (R Z5586 u62 62) u87 87) u126 126),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1484,Z7484,Z1484,Z1484⟩,(R u113 Z2516 113),Z3800⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z5777 u62 62) u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R Z2781 u102 102) u126 126),Z4596⟩,⟨⟨(R u92 Z1026 92),(R (R Z6855 u64 64) u128 128),(R u92 Z1026 92),(R u92 Z1026 92)⟩,Z1955,(R u107 Z3041 107),(R Z5039 u124 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z5401 u62 62) u126 126),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1301 u90 90),(R (R (R (R Z7342 u16 16) u64 64) u80 80) u128 128),(R Z1301 u90 90),(R Z1301 u90 90)⟩,(R u43 Z2252 43),Z3615⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R (R Z5685 u62 62) u102 102) u126 126),(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,⟨Z1515,(R (R Z7604 u64 64) u128 128),Z1515,Z1515⟩,(R u113 Z2554 113),Z3864⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (R Z5812 u62 62) u126 126),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,Z1754,(R Z2837 u87 87),Z4720⟩,⟨⟨(R Z1091 u87 87),(R (R Z7166 u64 64) u128 128),(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R Z2048 u111 111),(R u109 Z3147 109),Z5202⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5471 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u26 Z1331 26) u28 28),(R (R (R (R Z7382 u16 16) u64 64) u80 80) u128 128),(R (R u26 Z1331 26) u28 28),(R (R u26 Z1331 26) u28 28)⟩,(R u109 Z2317 109),Z3660⟩,⟨⟨(R u78 Z503 78),Z5713,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1575,Z7682,Z1575,Z1575⟩,Z2645,Z4118⟩,⟨⟨Z906,(R (R Z5852 u62 62) u126 126),Z906,Z906⟩,Z1841,Z2869,(R (R Z4950 u62 62) u126 126)⟩,⟨⟨Z1126,Z7193,Z1126,Z1126⟩,Z2066,Z3322,(R Z5260 u102 102)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z5544 u87 87),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u92 Z1444 92),Z7414,(R u92 Z1444 92),(R u92 Z1444 92)⟩,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3722⟩,⟨⟨Z565,(R (R Z5752 u62 62) u126 126),Z565,Z565⟩,⟨Z1591,(R (R Z7822 u64 64) u128 128),Z1591,Z1591⟩,(R u49 Z2694 49),(R Z4378 u87 87)⟩,⟨⟨Z989,(R (R Z6766 u16 16) u80 80),Z989,Z989⟩,Z1879,(R u113 Z2934 113),(R Z5004 u102 102)⟩,⟨⟨Z1161,(R (R Z7298 u16 16) u80 80),Z1161,Z1161⟩,(R Z2178 u41 41),Z3434,Z5293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5362,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u8 Z1221 8),(R (R Z7328 u16 16) u80 80),(R u8 Z1221 8),(R u8 Z1221 8)⟩,(R u107 Z2240 107),Z3563⟩,⟨⟨Z341,Z5658,Z341,Z341⟩,⟨Z1493,(R (R Z7511 u64 64) u128 128),Z1493,Z1493⟩,(R u113 Z2521 113),Z3817⟩,⟨⟨(R u109 Z660 109),(R (R Z5781 u62 62) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,(R u92 Z1652 92),Z2787,(R Z4632 u102 102)⟩,⟨⟨(R u92 Z1030 92),(R (R Z6880 u64 64) u128 128),(R u92 Z1030 92),(R u92 Z1030 92)⟩,(R Z1969 u6 6),(R Z3047 u124 124),(R Z5044 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5409 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1306,(R (R Z7351 u16 16) u80 80),Z1306,Z1306⟩,(R u107 Z2273 107),Z3619⟩,⟨⟨(R u65 Z434 65),Z5693,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1519,(R (R Z7642 u64 64) u128 128),Z1519,Z1519⟩,(R u113 Z2558 113),Z3880⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R Z5829 u102 102) u124 124),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,Z1773,Z2843,(R (R Z4732 u62 62) u126 126)⟩,⟨⟨Z1097,(R (R Z7174 u16 16) u80 80),Z1097,Z1097⟩,(R u8 Z2053 8),(R (R Z3232 u47 47) u64 64),(R (R Z5220 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z5497 u62 62) u126 126),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R Z1382 u28 28),(R (R (R (R Z7387 u16 16) u64 64) u80 80) u128 128),(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R (R u109 (R Z2328 u105 105) 109) u111 111),Z3682⟩,⟨⟨(R u43 Z519 43),(R (R Z5723 u62 62) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1579,(R (R Z7687 u64 64) u128 128),Z1579,Z1579⟩,Z2651,Z4236⟩,⟨⟨(R Z933 u90 90),(R (R Z5858 u62 62) u126 126),(R Z933 u90 90),(R Z933 u90 90)⟩,Z1850,Z2876,(R Z4969 u87 87)⟩,⟨⟨(R u70 Z1131 70),Z7203,(R u70 Z1131 70),(R u70 Z1131 70)⟩,Z2080,Z3339,(R Z5265 u124 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R (R (R Z5557 u62 62) u87 87) u126 126),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u92 (R Z1460 u90 90) 92),Z7423,(R u92 (R Z1460 u90 90) 92),(R u92 (R Z1460 u90 90) 92)⟩,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3758⟩,⟨⟨(R Z589 u28 28),(R Z5761 u102 102),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1602,(R (R Z7836 u64 64) u128 128),Z1602,Z1602⟩,(R u113 Z2718 113),(R (R (R Z4416 u62 62) u87 87) u126 126)⟩,⟨⟨Z995,(R (R Z6772 u16 16) u80 80),Z995,Z995⟩,Z1884,(R (R Z2993 u124 124) u126 126),Z5011⟩,⟨⟨Z1201,(R (R Z7303 u16 16) u80 80),Z1201,Z1201⟩,(R Z2202 u105 105),Z3460,(R (R Z5305 u62 62) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19744 ok19744)
