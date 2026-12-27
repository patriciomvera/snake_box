import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s38206 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139104664330421) (lf 1062965521542905892) (lf 57349)) (node (lf 7969822190145161576584) (lf 113260637044776) (lf 792727003643379754) (lf 7969822190145161576584)) (node (lf 31339772715033) (lf 100059182333980) (lf 31339772715033) (lf 31339772715033)) (node (lf 103367511432038938879508502) (lf 1080966177364590646) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 40134926082057) (lf 3293453) (lf 1062965522482430002) (lf 40134926082057)) (node (lf 88859811120682653817520134) (lf 112163272884288) (lf 7674674288259443916838) (lf 88859811120682653817520134)) (node (lf 8523341879) (lf 837756396002148382) (lf 8523341879) (lf 8523341879)) (node (lf 15101305037) (lf 1008919572671742016) (lf 15101305037) (lf 15101305037))) (node (node (lf 43432789811215) (lf 3522881) (lf 6493992579054663139336) (lf 43432789811215)) (node (lf 130304007577765) (lf 711647910256951312) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912455598217) (lf 1008906378532012072) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927719) (lf 950373879711924232) (lf 7449927719) (lf 7449927719))) (node (node (lf 10403094675) (lf 3473791) (lf 8560090967907697573900) (lf 10403094675)) (node (lf 1482805) (lf 918817891967893528) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 131952938582060) (lf 1712209) (lf 1712209)) (node (lf 9298240007368015970476) (lf 1071972719321268238) (lf 9298240007368015970476) (lf 9298240007368015970476)))) (node (node (node (lf 1335435) (lf 2007225) (lf 1044951123167608870) (lf 1335435)) (node (lf 10478164980977407000588) (lf 107213927465004) (lf 855785095008075832) (lf 10478164980977407000588)) (node (lf 3959840811) (lf 954857684640038940) (lf 3959840811) (lf 3959840811)) (node (lf 1777753) (lf 1080977172481032246) (lf 1777753) (lf 1777753))) (node (node (lf 900803498022609030) (lf 3440925) (lf 1098994319904112696) (lf 900803498022609030)) (node (lf 57727112241161) (lf 954873085252239432) (lf 6789203556619568693296) (lf 57727112241161)) (node (lf 1630403) (lf 1135006072747491358) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348688) (lf 1135023667752370248) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 927828394254614662) (lf 3391829) (lf 6789194527430081380360) (lf 927828394254614662)) (node (lf 4228259855) (lf 1135001673761390608) (lf 4228259855) (lf 4228259855)) (node (lf 13758980235) (lf 116553870213160) (lf 13758980235) (lf 13758980235)) (node (lf 1621353597059530792) (lf 1004392886252634124) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 117108257235091) (lf 138551552507920) (lf 9002677718788222386190) (lf 117108257235091)) (node (lf 7852171285) (lf 1135006072344838168) (lf 7852171285) (lf 7852171285)) (node (lf 123709085573321) (lf 138554572636204) (lf 123709085573321) (lf 123709085573321)) (node (lf 131407344877774) (lf 950373880517230612) (lf 131407344877774) (lf 131407344877774)))) (node (node (node (lf 9463472261) (lf 16980484317) (lf 950373881993625642) (lf 9463472261)) (node (lf 123705863905425) (lf 100066497396790) (lf 6494019616045590200356) (lf 123705863905425)) (node (lf 4362559541) (lf 131953609588764) (lf 4362559541) (lf 4362559541)) (node (lf 1777817) (lf 954865381221597242) (lf 1777817) (lf 1777817))) (node (node (lf 7453250302387237781643) (lf 3227943) (lf 1098994320709419076) (lf 7453250302387237781643)) (node (lf 837764100167843978) (lf 138552693514324) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 125908377247941) (lf 86869874835486) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925351) (lf 1008922873220038740) (lf 1925351) (lf 1925351))) (node (node (lf 79724190736521) (lf 3162467) (lf 9002947931467330224136) (lf 79724190736521)) (node (lf 4362477613) (lf 138548129300496) (lf 4362477613) (lf 4362477613)) (node (lf 100344827939109294114947084) (lf 131955220398120) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 1004417075508805644) (lf 16040960235) (lf 16040960235))) (node (node (lf 3691192343) (lf 13086556188) (lf 765699907515662356) (lf 3691192343)) (node (lf 1098979476296204436) (lf 837753102030815256) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 8265082710607389065360) (lf 837768495193604148) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507057660081) (lf 116010826072120) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 4764852231) (lf 3285391) (lf 1004410480854859824) (lf 4764852231)) (node (lf 88253503491431971867082756) (lf 102265520652346) (lf 8707691955289546227748) (lf 88253503491431971867082756)) (node (lf 4362592315) (lf 1008918473160097820) (lf 4362592315) (lf 4362592315)) (node (lf 1826971) (lf 138554572750906) (lf 1826971) (lf 1826971))) (node (node (lf 112709673787531) (lf 3359031) (lf 7231754255613330292744) (lf 112709673787531)) (node (lf 26941055082509) (lf 16913400003) (lf 26941055082509) (lf 26941055082509)) (node (lf 15503777927) (lf 138550008184872) (lf 15503777927) (lf 15503777927)) (node (lf 7852564549) (lf 950349690455752712) (lf 7852564549) (lf 7852564549))) (node (node (lf 97317584773257) (lf 3482023) (lf 6272631652368769122316) (lf 97317584773257)) (node (lf 1466419) (lf 837753097467166744) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132620) (lf 7822230229749414133804) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057873069) (lf 950352989393338382) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 31337759301641) (lf 16911982620) (lf 9002812830075578630164) (lf 31337759301641)) (node (lf 105015642841255) (lf 1080980469002698776) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726248130400632852) (lf 1135020367875260468) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1675403390463279156) (lf 950350791846445092) (lf 1675403390463279156) (lf 1675403390463279156))))) (node (node (node (node (lf 155659) (lf 8523800679) (lf 950352991003951142) (lf 155659)) (node (lf 1946378251) (lf 16911982632) (lf 936842191719497770) (lf 1946378251)) (node (lf 35737953443865) (lf 112155286634524) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023641) (lf 927841584031465526) (lf 2023641) (lf 2023641))) (node (node (lf 79791760605869320014209030) (lf 3178773) (lf 950363987328352312) (lf 79791760605869320014209030)) (node (lf 126455045701766) (lf 123158389325888) (lf 8707800042780114944038) (lf 126455045701766)) (node (lf 105015844192414) (lf 927828389891735582) (lf 105015844192414) (lf 105015844192414)) (node (lf 1135030266232471756) (lf 1008922871206674496) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 87420906365067) (lf 3227973) (lf 7674584199774221926408) (lf 87420906365067)) (node (lf 1062946280693907620) (lf 837748699420753936) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 128107668971721) (lf 102258876825640) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577798375) (lf 1044957718224109576) (lf 16577798375) (lf 16577798375))) (node (node (lf 1220629) (lf 107212047613968) (lf 8560145011103226118156) (lf 1220629)) (node (lf 64325255864371) (lf 138548665974808) (lf 64325255864371) (lf 64325255864371)) (node (lf 53331750412361) (lf 1135017068803457068) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523735147) (lf 122606285127700) (lf 8523735147) (lf 8523735147)))) (node (node (node (lf 7158066364012550996100) (lf 1108019664322756792) (lf 1071972720931880998) (lf 7158066364012550996100)) (node (lf 10551960982613777399822) (lf 1008905283517022260) (lf 1044949473497514064) (lf 10551960982613777399822)) (node (lf 8254873643) (lf 819754091852234780) (lf 8254873643) (lf 8254873643)) (node (lf 6510288969) (lf 1080980471015964726) (lf 6510288969) (lf 6510288969))) (node (node (lf 2885787659) (lf 3440927) (lf 950373883335802942) (lf 2885787659)) (node (lf 31338833158153) (lf 927853686511222860) (lf 8707691961886615994416) (lf 31338833158153)) (node (lf 55530505183301) (lf 1080963976730689566) (lf 55530505183301) (lf 55530505183301)) (node (lf 843877) (lf 1080980472492359756) (lf 843877) (lf 843877))) (node (node (lf 44531361898509) (lf 3359067) (lf 8560081958509419560968) (lf 44531361898509)) (node (lf 2886000655) (lf 819734301314039824) (lf 2886000655) (lf 2886000655)) (node (lf 1679437) (lf 8456241192) (lf 1679437) (lf 1679437)) (node (lf 15638257865) (lf 1004396184787566604) (lf 15638257865) (lf 15638257865))) (node (node (lf 117110136316053) (lf 774708756306296856) (lf 936836692953399310) (lf 117110136316053)) (node (lf 134702591025331) (lf 7527091320773662916632) (lf 134702591025331) (lf 134702591025331)) (node (lf 132505178595473) (lf 819754092523339828) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192107185) (lf 1071972719723921428) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 10000375941) (lf 14093884496544365527102) (lf 1062972119015325738) (lf 10000375941)) (node (lf 123156108132496) (lf 954870335600754742) (lf 8707628904894762926116) (lf 123156108132496)) (node (lf 3959791645) (lf 954865381221548060) (lf 3959791645) (lf 3959791645)) (node (lf 1007691) (lf 7527172404258653405242) (lf 1007691) (lf 1007691))) (node (node (lf 15944059559941) (lf 3260715) (lf 1098994321514725456) (lf 15944059559941)) (node (lf 1053944578863022218) (lf 131956428505123) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7822338331541218279556) (lf 1135020366398865438) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990891) (lf 131956428750944) (lf 1990891) (lf 1990891))) (node (node (lf 88520417992841) (lf 3457383) (lf 8781289767206029213708) (lf 88520417992841)) (node (lf 4362477585) (lf 1135020365459341328) (lf 4362477585) (lf 4362477585)) (node (lf 130305886871693) (lf 138552692867112) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943819) (lf 1062972117002059788) (lf 16040943819) (lf 16040943819))) (node (node (lf 3691241495) (lf 10939269148) (lf 6567779561946705330196) (lf 3691241495)) (node (lf 65424767508531) (lf 954846689523925016) (lf 65424767508531) (lf 65424767508531)) (node (lf 1728595) (lf 954862082686713908) (lf 1728595) (lf 1728595)) (node (lf 16174948529) (lf 116011631378500) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 13355786375) (lf 3350935) (lf 1062965522348212272) (lf 13355786375)) (node (lf 88255274414894044026257412) (lf 954870335869190202) (lf 7674728330355460833316) (lf 88255274414894044026257412)) (node (lf 35738356211743) (lf 1008919572671741980) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056395) (lf 927851479636181056) (lf 2056395) (lf 2056395))) (node (node (lf 112711552868493) (lf 3277113) (lf 720657313366704136) (lf 112711552868493)) (node (lf 59926672416781) (lf 16913031294) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120437257) (lf 900818886352863272) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443580645) (lf 950352988990685192) (lf 16443580645) (lf 16443580645))) (node (node (lf 7674566190327676371080) (lf 3277173) (lf 8560027917512914272268) (lf 7674566190327676371080)) (node (lf 92487031319405306755432466) (lf 131951596109848) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 100949364644900102929465414) (lf 810742499382820908) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057823949) (lf 950357387439915022) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10330573028832560988180) (lf 107212987432990) (lf 8781505944386189901844) (lf 10330573028832560988180)) (node (lf 105015642742935) (lf 1135030261601009688) (lf 105015642742935) (lf 105015642742935)) (node (lf 8117540287063797563540) (lf 1135023666410192948) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16980549875) (lf 950356289404665892) (lf 16980549875) (lf 16980549875))))) (node (node (node (node (lf 1204357) (lf 2023607) (lf 950357389050527782) (lf 1204357)) (node (lf 10671579275) (lf 900814494413422636) (lf 801737501433020464) (lf 10671579275)) (node (lf 101717107974297) (lf 16106455068) (lf 101717107974297) (lf 101717107974297)) (node (lf 1728663) (lf 100064014368822) (lf 1728663) (lf 1728663))) (node (node (lf 110511187370119) (lf 3293461) (lf 950373882933149752) (lf 110511187370119)) (node (lf 31338833174565) (lf 16912769088) (lf 8707655929791062081578) (lf 31338833174565)) (node (lf 12819284126) (lf 138549068627998) (lf 12819284126) (lf 12819284126)) (node (lf 778271) (lf 131956428505152) (lf 778271) (lf 778271))) (node (node (lf 113810124972175) (lf 3408201) (lf 6789149491433807593480) (lf 113810124972175)) (node (lf 1062946280693858444) (lf 927820693310341136) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8560226109437932765320) (lf 954865381221548072) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911015) (lf 1071979315988381704) (lf 16040911015) (lf 16040911015))) (node (node (lf 46732801155093) (lf 89619861864464) (lf 8707800028486463782924) (lf 46732801155093)) (node (lf 64324987412501) (lf 7822194189957278826520) (lf 64324987412501) (lf 64324987412501)) (node (lf 44535388905489) (lf 1135019267826745388) (lf 44535388905489) (lf 44535388905489)) (node (lf 8523735119) (lf 1004396185324437524) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 2483101701) (lf 8523833403) (lf 1004399485335765034) (lf 2483101701)) (node (lf 8191075032088930599054) (lf 131953475477556) (lf 6272640672762163413028) (lf 8191075032088930599054)) (node (lf 138001528610987) (lf 954862082686615580) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564368585) (lf 1135030263614275638) (lf 14564368585) (lf 14564368585))) (node (node (lf 10403029131) (lf 3178789) (lf 1062972120357503038) (lf 10403029131)) (node (lf 57728186064937) (lf 138552156905548) (lf 9002839868166017318962) (lf 57728186064937)) (node (lf 97926681079912863791333380) (lf 7379535385880762466334) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942187) (lf 138552156340300) (lf 942187) (lf 942187))) (node (node (lf 26939175837705) (lf 3318163) (lf 8560117987306438590472) (lf 26939175837705)) (node (lf 7449436175) (lf 7527109330774125920272) (lf 7449436175) (lf 7449436175)) (node (lf 59928820162629) (lf 1008916274136809512) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175145161) (lf 1004400582834143244) (lf 16175145161) (lf 16175145161))) (node (node (lf 954862087250813074) (lf 107212584779800) (lf 8560027918612425900046) (lf 954862087250813074)) (node (lf 101716973625493) (lf 1135007171856482328) (lf 101716973625493) (lf 101716973625493)) (node (lf 132506252353741) (lf 1135007173735530548) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194321) (lf 116009618112550) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 13221666949) (lf 2072801) (lf 1099000916034355242) (lf 13221666949)) (node (lf 319523) (lf 131953609695286) (lf 7674638258362913259556) (lf 319523)) (node (lf 3557138461) (lf 116553870213148) (lf 3557138461) (lf 3557138461)) (node (lf 1827037) (lf 1135020368277913658) (lf 1827037) (lf 1827037))) (node (node (lf 42333143932933) (lf 3211569) (lf 1071984269629177960) (lf 42333143932933)) (node (lf 26941055131661) (lf 138553498271779) (lf 26941055131661) (lf 26941055131661)) (node (lf 1630279) (lf 1080987066475216926) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 116010288668720) (lf 1876069) (lf 1876069))) (node (node (lf 114909770817679) (lf 3342697) (lf 747685508469276684) (lf 114909770817679)) (node (lf 35737416572945) (lf 1135030261064138768) (lf 35737416572945) (lf 35737416572945)) (node (lf 130306155323533) (lf 123153758814248) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224444023324234301610) (lf 1099000914021089292) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10268893319) (lf 116559171977244) (lf 6567806583544469602324) (lf 10268893319)) (node (lf 93696104730989123407855654) (lf 7822320290746845429784) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1990867) (lf 98964502741044) (lf 1990867) (lf 1990867)) (node (lf 7852679219) (lf 127557510103144) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 13356032135) (lf 3227913) (lf 1098994319367241776) (lf 13356032135)) (node (lf 1026919682631049378) (lf 138550947823651) (lf 8707908128071660404772) (lf 1026919682631049378)) (node (lf 69823350956063) (lf 138552692867100) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810525) (lf 138551887462464) (lf 1810525) (lf 1810525))) (node (node (lf 7527046280383705464964) (lf 3277117) (lf 792721504474628104) (lf 7527046280383705464964)) (node (lf 7315234829) (lf 79167521783824) (lf 7315234829) (lf 7315234829)) (node (lf 99135164195684672269221896) (lf 131953475354664) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676933) (lf 950357387037261832) (lf 15906676933) (lf 15906676933))) (node (node (lf 7674638256168252833928) (lf 3449251) (lf 6494019602851450667020) (lf 7674638256168252833928)) (node (lf 102816485367955) (lf 6862900447727854010392) (lf 102816485367955) (lf 102816485367955)) (node (lf 100949364644899552838074382) (lf 7822239236948668891180) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057627309) (lf 950363984509779982) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 101715631349909) (lf 131954482855966) (lf 801730904363253796) (lf 101715631349909)) (node (lf 9076653869361651826838) (lf 138548666679320) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 729159) (lf 1008905281033994292) (lf 729159) (lf 729159)) (node (lf 139104664576181) (lf 950360687451242532) (lf 139104664576181) (lf 139104664576181))))) (node (node (node (node (lf 1204359) (lf 2023657) (lf 950363986120392742) (lf 1204359)) (node (lf 837756402512576650) (lf 131952938418211) (lf 1062946279820984368) (lf 837756402512576650)) (node (lf 101717040857240) (lf 819749693805658140) (lf 101717040857240) (lf 101717040857240)) (node (lf 2023623) (lf 1080976072969388086) (lf 2023623) (lf 2023623))) (node (node (lf 684626317392527492) (lf 3424537) (lf 1062965522885083192) (lf 684626317392527492)) (node (lf 26940786663433) (lf 13087260736) (lf 7674728333653995716650) (lf 26940786663433)) (node (lf 4362543153) (lf 1135001674700914718) (lf 4362543153) (lf 4362543153)) (node (lf 1843297) (lf 16912465984) (lf 1843297) (lf 1843297))) (node (node (lf 7600770206283894702214) (lf 3359055) (lf 8707610875103090622472) (lf 7600770206283894702214)) (node (lf 7449485355) (lf 138548129103888) (lf 7449485355) (lf 7449485355)) (node (lf 1663051) (lf 102263037575208) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 1004384090159480844) (lf 1908841) (lf 1908841))) (node (node (lf 83418980840614172431630340) (lf 131954482741264) (lf 8781695091172493295628) (lf 83418980840614172431630340)) (node (lf 31339638464533) (lf 6862999526919656341528) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912858317001) (lf 1080980470344876076) (lf 114912858317001) (lf 114912858317001)) (node (lf 131957436268774) (lf 950360686377500692) (lf 131957436268774) (lf 131957436268774)))) (node (node (node (lf 4630618117) (lf 16846315707) (lf 950363986388828202) (lf 4630618117)) (node (lf 8191210140077751713934) (lf 138551552802868) (lf 7674593222366639472676) (lf 8191210140077751713934)) (node (lf 1126004372998078634) (lf 100059853537308) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1843417) (lf 138550679945270) (lf 1843417) (lf 1843417))) (node (node (lf 11476787339) (lf 3309861) (lf 950373883738456132) (lf 11476787339)) (node (lf 90068884532266470469812234) (lf 1008919577168183374) (lf 8707800059272789360708) (lf 90068884532266470469812234)) (node (lf 125907840344261) (lf 927828389891932190) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925349) (lf 138554572914766) (lf 1925349) (lf 1925349))) (node (node (lf 10035389073414974177288) (lf 3473761) (lf 8707745983091911983112) (lf 10035389073414974177288)) (node (lf 11142112670088564097038) (lf 918813493921579024) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 59928551661581) (lf 131955086164008) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742763) (lf 1004407179904008204) (lf 7315742763) (lf 7315742763))) (node (node (lf 1237015) (lf 138551552573464) (lf 8781587005880947834894) (lf 1237015)) (node (lf 828761849185206420) (lf 7527109335172172431384) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 123709085524113) (lf 7822257255745224917044) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507057856721) (lf 116010289201200) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1006706695) (lf 3187075) (lf 1004403883784994864) (lf 1006706695)) (node (lf 1368227) (lf 138550679461942) (lf 6789203550022498926628) (lf 1368227)) (node (lf 1423169371576303644) (lf 954873077803057180) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 1810587) (lf 954865384040333370) (lf 1810587) (lf 1810587))) (node (node (lf 81000834017446539126980612) (lf 3227955) (lf 1099008065611399276) (lf 81000834017446539126980612)) (node (lf 3020251149) (lf 123158389571680) (lf 3020251149) (lf 3020251149)) (node (lf 15503794375) (lf 138549069332510) (lf 15503794375) (lf 15503794375)) (node (lf 7047258149) (lf 1004380791356112904) (lf 7047258149) (lf 7047258149))) (node (node (lf 114908697043081) (lf 3260781) (lf 1044923083876270092) (lf 114908697043081)) (node (lf 16107577516) (lf 83565568294936) (lf 16107577516) (lf 16107577516)) (node (lf 130306960629901) (lf 6715425585324827770924) (lf 130306960629901) (lf 130306960629901)) (node (lf 13429720636300764741676) (lf 950349690858405902) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10671546503) (lf 16107462684) (lf 6567833605142233874452) (lf 10671546503)) (node (lf 101717107957927) (lf 7822347312344609701912) (lf 101717107957927) (lf 101717107957927)) (node (lf 51132995510293) (lf 1135019268363616308) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880243) (lf 130856044986478) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13745036271621) (lf 3178765) (lf 950367285460631602) (lf 13745036271621)) (node (lf 1368103) (lf 107214866989114) (lf 7010555472807673069606) (lf 1368103)) (node (lf 4228341791) (lf 16913399836) (lf 4228341791) (lf 4228341791)) (node (lf 6241820749) (lf 131955086164032) (lf 6241820749) (lf 6241820749))) (node (node (lf 1171471) (lf 3375425) (lf 1044923083607834632) (lf 1171471)) (node (lf 95119232770189) (lf 900799095143366672) (lf 95119232770189) (lf 95119232770189)) (node (lf 110514274869385) (lf 100059853537320) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369543845) (lf 950363984107126792) (lf 15369543845) (lf 15369543845))) (node (node (lf 3422724115) (lf 3359103) (lf 6789194529629104635916) (lf 3422724115)) (node (lf 6863008549520194945170) (lf 810731499300388888) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8191291231262545068174) (lf 8264979109117012951084) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127393965) (lf 1044951121556996110) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 6789122479188201341064) (lf 107212987940894) (lf 792724804620124198) (lf 6789122479188201341064)) (node (lf 31339772813353) (lf 131951998779420) (lf 31339772813353) (lf 31339772813353)) (node (lf 778263) (lf 837769590544482358) (lf 778263) (lf 778263)) (node (lf 16443547861) (lf 950367284521107492) (lf 16443547861) (lf 16443547861)))))) (node (node (node (node (node (lf 90117) (lf 9298262528114529304756) (lf 1062972118612672548) (lf 90117)) (node (lf 7969822190145161560200) (lf 123156241842216) (lf 801734202898137130) (lf 7969822190145161560200)) (node (lf 35737953542185) (lf 102258474024988) (lf 35737953542185) (lf 35737953542185)) (node (lf 1777875) (lf 1135009372893036598) (lf 1777875) (lf 1777875))) (node (node (lf 79790579942186610048679940) (lf 3326221) (lf 1071972721737187378) (lf 79790579942186610048679940)) (node (lf 127005875298439) (lf 116559171977280) (lf 8560118003799113007142) (lf 127005875298439)) (node (lf 69823216672799) (lf 86865713889310) (lf 69823216672799) (lf 69823216672799)) (node (lf 14832804045) (lf 131955220398144) (lf 14832804045) (lf 14832804045))) (node (node (lf 5301739535) (lf 3547567) (lf 6789140484234552836104) (lf 5301739535)) (node (lf 130304007577741) (lf 7379409277394614468624) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107668906181) (lf 131953609588776) (lf 128107668906181) (lf 128107668906181)) (node (lf 6912794663) (lf 936823495659749384) (lf 6912794663) (lf 6912794663))) (node (node (lf 12013707411) (lf 3506559) (lf 7674674273965792755724) (lf 12013707411)) (node (lf 3825639475) (lf 954846689523728408) (lf 3825639475) (lf 3825639475)) (node (lf 44535523156041) (lf 138550008348716) (lf 44535523156041) (lf 44535523156041)) (node (lf 9298226494919463764140) (lf 1071979316391034894) (lf 9298226494919463764140) (lf 9298226494919463764140)))) (node (node (node (lf 1597579) (lf 16443580601) (lf 1044957720237375526) (lf 1597579)) (node (lf 1302559) (lf 819754099167117364) (lf 1062950677867495480) (lf 1302559)) (node (lf 3959840795) (lf 1008900880973791260) (lf 3959840795) (lf 3959840795)) (node (lf 6510288981) (lf 1135020368009478198) (lf 6510288981) (lf 6510288981))) (node (node (lf 900803498022609028) (lf 3473693) (lf 1099000916973879352) (lf 900803498022609028)) (node (lf 31339370061861) (lf 138551888207944) (lf 7010591507102250238000) (lf 31339370061861)) (node (lf 1663171) (lf 6863008537417445982238) (lf 1663171) (lf 1663171)) (node (lf 1585320401457315920) (lf 1135030264822235208) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1187857) (lf 3424597) (lf 7010555456314998652936) (lf 1187857)) (node (lf 7449600049) (lf 810727102059282448) (lf 7449600049) (lf 7449600049)) (node (lf 15772278987) (lf 123151745286184) (lf 15772278987) (lf 15772278987)) (node (lf 1621353596925313064) (lf 950350790235832332) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 117110136283283) (lf 107212048416784) (lf 747685508603494414) (lf 117110136283283)) (node (lf 64324987297813) (lf 810731504266543128) (lf 64324987297813) (lf 64324987297813)) (node (lf 132505178595529) (lf 131952939089964) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192107241) (lf 1044951121959649300) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 10000343173) (lf 1139548161054703836) (lf 1004417077522071594) (lf 10000343173)) (node (lf 88521290481808) (lf 107214598045750) (lf 6789167521225479897124) (lf 88521290481808)) (node (lf 4362559533) (lf 138550679355420) (lf 4362559533) (lf 4362559533)) (node (lf 761931) (lf 131953878106170) (lf 761931) (lf 761931))) (node (node (lf 1155085) (lf 3326247) (lf 1044951125986181200) (lf 1155085)) (node (lf 1053944578930204834) (lf 138552693776468) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 117111747289221) (lf 8265042151815214858270) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990887) (lf 138554572963924) (lf 1990887) (lf 1990887))) (node (node (lf 88520417992845) (lf 3228003) (lf 8707908112678497615880) (lf 88520417992845)) (node (lf 3288702993) (lf 79173293441040) (lf 3288702993) (lf 3288702993)) (node (lf 114912724082829) (lf 138552290164776) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846266603) (lf 1044951121422778380) (lf 16846266603) (lf 16846266603))) (node (node (lf 2080563219) (lf 100066497314844) (lf 801728704534691860) (lf 2080563219)) (node (lf 1499191) (lf 900803493190172696) (lf 1499191) (lf 1499191)) (node (lf 8855446076609906966672) (lf 900818886352961588) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175145169) (lf 122607895838776) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 9597689991) (lf 3293443) (lf 950373882396278832) (lf 9597689991)) (node (lf 88255274414894044227608610) (lf 107214866481210) (lf 9002839860469435924516) (lf 88255274414894044227608610)) (node (lf 35738356244511) (lf 131955086163996) (lf 35738356244511) (lf 35738356244511)) (node (lf 1728715) (lf 131953878614074) (lf 1728715) (lf 1728715))) (node (node (lf 112711552835723) (lf 3424567) (lf 7674476113383164837896) (lf 112711552835723)) (node (lf 59926672416805) (lf 16107462782) (lf 59926672416805) (lf 59926672416805)) (node (lf 8486430125394151096454) (lf 819754091852234792) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564517) (lf 1004392885984198664) (lf 7852564517) (lf 7852564517))) (node (node (lf 114909770817673) (lf 3178869) (lf 6493992581253686394892) (lf 114909770817673)) (node (lf 92484965266054652776169490) (lf 83567178907672) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8707854107422429315212) (lf 8264952087519248678956) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639757) (lf 1004396184921784334) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 31337759285257) (lf 16913031196) (lf 7010591491709087449108) (lf 31337759285257)) (node (lf 105015642841239) (lf 1135023664531144728) (lf 105015642841239) (lf 105015642841239)) (node (lf 134705007206549) (lf 927840487741177908) (lf 134705007206549) (lf 134705007206549)) (node (lf 13724904574675183108148) (lf 1004393987374891044) (lf 13724904574675183108148) (lf 13724904574675183108148))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8523800631) (lf 1004396186532397094) (lf 77978150488493595035746308)) (node (lf 3959660571) (lf 16913031208) (lf 1044928582776586282) (lf 3959660571)) (node (lf 94298575369917379513745432) (lf 113254932480028) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1777815) (lf 954863182198341686) (lf 1777815) (lf 1777815))) (node (node (lf 79791760605869320014209028) (lf 3195157) (lf 1004407182856798264) (lf 79791760605869320014209028)) (node (lf 1035927981061849222) (lf 16107462720) (lf 8707908129171172032550) (lf 1035927981061849222)) (node (lf 12819316918) (lf 954849988058611742) (lf 12819316918) (lf 12819316918)) (node (lf 794719) (lf 131955623100480) (lf 794719) (lf 794719))) (node (node (lf 113809185431691) (lf 3260741) (lf 8560027915313891016712) (lf 113809185431691)) (node (lf 8707655931444491223180) (lf 79169132494864) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107132035209) (lf 900822184887795752) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257863) (lf 1062965519663857672) (lf 15638257863) (lf 15638257863))) (node (node (lf 15944596496403) (lf 878288798419763216) (lf 7674728317161321299980) (lf 15944596496403)) (node (lf 3557187621) (lf 83571339755544) (lf 3557187621) (lf 3557187621)) (node (lf 44535523123217) (lf 7600977387255553949740) (lf 44535523123217) (lf 44535523123217)) (node (lf 69826438291535) (lf 950349691261059092) (lf 69826438291535) (lf 69826438291535)))) (node (node (node (lf 1089541) (lf 2056315) (lf 1071979318001647654) (lf 1089541)) (node (lf 10551960982613777367054) (lf 1008913530995081268) (lf 1062963872007028816) (lf 10551960982613777367054)) (node (lf 105015911276715) (lf 837768490630152220) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288921) (lf 1135023666544410678) (lf 6510288921) (lf 6510288921))) (node (node (lf 2885804043) (lf 3473695) (lf 1004417078864248894) (lf 2885804043)) (node (lf 57728185999397) (lf 131955086164003) (lf 8781478938181588418608) (lf 57728185999397)) (node (lf 46734143692805) (lf 1135007172259135518) (lf 46734143692805) (lf 46734143692805)) (node (lf 942181) (lf 1135023668020805708) (lf 942181) (lf 942181))) (node (node (lf 26939175854089) (lf 3391835) (lf 8707655911099364409352) (lf 26939175854089)) (node (lf 7449436199) (lf 1080963975791165456) (lf 7449436199) (lf 7449436199)) (node (lf 59928551710789) (lf 918844280247222312) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175145189) (lf 950356287794053132) (lf 16175145189) (lf 16175145189))) (node (node (lf 117110136283269) (lf 878300893584719896) (lf 1071944681774759950) (lf 117110136283269)) (node (lf 99517816152213) (lf 7822239225953552613400) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085556937) (lf 7822239241346715402292) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194345) (lf 1098994317488193556) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 11074117765) (lf 14093884494345342271550) (lf 1071972721200316458) (lf 11074117765)) (node (lf 1008894837821472912) (lf 1008906383028650038) (lf 8781415881189735350308) (lf 1008894837821472912)) (node (lf 4362510381) (lf 131953878056988) (lf 4362510381) (lf 4362510381)) (node (lf 614427) (lf 1135017069742981178) (lf 614427) (lf 614427))) (node (node (lf 24740957921293) (lf 3326251) (lf 1062977069569114216) (lf 24740957921293)) (node (lf 1417261) (lf 131956429054048) (lf 1417261) (lf 1417261)) (node (lf 8412634141899923931268) (lf 8265096195010743402526) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925315) (lf 138553498517600) (lf 1925315) (lf 1925315))) (node (node (lf 97316511015049) (lf 3211625) (lf 7010429357724455305228) (lf 97316511015049)) (node (lf 35737416605737) (lf 1080980468465827856) (lf 35737416605737) (lf 35737416605737)) (node (lf 130306155323589) (lf 116556688949288) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943787) (lf 1071972719187050508) (lf 16040943787) (lf 16040943787))) (node (node (lf 3691175943) (lf 13086752796) (lf 6789140490831622602772) (lf 3691175943)) (node (lf 34638441930791) (lf 131951596404760) (lf 34638441930791) (lf 34638441930791)) (node (lf 696403) (lf 1008905279020466228) (lf 696403) (lf 696403)) (node (lf 8892402629997261095088) (lf 122608701145156) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 11208351879) (lf 3547567) (lf 1062972119417978928) (lf 11208351879)) (node (lf 99517413499013) (lf 131953878056995) (lf 8560172045895129923620) (lf 99517413499013)) (node (lf 69823350956087) (lf 131955220398108) (lf 69823350956087) (lf 69823350956087)) (node (lf 1663131) (lf 954873077803057216) (lf 1663131) (lf 1663131))) (node (node (lf 112711552835717) (lf 3178813) (lf 7010429355525432049672) (lf 112711552835717)) (node (lf 3020201997) (lf 5829855753602429288464) (lf 3020201997) (lf 3020201997)) (node (lf 57729259970569) (lf 918833285130780712) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 1004396184519131144) (lf 15638241477) (lf 15638241477))) (node (node (lf 7674638247921714299016) (lf 3309941) (lf 8707601870102859120652) (lf 7674638247921714299016)) (node (lf 102816619602099) (lf 138548665876504) (lf 102816619602099) (lf 102816619602099)) (node (lf 100948774286038799349235726) (lf 7379517379178834346028) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057823917) (lf 1004400582968360974) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10330573028832560988168) (lf 900827138461597726) (lf 7674728321559367811092) (lf 10330573028832560988168)) (node (lf 135802505322663) (lf 1008889887871205400) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002018649834406036) (lf 954862085505450036) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443662549) (lf 1004399484933111844) (lf 16443662549) (lf 16443662549))))) (node (node (node (node (lf 1335429) (lf 16577880247) (lf 1004400584578973734) (lf 1335429)) (node (lf 12550660251) (lf 918828892922937388) (lf 828759099197292592) (lf 12550660251)) (node (lf 12416639157) (lf 16911761436) (lf 12416639157) (lf 12416639157)) (node (lf 1827015) (lf 1080973873946099766) (lf 1827015) (lf 1827015))) (node (node (lf 84122371432581) (lf 3326229) (lf 1004417078461595704) (lf 84122371432581)) (node (lf 22542605918217) (lf 16911982656) (lf 6789203553321033809962) (lf 22542605918217)) (node (lf 105015844192414) (lf 86869874638878) (lf 105015844192414) (lf 105015844192414)) (node (lf 1843423) (lf 138553498271808) (lf 1843423) (lf 1843423))) (node (node (lf 113810124955787) (lf 3424585) (lf 7010510420318724866056) (lf 113810124955787)) (node (lf 3288686631) (lf 954842291477217296) (lf 3288686631) (lf 3288686631)) (node (lf 8560262138234951729288) (lf 1008908577555300392) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781927) (lf 1098994316682887176) (lf 16577781927) (lf 16577781927))) (node (node (lf 46731190509573) (lf 107212047908880) (lf 8781587004781436207116) (lf 46731190509573)) (node (lf 3825639461) (lf 1080958478769815576) (lf 3825639461) (lf 3825639461)) (node (lf 53331750395921) (lf 918828890439909420) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192090831) (lf 950356288330924052) (lf 132507192090831) (lf 132507192090831)))) (node (node (node (lf 4630585349) (lf 16980599027) (lf 950357389318963242) (lf 4630585349)) (node (lf 8191210140627843104918) (lf 131954483036212) (lf 6494001601647080685604) (lf 8191210140627843104918)) (node (lf 102816351084699) (lf 131953475354652) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777877) (lf 1008906380545622070) (lf 1777877) (lf 1777877))) (node (node (lf 11476770955) (lf 3195173) (lf 1071972722542493758) (lf 11476770955)) (node (lf 57727649128457) (lf 112161125810252) (lf 8560226100085774745656) (lf 57727649128457)) (node (lf 97926681115941660810297348) (lf 1080966175753977886) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942147) (lf 1080980472626577486) (lf 942147) (lf 942147))) (node (node (lf 44531361882121) (lf 3375457) (lf 7674701293364533772296) (lf 44531361882121)) (node (lf 7449600039) (lf 1080966174814453776) (lf 7449600039) (lf 7449600039)) (node (lf 44535388872717) (lf 138551887462440) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992019110461640) (lf 950360685840629772) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7822230218758660702340) (lf 900827138058944536) (lf 8707601871202370748430) (lf 7822230218758660702340)) (node (lf 134702591025317) (lf 819738703521300504) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085556881) (lf 819754096684089396) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194289) (lf 122606687879206) (lf 16175194289) (lf 16175194289)))) (node (node (node (lf 13221798021) (lf 1974497) (lf 950357389721616432) (lf 13221798021)) (node (lf 352291) (lf 131954483052598) (lf 8560081973902582349860) (lf 352291)) (node (lf 11658630516849915559964) (lf 16106651676) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 1810643) (lf 8265096210403906191418) (lf 1810643) (lf 1810643))) (node (node (lf 42334217805837) (lf 3244337) (lf 1099005866588143720) (lf 42334217805837)) (node (lf 3020251173) (lf 138553498271811) (lf 3020251173) (lf 3020251173)) (node (lf 5302198343) (lf 1135030262003662878) (lf 5302198343) (lf 5302198343)) (node (lf 7315726437) (lf 950336496316022792) (lf 7315726437) (lf 7315726437))) (node (node (lf 114910844559503) (lf 3178861) (lf 765699906978791436) (lf 114910844559503)) (node (lf 11215908654132547092496) (lf 138554572406800) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 130306960629957) (lf 16913399848) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 950340894765252622) (lf 1941613) (lf 1941613))) (node (node (lf 12282175639) (lf 116561319460892) (lf 6789167512429386874900) (lf 12282175639)) (node (lf 93696104730989123407855638) (lf 1135017067461279768) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728659) (lf 1080973873811882036) (lf 1728659) (lf 1728659)) (node (lf 8255332403) (lf 127558315409512) (lf 8255332403) (lf 8255332403)))) (node (node (node (lf 7305658333200028598407) (lf 3293449) (lf 1099000916437008432) (lf 7305658333200028598407)) (node (lf 1026915284114751620) (lf 138550948683834) (lf 8781695104366632828964) (lf 1026915284114751620)) (node (lf 4228341815) (lf 116556688949276) (lf 4228341815) (lf 4228341815)) (node (lf 6510321749) (lf 109959619084352) (lf 6510321749) (lf 6510321749))) (node (node (lf 918828891648401546) (lf 3309885) (lf 828750301493657608) (lf 918828891648401546)) (node (lf 97318390292645) (lf 774698303697944592) (lf 97318390292645) (lf 97318390292645)) (node (lf 99135754527527676485877768) (lf 138550545121320) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676901) (lf 1004400582565707784) (lf 15906676901) (lf 15906676901))) (node (node (lf 1204243) (lf 3187075) (lf 7674611223571009454092) (lf 1204243)) (node (lf 133603213615283) (lf 8264852997332330070040) (lf 133603213615283) (lf 133603213615283)) (node (lf 131405666967695) (lf 1080963977670213676) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127590605) (lf 1004407180038225934) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 119307817394325) (lf 138549068587038) (lf 1062939682751217700) (lf 119307817394325)) (node (lf 9076653868811560468630) (lf 86864103194652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 974937) (lf 138554572701748) (lf 974937) (lf 974937)) (node (lf 16980549861) (lf 1004403882979688484) (lf 16980549861) (lf 16980549861))))) (node (node (node (node (lf 1335431) (lf 2023609) (lf 1004407181648838694) (lf 1335431)) (node (lf 1946378261) (lf 138550009159724) (lf 1071953479075741744) (lf 1946378261)) (node (lf 1531963) (lf 94562295316508) (lf 1531963) (lf 1531963)) (node (lf 1630359) (lf 1135019268497834038) (lf 1630359) (lf 1630359))) (node (node (lf 7379382255801213173892) (lf 3522841) (lf 1062972119954849848) (lf 7379382255801213173892)) (node (lf 57727649128487) (lf 918844288233209928) (lf 8707800044979138199594) (lf 57727649128487)) (node (lf 1441187619047669808) (lf 6715425577628246376478) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 12986944728738600517712) (lf 7822338331533634011208) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 927820697673220230) (lf 3457359) (lf 7231889363602151653384) (lf 927820697673220230)) (node (lf 4228259879) (lf 79173293244432) (lf 4228259879) (lf 4228259879)) (node (lf 5302231115) (lf 109955995140136) (lf 5302231115) (lf 5302231115)) (node (lf 57731273269289) (lf 116009215295500) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 83418980840616371454885892) (lf 138548129062928) (lf 9003056020057410568204) (lf 83418980840616371454885892)) (node (lf 64325255864341) (lf 810731500105793560) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709085573325) (lf 1135023665873322028) (lf 123709085573325) (lf 123709085573325)) (node (lf 1080995317913796814) (lf 950363984912433172) (lf 1080995317913796814) (lf 1080995317913796814)))) (node (node (node (lf 2483200005) (lf 16846250171) (lf 1004407181917274154) (lf 2483200005)) (node (lf 88521357598865) (lf 98966986276916) (lf 8560036937906308562980) (lf 88521357598865)) (node (lf 1126004372998078618) (lf 900819985864507420) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101272217) (lf 900822184887844922) (lf 15101272217) (lf 15101272217))) (node (node (lf 13624270987) (lf 3326245) (lf 1044951125180874820) (lf 13624270987)) (node (lf 102815948431499) (lf 131955221356622) (lf 8707908145663846449220) (lf 102815948431499)) (node (lf 112713432342661) (lf 954849988058808350) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990885) (lf 138552290558030) (lf 1990885) (lf 1990885))) (node (node (lf 10035389090457605750796) (lf 3490145) (lf 8560226073697495678984) (lf 10035389090457605750796)) (node (lf 11142328850567661928462) (lf 927820693310537744) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 59929625468941) (lf 138552155930664) (lf 59929625468941) (lf 59929625468941)) (node (lf 8255299691) (lf 950367282910494732) (lf 8255299691) (lf 8255299691))) (node (node (lf 1677910035) (lf 107212585287704) (lf 8707908115977032499214) (lf 1677910035)) (node (lf 1098979476296319140) (lf 7822257240352062128152) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 132505178546321) (lf 8264979113515059462196) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507057856689) (lf 122607358967856) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 2617319431) (lf 3219847) (lf 950363986791481392) (lf 2617319431)) (node (lf 1400995) (lf 138551552819254) (lf 9002812838871671652388) (lf 1400995)) (node (lf 1423172670111186972) (lf 131954817695772) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 1827027) (lf 1080987068354265146) (lf 1827027) (lf 1827027))) (node (node (lf 81000834017453136196747268) (lf 3277107) (lf 1099008066416705644) (lf 81000834017453136196747268)) (node (lf 7315234859) (lf 16913399843) (lf 7315234859) (lf 7315234859)) (node (lf 13490512007) (lf 94562295316520) (lf 13490512007) (lf 13490512007)) (node (lf 7852630117) (lf 950340894362599432) (lf 7852630117) (lf 7852630117))) (node (node (lf 97317584773261) (lf 3309933) (lf 1062937482385784844) (lf 97317584773261)) (node (lf 131953275011216) (lf 774702701744455704) (lf 131953275011216) (lf 131953275011216)) (node (lf 8707854109071898132676) (lf 6862999537914772619308) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13429720636300764741676) (lf 1004392886386851854) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 12282224791) (lf 16107724828) (lf 6789194534027151147028) (lf 12282224791)) (node (lf 105015777091751) (lf 1135020365996212248) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327135043605) (lf 918833288486420532) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315699) (lf 130856850292846) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 22541666230281) (lf 3195149) (lf 950373882530496562) (lf 22541666230281)) (node (lf 3691323431) (lf 109962102112320) (lf 7674638259462424887334) (lf 3691323431)) (node (lf 8523341883) (lf 16107159580) (lf 8523341883) (lf 8523341883)) (node (lf 6241820701) (lf 138552155930688) (lf 6241820701) (lf 6241820701))) (node (node (lf 1140973579) (lf 3408193) (lf 1062937482117349384) (lf 1140973579)) (node (lf 130303739125925) (lf 131951059238928) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035271) (lf 918834384642424872) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892455) (lf 1004407179635572744) (lf 1892455) (lf 1892455))) (node (node (lf 3422740499) (lf 3383707) (lf 7674638245168773726220) (lf 3422740499)) (node (lf 8929043885775664726162) (lf 819738698689347608) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8781650092566125297806) (lf 1080966176693501996) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9298240007368016167116) (lf 1044957718626762766) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7969714099905612644488) (lf 107214463729704) (lf 855775199403425830) (lf 7969714099905612644488)) (node (lf 31339772813337) (lf 138549068546076) (lf 31339772813337) (lf 31339772813337)) (node (lf 974919) (lf 7379535399074901999670) (lf 974919) (lf 974919)) (node (lf 16443547829) (lf 950373881590972452) (lf 16443547829) (lf 16443547829)))))) (node (node (node (node (node (lf 155653) (lf 2023543) (lf 1071972720797663268) (lf 155653)) (node (lf 2080612379) (lf 16107724840) (lf 828755800662409258) (lf 2080612379)) (node (lf 35737953542169) (lf 4295295004) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827033) (lf 837769594705231926) (lf 1827033) (lf 1827033))) (node (node (lf 79791760605864921497911300) (lf 3375377) (lf 1071979318806954034) (lf 79791760605864921497911300)) (node (lf 100066766635142) (lf 116561319460928) (lf 8560145025396877279270) (lf 100066766635142)) (node (lf 8523341855) (lf 900806791724859422) (lf 8523341855) (lf 8523341855)) (node (lf 16980353237) (lf 138552290164800) (lf 16980353237) (lf 16980353237))) (node (node (lf 43432789794827) (lf 3178821) (lf 7010501413119470108680) (lf 43432789794827)) (node (lf 130303739076749) (lf 1134993977179881488) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502109321) (lf 138550679355432) (lf 119310502109321) (lf 119310502109321)) (node (lf 108203214782563847118569510) (lf 1004417075240370184) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 12013756563) (lf 3539327) (lf 8560117989505461846028) (lf 12013756563)) (node (lf 31339638579237) (lf 1008889885857480728) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750412365) (lf 7527172396562072010796) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298240007367613317292) (lf 1098994317085540366) (lf 9298240007367613317292) (lf 9298240007367613317292)))) (node (node (node (lf 1335443) (lf 1908921) (lf 1062965521677123622) (lf 1335443)) (node (lf 10551960965571011592206) (lf 837768497676632116) (lf 1044942876427747396) (lf 10551960965571011592206)) (node (lf 8254873651) (lf 131952938418204) (lf 8254873651) (lf 8254873651)) (node (lf 5973385289) (lf 927841587252805686) (lf 5973385289) (lf 5973385289))) (node (node (lf 1138699) (lf 3359007) (lf 950367286265937982) (lf 1138699)) (node (lf 26940786647049) (lf 138551888470088) (lf 7674674293757002055728) (lf 26940786647049)) (node (lf 1613893) (lf 819741997895434270) (lf 1613893) (lf 1613893)) (node (lf 15101206689) (lf 138554572865608) (lf 15101206689) (lf 15101206689))) (node (node (lf 9346855575561) (lf 3359063) (lf 7231916385199915925512) (lf 9346855575561)) (node (lf 7449485327) (lf 1080962876279521296) (lf 7449485327) (lf 7449485327)) (node (lf 13893197963) (lf 16106651688) (lf 13893197963) (lf 13893197963)) (node (lf 16175145191) (lf 1004393985764278284) (lf 16175145191) (lf 16175145191))) (node (node (lf 99516071190661) (lf 107212584484888) (lf 765699907113009166) (lf 99516071190661)) (node (lf 101716973740197) (lf 819738699360550936) (lf 101716973740197) (lf 101716973740197)) (node (lf 114912858284177) (lf 138550008856620) (lf 114912858284177) (lf 114912858284177)) (node (lf 16175194349) (lf 1062965520469164052) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 11074084997) (lf 14093884496544902529118) (lf 1044951123436044330) (lf 11074084997)) (node (lf 1008894837821472912) (lf 900827140072210486) (lf 7674611236765148987428) (lf 1008894837821472912)) (node (lf 4362559517) (lf 102258876825628) (lf 4362559517) (lf 4362559517)) (node (lf 1007709) (lf 138550947872826) (lf 1007709) (lf 1007709))) (node (node (lf 15944059559947) (lf 3162411) (lf 1062965524495695952) (lf 15944059559947)) (node (lf 1053936882281627786) (lf 116559172321364) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 125908377182341) (lf 1135017067863932958) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892547) (lf 131955623444564) (lf 1892547) (lf 1892547))) (node (node (lf 97316511015053) (lf 3309923) (lf 720654015100207116) (lf 97316511015053)) (node (lf 4362477609) (lf 7822320286348798918672) (lf 4362477609) (lf 4362477609)) (node (lf 130305886871749) (lf 113258154016808) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726091) (lf 1044957718492545036) (lf 15906726091) (lf 15906726091))) (node (node (lf 3691175955) (lf 100060054863900) (lf 828750302298963988) (lf 3691175955)) (node (lf 34638441930803) (lf 918817891968090136) (lf 34638441930803) (lf 34638441930803)) (node (lf 8855446076609906933904) (lf 918833285130879028) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16175145137) (lf 116011228725310) (lf 16175145137) (lf 16175145137)))) (node (node (node (lf 10134560903) (lf 3318163) (lf 1004417077924724784) (lf 10134560903)) (node (lf 88255274378863047984037892) (lf 900827140340645946) (lf 8560145024297365651492) (lf 88255274378863047984037892)) (node (lf 69823350956091) (lf 138552155930652) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056403) (lf 138550948380730) (lf 2056403) (lf 2056403))) (node (node (lf 95117487743109) (lf 3506487) (lf 8559919828922833928200) (lf 95117487743109)) (node (lf 3288702989) (lf 16107724926) (lf 3288702989) (lf 3288702989)) (node (lf 1646665) (lf 837768490630152232) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 950350789967396872) (lf 6778560549) (lf 6778560549))) (node (node (lf 114910844559497) (lf 3195253) (lf 6789140486433576091660) (lf 114910844559497)) (node (lf 92487031319406406334308386) (lf 918817891967795224) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8707854109071898083468) (lf 1080962878158569516) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639725) (lf 950356287928270862) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10330428896601853558792) (lf 13087260700) (lf 9002839851673342902292) (lf 10330428896601853558792)) (node (lf 135802505322675) (lf 954846692342661144) (lf 135802505322675) (lf 135802505322675)) (node (lf 134704470204565) (lf 8265096207105371308084) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724904574675183108148) (lf 950352990869733412) (lf 13724904574675183108148) (lf 13724904574675183108148))))) (node (node (node (node (lf 1106053) (lf 2023667) (lf 950356289538883622) (lf 1106053)) (node (lf 3959676955) (lf 10939777064) (lf 1062942981286101034) (lf 3959676955)) (node (lf 11511056563710617616424) (lf 116553870016540) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1728711) (lf 131953609670710) (lf 1728711) (lf 1728711))) (node (node (lf 84122371432583) (lf 3227925) (lf 950367285863284792) (lf 84122371432583)) (node (lf 1035927981061849222) (lf 16107724864) (lf 6789194546121779052586) (lf 1035927981061849222)) (node (lf 105015844192414) (lf 1008893184392364062) (lf 105015844192414) (lf 105015844192414)) (node (lf 778319) (lf 138552692867136) (lf 778319) (lf 778319))) (node (node (lf 87420906365063) (lf 3293509) (lf 8707601867903835865096) (lf 87420906365063)) (node (lf 1062946280693907596) (lf 900799095143464976) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8560262142083443769540) (lf 918836583665713192) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257831) (lf 1062972116733624328) (lf 15638257831) (lf 15638257831))) (node (node (lf 29139004497941) (lf 878301992559493136) (lf 8560172032700990390284) (lf 29139004497941)) (node (lf 3557187605) (lf 6641602569237720039448) (lf 3557187605) (lf 3557187605)) (node (lf 53331750412305) (lf 7822338316140471222316) (lf 53331750412305) (lf 53331750412305)) (node (lf 8523735143) (lf 950350790772703252) (lf 8523735143) (lf 8523735143)))) (node (node (node (lf 872488965) (lf 8523833459) (lf 1098994318696153126) (lf 872488965)) (node (lf 105014166282383) (lf 131953475354659) (lf 1071971071261786192) (lf 105014166282383)) (node (lf 138001528610995) (lf 98960341893148) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973286937) (lf 954863185017077814) (lf 5973286937) (lf 5973286937))) (node (node (lf 80396297311661228071944203) (lf 3490079) (lf 1044951124778221630) (lf 80396297311661228071944203)) (node (lf 57727112224777) (lf 131955087138892) (lf 8707718983484380266544) (lf 57727112224777)) (node (lf 55531042086981) (lf 819742002056183838) (lf 55531042086981) (lf 55531042086981)) (node (lf 876647) (lf 1135030265090670668) (lf 876647) (lf 876647))) (node (node (lf 44531361898505) (lf 3440987) (lf 7674647250169005228040) (lf 44531361898505)) (node (lf 4228210703) (lf 1135007171319611408) (lf 4228210703) (lf 4228210703)) (node (lf 42336231399437) (lf 927851479636181032) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789388489) (lf 1004399483322499084) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 810731505810817156) (lf 878301993096364056) (lf 6272631653468280750094) (lf 810731505810817156)) (node (lf 134702322573477) (lf 8264961083723387158552) (lf 134702322573477) (lf 134702322573477)) (node (lf 132505178579145) (lf 8264961099116549947444) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192074449) (lf 116009483894820) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 13221601413) (lf 115457101795695841518534718) (lf 1071979318270083114) (lf 13221601413)) (node (lf 123156108083344) (lf 131953609588771) (lf 6789194542823244169252) (lf 123156108083344)) (node (lf 4362510365) (lf 138550947823644) (lf 4362510365) (lf 4362510365)) (node (lf 1007643) (lf 1080976073237823546) (lf 1007643) (lf 1007643))) (node (node (lf 42333143965709) (lf 3359023) (lf 1062977070374420584) (lf 42333143965709)) (node (lf 26941055131685) (lf 131956428505155) (lf 26941055131685) (lf 26941055131685)) (node (lf 8412670170696942895236) (lf 1080980469405351966) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925283) (lf 16913399934) (lf 1925283) (lf 1925283))) (node (node (lf 114908697059465) (lf 3228009) (lf 8559955859918876213260) (lf 114908697059465)) (node (lf 26941055115281) (lf 1135023663994273808) (lf 26941055115281) (lf 26941055115281)) (node (lf 114912724033677) (lf 131956428505128) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846250155) (lf 1071979316256817164) (lf 16846250155) (lf 16846250155))) (node (node (lf 10268893331) (lf 109964249595932) (lf 9002749779680795328532) (lf 10268893331)) (node (lf 34638307680295) (lf 138548666171416) (lf 34638307680295) (lf 34638307680295)) (node (lf 1745107) (lf 131953475452980) (lf 1745107) (lf 1745107)) (node (lf 1990771) (lf 116012436684880) (lf 1990771) (lf 1990771)))) (node (node (node (lf 13355835527) (lf 3383707) (lf 1071972721602969648) (lf 13355835527)) (node (lf 125906229502117) (lf 131953878130746) (lf 8560226089090658467876) (lf 125906229502117)) (node (lf 4362592287) (lf 138552290164764) (lf 4362592287) (lf 4362592287)) (node (lf 2056347) (lf 1008916274136809536) (lf 2056347) (lf 2056347))) (node (node (lf 774698310208405636) (lf 3195197) (lf 7674512142180183867400) (lf 774698310208405636)) (node (lf 7315234853) (lf 7822104113566684741648) (lf 7315234853) (lf 7315234853)) (node (lf 57730333810761) (lf 954862082686615592) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638241445) (lf 950356287525617672) (lf 15638241445) (lf 15638241445))) (node (node (lf 7674638256168252850316) (lf 3342709) (lf 7674593209172499939340) (lf 7674638256168252850316)) (node (lf 100617462112403) (lf 83571339657240) (lf 100617462112403) (lf 100617462112403)) (node (lf 100949364644900102929465358) (lf 7527091331768779194412) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091597) (lf 950360685974847502) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10330573028832560971784) (lf 918841536971112478) (lf 765702107344224292) (lf 10330573028832560971784)) (node (lf 9076653869361651925142) (lf 138554572472344) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9002984002601856041108) (lf 1080987067951611956) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443662517) (lf 950357388916310052) (lf 16443662517) (lf 16443662517))))) (node (node (node (node (lf 1597573) (lf 16577781943) (lf 950360687585460262) (lf 1597573)) (node (lf 12550627475) (lf 927836092177694764) (lf 855780696961564720) (lf 12550627475)) (node (lf 12416639129) (lf 8456044572) (lf 12416639129) (lf 12416639129)) (node (lf 2023647) (lf 1135017069474545718) (lf 2023647) (lf 2023647))) (node (node (lf 110511187370117) (lf 3375385) (lf 1044951124375568440) (lf 110511187370117)) (node (lf 57727112241189) (lf 16913031232) (lf 9002812842170206535722) (lf 57727112241189)) (node (lf 4362592313) (lf 6862963501421172195358) (lf 4362592313) (lf 4362592313)) (node (lf 1827023) (lf 16913399872) (lf 1827023) (lf 1827023))) (node (node (lf 113810124955783) (lf 3391821) (lf 7674593206973476683784) (lf 113810124955783)) (node (lf 4228259883) (lf 1008885487810969616) (lf 4228259883) (lf 4228259883)) (node (lf 8560262142083443769480) (lf 131953878057000) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15503777959) (lf 1004380791624548364) (lf 15503777959) (lf 15503777959))) (node (node (lf 46732801187861) (lf 918841536031588368) (lf 9002947933666353479692) (lf 46732801187861)) (node (lf 3825639445) (lf 1135001674298261528) (lf 3825639445) (lf 3825639445)) (node (lf 53331750363153) (lf 1135020367338389548) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192058063) (lf 1004399483859370004) (lf 132507192058063) (lf 132507192058063)))) (node (node (node (lf 1409392645) (lf 16980599019) (lf 950360687853895722) (lf 1409392645)) (node (lf 8191210140627843104910) (lf 138550545121315) (lf 6789149506826970382372) (lf 8191210140627843104910)) (node (lf 138001260109995) (lf 138550545121308) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564368537) (lf 138554572718134) (lf 14564368537) (lf 14564368537))) (node (node (lf 13624254603) (lf 3227941) (lf 1071979319612260414) (lf 13624254603)) (node (lf 57728185999369) (lf 112163273293900) (lf 8707800052675719594040) (lf 57728185999369)) (node (lf 97926681115943859833552900) (lf 1135009371282423838) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 1135023668155023438) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 44533509398541) (lf 3408225) (lf 8560145008904202862600) (lf 44533509398541)) (node (lf 7449403407) (lf 1135009370342899728) (lf 7449403407) (lf 7449403407)) (node (lf 59928820162573) (lf 927853678659469352) (lf 59928820162573) (lf 59928820162573)) (node (lf 1925227) (lf 1004403881369075724) (lf 1925227) (lf 1925227))) (node (node (lf 954862087049461892) (lf 954870333587488792) (lf 8707628892800135020558) (lf 954862087049461892)) (node (lf 134702591025301) (lf 837753097870065688) (lf 134702591025301) (lf 134702591025301)) (node (lf 132505178579089) (lf 837768491032854580) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507191877809) (lf 116009886548010) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 7231862348606289805445) (lf 16913400032) (lf 1004400585250062384) (lf 7231862348606289805445)) (node (lf 417827) (lf 138550679355427) (lf 8707655926492527198244) (lf 417827)) (node (lf 1423172670513905708) (lf 16911958044) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 1810635) (lf 1080980471284400186) (lf 1810635) (lf 1810635))) (node (node (lf 80999653353768227677749252) (lf 3260721) (lf 1071986467847127148) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 138553499082848) (lf 24741897609229) (lf 24741897609229)) (node (lf 6912811079) (lf 138554572521502) (lf 6912811079) (lf 6912811079)) (node (lf 7852597349) (lf 1004379691844468744) (lf 7852597349) (lf 7852597349))) (node (node (lf 88520417976457) (lf 3195245) (lf 792721504743063564) (lf 88520417976457)) (node (lf 132503030833297) (lf 131951060041744) (lf 132503030833297) (lf 132503030833297)) (node (lf 121509793800333) (lf 16107159592) (lf 121509793800333) (lf 121509793800333)) (node (lf 1639370194860933196) (lf 116009215311886) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 10671546515) (lf 123156241842204) (lf 8781415872393642328084) (lf 10671546515)) (node (lf 93696104730989123407757334) (lf 1135019266484568088) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1744981) (lf 1135017069340327988) (lf 1744981) (lf 1744981)) (node (lf 16846332147) (lf 129756533358700) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 1122313) (lf 3326217) (lf 950360688390766642) (lf 1122313)) (node (lf 1026919682161262724) (lf 138550947897402) (lf 8781713118765142343716) (lf 1026919682161262724)) (node (lf 34638576148511) (lf 131956428505116) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321741) (lf 927853678659469376) (lf 6510321741) (lf 6510321741))) (node (node (lf 918828891447050372) (lf 3326269) (lf 882793497022201864) (lf 918828891447050372)) (node (lf 97318390292621) (lf 837748699420655632) (lf 97318390292621) (lf 97318390292621)) (node (lf 99135754527527676485861384) (lf 98964502642728) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547845) (lf 950360685572194312) (lf 16443547845) (lf 16443547845))) (node (node (lf 1543675923) (lf 3219847) (lf 8560054939110678544396) (lf 1543675923)) (node (lf 102816619585683) (lf 1080950782188306456) (lf 102816619585683) (lf 102816619585683)) (node (lf 113813078204559) (lf 1135007173198659628) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104127590573) (lf 950367283044712462) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 101715094446217) (lf 138549068849182) (lf 1098968479770247204) (lf 101715094446217)) (node (lf 1515577) (lf 774706000279355420) (lf 1515577) (lf 1515577)) (node (lf 729111) (lf 131953475960884) (lf 729111) (lf 729111)) (node (lf 16980549845) (lf 950363985986175012) (lf 16980549845) (lf 16980549845))))) (node (node (node (node (lf 1597575) (lf 2007273) (lf 950367284655325222) (lf 1597575)) (node (lf 1946378253) (lf 138551552737324) (lf 828760198708920370) (lf 1946378253)) (node (lf 4228341811) (lf 900814488306286620) (lf 4228341811) (lf 4228341811)) (node (lf 2023575) (lf 918834387998048310) (lf 2023575) (lf 2023575))) (node (node (lf 900799099506311300) (lf 3375389) (lf 1071972722139840568) (lf 900799099506311300)) (node (lf 31338833174537) (lf 927851487487967304) (lf 8707908131370195288106) (lf 31338833174537)) (node (lf 565315) (lf 7822230222052832739358) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 1080976074177347656) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 927828394321764490) (lf 3211601) (lf 7674611221371986198536) (lf 927828394321764490)) (node (lf 3288653839) (lf 7379472327789397770256) (lf 3288653839) (lf 3288653839)) (node (lf 13893214411) (lf 112155286831144) (lf 13893214411) (lf 13893214411)) (node (lf 1621353597059760168) (lf 122606285062156) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 83418980840616371656237060) (lf 138549405024272) (lf 720657313769357326) (lf 83418980840616371656237060)) (node (lf 3557072917) (lf 7822230218754297856024) (lf 3557072917) (lf 3557072917)) (node (lf 132505178595533) (lf 1080987067414741036) (lf 132505178595533) (lf 132505178595533)) (node (lf 131957436268750) (lf 1004407180440879124) (lf 131957436268750) (lf 131957436268750)))) (node (node (node (lf 4630683653) (lf 1135045111048913082) (lf 950367284923760682) (lf 4630683653)) (node (lf 123705863954585) (lf 107214464335924) (lf 8707610890496253411364) (lf 123705863954585)) (node (lf 1126004372998013082) (lf 918834384642424860) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1777865) (lf 918836583665762362) (lf 1777865) (lf 1777865))) (node (node (lf 11476885643) (lf 3162407) (lf 1062965523690389572) (lf 11476885643)) (node (lf 129205167038635) (lf 138552291123278) (lf 8707908152260916215888) (lf 129205167038635)) (node (lf 125908377215173) (lf 131951999057950) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876163) (lf 1080987070099095636) (lf 1876163) (lf 1876163))) (node (node (lf 10035389090457605750792) (lf 3514795) (lf 8707800026287440527368) (lf 10035389090457605750792)) (node (lf 1450033) (lf 1008885487811166224) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114947140) (lf 112158642372648) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960523) (lf 1004410478438940684) (lf 7449960523) (lf 7449960523))) (node (node (lf 2080579607) (lf 107212987154460) (lf 738678309751390228) (lf 2080579607)) (node (lf 1098979476296319124) (lf 1080966175351324696) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 132506252353681) (lf 1080966177230372916) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175177937) (lf 116010423418930) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 1543626759) (lf 3227907) (lf 1004407182319927344) (lf 1543626759)) (node (lf 1466531) (lf 100066497904694) (lf 7674674287159932289060) (lf 1466531)) (node (lf 1564735) (lf 138551887462428) (lf 1564735) (lf 1564735)) (node (lf 1827019) (lf 1135030263882711098) (lf 1827019) (lf 1827019))) (node (node (lf 81000834017453136398098436) (lf 3309875) (lf 1099009165123027054) (lf 81000834017453136398098436)) (node (lf 59926403964941) (lf 16913399971) (lf 59926403964941) (lf 59926403964941)) (node (lf 15503843527) (lf 918828887084204072) (lf 15503843527) (lf 15503843527)) (node (lf 7315693637) (lf 116009215262728) (lf 7315693637) (lf 7315693637))) (node (node (lf 114909770817677) (lf 3342701) (lf 1071944681640542220) (lf 114909770817677)) (node (lf 16107577488) (lf 810731499300290584) (lf 16107577488) (lf 16107577488)) (node (lf 8117504253868195217548) (lf 7379508371979579588652) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1639370194458083372) (lf 950350790370050062) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 12282159239) (lf 16911720476) (lf 8781442893991406600212) (lf 12282159239)) (node (lf 101717107859607) (lf 927825094578389016) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632900) (lf 7822347327737772490804) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9224480056519836713138) (lf 134154579869812) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 40133852274697) (lf 3244301) (lf 1044951123972915250) (lf 40133852274697)) (node (lf 6912548903) (lf 109964249595968) (lf 8560081975002093977638) (lf 6912548903)) (node (lf 69823216705567) (lf 16912465948) (lf 69823216705567) (lf 69823216705567)) (node (lf 6241755165) (lf 112158642372672) (lf 6241755165) (lf 6241755165))) (node (node (lf 1140973575) (lf 3440961) (lf 6125057697579801018376) (lf 1140973575)) (node (lf 130303739125901) (lf 138548129005584) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595147913) (lf 927841584031383592) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449944167) (lf 950367282642059272) (lf 7449944167) (lf 7449944167))) (node (node (lf 3422773267) (lf 3408255) (lf 8560081960708442816524) (lf 3422773267)) (node (lf 8929061900174174208146) (lf 837753097467265048) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8781650092566125265038) (lf 1135009372221947948) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9298240007368016167084) (lf 1062965520066510862) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7969822190145161576596) (lf 10939269160) (lf 936839992696242214) (lf 7969822190145161576596)) (node (lf 35737953558569) (lf 86869874556956) (lf 35737953558569) (lf 35737953558569)) (node (lf 581655) (lf 7527109351664846848054) (lf 581655) (lf 581655)) (node (lf 16443416757) (lf 1044951123033391140) (lf 16443416757) (lf 16443416757)))))) (node (node (node (node (node (lf 155655) (lf 8523800691) (lf 1071979317867429924) (lf 155655)) (node (lf 1946378259) (lf 16911761443) (lf 882798996190953514) (lf 1946378259)) (node (lf 31339638497305) (lf 109955994943516) (lf 31339638497305) (lf 31339638497305)) (node (lf 1777863) (lf 918834384642506806) (lf 1777863) (lf 1777863))) (node (node (lf 79791760605869319544422404) (lf 3522833) (lf 1098994319501459506) (lf 79791760605869319544422404)) (node (lf 126456052375714) (lf 123156241842240) (lf 8560226090190170095654) (lf 126456052375714)) (node (lf 105015911309471) (lf 918821190502776862) (lf 105015911309471) (lf 105015911309471)) (node (lf 16980353229) (lf 113258154016832) (lf 16980353229) (lf 16980353229))) (node (node (lf 5301854223) (lf 3195205) (lf 7231862342004387381256) (lf 5301854223)) (node (lf 792728653582860428) (lf 819734300642836496) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 128106595131529) (lf 100064014286888) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040927463) (lf 1044951121154342920) (lf 16040927463) (lf 16040927463))) (node (node (lf 7748434236364146507923) (lf 79169333723152) (lf 8707691942095406694412) (lf 7748434236364146507923)) (node (lf 31339638579221) (lf 131951596208152) (lf 31339638579221) (lf 31339638579221)) (node (lf 44535523155985) (lf 7822320301741961707564) (lf 44535523155985) (lf 44535523155985)) (node (lf 1957999) (lf 116009215361044) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1597587) (lf 1777849) (lf 1062972118746890278) (lf 1597587)) (node (lf 10551960982613777399830) (lf 98966985769012) (lf 1062957274937262148) (lf 10551960982613777399830)) (node (lf 3959775259) (lf 138550008184860) (lf 3959775259) (lf 3959775259)) (node (lf 5973385241) (lf 8265096208204882935862) (lf 5973385241) (lf 5973385241))) (node (node (lf 1006739467) (lf 3408159) (lf 1004410481794383934) (lf 1006739467)) (node (lf 57727649128485) (lf 109964250038344) (lf 8560118009296671146032) (lf 57727649128485)) (node (lf 46734412161093) (lf 7822239229252087496734) (lf 46734412161093) (lf 46734412161093)) (node (lf 8302034753247350751392) (lf 138551887904840) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 26939175854093) (lf 3424599) (lf 7674638242969750470664) (lf 26939175854093)) (node (lf 4228210727) (lf 1135006071807967248) (lf 4228210727) (lf 4228210727)) (node (lf 8634004080183119200394) (lf 16911958056) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789404873) (lf 950352989259120652) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 117108257235077) (lf 878288798956634136) (lf 792721504877281294) (lf 117108257235077)) (node (lf 101716973740181) (lf 7379517368183718068248) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085573265) (lf 6863008549512073887796) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192107217) (lf 1062972117538930708) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 13221568645) (lf 14093884496544902398014) (lf 1062965521945559082) (lf 13221568645)) (node (lf 123156108132504) (lf 954863187500105782) (lf 8560054952304818077732) (lf 123156108132504)) (node (lf 3959857181) (lf 918836583665713180) (lf 3959857181) (lf 3959857181)) (node (lf 761883) (lf 102263037624378) (lf 761883) (lf 761883))) (node (node (lf 24740957888523) (lf 3244331) (lf 1071972723750453328) (lf 24740957888523)) (node (lf 8633913990596238000266) (lf 116561319805012) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8412670172896167502018) (lf 1135019266887221278) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892515) (lf 138552693211220) (lf 1892515) (lf 1892515))) (node (node (lf 114908697059469) (lf 3342691) (lf 8559928838321111941132) (lf 114908697059469)) (node (lf 3288670225) (lf 1135019265947697168) (lf 3288670225) (lf 3288670225)) (node (lf 112713566560397) (lf 131955623100456) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726059) (lf 1062965519932293132) (lf 15906726059) (lf 15906726059))) (node (node (lf 2080563207) (lf 107214597963804) (lf 1062937482922655764) (lf 2080563207)) (node (lf 31339772796967) (lf 927825091357048856) (lf 31339772796967) (lf 31339772796967)) (node (lf 8855446076609772716176) (lf 927840484519837748) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132506789224625) (lf 122608298491966) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 11208302727) (lf 3326211) (lf 1044957720908464176) (lf 11208302727)) (node (lf 88255274414891845003001860) (lf 954865386523361338) (lf 8707718976887310499876) (lf 88255274414891845003001860)) (node (lf 4362592311) (lf 112158642372636) (lf 4362592311) (lf 4362592311)) (node (lf 1728667) (lf 918844280247222336) (lf 1728667) (lf 1728667))) (node (node (lf 112709673787525) (lf 3178809) (lf 7674485120582419595272) (lf 112709673787525)) (node (lf 7315267629) (lf 16912769150) (lf 7315267629) (lf 7315267629)) (node (lf 57729796874309) (lf 98960341893160) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 1004393985495842824) (lf 15906709733) (lf 15906709733))) (node (node (lf 114910844690577) (lf 3228021) (lf 7674584201973245181964) (lf 114910844690577)) (node (lf 92487031301390908245950482) (lf 954846689523630104) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 61028331806735) (lf 1135006073687015468) (lf 61028331806735) (lf 61028331806735)) (node (lf 130307900154029) (lf 1004399483456716814) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10330573011789929414664) (lf 89620801388574) (lf 7674701299961603538964) (lf 10330573011789929414664)) (node (lf 135801968418983) (lf 1080987066072563736) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002018649834406084) (lf 1080980470881746996) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1675403389523623988) (lf 1004396186398179364) (lf 1675403389523623988) (lf 1675403389523623988))))) (node (node (node (node (lf 1138821) (lf 2023655) (lf 1004399485067329574) (lf 1138821)) (node (lf 10671579283) (lf 878300894926897196) (lf 1098971778305130538) (lf 10671579283)) (node (lf 11511056563710617616408) (lf 123151745089564) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 2023635) (lf 138550679437366) (lf 2023635) (lf 2023635))) (node (node (lf 110510650499207) (lf 3277077) (lf 1004410481391730744) (lf 110510650499207)) (node (lf 26940786663461) (lf 16911958051) (lf 8560081977201117233194) (lf 26940786663461)) (node (lf 12819316894) (lf 131951998861342) (lf 12819316894) (lf 12819316894)) (node (lf 1040479) (lf 116556688949312) (lf 1040479) (lf 1040479))) (node (node (lf 113809185431687) (lf 3342661) (lf 6494001586253917896712) (lf 113809185431687)) (node (lf 1062944631225090188) (lf 918813493921382416) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7969930299079227113608) (lf 927843783054671912) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911047) (lf 1071972718918615048) (lf 16040911047) (lf 16040911047))) (node (node (lf 46731190542357) (lf 878304191582781456) (lf 8560226075896518934540) (lf 46731190542357)) (node (lf 7852171315) (lf 6715389545532692463640) (lf 7852171315) (lf 7852171315)) (node (lf 53331750395977) (lf 1080976072298299436) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449927759) (lf 950352989795991572) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 1409359877) (lf 8523833451) (lf 950356289807319082) (lf 1409359877)) (node (lf 105014031999119) (lf 131953476263988) (lf 1062977066146562152) (lf 105014031999119)) (node (lf 105015911211163) (lf 918833285130780700) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272277) (lf 1080987068085829686) (lf 15101272277) (lf 15101272277))) (node (node (lf 9597722763) (lf 3522847) (lf 1044957721847988286) (lf 9597722763)) (node (lf 31339370061833) (lf 138552156643404) (lf 8781505959779352690736) (lf 31339370061833)) (node (lf 46734412128261) (lf 837756396404949022) (lf 46734412128261) (lf 46734412128261)) (node (lf 942183) (lf 138554572898380) (lf 942183) (lf 942183))) (node (node (lf 44533509398543) (lf 3539291) (lf 7674674271766769500168) (lf 44533509398543)) (node (lf 7449600043) (lf 837748699823554576) (lf 7449600043) (lf 7449600043)) (node (lf 59928551710733) (lf 954873077803057192) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638241481) (lf 950357387305697292) (lf 15638241481) (lf 15638241481))) (node (node (lf 954846693886673028) (lf 89620398735384) (lf 6493992582353198022670) (lf 954846693886673028)) (node (lf 134702322573461) (lf 1080963976328036376) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912724066449) (lf 1080963978207084596) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507192074417) (lf 122606553661476) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 11074183301) (lf 2072817) (lf 1098994318964588586) (lf 11074183301)) (node (lf 303139) (lf 131953610481718) (lf 7010555471708161441828) (lf 303139)) (node (lf 4362444829) (lf 112155286831132) (lf 4362444829) (lf 4362444829)) (node (lf 104576584825608356753915930) (lf 1135019268766269498) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 42334217707533) (lf 3457327) (lf 1071984268823871592) (lf 42334217707533)) (node (lf 3288703019) (lf 131956429316192) (lf 3288703019) (lf 3288703019)) (node (lf 8412670172895966150788) (lf 1135023664933797918) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8929278100447367282850) (lf 116009886015530) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 97317584773263) (lf 3309929) (lf 738678309214519308) (lf 97317584773263)) (node (lf 35737416605713) (lf 1080987065535692816) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510062301325) (lf 138553498271784) (lf 121510062301325) (lf 121510062301325)) (node (lf 15772246187) (lf 1098994316951322636) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671562903) (lf 112163272884252) (lf 6789149498030877360148) (lf 10671562903)) (node (lf 93694038668630720082395158) (lf 83571339952152) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728707) (lf 138550545219636) (lf 1728707) (lf 1728707)) (node (lf 8255348851) (lf 122609506451536) (lf 8255348851) (lf 8255348851)))) (node (node (node (lf 11208417415) (lf 3211529) (lf 1071979318672736304) (lf 11208417415)) (node (lf 810742502000967812) (lf 131954483085370) (lf 8707800041680603316260) (lf 810742502000967812)) (node (lf 8523358271) (lf 131955623100444) (lf 8523358271) (lf 8523358271)) (node (lf 9224371956932425629850) (lf 131954817695808) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 918813498284261508) (lf 3244349) (lf 765699906710355976) (lf 918813498284261508)) (node (lf 59926403915789) (lf 1134990678644949008) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874249) (lf 1008905279020367912) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443613413) (lf 1004399483054063624) (lf 16443613413) (lf 16443613413))) (node (node (lf 7674638256168252850312) (lf 3252619) (lf 8560036924712169029644) (lf 7674638256168252850312)) (node (lf 133602945179827) (lf 6641539518842936737816) (lf 133602945179827) (lf 133602945179827)) (node (lf 100949364644900102929432590) (lf 7600878308063751618604) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091565) (lf 1004403881503293454) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 88520954912905) (lf 954870333990141982) (lf 792723705108496420) (lf 88520954912905)) (node (lf 9076626847213796245654) (lf 131951596912664) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002017000365523092) (lf 1135030263480057908) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576213) (lf 1004400584444756004) (lf 139104664576213) (lf 139104664576213))))) (node (node (node (node (lf 1138823) (lf 2023669) (lf 1004403883113906214) (lf 1138823)) (node (lf 12550627467) (lf 1008900885470511148) (lf 882802294725836848) (lf 12550627467)) (node (lf 12416622745) (lf 810742494416699420) (lf 12416622745) (lf 12416622745)) (node (lf 1826967) (lf 900819989488533558) (lf 1826967) (lf 1826967))) (node (node (lf 110511187435657) (lf 3408153) (lf 1044957721445335096) (lf 110511187435657)) (node (lf 31339370061863) (lf 10939777088) (lf 9002839863767970807850) (lf 31339370061863)) (node (lf 4362592305) (lf 1080958479172468766) (lf 4362592305) (lf 4362592305)) (node (lf 1826975) (lf 16107159616) (lf 1826975) (lf 1826975))) (node (node (lf 711647915559436422) (lf 3457357) (lf 8560036922513145774088) (lf 711647915559436422)) (node (lf 3288686607) (lf 131951059337232) (lf 3288686607) (lf 3288686607)) (node (lf 8560262142083443753096) (lf 138550947823656) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9076870068535266164902) (lf 950340894631034892) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 83417800140907063963435012) (lf 131951059296272) (lf 8707908114877520871436) (lf 83417800140907063963435012)) (node (lf 7852204085) (lf 774702707247513624) (lf 7852204085) (lf 7852204085)) (node (lf 12396576851988690042896) (lf 8265096202707324796972) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1080995317913796814) (lf 950357387842568212) (lf 1080995317913796814) (lf 1080995317913796814)))) (node (node (node (lf 2483134469) (lf 16980598971) (lf 1004403883382341674) (lf 2483134469)) (node (lf 8191210140627843072142) (lf 138550545244212) (lf 7010510435711887654948) (lf 8191210140627843072142)) (node (lf 855786745484361882) (lf 837769590141796380) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101272265) (lf 131953610178614) (lf 15101272265) (lf 15101272265))) (node (node (lf 10403045515) (lf 3260709) (lf 1099000917376532542) (lf 10403045515)) (node (lf 1400875) (lf 954876381639639118) (lf 8781587028970692018232) (lf 1400875)) (node (lf 117111747322053) (lf 837756400565698590) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892581) (lf 1135030265224888398) (lf 1892581) (lf 1892581))) (node (node (lf 44533509398537) (lf 3440993) (lf 7674728314962298044424) (lf 44533509398537)) (node (lf 7449600015) (lf 900799095143661584) (lf 7449600015) (lf 7449600015)) (node (lf 51132458639373) (lf 1008918473160097832) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449976939) (lf 950363984375562252) (lf 7449976939) (lf 7449976939))) (node (node (lf 954862087250813060) (lf 131954482806808) (lf 7674674275065304383502) (lf 954862087250813060)) (node (lf 134702322458773) (lf 7379535382582227583000) (lf 134702322458773) (lf 134702322458773)) (node (lf 132506252353737) (lf 7527109350565335220276) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175177961) (lf 122606956314666) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 1105927) (lf 3162371) (lf 950360688256548912) (lf 1105927)) (node (lf 1351843) (lf 138550680248374) (lf 8781442902787499622436) (lf 1351843)) (node (lf 1423172670513905692) (lf 927851479636181020) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 2056413) (lf 1135023666812846138) (lf 2056413) (lf 2056413))) (node (node (lf 81000833945388945089052676) (lf 3162419) (lf 1071986468652433516) (lf 81000833945388945089052676)) (node (lf 59926403964965) (lf 123156242088032) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893181639) (lf 131951999565854) (lf 13893181639) (lf 13893181639)) (node (lf 7047258181) (lf 950337595827666952) (lf 7047258181) (lf 7047258181))) (node (node (lf 97316510998665) (lf 3244397) (lf 936836692819181580) (lf 97316510998665)) (node (lf 11879678096) (lf 138548129808400) (lf 11879678096) (lf 11879678096)) (node (lf 130305886822541) (lf 16912465960) (lf 130305886822541) (lf 130305886822541)) (node (lf 1639370194860933164) (lf 122606285078542) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 12282159251) (lf 123158389325852) (lf 9002776801278559600660) (lf 12282159251)) (node (lf 105015777091763) (lf 918817895323631640) (lf 105015777091763) (lf 105015777091763)) (node (lf 48933972254741) (lf 1080976072835170356) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662515) (lf 129757338665068) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13745036271623) (lf 3391755) (lf 1004403883919212594) (lf 13745036271623)) (node (lf 8412526040113556504708) (lf 138551552852026) (lf 6789194543922755797030) (lf 8412526040113556504708)) (node (lf 69823216705591) (lf 138553498271772) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321693) (lf 1008918473160097856) (lf 6510321693) (lf 6510321693))) (node (node (lf 918828891648401540) (lf 3350935) (lf 936836692550746120) (lf 918828891648401540)) (node (lf 130304007577771) (lf 79169132396560) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595147973) (lf 837769590141796392) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547813) (lf 1004403881100640264) (lf 16443547813) (lf 16443547813))) (node (node (lf 1812111379) (lf 3416479) (lf 8707628891700623392780) (lf 1812111379)) (node (lf 133603213631667) (lf 1134993977716752408) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092566125297862) (lf 819749698637578284) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 130307497500845) (lf 1004417075643023374) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 101715631349897) (lf 138551552622622) (lf 765703206855852070) (lf 101715631349897)) (node (lf 35737953558581) (lf 954849988058529820) (lf 35737953558581) (lf 35737953558581)) (node (lf 974931) (lf 138550545727540) (lf 974931) (lf 974931)) (node (lf 16980549813) (lf 1004407181514620964) (lf 16980549813) (lf 16980549813))))) (node (node (node (node (lf 1204363) (lf 2007257) (lf 950373881725190182) (lf 1204363)) (node (lf 1946329101) (lf 94568939765804) (lf 1098976176351641650) (lf 1946329101)) (node (lf 4228341803) (lf 918828887084204060) (lf 4228341803) (lf 4228341803)) (node (lf 9076798002143725928598) (lf 7822347328837284118582) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 900803497552822404) (lf 3391773) (lf 1071979319209607224) (lf 900803497552822404)) (node (lf 57728185999399) (lf 954873083104755784) (lf 8781713122063677227050) (lf 57728185999399)) (node (lf 1614019) (lf 1080962877219045406) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348696) (lf 918844283602698312) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 927828394321764486) (lf 3244369) (lf 8707628889501600137224) (lf 927828394321764486)) (node (lf 7449485351) (lf 7527046280379342618640) (lf 7449485351) (lf 7449485351)) (node (lf 15772262603) (lf 113254932676648) (lf 15772262603) (lf 15772262603)) (node (lf 13282128667113555558440) (lf 950349690724188172) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 99516071190675) (lf 138548129325072) (lf 6789068429939049660430) (lf 99516071190675)) (node (lf 7852171301) (lf 1080962876816392216) (lf 7852171301) (lf 7852171301)) (node (lf 114912858316945) (lf 1135030262943186988) (lf 114912858316945) (lf 114912858316945)) (node (lf 131957436235982) (lf 950367283447365652) (lf 131957436235982) (lf 131957436235982)))) (node (node (node (lf 4630814725) (lf 16980549869) (lf 1004410480452206634) (lf 4630814725)) (node (lf 123705863954577) (lf 878304194132918326) (lf 9002758795676143108132) (lf 123705863954577)) (node (lf 1126002723126591642) (lf 954863182198259740) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14564270233) (lf 927843783054721082) (lf 14564270233) (lf 14564270233))) (node (node (lf 13624500363) (lf 3211559) (lf 1062972120760156228) (lf 13624500363)) (node (lf 129205167022219) (lf 1008922877850550356) (lf 8781713156148537688168) (lf 129205167022219)) (node (lf 117111478853765) (lf 138549068824606) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876131) (lf 1135030265627541588) (lf 1876131) (lf 1876131))) (node (node (lf 10035389090457605734408) (lf 3539297) (lf 8781587002582412951560) (lf 10035389090457605734408)) (node (lf 3288703017) (lf 131951059533840) (lf 3288703017) (lf 3288703017)) (node (lf 100344237589254090412032012) (lf 1008919572671741992) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449960491) (lf 950373879980359692) (lf 7449960491) (lf 7449960491))) (node (node (lf 1677910023) (lf 10939072540) (lf 747685509006147604) (lf 1677910023)) (node (lf 1098977826827436180) (lf 1135009370879770648) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8855446076609906966728) (lf 1135009372758818868) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16175177905) (lf 122607493185586) (lf 16175177905) (lf 16175177905)))) (node (node (node (lf 2617368583) (lf 3252619) (lf 950367285326413872) (lf 2617368583)) (node (lf 1351717) (lf 107214598553654) (lf 8560118002699601379364) (lf 1351717)) (node (lf 35738356244535) (lf 954875276826345500) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056415) (lf 1008908579568877626) (lf 2056415) (lf 2056415))) (node (node (lf 95117487743115) (lf 3326259) (lf 6051162634893771505672) (lf 95117487743115)) (node (lf 3288703013) (lf 16913399875) (lf 3288703013) (lf 3288703013)) (node (lf 13893165191) (lf 131952938418216) (lf 13893165191) (lf 13893165191)) (node (lf 7315693605) (lf 122606285029384) (lf 7315693605) (lf 7315693605))) (node (node (lf 114910844559501) (lf 3285391) (lf 6125057699778824273932) (lf 114910844559501)) (node (lf 131953275011216) (lf 819738698689249304) (lf 131953275011216) (lf 131953275011216)) (node (lf 8707800064226900869260) (lf 7527082324569524437036) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057873101) (lf 1004393985898496014) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1253401) (lf 16912769052) (lf 6789203541226405904404) (lf 1253401)) (node (lf 135802102669479) (lf 8265096191712208519192) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762089264516544363790356) (lf 1080977172346814516) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007157) (lf 134155385176180) (lf 2007157) (lf 2007157)))) (node (node (node (lf 40134926016521) (lf 3260685) (lf 1044957721042681906) (lf 40134926016521)) (node (lf 6912663591) (lf 112161125400640) (lf 9002803832771928522790) (lf 6912663591)) (node (lf 4228309023) (lf 819741997224230942) (lf 4228309023) (lf 4228309023)) (node (lf 15101305045) (lf 954876376337989696) (lf 15101305045) (lf 15101305045))) (node (node (lf 2080514063) (lf 3506497) (lf 6272631650169745866760) (lf 2080514063)) (node (lf 97318390243469) (lf 711647908646338576) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107132035269) (lf 954863182198259752) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274535) (lf 936823494854443016) (lf 7047274535) (lf 7047274535))) (node (node (lf 10134659219) (lf 3441023) (lf 8707655913298387664908) (lf 10134659219)) (node (lf 8929061901273685835922) (lf 83567179005976) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8781650092016033906830) (lf 837764097147093036) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855504637150434525356) (lf 1062972117136277518) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7969822186296669536392) (lf 13086752808) (lf 1071947981517602854) (lf 7969822186296669536392)) (node (lf 35737953558553) (lf 98959536488476) (lf 35737953558553) (lf 35737953558553)) (node (lf 974871) (lf 7822257256844736544822) (lf 974871) (lf 974871)) (node (lf 139104664461525) (lf 1044957720103157796) (lf 139104664461525) (lf 139104664461525)))))))
set_option maxRecDepth 524288 in
private def p38206 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c0258053058a438c89b855f0e9614e41788a13227d224688a80d722821bdc21387bf107e4c9a06bd1150a5e109c12b889101ae44ec3768d8b04e6012c99b87bb06b1035e2138d93225e1b5414f86ff01ae1c724b2c49f00a61be4265488b8baa176c89b8755893e014c37c84cc81af109c6c986d5266644b429790ed04ae252c42d887b111623b44aa89650fce1f842ea85db0d621f3489b849f00a61be4267852901ae1d5489e40d78a520f0c2ab90e3043e035c22b845b08360b641bf911d003e1d1c16340d7843e00d489783ff032e1efc00480d702460d6a448d1150a5e43b42138d93225e362c89b86e10bb64ce489d933b0fcd21964328890a6770a7c37f896510b6252c38e53398a5e109c6c582570dda09cc0259339266f438c876821f266e44da99cc4271b1644dc29790ed0bb61bb4999912d04ae09c4139804b21c6087c99c800f0dc21f7c780933b223a02a416c93310a521dfc3a0832b227d23164b988c4a6771d1c3be82c710820dac2f78c3ea673438c89b87bb266f44f42af853905e2307a999c2510a5e43b42138d93225e05e43e883c706ce235c42c89631b1644dc37085db0fc514be2138257009e14bc89e86f304e54c9e3be87410e8e44fc195911c8a5f013c2138d93225e095c29790e3264e0e041d583b7225a450412a87d10db609cc35b86b90dda44ec3f0896310b222f446b8517222a4ccc1b2841b0842447405982c6a6670f0c143451784aa0a7c1e38516a64f013c2138cdd84ae09ba297c52f223a013c21382f11b16337228bc517000e0d9a66ec0c30ea6109c12b91370abe14e466e8272a63b182c4144cdd884e364c89782570d6e1ae4376913b19ba0a7c88a88818512159600b82c48a5f02a416e93330186013c2138d93225e095c13b86f90dee44dc8a085390a5d157e2b286550abd14be3a983971ace357c3438564884f095c18082ff05e644f4871911d264e4c7489b86f9084e09d2214c5210ac1109e98e91370df20c0489e82ff21c60bcc88e932701521ce41658381266643b499a912d075a450436d914121da00d410f80a90e72094c1658f031dfe3c0499b8859118a0ae421484270a5e1d6c06d886d92b614ee49888808a5f087c24f85290a7614bc26584cf0c9e18c449485eb10da1a1433f89330d4231da99bc035043e127c43c896301b614a426785d50fcd4cd601a821f093e02a4129842102f20ae4462885910f2222406d819b0a521754267533387021ce412983ab076e44b48a084210db61f4415c88c510b2258c3f0531d85fe438c179911d01520c0489e873904a60b2c36e8539263a4cc489684210572231442c89530eb54cc601c849d07560eb48769141043e176c06d84b5265f21f4996c96f12114c7617f90e300720c0489e85390dba1274179911d264e02a439c82530596095c13a86bb0dee45043ad895312ae216442f88c512120ae425a841b0842176c896931d21d94c9e054873904a60b2c12b80110056014c135804f226e43b424e86dd0a72087c06d887910fa216442f88c512120ae425a841b0842176c896914126471f5c1be4d9384ae362c89b8d93001e00ac025804f21c643b4990827107020e941d9912d228209540bc87d10bb6087c0cd888910b2235c1b4841b08420b0488e5321809e43b402590e30056003c24e82570d721b4437986f7227a450429c85db096a242442f887d058a447405482dd2637087c06d4d939b1644dc12b826f04e60e041d883a507661ae436890ed225a45040bc85db04aa1f443f2896310b2235c1b4841b08420b0c88e4d8b84ae014c37c82729adb0cac89f87b30152438c17f80ab21ce05141ad4a1394260cac19a911d21ce35b405c82c09adb1d2c89f874f1e0a0afc9909327222a4c6c199912722664cb46b693231b2601b43c885771b154cb613d8cdca657255c994c96f11694c8e2439323022d4c9e3a5874f26421b04509932580d60a22991c14f21ed4c8689f8f050af6362c3c88d92a63f1d3c05f82c6a63b060c1be494390be250c35a531ba22a284c19e9311063a0c7c873913f01724c663a582c48f0b19fc31786a68f031e0435c8784a62f221408fc97b1149047608e8017023d4c5605c874705914c4e38887410f414c4688a912706264472987c7c906b94c3634985cd0c5e187a985c29b051e442a973c69525cd4c2605982f501d9140e28184f70c3d4c1e3a5879aa60b418482f861e9e6f3cdc79c861ea6071d341625301907620e436752ffa5aa08e497ec2110051145e37f82808a23145c3038510a5f7127c2f286f5099d4be631f81fea5ef18fc10052f5926a1c8e4bb89208e431c8c3548720a5e719ec2ef822125e3248c4b888a0a5df19dc110869d25db227c4bb8934a5d7146c29f45f98bfe17e442352e98d2a135c28e85990af14b9e26b857ca5cb135c971c6930b4215e2970c83710854b7e28e855aa5bb443c890829f22511e7e3a582c88f3b1e7c360879ca5b722944bd8894a5b3105448ec6410401241e4238203915a24f44c141f98406182c0fc4439920e25d448e4437887219b421b52d78e721d5a96ac1d5041e08e2969c7630ee61b3a968c691040a4b2a967c7650eea1b3a966c21304654b2e23492c6a5931a2c31186730d3d4b1e0e48226a58b19d42c9853e8d3718ac34d40b5816202d433752c383060dea960c24f04c9) (ReplayFast.packedGroup 6 0x25cc46b41758bb61b8410f912f084e035c89382571e063bfc0ba845b08b2125c20d913302ee43dc0bc912d074a0f5c1bc417784ae1f343e8912d074a0f5c1bd41758bb61b8424e88ef10be223448489670336067425984b50fca05d40bb862d0a6e14b43e7864f125e07ac435889a84df1aac8a08861227a1b6c47690ed07d244bc213826f0d621f4489683a50d7644dc2ed87572666255a137c6ab2282218489e86db11da43b41f4912f084e095c42c912d074a1aec13791370bb600f43f187e50a72259c871885f05f2255c96b911c90b323b4876842704aa05e4873885911ae0da41b3841b083a0f0c2459132a22b19a42b050f78fca066c432c86512d5439e355914110c244f436d88ed21da109c4a989630fca17542ed9137093e1be42678529267d218612b86f310c209ca782c7370dfa336e3ab89698d6a254c4b9894092bb4c4446b48ed87d244bc21380d7224e095c1d882750dda44ec476884f19e60d146e748ed81ae449c1f4912f0762109c678829b222a0fa489783b1084e035c8938dcd092e44cc87b83db03e210621f4c6ab22820fa447686e1226e21846c548ed87d223b44308cda928f127c26748eda642438c06b912709321aac8a0842700a6013c89b90ed043e176c99c486185f6251a1f4d32121c6035c89384990d56450421382571e023c1489e86db264e439c4b4849f00a61aec18688610a52133c4b285d50c624d041d5912d0fa21f944b3885f11de115420d841d12ba44cc88a88ed10b60a241f583e9268701c430f53418baa450436d90ed043e4ce699c845a90c325a435d80d7224e12643559141227a1b6c99090e3084e4d0489683ab21da087c22d88ef11e2217c430896712b21d6c35887e0a6831aac8a0913d0db6109c3e8933f12ae217c4b387e0a67f1aac8a0913d0db61d724b4c6ab228244f436d932121c644dc29c896910c225643ae53318e0e1cca4b4d1372642438c89e86ab22821b6c06b912709324c9c8738427266243b412b804f04ea0eac89687d112d21f823f1c49d0fc612d299ec90b266f257c4b453318a7200e424e86db043e176c22d84b5265a23ba993d3211b16336c0279336a643012c66d82f9128d4c464b988eaa58714a407750e7884e035c89386ed04da44ec1588ce699b7035c893849904ae09cc376913b0562336a3f1c90b10c225a43f14d9390f625d446846ab928e035c89382570d56106c4ae911511da0a2400b806b0f3e439c192913e92bb035c8938257063e0c7489f90e701721e7a476c0d7224e095c3608711059244fc05c832521cd216e1428287002e1b0416446ab928e257417c90e301ae1bdc17d8427224e095c6c98275076e0ecc1d690ed225e44b410f8035093209540bc845311d623b4477885910b6217c46b894b111a284c1b4819707860f1c35586af0802445438e82870e1a44ea6c9d0e3227a109c029826b009e44dc2af90ed0a72087c617495d928e1bdc21380d7224e095c1388273076e0ecc1d6800f009643b4897912d21c6087c24c825512ba114c47588592676235c88a83c71425257612b841b0581251e88e80d7224e4c4418b894700d6439a4a3d11d01ae449c12b931106320a24388913e919721a44ae48bd92e622f235dc25700a61be413a4427919645041c080d7224e095c1cb838f074244bc89690ed009e09d435d92c307b20f5c21348cb8702095c37b8275009e232c8764427884e44ca465c395104244ba460c85f1181222e46586b510d2251a3a2c77b0a5f1d0c3a2866e88af1d043cc44278636445206bc4271b2644bc29790ed072a109c12b80d71102447422b9133111609cc006828507c244b4210842701ae220488e84572266095c4458273001a0a24388913f0e7e0a141f0912d0096438c05483c3264214bc8768a1311b2217c16c88c70571115e06b9321264e115a445c52f21da1bdc8a0842701ae362c376851111161b4435b8881223a4c8489b803d093a095c143828900ae01ac87380ab2662107c89983e1225a05e43e8800b0fc64cf442b5331878614bc87686f72282109c06b8d8b0dda144444586d12642115c89983e12661220612b933b04e61adc35c8880a6434c84213825704a6095488e912d267609cc35b86b9050e0dac161533b801a003c14486c105894c9e21382570836107c88e82c305821ae40078272a643109c6c5913704ae09c4990826e88af109c06b825708ae003c00b82730d6e0a2222bc52f084e362c89b93272282115c025933aa67b25cc4b1533ba1da176c370803d093a1f9c4b48861121612d487b852902b603ba22bd0e30a5e43b42138d8b226e4c9c8a085db0dc2364c8978495043e115c99cc8ef2667217c4b387e6a66344b43e88a1311ae21644b187e2a64f14bc87684271b2644bc12b86f704e609c4007804b075a438c896821f02f210741e2849506c6235c42c88eb08a60bc416c913d223a35b63a382c4942705e41b148db90c2236a448c8c511d5035e88a82510a5e43b42138d93225e224489e8a13223a0b6c06b802b0096014c87191370abe087c05486dd0a72357c99880db225a21e40bc83c70842216446b836281af035c8a08891227a284c88e82db0e721bdc88a82510a5e43b42138d93225e095c13b83ad225a05e41e3842106c6236442f88c71ada0ae2509c0d72282224437b9115084e095c139913d04ae)) (q (ReplayFast.packedGroup 6 0x10407641ed84b635b20f2c1ed0bea07929dfc48128094e8e9f488f8a6c716b42af5279913223f2470c5cd11c1448e2fa85f307a9179e2e685e69b4703342c3813a9ab317349b1493b83824eda42fc85f109e368a42fcd8110be24ea64bc34508de126a49ec641082a20441b587f7077a0eec9df88289277213c64b48e18fea4f0a42fc8e110be20dc109843d087609749fd8375127602e41b581db259a337c40883f1082a09340a78149058a1ae4138834508de448c93c8293249d24ee05c806b26764c94362802890bf23846ce8cdf2746337c42f893d08d624ea49ec68f171e0d14237893c90bf20dc109843b04ba10f434b81cf26ce08e411d80b910be337c1ab8d5908d60d149eec27b24f135661a2846f1ab24a8a470c8e11b394f6631393dc9b3b213c6ce48e1890e084c66f88e127470ff46b7c84f1ae535ae2e6868527b125e60e78697047608c410081fd0212501a470c45d0d1e337c470893b171e0d1449ed3e5270524ee33b868f2745238633b845d0d2e1a3c66f81cf281650341168345093623e447f897b127a23844bc893b0d3e1a842fa85f30c5216044258787280a35bc9738d6aa81b0d5c3208cdf281a0d1413d92131f724d148fc540d868a484c6acc417089a3562a05c1cf0cee1a5c347823b046204449d18d6f8d1e35bc1a28791093623e447f897b127a25e449d884b0be61a7a9d1c80b068a09ec24d88f911fe25ec49e88e112764e8c1ea54098e1a20a26c0c84f1b014b7693e82b525b9501e0cf93eaa80b09ec1ea54038b464b9a467c961119d500615b843ea7ff17349ec49078d1e241a9fec1ab034600a29fdc69703b6084c11c53f988f6211a9fbc0cd04414fd628e866e920f241c11353f38c6a07f29f8c6570cb210ea9f7c51d0b8d4b3634b92cca6db089c9b6849aa7db025c97b53eb8126023401453e992f62382492c97b124a18029f3c8eb08b14f969c9849aa70b19349c245eb8c6a17aa480c90312014f8e4c0891b92c2246a9f0c76d0b6a15829efc07d03d54f760c781e8a7b711fc963417b87a20f540bd8368a7b306a42f553d786d60ef29eac5d10cdd4f4e3868732a7a302d401453cf8b5215f29e6c5fd03cd4f2e03e81e6a7771a3c40593baa7931bb413853c7841e00a29e2c6290b2a1a729e1c6850bd54e0e33b9382a78323e447f897b127a229449d93a3044d4efe37681a504e54d1e31c85cd268d4ef69c181bd127e089c457c903115d16ce34085b30d4d4eee2408846a77325c447153b78cee18ac9c181e9276b24dc44cc97111314ece407880d0d9d4dd64bd9374a70320c49c0820327094dae47c88ff12f624f4452893b044e191c34f4ce1a6d625e266fcce1109e337a9ccd39911491e6e2b9879aa7631a2c2c7869ca75f04442bc53ad8b9a1a0c2f553ab8b9a17aa2f3c4b70bcd4e060e49380a443488424c9214a75317342f352db927a24ea26dd2db03d1028e0ec84db0c3d0286050800d01454e9e1ff849aa74b1a4407f822aa74717d434f53a180fa13c29cfc7ed0ff61b3a9cec36b08754e6e32081fca72f1a3c9cb539992f624ca9bac68f26e94e5e34f893312f64dd6452897926e94dbe320936ea72b08440848230a6f3189c2e59378a72724ec49e88fea72324cc9c7c97b12f14e3640881db27170dac20983eca7131a3c405846b108d4e1e49992c8a70b1a3c4058483108d4b3624381db25994e0e315869ea7031a44231820d044d4dfe49a92c8924725c4491537d8cf64dee2e586230bc24bd496453798bc207a49bbc92112ee225a9bac2270bfe211a9b9c8a512f624cc34f5371924225dc453536f83a607f2456c93d1159227e4bb889ea6db22949b5c97b11f14da6452897b11394d9e0e792cc8f0b1a4c3c2536589a613c2132c03f04c94d8e34184b70bd14d860599318a6bf1d2c3cc428b84b21c54145534584b24d7c1ef861f0e2a4d129afc259050e235e40788d6830b1b24366818506f94d7636686c100ce0a229adc04901e94d6605980eca6af05dc4585355828a03b29a9c74701660bf416340f7817a19ba079c0f3001e03da45ac453099f133c45a50e78f660d6a2b2c7110e96159414647d98e8e0b0a1f3c25d0fb20f9c8735351916a25bc4ab8756a69f1d04187534d8e1a4c92478c95f11e14d2e3d9835ca69309741f08286891308b424453478cfe17aa9a2c07105114d0605c82c4a67f1cdc3ad46ad8d5a1d6299cc49d0a7212d2999c66f016a151c07a5327801a045a486c93112194c862a485590cdd33966738ce5088a2ffa988c7390eb54bee17a82c6a277136c0145133893a176c259512d862e4472893c25d0d821b24873c28d00320dfa77fc25d1dfd3c0e10f894c9dff005c00f828d0d860dfa4b6c24f0dc60e7c13149678e6e1d5a4a6c0a7024e0352497c6310c3d23b602885e503690a2e038828a91af1c5430f489b80a24bea434c7e110d225b243dc96f129921ae10b8215005121864ba887a90af215c005485f80d60b14360828c90b3085421d46ab8e0e1eac3cc455384a20f1c1b245378de61df2267c96f11dd109e37e871c87d325bc4ab4379893e155c267426f893a1b842ed84b482eb154c2a2866e81af035c893825702ea0b2c137827300960b94871426f82ea035c89386f305ce44f20bac6ab22820fa413780110056012c029804f21c644dc0ba90ec82ef) (q (ReplayFast.packedGroup 6 0x17729b4d3690449518e9c8869ea8c3177ca2fc723126a1a7aa2ec56f27c62122a2dc5df0e4624d434e5459830208c2a2bc1d50051515611b94538462084c24553cfa79e144aa28c0c10051513e37a84caa89b14742bb4475906211d4483544b8a3615aaa24c64b0ad5511e34e92f50bc151160ea8186a88720849d5544192ca0f02493c863124d50fe37584caa86f50dc0f5543d80a61be413b5437913224dc351542f8a3615a2a0fc677286d4f3e30c8828a78b4ea49d581ab09954f0602884caa77f14742bc53b78902212a9bdc85d10f94dae4088828a677135c2865339a76a4e0a99ac09f0086011c2f6530b8086011c2f452ff83ba4bee034861e9b0713049d44c1b9b06306a979c1d700514bbe1c6933494271a34a17497b8c6a507a4bbc68b276d25d6345936a92e71a2c9e047e38dc21f8a4b8c69725fd25be2e592f292cf1a2c977496190164efa4afc67326f5255634a93ce92a31a2c9e242658dca0992051c69701451f6612c87d890b7096c42d49498da6259a4a2c25b0fb1250612d92fa92631b7499c456584b61592496c299261524ae12a8a128d23096c99d42298d2208a2351c68b0d450d9e12a836686cb09541b2436984aa0da21b1c25506c50ae612982b88963127425844b3893a12ca25ac49d0969098e127826284d3093c134456b8d1a15aa2f0c5cb0bc117762e585dc8d431a2c35048478d1e211a112c691044908ae348822a90931a3c42448458d1e2112426c68f109915c634685708adf1a342b745698d1a15a22b6c68d0ad9099e127826684c3093c130485d92de2172446c96f111921c64b78870916725d4459492992ea2552382c9610e09245e4b089168c0325c4300486792ee219a056c977015924564bb891490ef25ec43b48cd92f6233247bc8f712a1243e47b890e90e724c443948e992be23a2447c95f111d1ad64b986b490af25cc42b470592921c1235ac9410d69249e4a286b48c9f24b432748779252193a433c92b0c9d18064938600815b21dc056400b90ce002a42ec85d001550ee37f828184a20a02a1cc1c9044f1a4411354378c561a76345869c8bcf18c434185e6a6df073c119484b8d1e212a2d9c6930b654db631f936ca6cf10549b747138d2e4d9a1f3c71307cd09be01e826ea683096c9a0532584b24c929b0c25b26c14c5612d9314a6470974991530384b64c0a3cfc25b0f3d09de12b827684eb095c13a44c7893e131a266c49f09991f762e887dc830f174c0c3427184ae09c2139c25704e50a3612c828c8583096c16046a78d261a9a144c25905110a1e12c8286850b096414245ef8b9a17ba2f4c5cd0bd117b62e685ec8a4f128c29344c9893e1322265c49f099515e634a857889c7128427142c984b60b22161c25b05850b1e12d82c6858b096c162457b8d2a15ea2bbc6950aed15f634a857c8aff1a542bf510981ae44221bec25d06f90dfe12e837e86f709741bd52d983a64b6211bc697046d08c634b823084671a5c11942358d2e08d249dc63712754fee24393faa6a7096c9a9534d84b24d3298fc25b263d22061798880a5ab1a5c96a5435839a07eaa19c63d0e6220a211cc697047150c626c861ea85f0894325856aa85b135c2d285148d3718ac34581eb276a1a6aa15c51d0ac150a69ca8028a84f010404c542582c60282a11c69509ae187aa10c71909e9507e0fe820103424faa9cac6972729507627e861ea837121c0ed83eca6f310040e09378a833176c8384d838fe6360a49dc6930d0216ac35349098d16100449d43e987d22422a09c0cd027150163768732a7071a2c9c153f982120434014469f8d161a7a9fbc691037a089a9e4c25727913606670849a8fe7360442787f3088a35ea9d7c83510661b3a9cbc6590cda210a489c97112254dce9da81e4a6db073c11d809703f523664b788d8a59720c434784771016211a6cec6771062082c23e8d77a72e35be2fa85f3120d35ae34b84d70b4a4eba6b4c63528252e5e418868f27f12e4e07380288bbf172c2ef47f390a21fca5c7c34519bd283e0c79378935301fc09f493d8d224db2471c6630c3d2386454897111c65012442c9191109229633e93f68fe71fcc6ce485f8c6623823f9c7f310be18ac4278b9290bf337c42f8d810fe61134348893d114a35a45cb87f708260dac20481bd077a06249db48a59022113433b82050d2220dc238869f282a24cc4d48b8d12f61fdc209836b114a0eec1de8227009e06e413983ef0d6e1bcc144884300321a140d7493d90be36043f9893d172e35dc2349414927b19dc102869108e21a7ca0a8933171e25ec45292ca8fe736743f986231b02113449e8641109e35946b58d98927b1fdc3fa8d608fe7217c6c08d6f089a1fcc4278d65082a0dac49e892184ae0eea3f9c41503a619dc320869104461f7c3fb87f50fe6283c6b0937d0b961a7c0c4893526de07fc4bb824902aa058c04b80931242357426685dd094e357c41f855e9adf19dc10286911ade4dcc9655417809e06baa03c3bb280e0ef2431c00b1262218aa0ac677040a4ef634893bca82720046b5531984b64c62a08c6e70d9d503e0de81e88bd7173434285eaa58f1a4424192c6a81b172c0c485e0a8171efc0b85407809e09ca9edc69127b5240e30d81fa90bf214442f48879206221a9f2c40908062e3248cc97b12314f0e41b939c9adb) (ReplayFast.packedGroup 6 0x21d6042890f10e9477eaec91df073a4962aecc38d0716472a31dc63b048216caaebc7911091575626985890ad5574e3eb837aaba318cc34287f52751573e3ca84dd0aed1306341851d0b3a1da4260855aab9b141c3758047099956f632081a9275a56f42f653cf8c7a4f3a978c5e125e22292ae5c6290b121a7205bc181016e00a2ae4c325066a49eaae3c6290d453c163698f04ab8b16a41aa87caa91718a426985890f221a8ca458932a73317c42fe869d2732089aae1c9811306246c96d85690be21a72ae0c6350126069c0fd55bf85860b2405983108aa71f442a955bd9022074caddc82903fe56e602386eb0a0e132aadbc7470de60bec3bf55b585f2012c07a55b382aa058c2ae55b1831e2422ad7d5af24be48ec14e910aab5f56bc14882a9222d56be8988293250556b63428687128d565e2738e9ca21f443c153829b056643f2887d597055a0a548875597ab2e4402993d32701dd4a3e94782cf05be491a947d25305a64a3a8bed5ad22fa0b7c8b455ad85d60b9492955ab8782060c1bf55a9ab520b641759248ab5345dc169916aab4f05140af8578ab4b003c00f81aea55b003400c81aea4cf07bc04c524fa49e0b7c1739266a49f493c17692acab471bcc13954478c46511aad0c887127d567e066813eab3b1bdc138559b80963372accc74b0585565e1509232ab2b007c0da5593851e337aac8c6f304e1563e02481b4ab1b15b4ac5c6430d39562633a869ca76319d49d85587822a56160898028ab0702cc0775581809e014c2f45535aa6a5446a88869eaaff1174a0a5539aa7224d2a55c8a7019a19f4a55557ba75255ec9d5557da7564ea40c1957b80a206b2101c48304064b1aabcc0cd0b2204e2abbd2d52aea08e44b8866b09be15e2abac61b03b215e4ab9c525005155c62be857b0c3619ac11c4d598c6235628ffc31d23fd55be024804d0bd14fe6ab493f925fb55a411b823503b24bf2aa1c04b2a8555b6057811aaad718ac34f54fb8e3e23dc45d5439842608d28f8d4fb2871043e26f810f0af146f68f8838d237947c68e1839d23e155a610781d50465517e339945ea9d353a42585445841e5112ab3c1bd12ed253e38f808510e6253aab2c1c12a5d558e2b985c2aac307044bb555f808203baaaec5850a3615b2a2bc1d928ad136e0c78627040a136aaadc6370b721452507c67b0382283aaacc20527ed555e293866ea37b0e2c8de44db8392136ca1c5555a65221f2aa9c76f06215546aa882df05a60bac8b85551aaa2458c16c9240aaa30b3c172916084ef013c37b8276aa9f5534242847b1945553623f8473090232daaa5c1bd09b64fdaaa4c051128d551e322869e8a13212c9c8869c89f7142427d861e8e171c2c384861eaa8b19cc2f05539922a1502267c4cf08b547d68fa838f2a71550e379830504ed55060888230a43f07040f451f5a3ea487aa9fc4a70bbd54f621d9303086d54ee00782c4a3eb0e2c8fa5539873e47c2a9bc2fd03d954d63238645120d54ce15e86ceaa63135c2d18514aa5f06344bb5517831a545aa96c76d25bd54ae03d81e4836f1a1c3b6855a836306dc00881b0aa53164c0668966aa4f063c4bb55258c7a1cc428655238b6a05aa9b8c22726e21782a90c4b1121e002aa8fc04b01d9547605c8028aa3715cc2e245378e8e14daa8cc4851aed545e1fd81e8aa2b02cc1625513a5925446a428932aa1f4fa444a550d8b3a15eaa13c067284d542e2c985951b0954260238946aa0f128c3375505820e0892a81d2db2591540603f813ca74b12149d254ff8ce61a72a7ec11f12662542a7dd3992591080e101884aa9f31c1c37486cea70b1d3c05f82c491cb23949dc88ad12fe4e129e1c2132785505e1b593c3077a0eec0c09416a9ef083423e88311aed53d60258276a9e71bbca78c7410d9d53be3258540a9db040411254eb84e6003414454e9921e22eaa73c6f109955396108811304614b1e10292c6a9c7081411344e389c6187a23ac1c908e952cea598224a9c303fc11452eda5da1a7aa6fd2db0d3d53760e8809ca35304048d454db815e03b2a6cc1d30401535e26b8576a9ab19242a054d3a5b61a82a68c80d0fb9533e02684c8a99b18740fe54cb8cd61582a64c6f50999531e0808228a98b19cc311858f094e516aa61c10f0051517ea2f85e0a98313343788560a943528442152df8b3a4b7aa5fd3990d3952f61bb87dca977181c30d81fea9731be44a354b7923624e2a5ac1cf040152ce2fe856aa9631614a1754af89ae170aa56c4a50bbd52ae44f8220a9530334a4a54a7809a132aa3ed47d130152962d19470a947244c27853cd89ea13cc2ed93cca94319a42b1549f8d4a0932a4ec1030271526e07f822488eb083423a5499923622aaa06c7df2819525e02380410abd525633e889f122a0884325853ea92701240765491a6ee0792a47c51f0d9d522e48c938f29155236409836f0fb9522e2b494898c922112a43c64d108d521608f938f270b4e1496354838d9e520629187930aed51fe109836b27f610ec21b883b2681252e39b86d30e3e1d64494c929129551f648d856ca8f7084c11c5479803e06b2a3bc0b9263151d642b88b0a8e71e44425547189ae15e2a37c5210ab951b602384c8a8d71bbc41454698dde1df2979c51f0cdd07760ee92f2a8cf1214a0a5465837a081411252f5a5ea)))) (q (q (ReplayFast.packedGroup 6 0x4c168398c7f0d2a1a5c58d8f392076553c85a83311e523dca58dc69716361242839cc89160e0b2c1c086950d2e3cb49828309206241cc45d88f72bea41bc1988f67015e0484035832b201d57d634a86971a7e1d043ce93130f42419c3d3900f0df61b6438f9065065213bc7b38eef2be7050408e530598fe3cb464482cb05fa0e0483586df04c622e443988b102ee4c1482e55e980ce00a2982c3810d261a5c248848f0786106c215905506c600140038fbb0492091c091815503be020c7774c7f8cc2197c22e90db08760dac9828c7f090a341a63fd3050d2e31fa982c697090211fc64950dba1b6346424290db0d2e320286dc47b08f21a5c64950bf8666403caf083371ecd41ce12786130c2a185c302826504c225b4982803b20e6155c44d8f949ea30ccc19b900b269a3d8a78cc24f059609941308263006200ec36c86e30dbe57a47d383031e7a3b5478c95f31ea13e9e7868fa721b642fcaf9c5e52b9957be34a87a90f3957a686683031e89553e34a90438f661e72794c1450239354620882469a7f1a543d1879c96372c6c2474c89960e32247908fe70d261a5c7d7824902b6050c7f583171eb5343634b954e8ecf1d9c3674c89960e3c8417a8feb191257847ad8c87064a401a643c695190d322617a86950d2e32247ad811d02863eba644cfe3063a3faa643c74b2bdd2c2634a874b0e0e1e82583cb0705f257b4584841b190e1a546a286971926041c78a80b92bc21e7c792831f1e99321e58382f905f62c24686841b0c26185430b86970c0a321c23e848f1e6d321e34a86971912321c3c88f4d1a631ec43ce4c878d2a1a5c644865d0ca2321a686c41b0d2e1a4c64686951a7e35443c881071e9a3c5467ec0b90f3d2c2658382f92bd21a5430986930d2e18145848d511a7e323468982bd0f22041c7a68f150f420474383814902a23d1476a85151e8213bc6984b09960e57b417c82fb2bd233f45844c879e8215842c28c8699fb197c3308d0d08761a4c30b86970ca21814798904310860ecc1db8f2919f9410e693849908263cd2798c6970921343632f86970ca20eb4215836b10863ce46ab8c9109063412584cd0d1e623b5434a8d0f0d2e32045848151020e3c52584c6970d2a2c24095811d1e293cc634a869702c62c24afb8f15017257d2686c6951a1e19743288f410ac2343258ac2050cee0882583cb07162a57a4794c6950d261a5c123824903ee025c0b181611e6a3d0479684991a46347c2c48d1a962b2c1c58a8f2d1e5257a4330865f061a410c7988f35093257ccb00c6170c0a07fcaf84f31960e3d44794826d04d6198432f86510c0a0e941d8843f1e623c649d584211a22345c2ed8779128e3cf2afec417048d57ce1d5843f1e62108468450439daa3ca4330865f0c2e18141d983ad076e07fc79a843f1e623c640f1842116f92c565838f292bd2198432f8301162a10fc79884211a2e34de32f86930c2e1a5c328860510860ecc69ac3b719fb07fc1234b159daa197c30b86510c0a0eac1d683a51e32210c0ff8cfd1e692c1eaf486610cbe1a4c18282ff20862c1c69a8b151a6e10fc82a84211a252c5634b8693191a1a5469f8155162a04047b380af2be934d618282ff160e410caf486950cbe1a5c3288d352be60eb469b884302aa324458c81011a8557ce34a86610cbe10fc82a84212bee343c584815d01d24194686c5851a1934de777865f0c2e194430283ab075a0e947ca884320b207fc67e4d3585fe2c1caf486950d2e3d9c0a1811c99fb078c5c44cfb926653fa583d5e92bfa580c5838d369637198432f9600960f34d45838b1b19f61a4c34b96052c121a54330865f0c2a1a4c3028cfd161e57cc20986752c0e17042e1873110520eb4a7b843f1611581e34a86971eef04747bb56059a6a2c1c34a8b110286104c7b784991a3d34d658d8cfb0d2a184c30281c9090608ac455811f123624ccb059607162234d40aa815d02863ddc2c78d412c0a34b2b05c6930d2e58260748248ac0f33f458795f30cea146c34e85f10ad533f6309860502aa05740a18f770b12161469596051a712c6e34a8d451636057407481432c0e34f267dc6950d2e322457f815d01d2050cb038c86960f1a545838cfd02ba03a40a18cfb2c0f16147bb4d37ac0657f4af486950c261a4c3028d3f162a05540ae80e9028634dc7bb85831a623534b02c7310a29580eaf481232bf156f620987fd2b7953fe31194feac030dac21f55ff8fee210aafec317208557de34a86971902040468755ef8e221e82821c3052bd21a5434986972bde57c412495f702ba03a481b90430932348c68f85851a3957ee18e900aabf31a4c34b8248abef198432f86970ca20e941d98411087e210c246903b092e349a461c71f11ee230aafac063023157ce34a8693162a2c442c28b0eabe31a4c34b8246abdf57b481882ff1e5157b617982f91e5957ae03583eeabd33c7417c82ff1f6e3eec18c8fdb1f760c5c1898f571f66579e3889324abcb00dc13055e18d2a1a5caf055e38d2a1a5c18a8321209a3e0caf0c0b900d604821e8c3d1212e41641538ff287a30f4483382ab1fd50f4615182b11ffd0f3e1e885ff079d577e038806b0af1576e3a382f726814cae36f95db26561d62aeec6fd0db253ecaed479b8e821c443d3879aabb700dc96055d98a022592356c6a90d59) (q (ReplayFast.packedGroup 6 0x320c58595f90202305244dc6291cd50ed6330865f076a57e444d8f3108763f7c6444ca388e211ac2328ca2991304840618a0b060e0c4498a90db10b6322482e4fdf8d2a0d540b3814f21b61e7485a90ab1ee6159c6a0489b8d260ed434b8d5111353efeaaa80d49137185430b83ed0d2e0ed43498d5111353c46458817706c9226e58d83b51416185430b83b907760fbc64395f91416048406182cb1e220c447b58f910f7a1dc43db889b1fbe12647f99093212e3efc8474fdf9fd6419483390611f7f139caee4f918d2620fc42a4f1185ee343e1aa8eea876b282c09082cb0c2a185c7d78fbf076a3f0c24a84991f8e3eec79883ef16360bdc6438fd71dd63f6c39b8bf38f924cac29a8fce876b0e04165812114163ebcaf288b7266e223c4588177006e2fcc1da8fdf0dc61f443f04c15823a3d5a5f9c3811f12087c0bc819b032e189c1c086930d2e303c5f98c150ce63c44a8883629417198432f86971a1e282c1d2843b1eef104c2484a0b9a1e198432f8a0b163610f278ccfbb09323f0a505cf771e32343c13582570cbe194417982fb0576210c7c8903f07560dc421592c3260a282c01453058d26185c34b8605048e092404681fea5873eec24b8fc6a07f198432f86150c2e1a5c21d83ef09213e4632f8f771a1e0af413682570c2a18147c887dd28123e9e144801d0d9d3e4630a860506d650241434f779e32343c20d812105960e04330865f0c2a185c34b83b3075a0edc21f843b05e612441e183ef2bc2321c7b586930d2e3ddc82a8fbb1f2a3d9c0bc8363049200d410f80a711ba048c29d80d49eef12641928f6e9ed741bc24c909e9e33343c34a86610cbe185430b8697190634a468f8f1907660eb421f843b0922041c3c883ef2bc2321c7c14f19980a343c330865f0ca23c647b583a5087e0bec4218d269ed71a4c69186510c0a4eac69086230cee1a5c6418d29077a0daca888cf89e3327fc34a8d1f1a521a5c6418d0f04da095c330865f0c2a185c1d883ab087e10ec3ee82bd09221b3c1f781070f2257843888f829a270a0c1f74d0f9a1e34243498d231a521a5c6418d9d1809343e30a86170d2e343c68988d1088a2fcc78883b107560fb2788c6930c0a303c60a94f70cea19cc6098c09181a20049d64d139a1e111434b8bf3182a4e046004d0fa1b6300c34a8d0f0d2e32043498d13282a08145be8d171ad234449648933023e041c1144477890611dc6574c89a0360c747b94c7f864a0c7c7b995e1203511e623c847b19812c1e0338711051125b634a869702960472468c697091d0bf634b846f08da118465b412199122c1c16583810d2a31fc19e8f1912da00c413088bb11ee048417e83111e9a1d1c69f8f450db21e743d087a70df63d8c7a042fd98fe3c644b686950d2e0bf4091812b1eee04746988f8285fb0b2c63f8f1912da0e04644803104c222cc4688b0702423c441a98c930e961a543d086fb161202cc3cf8c8707020b2c0188261117623dc17e4f6389de1c7a17ec2fd0c2a185c34b8f63092210ac20983ee99271a5c237846d19253d8e858903f215d3c461658c7f1e3225b41c08c890062098445988d11e220d4a775c65f0d2619447754f118d261a5c24b84991fb642d484f8d5109213baeaff885482430cf418483070d2a1a5c7b180af0242047403581431f660c4c7db496d9e3231fc19e8b070d2a1a5c4b68309060e3d8c0578f1102423bac03583131dcd3d8e34a8f6b26263e447b183131ebd3e4618b95fa9ed7413418b8f829e231a5434b95f292db3c6463f896d05fa3d3476a86950d2e4c4c792831d1e2a02e47c8496d9e3231fc19e8c89160e0b2c1c08311016625b445888bb116622f40bb88f711a23dac7888fa71f060c74190902b216a4b0c34a869706a603fc65cc10319714b0e34b849909220f6c84f4f6b81661a5434b8c871ed63b9c18e8ed9023a050c76f4f6b8f3e1d2c34a87a10df6321c5848fa71ed6409c811903f8dbe1c727b5c41b07020c7418d8f7308563dac81f8281000e0d8a81fc6972bed3e9e34a86971f23018c0904f1998fe322416583811e323e4481f82fd2bea4b0a4b6c24f04ca0984131896d00761b6436f8fa6a58702cc1c0831f064a0c8c98296031db23dfc02086df0e6e0d4c13181231176232c9618758ac071a5434b811d2bc2050477355f585fa0e047c882cb0d2a1a5c18f832506464c14afa811d02460d4aafac03104c222ec46586950d263dfc36f873706a61d640918f770a5217042e184e50f8641cc7bd53058d2e4c147af8f73093212441ed8f6ea60b1a5434b811d028657847d94f778d2a1a5c09181371eed40fe63f903f1e3141ce36c86fd29f6098a828c6fd0e3d40fe34a869706320c7c192900b1ec601ac05781209f23093c16588d3265209941308263006200ec36886d90dc61b7c7d382fd063240fc7c890510aae1794aa44fa79f4e433278ccc7f067a2c1c183831f064a3c94af08f1498ff322458382cb0702184c30a86930c2e1a5c3028c7f20e63c6445888bb117a232c98282f705ea3d2479b86df2bea3c946438f4d0e6e12441f083db07720eecb0187f710a9580e7a4865d0ca21f243ac8f410ac214c444d8f3cabeb0bd434b95f51e2a017c19a8f4d16123d14a1d95f787861242afac2f50d2a1a5c05c811d02420d5402b84910f3a0f0c7a687010501) (ReplayFast.packedGroup 6 0x404e090835695e704847dd812715e61fcc590500f9f5e3ecc1488fc29a1f343c78482a51ffd343e1538d0e9e0700d47814eefa01e404c7f582a91ddd404e15782a31dc5403e82c8ff3054a3bda805c50b01393efe7df82689fdf0524afc4d3f9a7e1eac7754fa79fd63bbc15690669e231c341464f0da59e210a686c1011ead0dbe34b836e98ff11f46fc4b09961241647f58291201d2c265848fe30546405a584c297051e3fca4b6c7d102f20d9a3e6c70d0927019c146436faa9a343417e8e108243048434b896d06de124c14382850f9a1c3403384912c31124e63f8493074a0dbc4b681210d2e1244330865f08763c3480d829b063e0c4c85790b5161240ea786c697063655346869013083a3812249c36f12da0cf409084932c1a0c8c18d83150f9a405c815900b05622c2481147cd8646588caf144939e620dbe4b68121068a0dbc2088f1086df3c341e18c7f04da09ac12b896d02420b2c1c0869706de123c58d8e6b08360aec15e8c8708aa23bc46c8fef05063e9c3e6849306ca1fc4b1390849fdf0a24362870d005205cc1b19077056241fa1b7c6150c2e58241f6847906de422c15882af215e3bec9ae95fe9e233c3463f86610cbe0e941ed843b2be25882786c4131de7185430b83f107de32be7358b1a98ff04844b6833d2bee104c090896d067a31fc9898697195e0a3c81584910646406a657c12112da31fc19e9313217d31fe63f8287050a1c340338caf1ffe343e1598ee2995f0a9c15295f298ff0cf4afb83db2c1211e47fb82a7054a32ba4b6c2cb0702185430b8c7f12da343c58d8e6b07de321c7799059213e0bcc17b82f51fe6426c79a86df0e6e00dc9a882689de7343c58d896d0c2e185463f8e6b07de321c12d8697091e0af415d841b05960e04779826b04da0bcc17d905520de41ac78682891f4e124c1db93051f753c361e186c50e1a0a0c014906702e625241b188d912ad3bce7798d0f163625b430b861518fe39ac1f78c8704b61a5c24782bd0576106c1e1812105960e04afb83b907763fbc80382f720061fb478686c50e1a0a0cb038fff00862524014895302e605dc1b14f0d85123e9c03386e92c0d3bce4b686170c2a31fc6878b1b1cd60fbc12d8697091e0af415d841b07860484165838104be0aac15495f707720eec17b82f5219a581c7868ef31daa1c3437486df006e3e9c13487cd1e214336033804305121b143868029219a3d1483f81730dbe00dc1b1935704d1343e4b68c7f0242185430b96092bda0fc423c908b1fee0aac1548cafa15e502477d496d98fe048416583810cc2197c34b8491195e57b4b058479083610f417b82f51a1e1154b0788ef265225b47f9909b1e6a1b7c01b826892db585c7ad896d2bc23b8c14e8fe2ac2f0a4415582a92be63d7c4b68ee69a1f12546878fc2ac17422c7fb829105560aa4b0555ed995e198432f82f3060210f423c8d0f1f8d32be63f81210cc2197c32895f720b24174b0b82fb2bda125423c843b075a0eac4218f95043e315263fc1210cc2197c34b8caf0826124482e961708f210ec1d2931318fe41ba657c695208632bab10c4791f8d32be34a8697195e0d5408e96211f0658a4b0790b4ac53588465787c521a2048434b849116360f6c179902b052a401ab13c6952c4b3a643c88e84ac431a5c65783551eee57e434b86952c41585619b8f56995f0484330865f2c223bac18082f70826209421e84791fee42bc14a82ad2c2a554c77d44798d2e0bf423c8caeac471c441435621823a3d5c19b8fc6ac3f116c06a961d8a7623cab0dc06b0509124e32f86150d2e52343ee83730925586677d82b3215d5856330865f087a402cb0a901aac2f4174330865f206210f4b0ac41f195f0bf434b8caf090a391ab09d613201e3bbc1498feaac27584c14782991dc5584e77382a51fc5584634b8f76ac1f1a5cb07846f08f612142408caf2c123292b07c6972c1e330417e84672c1232b2b07c69508da041c743560da0ba422c14b82af0562582eaf9901aac13198432f939cac0f581c15a82a91ffd581e78482ab1dc55816021809cabf70aac15495faac071f2c0b181feabff1c347d355fb9dbe50247e955f787a257fcafd905905220aa4afb55ff87a23fac7f98297055e3f8ca048ee2abf70a3c15182a5202e502477b55f787a2403ca048eeeabeb019c14455f3850e0a1438680671e11554e0338284a813019c9c0c70d05114c4e98983091612321c99553138d2a34fc989932ba6564e047f182a720454e0614d828f1ffd4cae7f59067052a403a86dc6950d2e350c0838c90a17f3f8c18f90069927049c1a94c898f22350260ac12500b2020a505c331216911d610f8c12876b202c23a4121982a0ed4505812101861a4c34b8c89060e39ac649905d25861264afe908aa11f125c24a90589cd71a5c215848e9913322458d8e6a9fbf12547e14e6b8cc2197c21e90db20c23f7c7e34c8985ee3224687cd0f2bf1322617b8a0b02420b2c34a8faf17e6410c7ed4bf39fae1cdc5f98eea98ff31fc19190be98ff31fc82e4c158d2a347c34b8c83141604840618107211e32241888e6b2bf23052847c697190634a42428a0b0242030c1838b1b1cd64186afc8fc699130bdc5058121018641821daca0b0242030c1da8c891cd6418669295531a4d39ae1aa8d2499130ed434a8d1f0d2e))) (q (ReplayFast.packedGroup 6 0x337a17ec697091e0bf2796d0650932424a3e7c6150c0a1e943e74eeb8f8a3baa1e8c3d1009609cc37b906686df0dbc7968fff0522408a796c29f05563f8a1b7d017212e0a547f942fd85fa11e4779836f04393bee37b827285fb3cb410e812105fa3cdc7e395f103ee07c477d8f9d1ece3fdc15282ad20ba42bc0ad87c506bd3d9e090865f0ca218140258d8b076609cc9d490a7216e1bcc2ed88431b353cde79b90b126a640ec1698ff71e8b012cad14f3785b60bb481d8ff701660b1c0258f318d7209ca796c12119be113c2218c029e2b188ca884ef3a11e413269bcd371f5d35e605982c09a6f3eec1668fb697eb4e7c4144beb8dda2c26025827291a311c45f5448d882612321b7d06102b63f1a171cfaf1fae0b8c7dd421d843a0dbc5848ed91a6e2c245fa88d106de35e484782e520b935e6330865f0d2e35fc7f78ef32c0134de584836f1e612c265fa88d106de0874afc814f1e2a3dbc24a82eb1ee62c247ad4bf59f6623461b7821d17ea34dc7ab8fc70c2a185c34b88d109220dac1f795e1163534de5fa836f043a35e476c8fef2c024134330865f0d2e34dc779c3ab11a210fcaf08ef3092134de7f781211a6d3b667b784991ecd35e6afc8bf506de0874090814f02c23dcc7b78ed916123d6c1548cde97eb0dbc10e8d79211e2fd4afc4d7986de3f7a5fac14f092a3dba1b7c21d0d261a5c1b795fd1ead0dbe090961120aa0dbc2088bf52c120bf25f9cbf31e392fd630986150d26185c34b86051f8e3cdc7fb8f4520b2092a1b7d0552c220484330865f0d2e0dbc21e843b2bc20e9c6bc8f1d1f5e3e247e382eb17e935e61d381210d2e57e40a7901b092e3cb47ca8d7917eb087c5fa501b8c26185430b86051e6e3fdc80d905d1af2564a1b7d0552c22048430986150c2e18141b78fc71e6e3fdc7a295f920b30bac77d814f20ba0a9466f5055ac22198432f86930d2e0e9421d905506de57f47e35055ac22197c33083a508761a4c34b8411048e588281bc3db0921404e38682869f231f441b44f458d261a5c0fb814904953cd6248843a9aff35e479682df1e4135e617582e51fd52bce15382e119bd087610e8af31a6b1a4c34b95fc995f005c1624c958e1a0f6c1434b098cc2197cafc81612c020eac468843f110240fa32ec6ed1e9908765798caf0cba03e40908d35043a095c3798b090f6e3d347c896010756501a584c6f302423d3430a86052c020edc41447cf9f2220a210ec0f915e619746578d351e620484584905905ca3d147f9803720b20b9422e812107021a4c34b8d3f0f6e3dac7c883bb21461b8c13488b711724cdc29d83310fc21f9c4a690370f9e19ec222821d085635fc6bc8d7719292c2607c865d195e34d4798812109323fac1758b091e6a3d161e88cde9e6b1a5c3db8f9107760f842484b0982422c2466f4d359e6234d47a24f319e6a12647964d359dd657e40908d3520263bacafc86150d26185c34b860520ce0eb41db83ef091a091c79296029a6b3bacafc81210d26185c34b86051e620f8480990550f96058c69a90678c2a181441450558d2e3c9424750138f861bb40b58f4d808a09ca7a2cf41024257dc66f4f258cbe198421f8c87207d34de7778cde995f197409086610cbe34dc79295f902c232bc468843f207e22041dd883f1dd61f1477b8cdf1e830bac8334f3d86d61242792c69310aa41543e295f902c241dc86d8ef7ac0e3bdc7f94d378d2a184c34986051e6a34dc42a90130f661f147a08f4d1e8a159cafc81611daa145415a84ef1a5934de79281211a6e3c8466f82ed18323d2269bd5f902ce3d040b08ed502421a5430986150c0a34dc41f88291a7e3d346c585671e7a143c2748d2c9e4b3cd4afc81611daa0aa414e8f211e4a220458d465d8cba3ce424a8f348cbb1974847865d209b417424c908a9ea33d4445c4fc38a6a307a32ec65d2bf13d4643980829def3bdc15690968cbb3f0c0b3816102460e0432e825f006e3d44b0790ab21163bec857960700b213bcaf2808510e622e27a8c0a71a7e1f14775881d0dce00dc0918121070241fc3718269116222dc45c88c5266e14ec3f080d901aa1ac4294844505721dfc3a3904d1ea240ea83fd0b7092a428a32ecfc302ce0584090865d0c261854328860520fe1efc7c888290dce42146c5850f0aba1ccc360877ea10b3fdc24a8ff2a0ff05840908eeb1f961f1466f90772c0e3fca83bc6930c2e1a5c3028d349f87059c0b086930c2e1a5c30282eb1f863f2c69a906785e2400a7e5c65f0ca2210c82a4fc38242197432887bf05b23f2c24a8ff71f8640ea7e5c65d0ca240dc7f98fc3ab6e362c2ae4af395e63ece78e906702420bc47eb8c198f7e0d625f9c2eb1f5d2bce579906701f21a5c5f984130922583c7e34bf597ea11a460c4bf39e3a1a5c7e18fb3092a3f1c58d8e6b091e40fc4408c871f5e0eec7ed883f2bf62fca7d9c1210cba1a4c328885520263ecc82a8fcb02d215843fd87fd2a1141be2ed8c70a0cf1a5c78c8f772585415630a86930c0a21543e28828a0271a4c3e488549f671a4c3df885495e73c747d98fdb20263eec1728af2a02704848734fb39e3a404c17582e505b23ebc7dd8fb711020cd47d950139e3a404c579502b843e176c6104fcb9f963c7432e86130ca218143e287bf0f923f4c2868fd70ac63f3c27385391b09) (q (ReplayFast.packedGroup 6 0x3dbe28a850f0dd6251a4e9c063008202724e8cf6f1eda187a33cc5cb0cf2219a4e1c9d113a600a2045c9c7138600a2044c0890002022a80bc3c107721f5c1bf50078b4a51c2801c6070d4d3ffe2d386a70c0e182c2bc8ff78cd608c2656c6792a7d117e22f846519593fce12c95fe9fdf0a9c8394ee79dce584a7f5c6772a213f9e0e095168eff1d1c3bf447788d611da7f1c04324cd3f7e339944699071bd46414fdb816656d27ebc04519b93f4e05c82c084cb121c9e1424f849e0992498c03912613f3e311867328b509de1db82769f9715f42bd84df2ae524be2e6892e8ad3162426985689f6f084c34b88370d0e19ba7d7c21304613e9e11d81cf04024e549f54f838a3657527b9c46108e6290a7b5d221092a125c9094f6785120fba7afc62f0cfe4ea27a4c4a30d96128436285a71e913c262d78f089e931e642bb4f418f3215fa77dc5bb1e1124b68878efb125a48ec15291169e7311f479bc8471e6317fc11341b78b6a06da796c25f05da56a2217c42f0cdd3ca6adf83089dc719ec7714f2588fa531a790c59d036d2aa62c08ef7036e2a7655485850b1e2a72554caa90b122a6a0dbc49f094606da78ec6750b0a146ca9c94fe9e33245c49c4f09893e128404b863f0a1d3bee887912924a60a4c93e4ef7893e1284a924ef38c6617a2777c6410b9e128440881d30c3d3bae0c8818d13a53b8e0ca820526e11dfe17b877e9db32a042538a849cd72ad455384a7158d250605989409aa3042c29285789a6b168c99d4c838bca13325f9d38316374e449654a0b915e2614a3947d98c8a19349de448d8c9635da23cc479059e0b7c7f344799fd60b4c818437986f20b7c176906a86f33fac173900285c70134378837882430b8c090821d183611e46bf848d1fd60b4c17690311ef641aa246c2e30242087460d84791afe123416782e71fce3dec801448d8242087416f8c1a88f3048423c87d9141609cc35c8121043a306c17182c5016634d42464a0b82421f6410e8c1b05c61a4c34b804b2bfa12323ecc121043a306c17187d904e6012c02780452c0212367dd82e51e3911e60908479091a09cc3ecc6f70dda419a246c4790242087460d804f008a58043ec44798242087460d86610cbe0e9421f848d08f2282a246c65f074a198421f869709191f667db82d90fb1282e330865f207610f479b82d91e711f667db82db05a63ebc78e8f451fad1f3e03a813e85c71f3c330865f05c6117421e84788f9f1f6434a86970f9e3dcc08e814f1f8d1f6617187cf2076553c50547cf85c62c6a30ac70d0dda53aa17ecf3105890b8e171812105fa18549b087cf1f8e58547ed461585fa048410e8c1b05c6198432f87d908760dcc6418747058a008caf78d510f762fcc3a3825b0c26185444086f30e2e1b3a6a8c12106b1320e090821d1836302c1d283ad1f951f66090821d183611e41618f390e8e0bc485842fd82420d64afc815b0242087460d82e319060bf44408c0b0fb21d1cb0482c5002e0a12641c6950d2e053c68f8c831a52041c2428f7285fb048410e8c1b05c6198432f835702b6058417e8c8708760e941d59600990f0b04161800f1e610bf660587bb1dc50b8e349869705c6123c2488e6b05fa354481f42fd85c639ac34b848f0242087460d95e11102321c7ce95f902b60584605835905fa1eec77b42fd8d2a1a5c68f8c831a52041c3c88f8285c7087409082fd11020b8c1e88c1a85c70bf44408121043a1d1c16280b305c534fe6d287911b29332607f81031991302e7a08f2105da3d2217ec697091e39ac17e47cf8d2a1a5c79442fd8d2e1244209903e85c72fcc60d421d85c60bf478c821d024230647e58c0b05c60bf478c8121043a1f3c60c8eeb1e123bda3e7c2e305fa3c640908c1905c60bf478c821d02423f2c3e78c0b80963bea3e7ccdf07a33f5c1768fae85fb57e4090821d02aa05747b382e31e5a050c76c82fd1ed6159c3e78eef17d60f423e7c69519be113c60542fd85c63d9c77982fd043a04847928d3f0f9e10ac1e8906719be0eb47af8ff309323faa7cac25d04b610fa7bdc0b32a6d3d9e10e815b2bf13d7e16982ed20913b7e3a886ce85c70b8c10e81211dbe056c1ab4edf85c608740908edf1e13055c1ab4edf9ece0b8c10e812106b20d5c091815f028a415477387c50f7e1ecc7848edf1fc63d6c19a90069dbf184c302851507021b7c7e78edf0062099c45c88731ebe13bc8118f7b066a43427afc6950d2e32146968085020e016c7af4f09a04e435c19a8f7e9dcf1f14771cee71fc63ffc1508ee29dcf3e5477382951e113e5614982ad20453d9e17e81210cc2197c34b841309220a1c14286c1002e0b1421e4d3782ae509a687c06701310b8e10e81210c2618147b384170826343c4128f95109e0b8c0208067013e026414681590d6e1b04388850d0f96155c3c142e39a1e105c20988251f2a3d9c82a812119be184c30295f11f760b8c69b8fd31dbe0d3c3de95e11f9e14540b784ef1619343e7b390550826554c4128d0f1f4d3ece36082c49f3b198432f8697206e10ea7b3cf6708260bf4330865f0d2e209499583a51e693d9e209841707ea3e544278f669f2b1a4c34b8d03170e35346478d55038218ac238880b2a693e2624d8ce110953d9e34986971ece32446ab8d4f171211c431581bd12ea126a7b3c1210682) (ReplayFast.packedGroup 6 0x59760e4965ca74b1634b3a8cfa996f047c65b93a4a93311a42388e2ca1af04042c6966f0d46191c32185f10452526486b4cb781fe32dab3ed4851a5d59ee269958aacf31cac4145677ab9a011c26686f510514dd62389374aceb1634a245673845208ac32685f8ace31654ae3566f8b1a1a84a248932acdb1f0c3db855eacd71dc42d6856089b31ca426c850cacd310141fd8e0e94271634080862912a2134c499958b1232284ab33c9331e63047c9c7884910961934798497588e223e447f8975271e4b6caa385f8accb0c3487d8306a74b4e3c08f84850bf24e92697c9330d412c4e589807d1a5d598e2e985d106f559861fe849aacbf041c71046b58d6a1f822b5d4b70ad5584e2008960a1271474849556bac2639baa26c07b289922b696d88ad2ad6191c9fb49078c5606f4241880b2a221f643238906acbb202c483565b8c664eb2a9bc7310a21534ea698982a89b10040f5483b90761e4ca2654499232047c080822b045217f4a24544d8d2a14742ce9537289959661a48b2aaca704143c58926a86b03fca1a472d8e5a594a078c04b01e1595e2d48fca827b0d1c09e565587ea0fb2b29c7270d9d541e2e79506a66f4cdc4995651966e1634734564bac9639bab27c5630abe14742e2564d8b2a162459d564b8b2a2cfa9b1c76d26c5061e1ba8186a0cb097483256498a3a15eab23c7791085591633985dcac87174c2e8837eac831474a9b857eac7f1634710563d80ea07faa86c51d2a1918de2e686950a3a1674ae78636a7eb1a549fa563b898617a296fc6950a3a1674ae792df0ed21d7c9ea5639820e2d22a1bc59500fa50dab1bc07f09e558d628e859929ad562e455811f123624ccac5856aac671a54ae793d48c6f130431b53d58d9e4c049ea56318c8e1a72a59c51b020252caac6c8ab023e246c499958cac5f16b428a562d89ba2552b15c6490ad14f8634393e0a9471624a5195caa5db19dc9768b14a7a318440e893d0a16319d485856298f1a249ab13c449183517860c785e0ac43004c01281acac3320049705617831e53122f7d3ab0bde18c44b256158a3a043ab09c5891d0558463788946ac1f013c0da4c8380a2320ab06c8ff25b6571aa07c4a718794186aa5940f0c8e41829f3c17727cd25664788958a4231264908544f8bd2513c9d5560b89a6571c49989192961537ea6f88fea60b013c66e52d3a91a4b4c4214bb9a60a2ee2818c19f2061015631f81a700a958264808c96994711c4651560785be3fbab01c7ef297958065b495ff889a2e7aa61c1bd298557f63b88355062157ee34a851d0982573c980866f021e21aa9edc4850451238637886ef275111fe0e4847f11c24f6aafcc049035d4efe2cf93be8efb1b343be55f389861572af8c5af096e1572af7c7bf0f0157b60318028abc718fc2d78514abc316d40b855d5989a0ed462155bf837a07245d855b5a59231c2ad5cc7118ba129c63253c39c964f0c72755a3863e212a818c21520615306a60855cab270d245a954cf8a9a533aac4c469039224f2ac0c3451a2d1ad635a896285fb012c05982f905f955ce1a28c12aadf165409e554f8b6a157a436c86d0eb1553635e8028a7e312449f855498b6a05b2a9fc6d904d116c634085b10d4d045e035811680ab12fc985956f2b020152a9cc345182154de306866eaa6b12dc318913b011e143aa92c4b70a21400e340859b20065132a8bc349164954262dc8784a9d721ac33754a3a94624daa6ac44d189953360838f82a98f11b411454c3840a11b4113544b8b0a512a63fc48318fd52e68489057025e3db2a57c815286103c617c80f0a8b71bc4263542792ca509c26554478e9e149aa1fc58725d550d61a4813a8c6f4c0433745a18c6e135c2d0850ea277128489d54278de20c229d0c591274121be37886e70a192186430886ea787129c72b48fd91fa126a719c47108d238ca9dec3451a993cf621f8f3d087913862708716a7231ffc3ba8842a6e31694973535d89be01ca9abc04b213d4d4e1ce9262a6a3198c2bf50e78d6e439a7a0c6c509421b2c2518f40a67715fc3d8857895db2e0c03f8aeca66f4e3c425531380a652e2982c4a717751806300864ea5eb0ec4961c04f04e94a86ad583baa4cf060c1be5223850a0a1c910c06f11ad471e05f82c8a36b095c12d8306a3670e3495046098c12182c1f7510f89fe50fa87dc6f304e9439e360877aa1b71f5441e50d7820215aa868c063013142de85b9222a19b1bdc85fc2ff161142de8e381e321f525764ae8452a16b0f841bf43e58dea01344a343e387ca0f8c30f46058c0a19ba858c51b0b0a1e44ae1884aa15f1614ac440f1816603c2085c10b298542ae15d843ca14f16047e550a38d76144284fc6f704e9425e2d4857aa127137c2bf492f8d2a135c497508f89b21c5a3b0c7610d9d422e2c28e82a10b293c5298028a0ff144ca578510a0ef1bc4aa450738b1e129c97a869ca0d715ec2bf84d70b8d419e2c99588a0cb095c1dc5061a76a55aa65bc64d0451328e23484631c09117e651845f196d4166a4c856aa0ab1914a6a504da4aa0b4c9485049a3660b4c8da503f8942173c30f4c57a06e161462b40df81be0394014503b8c6a0684a1a50378b06163c634503186e2061e0e68186a04f180c30881fca0471824a66501b84ba09641f749038c0e240a22fc46308bd))))) (q (q (q (ReplayFast.packedGroup 6 0x24d42388933023e538c0e381c303723cc43c3954501f224546ce8e01206219dc6bb882d105e19245278a5114a6293420b87f72cbe4b843a9848d01a23c747e58e210b0a594c256853c9e3b105c3208093034a07fa246ce0d1c6e11c46208e351ad238a49648933023e538c0dc954501f224d448a8d9d1c0240c433b848d1e3a163c04981a525f2384ab2fc0f90caa15ecb2f49a990a238d21a6c34d13515c5607f93daae271ff49ff571198825a04ae8885f1c325c3e252818929515c362c9963f25d23862b85c18911495c263858732a967073c11d939529664faab83c4451c015c1606580cd1ae63864620844d043e38d46d796d31ad21f7ca5e8e28ae075ac435057018186310406580cd1ae638643bc86870abe210c25287df238d50d62228c40a62f538498b9434a9c311b4a7050a788de42c278ed2c912663cc43c38935122a19cc5278a531e3a12348538e20891b150482a848c91fb226447e56ff8c7a508aaf8c07b1a0554d6b7e866b0cb216bc6ac95f100aa0604b4880e12a6a4ff2b7ec66b0cb216bc25d96fcadf7310433b866b1ad63884b7d869eadfb039c2ae56fb84263804499938f1c6e11ec3c8883110995286343877929415be631e8514adef15cc3ce52c38dee4b0a94cc61f09fa0802357c6af0501447694c84eb223949a62759268adeb1a0c25b855aa9df0334a778966ade707340cf96c4ade355441838c1aaddf10240c7808128dd4dce9b9869eaddb04940f35589840a5622b75c52102355ba62e8837cadcf073c11856e5808207eab71c0bb02355b8699780daadbf074497d56ddadba47ba7dfc2ef0dbe3efab6ed20105aa45529e8c1cd27a15b6e3e4835aa71b121c9c647098e121c2c28196d98c661332a2cc15b028a08c2771c627037a08140ca954b072e3b8a9a9c1cf04023e9c0a59458a4b3084411851cba3960e849a9439f873e4962b6bc38f24c542ae0488095005221ac85556d58f26535a851c5bb0e62428c49656d38d0e1de497054d18d9e4c043f6837329a14d169a29222ada3073c11e8faea8fb1e44081947d10895b3e9b392d9008606d2b66c6b70e1a200c41456cb836a07fa5a6c403192d2d2e5a5884f169915c62fd8570ad934bcc367538b90224e2ab63c07105115b1620b939aa90f5a84499497591f225d44b9938f0be6521a97bc1d101224bda106c20d1e7224cab13c7690d9d528e31484d329454c2e985944e81d7038c07580289dbf1114b134b458b9e174433186651dbd2c4e37087e695db2bb4589808100f62d12576caed17a15b0e37584cca67b14c427484b08fcf176c899933d0fcd5b062b385969f8f057c0794fc59f8e3f1430f534587ba4d12a29c7390571486e3b8855ea3ff514c24851a7a34e486c8ff91aaa34f469c192833523f1469e8d3831f2345496e00b800f0139478692d839d073e0e2c8f0525bad820e341d0925aad8347241c791ccad7f005c0078098ab5311146be5161ab520bc416d916086cf1f441b342678db2099ab5ec29104cd487e1ff921ea7bf18b49ef56bb8c7e44ec01480910a1d5a9e08885a92d4d5376031956ca9670534a48c20f046151bea4886249fff246408f82052965169e2d38ffea0b3041c236822927324162432c1d1047604341184055812e18fc34184b71ab216bc02a850f034244ec070946e8fcb07f4a6e81f8833305e42ed87d1033221943f2419782f2065ab5cc6f5294d5ade33986750cee317a9b4d2ed0bea4da2b5ac67d1d594da6102936916295ace35d82750dda144ab58d5a102755abe87d830d19b902de10081fd00c6010c05b554d84ae553413a56ad808a5aae3768274ad53174c2e681b4ad4f073c9ca823102de083c9f552c3876e4b0ab52c6d30dfe3d8ab51c1f7013145ae05c82c8a2c745ac8b141e18c5a17f40f084f2a7ff18d49ff419b843e066a958c74d058d498e931925b07264ac2931c3830716498ab50c919271e5a3219dc27b06754c6698c969f802e0a2206ac035043e0352b4ec3b3213d5a6e05380d8ad33493492f829b24695a5e10f8c1ea2d70b7c17682eb22fd458e8b582e705e2458a8b5d25505ca45aa271c8d709c55a5640583d4ad271d341614da38cea164c35048858a36161c081856d110a368ab48c18103595a3e2e685d110055a362b7856d0bf652227ffc1111ffe08fc32a86590af25a2e30d82309f131e4423783491f115a2618f849aad0f08ac11485fd0bfe192c326857127c62132b42c9332a015a0e364837cace710ac3cf51e58246592c74851cba3ca0e7c8e55645882e25e64bc820f1f4d58c63a39340ab1b063caa5558b8cee1a7aaa2c4712a8955d65208d6f83a6204420a901a841b08344188d6f0d4555169c7811f2ce5540611582290bea58c2a24c3512a01435e455958d123617c42b74d838b1a512449990d699471fe43198d8288bf328c22f4fff847e3ffaa5ec6232a89061e10a8186a38f188cb224cad902652f2312c6251959274e0a089d2a24f1d3c8e34eff87c210ac77f912705914f3631693cca5e319ec97852ef85b24bba792c1d52ae911f623e820d0202163479293992b1559ee3148595020259eab40c7f50bcd1f5e1d687d7100559fe4998cb7890a32da79cc20d271e047c4188f38accf11c496487912ccd20ee28e88371f2a20ea96fc71126bd20ee3b6859d10764b7c42186f52c65) (ReplayFast.packedGroup 6 0x507c4998935023e227c112812500f2088471481890c624eac3428e3482732cac0688baf025201f470980750176002c65487df02723864121893a8273310410280d1175e033409c8e29031e189c4b78079094a22742d08fff1c4104e662080cd0cfa08140688baf037a3d7c9a384a5031252a445288a71146228411289171c4203e429f851925c904a605d8c41001632a410280d1175e06f43ef8b2b025238a409c8e190cfa033409d8f5f268e12940c494a9114a229c48888971146228411281e7122e388407c862d0a7e4d94709851925c504ee62081391c3219f405d800b195208140688baf037a38bca0f869b1266047c9fb84951c1904e6595800b195202ec0948e2901a22ebc0de87df0bce384c316813903ce0624b2941399656002c6548c41040a03445d781bd112a047ca4d4129988208140688baf037a19ec0c7862703ce225444b8899023e227c391893729da01e445285df283e38840618e19094a38bc28e86810b36157205dcc41001632a410280d1175e06f43ef8b2b017604e4714818f0c4e079c44a8897023e227c112812900f104e659587df0016160406881e11c5e18bc33f82430d4d02ee620820501a22ebc0de807d026604b47098225114e227c03c8e2903c2179c7178e192e164d1a03cc67b031e0882005cb2b01a22ebcaf8800a80ef19ec44f87230442177c10382090dc25482005ce0d1c6a3104b838077188203445d7800b1c52063ca1a8b2b10a238bc12685932c7e386408981150a3a3edc2e98f871dba010c842407783e603445d7800b1c52189c620818f286a03e45958a51149a53fc7e7893f0dc2221c05d8e1900ee030c0658d73188203445d7818f1f9e12943ef94a11c6901de09c896700f201f403b82070412548205dcc411656002c71494ff127e221ca1a80f9019a04ecb2c8e0c801750d407c87df165602ec717800b03c316542c99644801703445d7862b1882507c49b893f12262264443800b1c32033409d83471a05002e2ea87df188203445d78a51149a14a42f396531c26062403e813903ca079c06480c50bfa06ec0df81e1001613c436a890f0969594e3ef965a817750d43ef867f268e38342e686971882293c5298445089a113c7008e351b5e35cc10992e1106e5b4c3b2866f0176149c08a93fca7431e44426536581a22ebc26884d71c2618b49d048a19146245c450891301a22ebc620943f1c32179c709862d00fa162c9b2543f8cfa0334a1f5435935250d2a77d4ef27b150d6a1a8e0cac8b38642f38e12ac531a1433754359c5e2cacb868c4101a22ebc33b862b0d3a24fc480824d286a380410982352cb211740688baf093653be2048d02a733113462040d1988238340689375889a36ba79cc213039e08ec11944ab90a238ba068c0d103e726a471740d181a216047068e37188219dc3508933126a24fc48c938f0e46221c0f980f92a8a32a42558b2b0bea3804b2c9705027517d6a1a8e0c895703e40888e210f225a320f9ce0d1c6e07cc59585f51c0215f46548471095638d22face37188219dc06885810d4224cc5278a531e725912255cd691c5207cc5958e371c1a310433b80d10b021a8449a87231266047c5288a4d206215f46548205273255149ba82271e620174417882d0372070c25581630bea062483fc641082e07fa2fac6230cee4df497685df0072029c3709628895738dc62082051c1a19dc06885810d4224cc9ba882d105e188c49b8913149e29445298a4d0c82105c10093ed273601d49f58e130312340c05284f109e64df437084ab0e36249a2bec1cf04763eba0f9ce0d188219dc06885810d4224d439189150d32087409185f51952073c3b18d690afa38a40c4862326fa11142ef87df1c0212947d7883703e607bc2278d732da638642e394ef20fe1d4c40c84fb0ca6210a3b1c69910a915f67068c412e0e17d465481cf0246383462080d128f611742be9659089e35cc3b193ef8fee5b4a3b1c123188219dc2c086a1127e221c34c8e190b8e567c03a92f88beb048c71b8e0d188219dc06885810d4224d4391889f1266047c34c822308e20814b3a822704923cc471081b90bea1e1c71a8d691c5215f43b1818903fa181c31f93ef0afd1d8e62082051c6a19dc9be92ed114a177c3ef80c30196386425294a11ae515f67068c410cee03442c086a1127e24041fa9653093503467068e371882293c52989a91c5e19dc0688b2b0ec632a41248471040a3674b378d771c0238844158e35206235a471492c9126624d408f95451e621c8c11380f90f0e5c040dc970d0afa3f2c8ab8607034a5b92b86d70d0b2a384a3b1d71901a22cac4d48e2f2e3616542c98e131c3258d43b1893325925c7671496811c691d8e3c38e0d1c6e11bc20b8641271e21244258831100a380471a87f70d0e20a497087630d555c6e7068e3708de0344b2c9719082e19040e78b2b188226a47178677149e294c3508933126a24fc9c78723110e11147008e35206235a441b8e290c465c04b81813f01f201d40ff8189034a259c7e5864d0f0e2122b8cc0d1165631044d48e2f1c6e19dc710963f0d4224ccb8bc7912cbf040cb50565386a2340a068ca4f14a60344b22cca9091b1904b2240d1988238344d48e2f1c6e36747008e3501a21fdcb69844f1ae5034670c8c41040a38344d48e2f1c6e38d46b48e292592)) (q (ReplayFast.packedGroup 6 0x36947178d9f1c6a35f46ba846b101607046139383018e24cc49f93e912025a241ea4d7d9b4a38bc6cf81df184e01dc2228c991afa4b349fd938d049a04446b38d3f2a5e11bc2ff80c69c6b0ffc2028d751ace38d464c938d1c6f56a46134e359b4a38bc6cf8077184d38be4298da08467073c24582329c5311c45274e2190a621446d04a51880a294270cc62d2795384e2368a4e9c1b08b408e4b1f8c322034a4144e3a686138a507c3ff141d2c76a858b1f0b1e2c72700c8110c3d2c56066880b258e072424188a71152227c9dc8b15071a0e541e94daf8d0e54b26b9c59d0abd340e080967b2cea5a12654cca9254a4a04147925c995332a49288297247132a614882a324f531060e09612975f4a0c1539276965716bc2b04a5387b6588a528c19128dd293e10286272b1929363158fe68c6f1a0c31b42198046009c10c95069353168ca6b496f840a552a4b5d3b5243d248e1a488858f222212488c5332b2d228e2a6910e90eb15e43d047e7809a4cca0ccc6dd0331145e31a93a8800b0b6c4518753059647b443a84e51222481c00292050d36012c17392010fce33741d891c0800b1d4c45191ed10ea139448892070dba248c90782cb0d36012c5f582e7072e09cc66e920b24021adc3f391c10756480c3e887e112c625ac45e8177121a145c8fb896f09620014019836721de0f0c249496f8ea6244490382cb0d360b9c90085290a623f1c90447e7807a1f9a491c2cb0dee09cc025869a922f00f48994911914647b4450c2cb1b1521d645191ed0ea60b2c43a920b17d61a6a43ac8a121de228c8f682cb1b16481c01986dd12221d4c2758917009e33741d8869b240a0ad443a8d33109e0d7a48bc8a121de228c8f682cb1b16481c275803312221d4c8e0869b0fcf362c90386dd0096433466e920f07021f9a450c8a112230b9c90048a1914647b416580450ea61a6c0ab88a091471d4c38748a1a4b603b243ac123028a057c8d2920900b221d499e489d82f23e42419c0af26a91a6e34d915305b6456a3f1d1ed05b647ca387c2ed05a6483236ac83f059657ba34dc2f105b24832166c69b22a60b348a7469b85c20b448f6462f859603ca312c5db007a05e43e8839121ed17d62ed803d0fa20e443f145e186a259822d0c4052a5d166e6c585ec8b1708fc966457188e23cc22b7c06b023515a61268249039e51ea26dc46907fe136a29ec4d30b1615ba25ac79128b912ae3c884a990622122112d48729fd0826324857083e7202c0dd41e9ac1a126a0f3d05720a60f1c80641bf906652320ddd5cb0f2224cc48c938f291215a2068c18f0bbd002e00581891c6a31040688baf031e217c714400b9c6a12ac0688baf188238342fa8e011c6e01dc654821300164dd203bc4712829002e71a80771c5217d470095d1094a217c0d5863310021a1497087531c1a08740688baf18824e0c49b8899126a245441b85cd0c5619dc0058a4f14a619bc0ba85191c32539c29e85851c42149468193fd0812023c0f4942d03722064281407781a22ebc620933901a22ebc6208077126e4e0a03bc0d1175e18ac62086770016248c2ef84a500ee38840dd81e700ea06fc70984d70b4a078631e850e837f310433b80d1175e18ac2ef84a51c6a002c5278a530c4a13a470c941f0d0e167c28e8935021e157444f80c301ce03841108b150052082c65485d31f6e38020ddc695188219dc0688baf0c56177c2528e350016293c52981bd195204440dd8e130c4a3864343859f0a3a15ec2bc810f0aba156c387860d01ce03843b993af278e19ba0ddc00b01a22ebc0de8ca9022217fc0dc862b1882169497396fb0f0e08e422e8e37018f4cdc9c140779c1a38dc0f98c4101a22ebca7780d1175e31049c18935113e24cc9c786770c56248c2ef8077006600e49b980790c9a12542fc407781a22ebc0df81bb126a248ca5e8c410cee18ac2ef84a51c261b8471a800b14a229340f08e1900ee12c42d780c3120a157c42b8779018e35ca0f0c933123217f40f094b083e7310433b80d1175e18ac49185df094a52f43ef8e350c4a162470c941f126a227c0f9864b0442030ca508d73089e38320f9c0d1175e31042c4941f126624642b481e18f2238da05dc67b0bc1002e05d800b165603445d78c41135238bc33b862b0b2a164c9c18e131c3224d439185e12e39062e93c81e4817726a405d413b831e189c97841398c664ea2094c7fd2cb502ee05d8e19001603445d78c411c5e19dc315941f126a1c8c2f08e291c1a4e646d78e0d0d063104222844f1c6a38046b987792c3102ee00580d1175e310471786770c56507c49a87230bc238a405d8b2b2e2238d205dc0bb0a5203445d78c411c5e507c49f8887165629445268e130b8e01f4abc8129005604e407996b9008201241659137221243b4254818d031603ec07e947504d104e60688c41165614a42e380cd027104a65958c41019a14a42e380d1175e38bca0f893f110e384c03e95792b3e04a40778139849a455a094cb2b01a22ebc709807d002e003c04d90e3016644b205dcb2b188203342948e2f001603445d780bb1c26171c03e91952282010404d801701dd02ee00580d1175e310433b862b283e24d439185e11c522cac3188e350d0a4eacb8793a8801731040688baf16561f7c0058ca9037a081405d812900fa384c09c8e2f0cee) (q (ReplayFast.packedGroup 6 0x26e2080cabb0b1a2a944da94ff1266047c00a8027035e26940f981b70d32008c00e8119134e09140809675040a467422e94ed032a06e40e489ab271626b21b7c6bd036e00740f9836f0046288455d8aa5036e005401381af003a026c34c802309a629140458a4900fa063c12690e889a718ac2c6869913ae1a7449b889912661a3400a8027004600740e089b3138627342e584d3124a202c4f249b3838218ac4d9818f15424f7c1ff8a849367070470c921f14f91af61b7862b1576163434c863d0ca243dc4eb869d126e226400581c1289a28121b7c1b70d322aec4eb8aa506de19444f8862b0b1a1a644eb869d1266047c0de94ed040a276a1b7c62b0b1a1a74499811f002a009c0d78699048a007404d836f037a53b4509820513990dbe4f589bd13de01f41b741f388fa29bc23e81f28ca316b477b436f831e43a20f9c84f14ed06de0f9847d14ee06dc53741f38d322aec4eb81f315b23c241b789e5139a572c49989cb0f2215c21b7c9b310222b64777841503a63c2400a86c50d7a007414483ef06d609d41b789ff089a27ea1b7c651093e128c36286bd201e0dbcad98ee70e652b6655d869913ae07cc78a8cfb1266047c7798ad8a267041c9ed4f158d3207cc4eb8abb2402279435089331de71e442428f3095b32b644dd49b3802a009c011801d03e626cc4f2808b0d32275c78a9194936707cc34c89d7157644cc4d98a5b036e3bca899c20514be46948f8846915313bce34c89d7001626ce10284831fd6521448391f10c5224cc4d98f09238907ce0f989f7036e27c2552c49f002a009c3198683275244cc5524d7d892a549a552c6831de507ce55d8d7d0946173c7db8a95259a128c2e78fb70d32275c4f18a5b228226e47848ae903e62a928a0ca5b0d3207041ff914112ee549c0c48129158546a61ff9526a2c3063c90f4d7d9afa1a6425185cf1f6e21526bec4a30b9e3edc54a849f0b7a08ec25185cf1f6e278c4dc844f1af933ee9c189b2958f06345638a3c95b306f410295049553008c00e8a2182364fea400c685093e005401388010bd1161e2c391a8936f08ec0e793ec90034ea440081ac8b7b16d4074921a895716f411f8784827b040c09e447d89562a5456c8cfb095626c43158aa9157616344db8a21093e5744542867329fe11f449989e9271e4b2c52190f70c7a29f48b089caa0e7188c8394ad9895626dc5444a2193762b642c689e50c56127c105941f088e24d451e889f158e22944b38ab508922ba40618a210fee5282563c49f0312063c55e8ac6a40316244e6915313b5458624f858922c2574454a4aa999f626dc255849f151226c44c989cb151a2a5455491532ba229f48b0ca850c56127c105818f12ce3f3c7ef80c31db21f7c54a94a11dbd08962c482249e5b1e4455d4d0d9e5a45821cfd263073e0e5c9314cfb89562aec4db8d0d19f6264c54c8a890b1a275ca6992ca9a1b33ec32089b709562aec011801d1326290c77790f713d204641248d0c99f726dc2558cfb157547b6a5f94e293af47044eb867b157d471624f8aa12ba22a9267dccfb14fa3bec5464cfb9512127c54a95d1150a19cc67d938f23da47144f451ed8c8243dc52192cb153133ee544858919f62a128e2d4f7153126de25589b68b6708fc2d949b790a22a524d9d5cb0d4226cc2c08ef7136d470633b867323292aa655d85890b022aa477b8aa4895712ac55d51538b763bda255c44513c646544f284650956260c4289152a34b127c56395d115d12afe24f8ad52ba22afa8cac49f002a009c011801d138657444f15153a5b6111496489d6a28328e4b34952f15a944ce3fe81ac9acf20dc6b34d758c66204481f4abd8c6635d255dcabd109e2aea896c7fd0fc5359e34b82132a0d1f8e31a8d668e1f1c3c3f150f7902243da887c2052a3143de34b81db207d43be10294ab29c543b6332865f0c3d4216b58869c8ed71a149d447618ed61d827ffc6ef0d9d1f5e37b87d69f8f0bcc7a64f91809e09ca71bc1a927e538d60c691c49c5f2484a034da5808a027a6d0ca1b109e30926cfc80b1b3712048584d95aa06260a6c8c2310cd635aa47ec1c111f9362624d927927bd23f603e862d07fe23f40f547f185224a9a0dfc7f1037d02ee05d80d10d6b1b8435a4b958cd6156a50dca1b172a35f460d4d758ffa17b250dca1b1835309e94c8828963b0d24acf4a1b9c5e367c50d8c27163a56a26b3c1a90bd9286e50d8c1a9933202c8534b218ae24e1a50ec205262d286e6138e351c5e367c20b8c270cee286c49992c90d3e1a846cd86290b0206a46c4809729765be43988da09437287450d848d193238dc2368c27040a40c408f822929c603e408381b91b2a3c746d28f310f0e595c6d04b1d984e2c8458e8f91193203fc102846d0452047c22689331aea359a58ec699184e092458e938d1c692c7671a8b210c82105c6ba8933271e2c726bad2c91b46366c6c88d3f835204a258ecd751b4a202c23381cf16420d2433b9389109619343c38d3f1b423f1ca01950d1b12364458e862912a2033449f8967110e0624b1e959e9f8f08b466f961b06ae4f727c8cc271f222c840e78641143a286c7d78da501f23f1c8188417273608040d281a900c6366c01492c9022624cc6ca8d3f0b1a5a827e3ce35184d3e4650e8a1b091a38d62268d6691cb072447296949afb) (ReplayFast.packedGroup 6 0xc402d8087137622ce0ef8ef31f1d1aa637f871c870b0e14354400180020e1637186d9209e20748224001800222fc459860f07ea184413c83f1070a1aa6b5e802b006200ec7748f8f000f3c847da40018c1e0fd4308827907e20e1481c83cb05221734003817711620004a1d8281208a1aa4b5e803f006240f4ae68ee880030a442e6800100b65af41338ee90dca3d0682295cd20790e161c083852cc640ca357c8e90819001e81c83cb0c1e0fd4308827907e20a4433386650ba2174c1c9843d06fe40cc20e836306ca001c3574f2d8082173c2e980af2bd93c26784835a9e4317342e98f1583de06ba784c3350f66412a511c3f50c1e184412e825920ca406c8199009078e288a77bc2ed05a6411a779c5cd0ba657e2775cf9b03c63be2302cf9303c63bb22cbc6030c090e6614980310732078c7a896bc887312c421c8596923f04b448f4ee78d06158248fc531123d3b6676c82f105b645c276cd17f05b24a42735c2e105d24002697c14f045a0924429835c9a071f242e34cfb8a7242e2656c6b70d721e62651c535217931feaa2893298af59fc96445758d2a18342ba866e982b39c42538e8c873f5b5c1cf4baf8d4a171a58ec79926be4d3a589d1cb072a0e4c1cb91cc885f10c42174ad9805a04cc042491f954e13a4996891f2d812b5642a881d10850b3616696dc958f03fcb1c4abb89d644f24ccca8d06922662267c4cf04d115be05781470ae615ba4a4c6d30dfa2524494871e92eb11c44ba4ab5807a2c4a558c0371f7d066e01a819a841b118c106483b8d0e20ea556c62d286d093e01f824e955300b460a47978c461e5a312c6e10c49034631380d0954f1b7499e4aa1889e56a254ec1612d452a6e33a90728a6f0bec29b489d8722227253cc5232da9245e3708916907319dcb5a48139072204a537cf41020129967a4810094bf0114b4e4a4585fe2faa51fc3051e8928f605f944694431a0c6514a139e420402502c3490686306a360d3250d824d024ffc68725a520ee790883a93f71a54b2049f98c5641824fbc69918ad27c607495fc9027204cb0149ef88e231fa422c84527c614f24f6c67723d927ae0e795c127f1275e41c8cac9377078c04349b98e7224344ad875a936b1b5c29c893107d21d72127c6e529d2093a4d9c04f076233724d6c5910eb126ae92f82a12469269e341963a9347268c4d392dd05620abc88b49a79346444493b82b32505268e4d189a705320a6c89849a79346448415092a693470a5c14f829d2251265640e87f1932a1fc4b4c8297053e494a4cac995175e0a8c155927c932b48d491982b124751fc614782950fe1263e07487710b6a16f43e595cd02d5032633d80c9032608824c6c107298d262e28d858520b125ae9d483b70bd11e5e0c7945e8d3b1a146b346518f2211bc42545698ad250e2080c1f3020116ce1028228820304042c3cad5109e2b3a23ec005243107ce428885315c1046631c85b282032aec24f80150d96009c3628101023207cc34b85870b0a194423e8a9915ca454c3d0869d259a43dc9c693fb1dde18cc51e81ad02a226ec7358eeb23d51a7633a858522a62a9c31486c5003a297c146896b04761a744dd879713c925ae33a858522a62a9c31486cb0046582c34e893312323e0c07c8331066a469c8fb835505891e5e563896a8d7b226490f447d88fa29e2328cabb020204640f9858708fa194435e87910b0a19d428d95c30b86212c2358a3f21ee18f4b058a648d7b11f45314651820204640f985871576161433a87910b86429c85884810ca203e4346d6a11a5d19469fd8a428b87161433a85f30bf61a74a5b942e8b0f161c54e91531559161e55a8abb155a454c54d8a812b8e24cc48c938f0f2211bcb1595d683e704040f98aad03e62aec2c289f1048a2b921b7c09725f107ce08c81011576454c54e81f306de1e444fc436f9576040408c9153153a0dba269c2b1055644021b7d15306de18a42c390af12662464a6641f383e6134cb058587848a2ad2269d15306df091455341f3a2a627b4b0589ea836f571c2b889328233040455d81b703e604642c689f7048a2ba208cc84f0d32170c00e802302322aec0db869913e22ab4124858683e7040455d81b70b1a127c25081f315022a5433a95d1150a272c31180cd0d3a24d449f8915110e50fc76c8a7d0c7a2a34398851300ea52720f9c101157606dc34c80150d96008c36280ef03e6170c3cb8ae5155a16341b789da83e704040f9849f2ba206dc55d858d0942134c8d28ab513ca53fc49a893f122a221ca1f8e6b0c7a1cc428980751639134e0f98101093e5744b5b81b71576163435089331e5a597a0f9c10103e62aec5748ab11552326452d436f819a1e448c9433388ce4e9a0dbc1b7132909160838791090a435cb4341b79576264c0db898b0b0a19d428d8989040a41620dbc47d131e2aec4d189930d3206dc64c898c836f1a5c9668eef0499040608081b7132606dc122898b1576127c4d095d11696599c4d1424583e606dc25185cf1f6e2682080c1b70d320404122824915760914081801d036e008c08c86c51eae3bbc14691a30d961e848d5858d0f220ccc4fc8ae51a061944553424583e62aec34b8641039e40fc40284a30b9e3edc87b858d0d32275c3508933271e2ba454a8a5b08d651ca080c1f30946173c1b781011f6e)))) (q (q (ReplayFast.packedGroup 6 0x1c7a3cdc2670596097c793830b0f36577482546a784ce097c20688e9061517062e086a71dd1093e294854d049e40f2353d02f0d4e26b2373c6e70f721cca4d6c031054a22f445d88f7000240d482086df07311c869a690088dbf0a9427787208b833ba436f85c091d3173427284eb207a152ca2d46df80621efc82386df0f8a411415688bd117623dc3d987c92096410445fc6fd1ec517062e0835c917b099c1658001206a4b0437186d9209e208c82246a98e0e0b8a2e0c5c10d4f1a947da45c19dd2000481a86630c1a194c30190410d4e08fc0a78f610af2170441290452ab613bc6968107190917067748001206a0ab41cc440d8b9a1aa2133c5c1081a1f7c13386650ca6306442148b18bb614e46c6478f8b9e174c12c80670052199c3318d370132052c06045c18f1e17023d4ca9d1f691e3e13387bf06b2099a2e0cef7143510368278001104240d2205c1f71f690ebe2ed8f8e873320948224267a05e0b7c01f9045054e337a01fc001104a40d2000c25f0002402412c8267205e126416f803f0e1a4d347b0832520960b8c1848c1a85c717442e786e729e1098e0918127025604bc7938ee920820104033900a807f099c81782a305be097c01f830919bd00fe01f82631f6900fe2e6803f006e40f41718f2684c7000480483991dd2019c133902f05460e4c16f90450db2098c45d88f7119622e429d82590b9e17342e983af008e1034280961105c600a482085291e4e029409a80d8875f0e647748267205e411412f903d075e3c9c1838af2875f000480482591e5a01040aa8f211f1e102c27284e7208215441d7440b84ce40bc151839305be1b6413188b9121a000480482590ba2173cb0389172096413c38894f287334114133902f05460b7c12f85cd19be170418384eb05c640f2133c40b04ce412c331860d073212547da90391a5e1ecc2bc86af82ce0d721ccc0012012099c825871104b20fd42e885cf0c1e180c1cc87410d9e1b9ca3543998c1a198c205825f1dee306c18795a704ce0e62205c2672086412a133c78704ce1ea430686630afe102c3338665207210f424a8e4708e61aba133c7a911623ba41548d450f1e355413387c5208922ce0b38fb491631ea4000900900ce57d438690450556097c6a28d550f921efc8208ef70ace337c7b083552ada0c3a133c3931dd200c413388bb11ee1b6438e47a98f0e199c33285d10ba622c481c843d092a1ea41bf83c311661abe1c980012012198c306857f0aee4d340a990452db61b6415582cb04c61abc45b48b18f0e198c30688b1116722cc82286fd0f221e2415586d9072635043e487bf20823bdc8238cdf04c60d5445d8b11119623dc4d6871e91670004804870d0f8a57d477482a9191122c6205857e8f5340e424a83f50c1e184481983ed083a0f146fc46ad80821834301809f0132056428646a989ca13ac277903d299e41022e0c03107260a8c13088b910e600048048fef08ae412caf38f6088af01640958084881b011c2e6946d099a14a437890470d5a1c721d7c6630c1a1a942e0933b0b8d0e1682295cd207a176c40e904e8113173402696c311461394820813701110a461fa80838c1e180c414405f80925aa2000c39300020a442e68385117221cc02f86e50dbe1b8c36c903d208e413c82282e32b9a3c9c774803700b626ec042808309ca078c6418f8e80bf000402f83af081734bc7da43af85220e1445c88730d5240f401f83af1e4e102c1e3903304ba017c7968ee900b61034057800104be40bc16f845719be3ed4184822d0aa24c9a02fc3af1e4e017c35581551f691aae7b086ab063a40ba355cf61066a0e669a5904a80bf0e14354903d007e3d8419a904b00be0ebc79388b910e63ba43558399025a04ac820902f0f6a0d721ccc291073222cc04146ab852217342e981230732020c7c781df2bf1115e774903d0c1a180c820850f09d204dc586440d8246051c04284e92081102e7da83af1e4e0e1445b88e9116222f4148840d0816077c7798f8f1446078c77481551e5a3d8402f83352876412c822831d205e1ebc1ae440d870a22c445e800105221994331860d0ca612648178d2f1ec2017c19a943b209641143d786ab0f3a1d042bc86a515a90ebe1c288b711d222c445e80010522097c06188bf075e0f0c20643af9f6a22fc1fa825f075e174c2e88c2920660dec1e080430b9a3c521d7c25f070a22fc45b82eb185240cc47885d10ba60ebc22b8f8f0786087c1bf841b08b1115e12f829100020e1445888bd117e22dc47480c3081b3ed42068499205e34bc0b08f6100be0cd4784828120960c3c37d87a908ad0ebe2e685d300860ebc0da4c2984f20fd433386650b9a174c307861106c20f1c1f7843f18523e3c02181af1e8b07bc7da4c298ba6062410f9017185122fe1c286a9207a00fc45c88730a7600041488ee900b626ec0428fb51dd213a482089bb018600fc12f85cd05d622fc0b38d2f16963d84253969a917f0c1c66f44c98cc6173432984c88d5322e443988bf1e4e3d1445d88f7052217347a48ee92b9a1aa48224f49806e000414885cd0ba6016c4dd839901063e3c0ef81ae937704944dd4f4580020a4402380511dd23e3c02d81e307322aa44ddc1311ec23ed4697902e8993530426448bf917623dc45c88730522173402686a9208a5734b618ee909ca) (q (ReplayFast.packedGroup 6 0x198c14e82b5201241149a6870d0dda021c5a293d32696401c3ce4147a06a00ec77480011fca00fc17f8f27005a0b2c308860325863e3c0ff8395043e078c5ae8b59075a0a7415a9033201241140cb934d111e3d8443f812505c500fe01d8ee900023f943088603028e09dc7c790cd2b3a3c9c1d9821f206a07fc0f1803f16b1051e8278147033300047f2804f0c1e180c4d982730dda20a20a3c0011fca3e3c0a390351b1640f40cc904517d64f2479383a52066087c31241999f1e00047f28147206a362c81e85db00763ba4017860d0c22180c38c84eb0a2607d40ef81fb04963c9c0258a3f19ba411c1c083a5033240ca125c5cd1b0e198c32980c304963a6c2ae856302ce1f041af424b81a631620fac60d0c0600ec38c85131dd240f427586630b9a194c5768fb502b6059c79390410aba14cc74d414780763e3c308860307ea07fc01d8ee903c600047f285cd1b1640f42ed8b83007f0a7415a90090c2a411201dc0011fca183c301803f028e00ec01f806300023f94022814b013207d48138d2f20723e3c12b8f2d1e4e40d433386650c1e184421e821f0496427c1d6903307da0f1420e8c36849700ec01f806300023f94022814b013207d48138d2f207240d424a8f8f04ae3cb4793821f06021994329884318a907d601d806302963f8c7da403b807e00047f2860f0c0607d4961803b0cba20a201dc0011fca07d4961904f007e40d402282570cce199433185cf0b9a174c32982ff060203044218029072e019c01d9009208e3c9c81a80011fca198c30786110ca640f42b185391bb20eac1f79033078e386a0facf61007e40d40008fe5008a095c33386630b9e17342e9860f0c223e3c0fa82cb05fe0c0479380c1208e029c01a821f0052015c033900904a2092c84f83ad07de40cc1e381791802271442e829f10fa411406d95cd0a7240f2125c6650b9a194c8278843182631c414f85db1e8107d601f80011fca183c30181479e9a1974044c6f7105100fe0008fe5008a199c33285cd0ca65a7482780071f1e00fc7a68fd71b161bcc1d2903d108640cc21f85db0c4a395c2248a1a807f00047f280071f1e0114b4e904f0cca198c2e6865305fe0c047938843043e31c42ed903d00774c4c3aa85010ac1001e02285cd0ba60ec40fa81b2800300040038f8e80631ef43bd40019f6a022401d803f208a1b640188001206a07dc0a38161014213941259009052a1bfca7d88bc849700c40b08001206a07dc050803f0cce183430886030f1e011c286835d0b6e554c12583db0471051e0009035006207dc0448f6104ce097c81783070082055418e8d0f2011022601f803104ce000481a825f00c602247da81f7028e1ab41834147800240d401881f704be099c1818063007e180cb5f80a1023634d41ae4089800240d40188089209e018c01d85cd008e532427287a9007e411436c902f054e22f445d830b11ee051a181c14b02820c1a044c031060602240a48fb481130c0c13382cb007600fc82286d9074609a445c890d006202241cc903d122e139c82081631f690e6601882670cce198c2e785d3008e0c2c804825900ce037ca284089860602240184303873240f42b7830320110c2e01f90450062011c45d88f704ce097c2e6902f063a3d8418584cd09ca115a185c6bf0de23cb418543038d5600c40238001060640d22b7c031008e000481a80670816026222bc6d9052a23a21ccc267059600ec01f90450db20e8c13488b9121a22dc44780310bb609bc48b84e50a5217345a580a124b6077c0ce80cd2abe3c9a003c0310086001a181c40b21a10b8e05380d4811305847da40878f761ebc5a24031800240d44128ee90062411436c82ad117a22e445d887311ee0b8c043840d00fa3c9c5548f610e3a1bec37f93252011021e8228ee900620ab445e88bb11ee1b640449041010e4144825408985c63ba401882ad117a22ec47b86d9011240bc1338133025a3c9c7b08303208e5a940a3424f8df64c92043d04505c6048c7748031055a22f445c88730b82093c7b08059010e3ed40ef824c849f022481787b5208a0b8c0918ee9055a1704133825f0c1a180c2b995630b8a093c289854b061d0b8e7748031055a22f445d88f7117221cc29d86d9011240bc2e0826705960b8c82083992096115c042805900b63d84af3900888af1ed477484e5081a3c9c22b852901b2029c7b081532a35115e27288b30b8d0e6677480310db20ab445e88bb11ee109a171c4ef010a016402d8f61028f402499286fb0e3d02267748031000240d415288bd117623dc0a390410112412c18f9009064640e464a90450db222fa044cee9028e410401882a5117a22ec47b80890dbe4112044cee9028e410409b8031054a22f445c88730b9a1c1c04482e304b2004c804805b010a139427496c3207902267748147208200c415288bd117221cc486833d0b82099c12f85cd0c1a180c823830b154e40f4375804d011213347b781df01d209347da41479dd20cf40a386a7007e41120a3cee900620a9445e88b910e60cf4000903508ae3d840a38f270262021402d90090f360e620a3cee9054a00c445e88b910e6115c7b085c1028e15bc822824f0e421eb4ab14721a08a412c18f8720849f099c165824e8adf0a9401888bd117221cc22b8f61117623dc36c9051209615bc80488e98dfe) (ReplayFast.packedGroup 6 0x5a8a000c03b205e00047f286650ca6001c0a38099076e0ec481a849903320c144218262833300047f2800701320edc0cc4099828e001c01d902f00023f9433286530732411c1738099206a126460d826310860eb4171881d208a0ac4692836706be3ba42068d1a86cf41140008fe50096095c2e785cd0ba6183430180670052037c04e80e309ca0f9428689490f62412a131c03b205e00047f282570b9e174c69382b1052e0abc82290091dd2019c79680df1ec2098c5a04099807640bc1cc904705ce3e3c0008fe5028e012c00386670cca173432983a5076640cc21f904f10860f141d18367088a3ed431281f702aa40f404c95cd00ce411480483ed8536304a1b3c3a300023f9400383990ca619941d98843209e0e948198f8f0b9a3a341b3818f08162f321d1cf8f0732411c01d902f05ce001c0008fe5074a40cc3328667087e0ecc82786531086286c1e283af207209b40a382571dd20e8c82283ed088a349c14c90090e1a294c5a243ed80023f94025803b205e1734312903d2626228c0749041026e2bf21e2c6db00023f942e6889d1cae237c2ed88cb0eba40f42949312875f125c20e8e4487473ba401d902f00023f9438c82b3081a0d7c6994399828e000451f8fe4870b25744954367807640bc0a380011fca28fc82382e70db6001c1c085cd0c4a116c81e88f52626232c294875c861717342e981ae8367087c0f18b58828f00ec8178f2705ca001c0008fe5028e0034135804519be306c77482b30532126424b9045201240d481c83db1e21051e2e685d3028e06bc0d942e3a06a40cc01d902f0c1e184480483ef04cf0a5c1e38cf88497052486841b3828e00ec8178f2700023f9412b86670cc6173c2e98f8f043e06cc81a849916c6078c6028ee91f6a0a5c8048067005202640a480c083673c9c7c7821f0ca6001c0008fe50cc617341d283b32066413c312903d26261d540d985010ac2362c3b8877918f106ce2e680011fca3e3c3338f27043e001c1d290330cca10fc1d9904f0c4a40f498985290eaa1f440bc8255006a00ec81782e507023ba409880dd10fa21e446c836906ce10741e19039036612247da41b3807640bc7938ee902623d8402c80a710ae261c2d7816a828f00ec8178f2705ca001c1c080011fca199c33286110c06077c0a38f8f006a087c0d983a507661044819843f209e05e40cb87d11112223c0bb887f06d2253420e8f612072102c24481fa83673c9c0a38f8f043e00ec81785cd0c22180c81a81ff0932314460282b10709051e01d902f1e4e0b9400380011fca0ec481a849918360c347a280011fca001c01d902f05ca0ec481a84991836199433383ab087e40cc76785cd0c22180c774820102620abc6848b0b1a42109421182411a46349c3bc90771a3a40f4296867926fd001e0008fe50b9a174cb0785d30ba219943338007087e0dec21e83d707c240240a38f27007640bc81a84991f1e0e5410f8c2c828f00ec81780011fca095c0a38f2d063a3d820a3c0011fca012c01d902f206a12642e685d31dd2021c0d98f8f03c60e545cd40878b9a174c30886032d95001e2e885d306fa40cc0439039083a051c0038ee900023f94025803b205e5aac822835f0566103468541478ba600047f285cd2c1e3c9c2e885d306fa40cc0439039083a3e3c10f838d1855021e2e885d306fa40cc01d902f00023f9404381471e4e092c81a83db2012099c022804f1dd23e3c14c821f071a2ffa133c03b00025abc7f2424b9e4e40cc01d80011fca0fd41c1826705c5051e81980011fca012c0038ee9028e40d4b5580011fca012c185414780023f94aa1904700960f0c01d902f2d560f6c822900905661b4c206805b0dfe230ca1d40878ba2174c1be9033028e17442e9837d2066021c79380071dd200047f2804b007640bcb5590450566092a1afc5cd0c1a180c28985150a9a4c4a003c0011fca550c02596ad028e001c81a830b80023f9484f8290800f00047f286650b9a194c52f80070d76413c4218f8f207a0c0e2ed8de8810f00ec0008fe50186021c171cee9008a5aba043c0c30ba2174c1be9033007600047f280872012051c13382e3009e59944d942e3807640bc17280c31f1e087c60b8bff2cca0acc0068f112089099e03a80011fca1844301903503ea3e3c0ff821f03c62d720fac5cd0ba6583a043c5d10ba60df481981f5078e40d40a3803b205e0a64043824ba08a01d40008fe50c1a180c35d903d0a2613ac674408780023f942e686ed010e208c97a903d19da0ebc82741f5807640bc14c814719c5021e00086bb1fc900ee0008fe50cce19942e885d3010e00ec1d2837d06f600fe1eb843c8077021c0008fe5007e0c0417f8f2700763ba433386650cc617343299033087e07d41d883b31f1e413c421821f189a189420e903d20724c4c3aa89bb0ac216bc57e41f580023f9401f9033028e1994333843f0602411c17f8f270cc6194c35d903d0ac614e46db8dc50ca6198c35d8563088a30ba0a3c0011fca0e341c78f8f2586413a043c0011fca00fc180904705fe3c9c01d8ee90cce19943318653206a051c8278843072e021c67981f5075640cc21f8d17083a40e44dd8b191f6a059c82085610a6a34ea0fac08700023f9401f8301028e194c332884305fe3c9c23a8f8e810f00047f2803f060240d401d8ee904ae))) (q (ReplayFast.packedGroup 6 0xc747b4456587523e347ae8499006a087c4a68d9319250f2e18d831d1ee10ea614b82b120410c667cd8f031ee106661fa813500021d2c12d833d01860c6416583c106220b4421187110fe20ea41fa83b9026a00041c0841b06d610ac2b281991f163f847fa821f079630022b2c8b711e2116c18d84571f35116e7c684578932087c22943a9867a0fd409a800104b61d2c1e082d10632030c18884230e221fc41658037070233f41d48199117214ec22b831d129a087c7c644579ea6126410f8c04884b3e9429c8f9e86330fd418c43a99eb20c747f04319826a00043a5825b067a0ee41e0959906d6159416882e50cf10b462e885cf29f104d618c81350f620ea419e80c3056e0c1c1688c25043e116a1d4c31908ae10941d683f504ba183c30183a905a20adc19e80c30b8119e63f88cde8b8319943298843061a286a22dc13506320c5cb7b8f5288af04d4212831905a20adc22d85c104ba0cf40618679074a0c1c10f84568cf3030c7f8821f08ae0cf42e885cf04da0c343a087a70d521b3c60890950e220a6c80a45c19f160e947cc4553aa7e09a437190d288b7097c09a8319056e0cf406183070f620b446128313043e154a22bc7b1184900de01b80351f150ea63548828828f1734306860308ad04d6212825d0632030c33185d10b9e194c09a81470e820ea42ae86f108b61b3a1d4c42504ba0c6409a81470d523e8416882b7018617343068603075214cc7cf8457ac22516c023851487533e8412e86a91f460cf42e6860d0c060ea418383a526263e647cf850d0562139c69543a98f4a363a0a3cfa10186194c16880a9056e0cf4331830d1f4a158439c8535183e363c3d58fa30da61d644a988c51dbe514a09ac21f05a2030c32982b7067a115c18686630ac2307c21283810b9a0ea409a83a5075a4c4c24490c32192051c85c44898a66328a09ac03505a202a42e68489026a14cc29a80d5200242f4865887d2b9a4ca478582a504c112262e690c3218a3fec5588539026242e4ae68f0087530b440618653056e0cf422b830d0cc6158460f84250cca12242e083a90c2b210c50d45c1a13214d4848448985a20ac466f4457884a0c6410f82d10186185412e86a90e820adc19e85d10b9e0c1c13683a50d9e1c4422b83132041115e22b829b0562405222bc7a51821109618c845705a20adc19e80c30ba2173c7cb821f091217043a08615060e09b412b84248c2b1e9461245c1a0f6030c331865321020c342b7c5611f85122622b8319062e3da42b98d30884b1b3c388831320210e8e85085db21190c661d1831908490e8e22b83a3062a122420d856e89130adc3338665091210fc1b58319062e586c7c0456f8ba2174c18c9083216a42ca22dc71108b5115e21086670cca0adc1b0843f0912115a2a9cf8d06320c5c7d495e71ea5122616880a90702087c6018347068a035423ad61d08a5115e18c8fa908ae116e1898f8c88af579c1e24425862640a2211c5d10b9e53ca206c88d032d102e14d8ffc87cb1c4436743c5862e3d4a0ccc037054609820a3c147094a030c37680010cc61734329833d05a206642b183c51e1614e41f282731b1a013c2ed8eda87cb030c18643c581860004168833d061a030c32984a50cc6158c2e6827319be013c1578f9911624262127d09d065640520ccc2570d5200041b381470002095c3548199049e0eac1d1c3191f51093e0a382570d52000416883a30dc2127405486670cca10fc37682570ba2173c30786110632420c21087d1049e1cd4367870d07de40a41e38cf6849f0c6412982b9062e231c1898f811286093c81443a384ae1aa415783191e1d06663ef85db0c0618440c481ff0b9a0ef410f8315181a2d9c0cc8367863242720ccc5cd055e3bac14b84011dca0f8461f4147800202a41c08257008a1974165814706021aa40cc8367074614cc2ed8039000202a42e6821f078a243c48b84e507ca035443e888d033a0c640ef90c7284a3f621f2c34718190f164418893129a067418c8fd91f02092e0ef824a874700e4054826f121e220c98d43678bb600e410f83672dc209ba1b3c5cd0a66418c3dc8c6e8333095c0a386a90cba0c0416586e1093a00040548253033214cc1b3906d1f26418c39f83ab0a16414c37384210fa21bec44582b886cf000418c836687330c64000436784ae1aa400086670cca183c3088fa9213a431c1d584990a161b9c21f90830e1a10841f79029078e37e20ccc257028e1aa432e83010596011401c84a5000202a406183810cc6194c1b383ab0332157428586e70e1a0e6443e88d907460c6484e9083205210842a943a3a0da0cac806439981b2048c050809d03de018c7dc81271ea90d9e7d483191f250b8e0918127013a018c7a9419984ae051c354865d060200043338665075610fc0cc842120a60c64841426383de3ef20ccc7b71c99051e32e82cb008a1f7c25280c3000219943318653061a158c421814703321ce429c82cb0dc200e4054875b12a6256c462853b28a6036c2228e7a8333030c32984a50cc6158c00086670cca173430786111f4a42641d5843f281242041f7902508420f1c6ff8dfd094e14cc6fd850b2189051e32980c3094a198c2b185cd0c0606242ed8147043e317c29990c502ca1f1c28580a1175e1f920a3c5db0dc214e44dc89308133183c4144007808a) (q (ReplayFast.packedGroup 6 0x12749bd43a38ca619944218131043e030c33185cd075e4d341f2856307da423484c83a30a723aaa1f6c21f0b9a0e941f6906f20f10fb610f803504aa05e431282e51eea029c02c894d13c24dea1f2c6630b9a194c989875509fe15821d7c33d0b9a42541d2907d0c4a31e457e90bb0f9616d4989435384b617442e7874706371bcc367412784d2066409a80010b9a1bec3868127055e0acc84a90cf074a0ecc83e90d304aa1f44172821f06320bec6c58c210bb642ea18cd0d30cca194c42190cb0e6e1b6c3ab89e112d1049e3868269033204d400086650ca6049c7878f0705623bd4172821f074a0ecc7788f1304aa1f4416882fb1e16210c4f08f0485a317346c58c210bb63bf2148c3251ef9049e09a80010d6e011413985cf0ba6096c03380290576216c05c82fb0e1a199432981271ef20ac47b683a507660f6c7b48843075e3dc2093c70d0332049c19290ce824f04d400086b7008a09cc2e785d304b6019c01482bb10b60294165826903320ac409383252139049e1e18381074a0ecc09380d510fa2364192908312da4372134c199026a000412d83810b9e174c7d4826905a21c347d182b31db60114033802901720a42168c1991f5257d476d82b31f464d34148c3251ea509a612d85d10b9e173401b8f8b05c20a9c1528fa31db64d3438695cd1ea63e7c05381270dca09a445c853b01b21094140c7472821066609a800105020b440cc8f5304b60cf406185d10b9e0c747c6871105220c443b08b1c83330b44af38f8d06360a0416881991f3204d40008cfd07ca3e6a168c1350002096c14082d128ee33f419e80c30622579c354841b059600dc0cc821f06320c6c14081350002096c19e9477018633f418886a9033200dc165841b2bce0c641d4838106a6116447793292bca3fd4215883f077d0ea6147840a86a70d4c0cc8281006e04d40009477059633f420d833d01860c4412d86a92bce0c641c083ed051e09841d488b487db3fc47fa83e588560f2e41083be875309841d485290f4a439a1d4c8b90a760d2406e4353826a000412d833d28ee0a0406183110d5202e43a585d10b9e183430186cf0ec2108c3bb86f1260e0efc2b9967310de42a4856891121490c661c083191fc2098445b88f108a6125c80a8fb1203208b47bb4319abce0ea2168c28105ca087c168831906a63d647ae82a50e2257d476b4353850200dc09a8001067a030c1c080a7024e253443e932906a60c441488fe1156240921a9c25b0d520d4c211871107533f84153902086a70e041df83c10aa63f841ec962286330b441728281006e04d4000874b04b60cf406183810ba2173c1a9894d10fa21fc99488f12bca3f84388829106321b3c188841b0dde114c1df84971dfe3fd21a9c74b04b60cf41c085d10b9e3d647ae82610e220a4418c88b70d9e0c4420d88f10dde114c1df84971dfe3dc2168c2e5050204d4000874b04b60cf406186650ca60d4c35482d1062218521a9c281006e0b941a98381051e098445b88f1063a06647b68f790db20e042678459092e106c7b8841309150d4e18e8f5886331c44b4f879e85231c4498c428186a6117433380c30ca60a441d983a5026a000412d874b0502066433286630ba2173c2e6831907523e8c14d867928ee33f417d826d1f4a210c3678c131aa635243ca8f871c1a08b40a88c911e6a15847d08a4f082214d45c043a985ca0ecc1d2825b0e960a042e6821f07520f2c1f28c21063a176c6c58f7487cb199432982fb1086304c14d831d1ef10f2e18e8f848753087c12d874b0502030c1c086650cc6194ca3b8cfd05f6106c42183a921b2434c14d8c110f621584864853518110ea610f83a907da41f21d4c21f05ca0ea218cc2e505220d4c529813500020ecc1d28381205a3e34808821f063233f420d83a9a7ce227218cc21f05ca0c6420d8035205a40447ae889d129a14ec46e4319843e00d417283810cca194c18c95990f3e3d7417d80a5024e210c60983452c3d0d4e14883a5026a00041c086670cca10ec67e831905ca0f2c80c8f8d20223d7424b8035043e107423a894c86331d2c12d85d10b9e1c44367826d2b310a460cc8291211204d400082e5092e306c12d874b0ba2173c13686cf0e220c6c80a4291826a000412d874b0502066484a8f990cce19942e885cf0ba6183c308821f052209b413586cf0e22405414d831d1eda02e467e80292ce6018c1f78ef502622bc40868f3485231d2c12d85d10b9e51dcacc8f6d08560c741de90150dee0f920ccc2e503310a062e885cf0e0e1bb4367419983320fd409a80010e96096c2e885cf05021c44367826d0dee588c9eb95988503066409a80010e96096c2e885cf05021b3c13686ed0752337a140c199026a000412d83810b9e174c38383a90522106c1408f8d08b6126410f803511e623c429d88d5129a3d7405c947704d600a4031835302623b92140c2910e0e0ea437d819919be0ea409a800104b60e042e785d305f609ac15d802900ae0a040318319043e3e8c7d28edb09321b4c098835311a621ec38e43198c060fd430881ff0c1e2d6418d8eeb08560fbc60083c71f2e078c7784281883619e422b821f11de23cc460853b06360a0418c83c308561702148c707075206641fa81350002183c3088cfd0aca19e410f8291075a0fbc2e04679863a3d4a2e0cc01078e) (ReplayFast.packedGroup 6 0xec9a68085006e02a47e88fad05aa0ebc36c82ad2581021601b80a91dc23b6c78382d501b221f4994839d2a7d00ee0a7814b1dba00dc0a78653028a054c33185612bb6000405485290246021417784c909ca3ec402d814f02a6048c7e68fad00760a4c0a342ef806e576c00080a90a52004c3548fb100b63f347d6803b1fa20a4c277814781b2218456c402b85ae053c30f8153028a052c213801300563f3429a8fd52bb6051c000934d0d5202167d8832b1fb100ae0a7861f05ae1734989802b00773eb416a82ef0076576c7ea402b829e05140a9814b084e01440158123010a21f406e821f1f0d02160a7814502a6052c213802b0b9a4c4c091932910e23b7422984c70d6e4c9404244538b9a4c4c28a934d010b3ec40428fac884f17347b784c8810b016c14980852582139436884c685af053c0a9861f1f9a187c16b8425028a054c33186530aba052c287814f1dba3f2427485331d3910960a2814f1e350b5e0a7861f028a3c6c30f82d70296054c28787bf028a198c329855d029e06643e28fcd1f923b741aa84e91b0a34ac7ea84271fa2001444082a11f610b5e30f865302a60514331903f21da0b5c3df856085af0d546c581450296054c2298457028e109400082d705ba0b5480044578cc617442e687af0f761bac21284c7128e1d44009872c88a70d546c5814f0296337c213cedd1f5a0ab43e28fd0884b17340a981450cc6194c2b0835502964d0435c84c70f8a145216bced31e8e3c7c16b8cdf055a1f147a144238fd21f7220ec6870ac1102e319861e87db101471a43d98ee20f2e0748560875f555406c43a9832a06345e443a3801e51e21c2c86528510d4e1cf81f123c10c8eb5796f086431c2439941918322314218cc4471c890b8e37586e927510b866b78a5685a319dc4a842b3ac6a3762153c4451b7d0a8e9f581fa853720a4b568b12851f07c4a214281860e554450d426988825352130c5d32dd1095627183f084970e5c1ca895e8333122467d90c4826b10440ff4127882e20a2053c0a7033204d4000825b0ba2173c306860f05021d1c14d812704963bfc14787171ffe0f02125c3cb0771049e14d8381024e029c01b82690496098445d88f70332095485990ad0db2109a12ac2810702049c053803704d2092c13088b711e2066409a800106420c8c7d48f81043e125c12a429b814e0a6a147c5d10ba60a3a14dc81d104a0f02147c42b07ae0dfa140c127014e09a419e80c30622337a12ac45308364c52125c0a704aa3e2c093833d0186092c188821f18221ef43b88ffb028e30242998ff884ab029c19e826904aa40047c580c30cc6194c188821f184a1f0c2b78ffa84ab029c0cc9005026a000412a870d063e3f82134c2e1014e04d40008e6b05960664802963104d1029e053812705023e8c10f829a85030664093813500020b9466f82fb0536087c7d48fa5051e1bf4369828112521c7214dcc11109e304a147c5cd1f523e947cf86fd26261d5429484e51295094618f908282633e9486c85db2179029e061825107ca049c14780a7084a087c60840a7824e094406186530cc60f942b18c09014e087c0988eda851f0a3c061825107ca049c05384250912087c14d85cd181a14e425390c50a16301a053c65d05960114061865304a2198c1f28563024e0664604821f1f523e947cf8f870dba0a0401c895712b64cb429d84b109ca0b8c58780d90292029c7a9428f8186194c128866307ca158c093828f1db63bf4785821f0a723022147c0c304a20f940988489051e0a6e3e190b8851f030c1f284890a721f0c862413185ca030c32982510cc60f942b181270332302410f8fa91f4a04c47cf86dd050104c6016813112b614ec18f80d91f1a029c38693251ea5094609a800105f6092e09382e519bd049e0cc813500021834307812704960a5c14c82e504a20a3c1a982fb0e2e197476d8ef5043e20841688f12851f092c1d4828f052e20947f8425185ca092c14c828f067a030c33185cd0ca609447c583a91dc24004ae685631ff214e4188969684a3092c14b819904a20c7c84e425185ca092c14d825103320e941d988251f46433c83e90d3043e1c043e8831884970b9415181270186198c2e68653054e092c989875507ca1584810850105663b92125c127054e40941518f8d006a066481480c30702198c329901d0ac61b7429c828112ae256c996888d0a7609bc816821f075a253406e8c1f20223d74098826b032e3b941258fb0854f0a8c0938f8d033204d400085cd0c1a183c17d83531b161c5c80e87b70a6e20fc815902c8547049c7f082a3054e4054412902085031cdc29c875884d30c947ac425584b617442e78280824f049c134838105ca0954386821f0746554c1e183af1ffa0ac47f883d907b63fb41c28ff4875f0f0c15182a7212a0f641ed907d215a0e1620e849707090e8e1d182a7054a3c1a1d1cee105663ff212ac127033204d400095f5050e0e8c12a83db1dfe0ee21d1c3a3064640121d1c2a506463c3a12acff5054a3be2093c1350002049c134819904aa096cb4f83a31e1e4c941928ed68747173c2e980452bd109561a982af05660e8c10f82e5006a030c1d683b320ea425412a8179269a0f947b683af21190e8e10f82e5006a030c1d190a121a60e949a683e5210e3e14860825502f20ebe0538059129a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3845c946fb9d1a0ffc9c1893f1202119c24d83451a911b9630d947a8bdf10c42f786e50c29173e23583ff0c56173a372c6e50df637fc70587f72da6113c6b846fb909e3b1474586e788d60392372cb6717762f2422793ef172117be2f78615909e31ba2f7c5ef0c2a382c2268daa8c2b4e0c49b8899149a213c6f345ef96ce2f242268b9c865724fc443832a8b9f0fec24d864529bd15d639883af812e0eba218c4311d51137e20a88110c82074c41b836b0fee0fbc1de83bb10521c340d286ed29a209cc3b282bd1086196479e44c98a4615ea218c84f1d550fee9c483ff1b010f5e1eb82ed05e245a21ebd19705d649c21d4c29522210c6e51e842e85af25944b5428d80da183433785752dc50a2e34090032dd619ba140c2a71b9d03969c1893f120224cc9f483ff0382202cb4a849b063e031a00dc11101ca006c38e86790b521efc146828108320ea414587a32c460b5c18d83d7109e33ca145c5a902221efc1d484190cf2169ca86940312aa0a2c18d87b705ae0f5c67186e716f20ffc8db9281066a4ada1ebc41916260fecae991de875306b4264804902d50a06146871d0502039218dc257063643ea1c4c7952c590c6eac880450e010a0608893fb03b619e42d487b70f4a55c42bd89550caa19a4303861909be1374140838910510a061eb884f104255ec3ee81b1054e0a048f087612b210a3638e80e50f7e044433c85a90b4e1edc3d2950d2ae215eca0189550caa19a429186070c32137c26e828d27f60a2421882d707ae2084abd87dd03620ea48f08281063510c66738c0507f3111c684428d88320a3416b8cf919ce2dfc6028d2307f655921c4d3fb26463d9a16bc7f11346011487d40e580361c7407287c505ae044433c85a90b4e05ac18e87ab2a1a15eca0189550caa181c26f881d104a55ec0d88b1307520e2412d80df27090e2636c83091ac2337c5c68c171aba5bbc6af431d80965aaa16bc16102aa5ab48b183110f5604442d4857b0caa19a440e86148503097412b91e081cb006c38e81110cf216a42d3828106aa57143c982d704ae1aec2de831d0f3e0c340aa80e526ae037c38085112aee06b40878a530dfe195433483e10bde210c1fc85cf071209a40c88317233e0e5c8d043f987520a9e1538c34875330b45cd8dc51b96370cb0b8dc8863b1c7400d82812b8a1e4c16b86bb0b7a095c1aa81110cf216a42d393fb0dfe1c0403a81550992011418695772a9a427cb398431021e023c32a85ef10860ea46e784190b9e064418e83f907f50c768e7831d233d0ea61d4844d18e22dac62e8a5118c90ea66798ba11b6230d46f795b11bd10b5e1aa81110cf216a418883091e52055412d93fb0dfe1c02140c2810b520cf43e587950f260b1416b81550dca0ea216bc33d0b822e3c60d42818b520b5c0b081551fae1f2c3c982c5109e0a0216bc5a905ae056c37287cb0f2a4d841d4c2892b3624b436c8cde85af04442d485a702d61ecca8695710af6500c22e86550cd24e1416b8c1b1a1a567442186fa83230ea40c88b628df7373c2288c5485af0b5c686959d1086112c2278c3485af337c9f282d7093623fc96d844d16b6308c60f8c1d0c564ec216bc2d71435006e08885a90df6006c3d987088dd301240218168803716a4088801b0c3615bc33486790dd219ac7ca81db091608d200dc5a9022219e437486fb046208dc3358d6b23fe006c38f471d822219e42d4823b039e08c411b866b0ade1c743748d6f23fd1c7e3d9816e8e3b024cae081692b1e240a384c16f008205b21fdc3fb080a0fdc5bd43fb99f20fec5bf4701822205ac07280df1e4a4d721fcc701080e0fe45d247019b5210045cd46ffac460a2c4aa46e5821e1474372401b8026006c6b7809e8df704442d4857b12aa19acb4546e9822200a47928ff7021d1b9e6778ce90b1e33aa10cc1010cf21a5408882188dcb003400b80f480b7016c37f894e8dc720dc21f4679894619e236fc6550cb203022bbc4a1094615dc08046d98db21b7c16782e724911b7e92a82db24811b6616f82ed20990dc61b888588da702cc16346adaa7609ca355cbb9176d1a9e353928d05be490a353c2d3059e493233cc4a10ade0402312c58f13d9173e31285cf23b518968d985cf872a0e0c8ec45c19db20b3c17382e522ed15ce2e696288adf16a42bc4565802600940da43eb87d60f843ee8ff28aa7006400681b48737001490643918222425a05ec2c11fa602f411843898712474c94b839125250e261c491d7070e4a521c4c39b0712474229dc2af24c114de46b870b0fe114d600f801101d9133e0079594899307bc02181ac898f1bdca7a44b5a45e489c273922a892f0e8cb48955689131154448945288eb137c144445b8d0e591a22bcb170b2634e209cc6830271114e2d787790abd109e3bc86872c9d109608184b4875f18fca16439d8ee216f407485b513e20c343aa91271dcd0d36335865901ce167c088855d008e05a2195c0cb06990c2e27183ee842f0b149c282c3042e19ba177c0b526b50b5e3f98c1685ab08f40e796c4828f0eb484f40d98dba00e425840858172046a01bcb8510a22e22015c61f084a0b5c0a7861f02a605140a5802b006e0144264851506162094100403782a6051433186530ac200dc01dc3011b1500de0a78653028a054c33185612bb60004294814b0246) (ReplayFast.packedGroup 6 0x354c1ae8845001612443274845882e18e4349881103a60dac1f782790fc20ce4332866728010a2e818841716a62b745708ecd0c721a4c109938d2da2073c11e82d50016564c07c94b5034a202c03188791d721e7444287911fb23abc49d828b1d4a20ac4224925a81a0ee2426c3fd068a4aaa3f0c61f11ae5b1a327c3fd2545189e3278ecd17da18ec313818f271a3354238896b12dd1cf62268b268e0711346fb464f8836172c7668bed15be2b6c005868f0c4e11ac405894d03820ffc5078895112e226448693e9271e249439186e107a65a54381844d02fb1f44313868f0cf6172c05d87e1105e258c42681770e7a0da40be864e92631a3c2e581c10c4e202c4a68895124a11ac1ff93e92d2a1c0c50783d30fa2225c391938f0cf61134498938892db126c4b4c4091a092526347867b0b962bbc4cf899b165a189c4a681c107fe283c235880b12911ad696489350e46188c4af86b50bbd252e5f88ecb10fe33623daccd717de21fc76444db88d6252c10284db23e22fa2185c1cf0c82204420a87b526ce5b3c4db85d303060c2a1dac9691b3a0ed4718496999a632ac58d92c88b1711142c58e60917322d49648933271e22e45d892cb177d22e622288b892bb1114732494f888a398a31dc44d1be5162e2ea88550c7229944a788110b16074c20a8d6f0c76090410093ed01260234b3b8eaf1aa63a941a284a7089a485c6f983590e2b21ac0e9836b20620fbc01495f505761c54876843e8b1721544a7858b12ba25a45f68471040a063c313954b12d710246a9496990aa253c2c58cd492bb2fc466c8e130812355a4a7c00b10aa253c766844d12ba521447c89111aa525765328add19aa12346f9494f9d9a002c42a846b10162fb426d894d19aa22542d3938f28e63ae24a6c62722c1252e405846b0d1e19ec2e589f313ea2ddc31381c1141e45841ff8949912a225c22693e9271e2494391969507a6211c42587030fa21cec05d494396ee10246484931905e02ea3bbce391d962b9c5748623259224cc49b811f11324b448b08cd9091a2fc23b3c7770ecd24b62278e20925341ac32a92e09223119c1a29660921b19ec9ec937701a10c76184831d0619240e4278892806f00dc1fe8bac91ef1e6c68b47cf8312087c3e7907e91e70ff41fb8cee91df1a7c499811f25a223a62268c9e91cb111446ac44d1b79234e2268dec9187113414048c1889a36c245fc667046122f6222844d173122ee2228b34917339744488e02916f111472d48b5888a3972459c111277d22c62228e60914711a48f84893888a2efa448c1c1235122362268ca0911711346f7487f837a35f4a0a487d888a32d243dc44d174121e6a728115005121ce18f88e490e3389c1328de48a7b040c29e486f888a395a430c26527f603e408887e9270624cc48c955d089a377230ac6151bfd216e146861e90af560c1844823acfe368a1a1c34322f51fa676287911d651f96203952a8fbb202c23f47bb822204023dac6971ade3bbc24647a98c82105441481ff28120fc23d3c6570cd215721b7c5bd01d20d542da81d30822406c3b889f1061a1d54135809706de05ac0cf83ab017257ac01447a38d9a00a23c7cd9d1d8d1c7e5608ac309190fb61f6871f088a3a2a38fc3ed109e11147464615888a382a1f6c3ed0c291c2611d92cc87db0fb4384471da9fa5c521f6c3ed08621c7438f475b8ebe589a38fc78f0eb61d8c7458d6f0f46137c38f47a3906e1a1c20a88110c82074c34b8213259a4fec243823b16960a341a4861f06ba415c24a905a8f2b1f7cb69475b8eb6213c3bd938d199d1d6e65d938d1b92213c3ad478f8f1e1e8c3b1878f0f463a2c9f787948f47213c3d187a7169638ac33b8d490f37119c13d83fd0f3617823d3c7a71492291c2468ca68f4f40c420b8ccf0426073c43289b704764e542be96c5022206940808029158a2adc54f880b29151e8e4278e8c8f3f09ec3cdc8f911fe4fa496d91230d3d1e5622787f28e3b0fb438e843081131bb4044471d84461a643c7871d1ade137c42a871d0f1e088c6b784df1d1a074c9c5845d082e20441b583ef089e286c40881d304461a643ca8b4b0492360c96c8eb52bea14742ce95ce8f2b19044f885bd0eaa1cc41b792c31051137e26f81211ddd1c763c7871d1d161e549f78ec28f2b113c6cc471d909e3a3433b844f14363b1c71587710e3a54444058b4b0c52080c2da83551d421e1c39887ca8f1f1e3c6f3844d1d151e3e42787728ef711346f447738eb637a23aec5bd0d7627c23adc44d1d191d062268de68e6f15fc080472181965c0a38ec677090a360c75a8e2b1016544410186290f0e58d475043ed87da185630a8c7087db0fb4384ce570bdf213c72a43ed8e0217bc1f68709271a06c49c684871d1a1c7423787370e4237a239bd383127e24041fa8c971a911c262f7870107da1cdc74793831266047c38447378e6e01dc6674737a8ce32ea384d4c3199d0fb621883ed04ca121c0d8884f1d8a1c24745846f1bce1c860c6840523c51c261fa9383127e24047458c97089a33b21f6c68707da0dac20987f725c25b4c3b98e2e87db1a6412381b10e121c8474783ed1bd51c86a338cbb0e3f113464e47098e123a3c38ec44d1bd51c261fa938328ce24fc65d960919151c065f186fb909e2f822f7c5ef17c638ac37d8c708dff)) (q (ReplayFast.packedGroup 6 0x16542c98d332c6a34ea062c911163102b61098b5115a238c45698d4f04f60ff4235880b0702106c48888f911f64fa49c7889f12c20f3c9c481c503960d843268649105620b4064817b11ba218c21f80fb018a0adc05645718ae24b24499893f271e24042c885f9101611ac2f0884b0f22350a2fcce230b1a5c5a2c8cb2d1692202c328457196a2353c75b8e3107fa202c7c44543a92e41fa2a0c67b1d9638e45ab84af8f36355a24ac51d0b3a573ca8685790f2618645fa42cd81760b342be88951e7211742578495089a1c0c6d8880b1bde42c46f04495820208ec0e78641082e25e4b628495136e0624a628aa2895f12bc2268dd8895f04043208417155e25e224ac1010476190420b8979296a1b1c3668ad71496280c55c814b0f421e4442642cd81fa02ec44a857d059a115e3ae8278859b040407c823b0c82175420b8979136e52d435f801304ae096c4e9814b099a0b342de8a151422287c50b82258f22089205dc0fd10a602ea19cc59100fe567a13fc409192d05f603a9530818f1cc431e8d34817703f4427817d118605f444980fd02fa257413f92c9126e226448989350e4624cc9c78623070219ec2ea818f0f2e111406887df093a129445c8a711022104ca198e4b27862a842de8b350b2a01f470c9373279a17fc24a80c70bf21bf4417882d017509fe45a817d82fa09fc381888b259224cc48c938f11824fec96680f9049a044422682099bc211bc3c882090ca109fe0be827f089a28dc51a8931174109fe5f88ecb1bee1014ab2417d82fa4e3471c938d17624e34718846f259224fc480896d068a34120bed38d04fe0e0433d833902fa25245f484398f362e2219ccbf103820ffca938eca84ff0e0413f817d17d24b2449f8901051724445c4417d838205f213fd38d0eed05f61ff952715a62b440be4279889e286a103c3ff07fa2e2a07ec28b10a203f20ebc54301e505ce42d93fa81fb0a2c33d87b504fe03f40eb817313e653dc46a417382e619ec07e827f0c460a2c3da81d711de002c20a81d31ade19049648933089a113c64f8a2d146228cc6b2910f164232dc417882d0f1a2c9435a8189030e4d9c54f81fe83af03f40b9827f05161ed433d83810fee075c005881103a6294c24784450f5232cc5358a6d0312443c590882f105a1e3435a41d7851603f413f87b5259224fc48086230cf654444888c8e81fb05cc13f828b0f6a11bc2ea8697039e075c00588111ade1054777830b01fa23949648933119a20dc109848727f60fc407c8279089a10f4a8b82b7067103f62ea8d6f0d2e3bbc18584151022073c32092c9127e221c49a891512664e3c311846f0cf61fdc13281bf105211142278a6b14da2ccc6bd834914a239342c980cd0f9e3f3c7ef970312ce1b8425780fb01fa192c326820710c61504424895b0f121d5a0ebc27f259224fc480844d122233c414587b504fe4b24499938f259624fc48089111a2a05cc14587f70f6a09fc9648933271e11bc405884b0f1a4e24416882f1056193449f8901122211340e7888704263e543dd844f03ae10e43f996d3162e115c3e74439a59224d439186230cf6177c24e86b51432265cb6995291555075e1a48b1682e709fc1458571001610e443f828b04fe15c4005843902e611144e241738baa0a2c3fb85710016104c1c0827f0872091c40892c9126a1c8c311867b083620dc1b583bd07760624027895f0bbe06bc37081730302075c79e83ef110221a4908921c90d30d8c3e8886911bd10e63da92c9126a1c8c311846f0cf6175444b81b1147a257c22285df0dc22354966848727f609340a1814902a20444091914b21d6479c3ce80390a6613a48f487910871225e964893f120211bc1328445177a225c24d84091a29225e1a289ba8ae309fc964893f120224dc44c894d09bf24445c3427f851609fc26f88d2864b0c942b84895822215f2448cce10ca1137e5658891112a137c45b489599a2002c968811f11f224446a648919122190410e8417159e2b2c24689ed0692002c6a6835d07fa09ec82b922324ed09fe5f3827f19a2384c2048d4c84ff234c1458ab10f6905f6237880b129a0ffc50781c1088a225444b8899121a4fa49c787230dc25a541e9827f02f92ac65f38ac9159a24c4005889184ca22da3daca231d922b8c4488cd7040a11b43da91f10016137c4a748919d922b8c5728891091a2d542228e6304ca002c33d879b1aa922467648bef1122002c132894e955306240c381fd03fe092454fc161012605549f582bb2cc90c2e20a81cf0d2e190411d8fa70616083caa04209841221223ddc57d0f76123252fc81103a61ea2529cd6f09bd080e405820294a31fdc22d87790cca20d438586cf06ba09b47944a4d8fc20fba524c44d1745291e2268db2947b06540c78b9e944711346fa487f889a58046f6887f193d27d62278d6493e7111465949ed969e2b3c565848c938b396c5de887f196526ee2228d14935b11142268dc0933f11142268dba933711346f84963834a258a0e8c1d1011a08024c3c4a70a7d25be10f853e884720dc4068373084525ae2228e5e92c709ac1e04885888a2f02422c4451c09193e20987f7282d0a2e14588b08c4f22fcb6f458ba4b200a225cc7670abe158425c948e851721542c586270c762d4c76684170516335410284712b265c5407f88ab119e) (q (ReplayFast.packedGroup 6 0x9ec81d94b323f91356b0d8ab31c3a34f4014827b068a40ec0a591f889a3222c31985cd10721a5c26a881103b64b3424393fb0c3e03e4088814f029213443f083f107ea15042a18bdd0b0a512c2b7d4b70d41150e9c189331232512c75d45419bb62f5c69e818d0c56428c9b980811d3d13d69c68ec709b63b2c5f89383127e240471c89111aad138e70d827b1a75136e0e7823b03525b1225ec579020111fe1ff84091a01115e25e85ec840f0464056847f109e14a4141820712b90c762568844840f081c69f8456840f18cc34185cd0b6a1a5c10384d51022076c966848727f60c740a484d909c60fc41f988212af91366398952489ab3b2c26a8a49031a37da26ace3909932924256c3ff2ac1081e5528213271a04a43fe81890272179c2528ecb0cee2b9c31b84ad040e55845f844ad9766385c7128d070102528a0bdc697091605ec91193f923f6297413d8a0c88ff02b442a894f0d0e14a434b8213106e0a0c2e687f508bf57440ba92e0876b16bc26c4377888a394a1b7c3ed1d7d0c7608886e511650a0e1f68ec08317102403d818b192d07f6a48801a8397201c4234193924a0eea082c2bd05761b3c01488151a2503f63c984c8815b03f4429810501fa02b442788c2815b07f407e80ad03960414427819311161134238820523e2230420a8d6f259224cc08f94e30372190451c8279038e1f7c554937c838f10546b788110c82275c414872b0e4a1f143db86cf057a0c720e1c0970b765be20c9c84f1119041607e88530326072c10e838103fa03f433d85d505062044777884f06ee081423883b529ee2c849648d770f0e24cc324882f105a047caa294e301f2071c0e18279020a0dbca868b35274a3942082c0f9259224d448a878714ea29c433d85d51c9e041472894031c964f0ca62858f12dd0ed642788b486ef02b40c9887c8507064c0fe80ad01fa0a0c427845f06ee0ed47014377840a0ed48f88e5c850702b40c981fd01fa213c1da8cb4832703f442980fd0396213c8188417043a19040568193102235bc0e9836b1dde0fbc3f086650cce0fac13c8f3d057a0aec9cf82830052069413583b8832707f407e80ad03960ddc427819308fe188c7f592c92cfe2cb223fc84f08fd064e07e81cb109e02b40fe827906ee11c41029031070219ec2ea847f0c462c847f592c91aee1e1c39d8a5b14aa295c52c8933105a11d408f95451c36538c07c81b9038e070c0828e230b523c747e54105a59224d448a867b0b0a1e2c08286b50326087c49384ad25d511fe1028e311a9e202c1fe847e86ef0ddc20b821d1dde19040e9881106d60fbc3f083eb0ff61f7c33386650cc6194c6b7884f206209e479e8cd3057a0aec4af93d503120a0c9b3907f0052024c12443eb882e074c408836b07de4e2c6b786410cca0dac40888290e561c943d587b707d62d1415e8e2e86ef0ddc964884f195624fc4808911192111d63b885b506aa27c42de87cb0e621d521bbc84f19a507f607e884f01fa02b40e5895d109e07f420b870283fb1c0c42981fd03a64e2c22e881106d60fbc10e8cd9040a19043f0860d0cc63b2c9648933023e16cca70898d01f22d5c2b78eba83fb214c66c82051d96228c71c41e5901e20343b041cb81fa213c07e81e517e2214c0e581fd082621ea0fec0ad06ee07f20f2c1cb07ea02b40f28e2901fa214c0e580ad08ea104c4464475815a0ddc66941e587ea384c66c41cb81fa213c0e580fd03ca11d4449807710a622d223ac1cb12b90e263f083f083cb072c056887c839703f442780fd015a072c26a92c91266047c1bb81e5040a01dc2388b212a8a089c3c381b910f603e4408836b07de03fc4c68aef17b60e2423a895483cb2ddc40892c9126e22640c787970fbe50cc4a18cc5192202040f244d581fa02b40e5885319a611c45f48a4f0812353a13ec08121e5072e13e81ca892b01dc43d43778d32136c5d88077195509f634c894a83fb136c71841cb90a63b2a056c0fd109e02b20bdc46708c23812062c8f31a02100c6d640bb839e07f49a99276815b03f442980ad118602b405d80c5039605ec222867b01fa02ec32081cf082e4b241668811127e221c49a872314e229d423783491a2e0ddc417882d04fa392c39894330fbe257c8e387cf094a163469a8e5084fb4b2449f888712720e0433d85950f9e1ad4404878d09aa1c6c13e870486ef0e045388a75092a4b2449f888712664e3c347867b0b96575c424884710ee39443c387890f1a201c28c86b513520dda24ad2c912664e3c33d864d0436212442387890f1a201c35a43779c9616543e742cd888a23dc701417b882e1904222817a839702b445a41c5839e1a5ca7288790c4e00a20bec0cd258905ee59a8a7714e625e2062c95d015b02ec0e786410baa02b44088415271a121c9fd941b07e20ddcb669324815b0b34056870311161cf446092c9127e2404235844d0bc233ca056c2cd0176190407e90310a8215c40568623259224dc49f8913110e031452d8b2d14ae0d2413c8d0502f6071470d85930672567c0be8e14838b105c0e786410ee2167424a8115022600a40d2854282f71c643988e1500fe165419c84f5027e386c25280c981861dc46b940c581764b24499938f127e24044438381039e19ec405846b2712212c417882d0f0e03142f08a0714120d243c686b50f9e) (ReplayFast.packedGroup 6 0x1fd442f95d108be19bcb1083a300a255eca2b80191f5e046c14685230c3e4ecc47092e083cb11ac5a584d107da368c49f89010bc21b9c5c140e5823202fc34b80ad097e1734319854101ca073c0f2843907120b8452d844d04f236c43fe81a9225a105c69f842320fe0f0470d880f10aa09b4aec8923163e388a21cc1cf0c66173434b8b2d071320442438415071107960e7867708720794226879b19e50796235880b0ffa06a48969031082e34fc21193ff20fe127c32a865710aa09e41de83c112ca09b42a2906503ca42ac9d9884b08561e1c3a845459306261496d89011b46178469d44398e7a26844ce81cf0ffa06a489690311a7e108c9ff907f168e186432a8855008e32645a4933b00c65612072c119015a02fc2a0824d259a03945968bb1270624fc480846f069225b2072c0bf015a04642a080e50cee1b9c21c40e588d603945774541897e150444581cf0ffa06a489684171a7e108c83f849f101e21545a8827920ca0f04756826d2bb2248c58f8eb68a8309349668e3108d62d445f483ff0692126c47c93e91882353a25fc77b169612fc0e78ebf0a824e34715454187da368c49f8887126a227c499938f0b264e24226864d1bd2229426cc3490f9d12fe12692cd063b3afc71586e717c504660568119097e131418e8d6913590c7618e896a898b111472c44bf82322572257c4451c05108e31987fd035244b420b8422892f56e441444239a7e56ea08cc0bf015a0464211845f089a213c6fa4173902205ca211c0bf089a2d5c7658df70cee4e342578e38874f1734510868326025b2218dc5ad09b10b5e40793b326024bca141c5850ade5572103c4bf0bd904665a582831d8219f42268deb271a38b43cd8d4a817f02b405f811910a205ee42988b0823321444298ec310a2214c31d823f0d2e214c31c88510cfe084c08c83a70f0a54242e68a650b4e1ff416b93c51ebe1afc26293f9063624b4a13815f061d02fe0bd8697015a081c05f8423092e15042a284450b22073c11d939509ea16ce2268da68b23150421188bc8a8b1504ae8849f08460f0c222844d1732289411d848b13d515066b48423088a13564818bbc892f081c21188c3040e108c26d8892884718cc2e686970426108c41b869d0d0a1fd442f95d10cde014422f84d52af655f4b10817f089a113c37192e1171a0af44708545092e4ecc49784ca89ab217cae88051042620dc34e81cf047621940d093951f2a00a2211c44d0846136c384889519e636c46f0891110162242211c4230cee21ec9c6846f17622e241fe879f1221108e44584db17d102fe056817b040e02fc222844d0846135437385410ae3213c6de454183be18cc40082090a4f213c00544d5884610ee222884f1cb5108e22288b5270624fc480827f1a2d0826ae887f50d0a18cc2e686971022076c20983f30e16406c3758503275e27fc9e240bf83be02b40bd82070c66173434b82130846082441b869d0d0a1fd442f95d1017e3e54abd957d108601440bf843b0dc623840ba852f29ce0c6c9d9892e841311349c18933271e246426a852727f603e408882088a4f1b9c6d844d5a71a13541ff896889ab4e0c49f89010dce325c682445f8d3a02fa211c21303be02b40bd82070c66173434b8423089a113c4458a291456358c41b86850fea217cae896d30cde210cabd83a300a21dd43b2817f29ce4ecc49785268037354400d4423815a05ec103938d157e02fc1bbc3771c6102fe3fe82130b9a1a5c41b80bf0d0a117a1bbc3ff1a9e31049d18c96840f081c211861506ee11145338a6906162eea1bbc377270624fc4808207088a09fc6884423840e108c222844d14ce29a45dd848d1b71108e235820707fe07041bb85cf088a18ac9c18933126e4fa444c969503d60a64688437786ee081e103843109aa108c2a085710e124fec088854317b115c65d588951c3e150e3c885c3214d1506713870917bd108e26a85430846081c218844d1bca15046d544d58a86081c218880b09aa11346f28b9d112a366c6ee4543884620dc109838104ca3e543dd854310e22eac9c1893f120209fc67f4543884620dc1098f950f761bec26ac46b08460394268c84f1d79108e3bd938d1c56108c38f8be2884711ac0728ebe840f081c29483ed089a3792103c52907da3afc3fb96d3089e365a0bdc20702f50fce408841310510e9e2e688e10e89081e42988511d9905ee10380ad09a246941f984230b9a18cc342885f2ba201441d381cf047606849ca84c902f635bc26a44c9839e08ec9ca8697042620dc44a88650cde1e8c29343a7874e0c764d6885f2ba206243fa86330b9a1a5c18e881103b6104c42788290e16140c3758732874f217c0c487f50d0a18cc2e68697017e55ecabe817f074e132452340bf906e084c7ca80be8a83213c4304423909e3b121f9d1a51d8225ac56b80bf13350e9e408848728364d141f940bf8d2e1a1410985cd106e19bc42f95d100a21fd4319842325c2068ca73852f11c24ecc36780a30e5200a441480bf074e1b8a268c207015a2154268895c89eb35bc77784d5882a25ea18ec31d1109134610984f50ef6222c26881cf04761c242be8f39112a2194b0d93952b82117408084d50a8229746d98d071c4a00a420183450b0a06840f4936d1c2d15062268101039e08ecae093951476378c67a80290b0a)))) (q (q (ReplayFast.packedGroup 6 0x1fd40e4844d1fd6080cb3e86290f0e113c5178d651ba65b4c6eb90ef0b0a2c946ef80e582164dc203bc18901ca03f403b95fe81fb29240b984ad1b650396072844d1935039622684ad16dd03163a08037843a1fdc01b80e5102203f42e686330d0a217cae895bd07e620041718189035603140aa8445025201dc5de4129978204a468c41558cee11146408b71081218ac9b98977010206e42818cb0818b104c3fb836b018a38ba07ec03701ca19dc07e8ccd14a61314a7b8e5481fb00dc0728ccd01fa01dc5f040fd97ca505422e84630c9e3962072c03701ca03f442f81891ad219dc0aa897500ee137c005415582aa12b45f741559a0e2ecc094c4092acd03f642f81891ad2002c2568b7481cb00dc33b8ccd040a52644b9800b1222351a01bc7f7157e00dc75e86330d0a217cae883f305c606ac222844f0fe6396c062c4130fee0dac97096d307761d94a7382570e52534201bcebd19a238cc6b4803717ce08140de93bd1279023605f80ad011a031442a80e501fa04a40bd815504fa074c10286771022113438184711b063784497871d1ba9055605680bf011a03140aa885482f7039439e415581ca2232094c0e50ef503f644580e59022092420980fd0252039431987fd01260fcca1987c5014205540bd8b8917a60d4403f90f082f701dc0de8d571d4e1024556415596ae01dc577412981fa104c408824901ca1ff40499433014204a45bb8c91128601ec879412981422bac57f82c9160503f612480fd0826204475f8b511d961ff4049847128662fa46a78ea3037a10241a88d8881fb104c4088ccb0ffa024ca1980a1059903965a583ed199e03342c98a1c818b023405f80c5111a222c33b844d164e36c423492d1023e24cc4a88dd50e06080cb378da30f0e0acc6f040c5817e023412480ad018a024c0728cce818b03f4094820508e256fc113811f12660c7431987fd02aa19dc03b869f0d422bbc3148593018a2f4a0aad5bf040a11c411388a92772226445a8b5117d238c41ff880b27be0f4c75183610bce3ab4877818927e24eaa094c17b19a503f666c8bf103163b2a072c20516963afc1b780cd0b264c5a062c5e717a9024e20b86410ffa06a469f912d03f2408c24b408d817e03942e6863310aa04a414582d5040a031440881d31ade105419282e1111619dc22688c304f2071c3ae8cf306aa02343f58dd90342069c961898b2bee14dc6f086cf0b52042c07e408d83a60c9420a8d6f0c664d9c0e181ff030e024c046815502924fac43582bb0dbe0304290944e818b0b540948377018a19dc4ba844d19e624446d840c5840a03146a787dd1c610dde0948702864b040434a8d7485c318cc3fc967885ab04a405f888c851f16d41ec428b911a222c13ec4950e0508a61929544825302fc07288550c6608743fe828b102256f420983f32866091c3e2872b0f860a3c0b7817101f2030c094818904fa4da41028229114e227c110827901d220e2114c20528ca2344114427d848e104c408943316ee32444a1827d198904a63fe86330252529c2f642cd96e6330c64682c981021024879428f8b9a4bfc99a428b81ca1ff442a828b0352105c69f912d2882070e04b87312976070a145c0bf051e05ec33b818b17e22ec44ba828a851f3b2c1bb8be8806f11fc01b42098e62070a0f4c1a7134d062e03b941508d238e20bdcb7719561b9c66c4173837a1682072c0ad0ef602fc056885501ca3afc667878f1cad03960728413102208741b58ebf0cee0fb4294868902e619040e98eef1ade0fbc3f0860d0cc6199c1f587fb199e08144c58eb50b525204b194173999e2f8c03b8ec681cb3afc33b8e2b199e3b1c4ba89111a9102fe0728851017d046623583fa817f02b405f80e502f605cc08c818b10a618ea0c5c1a905a904660b9811910a618ec429938d17da564c3fe8f5f268e06245a981e9031611ac1ff81c107f6126c32688f911f64fa444f9695114a138a0f4c4b703d2062e0c58d0483d311ac47e8ea482e7214c761411990a63b32072c0bf015a039408c817303d235a4222844d0ae107a622285ee82e710ec34b824d02e6173431986850fea217cae8880100a211140f4957d2af60e8cb109691003205fc11882091022187c08d828d09ba20d49d782c91442238437c80ef23ea34341878d5a8413217c0c48209088a16ca104c445089a12b45cc41e990be062431988010412149c22284ad09a905ce21d8b4b07da368c2228bbb127e221c2c983492b3e01ec688411981ca046405f80ad02e6230c33b886f117607a4ade82cc83d321bc45d828f0ffa18cc2e68697095e20440ed841310aa1f84a1983f108ba11144498d171c960d24204859503d10a3e1708d3f051d0b863738892851f11ac2a292cb1c9e345c6d181e5a72617820b9c8b501cb046405f80ad01ca20dc0f28641039e0a3c17085cd0d0a149c109869702e50b86147884f089a379c9c6800a851f07940e78641106e084c34b82e10b9a1a7434287f510be57440d38f9525c223840ba852f29ce4ecc281861f10520a341478fae85c307940e78b4b09a20fb46d18933126a24fc9c7889f110e4e24226864d114a213c1f6859309b2379a0f2c83704261a5c12682e103ca09349668b4b1c4e2eac9c1893f120211bc1a4849b081233fa0f2c24d106e084c34b81e505c31734319869d0d0a) (q (ReplayFast.packedGroup 6 0xdc3c483910f6a39122fbc0371c162fcc74743918f121e3c1c884f3806e39121c8c0371d3220c41059383126e22644898933271e18ac33b868b006e2e5c23d85ff0bf617dc42495d710ee1e1c7428519072226a45a08e710b2a386403e818f09e63a3438c86fc8f6b00dc7078bf31d311e8e243947e8f371e6c42787a30f5300dc3c48e99270624cc9f4938d006e383c6208d26867f1204707433b867e0cea3d1c79b109e00dc60d878b806e1e2a3cdc79b0f431e3c3cf8265006e4e0c49993e91d2e3494620800a8f3f00dc5e5479b806e306c22480371c851e3e01b8e948f1711247224789806e2f3233fc6350cfd12862508f248b4319742d043b58c7a0ed2082c25b020902ee11d80ba8993359c26442d78c1e0b5a14dc381053502b633a80ac89eb074c27a430b9ade0c2a02dc2a100b50e761aa839c8f0b0b744dc459f84765a9a146c61305190d3628e859f021e4fd4108820f069a00a23bdc6230c562d9a36fc63f0dbd1dde6b48e8a8eeb0624b624765951a2a2c246474d94fa29ec246473788e21cda3a4d4632595162e0e796f30b1502de0e780b726dd0bde3b882b306da16d417b474597fa00dc66047418aaa1f9a39ec58d1ce91cee3d087ca859b3f4c16682c08e6f23e44ba811f271e191c3228f368e673a6401b8c7c8e3f53dc5fc471b8c46226a382c25b2a3a25c2381c5cd0c661f8237ec7fd0c660fca318c6310fc11bee0d486350fc64eb4252943f1c791b9e2ca85931ccd081e318820688af18c422b46e59c12040c59446df8822074c0d2809503fd1b364058b288d6b3b4c0538eec880310040408c412a1e07aa226c02f08991a4e0c4885f03211a3e4188c4c8cff07bc985467d9022074c20a83ee8cf731b433cc0371d09193e74a864b806e31e231dccbf006e2fea31cce7d2596381a231d01b2bd2118a313c849109620c44058e028c4b32ec01b8bf68c2f2cbc01b8af48c2b2cdc01b8af88bf31bfc2af4477997e120c70741e19d1a39c42538e7a826727bc23b8ca4825b12ec0f04125824a452409991b8824b04b409291928bdf1d1c17d86f30d59170e2e1858f0b0a39a225ec4bd13a917b60a094dc897b00dc54344a383aa5242250c4a1094612f22e1ce6d0b063a022d9c61103fd169e17c8d788b431bb413993c9001a013c09a8f108b231adc35c8caf05110b1616582c48ae302cc17c951e8adf18a4312454585fe547a2a0cafb006e2cfa29ec06525f5140e022909e81db0b2c07644f78cb22e52138c27119ba1ae4a9d44e38cae445226fcc63006e39e226cc659299508e60e7823889ab349401b8c1089a33a4401b8c74846b093411a44c584921c3a25fc5c52126171a257c7070f3a1e64656874928e24cc2256c15b0e1d125e1428287002e3eca205c5cd08150ba629c82e8892b54e4629447f802e003c04f434588fe0d141a38b3e88ff2c5c1a48d2485870b2c161447399fa1d2c893887488d310d43ed837e88cf0114687446383ba0fba050c09d01421904b6f4453885e35e2227c25b26024ac2226c1e3032d111657d834918a510ee05482dd01b50bd617a951483ef07dc12644398de60c047a642e980725b8425840dd80720ba429c80d9265e0372214c70728090fee0b285c687d70fac622847318710fae2308467186d03fe1f580ff020e2cea1f5ccb9160106160c2866e87b3032c0698b4687a71d3441e43a385964b8442192b10db10e26165835a86ef1214505913286df39bc2538e78816f02dc11b436d86aa03a4aa4432589065972190c7911d050c7628e96f485174c0414542f7a92e043404f42e38dba336a170c101022219e453742d5833e0db4a2242cd842208e2164d36d034244ea159c35501d25782153cba7094e2ea2151c67b0cfa10c2145d533087903862bb8fca818b0384062426984d20a9a141c0e908a509f6019891e84f3050ca6d40d98a720362068c67b01a1089e0198aa683d318d40f441f98b4629e20e3c80f163d070e30b93d083170ba44da418786aa263a09ac1d3026905ee0d589a682531e4429e40fda88a0232062c5b5085102fe2c687910d1902b63c88282811b073c11d9395054501de25084a30e6d00de01b885300ee023405695bd017e1fd431d40bf811a204403b8037015a074c98684150cfe173431c86931ebe20a417184f72e1102b605f8037015a2144766847117da556408f88f904fe354a056c85119a9023601b80770cfe0234b8988510c750236046803710a2002c5f68ecd08d2080c1ff88732b11023601b8851017e335203bc03710a202b47614037811a213c04680bf015a00dc03b80c501fa04a4222844d1b7a05544fa41738a060c82094c8e9089a204442f81890fea1a14319957d2c42574424f80510746077409484452d2217345cc8813089e2e34b6992e10dc6539cadb92cf05ee1ca4a578b7910523e749954129837a50544bb845d2ca903f6062803701fa1134094899f02ab18cc34287f51022105441482e31ade574424f885f10265b4c97093c10e524b3a07ec85f2c42574424f805107460774b4887f50d0a18ccabe824702aa267c42f95d100a21fd434286330b9a204c07e4155889a04a62278d6281fb127cb6992e10dc6539c96782f7295e4ef47dd4077817e02340568037018a234c42f807711d2111446a8a23001611c442f81a10cee5744028849f0312) (ReplayFast.packedGroup 6 0x213c29641fd909e1baa094c037025202140a8c84f03fa3a62094c0ad006e1c6c33b81510d3e24cc48c80850d2e3bbc094851d0b3a573c10c822d2a1a15e43c98607273e1eac1f94219810a167428e80ad2b9e10440e7881107e2577c1444209810a213c1044129810a00dc42782091d3239c40948e848413006c01b8b4083a35934b284151806e1c6c33b815103a2290c3a48a9883a302b420b864108360c620a8c01b09ea02b205bce7b298a39c200dc0ad010a006c05b84db039e08ecae09395006e08240a882c8816f02b400d8085012e26dc9b685bb1df608ec20d830b082e1cc42b2851100a2122c9fc401b815a08ec04280b709b6006c08081cf2b820c2c0e893f90836122a0e8c03702a3111c51340b7888e02b411d808502a2006c05b8677006e36a46e18dc72b9624cc9c792cb1ba10546056803702a207443a68219298a2a14541848c84332a0453f848c83a302dc0568085083608cc11d81cf2d8a0694320841703a20a1410085b5006e1964335866d04325304246815704ae27f44ca821082a302b411d81cf0ee902de18580ac810b021401b832a8147106c2238280810b12ec3b180ad02a202dc042841b006e122c11b8189034a067c0f78edf082e1fdc1088d690c821a5c1ae80a310524f3c3078619094a488c28a89a30b023f3c69040a38c821cbc39488190145084612e89208147073c34b903f275e116c4a380a30ca6174478640a3839e1a5c81f84fb0146508c30f96bb12e21c14ab68211061a210414642378fee02b420b86410836073c34b907f077a590c1f18697015a073c320841b082e1fdc1de964302e641fc04a8075078241942458677006e20a430c880d06fe009c96a80f91dbe09b496793af1086116cad6850d0b021a84499893f271e221c11b94130c710f8e40c941c83fb19dc1c881fd0dd5054605b80ad082e19040e786970d323bbc4088d6f0dbe1d8c3fb81bf07e61cbc394835d275e27fc0a88edf259e2b5432983e3075629321f1c8570621054632087f707e61cbc6b78eef0e524ebc0df8417026a0f041de8a5f09fa19741f192cf0ca62b5205bc0ad0836073c34b8677006e592c3508933126a4e3c44f8723016e1d8c6b487f70e3608dc213818902a1109e1058677006e088476f80c3114a18e41f694ad294108de5a192cb1651054620b864120fe0f041de8045013a00641bf85d1101a5b7a05bc6990cee021401b964b0d4224cc49a8855113e246405686410fee0fcc0df82d52b7a35bc40886971dde00dcb2584170416073c33b8699016e06240d282212d863b7c06184270b8e05443f0870d0ca61994786415186ba0fc41f7822d075612bc65480e1161634a468f81291a3502de32083f305aa56f46b788110d2e3bbc20b81350782297cb3b925b008a10a41168029014212fc03486631f42431c85c85792192176c3f44085815a105c320841b039e1a5c01b96c50402010c3b187f7046e4bdc0a880852542095c20d80ad09160d7405b89991ee64852042c641082e073c10096c500865bcc34b8eef102235bc1f981c506ba162c9c085ed010a0fbc1d596f0846f106c27a848b0c82105c0e782012d8a08dc031960489eb190420b81cf04025b1440880430d2e58140508063117d12ee05680370eca0cae2238dcc846708ec119431b8222364218cc48b016d0c2e0e7823b272a1a5c27a8eef06150c5633b8595065625420fec6230e91063634b961b117e488a0a8c5d1101a05440504173901e50c20a8c6410fda203461340ad815a05cc0a8818d0c564e0c49b88991fce00dc4278e0e831b05cc01b818c815b1a64056824d259a05cc0a88037109e0c620c6c84f179905ce0c6879f0c5605cc9c1893711321e5a0c6c699015a093496681510f3e063401b9383088e24dc59788990fca34220a8c173006e1ea46e641498e060fc2056c7a1015a00dc0a487890c564e0c49b88991fce383a0a4c173006e373a068c4d70f365292056c31503fa12ec9fd92cd01f205440888149109e00dc74c9383126a1c8c33b80370cf202b43c8868d0b1203441f68e7b063639c2068c03701a239c425295368f53213c6e744bb89761e864278314897700dc18c8173050107f618a81730cee00dc4d789b1179e07f49fd92cd01f20424086811102862f1c3c880ad0d1a2f142c48bc3179a4d8c25d84b7005206c41ba944483fb00dc0b98b9b088e2ed200dc5a903fa186c0ea801a83fb04449ca81fc8f3718f447143158f3e18ac0b99383126e226418a8797806e37347f3800a862b1e7c9c18933123205cc33b80370ec6373474b84471c864fec24392cd01f2053c088879d06423a0caae868d1cf255acb40803702e637342238e43031a3a2c0d8879723d247747d487df062a3edcb69938523a91e3e405848127411bae01b8e8c8bff00dc693452d806e39ea0b9c52d109e1e840b9452d8f5205ca1c8c0371c1d05ce3cd839102e617fc29680370bef213c721452d909e00dc296885f031217dc3758e108bef2fcc005452d8fee213c29680370bee38440c786eb921234a22ffc391109e1e7a0b9c391109e1a5c01b81db02e617fc72141aba98a38f20b9c8110b9a217cae886fd03561bac0b945ff8f36213c3cf87f7109e00dc74b852d806e3a2c4189383126a1c8c44f820b0cee1a2c01b85cb00f2034443380c3094a14b4a508e788723))) (q (ReplayFast.packedGroup 6 0x6546734141806e3a2a09fc213106e3e543fb84172062258cac3412d8d8a1b2c3cc8576824b00dc7374041803601b40898213107600dc08a806d003602b408986871ace20dc10993f50c1a174c092852907da19dc38d81cf008227ec9fd947b0f0e1174284880b0015010641b82130d0e4fd42e9851d0b2e359c33b869f126a1c8c05681cf01f2046cb6987790fbe3f7c2ee8821094a3e540c485632b0e01040ff41258a3a1a1c34c85810b2a47942bc8a7b1b5e1db4ac3804d2855046e33b803718362814390406d822a05444278115024600dc0e886990b8a046c545801b0426054441b86970ae61a1433b86a1126a040405681cf006e1e74190922d2ba2217c252818900a206840f794a9227e01b405f8e7480db1484510854700520b5c092806d0815046e34c81150246171401b81d1003602b40e786970f3a0c84863864102361054408848704a9046e01b871b022a048c0e8801b015a073c33b811b01f21b94a3d880b08ba050208dc037064219dc35089332d423a0a08ac113109e03f600d80ad006e03f444a8b3e81fb00dc54580fd02261a1400d80ad0b9a00dcae8885f022a01440d084c9167d045607e80ad03d2044c080801b042600dc42f81a102922cfa089c037010b2a4404240fd806e2a2c04640c98c6a17ac3b58189094a525200dc01b006e29842fb8084811b0214056803702fa023444a813c816f19040e793fb082a204424383f1022a257c3ef93811051025626b86870b324ba49fa81150226174c014809502590236042808d006e04f2046c0c9020202140be80ad027e00dc185857d1e72023407c845d016e062407e811b109e002c6cf8e788237188c056830b012e021433b80370b5e1e44293880b109625f44c08723119e177c25282830a22306c398833b1a4903f64278e82819305f409f8677006e0324267855301fa185459d811b03764fec36640fd810a05f4056830b0afa3ce407c845d016e00dc07e871b0cee0894704880b109e0506ab583210a1103f64278e6e819304040568677006e02345a58b3b164618540ca95cb126a1c8ca5e87df01921b340dd408d8c82073c11d857d1e7203f404681fb085600440a58141064505f60568641027e021400d81cf006e298c30b8e411b6a08ec1858195046637e432c86670cda083c04681b52b1e05f418d834d035638ea0bec66b1c7e05f471d96fd1b3e38f20bed4c51c7a4f847214149839e08ec1c2413f810a02b401b8129027b213c59f40b7815a2d2c384813e810b00dc74c813d010a1d8c0568677006e081c109817d016e1dcc0a4833f1c1e373c5478a93152a202c31b8e7b1b4603342c98933126a4e3c48a8451108e212c324882f105a41543c682e30a7d03262438a5e816f19dc01b8623259224cc49a938f113e1c8c6e7819512be11442ef87df1836129405b833f1c1e202c423864d114a08840648e7a816f00dc6e781950baa02b432084151022121ca0d8a5f286620a41ba958f2cda02da0bec13d02a319dc01b80bf1d0904f601b8e9902a204f20a4c1cf0d2e105440884870291054600d80ad006e13cc44a8b40827b021409e8762827f00dc70583ed1b3e39fa09ec0ad006e04f411d8b40827b006c27980ad039e00dc3898faf259a117407c8b411d0a383c3c88d9f1016349c4258e7b1302233c3ae833b1835028e2c681030f2253fc4998919271e15b4324878e810b07f43b1817d015a006c01b8e4720622a64042813d02a239cc74782d12b42028a09ec6410e6254c404a80910052044c29294a4814700dc0518e72810b00dc05684170c8219dc743813d0b1a3a3c35087fd02a224fc44380848147165401b8d2900fe0c5411b8347183639f409f859d0ee2028a09ed2c9127e221c01b8e870b1a04f40d28e72827b1634964893f110e24d43918037015a105c32081cf010a1f7ca5e818920fe34a403a813c810b1cc401b858d0cee50cc30c8d29010a04f406680752c5e39f20d2cd2900fe04f20bec0ad082e19040e786970cee00dc0be85cd0352108c3fe912d2e2634fc0a8817320fe115c402880d0782127c6c586550cae19643b085012766071c0d2828b057a11743a887871096260c96d8da30e7a1a820d2c01b015a00dc71e8e3f1b463c6437d417d840e4e3405690310cee00dc7468e0f067e4b246ca880b017e212c49a893f108e3a143c38915110e19240d294032a1a07840be8e7a834b2a540e780f9022a044c01481a520fe349c03a8095068e55bc7384207803613ca05fc103017d07f601b80ad168204a620b864105c225e2051c0c3043e157c2528fce810b16341a381032e05006e042884f014607f410481290036021420d80ad039e35a40d48d590e621bf421187fd225a105c83f880d040e0ef4280837f07ce007c077852d019a164c8c1918f22da0a7c2ff41fd810a213c01b8129010a082c33b868b1d1a3a642e592c9106224cc23d938f10ee2124aeb85190f0e26a474241938fbe062414d81fe8253021442780a3003602b433b80370252264453d862905a224d4391825704ba105c0a88193150504a6056812902a306a420b87fd225a34fca204129806e02140a8808503fa00dc38d86770d3e24d4104893712261c8c0948219010908de1a38338843300dc38d820b015a073c320884f043254a460a8e710312471c2c9907f0fbe01d4a1083f28433) (q (ReplayFast.packedGroup 6 0x5431b4323802a27fa06fc01501bd077600a81dc86430054435431d802a4bf218dc015273d0c6600a93ea862b0054980430f802a4b3a186c0150d9d00a600a8028861300542da86830b9a57ea171c6bf0ef90b860448f908403180c308820084bb097493882d32539097617682db248d032e06582ed05e2459a119c0150bf1082e2258c5483e70bb417891648393235c1f741ad8c8220a20c2d05f28323e4a080c2610309032e93782eb2321026e17891568117178c344402581160094548407d8ede0992012c08b0196290403e802515062a5c4e4862300363fac4f34025804a022c513825704ba1fd411940258116272403e801b13ce032c5208a270d320094009825904ba06b434982470136470c1e691be8197022c513807d0d32095c012801304ba35bc4e481ad0036032a045c08b109e082a065c247237901f603e84bd10a22a4204dc9c9144e009400981ad135e3b8c548885f150501f603e84bc811700dc4ef407d806e21444ef407784b6095c8da955104c9010618486d904c9009e35e897e8047373401b8c32803b2fe45b48c7b120e11c400589f90826062442f83bd18de0dac33980ca802b007400a803713b50076546801590a60054170801d0046010403b8a8913d2272c24281bd004d01de00e8a988083007454c801d151200744d88023003a040400a82e10d2a3bbc4f489cb148612140e48027952a15bc5098a808047007400a915314f9007600a9153006e273401b89e5003a00dc080801505c21a542c38629134a3bbc8e089bd2a22271a00ec01d0b0e005401b82e100ee26f200ac01503e6161a00ec03713c9005600a82e3109e2ba200ac2e30202127c0208037002a36bc4f14015808200dc18682e3002a213c4d04015808200dc4e78041006e005400e80270046270c2c98041061e022c00a801d05c60c5404d849f063201f4253913721ea07a41a491248633010401b82e3139a0c56080849f018d010602089e90036272a020c30f0c560b8c24f807713262a54ae88a13150a2a048338041139501de3158471115a1f644c188490f0e15dc03b858101f231fc351430f811626c401b89a4861b17548ca42e393b600dc546408b81162a54045803713c5022e428849f2ba2040434a8eef0b0e0c34045803713d2290c1718a8481172144186858702021a547778015004e008c00e808b137a4654a8989e4861b21442c381010d2a3bbc00a80270046007400d89890116272c4f2919508d64b2449f89010bc22702171d51315310b462e082c9861a099215ece411c76129c71e429b861e3434132428d8a3e14bc2ad428b8ff602241e042878b7654da0e0c6230ce61a7c49f890112664e3c9f4846b03810a0e125849a84cb368401b8c1a8383070440583ff0666568c1ea42558b1a11bc05f86450c8610942fd947c846f13e4282861e84670d4c8fa41fb99ca07ec01b83f8844b39dc01b8c6084431a149c842199516082e01b89d8841327f401b89be840f314c61984411895041608286e283fb1a1441f87790996145a0fdcc050882300a0f4c1670d4a340a0f0c2a122bd074616d91ac838f071c17682eb22b5071e8a782f123e506ee23e82cf073506ae0d582df05da48620d5d1ef05ce47ca0d4c005096906968aa82df229d05f605c9385260619ba0a8c5cd0d06039ca754149a2c64d6436c41418382100209fc4b70769039607281010b4a15da096d1df07260e541c191c8824b1b74174411b8cca197c38593ae822b191419241138b320c7207ed28125660a8489740f38782060c1dd40cb98f62fe4a7b8c4a81930fc482e905b0fc102de63d8cb717f102b628e933a812b0a1c14286c300320dea046cbfb188631f44838b6a810b55f442c957a80f306a431a87fd00db0f041de83ab0b35010649b8899126a227c499811f040a063c0de94652dda01e200dc01b006e044c4278e968037032c00d8041006e03f43b1806d2d0239e2036c0ad1b46164c06680f31269006e089801b109e050200dc113109e025403692c912664e3c3118085003602b401b808d1b9a0654a9480b70c9a4eec005408d80da02540668593259224d448a8933271e021400d8113011a048c34c803704ca1fdc546800b0192202c2408847109641543c387531251032605680f9027e046a04ac113024a0236020801b042602b401b852907da4b24499938f022620dc3438d67010a58d43c380952aea202c9db40858226213c33b806d017e00dc741406d808202b40e78037011a004c012899104764db49f684170369010600d8213015a073c34b8677006e045403680410b9a18d404286e70d4224d448a8113106e1a7434285730a32148c292812d019a032429f87ff0fde12942f481a1034e3e5436780292b0e137446b8faf0cfe01ca096c0410226006c0368085024b00dc4278e7881e71fd406440858b9a00dc28e8fb70109010602080cb909e044a020c0371d16010473780cb1b9a39e40ca94c48197045400d80ad00da010401b8677024a4fec737869923ca048c2e380cb0426044c41b8f95039e51ec22e871b0d3e24d448a8933271e1fdc20b90311cf2258c06680e10f0e1424424880b0c92261c70540cb824600dc60d835b01e6032c1a14125822a006c056806d008203e40928677006e1c6c34f893f110e1a648f2811b0246171c0968113027e050473c94c5046e) (ReplayFast.packedGroup 6 0x48408294671795007600a8c530036063200ac155043200dc0508541031a11bc064801d189606845b4862b0216005434f893f120200dc5b4827f18210056315821d006e19cc33a8c6f18f2318c42f8189002a002c01392ca802b28843fe86330b9a076c37e80150e160c8a085c03703422da4418846f17f21c7c10688ad0ce619d42c0898318f231bc63188490c66217c0bd96810f0e068c62d858918d6042cb2441a1806e04a45fc94f70ce219ccb898c6e803b05540d0800b0142150423780c9031a00dc32787f7037e2da41ff801d08be070463741bf806e35a4637867307a906860c6869910aa00dc0aa818d08de03249c6821d0fee04145b483f90039041640887f708260dac1de83bb009e06fc32081d3206206b404483ef0a2e1f843338104819305540c680c9006e081c1f8800b080a2fe439b81a0880b02842a0803702aa121c96693fb092a04440a78c6b0f3a1e4495743f1806e02dc5b484950b9d0f5601b8623259254444998bf9271e0fc2064c023006e101405b8b6881430554064803707aa24cc65b80a116d20fe62048c1087ab063434c83f910a903260c68155024600dc23780c9006e23fc96d83f918f10b2e16583d48a4f0b2c36942e385960b8a1e5c2cb2b350b8616582e082fb0b2c0be42cd85960b32132c3cb04c90e6e1cd8264820b0414132414985960522292d66b04c901e6165807881d703ac132428f851e0992036c2cb00d9148e16587a28a430b2c3a042f785ee0992138c2cb04e1146616585908a2f0b2c2d044fd85962c2224bc2cb092d075e16581d689f70b2c98244f58596524a1c1c2cb0705114e165845286db0db413242b3856609921bac37504c90d6e1ad826488eb11d413241ed859607b2279c2cb0d59137e3ae826485df0b2c17744c78596131a10bc2cb042d02f616580bc873b0e7413244dd859614d226dc2cb1af109e6165827889a30b2c36044c9859626ca0c3c18704c912fe1659630897b16f413244bb859620ca25cc2cb1e9912d6165943c895f0b2ca03449f85964f22246c2cb2db51206165969288fb0b2c9c2447b93e20992231c2cb28d11176165953c88b70b2c4a240df81be099222bc2cb0cb9113e1658bea888b0b2c64344278596536a212c2cb1fad108e165959088030b2c7e94277859609da1e7c2cb26810e2e165935a86df0b2c9b0436185964c7a1acc2cb0d210d5e1659302861f0c3c1324305860a0992180c30104c909ae135826485f30be413242ff85fe099217dc2fb04c90bce179826481c7038c1324273859609ca1aac2cb06ad0c46165835885830b2c160430b86aa0992183c77104c90b1e165878085770b2c3c140f5859603d2141c2cb058d09ee188826484db09b41324229860e0992110c2bb04c907f622d826483cb1de413241a790a213420cac1db295d063613d84d081d303a413241559d2e00dc63d40b784f61344011818d10aa079413280b7032a314c63d84710e6e081c0aa8c6f259224cc114828282ab0634629873708e2008c0aa800b07ee068624a849a832b00940c680370cee3a5ca7b8e43106e0654745815510be069c0d086850fea0884005884308b659f410181fd1cf21e1c072908a832b00dc33b94f71c8620dc01180250c82188c96481951fd64bb449a824b12be002c39187df03a6105440885df26d6275c22d836f0e5239e418785330a72426c95a909909f502de0f2826509a2008c2a080b7006e081433b8e9729ee390c1858e8b0c460654a94895f0f2a39e2185c83709a2008c0aa87f50016116c58a84de816f088c62983f9016e24ca0f2c02303ca114401141e58896314a0c6c18d03ca09ec65e801b09a109ee428864e83cb314c0c6c037014231ea064c445093502ee49f890105050286064803713b22fe40e780a115f6079442a864102520c2c26a802300160ff42358495031a09ec05d882107e225fc9dc83cf06c20e2c103838f0896084c93f923f04ca0bcc37143f1901600dc96586511896225463541e590a2192a050c0a10c9d038692c80288143048c0e78697006e21443208c7507f224cc49f938f12020384625883108ca4b2c423800b100a4b649b3804309aa0d441ae82551f7231aca1180a081c300dc966800b12223042064c03717f208f411d8c7510aa15041fc893f12020324222846f093630440f28403004503261f88265006e2fe411e8c75047615041fc8937122624cc9c78641039e2764625883108ca4b2c4238849001620142f985fb0f0e105426a8351040e35a43fb82d518de258c9b586730e320d7406480bf045a31ac07085812c6e316cb1a94230cc641aa1f8c03717f20fc42218c4a87f300dc9648da32ce231bc631968118b50fc611d8541006e08f463a84d503ca112c01141e5806e35a49c68c6f00164b2423581e487cf0cfc41443e380020b3c1698fe887470e8c059804087ab055c6b643cd86d60eea1dad15505ce456a07ec0fd053a0ad494343a78c0e186c30c8a4c82371d2c1864015802a046a0a8c01502a10e6e00a84b8820b005408240eb802a03aa1c9c0152b0d0e1600a84628707005422741c5802a07121bac0150e290d6e00a87668177005405d42d7802a0b5a1a9c015074d0d3600a86fe868700543ad433f802a4eca19dc0150b3d042e00a810a86730054a9a4333802a515a0e1c01503850cae00a872c864b))))) (q (q (q (ReplayFast.packedGroup 6 0xbcc180812580021abc077c4e501b73c6c7ea8fc91f0e02a410f8124816f017c272860d0c060114b568439084a1434179827502ca000436880b701b63c6c7ea8fc91f0e02a410f82e881b7036c12640b7808a09d4301860f012202dc54e8088816f109402f860d0c065ab428684390a06059405b80db8b6e0d7205bc2f300023c6c7ea8fc90a72036a02fc60d0c06017c05b8a4505fe109428940b78096183430196b30c1a180cb56850d02b2104402580ef01e2000412b8f2d2a864d5cb5f844d26ae114405b822b07420f12226c6650ca6210c2e68f93030a1132181c6650ca6210c2e68fa321a642ec1d0830288a30c5c7c2444da0e20e846f44411882216b4005442f85b20b3c79540db8b9a3c6c7e48fdd1f0e02a406d44118cc6183432986030ab61574287850d08ae0c12205c32317350f6678d8fc11f0e087c1ca8314819f033c1ec8c6485bf3cac16f8f1e880b101417582e5249910168bc82df22c903ce1e080f303060e7c11543bf877e478411543f9856a134a1e0c3c1162608aa1facfd505da3eb218ed56907260c721f9ccc9158e2c120f9c1f307ae0aac15a90df05e244321f8c4ef09d24632002c005216d0fb61d5926687d73f247c385db1fb90f9e93682ed2579083e308860d0ba6083a0e8d04905da07421eac3d505b60bb492243d5a5360b4c93743d3a1fe0b6c88641d183a241221d3d19105b24a6a1c3c6f3009e09ca1bac37522ea0bc494e437585b60b648cb40cf87b2033c57e4371a53e0b4c93a436d9e8e0bac800436388fa10bc07b41f383e6461c175926081ef11f424080f705810d4e16d9230868345448a2833522b90ce62e9839284570c8c3d4417188d6126c47c88ff271e4b6caa39388820f146c2c2846d020e05c411595010bfa15aa191c037062b008c4278c348613511401440fd80ea03f217bc613074d0b8626482e081a31a5406841418c5a0502013c033004d016e01b805a85af025caf1420b88a2082a114c387089907563ed81d4832b09640ca411b84b6046a03cc41700f10846aa88228804b084401242b388220dd213dc211095d09be8b1827a8207040c33d424b800208de16782db20d108ce7b28329201908b614a9112844300dc2288dce843b55443df829a8433317401b8e70841f01cc0144207897a1d5423d41eb80d211ea0eac43507a507060e08fe905ce40020e0c2df05da41a20dfc04d01d906f601b9572837311b42378744834f069c17382ed2201069e89582df221906960d382e50349069e0d282eb23dd068e05c845d08010686462817706c60d9400486b105710656057806b005106367698ed50cdd04fe30185b282371c1c08d410f827e043c19c8352830f0dac20883b882f72cf400d8af682e7148409c4171823e24cc455891b215e17c4a25409587c202520aac1ef0499036e01c826f0bb6243c44180db006e0fb4744414383e2091a087c7eb0bcd043629786f10575042e61580371b69032622c803708a9028636e9310810b314400d8e8880db1bcc13940698016019604285b500ca0c2c074816b06da08ec25e86f9021a095c34b806d08fe1d5404f83330d0601a4147851f067e102a036c065060e03a418584bd0d760b4442780850b6a05ac03a836d047608fc37c84a50d2e12dc28284f90a0e061c3c3806d04420314329867101421f7c239819502a20fac63b877b0d3e24cc49a938f0e46189c2ee8c728143095c3a587870d2e11cc1f383f302e60fd40dc815107d631dc3bd869f126624dc9c788990c4e07ac5b6406d810a16d4032830b01d205ac25e84b7011e0c1c168884f0df2043412b802900da02840a14065909e16d403288a10192042ca2c8a3f09ed042e03288a10f7e553a064c065114216d412b81d903aa1efc1194065821603240a88064819308fc2d8860b010a16d411f84ab12761a0411887a50eaa2e52032c5b504ae021406493fb0afa019411f810e80cb128c0b6816f1f5e01941a6410b8b6a0214086810a821f31541a08c7d18862dac2e78c76821b012c022816a8217043c13986ed0f950216084810d060e07b4042868702aa196432b822d02150556042810d0ab20c1c37985b50972502a086c10d114216d408681110abe051427e844f0d6e1ae439d4151806e006c749410d8212043412b84bd00a600a404286830eaa1be4074830b0d0e1aec03680a105a2050ea1984750e960cfa042c2570d2e021400885d3041e0754087814306160a3c25e80e90cd2147c35d86f905a245ac1b89031045a0bdc15982d7046d050e0428011021e083c2e981110b6a1a5c45082730abe0a3435b86ed028a1cea087c6f304e60c1a042c109021a16d412b8029069a014c2af87bf0b6a095c086834d021200a40298045097a157c0f6876d010a19ac0b88143045a1574334810b887a04163c580c980b63152050c3b70fae5112042c25700520d34029855c80db0ec41d2944480b7110c62640278dae13ac02d401d8d0613042d4851d021e573c34a831506120544af940158c661ff4036400b802a002c6e68c53003a111c721401d802a3a5400a8c53003a2f2c0d3801b004e55fc65e4027802a002c629801d106e006c65e80270d0a1fd43198084804f2f2c0de8c531b9a3a2c1259526803b02dc005c01518a6055400e8cbd0c9e069c10280270016241c24191f10eee2f2a013cd9d1c86) (ReplayFast.packedGroup 6 0x41a47b28179007a127421086dd0156514c46388d9265a21744958369096612c4030805d07921f4c2ec85d70a56180410d811a81b7199433382b7087e0e0427282d102563cbc7998f171e763d1c210803d023600dc10d8e3d01b604bc0b08616825f173401b8e410ba604ec5da809100520294244412b8cce199415b843f070202a40958f9f217a423483c821f006a1ce421082b9188a300c4638409081904ae3338665056e10fc1c080390182058c7d2909921020496210811b988a300c20483fd032e03560d0888881831b7429c878501b100b6003800907660eb412b86670cca174c19e802d0182000421f80d51e5a046c11b8085024a142c003800107660eb4208812b084241e48408f6920f641d4298812f09322ce2095c007067a199433383ad087e0ecc208812b0932423484894b9213214c4598412b9a120d1c597412584ae3cb409283171ef104960928127862e3da2092c60d0c1e18443018421024a0c5c4e8412589320ac4684411b859e0c1206ac6650cce001c00483ad018210fc000802d014e0ecc2e6860f0c223cbc7998f17084212647208c451a12063c0c582b1176a0fbc7a18091270103060168007014e00241d986f700fa3ccc78b80c11e8e12e417d40c19e7600f427285d10c1a180c17386dd0182143479f811b0a623d2c25883e9267d030624c850b1e860ac426a8c050b7616dc6918f1b00360922047c7b92b6d00b600486030c1a20742894009811e00b4004807d000241c400382cf060a09b47d5804b04ae183430886030182144c2878f1302b203541d292f921420abc0f1849916fd035600086670cca174c21f908708420c5c7c28195205a0a6468a40c1811e00b4004807d000241c412b8f2d08a1023e00484110c1a180c52282ff0a26055c317402d801201f40168185011e28fc125408f8cca17343298305018100b6004807d0002012c00382570cca18343298603005a0b3c182826d10860c5c7ba8f2d0a1e174c30686031e5a06542898efd203a056406a402d801201f4000804b000e095c3328653059e0c14136802d1086176c04781251e5a0f12092c5d30c1a180c289850f1db605645a9812b1ea606547c680d58532354a047c5d30c1a180c042850f02ba0faa03ec4111fb500b6004800704ae19942e685d30ca60c1417c826d108601f40428b4b005a023c28580d508ce037e3078603024d0356306860f0f621c5c5a2408f8cca198c2e8860d0c06143419587ab0ea1021604780de80fb173430686030a26143c0ac86eb18dd00b66a383511d150026003841109ca095c306860300fa144c2878085024a1ad40048f2b029a1aa43dc95b707323d2a004c1f507021734053802d1f26417c48b821f1216243c6288177111e220c624819b033a110c00480d500f630320facf4f014e41c2092c4110b9a021421886030c1a01f428986ed0a1e1f1c09290c11e9e14e406690d8824b001c301860d00fa143c28987c708220e0427281f5024a1bb406641f59e2e2ad479d414d8b9a194c33280c1908602de3758c70810b180c306807d0a261bb428780070822139404281850f8e030405b8411000e180c306807d0a261bb42878085030a1f1c066812581120bcc09240c1810a06147a780cd0112030409840cd8efe0c0416c8000810b0cf40a6407d800e13940668439010a01f40c2814d829a029c7a7407d8b9a31440fa8c49088631c403e8c6e83eb17343338c5108721bcc022866502ee029c24c8f33074a09cc17d843e82ef106c2e68c5107023cac8388f9320be245c01a8905121605dc447889d033a414c1d2836b20ae0ffc61f4085800e033421c85cd03f6053404286ea8317029c79982b1052e3d0c3e68f22810b001c066843903f605342e68411054600dc33382570cca17443078603109e2144adb80851d1e3a240008625085e53dc1878e410e5210fc1d28828829b061405380b6819b001c20886650b9a194c421814d006e07ec7468e7b016e199432988430b9a00dc74680a7030a03340cc81651681058e7a3821f1f49053633286531086173463880070112139409880c1016e199432980071086104463280a703320614085c165261d03068608f4f01b21b7429c80a70f0a061417980008113199432988430112042c09880c105e23d3a085c5cd18e102263328653108607ec04480c182620bc405bcf170bb63cea044c5cd0dd5017e33386630ba6023c0a680c10051001e08585030216011487d805f016e07d4226860302165ab4022860f0606058c04b809104ea0224003818a83f73eac10f8f4e82c71834301810b2d5a14340fd8163293d07ee0fa810b2d5a0c0c02f80b7089a062e78d8fd51f920fac0c5410b8c061834289881d03ea042c301860d0a2620942e6819106460fac6e4410b8216180c306849f0a25042e301860d0a2620740fa82e902160c540c8c1911f560e548504191872e0e847cc410b83ea180c306850f0c220ba497c81910cca194c08588430d4a0542085c1f50c224be417d80010216199c33285d10ba610f421f848706f5064612385b90485042e01b85d10b9a174c1be81fb0322102c6e4810b031e10847cb4191806e17342238191176a101c7cc444d8b9a3e4c795818520e20e8410f8c3085d3180c30688250a2505663d68727168902de2e685d32c1e017c3068603016e144c28787c7093e)) (q (ReplayFast.packedGroup 6 0x19c1198733091e0fcc0de841302663dc2047c0070b9a4c4c33281fd0c9d00ee2e693130cc6194c01d82ff0ac101ee00386f90b9a4c4c30686110c060d7c28a85af0b561aec97a907f049a3e1c76e8f1b043e304c57e807b16d500c604185cd000e4c4c12b85d10062018406640318062023c04c800707ca169c00383e5148a199432988430c06174c01885d1011e02641be85cd2b9a0fb409a84ff2626198c307824b04ca50cc1a290570c0a1e245b54099800e0dac35d408f8062173400393130cca1844b3183ab0106573497c806103fa023c04c803b05fe0f92047c5cd000e4c4c12b85d1011e0336394835a811f001c2e6931309fe023a04cd0570c0a2e245d883fd1799023e329866304ca183ca19834480bf0be417d83e48063180c018805f067a0184047809905f600042e680072626095c2e8835b2b9a1aa438680cc811f1734003931300c200c418382570ba20d6c02f80530ba61834307861107de1c3435d83bd068a0b5c0d74031811e173400393130cca01840fe866720ea00c417c8009000210fc054c037021500c6003860f0c0600c2047c0070c1e180c01885cd000e4c4c332806103fa017c02986670ba6153417c80e9000210fc24c8b4118aa39142238421050241ec1de8137035e098c77840619142001a02fc00700be22842e693130cce19940fe806120e2415c8299069072e0bec09340618c1e180c01d806080bf001c450875300be19943298843000e199c047905301060f9417c8001087e042a047c0070c1e180c030c2ff0061017e3298753000e1734989866300be0bfc595852506b9017e01b86650ca6210c003860f0c06414c004803187ca20a2004c6670cca0be4000843f08423132003c4e50cce19942088007070200241d883ab00c2023c02f803101aa02a482f905301ba14e479582f9024f000421f84211c8a345c06483fd034223aa06ece7b006e3192054c4e50822001c00483b107560184047805f0062035406e82f9000202a4077cd27006e304a054c2b1055e126473d80a920f241f477885310a1641ea06ec4990ea639ec69382b1055e037479d90bb1dfa142c0cc40dd8a6214e479f8f430a163b4a06ad057211a41d4054800105f23ccc29c8e7b1a7600dc1a880dc8153199c33282b7084210fcac08e4480bf1994003800900c20edc329884304ae174418783b10e52020a018c00700120edc1d8860f28660184018800105f6001c00483b10c1e18441d580d507de4b7c86a808f00c200c400082fb20d2001c00483b107560354307861107de0edc3018829269a0a42018c60f0c22001c00483b1075603541f783c3011e018413683b7009e0e0420884e504ae0adc01880ef21320c1402f86a906cd00c6838905f20a641a43e886e108420c140d083651e56241446d80a9007212c446485330572418c39a803081df001c00483ab0762035403083b70702183c1e1804f0c0603bc414860f0c220fbc3869325024d03be24c85cd0ba610840d088e7035e077c20740d5811e001c030800907560ec4333866501de000421f80d5060a41a484c90810932042e2108e4481df023c003806100120eac1d882fb20d24264840849901de099c81240ef8c1a180c80995530a25017e30686030a26143402f80671fc63f0206ac2570822001c00483b1076e0eac030808f01aa0adc164860d0c06404c289850d09261ef487340d58c1e180c41482b705921aa4066850b01aa0d9c82b40d581de0c4c06a8f2281df199433382b7087e414c0f38421072230da06ac6650cce0adc21f84990626404480e901f084214cc71e40cd849e03343328667056e10fc21080d5006e12640f38c3681ab34246fc81e7078e0abc77240cda0a60944808408f800e0184136800907560edc1d8804f0822139412b86670cca183c308865305fe0bcc1808001087e210c04780d507de033484c90811e8e409421083c71bfa33dc0cc829d0a163c2a06ac5cd0ba61834301870d168a2c1c3d7835d2026143c0b394d9035d0336307861107de033406d80c11e5e035479140dba0f2407406ac421078e380a066cf3301824232047c60d0c061434085851280c3180c003800907620edc1d5809900bb1bb413d402d805a3d1c1738f2a805b0b9417890688013002437b806109fa0184301860d00ba143c289802d08220334795842f05e200040479068819b0184004805d0c06183428785130dee10443e3838902ce3c6c17880cd1fa901f616d82d91e8d018600380090766184402e92f9005a0eb41c086670cca018403e90cd000210fc82b8f9320a63bb43028421176a2df401b83fd01aa08a2030c00700120ecc308805d25f200b4208806105e60bec82b8f9320be41a479586050a72087c5b240618cce001c00483b30c22017497c86030c1a143c01683ad0cca000421f8061060203bc0b3949e80c3415c7c990531e561814210821f16c10176016800700120ecc1d683810cce199402e843920ae3e4c82f9053007a018417d8305000210fc79580d98842087c08d406180121bdc25c405d80121bdc25c802d000e00241d983ad07021044272805d00020bcc03e90571f26417c82990691e56087c01a853901b23024627890b0812223c0cb405d89ca001c004802d008a0ecc1d687df0702104412b86670cca172412982b7087e036c8668f2d20ae3e4c768905f20a6) (q (ReplayFast.packedGroup 6 0x183430786110c06171c2df802b0afe10a4301860f000e17343aa80390012198c3298563086200ec018803d0b8e059c1fd8201105221543fb8701036242dc7e485391e3500f62e686630ca6158c21887c90077066479d8f470a623cfa01cc7bf06220c02004c03d001100d60ad83888013002401a83010b9a001c3aa86630ca600e42ae86d5007600043df95b6807300e400483010f82059c1c44039801200d401c803106021734003875507b20fac3fb8104807b002437990be807300241808039001e012c0f6803500120c042e680070eaa199c3328001087e00ec41f87d680770b6479d803b1e2d00e6004806d060100d60048387060100262e685d3001200d400485cd000e1d5433286630ca600f41d688430072158c01f8f3b1f3e087c632819903d23f2201fc2192b56129c29640398072095c02582ff05b6000444080b3007e12e410781450ae100fe059888105fe012c12b86b9079e0b2c107403d8b9a00c401e800900c21f5a01ec6530cca210c0c883231b9d00ee2ed8f4e8073002401885cd000e1d5484c803902620eb401d8fa5072a058c18a403b898e0bfa01cc5cd0ba600d602783ab036900260049081006242642e680070eaa42f43318653007e158c3078611006a000444083ef204a0f1c01c8163281e30ea01cc2f30c1e180c1704035a1023d1c2e680070eaa42f433186530ac6199c33282b7084210fc7ea81e90332431472484e721961f147264009807e00ec00492c30062001c041870d0f8a5012004c881000201f43328667087e198c32985cd000e1d542b18031001200d401e8f3a806b1734003875500e600e47cf9079211a00d409240398e721b7401c853910da10ea039c5cd000e1d5401b821f1f3e3e5c21082bc8013002437b83812d1e0186427800a807700ec33186530b9a001c3aa803f0ac6199c332806105e6000421f8081108601cc79d8f2f08424f0a040c04f0b9a174c1db81b480e7199433382f3087e0004307861100620fbc33186530b9a001c3aa8563108601cc06d908c80e700e429c808080c300ec307861100620fbc33186530b9a001c3aa803f0ac619940308073010a09dc1e3884305e2173400387551e76386c2538e14810314b421d88831196028201dc6630ca617340038755007e158c01886670cca020400486f70a0612e47e38381000210fc01d8f3b1f3e41e4846803501b100ee01e85390c1e18441f780891f3241d410f803a8113022401b821f1c0e3e341e38f968113302462783fd187900f62e68f331e2e3cbc01e8421057a00dc08d40818cc6194c2e680070eaa00fc2b180310cce199409f808905e6000421f80811e763ccc78b8f2f031a10840f186aa810300fc33186530b9a001c3aa8563011200243ef86670cca0bcc21f80010062183c30883ef011e02047cf8efd03c64232040c2f3000200c429c80c10b9a02446048c4f187a02041fe8ef4812300dc151818f1c0e4de468e408f8ca604fc33185cd000e1d542b1808f0a722d9401b8bc4811f41e477e901d211a108414e8b7c811300c409f860f0c220fbc33386650cc6194c0308073010a0f1c04482f11e2e078c0c640898b9a001c3aa8b5f17520a9c0698f3a810b0bc4799407385e23cba030c2f11e4500fe03082ff0096095c33386650ba61834308843f007e220405986b9005212e425d807280c30bfc52280310c1e180c0308277105101ee307860300622914414406180c2000452280310b9a001c3aa807b027e021485e90991f4a42048658f0b09d6078c2108bb6810b0b6c17f407b85fe43341de842480c30bfc0258257110202cc4a084010d7212e4107403180620bfc1e583a5009609cc35c803f147e199432990cd1086041201fc6670cca0bd421f4031806217342e988212c1e173400387550062017c33386650ba2174c004808904c20dec179803e80bf108c18040318b9a001c3aa86670cca0ec41d283b300120c042f78001087e00c40fd80370b9a0b642248f3b1e2e176c72040318cce173400387550cca0adc21f85cd05b23cec78b8f4f1e5e176c01840098ca6199c2e680070eaa19943318563108602241798001087e002201dc421188d00c62108c48801317340038755006200dc73d8e45182a0022018c5cd000e1d54ad58c4d0013108483c40078012207400480070b9a4c4c3318031007601840f2841d0fee4d5a01dc0071142002400385cd0fae183430180310a2a2084029931304ae199c33285d30c1e184401d805f1e5a02142b880eb01c610fc04883850c9e214c126848b0e6608c47b581331f89017e00385cd2626198c32985250c9d00c600485cd000e4c4c2d585af0a021534410861100620edc97c824d1f823b747e88f1b1f0e0ad40d94031800e20842e988ed000e173498985ab0b5e14042a6861125f209341ec4009800e014c2e693130cce1994018807b09fe5aac1d883a5114207f402f803b000210fc047809920a602a400440998b9a001c989803100f6228402996ab07620e9404780e90e620d12047c0071142017c00084ff0076173402993130df2095c2e8865307ca0e6c354870d011e029c791831f1e95023e8298f931e5641b439f92ee80f7001c45080070062173498982570cce199433185d30c1a184432981fd00f6140435d83a50076023c4298525051e3cb42b880eb03ee02b41188001087e) (ReplayFast.packedGroup 6 0x27ca914085877e208404240b99886034c3998b6b18aa0d2c08c40b588e21cdc24d40ad980200dc67c401b989e006c11240a982b60f42043c1d107aa159c04340a7839a067c0ff40a3a2da0bc49444091810a00a4016408f839e02f2039c1db059900d64278041053601cc01a870f00e7213c039408b92b20322039c1e5053603a41ae8040805309dc01482110e8e1bbc41f82bb08c600c46bf87bd00e6139464187a7012209dc01482110e8e0b1413b8029107e08443a386ef0576118c05c84cf0116548c004407384ee00a41088747107e118c3de86ef057600c46bf807319061e9c04780918bc6085a047c073005209dc1088747107e118c3db917d1042101404583f9180e00dc68d408b84ee00a41088747107e118c3de808b097e07b40b681ef2b4901ce410809100e6022c014827704221d1c41f84630f6e45f420283f9011d024613b802904221d1c41f84630f7a1bbc15d80311afe17942f187a7042d023e13b802904221d1c41f846310a61f7c0c480730092024400d895f1819022e13b802904221d1c41f846310a605540d2407384ee00a4108874700e6025c041d5a5058901ce13b802904221d1c41f84630dde0aec25f9522809309240d24029907e01cc02482771ef60b1c1718463011e11e41f185570ab21d0c14680b5030200a41f184791042205c40f881d0d4e14f494783f909a901ce41f8f7b04ee11e41f1808300e6028c36386ef0576214c4108817103e436c04580a7069a0024105822a814f09dc1f1847902fe060c0e48537086e034c248408b8d8e1b0c04540a38d8e1b0c41f86ef01060aec2ac8049264202d40c08029102e207c045d22101a9020e41f87430ebe0bbc429808a80e720fc7bd82770dde0aec2a483e30ab211e43db8049104201cc186831b0faa1fac05481b480e709643f882088023055c52288a10a21002642980110ffa213c3ef810500e600dc74687330c763a4c053951312be2f347078189001101ce399863b15fa31dc62b8c7080231ff43ef8853109e00440828083271a054463280cf0e66315463b8c71188619d454d8593069e188c235880b0432421428480f90f0e500c081401190a6213c0a8884f00223152033c417035900464298105041608ac9c68083069e1ccc62189df18ee00443b487b70ebe0cfc0338c1307fa05c4310862b1052105c5b5406780ce31da008c853010631dc082820b04564e346218733069e0044033c7fd18e2188c0b883fd01a50046429808318ee1ccc00a801100ce1674025c2550cf5004600a8853010631dc082820b04564e346218733009601cc21384171a7e004463881ad01461864056867a810705ec01b8afc80e7214c00a8571049a0d540dd403f86da0bb41788f1e805b0e7c01f401980e6097200ac01506aa0094020801906de1f2a012c35504dd00562c08015010609ba00ac7c9008202cc0e0837909ea18bc26e81d7077e0f042a783a303aa19bc21980150826033200cc825002100561bf86c9050500460128011089e0f0407980490f8a213c1bc804103820054afc81b5029204a408283bb00820f34215807b249d0056392872b01660e0c22783c1009200940798029002a08ac1cf8019086605cc1c5401581660eec1c581390d06148421980f680230044395801504e6127c02783bd06d6043a008c72b002a09cc24f8011009e0ef200ac7c504dd004639580250e4a09cc24f8011009e048400a81150f8a043c234802d08660dcc186874f0cde1f0c450884f0abe214c344407b837201ea08ac11506220b4208ac7c505a1043e08787c50622043e22282d0821707c4126403d807a56bc08583a92205042e15689aa82030ccc7d740fd82ae0d52034c24700d2093207ac01f08fa03dc1ab82150cdd03c62e1803713ed03ae1d382f105b645ca071c61d2639035e07e80d681bf49a488440dd81ba0a9429d40dda5520aa492a40db8cb2114a06cc0d924320b948ad40d985e20ed206ac7b70f4a13841a140d39826006c6a740cd86c2040429340c1a2360b74870409f821e130c04f403dab5e0aac01e40b7acfa191c08a4019802e0064b4182828153060433740238456008a053ce9318aa1ccca33863a814312dc06340998442082c18a40919a4600dc607407180e201bc70092228103095c12d804080db0204036408f8aa20b1a044c13d1681021e1b882db05da492a042c12d077208aa041c7c90f7e032a03dc4771d3101ce03d803b00e60f4a040c081250a0a4c89a4081855a08b203ec2ad052a446203dc2ed05a6097c12e82ad223d01ce150835280db499491b82a12209019e450855e807f0eec115403d853e0ad487e403ba47a49c4150910c807302cc07a403185be0b941758fe88057277c01b8a908013190420a88110516074c83f8d6f06d6061c33e80450972019c1594005902210540e986410ce6188c96489350e46471c0c985de8003001c015800102ae496c2a2400180560bfc522804b0062000409f808704ee037a000c5cd005600140ad82ff0072001c3aa86630ca6002416d800101e212342ad400980563bcc5228039001200c42e680070eaa42f484c90cb1e163e9427581e317a1001601582ff007600c4100802b05fe00e400485cd05fa0014380403b84ee01ea015c0090b9a00ac42880b6805717340038755001200e401e86630ca6158c218803b0cb6)))) (q (q (ReplayFast.packedGroup 6 0x9dc139805d0d7201040248017802e07640808231272e0412024c04f04ae0054305861d05c101060a9814b079e00d6288801301a500ce30d860b1142115c286402f8ce65182014c51907be0f7431884ca804b0d6428c894680473a0401b8c688043073c00ac4a301c1000e0018355114200540af815702b614440698021004613a4912402380060d5400a815f02b648a2010c00306aa00540ab815b21f100560018355002a43940b09158802b00848ba800304e200848ba888122de00a4011919700ea00848ba888122de000c450918d06aa00048c08025230a0a741e380ad0c120c4417b851301a60fc400a402587620ecc8a6919b0bea14c401a4023804217bc8ba40218006228415b837508724394010918f0a2200ba010c003004a0d52001c2ff05e645d40108003228e008c872804504ea1adcafa804080470bcc17f91750006451c05580210d76463424e82530602465c02c8033004646042109453118e232442e88f102f24534961919b071e0322011c2ff0006008c8a34041865245ba01ad18f004b059c8ac400380421aec17f803506ba0bfc00180158f92463a001c2ff00421aec01a801522de0c048cb918d0dba0bcc8ba87390a621d644a98957118a4cb411390e5008a018c012809d28a6139400184b0806b054c0a5918f0a224394017c3f101a5008617f802122de00540179147029e4562017c2ff07020bcc8ba8301232e02ac01791810842514c46488f1019100be17f8023804245bc179917500464d2438883312331008617982ff0041009617f82f322ea0ca40129146802b0d5417f810d22ea0054011c041231100561aa82ff021a45d418091970e72095c00f80352302108400a802f2336231c9619453229a029407d838d228e008c035811704d60c2201ac355012a0e041358034805f23641298739002a466c961914d071a05e4495836907861accaa9961b050a43948a38057005e02ac42e4041865e0cb48cc95e7228d00d61aa82ff021a45d41809197028e466c36d80352312107c06488f511964b5a01ad34907c21c44b0d91990662451a010d1750652451c193802080530e948c2829d00a1009620f8021a31234bc8ac401f811200dc0308afc803324fc48080ce802b0e3c36d808b0ead0026185814f0011004e075837509ce13bc0609138801311f42bd4007800e196433386610cda005400485570ebe228410b82108013005400388530012136413785ad096a1be402984cd04de01e403480d88013005400386610cce196442988a10082004c00f8008802700544508025002a2284003801900261964336804d03860104014802104f206aa014c213047602f2012c36f0081008600a88a1000e153400c80130042493c02880b110a600940c08319034e05bc0a180dd05da0b9c8d7833724ad0096020802508660212012c0410cc2199c32c80f68043010433586610cce036a00fc21301ed006600380b1037d00564508007002a02c402680ed0f8a001c00a80b1009a1efc009815702b6213c02886610cce006401e8105064201bc038891d103e18cc95683c08033014433086670cb2206c413801f003203dc1b18099042601b4209807a802b1efc0128006802700543df825704b60054009802104b2001c335829b0a9a1f143d984bb059615ec04380191401009626c85b509190056040855700ed002612381aa800f001c45080090b6a152c0124009800e2284004802906aa213c3e287bf043a11f42b080510ca61a0c01a80150a3201f401d403580a2525c018c359007500564508015099a026402887bf0f8a0d540188417012e07ca018c051043a096c3df8c0b0f8a1ecc1aa8031006a0b04024807d092e00ea03ec161038d00ee1eb803b05da01f201dc3d700760bc40f090de809320441b5841303ba293201ac2bf020900c612d82c505860cfcad2808506d60dcc24b908f061900a66bf826f006205d2004c00709c61efc00440158c7a5b62004c00709c6197c33286571142214c108800902fa116c21a80850122012408596e7005100264508007042201dc271865f0cca195c0f6817d08b6005c0b5816d086a02140f7809f2b49001e2aa8557000e002406288a1002a056c1ab870e803f096491181dd0fc100561ab8040801322842ab804d0292155c00a8007009a4c2400485e501da0054429801f015e131406a80850ffa10b499140098aae01340039309006a00543ea86f50012200a003c5570152001c0e08355015203fc003c5cd000e1d5207fc5570382056c1fa40a98aae151c2aa93f50cde048425a83790152048425a822b0d2e047422580ff1efe0bb47ad410d86aa0bca079cc6716ca050461e40c7818e168c26b87312df2011c18e80f3045e1282079c0c70b46135c39896f9008e07e407996ff06720342079c31d102203cc1c991fe81e7205c40d833f0df203ca081c73704fd03d6488805081df212c42485f32a8d03a610984872739006e2e1801a81ab08e411a40d381a600dc62e884f18b5034e737884f1ce102d6204834b0169033e13f8050817711bc96483490175033601b967115f9020e238803715fa360c33d405181de213c26a402d82a23152014c657042209bc3a3884f03aa0214014802d104e01449d4808280a3213c10881d504de02143368657006235fc03b810d00a2116c07a835706c6068c2b481af002e) (q (ReplayFast.packedGroup 6 0x24c04c800f002631946d1858f003e15d40694013803a0c1c08980cd01a5003e0038c430e663154005800918ee0014111808d290a24cc9648c710126026405b867b0106161426f8c64800f001c31d800b000a3154408873310a631dc0078c710c464b2459089330f0e551407c801516d64d9c20a818912be00bc3c887df0cf650cc009400f801e2dac00ac05118aa001c31d800b0e66214c0818c76801f001c31d800b0e663154002885318ee1cdc0e984151c6e0c545a68050800f002c002802b000e19ec06380d30016001c33d88531022001496687330d1e313462a846118ee00ac02881bd001e09a4209921308122dac96c93670c820b5402181c4801f002c00289e118aa277400087bf0f661f143e48355003e03342ca8933245648b4914938f03963c12003c733000e007c0058c5504aa00364298c76800f0014966800b18aa016c39981eb10a631942a18c76800b002c62a80051886001c49f890101e9001e00680070c7608f463b8c550e6608ec00f82550cf64b246d1967118e2319405080d2800f003c0028c430e66315463b873701e900160068015003e090463b800501a6315401580170cf600642c0858f18f2319428e9615000e573c14480990cfa0dac02d401980a2005c33d800d002a007c1208c770e66315411d863b0e6e105400280d3041a06dcae38c4d0f0e24ccaa280f9192e31e42018955062a18341b582f6802f003400a801f048231dc399823b0c7600140698589048900563998c55002a19ec007825518ed00560048123000a034c399800d18aa31dc12486292ce216544998937127e4e3c489888700a2512403f80f927f6313434784650952211c3c385fb04d213c4ade8c7900275434ad54005802600140048248800b2044009863b001a074c62a802b048231dc0028c7100aa24bc63281070cf5001600a8315001a090463b8097000a12941438c78802b00341208c77012e1054009863b0c7e1ccc62a802b2b7a1b7c0538c7116421e1c3c880e50cf5004e40880130f0e003411e8c770476007c31f81d30e66315423782550cf6135cb7f892f21da005463880e925923134499938f0951004e006823d18ee08ec00f81d30e6631544088013002a5bfc0254015862a003411e8c770476007c3998c550b9a02ec6384013801a08f463b823b003e18fc0e9873318aa00ac16a86df04aa19ec26b942307264d42006c00d001e31dc008cb6b18aa310c39981bd0b9d003e4298c78801b00240068247049a003c2918098801f4fec088867b18ee1ccc62a854318f207ac632400d8012091c1268c5500b62dac63b8c550e6618ac42a81eb18ca19d400c869e8013214c0054007840e00741ce4003882e2472000c30b0f7e1f143e48011000e000401a81610d35000600a88810616001c00887c90f8a1efc09180010146000c0b0809b2455000e28880d300120bc400b92bc80030054440830b000e00443e487c50f661efc00180d30a2205840a58001001a456c2999226801b0bc41a04001800e1f243e28511012e214c00887bf000e553c000830b109e003473d4003802a220418587bf000e1f143d9800f00060bc495f80132516052c19a91ba801f1394185801504e211f400887bf000e553c3e487c50f6613bc27684e7001e05840a584b90af61ae437b82c508fe1f8c429841700ce408c0c4801b044a00bc218401b89ca03c42c18022802b0c2c00887bf000e1f243e2807d07ae032c28880d309de139c00740078f7e0c2c4508011007e302c14d80070f8a014400a801b007607cc24b80290049006e008830b0f7e228403e401591420a6c023803080231f243e287b30f7e0c2c0a28011000e00540268038802b1efc18587b30f8a1f240a28011114212b2008c0fd01861444069801b002a0bf40088002803703f428880d30186006c17e8003223a0b6c00b401b8a22034c1f3801705da037a00bcabb2571005600a84ef09ce441c1769138802b004c176926b24e6442c13e91b08027450c27492ba802313bc273913905b6446a007d0e105e244e2006cd3b17aa331c75680b51d610026001800921c6009c8c5400987e2139c87040018022019418588a10f7e0034028823f0476056c0b38161029e1ecc3e28511006a034c222888100124fec00080d7003600dc81b80f28003004418588a1001a059c3df815b02c21f1401a84450426053c9fd827108fa0194000823f04761a5c264884f001e0544337882b017100463df800d00a2056c0b0814f06160a6c3e2803b03e6125c1ed93fb00e500363df800d0616071c1858011002e1f243e2847d04b60034028869701fa051426d80b3007a004c9fd8faf042604041ab84190c221ba4073804d0029005e268849727f6076c05e40138afa023a008c00d0e1e0c2a006c30b11420194006815f147e29147ed80110352034a006c30b1142003402f842504e2127c3e48034801b1f14006814b00821efc084815300ca000418588a10d2e1444069801308fa10041ab8213002b19bc007c853109e2af4344400d801a1f0421c8168801b095c185800f0766005c0b28045001a005401080331b49003e185800f0d7212e400bc7c902d1003e185800f0dee13cc34d400f84ae0c2c00782730dda003400b400f8616003c162869a802f038c00a400d8616095c006801680830c2c450825709f60e1c1d583b1009e) (ReplayFast.packedGroup 3 0x1cc40054007800600dc004802d0c76081474986770e661c7405f8823090a32dcb8a80d30cf639ec49988af2c6a26143c380ee800b24bc33d40038e66002c00680070022000c33d80071886202c62a802b04aa150c328948b003e31944c180d325b60154ada400398aa002c007863b000e310c002802b0026007c00a8c650692173c5b581cf28aa000c18a83f7088205c4626862304260c946384003839e5bcc00196c500860e4a00ac013003e001c6218c5508d6368c49f89010bc20142009c00b001e18ec003802b00020cec008400f800e310c005800518aa00ac11187332baa5214499800918ee023405b92c918e2))) (q (ReplayFast.packedGroup 2 0x16001803700123a4c016863b0e66519c5e6800d1c1e074c4088485040a0014ac58933023e3cc49ed800b2c4a03e40684005800600dc0048e93005a18ec3999467179a003470781d3102208142f9862306ee0014746400d800600dc0048e93005a18ec3999467179a001c00f8feb040618a4b1280d3075e) (q (ReplayFast.packedGroup 1 0x1c00f9467090a2f34320800d1c1e20440e9800501a618a4ac5800b1266000408f8f3127b61e1cb1280f90d2a16a44aa950d0c1a39ec2c787e12b91) (ReplayFast.packedGroup 0 0xc2000c01b873300123a4c016863b040a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38206 : (runProg 6 (evenMask 217) (s38206,get4 s38206 0) p38206).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1854 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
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
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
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
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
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
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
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
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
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
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h30 h56 h62 h64 h78 h84 h87 h96 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s38206 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2991,Z6334,(R u1 Z3 1)⟩,⟨Z616,(R Z4286 u84 84),(R Z7320 u16 16),Z616⟩,⟨Z1421,(R (R Z5076 u78 78) u84 84),Z1421,Z1421⟩,⟨(R u43 Z2225 43),(R Z5659 u56 56),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z161,Z3378,Z6518,Z161⟩,⟨Z960,(R Z4560 u96 96),Z7525,Z960⟩,⟨(R u23 Z1590 23),(R Z5197 u84 84),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u109 Z2357 109),(R Z5769 u96 96),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z309,Z3619,Z6781,Z309⟩,⟨Z1134,(R Z4774 u96 96),Z1134,Z1134⟩,⟨Z1876,(R Z5358 u84 84),Z1876,Z1876⟩,⟨(R u49 Z2588 49),Z6006,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3884,Z6987,(R u65 Z437 65)⟩,⟨Z1307,(R Z4944 u84 84),Z1307,Z1307⟩,⟨Z2049,(R (R Z5469 u56 56) u96 96),Z2049,Z2049⟩,⟨Z2784,Z6158,Z2784,Z2784⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u128 (R u124 Z3091 124) 128),Z6382,(R u65 Z29 65)⟩,⟨(R Z693 u16 16),(R Z4368 u127 127),(R Z7354 u16 16),(R Z693 u16 16)⟩,⟨(R u30 Z1471 30),(R Z5096 u78 78),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨Z2242,(R Z5689 u56 56),Z2242,Z2242⟩⟩,⟨⟨(R Z192 u84 84),Z3454,Z6562,(R Z192 u84 84)⟩,⟨Z999,Z4600,Z7633,Z999⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5245 u62 62),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5805 u62 62),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z352 u87 87),Z3708,Z6819,(R Z352 u87 87)⟩,⟨(R u23 Z1156 23),(R Z4811 u62 62),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u109 Z1925 109),(R (R Z5376 u84 84) u96 96),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R Z2653 u56 56) u60 60),Z6044,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z489,(R Z4044 u62 62),Z7051,Z489⟩,⟨(R u30 Z1326 30),(R Z4989 u62 62),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2080,(R (R Z5504 u56 56) u62 62),Z2080,Z2080⟩,⟨(R (R Z2839 u87 87) u127 127),Z6210,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u128 Z3198 128),Z6426,(R u65 Z62 65)⟩,⟨Z821,(R Z4474 u96 96),Z7411,Z821⟩,⟨(R u30 Z1520 30),(R (R Z5134 u56 56) u78 78),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z5711 u96 96),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩⟩,⟨⟨Z244,Z3501,Z6646,Z244⟩,⟨(R Z1089 u87 87),(R Z4686 u62 62),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1774,(R (R Z5276 u96 96) u127 127),Z1774,Z1774⟩,⟨(R u113 Z2511 113),(R Z5856 u127 127),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z380,Z3765,Z6872,Z380⟩,⟨(R u23 Z1203 23),(R (R Z4866 u62 62) u96 96),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z1967,(R (R Z5399 u56 56) u84 84),Z1967,Z1967⟩,⟨(R u113 Z2708 113),Z6080,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4128 u78 78) u84 84),(R Z7175 u16 16),(R u43 Z522 43)⟩,⟨(R Z1359 u94 94),(R Z5011 u127 127),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2097,(R Z5607 u127 127),Z2097,Z2097⟩,⟨Z2882,(R Z6254 u16 16),Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3324,Z6468,(R u1 Z101 1)⟩,⟨Z904,(R Z4514 u96 96),Z7449,Z904⟩,⟨(R u23 Z1574 23),(R Z5167 u78 78),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u109 Z2321 109),(R (R Z5748 u56 56) u62 62),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z277,Z3572,Z6724,Z277⟩,⟨Z1107,(R (R Z4716 u56 56) u62 62),Z1107,Z1107⟩,⟨(R u107 Z1830 107),(R (R Z5325 u62 62) u84 84),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2530 49),Z5970,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z396,Z3830,Z6933,Z396⟩,⟨Z1254,(R Z4910 u78 78),Z1254,Z1254⟩,⟨Z1993,Z5437,Z1993,Z1993⟩,⟨Z2764,Z6118,Z2764,Z2764⟩⟩,⟨⟨Z573,(R (R Z4183 u62 62) u78 78),Z7246,Z573⟩,⟨Z1397,(R Z5043 u56 56),Z1397,Z1397⟩,⟨Z2178,(R Z5636 u62 62),Z2178,Z2178⟩,⟨(R (R Z2968 u60 60) u62 62),Z6294,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u43 Z3016 43),Z6350,(R u1 Z12 1)⟩,⟨(R u45 Z627 45),(R (R Z4307 u62 62) u84 84),(R Z7326 u16 16),(R u45 Z627 45)⟩,⟨Z1430,(R (R Z5080 u78 78) u84 84),Z1430,Z1430⟩,⟨(R u107 Z2229 107),(R Z5665 u96 96),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z166,Z3412,Z6538,Z166⟩,⟨(R (R Z985 u84 84) u87 87),(R Z4572 u96 96),Z7553,(R (R Z985 u84 84) u87 87)⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z5201 u84 84),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R Z2381 u78 78),(R Z5774 u96 96),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z328,Z3635,Z6787,Z328⟩,⟨(R Z1143 u94 94),(R Z4788 u84 84),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1880,(R (R Z5363 u84 84) u96 96),Z1880,Z1880⟩,⟨(R u113 Z2603 113),Z6012,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z459,(R Z3980 u78 78),Z7011,Z459⟩,⟨Z1311,(R (R Z4950 u62 62) u84 84),Z1311,Z1311⟩,⟨Z2054,(R Z5479 u62 62),Z2054,Z2054⟩,⟨(R u23 Z2802 23),(R Z6172 u16 16),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u124 Z3102 124),Z6390,(R u65 Z34 65)⟩,⟨(R Z748 u16 16),Z4450,(R Z7383 u16 16),(R Z748 u16 16)⟩,⟨(R u30 Z1475 30),(R Z5115 u78 78),(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u43 Z2247 43),(R Z5694 u56 56),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R u1 Z200 1),Z3463,Z6606,(R u1 Z200 1)⟩,⟨Z1003,Z4624,Z7648,Z1003⟩,⟨Z1743,(R Z5254 u56 56),Z1743,Z1743⟩,⟨(R u49 Z2490 49),(R Z5824 u56 56),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z357,Z3733,Z6824,Z357⟩,⟨(R u23 Z1160 23),(R Z4839 u96 96),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1943,(R (R (R Z5381 u84 84) u96 96) u127 127),Z1943,Z1943⟩,⟨(R u124 Z2662 124),Z6052,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z501,Z4062,(R Z7062 u16 16),Z501⟩,⟨Z1337,Z4994,Z1337,Z1337⟩,⟨Z2085,(R Z5588 u96 96),Z2085,Z2085⟩,⟨Z2870,Z6222,Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3235 u64 64),Z6436,(R u65 Z66 65)⟩,⟨(R (R Z827 u78 78) u96 96),Z4492,Z7419,(R (R Z827 u78 78) u96 96)⟩,⟨(R u30 Z1527 30),(R Z5142 u78 78),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u45 Z2309 45),Z5717,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z258,Z3522,Z6666,Z258⟩,⟨(R Z1094 u87 87),(R Z4693 u56 56),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1779,(R Z5296 u62 62),Z1779,Z1779⟩,⟨(R u113 Z2515 113),(R (R Z5865 u56 56) u127 127),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z384,Z3789,Z6898,Z384⟩,⟨(R u23 Z1209 23),(R Z4887 u62 62),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z1979,(R (R Z5406 u62 62) u84 84),Z1979,Z1979⟩,⟨(R u113 Z2719 113),Z6088,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4150 u78 78) u96 96),Z7191,(R u43 Z531 43)⟩,⟨Z1364,(R Z5015 u96 96),Z1364,Z1364⟩,⟨Z2102,(R Z5611 u96 96),Z2102,Z2102⟩,⟨(R u128 Z2886 128),(R Z6266 u16 16),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3328,Z6478,(R u65 Z118 65)⟩,⟨Z908,Z4532,Z7468,Z908⟩,⟨Z1578,(R Z5173 u78 78),Z1578,Z1578⟩,⟨(R u109 Z2325 109),(R Z5754 u96 96),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z289,Z3585,(R Z6748 u16 16),Z289⟩,⟨Z1111,(R (R Z4732 u62 62) u127 127),Z1111,Z1111⟩,⟨Z1850,(R Z5343 u84 84),Z1850,Z1850⟩,⟨(R u113 Z2550 113),Z5978,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z401,Z3847,Z6941,Z401⟩,⟨Z1279,(R (R Z4917 u56 56) u78 78),Z1279,Z1279⟩,⟨Z2017,(R Z5442 u127 127),Z2017,Z2017⟩,⟨Z2772,Z6126,Z2772,Z2772⟩⟩,⟨⟨(R Z588 u16 16),(R Z4216 u96 96),Z7269,(R Z588 u16 16)⟩,⟨Z1403,(R Z5049 u62 62),Z1403,Z1403⟩,⟨Z2203,(R Z5641 u62 62),Z2203,Z2203⟩,⟨(R u124 Z2973 124),Z6302,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 (R u107 Z3035 107) 124),Z6358,(R u65 Z21 65)⟩,⟨(R u109 Z659 109),Z4334,(R Z7332 u16 16),(R u109 Z659 109)⟩,⟨Z1442,(R (R (R Z5084 u56 56) u78 78) u84 84),Z1442,Z1442⟩,⟨(R u107 Z2234 107),(R (R Z5671 u96 96) u127 127),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z176,Z3418,Z6546,Z176⟩,⟨Z991,(R (R Z4582 u62 62) u96 96),Z7574,Z991⟩,⟨(R (R (R Z1623 u87 87) u96 96) u127 127),(R (R Z5206 u62 62) u84 84),(R (R (R Z1623 u87 87) u96 96) u127 127),(R (R (R Z1623 u87 87) u96 96) u127 127)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5779 u56 56) u96 96),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z335,Z3653,Z6796,Z335⟩,⟨(R Z1147 u94 94),(R Z4792 u84 84),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1886,(R Z5367 u84 84),Z1886,Z1886⟩,⟨(R u113 Z2614 113),Z6020,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z475,(R Z4010 u96 96),Z7023,Z475⟩,⟨Z1317,Z4960,Z1317,Z1317⟩,⟨Z2062,(R Z5486 u62 62),Z2062,Z2062⟩,⟨(R u23 Z2807 23),Z6184,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u45 Z3121 45),Z6404,(R u1 Z38 1)⟩,⟨Z772,(R Z4455 u56 56),Z7398,Z772⟩,⟨Z1507,(R Z5121 u78 78),Z1507,Z1507⟩,⟨(R u107 Z2270 107),(R Z5700 u62 62),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u65 Z225 65),Z3488,Z6616,(R u65 Z225 65)⟩,⟨Z1007,(R Z4644 u62 62),Z7695,Z1007⟩,⟨Z1754,Z5259,Z1754,Z1754⟩,⟨(R u49 Z2499 49),(R (R Z5837 u62 62) u127 127),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z365,Z3756,Z6843,Z365⟩,⟨(R u23 Z1164 23),Z4851,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1955,(R Z5385 u84 84),Z1955,Z1955⟩,⟨(R u124 Z2671 124),Z6060,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4084 u96 96),Z7077,(R Z508 u78 78)⟩,⟨Z1347,(R Z5000 u62 62),Z1347,Z1347⟩,⟨Z2089,(R Z5596 u62 62),Z2089,Z2089⟩,⟨(R u128 Z2874 128),(R Z6238 u16 16),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u128 (R u124 Z3302 124) 128),Z6444,(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4499 u56 56),Z7428,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u30 Z1536 30),(R (R Z5151 u78 78) u96 96),(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u109 Z2313 109),(R Z5736 u62 62),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z265,Z3546,Z6680,Z265⟩,⟨Z1098,(R Z4701 u62 62),Z1098,Z1098⟩,⟨Z1784,(R Z5303 u56 56),Z1784,Z1784⟩,⟨Z2522,Z5907,Z2522,Z2522⟩⟩,⟨⟨Z388,Z3800,(R Z6918 u16 16),Z388⟩,⟨Z1218,(R Z4896 u62 62),Z1218,Z1218⟩,⟨Z1985,(R (R Z5411 u84 84) u127 127),Z1985,Z1985⟩,⟨Z2731,Z6096,Z2731,Z2731⟩⟩,⟨⟨(R u107 Z547 107),(R Z4166 u78 78),Z7216,(R u107 Z547 107)⟩,⟨Z1382,Z5023,Z1382,Z1382⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5616 u96 96) u127 127),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u49 Z2902 49),(R Z6274 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3353,Z6486,(R u65 Z130 65)⟩,⟨(R Z931 u84 84),(R Z4545 u62 62),Z7479,(R Z931 u84 84)⟩,⟨Z1582,(R (R Z5181 u62 62) u78 78),Z1582,Z1582⟩,⟨Z2329,(R (R Z5759 u62 62) u96 96),Z2329,Z2329⟩⟩,⟨⟨Z296,Z3602,(R Z6767 u16 16),Z296⟩,⟨(R u30 Z1115 30),(R (R Z4752 u78 78) u84 84),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1859,(R (R Z5348 u56 56) u84 84),Z1859,Z1859⟩,⟨(R u113 Z2554 113),Z5986,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z405,Z3861,Z6959,Z405⟩,⟨Z1286,Z4926,Z1286,Z1286⟩,⟨Z2022,Z5448,Z2022,Z2022⟩,⟨Z2776,Z6138,Z2776,Z2776⟩⟩,⟨⟨Z603,(R Z4240 u56 56),(R Z7296 u16 16),Z603⟩,⟨Z1411,(R (R Z5056 u62 62) u127 127),Z1411,Z1411⟩,⟨(R u43 Z2212 43),(R Z5646 u127 127),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2979,Z6310,Z2979,Z2979⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 (R u124 Z3083 124) 128),Z6370,(R u65 Z25 65)⟩,⟨(R Z665 u78 78),(R Z4353 u56 56),(R Z7339 u16 16),(R Z665 u78 78)⟩,⟨(R (R Z1460 u84 84) u96 96),(R Z5090 u78 78),(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨(R u107 Z2238 107),(R Z5683 u56 56),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R Z188 u84 84),Z3434,Z6554,(R Z188 u84 84)⟩,⟨Z995,(R (R Z4588 u96 96) u127 127),Z7612,Z995⟩,⟨(R u30 Z1636 30),(R Z5220 u62 62),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨Z2435,(R (R (R Z5788 u62 62) u96 96) u127 127),Z2435,Z2435⟩⟩,⟨⟨Z348,Z3680,Z6802,Z348⟩,⟨(R u23 Z1152 23),(R (R Z4797 u62 62) u84 84),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1890,(R (R Z5372 u84 84) u127 127),Z1890,Z1890⟩,⟨Z2628,Z6036,Z2628,Z2628⟩⟩,⟨⟨Z483,(R Z4036 u56 56),Z7028,Z483⟩,⟨Z1321,Z4980,Z1321,Z1321⟩,⟨Z2076,(R Z5495 u56 56),Z2076,Z2076⟩,⟨(R (R Z2835 u87 87) u127 127),Z6194,(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u109 Z3150 109),Z6418,(R u1 Z42 1)⟩,⟨Z776,(R Z4464 u62 62),Z7405,Z776⟩,⟨(R Z1514 u94 94),(R (R Z5128 u78 78) u96 96),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z5707 u62 62) u127 127),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3495,Z6630,(R u65 Z232 65)⟩,⟨Z1067,Z4654,Z7819,Z1067⟩,⟨Z1769,(R Z5270 u96 96),Z1769,Z1769⟩,⟨(R u113 Z2507 113),(R (R Z5848 u56 56) u62 62),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3761,Z6865,(R Z375 u16 16)⟩,⟨(R u23 Z1169 23),(R Z4860 u96 96),(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨Z1962,(R (R Z5393 u56 56) u84 84),Z1962,Z1962⟩,⟨(R u49 Z2688 49),Z6072,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z512,(R Z4116 u62 62),Z7160,Z512⟩,⟨(R Z1354 u94 94),Z5004,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2093,Z5602,Z2093,Z2093⟩,⟨Z2878,(R Z6246 u16 16),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3318,Z6456,(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4507 u62 62),Z7434,(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R u30 Z1544 30) u62 62),(R Z5159 u78 78),(R (R u30 Z1544 30) u62 62),(R (R u30 Z1544 30) u62 62)⟩,⟨(R u109 Z2317 109),(R Z5742 u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z270,Z3557,Z6694,Z270⟩,⟨(R u30 Z1103 30),(R Z4708 u127 127),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R u107 Z1818 107),(R (R Z5312 u62 62) u127 127),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2526 49),Z5960,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z392,Z3814,(R Z6927 u16 16),Z392⟩,⟨(R (R (R Z1249 u84 84) u87 87) u96 96),(R (R Z4905 u78 78) u84 84),(R (R (R Z1249 u84 84) u87 87) u96 96),(R (R (R Z1249 u84 84) u87 87) u96 96)⟩,⟨Z1989,Z5431,Z1989,Z1989⟩,⟨(R Z2757 u56 56),Z6110,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4174 u56 56) u78 78),Z7227,(R u107 Z556 107)⟩,⟨Z1388,Z5036,Z1388,Z1388⟩,⟨Z2173,(R Z5630 u62 62),Z2173,Z2173⟩,⟨(R u113 Z2934 113),(R Z6282 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨Z152,Z3372,Z6506,Z152⟩,⟨Z936,(R Z4552 u127 127),Z7504,Z936⟩,⟨(R u23 Z1586 23),(R (R (R Z5188 u56 56) u62 62) u78 78),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u45 Z2334 45),(R (R Z5764 u56 56) u96 96),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z300,Z3614,(R Z6774 u16 16),Z300⟩,⟨Z1127,(R Z4759 u78 78),Z1127,Z1127⟩,⟨Z1867,(R (R Z5353 u84 84) u96 96),Z1867,Z1867⟩,⟨(R u113 Z2558 113),Z5998,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3880,Z6972,(R u1 Z414 1)⟩,⟨Z1301,(R Z4939 u84 84),Z1301,Z1301⟩,⟨Z2044,Z5459,Z2044,Z2044⟩,⟨Z2780,Z6150,Z2780,Z2780⟩⟩,⟨⟨Z612,(R Z4252 u127 127),(R Z7308 u16 16),Z612⟩,⟨Z1415,(R (R Z5069 u56 56) u78 78),Z1415,Z1415⟩,⟨(R u43 Z2221 43),(R Z5653 u96 96),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u124 Z2986 124),Z6322,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2997,Z6336,(R u1 Z4 1)⟩,⟨Z617,(R Z4294 u84 84),(R Z7321 u16 16),Z617⟩,⟨Z1424,(R (R Z5077 u78 78) u84 84),Z1424,Z1424⟩,⟨(R u107 Z2226 107),(R Z5661 u62 62),(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z162,Z3380,Z6522,Z162⟩,⟨Z982,(R Z4566 u96 96),Z7526,Z982⟩,⟨Z1591,(R (R Z5198 u84 84) u96 96),Z1591,Z1591⟩,⟨(R u109 Z2360 109),(R (R Z5770 u56 56) u96 96),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u23 Z310 23),Z3620,Z6783,(R u23 Z310 23)⟩,⟨Z1137,Z4775,Z1137,Z1137⟩,⟨Z1877,(R (R Z5359 u56 56) u84 84),Z1877,Z1877⟩,⟨(R u49 Z2591 49),Z6007,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3885,Z6995,(R u65 Z440 65)⟩,⟨(R u30 Z1308 30),(R Z4946 u84 84),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2050,(R (R Z5471 u62 62) u96 96),Z2050,Z2050⟩,⟨Z2785,Z6160,Z2785,Z2785⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u124 Z3093 124),Z6384,(R u65 Z30 65)⟩,⟨Z724,Z4422,(R Z7358 u16 16),Z724⟩,⟨(R u30 Z1472 30),(R Z5097 u78 78),(R u30 Z1472 30),(R u30 Z1472 30)⟩,⟨(R u43 Z2243 43),(R Z5691 u62 62),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R Z193 u84 84),Z3455,Z6564,(R Z193 u84 84)⟩,⟨Z1000,(R Z4614 u62 62),Z7644,Z1000⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5247,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5809 u62 62),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z353,Z3710,Z6821,Z353⟩,⟨(R u23 Z1157 23),(R Z4828 u96 96),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u109 Z1930 109),(R (R Z5377 u84 84) u96 96),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R Z2654 u56 56) u60 60),Z6046,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z495,(R Z4048 u127 127),(R Z7054 u16 16),Z495⟩,⟨Z1327,(R Z4990 u127 127),Z1327,Z1327⟩,⟨Z2081,(R (R Z5505 u56 56) u127 127),Z2081,Z2081⟩,⟨Z2867,Z6214,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3209 u94 94),Z6428,(R u65 Z63 65)⟩,⟨(R (R Z824 u78 78) u96 96),(R Z4476 u96 96),Z7413,(R (R Z824 u78 78) u96 96)⟩,⟨(R u30 Z1521 30),(R (R Z5136 u62 62) u78 78),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u45 Z2299 45),(R (R Z5713 u56 56) u96 96),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z247,Z3506,Z6654,Z247⟩,⟨(R Z1090 u87 87),(R Z4688 u62 62),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1775,Z5280,Z1775,Z1775⟩,⟨(R u113 Z2512 113),(R (R Z5858 u56 56) u62 62),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z381,Z3769,Z6874,Z381⟩,⟨(R u23 Z1204 23),(R (R Z4867 u96 96) u127 127),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z1973,(R (R Z5401 u62 62) u84 84),Z1973,Z1973⟩,⟨(R u113 Z2712 113),Z6082,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4142 u78 78),(R Z7177 u16 16),(R u43 Z525 43)⟩,⟨Z1360,(R Z5012 u96 96),Z1360,Z1360⟩,⟨Z2099,(R Z5608 u96 96),Z2099,Z2099⟩,⟨(R u128 Z2883 128),(R Z6256 u16 16),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3325,Z6470,(R u65 Z115 65)⟩,⟨Z905,(R Z4516 u96 96),Z7451,Z905⟩,⟨Z1575,(R (R Z5168 u56 56) u78 78),Z1575,Z1575⟩,⟨(R u109 Z2322 109),(R (R Z5749 u56 56) u127 127),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z283,Z3575,Z6725,Z283⟩,⟨Z1108,(R (R Z4718 u56 56) u127 127),Z1108,Z1108⟩,⟨Z1833,(R Z5340 u84 84),Z1833,Z1833⟩,⟨(R u49 Z2531 49),Z5972,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z397,Z3842,Z6934,Z397⟩,⟨Z1275,(R (R Z4911 u78 78) u96 96),Z1275,Z1275⟩,⟨Z1994,Z5438,Z1994,Z1994⟩,⟨Z2768,Z6120,Z2768,Z2768⟩⟩,⟨⟨Z579,(R (R Z4184 u62 62) u78 78),Z7249,Z579⟩,⟨Z1398,(R Z5045 u62 62),Z1398,Z1398⟩,⟨Z2200,(R Z5637 u127 127),Z2200,Z2200⟩,⟨(R Z2970 u60 60),Z6296,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u43 Z3018 43),Z6352,(R u1 Z18 1)⟩,⟨(R u45 Z628 45),(R (R Z4308 u62 62) u84 84),(R Z7327 u16 16),(R u45 Z628 45)⟩,⟨Z1434,(R (R Z5081 u78 78) u84 84),Z1434,Z1434⟩,⟨(R u107 Z2230 107),(R Z5666 u96 96),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z167,Z3413,Z6540,Z167⟩,⟨(R Z986 u84 84),(R (R Z4574 u56 56) u96 96),Z7557,(R Z986 u84 84)⟩,⟨(R (R (R Z1620 u87 87) u96 96) u127 127),(R Z5202 u84 84),(R (R (R Z1620 u87 87) u96 96) u127 127),(R (R (R Z1620 u87 87) u96 96) u127 127)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5775 u56 56) u96 96),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z330,Z3637,Z6788,Z330⟩,⟨Z1144,(R (R Z4789 u84 84) u96 96),Z1144,Z1144⟩,⟨Z1882,(R Z5364 u84 84),Z1882,Z1882⟩,⟨(R u113 Z2604 113),Z6014,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z460,Z3984,Z7016,Z460⟩,⟨(R u30 Z1312 30),(R (R Z4951 u84 84) u127 127),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2056,Z5481,Z2056,Z2056⟩,⟨Z2804,Z6174,Z2804,Z2804⟩⟩⟩,⟨⟨⟨Z35,Z3105,Z6392,Z35⟩,⟨(R Z749 u16 16),Z4452,(R Z7384 u16 16),(R Z749 u16 16)⟩,⟨Z1503,(R Z5116 u78 78),Z1503,Z1503⟩,⟨(R u43 Z2249 43),(R Z5696 u62 62),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R u1 Z206 1),Z3464,Z6608,(R u1 Z206 1)⟩,⟨Z1004,(R Z4633 u56 56),Z7649,Z1004⟩,⟨Z1746,(R Z5256 u62 62),Z1746,Z1746⟩,⟨(R u49 Z2492 49),(R Z5826 u62 62),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z359,Z3735,Z6825,Z359⟩,⟨(R u23 Z1161 23),(R Z4845 u56 56),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1949,(R Z5382 u84 84),Z1949,Z1949⟩,⟨(R u124 Z2665 124),Z6054,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z505,Z4072,(R Z7065 u16 16),Z505⟩,⟨Z1341,Z4996,Z1341,Z1341⟩,⟨Z2086,Z5592,Z2086,Z2086⟩,⟨(R u128 Z2871 128),Z6226,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3236 u64 64),Z6438,(R u65 Z67 65)⟩,⟨(R Z828 u96 96),Z4494,Z7420,(R Z828 u96 96)⟩,⟨(R u30 Z1530 30),(R (R Z5144 u56 56) u78 78),(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u45 Z2310 45),(R Z5723 u62 62),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z261,Z3525,Z6674,Z261⟩,⟨Z1095,(R Z4694 u56 56),Z1095,Z1095⟩,⟨Z1780,Z5298,Z1780,Z1780⟩,⟨(R u113 Z2516 113),(R (R Z5868 u62 62) u127 127),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z385,Z3794,Z6909,Z385⟩,⟨Z1212,(R Z4890 u56 56),Z1212,Z1212⟩,⟨Z1981,(R (R Z5407 u84 84) u127 127),Z1981,Z1981⟩,⟨(R u113 Z2720 113),Z6090,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u43 Z532 43),(R (R Z4152 u78 78) u96 96),Z7192,(R u43 Z532 43)⟩,⟨Z1365,(R (R Z5017 u56 56) u96 96),Z1365,Z1365⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5612 u96 96),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2889,(R Z6268 u16 16),Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3339,Z6480,(R u65 Z126 65)⟩,⟨Z926,(R Z4537 u56 56),Z7469,Z926⟩,⟨Z1579,(R (R Z5174 u56 56) u78 78),Z1579,Z1579⟩,⟨(R u109 Z2326 109),(R Z5755 u96 96),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z292,Z3598,Z6756,Z292⟩,⟨(R u30 Z1112 30),Z4734,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1853,(R Z5344 u84 84),Z1853,Z1853⟩,⟨(R u113 Z2551 113),Z5980,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z402,Z3848,Z6942,Z402⟩,⟨Z1281,(R (R Z4919 u62 62) u78 78),Z1281,Z1281⟩,⟨Z2018,Z5445,Z2018,Z2018⟩,⟨Z2773,Z6128,Z2773,Z2773⟩⟩,⟨⟨(R Z590 u16 16),Z4220,Z7272,(R Z590 u16 16)⟩,⟨Z1404,(R Z5050 u127 127),Z1404,Z1404⟩,⟨Z2204,(R Z5642 u127 127),Z2204,Z2204⟩,⟨(R u124 Z2975 124),Z6304,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u107 Z3041 107),Z6360,(R u65 Z22 65)⟩,⟨(R u109 Z660 109),Z4338,(R Z7333 u16 16),(R u109 Z660 109)⟩,⟨(R u124 Z1443 124),(R (R (R Z5086 u62 62) u78 78) u84 84),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u107 Z2235 107),(R Z5676 u56 56),(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z178,Z3420,Z6548,Z178⟩,⟨Z992,(R (R Z4583 u62 62) u96 96),Z7578,Z992⟩,⟨(R (R Z1624 u87 87) u127 127),(R (R Z5207 u84 84) u127 127),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5781 u62 62) u96 96),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z341,Z3654,Z6798,Z341⟩,⟨(R u23 Z1149 23),(R Z4793 u84 84),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1887,(R Z5368 u84 84),Z1887,Z1887⟩,⟨(R u113 Z2616 113),Z6022,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z477,(R Z4012 u96 96),Z7024,Z477⟩,⟨(R u30 Z1318 30),(R Z4962 u56 56),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2064,(R Z5487 u127 127),Z2064,Z2064⟩,⟨Z2816,Z6186,Z2816,Z2816⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u109 Z3137 109),Z6406,(R u1 Z39 1)⟩,⟨Z773,(R Z4456 u56 56),Z7399,Z773⟩,⟨Z1509,(R (R Z5123 u56 56) u78 78),Z1509,Z1509⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z5701 u127 127),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩⟩,⟨⟨(R u65 Z226 65),Z3489,Z6618,(R u65 Z226 65)⟩,⟨Z1008,(R Z4646 u127 127),Z7754,Z1008⟩,⟨Z1755,(R Z5264 u56 56),Z1755,Z1755⟩,⟨(R u49 Z2502 49),(R Z5839 u56 56),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z366,Z3758,Z6857,Z366⟩,⟨(R u23 Z1166 23),(R Z4855 u56 56),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1956,(R (R Z5388 u62 62) u84 84),Z1956,Z1956⟩,⟨(R Z2677 u84 84),Z6062,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z509,Z4088,Z7078,Z509⟩,⟨Z1348,(R Z5001 u127 127),Z1348,Z1348⟩,⟨Z2090,(R Z5597 u127 127),Z2090,Z2090⟩,⟨(R u128 Z2875 128),(R Z6240 u16 16),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u128 (R u124 Z3307 124) 128),Z6450,(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4500 u56 56),Z7429,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u30 Z1540 30),(R (R (R Z5153 u56 56) u78 78) u96 96),(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R u109 Z2314 109),Z5738,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z267,Z3547,Z6682,Z267⟩,⟨(R u30 Z1100 30),(R Z4703 u62 62),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R u43 Z1789 43),(R Z5305 u62 62),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2523 49),Z5954,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z389,Z3810,(R Z6919 u16 16),Z389⟩,⟨(R Z1227 u56 56),(R (R Z4899 u56 56) u62 62),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1986,(R (R (R Z5413 u56 56) u62 62) u84 84),Z1986,Z1986⟩,⟨Z2734,Z6102,Z2734,Z2734⟩⟩,⟨⟨(R u107 Z548 107),(R Z4168 u78 78),Z7217,(R u107 Z548 107)⟩,⟨Z1383,(R Z5027 u62 62),Z1383,Z1383⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5621 u56 56),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u49 Z2911 49),(R Z6276 u16 16),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩⟩,⟨⟨⟨Z139,Z3357,Z6488,Z139⟩,⟨(R Z932 u84 84),(R Z4546 u62 62),Z7480,(R Z932 u84 84)⟩,⟨(R u23 Z1583 23),(R (R Z5182 u78 78) u127 127),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u45 Z2330 45),(R (R Z5760 u96 96) u127 127),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z297 u78 78),Z3603,(R Z6769 u16 16),(R Z297 u78 78)⟩,⟨Z1122,(R Z4753 u78 78),Z1122,Z1122⟩,⟨Z1862,(R (R Z5350 u62 62) u84 84),Z1862,Z1862⟩,⟨(R u113 Z2555 113),Z5988,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z406,Z3866,Z6965,Z406⟩,⟨Z1287,Z4932,Z1287,Z1287⟩,⟨Z2032,(R Z5450 u56 56),Z2032,Z2032⟩,⟨Z2777,Z6140,Z2777,Z2777⟩⟩,⟨⟨Z604,(R Z4245 u62 62),(R Z7303 u16 16),Z604⟩,⟨Z1412,(R (R Z5057 u78 78) u84 84),Z1412,Z1412⟩,⟨(R u43 Z2213 43),(R (R Z5648 u56 56) u62 62),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 Z2983 124),Z6312,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 (R u124 Z3085 124) 128),Z6372,(R u65 Z26 65)⟩,⟨(R u30 Z677 30),(R Z4362 u62 62),(R Z7340 u16 16),(R u30 Z677 30)⟩,⟨Z1466,(R (R Z5092 u78 78) u96 96),Z1466,Z1466⟩,⟨(R u107 Z2239 107),(R Z5685 u62 62),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z189,Z3439,Z6556,Z189⟩,⟨Z996,Z4592,Z7619,Z996⟩,⟨(R (R Z1650 u16 16) u64 64),Z5235,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2456 u64 64),Z5790,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z349 u87 87),Z3684,Z6811,(R Z349 u87 87)⟩,⟨(R u23 Z1153 23),(R (R Z4798 u84 84) u127 127),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u45 Z1892 45),(R (R Z5373 u84 84) u96 96),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2638,(R Z6038 u16 16),Z2638,Z2638⟩⟩,⟨⟨Z484,(R Z4041 u62 62),Z7029,Z484⟩,⟨Z1323,(R Z4981 u96 96),Z1323,Z1323⟩,⟨Z2077,(R Z5497 u62 62),Z2077,Z2077⟩,⟨(R Z2836 u87 87),Z6202,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u109 Z3151 109),Z6420,(R u1 Z43 1)⟩,⟨Z808,(R Z4466 u127 127),Z7406,Z808⟩,⟨(R Z1515 u94 94),(R Z5129 u78 78),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2275 107),(R Z5708 u96 96),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨(R u65 Z233 65),Z3496,Z6634,(R u65 Z233 65)⟩,⟨Z1076,(R Z4660 u56 56),Z7823,Z1076⟩,⟨Z1770,(R Z5271 u96 96),Z1770,Z1770⟩,⟨(R u113 Z2508 113),(R (R Z5852 u62 62) u127 127),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3762,Z6869,(R Z377 u16 16)⟩,⟨(R u23 Z1173 23),(R Z4861 u96 96),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z1963,(R (R Z5395 u62 62) u84 84),Z1963,Z1963⟩,⟨(R u49 Z2692 49),Z6074,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4120 u127 127),Z7163,(R u43 Z516 43)⟩,⟨(R Z1355 u94 94),Z5006,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2094,Z5603,Z2094,Z2094⟩,⟨Z2879,(R Z6248 u16 16),Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3320,Z6462,(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4508 u62 62),Z7442,(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R u30 Z1545 30) u62 62),(R (R Z5161 u56 56) u78 78),(R (R u30 Z1545 30) u62 62),(R (R u30 Z1545 30) u62 62)⟩,⟨(R u109 Z2318 109),(R Z5743 u56 56),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z272,Z3559,Z6696,Z272⟩,⟨(R u30 Z1104 30),(R (R Z4713 u56 56) u62 62),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R u107 Z1819 107),(R (R Z5317 u84 84) u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2527 49),Z5962,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z393,Z3816,(R Z6928 u16 16),Z393⟩,⟨(R (R Z1251 u87 87) u96 96),(R Z4906 u78 78),(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,⟨Z1990,Z5432,Z1990,Z1990⟩,⟨(R Z2759 u62 62),Z6112,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4176 u56 56) u78 78),Z7228,(R u107 Z557 107)⟩,⟨Z1391,(R Z5040 u62 62),Z1391,Z1391⟩,⟨Z2175,(R Z5631 u127 127),Z2175,Z2175⟩,⟨(R u113 Z2937 113),(R Z6284 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨Z158,Z3373,Z6510,Z158⟩,⟨(R u23 Z941 23),(R Z4554 u96 96),Z7506,(R u23 Z941 23)⟩,⟨(R u23 Z1587 23),(R (R (R Z5189 u56 56) u78 78) u127 127),(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u45 Z2336 45),(R (R Z5766 u62 62) u96 96),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u23 Z303 23),Z3615,(R Z6775 u16 16),(R u23 Z303 23)⟩,⟨Z1128,(R (R Z4764 u56 56) u78 78),Z1128,Z1128⟩,⟨Z1869,(R Z5355 u84 84),Z1869,Z1869⟩,⟨Z2575,Z6000,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z420 1),Z3881,Z6976,(R u1 Z420 1)⟩,⟨Z1304,(R Z4940 u84 84),Z1304,Z1304⟩,⟨Z2046,(R Z5460 u56 56),Z2046,Z2046⟩,⟨Z2781,Z6152,Z2781,Z2781⟩⟩,⟨⟨Z613,(R Z4264 u84 84),(R Z7312 u16 16),Z613⟩,⟨Z1416,(R (R Z5071 u62 62) u78 78),Z1416,Z1416⟩,⟨(R u43 Z2222 43),Z5654,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z2987 124),Z6326,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2999,Z6338,(R u1 Z5 1)⟩,⟨(R u45 Z622 45),(R (R Z4300 u56 56) u84 84),(R Z7322 u16 16),(R u45 Z622 45)⟩,⟨Z1425,(R (R (R Z5078 u78 78) u84 84) u96 96),Z1425,Z1425⟩,⟨(R u107 Z2227 107),(R Z5662 u127 127),(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z164,Z3392,Z6524,Z164⟩,⟨(R (R Z983 u84 84) u87 87),(R Z4568 u96 96),Z7541,(R (R Z983 u84 84) u87 87)⟩,⟨(R u23 Z1592 23),(R Z5199 u84 84),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 Z2361 109),(R (R Z5772 u62 62) u96 96),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z315,Z3632,Z6785,Z315⟩,⟨Z1140,(R Z4782 u62 62),Z1140,Z1140⟩,⟨Z1878,(R (R Z5361 u62 62) u84 84),Z1878,Z1878⟩,⟨Z2600,Z6008,Z2600,Z2600⟩⟩,⟨⟨(R u65 Z449 65),Z3886,Z6996,(R u65 Z449 65)⟩,⟨Z1309,(R Z4947 u84 84),Z1309,Z1309⟩,⟨Z2051,Z5473,Z2051,Z2051⟩,⟨Z2786,Z6162,Z2786,Z2786⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u128 (R u124 Z3096 124) 128),Z6386,(R u65 Z31 65)⟩,⟨(R Z746 u16 16),Z4426,(R Z7378 u16 16),(R Z746 u16 16)⟩,⟨(R u30 Z1473 30),(R (R Z5098 u56 56) u78 78),(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u43 Z2244 43),(R Z5692 u127 127),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z194,Z3460,Z6602,Z194⟩,⟨Z1001,(R Z4616 u62 62),Z7646,Z1001⟩,⟨Z1731,(R Z5248 u96 96),Z1731,Z1731⟩,⟨(R u128 Z2481 128),(R (R Z5812 u56 56) u62 62),(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z354,Z3716,Z6822,Z354⟩,⟨(R u23 Z1158 23),(R Z4834 u56 56),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u109 Z1931 109),(R (R (R Z5378 u56 56) u84 84) u96 96),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u124 Z2659 124),Z6048,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z499,(R Z4052 u78 78),(R Z7055 u16 16),Z499⟩,⟨Z1335,(R Z4992 u96 96),Z1335,Z1335⟩,⟨Z2082,(R (R Z5508 u62 62) u127 127),Z2082,Z2082⟩,⟨(R u128 Z2868 128),Z6218,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3232 u64 64),Z6430,(R u65 Z64 65)⟩,⟨(R Z825 u78 78),Z4480,Z7417,(R Z825 u78 78)⟩,⟨(R u30 Z1522 30),(R (R Z5138 u78 78) u96 96),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u45 Z2300 45),(R (R Z5715 u62 62) u96 96),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z249,Z3517,Z6658,Z249⟩,⟨(R Z1091 u87 87),(R Z4690 u127 127),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1777,(R Z5283 u62 62),Z1777,Z1777⟩,⟨(R u113 Z2513 113),(R (R Z5859 u56 56) u127 127),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z382,Z3773,(R Z6885 u16 16),Z382⟩,⟨(R u23 Z1206 23),Z4870,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z1975,(R (R Z5402 u84 84) u127 127),Z1975,Z1975⟩,⟨(R u113 Z2713 113),Z6084,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u43 Z528 43),(R Z4143 u78 78),(R Z7178 u16 16),(R u43 Z528 43)⟩,⟨Z1361,(R Z5013 u96 96),Z1361,Z1361⟩,⟨Z2100,(R Z5609 u96 96),Z2100,Z2100⟩,⟨(R u128 Z2884 128),(R Z6262 u16 16),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3326,Z6472,(R u65 Z116 65)⟩,⟨Z906,Z4520,Z7463,Z906⟩,⟨Z1576,(R (R Z5170 u62 62) u78 78),Z1576,Z1576⟩,⟨(R u109 Z2323 109),(R (R Z5752 u62 62) u127 127),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z285,Z3578,Z6726,Z285⟩,⟨(R u30 Z1109 30),(R (R Z4720 u56 56) u127 127),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1837,(R Z5341 u84 84),Z1837,Z1837⟩,⟨(R u49 Z2532 49),Z5974,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z398,Z3843,Z6936,Z398⟩,⟨Z1276,(R Z4913 u78 78),Z1276,Z1276⟩,⟨Z1995,(R Z5439 u56 56),Z1995,Z1995⟩,⟨Z2769,Z6122,Z2769,Z2769⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4188 u78 78) u127 127),Z7255,(R Z586 u16 16)⟩,⟨Z1399,(R Z5046 u127 127),Z1399,Z1399⟩,⟨Z2201,Z5638,Z2201,Z2201⟩,⟨(R Z2971 u62 62),Z6298,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 (R u107 Z3028 107) 124),Z6354,(R u65 Z19 65)⟩,⟨(R u45 Z634 45),(R (R Z4310 u84 84) u127 127),(R Z7328 u16 16),(R u45 Z634 45)⟩,⟨(R Z1435 u60 60),(R (R Z5082 u78 78) u84 84),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u107 Z2232 107),(R (R Z5668 u56 56) u96 96),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z172,Z3415,Z6542,Z172⟩,⟨(R Z988 u87 87),(R (R Z4576 u56 56) u96 96),Z7568,(R Z988 u87 87)⟩,⟨(R (R Z1621 u96 96) u127 127),(R Z5203 u84 84),(R (R Z1621 u96 96) u127 127),(R (R Z1621 u96 96) u127 127)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z5777 u62 62) u96 96),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z331,Z3639,Z6789,Z331⟩,⟨(R Z1145 u94 94),(R Z4790 u84 84),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1884,(R Z5365 u84 84),Z1884,Z1884⟩,⟨(R u113 Z2605 113),Z6016,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z471,Z4004,Z7017,Z471⟩,⟨(R u30 Z1313 30),Z4953,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2058,Z5482,Z2058,Z2058⟩,⟨(R u23 Z2805 23),Z6178,(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u45 Z3117 45),Z6394,(R u1 Z36 1)⟩,⟨Z758,(R Z4453 u56 56),(R Z7385 u16 16),Z758⟩,⟨Z1505,(R (R Z5117 u78 78) u96 96),Z1505,Z1505⟩,⟨(R u43 Z2251 43),(R Z5697 u127 127),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z218,Z3465,Z6610,Z218⟩,⟨Z1005,(R Z4636 u56 56),Z7663,Z1005⟩,⟨Z1748,(R Z5257 u127 127),Z1748,Z1748⟩,⟨(R u49 Z2495 49),(R Z5830 u62 62),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z360,Z3737,Z6833,Z360⟩,⟨(R u23 Z1162 23),(R Z4847 u62 62),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1950,(R Z5383 u84 84),Z1950,Z1950⟩,⟨Z2666,Z6056,Z2666,Z2666⟩⟩,⟨⟨(R Z506 u78 78),Z4076,Z7069,(R Z506 u78 78)⟩,⟨Z1342,Z4997,Z1342,Z1342⟩,⟨Z2087,Z5593,Z2087,Z2087⟩,⟨Z2872,(R Z6234 u16 16),Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3237,Z6440,(R u65 Z68 65)⟩,⟨(R (R Z829 u78 78) u96 96),(R Z4497 u56 56),Z7424,(R (R Z829 u78 78) u96 96)⟩,⟨(R u30 Z1531 30),(R (R Z5146 u62 62) u78 78),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u45 Z2311 45),(R Z5728 u56 56),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z262,Z3536,Z6676,Z262⟩,⟨Z1096,(R Z4695 u56 56),Z1096,Z1096⟩,⟨Z1781,(R Z5299 u56 56),Z1781,Z1781⟩,⟨(R u113 Z2517 113),(R (R (R Z5871 u56 56) u62 62) u127 127),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z386,Z3795,Z6912,Z386⟩,⟨Z1213,(R Z4892 u62 62),Z1213,Z1213⟩,⟨Z1982,(R (R Z5408 u56 56) u84 84),Z1982,Z1982⟩,⟨(R u113 Z2725 113),Z6092,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4156 u78 78),Z7200,(R u107 Z542 107)⟩,⟨Z1371,(R (R Z5019 u62 62) u96 96),Z1371,Z1371⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5613 u56 56) u96 96),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2893,(R Z6270 u16 16),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3341,Z6482,(R u65 Z127 65)⟩,⟨Z927,(R Z4539 u56 56),Z7474,Z927⟩,⟨(R u23 Z1580 23),(R (R Z5176 u62 62) u78 78),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2327 109),(R Z5756 u96 96),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3599,Z6758,(R Z294 u78 78)⟩,⟨(R u30 Z1113 30),Z4745,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1854,(R Z5346 u84 84),Z1854,Z1854⟩,⟨(R u113 Z2552 113),Z5982,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z403,Z3849,Z6953,Z403⟩,⟨Z1283,(R (R Z4920 u78 78) u127 127),Z1283,Z1283⟩,⟨Z2020,Z5446,Z2020,Z2020⟩,⟨Z2774,Z6130,Z2774,Z2774⟩⟩,⟨⟨(R Z591 u16 16),Z4224,(R Z7294 u16 16),(R Z591 u16 16)⟩,⟨Z1409,(R (R Z5052 u56 56) u62 62),Z1409,Z1409⟩,⟨Z2205,(R Z5643 u56 56),Z2205,Z2205⟩,⟨(R u124 Z2976 124),Z6306,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u107 Z3045 107),Z6362,(R u65 Z23 65)⟩,⟨(R u109 Z663 109),Z4342,(R Z7335 u16 16),(R u109 Z663 109)⟩,⟨(R u124 Z1449 124),(R (R (R Z5087 u78 78) u84 84) u127 127),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u107 Z2236 107),(R Z5678 u62 62),(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z182,Z3432,Z6550,Z182⟩,⟨Z993,(R (R Z4584 u62 62) u96 96),Z7586,Z993⟩,⟨(R u30 Z1626 30),Z5211,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z5784 u56 56) u62 62) u96 96),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z344,Z3672,Z6800,Z344⟩,⟨(R u23 Z1150 23),(R Z4794 u84 84),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1888,(R (R Z5369 u56 56) u84 84),Z1888,Z1888⟩,⟨(R u113 Z2617 113),Z6032,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z478,Z4020,Z7025,Z478⟩,⟨(R u30 Z1319 30),(R Z4964 u62 62),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2067,(R Z5492 u62 62),Z2067,Z2067⟩,⟨Z2819,Z6188,Z2819,Z2819⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u109 Z3139 109),Z6410,(R u1 Z40 1)⟩,⟨Z774,(R Z4461 u62 62),Z7401,Z774⟩,⟨Z1510,(R (R Z5125 u62 62) u78 78),Z1510,Z1510⟩,⟨(R u107 Z2272 107),(R (R Z5703 u56 56) u62 62),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u65 Z227 65),Z3491,Z6620,(R u65 Z227 65)⟩,⟨Z1009,(R Z4648 u127 127),Z7755,Z1009⟩,⟨Z1756,(R Z5266 u62 62),Z1756,Z1756⟩,⟨(R u49 Z2505 49),(R Z5841 u62 62),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z369,Z3759,Z6858,Z369⟩,⟨(R u23 Z1167 23),(R Z4857 u62 62),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1959,(R Z5390 u84 84),Z1959,Z1959⟩,⟨Z2681,Z6064,Z2681,Z2681⟩⟩,⟨⟨(R Z510 u78 78),Z4100,Z7103,(R Z510 u78 78)⟩,⟨Z1349,(R Z5002 u96 96),Z1349,Z1349⟩,⟨Z2091,(R Z5598 u96 96),Z2091,Z2091⟩,⟨Z2876,(R Z6242 u16 16),Z2876,Z2876⟩⟩⟩,⟨⟨⟨Z87,(R u128 (R (R Z3314 u96 96) u127 127) 128),Z6452,Z87⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4505 u62 62),Z7430,(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R u30 Z1541 30) u62 62),(R (R (R Z5155 u62 62) u78 78) u96 96),(R (R u30 Z1541 30) u62 62),(R (R u30 Z1541 30) u62 62)⟩,⟨(R u109 Z2315 109),(R Z5739 u56 56),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z268,Z3548,Z6690,Z268⟩,⟨Z1101,(R Z4704 u62 62),Z1101,Z1101⟩,⟨(R u43 Z1792 43),(R (R Z5308 u56 56) u62 62),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2524 49),Z5956,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z390,Z3811,(R Z6920 u16 16),Z390⟩,⟨Z1243,(R (R Z4900 u56 56) u127 127),Z1243,Z1243⟩,⟨Z1987,(R (R (R Z5414 u56 56) u84 84) u127 127),Z1987,Z1987⟩,⟨(R (R Z2755 u56 56) u62 62),(R Z6106 u16 16),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4170 u78 78),Z7224,(R u107 Z551 107)⟩,⟨Z1385,(R Z5034 u62 62),Z1385,Z1385⟩,⟨Z2155,(R Z5623 u62 62),Z2155,Z2155⟩,⟨(R u113 Z2924 113),(R Z6278 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨Z141,Z3359,Z6494,Z141⟩,⟨(R Z933 u84 84),(R Z4547 u62 62),Z7483,(R Z933 u84 84)⟩,⟨Z1584,(R (R Z5183 u56 56) u78 78),Z1584,Z1584⟩,⟨(R u45 Z2331 45),(R Z5761 u96 96),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z298 u78 78),Z3604,(R Z6772 u16 16),(R Z298 u78 78)⟩,⟨Z1124,(R Z4757 u78 78),Z1124,Z1124⟩,⟨Z1863,(R (R Z5351 u84 84) u127 127),Z1863,Z1863⟩,⟨(R u113 Z2556 113),Z5990,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3868,Z6966,(R u1 Z408 1)⟩,⟨Z1292,(R Z4933 u56 56),Z1292,Z1292⟩,⟨Z2035,(R Z5452 u62 62),Z2035,Z2035⟩,⟨Z2778,Z6142,Z2778,Z2778⟩⟩,⟨⟨Z605,(R Z4247 u62 62),(R Z7305 u16 16),Z605⟩,⟨Z1413,(R Z5058 u78 78),Z1413,Z1413⟩,⟨(R u43 Z2214 43),(R (R Z5649 u56 56) u127 127),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z2984 124),Z6318,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 (R u124 Z3089 124) 128),Z6374,(R u65 Z27 65)⟩,⟨(R u30 Z679 30),(R Z4364 u62 62),(R Z7343 u16 16),(R u30 Z679 30)⟩,⟨(R u30 Z1467 30),(R Z5093 u78 78),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2240 107),(R Z5686 u127 127),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R Z190 u84 84),Z3451,Z6558,(R Z190 u84 84)⟩,⟨Z997,Z4596,Z7623,Z997⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5241,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2457 u16 16),(R Z5792 u56 56),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z350 u87 87),Z3690,Z6812,(R Z350 u87 87)⟩,⟨(R u23 Z1154 23),Z4804,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u109 Z1918 109),(R (R Z5374 u84 84) u96 96),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z6040 u16 16),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z485,(R Z4042 u62 62),(R Z7037 u16 16),Z485⟩,⟨(R u30 Z1324 30),Z4985,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2078,(R Z5499 u56 56),Z2078,Z2078⟩,⟨(R (R Z2837 u87 87) u127 127),Z6204,(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3153 u127 127),Z6422,(R u1 Z44 1)⟩,⟨Z810,(R Z4468 u127 127),Z7407,Z810⟩,⟨(R Z1516 u94 94),(R Z5130 u78 78),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z5709 u96 96),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩⟩,⟨⟨(R u65 Z237 65),Z3498,Z6638,(R u65 Z237 65)⟩,⟨Z1077,(R Z4668 u62 62),Z7833,Z1077⟩,⟨Z1771,(R (R Z5273 u56 56) u96 96),Z1771,Z1771⟩,⟨(R u113 Z2509 113),(R Z5853 u56 56),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3763,Z6870,(R Z378 u16 16)⟩,⟨Z1201,(R Z4863 u96 96),Z1201,Z1201⟩,⟨Z1964,(R (R Z5396 u84 84) u127 127),Z1964,Z1964⟩,⟨(R u49 Z2693 49),Z6076,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4124 u78 78),(R Z7173 u16 16),(R u43 Z519 43)⟩,⟨(R Z1356 u94 94),(R Z5008 u56 56),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2095,(R Z5604 u56 56),Z2095,Z2095⟩,⟨(R u128 Z2880 128),(R Z6250 u16 16),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3321,Z6464,(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4510 u127 127),Z7447,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1572,(R (R Z5163 u62 62) u78 78),Z1572,Z1572⟩,⟨(R u109 Z2319 109),(R Z5745 u62 62),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z273,Z3560,Z6702,Z273⟩,⟨Z1105,(R (R Z4714 u56 56) u62 62),Z1105,Z1105⟩,⟨(R u107 Z1827 107),(R Z5319 u84 84),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2528 49),(R Z5966 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z394,Z3817,(R Z6929 u16 16),Z394⟩,⟨(R (R (R Z1252 u84 84) u87 87) u96 96),(R Z4908 u78 78),(R (R (R Z1252 u84 84) u87 87) u96 96),(R (R (R Z1252 u84 84) u87 87) u96 96)⟩,⟨Z1991,Z5434,Z1991,Z1991⟩,⟨(R (R Z2760 u56 56) u62 62),Z6114,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4181 u62 62) u78 78),Z7235,(R u107 Z558 107)⟩,⟨Z1394,(R Z5041 u127 127),Z1394,Z1394⟩,⟨Z2176,Z5632,Z2176,Z2176⟩,⟨Z2942,(R Z6286 u16 16),Z2942,Z2942⟩⟩⟩,⟨⟨⟨Z159,Z3375,Z6514,Z159⟩,⟨(R u23 Z943 23),(R Z4556 u96 96),Z7507,(R u23 Z943 23)⟩,⟨Z1588,(R (R (R Z5192 u62 62) u78 78) u127 127),Z1588,Z1588⟩,⟨(R u45 Z2338 45),(R (R Z5767 u96 96) u127 127),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u23 Z306 23),Z3616,Z6779,(R u23 Z306 23)⟩,⟨Z1131,(R (R Z4766 u62 62) u78 78),Z1131,Z1131⟩,⟨Z1873,(R Z5356 u84 84),Z1873,Z1873⟩,⟨(R u49 Z2576 49),Z6002,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3882,Z6977,(R u1 Z423 1)⟩,⟨Z1305,(R Z4941 u84 84),Z1305,Z1305⟩,⟨Z2047,(R Z5462 u62 62),Z2047,Z2047⟩,⟨Z2782,Z6154,Z2782,Z2782⟩⟩,⟨⟨Z614,(R (R Z4274 u84 84) u96 96),(R Z7314 u16 16),Z614⟩,⟨Z1418,(R (R Z5072 u78 78) u127 127),Z1418,Z1418⟩,⟨(R u43 Z2223 43),Z5655,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z2988 124),Z6330,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u43 Z3011 43),Z6340,(R u1 Z9 1)⟩,⟨(R u45 Z625 45),(R (R Z4305 u62 62) u84 84),(R Z7325 u16 16),(R u45 Z625 45)⟩,⟨Z1427,(R (R Z5079 u78 78) u84 84),Z1427,Z1427⟩,⟨(R u107 Z2228 107),(R Z5664 u96 96),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z165,Z3399,Z6526,Z165⟩,⟨(R (R Z984 u84 84) u87 87),(R Z4570 u96 96),Z7552,(R (R Z984 u84 84) u87 87)⟩,⟨Z1610,(R Z5200 u84 84),Z1610,Z1610⟩,⟨(R u109 Z2363 109),(R (R Z5773 u96 96) u127 127),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u23 Z320 23),Z3633,Z6786,(R u23 Z320 23)⟩,⟨(R Z1142 u94 94),(R Z4787 u84 84),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1879,(R (R Z5362 u84 84) u127 127),Z1879,Z1879⟩,⟨(R u113 Z2602 113),Z6010,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z455,(R Z3979 u78 78),Z6997,Z455⟩,⟨Z1310,(R (R Z4948 u56 56) u84 84),Z1310,Z1310⟩,⟨Z2053,Z5475,Z2053,Z2053⟩,⟨Z2787,(R Z6170 u16 16),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 (R u124 Z3097 124) 128),Z6388,(R u65 Z32 65)⟩,⟨(R Z747 u16 16),(R Z4430 u96 96),(R Z7379 u16 16),(R Z747 u16 16)⟩,⟨(R u30 Z1474 30),(R (R Z5100 u62 62) u78 78),(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u43 Z2246 43),Z5693,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u1 Z195 1),Z3462,Z6604,(R u1 Z195 1)⟩,⟨Z1002,(R Z4620 u127 127),Z7647,Z1002⟩,⟨Z1742,Z5252,Z1742,Z1742⟩,⟨Z2483,(R (R Z5816 u62 62) u127 127),Z2483,Z2483⟩⟩,⟨⟨Z356,Z3719,Z6823,Z356⟩,⟨(R u23 Z1159 23),(R Z4836 u62 62),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1939,(R (R (R Z5380 u62 62) u84 84) u96 96),Z1939,Z1939⟩,⟨Z2660,Z6050,Z2660,Z2660⟩⟩,⟨⟨Z500,Z4056,(R Z7056 u16 16),Z500⟩,⟨Z1336,Z4993,Z1336,Z1336⟩,⟨Z2084,Z5587,Z2084,Z2084⟩,⟨Z2869,Z6220,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3234 u64 64),Z6434,(R u65 Z65 65)⟩,⟨(R (R Z826 u78 78) u96 96),Z4490,Z7418,(R (R Z826 u78 78) u96 96)⟩,⟨(R u30 Z1525 30),(R Z5140 u78 78),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u45 Z2301 45),(R (R Z5716 u96 96) u127 127),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z255,Z3521,Z6662,Z255⟩,⟨Z1093,(R Z4692 u127 127),Z1093,Z1093⟩,⟨Z1778,(R Z5290 u62 62),Z1778,Z1778⟩,⟨(R u113 Z2514 113),(R (R Z5862 u62 62) u127 127),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z383,Z3774,Z6896,Z383⟩,⟨(R u23 Z1207 23),(R Z4881 u62 62),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z1976,(R (R Z5404 u56 56) u84 84),Z1976,Z1976⟩,⟨(R u113 Z2714 113),Z6086,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4144 u78 78),(R Z7184 u16 16),(R u43 Z530 43)⟩,⟨Z1362,(R Z5014 u96 96),Z1362,Z1362⟩,⟨Z2101,(R Z5610 u96 96),Z2101,Z2101⟩,⟨Z2885,(R Z6264 u16 16),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3327,Z6476,(R u65 Z117 65)⟩,⟨Z907,Z4530,Z7464,Z907⟩,⟨(R u23 Z1577 23),(R (R Z5171 u78 78) u127 127),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 Z2324 109),(R Z5753 u96 96),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z286,Z3581,Z6742,Z286⟩,⟨(R u30 Z1110 30),(R (R Z4730 u62 62) u127 127),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1849,(R (R Z5342 u84 84) u96 96),Z1849,Z1849⟩,⟨(R u113 Z2549 113),Z5976,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z399,Z3845,Z6940,Z399⟩,⟨Z1278,(R Z4915 u78 78),Z1278,Z1278⟩,⟨Z2006,(R Z5441 u62 62),Z2006,Z2006⟩,⟨Z2770,Z6124,Z2770,Z2770⟩⟩,⟨⟨(R Z587 u16 16),(R Z4214 u96 96),Z7266,(R Z587 u16 16)⟩,⟨Z1401,(R Z5047 u56 56),Z1401,Z1401⟩,⟨Z2202,(R Z5639 u56 56),Z2202,Z2202⟩,⟨(R (R Z2972 u60 60) u62 62),Z6300,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 (R u107 Z3033 107) 124),Z6356,(R u65 Z20 65)⟩,⟨(R u109 Z657 109),Z4320,(R Z7330 u16 16),(R u109 Z657 109)⟩,⟨(R Z1436 u60 60),(R (R Z5083 u78 78) u84 84),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u107 Z2233 107),(R (R Z5670 u62 62) u96 96),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z174,Z3417,Z6544,Z174⟩,⟨Z990,(R (R Z4581 u62 62) u96 96),Z7573,Z990⟩,⟨(R (R (R Z1622 u87 87) u96 96) u127 127),(R (R Z5204 u56 56) u84 84),(R (R (R Z1622 u87 87) u96 96) u127 127),(R (R (R Z1622 u87 87) u96 96) u127 127)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z5778 u96 96) u127 127),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z333,Z3641,Z6794,Z333⟩,⟨(R Z1146 u94 94),(R Z4791 u84 84),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1885,(R Z5366 u84 84),Z1885,Z1885⟩,⟨(R u113 Z2613 113),Z6018,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z472,Z4008,Z7022,Z472⟩,⟨(R u30 Z1314 30),Z4954,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2060,(R Z5484 u56 56),Z2060,Z2060⟩,⟨(R u23 Z2806 23),Z6182,(R u23 Z2806 23),(R u23 Z2806 23)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u45 Z3119 45),Z6402,(R u1 Z37 1)⟩,⟨Z767,(R Z4454 u56 56),(R Z7388 u16 16),Z767⟩,⟨Z1506,(R Z5119 u78 78),Z1506,Z1506⟩,⟨(R u107 Z2269 107),(R Z5698 u56 56),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R u65 Z221 65),Z3467,Z6612,(R u65 Z221 65)⟩,⟨Z1006,(R Z4642 u62 62),Z7664,Z1006⟩,⟨Z1749,(R Z5258 u96 96),Z1749,Z1749⟩,⟨(R u49 Z2496 49),(R (R Z5833 u56 56) u62 62),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z363,Z3741,Z6842,Z363⟩,⟨(R u23 Z1163 23),(R Z4849 u96 96),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1953,(R Z5384 u84 84),Z1953,Z1953⟩,⟨(R u124 Z2668 124),Z6058,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4082 u96 96),Z7070,(R Z507 u78 78)⟩,⟨Z1343,(R Z4998 u56 56),Z1343,Z1343⟩,⟨Z2088,(R Z5594 u56 56),Z2088,Z2088⟩,⟨Z2873,(R Z6236 u16 16),Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u128 (R u124 Z3301 124) 128),Z6442,(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4498 u56 56),Z7426,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u30 Z1533 30),(R (R Z5149 u78 78) u96 96),(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u45 Z2312 45),(R Z5730 u62 62),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z263,Z3540,Z6678,Z263⟩,⟨(R u30 Z1097 30),(R Z4696 u56 56),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1782,(R Z5301 u62 62),Z1782,Z1782⟩,⟨(R u113 Z2521 113),Z5903,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z387,Z3799,(R Z6917 u16 16),Z387⟩,⟨Z1215,(R Z4894 u56 56),Z1215,Z1215⟩,⟨Z1984,(R (R Z5410 u62 62) u84 84),Z1984,Z1984⟩,⟨(R u113 Z2726 113),Z6094,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4160 u78 78),Z7205,(R u107 Z545 107)⟩,⟨Z1381,(R (R Z5020 u96 96) u127 127),Z1381,Z1381⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5615 u62 62) u96 96),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u49 Z2898 49),(R Z6272 u16 16),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3352,Z6484,(R u65 Z128 65)⟩,⟨(R Z930 u84 84),(R Z4540 u56 56),Z7475,(R Z930 u84 84)⟩,⟨(R u23 Z1581 23),(R (R Z5179 u56 56) u78 78),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 Z2328 109),(R (R Z5757 u56 56) u96 96),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3601,(R Z6766 u16 16),(R Z295 u78 78)⟩,⟨Z1114,(R Z4749 u62 62),Z1114,Z1114⟩,⟨Z1856,(R Z5347 u84 84),Z1856,Z1856⟩,⟨(R u113 Z2553 113),Z5984,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z404,Z3854,Z6954,Z404⟩,⟨Z1284,Z4924,Z1284,Z1284⟩,⟨Z2021,Z5447,Z2021,Z2021⟩,⟨Z2775,Z6132,Z2775,Z2775⟩⟩,⟨⟨Z602,Z4232,(R Z7295 u16 16),Z602⟩,⟨Z1410,(R (R Z5053 u56 56) u127 127),Z1410,Z1410⟩,⟨Z2206,(R Z5645 u62 62),Z2206,Z2206⟩,⟨Z2978,Z6308,Z2978,Z2978⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u128 (R u124 Z3079 124) 128),Z6364,(R u65 Z24 65)⟩,⟨(R u109 Z664 109),Z4350,(R Z7336 u16 16),(R u109 Z664 109)⟩,⟨(R u124 Z1455 124),(R Z5089 u78 78),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u107 Z2237 107),(R Z5679 u127 127),(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z185,Z3433,Z6552,Z185⟩,⟨Z994,(R (R Z4586 u96 96) u127 127),Z7595,Z994⟩,⟨(R u30 Z1627 30),(R Z5218 u56 56),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z5785 u56 56) u96 96) u127 127),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z347 u87 87),Z3675,Z6801,(R Z347 u87 87)⟩,⟨(R u23 Z1151 23),(R (R Z4795 u56 56) u84 84),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1889,(R (R Z5371 u62 62) u84 84),Z1889,Z1889⟩,⟨Z2626,Z6034,Z2626,Z2626⟩⟩,⟨⟨Z480,(R Z4033 u56 56),Z7027,Z480⟩,⟨(R u30 Z1320 30),(R Z4965 u127 127),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R Z2072 u56 56),Z5494,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R Z2834 u127 127),Z6190,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u109 Z3141 109),Z6412,(R u1 Z41 1)⟩,⟨Z775,(R Z4463 u62 62),Z7403,Z775⟩,⟨(R Z1513 u94 94),(R Z5127 u78 78),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2273 107),(R (R Z5704 u56 56) u127 127),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R u65 Z231 65),Z3493,Z6624,(R u65 Z231 65)⟩,⟨Z1042,Z4650,Z7756,Z1042⟩,⟨Z1768,(R Z5267 u127 127),Z1768,Z1768⟩,⟨(R u113 Z2506 113),(R Z5845 u62 62),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z372,Z3760,Z6863,Z372⟩,⟨(R u23 Z1168 23),(R Z4859 u96 96),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1961,(R Z5392 u84 84),Z1961,Z1961⟩,⟨(R u49 Z2682 49),Z6070,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4108 u56 56),Z7131,(R Z511 u78 78)⟩,⟨Z1353,Z5003,Z1353,Z1353⟩,⟨Z2092,Z5600,Z2092,Z2092⟩,⟨(R u128 Z2877 128),(R Z6244 u16 16),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩⟩,⟨⟨⟨Z88,Z3317,Z6454,Z88⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4506 u62 62),Z7431,(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R u30 Z1542 30) u62 62),(R Z5158 u78 78),(R (R u30 Z1542 30) u62 62),(R (R u30 Z1542 30) u62 62)⟩,⟨(R u109 Z2316 109),(R Z5741 u62 62),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z269,Z3553,Z6692,Z269⟩,⟨Z1102,(R Z4706 u127 127),Z1102,Z1102⟩,⟨(R u107 Z1815 107),(R (R Z5309 u56 56) u127 127),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2525 49),Z5958,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z391,Z3813,(R Z6926 u16 16),Z391⟩,⟨(R (R (R Z1248 u84 84) u87 87) u96 96),(R (R Z4903 u62 62) u127 127),(R (R (R Z1248 u84 84) u87 87) u96 96),(R (R (R Z1248 u84 84) u87 87) u96 96)⟩,⟨Z1988,(R (R (R Z5417 u62 62) u84 84) u127 127),Z1988,Z1988⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z6108 u16 16),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4172 u78 78),Z7225,(R u107 Z554 107)⟩,⟨Z1387,(R Z5035 u127 127),Z1387,Z1387⟩,⟨Z2170,(R Z5628 u56 56),Z2170,Z2170⟩,⟨(R u113 Z2928 113),(R Z6280 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨Z146,Z3363,Z6496,Z146⟩,⟨Z934,(R Z4548 u62 62),Z7502,Z934⟩,⟨Z1585,(R (R Z5185 u62 62) u78 78),Z1585,Z1585⟩,⟨(R u45 Z2333 45),(R Z5763 u96 96),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z299 u78 78),Z3613,(R Z6773 u16 16),(R Z299 u78 78)⟩,⟨Z1125,(R (R Z4758 u78 78) u96 96),Z1125,Z1125⟩,⟨Z1866,(R Z5352 u84 84),Z1866,Z1866⟩,⟨(R u113 Z2557 113),Z5992,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3875,Z6967,(R u1 Z411 1)⟩,⟨Z1293,(R Z4935 u62 62),Z1293,Z1293⟩,⟨Z2043,(R Z5453 u127 127),Z2043,Z2043⟩,⟨Z2779,Z6148,Z2779,Z2779⟩⟩,⟨⟨Z608,(R Z4248 u62 62),(R Z7307 u16 16),Z608⟩,⟨Z1414,(R Z5067 u78 78),Z1414,Z1414⟩,⟨(R u43 Z2217 43),(R (R Z5652 u62 62) u127 127),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u124 Z2985 124),Z6320,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u128 (R u124 Z3090 124) 128),Z6378,(R u65 Z28 65)⟩,⟨(R u30 Z688 30),(R Z4366 u127 127),(R Z7351 u16 16),(R u30 Z688 30)⟩,⟨(R u30 Z1468 30),(R Z5094 u78 78),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2241 107),Z5687,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R Z191 u84 84),Z3452,Z6560,(R Z191 u84 84)⟩,⟨Z998,Z4598,Z7627,Z998⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5243 u56 56),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5795 u127 127),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z351 u87 87),Z3691,Z6814,(R Z351 u87 87)⟩,⟨(R u23 Z1155 23),Z4805,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u109 Z1924 109),(R (R Z5375 u84 84) u96 96),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2651 u56 56),Z6042,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z488,(R Z4043 u62 62),Z7043,Z488⟩,⟨(R u30 Z1325 30),(R Z4987 u56 56),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2079,(R Z5501 u62 62),Z2079,Z2079⟩,⟨(R (R Z2838 u87 87) u127 127),Z6206,(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u128 Z3195 128),Z6424,(R u1 Z45 1)⟩,⟨Z812,Z4472,Z7409,Z812⟩,⟨(R Z1517 u94 94),(R Z5132 u78 78),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2277 107),(R Z5710 u96 96),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u65 Z239 65),Z3500,Z6640,(R u65 Z239 65)⟩,⟨Z1088,Z4676,Z7843,Z1088⟩,⟨Z1772,(R (R Z5275 u62 62) u96 96),Z1772,Z1772⟩,⟨(R u113 Z2510 113),(R Z5855 u62 62),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3764,Z6871,(R Z379 u16 16)⟩,⟨(R u23 Z1202 23),(R (R Z4864 u56 56) u96 96),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z1965,(R Z5398 u84 84),Z1965,Z1965⟩,⟨(R u49 Z2694 49),Z6078,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4126 u78 78) u84 84),(R Z7174 u16 16),(R u43 Z521 43)⟩,⟨(R Z1358 u94 94),(R Z5010 u62 62),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2096,(R Z5606 u62 62),Z2096,Z2096⟩,⟨(R u128 Z2881 128),(R Z6252 u16 16),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3322,Z6466,(R u1 Z100 1)⟩,⟨Z883,(R Z4512 u127 127),Z7448,Z883⟩,⟨Z1573,(R Z5166 u78 78),Z1573,Z1573⟩,⟨(R u109 Z2320 109),(R Z5746 u127 127),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z276,Z3561,Z6716,Z276⟩,⟨(R u30 Z1106 30),(R (R Z4715 u56 56) u62 62),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u107 Z1828 107),(R (R Z5323 u56 56) u84 84),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2529 49),(R Z5968 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z395,Z3823,Z6932,Z395⟩,⟨(R (R Z1253 u84 84) u96 96),(R Z4909 u78 78),(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨Z1992,Z5435,Z1992,Z1992⟩,⟨Z2763,Z6116,Z2763,Z2763⟩⟩,⟨⟨Z565,(R (R Z4182 u62 62) u78 78),Z7238,Z565⟩,⟨Z1395,Z5042,Z1395,Z1395⟩,⟨Z2177,(R Z5634 u56 56),Z2177,Z2177⟩,⟨Z2946,(R Z6288 u16 16),Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z160,Z3376,Z6516,Z160⟩,⟨(R u23 Z954 23),(R Z4558 u96 96),Z7510,(R u23 Z954 23)⟩,⟨(R u23 Z1589 23),(R Z5196 u84 84),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2356 109),(R Z5768 u96 96),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u23 Z308 23),Z3618,Z6780,(R u23 Z308 23)⟩,⟨Z1133,(R Z4768 u84 84),Z1133,Z1133⟩,⟨Z1875,(R Z5357 u84 84),Z1875,Z1875⟩,⟨(R u49 Z2579 49),Z6005,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3883,Z6978,(R u65 Z434 65)⟩,⟨Z1306,(R (R Z4942 u84 84) u96 96),Z1306,Z1306⟩,⟨Z2048,(R Z5463 u127 127),Z2048,Z2048⟩,⟨Z2783,Z6156,Z2783,Z2783⟩⟩,⟨⟨Z615,(R (R Z4276 u84 84) u96 96),(R Z7317 u16 16),Z615⟩,⟨Z1419,(R (R Z5075 u78 78) u84 84),Z1419,Z1419⟩,⟨(R u43 Z2224 43),Z5657,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2989,Z6332,Z2989,Z2989⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38206 ok38206)
