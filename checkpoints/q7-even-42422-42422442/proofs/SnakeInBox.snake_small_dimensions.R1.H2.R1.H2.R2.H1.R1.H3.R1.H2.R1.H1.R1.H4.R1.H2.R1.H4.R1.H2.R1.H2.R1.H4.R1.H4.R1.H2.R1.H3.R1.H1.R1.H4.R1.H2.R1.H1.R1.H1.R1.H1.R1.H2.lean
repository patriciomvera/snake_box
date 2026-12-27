import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s27477 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 57349) (lf 57349)) (node (lf 101716168319113) (lf 927828392173748254) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490512007) (lf 1062950676256882696) (lf 13490512007) (lf 13490512007)) (node (lf 9003074085041038983332) (lf 855785096081817648) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 92919001325701) (lf 107214866939962) (lf 92919001325701) (lf 92919001325701)) (node (lf 12819243175) (lf 11543707692) (lf 12819243175) (lf 12819243175)) (node (lf 114912858300559) (lf 1099005860212703244) (lf 114912858300559) (lf 114912858300559)) (lf 62129722695729)) (node (node (lf 114361021636750) (lf 92368640737296) (lf 114361021636750) (lf 114361021636750)) (node (lf 1387172460931350548) (lf 954868681635692608) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 9003002017000365523092) (lf 134151828045866) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2080960)) (node (node (lf 120958896783508) (lf 9371783742546483036184) (lf 120958896783508) (lf 120958896783508)) (node (lf 69823216705591) (lf 14161526846) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956932425629850) (lf 828759099465662500) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3195205))) (node (node (node (lf 1597587) (lf 10939924496) (lf 1597587) (lf 1597587)) (node (lf 11611234443) (lf 9371765736944066543656) (lf 11611234443) (lf 11611234443)) (node (lf 110514274869385) (lf 11945787404) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500509225) (lf 9002857882564526833714) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11476787339) (lf 109964249989192) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176731369638) (lf 900819989085880374) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 53331750412361) (lf 96766955749396) (lf 53331750412361) (lf 53331750412361)) (lf 8121131093)) (node (node (lf 1237015) (lf 102264245534736) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 116561655005256) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023635) (lf 12617973820) (lf 2023635) (lf 2023635)) (lf 3244301)) (node (node (lf 352291) (lf 10201464856) (lf 352291) (lf 352291)) (node (lf 12819325087) (lf 950373883335802942) (lf 12819325087) (lf 12819325087)) (node (lf 1827023) (lf 8707709969688055742500) (lf 1827023) (lf 1827023)) (lf 3375445))) (node (node (node (lf 1006706695) (lf 918841536971112478) (lf 1006706695) (lf 1006706695)) (node (lf 59927477723179) (lf 954855487496159272) (lf 59927477723179) (lf 59927477723179)) (node (lf 5302231115) (lf 1044925280483049484) (lf 5302231115) (lf 5302231115)) (node (lf 15906726091) (lf 1062963873617641552) (lf 15906726091) (lf 15906726091))) (node (node (lf 87420906365063) (lf 116561319755860) (lf 87420906365063) (lf 87420906365063)) (node (lf 11216124835161333661736) (lf 7379562422871689527354) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 114912858317001) (lf 846777894948012052) (lf 114912858317001) (lf 114912858317001)) (lf 17114783927)) (node (node (lf 10330573011789929414664) (lf 116557896908816) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638710399019) (lf 116562057658446) (lf 34638710399019) (lf 34638710399019)) (node (lf 5973286937) (lf 114361960628286) (lf 5973286937) (lf 5973286937)) (lf 3522847)) (node (node (lf 10847144912192706764834) (lf 7084369466302363254814) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 12953575609) (lf 97865662087176) (lf 12953575609) (lf 12953575609)) (node (lf 1876163) (lf 8560081975002093977638) (lf 1876163) (lf 1876163)) (lf 3514795))) (node (node (node (lf 40133852274697) (lf 107213658914856) (lf 40133852274697) (lf 40133852274697)) (node (lf 130303739125925) (lf 900814491527741484) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323589) (lf 103366441533452) (lf 130306155323589) (lf 130306155323589)) (node (lf 1067481769849749676) (lf 8560172060188781084734) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 44531361898509) (lf 17046986878) (lf 44531361898509) (lf 44531361898509)) (node (lf 133603213598867) (lf 123157785346106) (lf 133603213598867) (lf 133603213598867)) (node (lf 1728707) (lf 134151425392676) (lf 1728707) (lf 1728707)) (lf 1144052310303654074)) (node (node (lf 1269787) (lf 9371702677753190219800) (lf 1269787) (lf 1269787)) (node (lf 35738222026797) (lf 983152) (lf 35738222026797) (lf 35738222026797)) (node (lf 614427) (lf 134156257230956) (lf 614427) (lf 614427)) (lf 3391797)) (node (node (lf 57727112241161) (lf 102265185058846) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111747322053) (lf 8560027915313891016712) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258181) (lf 846777896424407082) (lf 7047258181) (lf 7047258181)) (lf 3506545)))) (node (node (node (node (lf 1138821) (lf 878285499884830736) (lf 1138821) (lf 1138821)) (node (lf 128105521225897) (lf 9371900839435329765406) (lf 128105521225897) (lf 128105521225897)) (node (lf 57729259987013) (lf 8560136001704948105224) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 1098979475960266800) (lf 16040927463) (lf 16040927463))) (node (node (lf 110512261177481) (lf 900825489529700416) (lf 110512261177481) (lf 110512261177481)) (node (lf 16040583345) (lf 7379535399074901999670) (lf 16040583345) (lf 16040583345)) (node (lf 131405532717199) (lf 96766553096206) (lf 131405532717199) (lf 131405532717199)) (lf 13577312605488510795824)) (node (node (lf 12013723795) (lf 94567664025616) (lf 12013723795) (lf 12013723795)) (node (lf 11437512780695877238806) (lf 12885819456) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 729111) (lf 104465416306736) (lf 729111) (lf 729111)) (lf 1835200)) (node (node (lf 10551960982613777399830) (lf 7600959361861928157208) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575611) (lf 950373882396278832) (lf 12953575611) (lf 12953575611)) (node (lf 6241820749) (lf 9002803831672416895012) (lf 6241820749) (lf 6241820749)) (lf 3408201))) (node (node (node (lf 2483134469) (lf 878301993096364056) (lf 2483134469) (lf 2483134469)) (node (lf 12550758539) (lf 102265856147496) (lf 12550758539) (lf 12550758539)) (node (lf 128107132035269) (lf 13153894412) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108474212521) (lf 8560226096787239862322) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 909820593553129611) (lf 927853686511222860) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1071961176328683662) (lf 116560447045686) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 53331750412305) (lf 114359142055956) (lf 53331750412305) (lf 53331750412305)) (lf 134706416615636)) (node (node (lf 10268893331) (lf 7527172381168909221904) (lf 10268893331) (lf 10268893331)) (node (lf 106115288719529) (lf 13422690376) (lf 106115288719529) (lf 106115288719529)) (node (lf 1630359) (lf 15570763880) (lf 1630359) (lf 1630359)) (lf 3457297)) (node (node (lf 1466531) (lf 6862945487022662680606) (lf 1466531) (lf 1466531)) (node (lf 17114325175) (lf 1098994320709419076) (lf 17114325175) (lf 17114325175)) (node (lf 12986944728738600517712) (lf 8707718976887310499876) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359063))) (node (node (node (lf 10134560903) (lf 107212987826206) (lf 10134560903) (lf 10134560903)) (node (lf 59926672416805) (lf 11275206696) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893197963) (lf 792726996127137804) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 1099008063799459948) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892722831) (lf 123158389522528) (lf 13892722831) (lf 13892722831)) (node (lf 11879686289) (lf 9371810782835944980538) (lf 11879686289) (lf 11879686289)) (node (lf 123709085573265) (lf 9003074038853966594068) (lf 123709085573265) (lf 123709085573265)) (lf 1693419988264583272)) (node (node (lf 1261056275853246472) (lf 9664593936) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 94905178124558541550665754) (lf 13825409102) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564368537) (lf 134153170223166) (lf 14564368537) (lf 14564368537)) (lf 3162407)) (node (node (lf 11342766215) (lf 819742001116659742) (lf 11342766215) (lf 11342766215)) (node (lf 12953559217) (lf 107761266884616) (lf 12953559217) (lf 12953559217)) (node (lf 1892547) (lf 7231970444888118886438) (lf 1892547) (lf 1892547)) (lf 3309923))) (node (node (node (lf 79791760605864921497911300) (lf 11544059948) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130304812916909) (lf 918828890037256236) (lf 130304812916909) (lf 130304812916909)) (node (lf 990906280989769924) (lf 129754720993292) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 69826572574799) (lf 9003056047545201262654) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 26939175837705) (lf 684626315713904656) (lf 26939175837705) (lf 26939175837705)) (node (lf 8929061901273685835922) (lf 1144016568390123578) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135043605) (lf 103365233573926) (lf 64327135043605) (lf 64327135043605)) (lf 14093884496544365527102)) (node (node (lf 1269899) (lf 6863008534118911098904) (lf 1269899) (lf 1269899)) (node (lf 12953559227) (lf 116009482878988) (lf 12953559227) (lf 12953559227)) (node (lf 1810635) (lf 6936723459416915230756) (lf 1810635) (lf 1810635)) (lf 3506487)) (node (node (lf 57727649128457) (lf 864777997390446622) (lf 57727649128457) (lf 57727649128457)) (node (lf 117111478853765) (lf 6936723444023752441864) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564517) (lf 8560136020396645777450) (lf 7852564517) (lf 7852564517)) (lf 3408249)))) (node (node (node (node (lf 1138823) (lf 837759150552727568) (lf 1138823) (lf 1138823)) (node (lf 8560118009301034123428) (lf 10604118046) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535120437257) (lf 9529573388) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 9002866888664269963312) (lf 16040911047) (lf 16040911047))) (node (node (lf 7379454313395251101828) (lf 105564055928896) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16040419495) (lf 837769593765707830) (lf 16040419495) (lf 16040419495)) (node (lf 8781650092566125297806) (lf 114358739402766) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16577896691)) (node (node (lf 5704458261) (lf 819734304535265296) (lf 5704458261) (lf 5704458261)) (node (lf 135802102669491) (lf 7600977402648716738632) (lf 135802102669491) (lf 135802102669491)) (node (lf 974871) (lf 129754184122416) (lf 974871) (lf 974871)) (lf 3514795)) (node (node (lf 105014032031887) (lf 109961363914776) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115691372703) (lf 1098994319367241776) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832804045) (lf 846777896021753892) (lf 14832804045) (lf 14832804045)) (lf 3457357))) (node (node (node (lf 10000343173) (lf 918841536568459288) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131685) (lf 105564391079976) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035209) (lf 15972810764) (lf 128107132035209) (lf 128107132035209)) (node (lf 1049465172316979368) (lf 1044938479991849020) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9887797121270128132100) (lf 112163273244748) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 62125695672361) (lf 123157516910646) (lf 62125695672361) (lf 62125695672361)) (node (lf 44535388905489) (lf 6936714443421567451156) (lf 44535388905489) (lf 44535388905489)) (lf 8121147507)) (node (node (lf 10671546515) (lf 109960827043856) (lf 10671546515) (lf 10671546515)) (node (lf 864792845495894168) (lf 113263388508236) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6510288981) (lf 104466221613116) (lf 6510288981) (lf 6510288981)) (lf 3424537)) (node (node (lf 95119098552453) (lf 756691606870229022) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738356260913) (lf 1099008065611399276) (lf 35738356260913) (lf 35738356260913)) (node (lf 1585320401457315920) (lf 8707800041680603316260) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3391835))) (node (node (node (lf 11208351879) (lf 10603749406) (lf 11208351879) (lf 11208351879)) (node (lf 33538124849165) (lf 7527091331768779194412) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928551661581) (lf 1044928579017981964) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722466349) (lf 7674728343549600366652) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10671480967) (lf 10939727984) (lf 10671480967) (lf 10671480967)) (node (lf 106114751766697) (lf 9371846811632964010042) (lf 106114751766697) (lf 106114751766697)) (node (lf 123709085524113) (lf 97867541135396) (lf 123709085524113) (lf 123709085524113)) (lf 1693419988130267224)) (node (node (lf 101715094446217) (lf 6715326495137909162008) (lf 101715094446217) (lf 101715094446217)) (node (lf 7010609527555859234970) (lf 14227996756) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1008925627771322520) (lf 127557308317776) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3457321)) (node (node (lf 12282290311) (lf 7084387480700872769566) (lf 12282290311) (lf 12282290311)) (node (lf 1614019) (lf 130851011411976) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 8781695105466144456742) (lf 1925283) (lf 1925283)) (lf 3244397))) (node (node (node (lf 92918464454791) (lf 900827140072210486) (lf 92918464454791) (lf 92918464454791)) (node (lf 1062946280693907620) (lf 927836089292013612) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1062970472298815684) (lf 936852081955274764) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 17114718439) (lf 8781695128555888640080) (lf 17114718439) (lf 17114718439))) (node (node (lf 10035389090457605750796) (lf 6715326490739862650896) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3422855189) (lf 7527172407557188288576) (lf 3422855189) (lf 3422855189)) (node (lf 102762974708232082422267924) (lf 97867943788586) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 17114816751)) (node (node (lf 12550660251) (lf 819738703118647320) (lf 12550660251) (lf 12550660251)) (node (lf 1564735) (lf 14161362986) (lf 1564735) (lf 1564735)) (node (lf 2056415) (lf 6494019616045590200356) (lf 2056415) (lf 2056415)) (lf 3375425)) (node (node (lf 101716168335525) (lf 7600959365160463040542) (lf 101716168335525) (lf 101716168335525)) (node (lf 7822338331541218279556) (lf 8781397851398063046664) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241477) (lf 8707908131370195288106) (lf 15638241477) (lf 15638241477)) (lf 3506553)))) (node (node (node (node (lf 1204363) (lf 89619862257680) (lf 1204363) (lf 1204363)) (node (lf 8560118009301034107016) (lf 774711502937882664) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 99135754527523827993837576) (lf 11006148620) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 66528037642341) (lf 846777896961278002) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1138699) (lf 13087801408) (lf 1138699) (lf 1138699)) (node (lf 16040583335) (lf 864791191529979958) (lf 16040583335) (lf 16040583335)) (node (lf 44535523156041) (lf 7231970431693979353102) (lf 44535523156041) (lf 44535523156041)) (lf 16846315699)) (node (node (lf 14295441557) (lf 7084387473004291375120) (lf 14295441557) (lf 14295441557)) (node (lf 100617327796375) (lf 927851481917931592) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777863) (lf 103366038880306) (lf 1777863) (lf 1777863)) (lf 3293449)) (node (node (lf 999903581552427150) (lf 8265096191712208519192) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 140200686117023) (lf 127557510299752) (lf 140200686117023) (lf 140200686117023)) (node (lf 778319) (lf 1098979475154960420) (lf 778319) (lf 778319)) (lf 3440975))) (node (node (node (lf 13221666949) (lf 10939990040) (lf 13221666949) (lf 13221666949)) (node (lf 33538124898341) (lf 109962437656616) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262138234951729288) (lf 101166075904012) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315742763) (lf 1062953978012991550) (lf 7315742763) (lf 7315742763))) (node (node (lf 43432789811215) (lf 13825761358) (lf 43432789811215) (lf 43432789811215)) (node (lf 35737416572945) (lf 1144014369366868022) (lf 35737416572945) (lf 35737416572945)) (node (lf 62128917192777) (lf 9002803822876323872788) (lf 62128917192777) (lf 62128917192777)) (lf 8523800631)) (node (node (lf 12282159239) (lf 112159850332176) (lf 12282159239) (lf 12282159239)) (node (lf 864792845495894168) (lf 112158240014412) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6510288969) (lf 129754989428796) (lf 6510288969) (lf 6510288969)) (lf 3359007)) (node (node (lf 8412490009117514285188) (lf 774706004842872862) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 175926223028272) (lf 90169080578056) (lf 175926223028272) (lf 175926223028272)) (node (lf 106994141370981130044981282) (lf 8781713118765142343716) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408225))) (node (node (node (lf 7305658333200028598407) (lf 837761900606865448) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 90673421238059478307602444) (lf 837764096744439852) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114897932) (lf 846773490995822604) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307833233612) (lf 8707908141265799938108) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 7600770206283894702214) (lf 139651063988336) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 864788446778294416) (lf 8265096210403906191418) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1008921229322158224) (lf 114360215797796) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 17114816747)) (node (node (lf 972878684850667668) (lf 86871619387416) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9224218816401005428890) (lf 15033303136) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 761883) (lf 129757942218856) (lf 761883) (lf 761883)) (lf 3309867)) (node (node (lf 22542605918217) (lf 7822257243650597011486) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734412161093) (lf 6493992579054663139336) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 9002803834970951778346) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408241))) (node (node (node (lf 110512261111943) (lf 12215148598) (lf 110512261111943) (lf 110512261111943)) (node (lf 11879669927) (lf 123156845821996) (lf 11879669927) (lf 11879669927)) (node (lf 100949364644900102929465358) (lf 1044939574134423564) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 62129856946225)) (node (node (lf 114910844559497) (lf 86871082516496) (lf 114910844559497) (lf 114910844559497)) (node (lf 7852236837) (lf 7822338327135587500096) (lf 7852236837) (lf 7852236837)) (node (lf 134704470204565) (lf 107763548586026) (lf 134704470204565) (lf 134704470204565)) (lf 17114718399)) (node (node (lf 12617728148) (lf 7379535382582227583000) (lf 12617728148) (lf 12617728148)) (node (lf 35738356211743) (lf 1728696) (lf 35738356211743) (lf 35738356211743)) (node (lf 1728667) (lf 8560054952304818077732) (lf 1728667) (lf 1728667)) (lf 3506497)) (node (node (lf 128104447402121) (lf 7600977379558972555294) (lf 128104447402121) (lf 128104447402121)) (node (lf 1630279) (lf 6936768480020026228744) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 6936777509209513541680) (lf 15906676901) (lf 15906676901)) (lf 3416479))))) (node (node (node (node (node (lf 90119) (lf 3473791) (lf 90119) (lf 90119)) (node (lf 128105521160357) (lf 113260301500446) (lf 128105521160357) (lf 128105521160357)) (node (lf 13893165191) (lf 7010609499510527197192) (lf 13893165191) (lf 13893165191)) (node (lf 7449944167) (lf 936849889374634032) (lf 7449944167) (lf 7449944167))) (node (node (lf 110511187370117) (lf 12483584058) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879637135) (lf 1144008871808794668) (lf 11879637135) (lf 11879637135)) (node (lf 131405666967751) (lf 1071986461069115404) (lf 131405666967751) (lf 131405666967751)) (lf 62129722499121)) (node (node (lf 114361021636744) (lf 7527046280379342618640) (lf 114361021636744) (lf 114361021636744)) (node (lf 1499191) (lf 116561118134336) (lf 1499191) (lf 1499191)) (node (lf 778329) (lf 97868346441776) (lf 778329) (lf 778329)) (lf 17047486656)) (node (node (lf 14765490324) (lf 105563317338136) (lf 14765490324) (lf 14765490324)) (node (lf 69823216705567) (lf 16376291444) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810525) (lf 6936768495413189017636) (lf 1810525) (lf 1810525)) (lf 3227973))) (node (node (node (lf 7158066364012550996100) (lf 13087408144) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772000427) (lf 7084387486198430908456) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035271) (lf 1507340) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751488355205487820872) (lf 8560145031993947045938) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 13624270987) (lf 13423108168) (lf 13624270987) (lf 13624270987)) (node (lf 1071953479747289230) (lf 109963377180726) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 62127843434569) (lf 97866467393556) (lf 62127843434569) (lf 62127843434569)) (lf 134706416615636)) (node (node (lf 2080579607) (lf 7379562399781945344016) (lf 2080579607) (lf 2080579607)) (node (lf 9076626847213796245654) (lf 1008916275210747976) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728663) (lf 12752191550) (lf 1728663) (lf 1728663)) (lf 3293453)) (node (node (lf 1351843) (lf 10201530392) (lf 1351843) (lf 1351843)) (node (lf 17114325179) (lf 1044951124778221630) (lf 17114325179) (lf 17114325179)) (node (lf 2089183) (lf 8781496945983028166692) (lf 2089183) (lf 2089183)) (lf 3391829))) (node (node (node (lf 2617319431) (lf 954870333990141982) (lf 2617319431) (lf 2617319431)) (node (lf 59926403964941) (lf 116559507521576) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893214411) (lf 1062939679260966924) (lf 13893214411) (lf 13893214411)) (node (lf 15906726059) (lf 1062977067757174888) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731956871) (lf 14228414548) (lf 9731956871) (lf 9731956871)) (node (lf 11216124835161333628944) (lf 7600923351756606799930) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 123709085573325) (lf 1098979474081218580) (lf 123709085573325) (lf 123709085573325)) (lf 16577781943)) (node (node (lf 1261056275853262868) (lf 1008885488885170192) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 67624193466427) (lf 123159127523406) (lf 67624193466427) (lf 67624193466427)) (node (lf 8120901657) (lf 127556100358206) (lf 8120901657) (lf 8120901657)) (lf 3178789)) (node (node (lf 10847144904496058220550) (lf 7527091324072197799966) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12953575601) (lf 12349145096) (lf 12953575601) (lf 12953575601)) (node (lf 1876131) (lf 846777896155971622) (lf 1876131) (lf 1876131)) (lf 3539297))) (node (node (node (lf 40134926016521) (lf 107213658980392) (lf 40134926016521) (lf 40134926016521)) (node (lf 130304812884139) (lf 109962706092076) (lf 130304812884139) (lf 130304812884139)) (node (lf 130306960662733) (lf 104465953177612) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307430383788) (lf 8707746012778725933118) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 26939175854089) (lf 17047249022) (lf 26939175854089) (lf 26939175854089)) (node (lf 837769598262853778) (lf 9371954898024021098554) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1990867) (lf 93469628776486) (lf 1990867) (lf 1990867)) (lf 2089087)) (node (node (lf 3959676955) (lf 7527046284777389129752) (lf 3959676955) (lf 3959676955)) (node (lf 4094124077) (lf 17046683760) (lf 4094124077) (lf 4094124077)) (node (lf 1007643) (lf 6272640672762163413028) (lf 1007643) (lf 1007643)) (lf 3359031)) (node (node (lf 26940786647049) (lf 9371783745845017919518) (lf 26940786647049) (lf 26940786647049)) (node (lf 125907840344261) (lf 8781388844198808289288) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258149) (lf 1062950678538584106) (lf 7047258149) (lf 7047258149)) (lf 3539313)))) (node (node (node (node (lf 1204357) (lf 734173610343907344) (lf 1204357) (lf 1204357)) (node (lf 128104984289417) (lf 123155906297886) (lf 128104984289417) (lf 128104984289417)) (node (lf 40136939708425) (lf 8560145008904202862600) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 7010609521500759752752) (lf 16577798375) (lf 16577798375))) (node (node (lf 110512261243017) (lf 900827140743299136) (lf 110512261243017) (lf 110512261243017)) (node (lf 16040468623) (lf 7527109351664846848054) (lf 16040468623) (lf 16040468623)) (node (lf 131405532684431) (lf 12349194254) (lf 131405532684431) (lf 131405532684431)) (lf 13577312605488242360368)) (node (node (lf 1220629) (lf 6863008529720864587792) (lf 1220629) (lf 1220629)) (node (lf 105015777091763) (lf 1144019866925006912) (lf 105015777091763) (lf 105015777091763)) (node (lf 778263) (lf 107763951239216) (lf 778263) (lf 778263)) (lf 3252619)) (node (node (lf 10551960982613777399822) (lf 7822320290746845429784) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115691405471) (lf 1044951123838697520) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101305045) (lf 828760198977306660) (lf 15101305045) (lf 15101305045)) (lf 3424585))) (node (node (node (lf 4630618117) (lf 837759151089598488) (lf 4630618117) (lf 4630618117)) (node (lf 15771984011) (lf 9371783751342576058408) (lf 15771984011) (lf 15771984011)) (node (lf 114912455598217) (lf 13959299084) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108541542600) (lf 9003056040948131495986) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 42334217707533) (lf 954875284275494988) (lf 42334217707533) (lf 42334217707533)) (node (lf 1450033) (lf 9371900852629469298742) (lf 1450033) (lf 1450033)) (node (lf 62127843434513) (lf 134150351650836) (lf 62127843434513) (lf 62127843434513)) (lf 134706416615636)) (node (node (lf 10671562903) (lf 7600959357463881646096) (lf 10671562903) (lf 10671562903)) (node (lf 106115288719513) (lf 13422755912) (lf 106115288719513) (lf 106115288719513)) (node (lf 2023575) (lf 15839199340) (lf 2023575) (lf 2023575)) (lf 3522833)) (node (node (lf 1351717) (lf 7084306415907579953182) (lf 1351717) (lf 1351717)) (node (lf 140200551833759) (lf 1062977069569114216) (lf 140200551833759) (lf 140200551833759)) (node (lf 12986944728738600517712) (lf 8560172045895129923620) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408215))) (node (node (node (lf 11208302727) (lf 107212987891742) (lf 11208302727) (lf 11208302727)) (node (lf 33538393350157) (lf 1144006672785473576) (lf 33538393350157) (lf 33538393350157)) (node (lf 8634004080183119200394) (lf 101166478606348) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772246187) (lf 8560145037491505184828) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671480971) (lf 15033720928) (lf 10671480971) (lf 10671480971)) (node (lf 12953460905) (lf 900822187572265018) (lf 12953460905) (lf 12953460905)) (node (lf 123709085556937) (lf 91270471270436) (lf 123709085556937) (lf 123709085556937)) (lf 1693419988264583256)) (node (node (lf 84122774184073) (lf 1143993478645940240) (lf 84122774184073) (lf 84122774184073)) (node (lf 103916399648939) (lf 139651802185806) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101272265) (lf 114362363281476) (lf 15101272265) (lf 15101272265)) (lf 3211559)) (node (node (lf 15503532199) (lf 819742001653530654) (lf 15503532199) (lf 15503532199)) (node (lf 12953526449) (lf 114358336749576) (lf 12953526449) (lf 12953526449)) (node (lf 1892515) (lf 8560136018197622521894) (lf 1892515) (lf 1892515)) (lf 3211625))) (node (node (node (lf 79791760605869320014209030) (lf 13087637548) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 130304812884133) (lf 112161729380396) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062963875027697860) (lf 134152767569932) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13503584177088541573222) (lf 8560226106682844512324) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 44531361882121) (lf 83572547584016) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094058533) (lf 12483231802) (lf 4094058533) (lf 4094058533)) (node (lf 102762974726248130400632900) (lf 114360350015526) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 14093884494345342271550)) (node (node (lf 1532059) (lf 7379517368183718068248) (lf 1532059) (lf 1532059)) (node (lf 12685107373) (lf 14161477644) (lf 12685107373) (lf 12685107373)) (node (lf 2056413) (lf 7010510435711887654948) (lf 2056413) (lf 2056413)) (lf 3359035)) (node (node (lf 10920940892388331929608) (lf 105563719991326) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 125908377247941) (lf 7010510420318724866056) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 8707709972986590625834) (lf 6778560549) (lf 6778560549)) (lf 3424633)))) (node (node (node (node (lf 1204359) (lf 878304191582781456) (lf 1204359) (lf 1204359)) (node (lf 8560081976655523119240) (lf 10604183582) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729259970569) (lf 846754799297871884) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 9002893910262034235440) (lf 16577781927) (lf 16577781927))) (node (node (lf 7379454317793297612932) (lf 107215269527616) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12819193999) (lf 837769594302578742) (lf 12819193999) (lf 12819193999)) (node (lf 8781650092566125265038) (lf 127552879132686) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16846332147)) (node (node (lf 10268876947) (lf 819734305072136208) (lf 10268876947) (lf 10268876947)) (node (lf 105015777091735) (lf 8265060189303468556360) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038938879508502) (lf 130853695766576) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3547567)) (node (node (lf 999886538786652302) (lf 112160387203096) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140200686117047) (lf 1098994319501459506) (lf 140200686117047) (lf 140200686117047)) (node (lf 1810645) (lf 1044936279626416164) (lf 1810645) (lf 1810645)) (lf 3539277))) (node (node (node (lf 11074084997) (lf 1008913529116033048) (lf 11074084997) (lf 11074084997)) (node (lf 33538393350187) (lf 9371810772940340330536) (lf 33538393350187) (lf 33538393350187)) (node (lf 8560262142083443769540) (lf 16375513100) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108541313192) (lf 1062952878501363772) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 9887797121270329483268) (lf 13691543628) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 35737416605713) (lf 9371954895824997842998) (lf 35737416605713) (lf 35737416605713)) (node (lf 62128917192781) (lf 9002749779680795328532) (lf 62128917192781) (lf 62128917192781)) (lf 8523817079)) (node (node (lf 12282159251) (lf 7600977371862391160848) (lf 12282159251) (lf 12282159251)) (node (lf 105565532897448) (lf 116561923440716) (lf 105565532897448) (lf 105565532897448)) (node (lf 5973385289) (lf 107764756545596) (lf 5973385289) (lf 5973385289)) (lf 3473689)) (node (node (lf 125905692598437) (lf 92369580261406) (lf 125905692598437) (lf 125905692598437)) (node (lf 1441187619047702576) (lf 9126903816) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101305041) (lf 8707908128071660404772) (lf 15101305041) (lf 15101305041)) (lf 3490139))) (node (node (node (lf 13355835527) (lf 13087522846) (lf 13355835527) (lf 13355835527)) (node (lf 59927477723173) (lf 819749697698054188) (lf 59927477723173) (lf 59927477723173)) (node (lf 100344827939109294114947140) (lf 1062942977795899404) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429720636300764741676) (lf 8560172059089269456956) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 113810124955783) (lf 13087211632) (lf 113810124955783) (lf 113810124955783)) (node (lf 97318390276241) (lf 112162668904506) (lf 97318390276241) (lf 97318390276241)) (node (lf 1008921229322191048) (lf 12349374500) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 2056315)) (node (node (lf 119309428007061) (lf 7084261376612771282968) (lf 119309428007061) (lf 119309428007061)) (node (lf 9224227824150620029098) (lf 1144030862041284692) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778333) (lf 129756331606096) (lf 778333) (lf 778333)) (lf 3162411)) (node (node (lf 8486322021408760414342) (lf 7379535385880762466334) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630403) (lf 134149546344456) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 828759099868315690) (lf 1990851) (lf 1990851)) (lf 3309933))) (node (node (node (lf 110510650499207) (lf 100066497790006) (lf 110510650499207) (lf 110510650499207)) (node (lf 1062952877965025450) (lf 113261241024556) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 1695823) (lf 1044938474622779404) (lf 1695823) (lf 1695823)) (node (lf 17114718415) (lf 9003074085033454960744) (lf 17114718415) (lf 17114718415))) (node (node (lf 10035389090457605750792) (lf 6862900443329807499280) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 7852154917) (lf 7822320312737077985344) (lf 7852154917) (lf 7852154917)) (node (lf 119311307415701) (lf 12349423658) (lf 119311307415701) (lf 119311307415701)) (lf 17114816703)) (node (node (lf 12550627475) (lf 100065759117336) (lf 12550627475) (lf 12550627475)) (node (lf 35738356244535) (lf 14966669354) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826971) (lf 828755800930730020) (lf 1826971) (lf 1826971)) (lf 3408193)) (node (node (lf 92919941079177) (lf 900806794409476126) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412634141899923931268) (lf 6936741458422261956616) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 9003056036550084984874) (lf 15638241445) (lf 15638241445)) (lf 3539321)))) (node (node (node (node (lf 1335435) (lf 107212048302096) (lf 1335435) (lf 1335435)) (node (lf 10994520700901422022666) (lf 94569274638376) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 99135754527527676485877768) (lf 11140382732) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642313) (lf 1071957878330212402) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1006739467) (lf 918844288233209928) (lf 1006739467) (lf 1006739467)) (node (lf 16040386703) (lf 105565330604086) (lf 16040386703) (lf 16040386703)) (node (lf 53331750412365) (lf 8560136005003482988558) (lf 53331750412365) (lf 53331750412365)) (lf 9224480056519836713138)) (node (node (lf 117108257235077) (lf 7379535378184181071888) (lf 117108257235077) (lf 117108257235077)) (node (lf 135801968418983) (lf 113263120072776) (lf 135801968418983) (lf 135801968418983)) (node (lf 2023641) (lf 104465550524466) (lf 2023641) (lf 2023641)) (lf 3326217)) (node (node (lf 8191210140077751713934) (lf 116558433779736) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819325111) (lf 134154580066420) (lf 12819325111) (lf 12819325111)) (node (lf 1040479) (lf 7010609514903689986084) (lf 1040479) (lf 1040479)) (lf 3457359))) (node (node (node (lf 13221798021) (lf 13087473688) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 918826690477129768) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262142083443769480) (lf 846766893925957644) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449960491) (lf 1098982775032021054) (lf 7449960491) (lf 7449960491))) (node (node (lf 81605370651179753903570950) (lf 13826023502) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 62126769446953) (lf 12214796342) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750363153) (lf 828760197903564820) (lf 53331750363153) (lf 53331750363153)) (lf 17114783987)) (node (node (lf 6715326495144419672198) (lf 927820695592353808) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105565532782744) (lf 13691125836) (lf 105565532782744) (lf 105565532782744)) (node (lf 8120967257) (lf 130854501072956) (lf 8120967257) (lf 8120967257)) (lf 3440927)) (node (node (lf 1026913085091496068) (lf 94568603549726) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 175926223011888) (lf 91268592222216) (lf 175926223011888) (lf 175926223011888)) (node (lf 1892581) (lf 9003074047650059616292) (lf 1892581) (lf 1892581)) (lf 3440993))) (node (node (node (lf 1122313) (lf 900827139132686376) (lf 1122313) (lf 1122313)) (node (lf 97318390292645) (lf 102266124582956) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082885) (lf 1062946276330831884) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307833233580) (lf 9003056046445689634876) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1187857) (lf 1335416) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 954865383100809274) (lf 1466419) (lf 1466419)) (node (lf 1008921229187940496) (lf 127554355527716) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 17114816699)) (node (node (lf 7969822186296669536392) (lf 9371657641756916432920) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9224227823600260169882) (lf 15033368672) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 680011) (lf 130857453863016) (lf 680011) (lf 680011)) (lf 3391789)) (node (node (lf 57727112241189) (lf 8264979101420431556638) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681079912863791333380) (lf 828752500516749320) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 828760199379959850) (lf 1876069) (lf 1876069)) (lf 3441009))) (node (node (node (lf 84122371432581) (lf 13087719478) (lf 84122371432581) (lf 84122371432581)) (node (lf 12819243179) (lf 94566053969964) (lf 12819243179) (lf 12819243179)) (node (lf 100949364644900102929432590) (lf 1062953972912341004) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 62129856913489)) (node (node (lf 96766755192968) (lf 9371657637358869921808) (lf 96766755192968) (lf 96766755192968)) (node (lf 7852236821) (lf 918839884616663104) (lf 7852236821) (lf 7852236821)) (node (lf 9003002018649834406084) (lf 114360618450986) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9408965512754617893054)) (node (node (lf 14765211796) (lf 8264979098121896673304) (lf 14765211796) (lf 14765211796)) (node (lf 69823350956087) (lf 1507423) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056395) (lf 8707628904894762926116) (lf 2056395) (lf 2056395)) (lf 3522881)) (node (node (lf 101716705222821) (lf 7822338308443889827870) (lf 101716705222821) (lf 101716705222821)) (node (lf 5302198343) (lf 8560081958509419560968) (lf 5302198343) (lf 5302198343)) (node (lf 16443547845) (lf 7010564485504485965872) (lf 16443547845) (lf 16443547845)) (lf 3359103))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447385737) (lf 954849989938020382) (lf 128104447385737) (lf 128104447385737)) (node (lf 8486430125394151096454) (lf 7231970428395444469768) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274535) (lf 1044936280431722544) (lf 7047274535) (lf 7047274535))) (node (node (lf 92919001391241) (lf 12482797626) (lf 92919001391241) (lf 92919001391241)) (node (lf 16040468647) (lf 139649520484396) (lf 16040468647) (lf 16040468647)) (node (lf 114912858267791) (lf 1099008059235991564) (lf 114912858267791) (lf 114912858267791)) (lf 62129454063665)) (node (node (lf 10403094675) (lf 7822194185559232315408) (lf 10403094675) (lf 10403094675)) (node (lf 34638307680295) (lf 1008911877164236864) (lf 34638307680295) (lf 34638307680295)) (node (lf 729159) (lf 12349472816) (lf 729159) (lf 729159)) (lf 17047486656)) (node (node (lf 1302559) (lf 9371810764144247308312) (lf 1302559) (lf 1302559)) (node (lf 69823216672799) (lf 116010826104868) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321749) (lf 8560081973902582349860) (lf 6510321749) (lf 6510321749)) (lf 3293509))) (node (node (node (lf 872488965) (lf 1144021517400522768) (lf 872488965) (lf 872488965)) (node (lf 102815948431499) (lf 7379535391378320605224) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912455614601) (lf 12616957964) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807456308923179341512744) (lf 8707718984583891894322) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11476885643) (lf 13423370312) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176731369614) (lf 112162400469046) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 44535523123217) (lf 12349243412) (lf 44535523123217) (lf 44535523123217)) (lf 16443654372)) (node (node (lf 3691192343) (lf 864770300809052176) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651826838) (lf 123158724870216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826967) (lf 13154844740) (lf 1826967) (lf 1826967)) (lf 3162383)) (node (node (lf 1368227) (lf 1143997876692516888) (lf 1368227) (lf 1368227)) (node (lf 140200551866527) (lf 1062965523287736382) (lf 140200551866527) (lf 140200551866527)) (node (lf 1826975) (lf 9002857874867945439268) (lf 1826975) (lf 1826975)) (lf 3473749))) (node (node (node (lf 2617368583) (lf 1008913529518686238) (lf 2617368583) (lf 2617368583)) (node (lf 33538393350181) (lf 123156577386536) (lf 33538393350181) (lf 33538393350181)) (node (lf 15772262603) (lf 1071946878649925644) (lf 15772262603) (lf 15772262603)) (node (lf 16846282987) (lf 1099005864776204392) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671497359) (lf 14228676692) (lf 10671497359) (lf 10671497359)) (node (lf 11879686313) (lf 864793390553235514) (lf 11879686313) (lf 11879686313)) (node (lf 114912858316945) (lf 9002857866071852417044) (lf 114912858316945) (lf 114912858316945)) (lf 1144050111280365750)) (node (node (lf 10330573011789929414664) (lf 123154966773776) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 33539064487979) (lf 113257751642190) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101272277) (lf 129755123646526) (lf 15101272277) (lf 15101272277)) (lf 3195173)) (node (node (lf 88859811120682653817520134) (lf 7822239229252087496734) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115557171377) (lf 103363220307976) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925351) (lf 1044936279760633894) (lf 1925351) (lf 1925351)) (lf 3162467))) (node (node (node (lf 40134926082057) (lf 13087604776) (lf 40134926082057) (lf 40134926082057)) (node (lf 103915728511141) (lf 7600977387255553949740) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306960629957) (lf 114361557975052) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 8560226103384309628990) (lf 1957999) (lf 1957999))) (node (node (lf 44531361898505) (lf 7379382255796850196496) (lf 44531361898505) (lf 44531361898505)) (node (lf 1089971177395601554) (lf 102262635364410) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1728659) (lf 96768163708966) (lf 1728659) (lf 1728659)) (lf 14093884496544902529118)) (node (node (lf 1302683) (lf 94568200896536) (lf 1302683) (lf 1302683)) (node (lf 4362575917) (lf 17046683768) (lf 4362575917) (lf 4362575917)) (node (lf 104576584825608356753915930) (lf 6494001601647080685604) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3408183)) (node (node (lf 57727649128485) (lf 7379562407478526738462) (lf 57727649128485) (lf 57727649128485)) (node (lf 112713432342661) (lf 6272640657369000624136) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693637) (lf 1098979475557613610) (lf 7315693637) (lf 7315693637)) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 878288798419763216) (lf 1335429) (lf 1335429)) (node (lf 128105521160329) (lf 9371954882630858309662) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259986953) (lf 8560226073697495678984) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 8707709976285125509168) (lf 15638257863) (lf 15638257863))) (node (node (lf 6198790635083801870468) (lf 918839888039215168) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12819194023) (lf 7822257256844736544822) (lf 12819194023) (lf 12819194023)) (node (lf 8781650092566125297862) (lf 103363622961166) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 13577312604388730732592)) (node (node (lf 1677893651) (lf 7379517363785671557136) (lf 1677893651) (lf 1677893651)) (node (lf 101717107957927) (lf 12885884992) (lf 101717107957927) (lf 101717107957927)) (node (lf 974919) (lf 114361021104176) (lf 974919) (lf 974919)) (lf 3293443)) (node (node (lf 10551960982613777367054) (lf 900803495874592792) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140200686117051) (lf 1062965522348212272) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101305037) (lf 6936777502612443775012) (lf 15101305037) (lf 15101305037)) (lf 3457353))) (node (node (node (lf 4630683653) (lf 878304192119652376) (lf 4630683653) (lf 4630683653)) (node (lf 8633913990596238000266) (lf 7379562412976084877352) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128106595131529) (lf 15570108428) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108541542568) (lf 855787295641944124) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 9887652990688889487364) (lf 1008918479804039244) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35737416605737) (lf 1008906379606097974) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750395977) (lf 6567779561946705330196) (lf 53331750395977) (lf 53331750395977)) (lf 16443539668)) (node (node (lf 10268893319) (lf 8265042144118633463824) (lf 10268893319) (lf 10268893319)) (node (lf 101717107875993) (lf 139651399532616) (lf 101717107875993) (lf 101717107875993)) (node (lf 9076798002143725928598) (lf 15973417070) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3375385)) (node (node (lf 3020234789) (lf 7379454321087469649950) (lf 3020234789) (lf 3020234789)) (node (lf 17114325151) (lf 1071984268823871592) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348696) (lf 8781532974780047196196) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3424599))) (node (node (node (lf 13355786375) (lf 10603487262) (lf 13355786375) (lf 13355786375)) (node (lf 59927477755949) (lf 11275272232) (lf 59927477755949) (lf 59927477755949)) (node (lf 1679437) (lf 846770192460890124) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 8707718990081450033212) (lf 1941613) (lf 1941613))) (node (node (lf 113810124955787) (lf 15033983072) (lf 113810124955787) (lf 113810124955787)) (node (lf 11879653521) (lf 900822188109135930) (lf 11879653521) (lf 11879653521)) (node (lf 114912724066449) (lf 93469494558756) (lf 114912724066449) (lf 114912724066449)) (lf 13872496543863466164312)) (node (node (lf 101715094462613) (lf 9664659472) (lf 101715094462613) (lf 101715094462613)) (node (lf 138001394393267) (lf 1008922872280514644) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101272217) (lf 127556503011396) (lf 15101272217) (lf 15101272217)) (lf 3227943)) (node (node (lf 100616656707719) (lf 100066161770526) (lf 100616656707719) (lf 100616656707719)) (node (lf 869299194305118384) (lf 127552476479496) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990891) (lf 8560145025396877279270) (lf 1990891) (lf 1990891)) (lf 3309929))) (node (node (node (lf 79791760605869320014209028) (lf 837769597188259894) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 846773498580123812) (lf 9371864818334892130348) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1062970472298815690) (lf 855787287454646284) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 13503584176538450182222) (lf 8781695121958818873412) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 44533509398541) (lf 6198817656675055681552) (lf 44533509398541) (lf 44533509398541)) (node (lf 4094058517) (lf 1144016568390189114) (lf 4094058517) (lf 4094058517)) (node (lf 102762089264516544363790356) (lf 127554489745446) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 115457101795695841518534718)) (node (node (lf 10671579283) (lf 7527091320773662916632) (lf 10671579283) (lf 10671579283)) (node (lf 12953559213) (lf 116011093688332) (lf 12953559213) (lf 12953559213)) (node (lf 1810587) (lf 8560036937906308562980) (lf 1810587) (lf 1810587)) (lf 3391803)) (node (node (lf 10920940892388331913224) (lf 9371810767442782191646) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 117111747289221) (lf 8560036922513145774088) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709733) (lf 8781496949281563050026) (lf 15906709733) (lf 15906709733)) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 900827137522073616) (lf 1335431) (lf 1335431)) (node (lf 8560118005452542083208) (lf 1144001175227400222) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729796874249) (lf 9932275724) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 9003056039848619868208) (lf 15503777959) (lf 15503777959))) (node (node (lf 7379454317793767399558) (lf 105564055994432) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16040419471) (lf 102266795671606) (lf 16040419471) (lf 16040419471)) (node (lf 8781650092016033906830) (lf 134149948997646) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16443662515)) (node (node (lf 14295408787) (lf 100065222246416) (lf 14295408787) (lf 14295408787)) (node (lf 101717107859607) (lf 918844282663174216) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777875) (lf 134152230699056) (lf 1777875) (lf 1777875)) (lf 3178761)) (node (node (lf 999903581552459926) (lf 927825093638864920) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575583) (lf 104465953349694) (lf 12953575583) (lf 12953575583)) (node (lf 1810637) (lf 1062950678135930916) (lf 1810637) (lf 1810637)) (lf 3359055))) (node (node (node (lf 13221568645) (lf 107212585173016) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131661) (lf 7527172394363048755240) (lf 26941055131661) (lf 26941055131661)) (node (lf 7969930299079227113608) (lf 765702099425329164) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108407095464) (lf 1071960077756121148) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 1171471) (lf 13691805772) (lf 1171471) (lf 1171471)) (node (lf 62126769446957) (lf 100063612108854) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750395921) (lf 828755799856988180) (lf 53331750395921) (lf 53331750395921)) (lf 8121147495)) (node (node (lf 10671546503) (lf 8265060158517142978576) (lf 10671546503) (lf 10671546503)) (node (lf 105565532897432) (lf 1008918474234003532) (lf 105565532897432) (lf 105565532897432)) (node (lf 8120901717) (lf 114361826410556) (lf 8120901717) (lf 8120901717)) (lf 3490073)) (node (node (lf 774711505958748292) (lf 9371702681051725103134) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 175926223028284) (lf 846751500762972168) (lf 175926223028284) (lf 175926223028284)) (node (lf 15101272273) (lf 8781695104366632828964) (lf 15101272273) (lf 15101272273)) (lf 3318163))) (node (node (node (lf 11208417415) (lf 1144021518340046878) (lf 11208417415) (lf 11208417415)) (node (lf 59926403915789) (lf 100067101294636) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827885064449117683724) (lf 1071950177184858124) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307900154029) (lf 8560226102284798001212) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13892706439) (lf 1335408) (lf 13892706439) (lf 13892706439)) (node (lf 106114751766673) (lf 927843785873408058) (lf 106114751766673) (lf 106114751766673)) (node (lf 941365585509941392) (lf 103365099356196) (lf 941365585509941392) (lf 941365585509941392)) (lf 8523833403)) (node (node (lf 828746454143238280) (lf 7379409281792660979736) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9224227824150620029082) (lf 14228062292) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 761931) (lf 130855843250256) (lf 761931) (lf 761931)) (lf 3195179)) (node (node (lf 1384489) (lf 7527109338470707314718) (lf 1384489) (lf 1384489)) (node (lf 1663171) (lf 6125057697579801018376) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 6936768498711723900970) (lf 1990819) (lf 1990819)) (lf 3211631))) (node (node (node (lf 92919001325703) (lf 107214598438966) (lf 92919001325703) (lf 92919001325703)) (node (lf 1062952877763674276) (lf 954857686519414828) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100949364644900102929465414) (lf 1062952873400696844) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1144045712696983758)) (node (node (lf 114908697059465) (lf 7379409277394614468624) (lf 114908697059465) (lf 114908697059465)) (node (lf 7852154901) (lf 900825486107148352) (lf 7852154901) (lf 7852154901)) (node (lf 134704738771093) (lf 103365502009386) (lf 134704738771093) (lf 134704738771093)) (lf 17114783983)) (node (node (lf 12550627467) (lf 9371765728147973521432) (lf 12550627467) (lf 12550627467)) (node (lf 35738356244511) (lf 14161412144) (lf 35738356244511) (lf 35738356244511)) (node (lf 1728715) (lf 6936741473815424745508) (lf 1728715) (lf 1728715)) (lf 3440961)) (node (node (lf 128104447402149) (lf 900806794946347038) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412670170696942895236) (lf 8560054936911655288840) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 9003074050948594499626) (lf 16443613413) (lf 16443613413)) (lf 3187075)))) (node (node (node (node (lf 1597579) (lf 89619862323216) (lf 1597579) (lf 1597579)) (node (lf 10994736873683535806474) (lf 7084369471799921393704) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 99135754527527676485861384) (lf 11408850956) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642281) (lf 1098979476094484530) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 2885787659) (lf 927851487487967304) (lf 2885787659) (lf 2885787659)) (node (lf 16040583311) (lf 9371810780636921724982) (lf 16040583311) (lf 16040583311)) (node (lf 62127843434573) (lf 90169885884436) (lf 62127843434573) (lf 62127843434573)) (lf 2007157)) (node (node (lf 14295408773) (lf 7822257235954015617040) (lf 14295408773) (lf 14295408773)) (node (lf 7010591510958326464662) (lf 8265096218100487585864) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777815) (lf 127555295051826) (lf 1777815) (lf 1777815)) (lf 3178765)) (node (node (lf 303139) (lf 9371900836136794882072) (lf 303139) (lf 303139)) (node (lf 105015911309471) (lf 950373883201585212) (lf 105015911309471) (lf 105015911309471)) (node (lf 778271) (lf 7674692301558441803812) (lf 778271) (lf 778271)) (lf 3490127))) (node (node (node (lf 882795696851320965) (lf 878296495940796446) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 59926403964965) (lf 112161460944936) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262142083443753096) (lf 855774093314916364) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040960235) (lf 1044942878038360132) (lf 16040960235) (lf 16040960235))) (node (node (lf 87420906365067) (lf 1008922877850550356) (lf 87420906365067) (lf 87420906365067)) (node (lf 62125695639569) (lf 1144014369366933558) (lf 62125695639569) (lf 62125695639569)) (node (lf 62127843385361) (lf 6936777493816350752788) (lf 62127843385361) (lf 62127843385361)) (lf 16577880247)) (node (node (lf 1253401) (lf 113259361976336) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 13691191372) (lf 1531963) (lf 1531963)) (node (lf 6510288921) (lf 134153036005436) (lf 6510288921) (lf 6510288921)) (lf 3473695)) (node (node (lf 1026915284114751620) (lf 9371720695450234617886) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 106115691421881) (lf 93467615510536) (lf 106115691421881) (lf 106115691421881)) (node (lf 1925349) (lf 8560054953404329705510) (lf 1925349) (lf 1925349)) (lf 3473761))) (node (node (node (lf 13745036271623) (lf 918841537642201128) (lf 13745036271623) (lf 13745036271623)) (node (lf 103915728511147) (lf 105564659515436) (lf 103915728511147) (lf 103915728511147)) (node (lf 130306155323595) (lf 1098975073886666764) (lf 130306155323595) (lf 130306155323595)) (node (lf 1067481769849749676) (lf 8781713131959281877052) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9346855575561) (lf 1597560) (lf 9346855575561) (lf 9346855575561)) (node (lf 3959873587) (lf 116560715481146) (lf 3959873587) (lf 3959873587)) (node (lf 696403) (lf 129753378816036) (lf 696403) (lf 696403)) (lf 16846315707)) (node (node (lf 972878684850667656) (lf 6862945483724127797272) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1548349) (lf 1144037459111116896) (lf 1548349) (lf 1548349)) (node (lf 1007699) (lf 134155988795496) (lf 1007699) (lf 1007699)) (lf 3211569)) (node (node (lf 26940786663433) (lf 837756399626174494) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681115941660810297348) (lf 6936714436824497684488) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 6936777505910978658346) (lf 7315726437) (lf 7315726437)) (lf 3457393))) (node (node (node (lf 92918464454789) (lf 900827140340645946) (lf 92918464454789) (lf 92918464454789)) (node (lf 11879669903) (lf 11543642156) (lf 11879669903) (lf 11879669903)) (node (lf 100949364644899552838074382) (lf 1062963868517138444) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 62129856913457)) (node (node (lf 114358941237384) (lf 7084306408210998558736) (lf 114358941237384) (lf 114358941237384)) (node (lf 7852040213) (lf 112163071557696) (lf 7852040213) (lf 7852040213)) (node (lf 8117540287063797563540) (lf 127554758180906) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 17114603713)) (node (node (lf 120958896783508) (lf 837753101628162072) (lf 120958896783508) (lf 120958896783508)) (node (lf 69823350956063) (lf 14966816828) (lf 69823350956063) (lf 69823350956063)) (node (lf 1663131) (lf 8781415881189735350308) (lf 1663131) (lf 1663131)) (lf 3547567)) (node (node (lf 97318121808009) (lf 918821192918990878) (lf 97318121808009) (lf 97318121808009)) (node (lf 13893181639) (lf 9002803816279254106120) (lf 13893181639) (lf 13893181639)) (node (lf 16443547813) (lf 8560090987698906873904) (lf 16443547813) (lf 16443547813)) (lf 3383707))))) (node (node (node (node (node (lf 1106053) (lf 3539327) (lf 1106053) (lf 1106053)) (node (lf 101716705222793) (lf 116558836432926) (lf 101716705222793) (lf 101716705222793)) (node (lf 1646665) (lf 7674692286165279014920) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 1062950678941237296) (lf 7449927719) (lf 7449927719))) (node (node (lf 110511187435657) (lf 13087752250) (lf 110511187435657) (lf 110511187435657)) (node (lf 12819243151) (lf 7084387493895012302902) (lf 12819243151) (lf 12819243151)) (node (lf 131405666967695) (lf 90169483231246) (lf 131405666967695) (lf 131405666967695)) (lf 13577312605488510992464)) (node (node (lf 12013707411) (lf 774698308798349328) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578646) (lf 123158187999296) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 974937) (lf 103365904662576) (lf 974937) (lf 974937)) (lf 17047486656)) (node (node (lf 10551960965571011592206) (lf 7527172385566955733016) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115691405495) (lf 950362886474530852) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510321741) (lf 8707655926492527198244) (lf 6510321741) (lf 6510321741)) (lf 3342661))) (node (node (node (lf 4630585349) (lf 878288798956634136) (lf 4630585349) (lf 4630585349)) (node (lf 129205167038635) (lf 837761897184313384) (lf 129205167038635) (lf 129205167038635)) (node (lf 119311039013061) (lf 12751192076) (lf 119311039013061) (lf 119311039013061)) (node (lf 128108608430249) (lf 9002866889763781591090) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13624500363) (lf 1144024269602144328) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176731336846) (lf 113261912113206) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 62128917192783) (lf 103364025614356) (lf 62128917192783) (lf 62128917192783)) (lf 16443654356)) (node (node (lf 3691241495) (lf 105562780467216) (lf 3691241495) (lf 3691241495)) (node (lf 9076653868811560468630) (lf 109959216758856) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023623) (lf 13960151120) (lf 2023623) (lf 2023623)) (lf 3375377)) (node (node (lf 1400995) (lf 139648178307096) (lf 1400995) (lf 1400995)) (node (lf 12819292319) (lf 1071972722542493758) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 8560145024297365651492) (lf 1843297) (lf 1843297)) (lf 3539285))) (node (node (node (lf 9597689991) (lf 89620801781790) (lf 9597689991) (lf 9597689991)) (node (lf 26941055082509) (lf 92367030714408) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980235) (lf 846767993437601804) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 1071986466035187820) (lf 16040943819) (lf 16040943819))) (node (node (lf 113810124972175) (lf 123158389456992) (lf 113810124972175) (lf 113810124972175)) (node (lf 12953460909) (lf 105565599039546) (lf 12953460909) (lf 12953460909)) (node (lf 123709085573321) (lf 9003056024455457079316) (lf 123709085573321) (lf 123709085573321)) (lf 13872496543863466164312)) (node (node (lf 1261056275853262856) (lf 79172891181072) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 34638576115755) (lf 13825343566) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564368585) (lf 130854635290686) (lf 14564368585) (lf 14564368585)) (lf 3309861)) (node (node (lf 12282306727) (lf 8264961087021922041886) (lf 12282306727) (lf 12282306727)) (node (lf 12953559225) (lf 104462731952136) (lf 12953559225) (lf 12953559225)) (node (lf 1990887) (lf 1062950678270148646) (lf 1990887) (lf 1990887)) (lf 3195235))) (node (node (node (lf 79790579942186610048679940) (lf 107213927415852) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 130304007577765) (lf 918828889500385324) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132676) (lf 127555697704972) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856929871) (lf 8707908142365311565886) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 44533509398543) (lf 7600743184681767469072) (lf 44533509398543) (lf 44533509398543)) (node (lf 1089973376418857106) (lf 12483166266) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1744981) (lf 12349390886) (lf 1744981) (lf 1744981)) (lf 14093884496544902398014)) (node (node (lf 1269907) (lf 9371720692151699734552) (lf 1269907) (lf 1269907)) (node (lf 106115557187757) (lf 9127583752) (lf 106115557187757) (lf 106115557187757)) (node (lf 1810643) (lf 828753601907441700) (lf 1810643) (lf 1810643)) (lf 3424567)) (node (node (lf 57727112224777) (lf 7822284265248361283614) (lf 57727112224777) (lf 57727112224777)) (node (lf 125908377215173) (lf 6494001586253917896712) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693605) (lf 7674692304856976687146) (lf 7315693605) (lf 7315693605)) (lf 3375481)))) (node (node (node (node (lf 1597573) (lf 878301992559493136) (lf 1597573) (lf 1597573)) (node (lf 6789194545579406164104) (lf 86869472575518) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57729796874309) (lf 8781695088973470040072) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 8560145030894435418160) (lf 15638257831) (lf 15638257831))) (node (node (lf 7379382255801213173892) (lf 954868685058244672) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11476983951) (lf 8264979114614571089974) (lf 11476983951) (lf 11476983951)) (node (lf 8191291231262545068174) (lf 104463134605326) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7852679219)) (node (node (lf 1677893637) (lf 7822239221555506102288) (lf 1677893637) (lf 1677893637)) (node (lf 101717107957911) (lf 139650862661696) (lf 101717107957911) (lf 101717107957911)) (node (lf 581655) (lf 127555160834096) (lf 581655) (lf 581655)) (lf 3482023)) (node (node (lf 86441664369572064459407374) (lf 900803496411463704) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575607) (lf 1071972721602969648) (lf 12953575607) (lf 12953575607)) (node (lf 1843421) (lf 9002812838871671652388) (lf 1843421) (lf 1843421)) (lf 3391821))) (node (node (node (lf 4630814725) (lf 900827138058944536) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 864783494948585512) (lf 1417261) (lf 1417261)) (node (lf 128107668971721) (lf 15838576652) (lf 128107668971721) (lf 128107668971721)) (node (lf 1049465172316979368) (lf 882808893406216252) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9887797105876965343236) (lf 112163273179212) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 26941055115281) (lf 1008906380142968886) (lf 26941055115281) (lf 26941055115281)) (node (lf 62127843418185) (lf 828752501322055700) (lf 62127843418185) (lf 62127843418185)) (lf 2023543)) (node (node (lf 12282175639) (lf 900799097828081680) (lf 12282175639) (lf 12282175639)) (node (lf 106115288604825) (lf 927853680941187148) (lf 106115288604825) (lf 106115288604825)) (node (lf 1777753) (lf 16376070260) (lf 1777753) (lf 1777753)) (lf 3408153)) (node (node (lf 88255274378863047984037892) (lf 756691606333358110) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 1071986467847127148) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348688) (lf 8560226089090658467876) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3490135))) (node (node (node (lf 10134610055) (lf 10940039198) (lf 10134610055) (lf 10134610055)) (node (lf 59926672416781) (lf 139649252048936) (lf 59926672416781) (lf 59926672416781)) (node (lf 42336231399437) (lf 936842186350477324) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722712141) (lf 9002866895261339729980) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 13892706443) (lf 1144037463741677664) (lf 13892706443) (lf 13892706443)) (node (lf 12953460881) (lf 109963645616186) (lf 12953460881) (lf 12953460881)) (node (lf 123709085556881) (lf 96768029491236) (lf 123709085556881) (lf 123709085556881)) (lf 1693419988264484952)) (node (node (lf 101715094462601) (lf 139647641436176) (lf 101715094462601) (lf 101715094462601)) (node (lf 103916399583387) (lf 123159530176596) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564270233) (lf 134153572876356) (lf 14564270233) (lf 14564270233)) (lf 3326247)) (node (node (lf 127005875314855) (lf 9371765731446508404766) (lf 127005875314855) (lf 127005875314855)) (node (lf 565315) (lf 129751499767816) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 8560226090190170095654) (lf 1925315) (lf 1925315)) (lf 3342697))) (node (node (node (lf 84122371432583) (lf 878304194132918326) (lf 84122371432583) (lf 84122371432583)) (node (lf 8707709976289488486564) (lf 927836088755142700) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062970472097464516) (lf 882808885621522444) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17114718443) (lf 8707908152260916215888) (lf 17114718443) (lf 17114718443))) (node (node (lf 44533509398537) (lf 6346391609265000529936) (lf 44533509398537) (lf 44533509398537)) (node (lf 7852236851) (lf 139650460008506) (lf 7852236851) (lf 7852236851)) (node (lf 102762974726248130400632852) (lf 96768432144426) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17114816759)) (node (node (lf 10671579275) (lf 819738702581776408) (lf 10671579275) (lf 10671579275)) (node (lf 105565801365676) (lf 134154579509260) (lf 105565801365676) (lf 105565801365676)) (node (lf 1827019) (lf 8781397866791225835556) (lf 1827019) (lf 1827019)) (lf 3350935)) (node (node (lf 97318121824421) (lf 7527172388865490616350) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412670172896167502018) (lf 8707610875103090622472) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443580645) (lf 8707718980185845383210) (lf 16443580645) (lf 16443580645)) (lf 3473785)))) (node (node (node (node (lf 1597575) (lf 1008913528579162128) (lf 1597575) (lf 1597575)) (node (lf 8560118009301034123400) (lf 139648580960286) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 99135754527527676485877828) (lf 101165002031116) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1908841) (lf 9003074054247129382960) (lf 1908841) (lf 1908841))) (node (node (lf 7379454317793767399556) (lf 12886237248) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12819161231) (lf 9371783759039157452854) (lf 12819161231) (lf 12819161231)) (node (lf 1712209) (lf 6936723447322287325198) (lf 1712209) (lf 1712209)) (lf 16577880243)) (node (node (lf 10268876933) (lf 9371765723749927010320) (lf 10268876933) (lf 10268876933)) (node (lf 135802102669479) (lf 112163608428616) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827033) (lf 12349489202) (lf 1827033) (lf 1827033)) (lf 3211529)) (node (node (lf 999903581552459918) (lf 113259898847256) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17114341567) (lf 116011228921918) (lf 17114341567) (lf 17114341567)) (node (lf 794719) (lf 1071957877390688292) (lf 794719) (lf 794719)) (lf 3408207))) (node (node (node (lf 11074183301) (lf 107212585238552) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416811) (lf 7822320299542938452008) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560226109437932765320) (lf 792723697592205324) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449976939) (lf 1098981675520393276) (lf 7449976939) (lf 7449976939))) (node (node (lf 43431850270731) (lf 113260637323342) (lf 43431850270731) (lf 43431850270731)) (node (lf 62125695672337) (lf 12214730806) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843418129) (lf 828759098391920660) (lf 62127843418129) (lf 62127843418129)) (lf 8121147447)) (node (node (lf 12282224791) (lf 918813496337596432) (lf 12282224791) (lf 12282224791)) (node (lf 101717040758936) (lf 123158993305676) (lf 101717040758936) (lf 101717040758936)) (node (lf 5973385241) (lf 127555966140476) (lf 5973385241) (lf 5973385241)) (lf 3522841)) (node (node (lf 1026915284316102818) (lf 7600833264370896437278) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1441187619047702576) (lf 78074452492296) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1013431976714764496) (lf 9003056033251550101540) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3375457))) (node (node (node (lf 13356032135) (lf 878301994170105896) (lf 13356032135) (lf 13356032135)) (node (lf 59927477723149) (lf 7527109346167288709164) (lf 59927477723149) (lf 59927477723149)) (node (lf 100344827939109294114947084) (lf 101166881308684) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307497500845) (lf 8707800054874742849596) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13892837519) (lf 1597552) (lf 13892837519) (lf 13892837519)) (node (lf 106114751733905) (lf 113262180548666) (lf 106114751733905) (lf 106114751733905)) (node (lf 1008921229322190992) (lf 104464611000356) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17114816755)) (node (node (lf 972861642219094152) (lf 711652312061558808) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9224227824150619963546) (lf 139652204838996) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1007709) (lf 134154378182736) (lf 1007709) (lf 1007709)) (lf 3244331)) (node (node (lf 26940786663461) (lf 7600896314765679738910) (lf 26940786663461) (lf 26940786663461)) (node (lf 1613893) (lf 6272631650169745866760) (lf 1613893) (lf 1613893)) (node (lf 1597603) (lf 8707655929791062081578) (lf 1597603) (lf 1597603)) (lf 3342703))) (node (node (node (lf 110511187370119) (lf 107214598504502) (lf 110511187370119) (lf 110511187370119)) (node (lf 1062952877965025444) (lf 116559775957036) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 100948774286038799349235726) (lf 1071960072789655564) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 62129856946281)) (node (node (lf 114910844559503) (lf 711647913478176784) (lf 114910844559503) (lf 114910844559503)) (node (lf 4093943829) (lf 109964048269376) (lf 4093943829) (lf 4093943829)) (node (lf 134705007206549) (lf 104465013653546) (lf 134705007206549) (lf 134705007206549)) (lf 17114783935)) (node (node (lf 12684845205) (lf 7084387477402337886232) (lf 12684845205) (lf 12684845205)) (node (lf 69823350956091) (lf 1507411) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056403) (lf 7674611236765148987428) (lf 2056403) (lf 2056403)) (lf 3473729)) (node (node (lf 97318121824393) (lf 109961766567966) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412670172895966150788) (lf 828759097586614280) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 828760199782613040) (lf 15906676933) (lf 15906676933)) (lf 3219847)))) (node (node (node (node (lf 1335443) (lf 107212048367632) (lf 1335443) (lf 1335443)) (node (lf 12550774955) (lf 100066832859176) (lf 12550774955) (lf 12550774955)) (node (lf 114912455614661) (lf 11811553292) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129453998121) (lf 8707709977384637136946) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10403045515) (lf 109964249923656) (lf 10403045515) (lf 10403045515)) (node (lf 855780697633505422) (lf 900819988549009462) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 44535523155985) (lf 93468420816916) (lf 44535523155985) (lf 44535523155985)) (lf 8121131123)) (node (node (lf 954846693886673028) (lf 837748703581650960) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653869361651925158) (lf 954873079682203720) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728711) (lf 134152364916786) (lf 1728711) (lf 1728711)) (lf 3195149)) (node (node (lf 319523) (lf 123155503644696) (lf 319523) (lf 319523)) (node (lf 140200551866551) (lf 1098994320172548156) (lf 140200551866551) (lf 140200551866551)) (node (lf 1843423) (lf 8560136017098110894116) (lf 1843423) (lf 1843423)) (lf 3539279))) (node (node (node (lf 1105927) (lf 900827138461597726) (lf 1105927) (lf 1105927)) (node (lf 33538124898317) (lf 113260972589096) (lf 33538124898317) (lf 33538124898317)) (node (lf 1663051) (lf 936838887815544844) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 1044949475108126800) (lf 16846266603) (lf 16846266603))) (node (node (lf 9731956875) (lf 116561319690324) (lf 9731956875) (lf 9731956875)) (node (lf 62126769446929) (lf 139650191573046) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192721) (lf 9002812830075578630164) (lf 62128917192721) (lf 62128917192721)) (lf 17114783975)) (node (node (lf 1261021641035644936) (lf 954842293356625936) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 34638710399027) (lf 139651667968076) (lf 34638710399027) (lf 34638710399027)) (node (lf 8120901705) (lf 107764890763326) (lf 8120901705) (lf 8120901705)) (lf 3490079)) (node (node (lf 1368103) (lf 6863008537417445982238) (lf 1368103) (lf 1368103)) (node (lf 12953575613) (lf 96766150443016) (lf 12953575613) (lf 12953575613)) (node (lf 1990885) (lf 828759099599880230) (lf 1990885) (lf 1990885)) (lf 3490145))) (node (node (node (lf 22541666230281) (lf 954870334661230632) (lf 22541666230281) (lf 22541666230281)) (node (lf 130304007577771) (lf 900814490990870572) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886871749) (lf 101167015542796) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307833036972) (lf 9003074060844199149628) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 26939175854093) (lf 139651063988344) (lf 26939175854093) (lf 26939175854093)) (node (lf 133603213631667) (lf 9371900854828492554298) (lf 133603213631667) (lf 133603213631667)) (node (lf 1745107) (lf 130852890460196) (lf 1745107) (lf 1745107)) (lf 16846250171)) (node (node (lf 972878684850651272) (lf 92369177608216) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362575931) (lf 139653010145376) (lf 4362575931) (lf 4362575931)) (node (lf 1007691) (lf 130857722298476) (lf 1007691) (lf 1007691)) (lf 3375413)) (node (node (lf 57727649128487) (lf 837756400163045406) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681115943859833552900) (lf 7010501413119470108680) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852597349) (lf 8707664936990316838954) (lf 7852597349) (lf 7852597349)) (lf 3482023))) (node (node (node (lf 110510650499205) (lf 1008913531397734458) (lf 110510650499205) (lf 110510650499205)) (node (lf 16040468651) (lf 1144008871808729132) (lf 16040468651) (lf 16040468651)) (node (lf 114912858300615) (lf 1062977062656868364) (lf 114912858300615) (lf 114912858300615)) (lf 62129722695761)) (node (node (lf 936845489248256136) (lf 756683910288834576) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1387172460931465236) (lf 113262583201856) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 9003002018649834406036) (lf 129753781469226) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2080992)) (node (node (lf 14765490330) (lf 102264782405656) (lf 14765490330) (lf 14765490330)) (node (lf 34638576148511) (lf 12751364158) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056347) (lf 9002776810074652622884) (lf 2056347) (lf 2056347)) (lf 3178821)) (node (node (lf 128104984289445) (lf 112160789856286) (lf 128104984289445) (lf 128104984289445)) (node (lf 15503794375) (lf 1044936277747367944) (lf 15503794375) (lf 15503794375)) (node (lf 15369543845) (lf 9002812845468741419056) (lf 15369543845) (lf 15369543845)) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p27477 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd5279cc5a51e713f163b88e8c9f871acc1bb8f369f8306247dfcf1907713ef6753817a9f773a843f44fb980f601bc0114fb78d421b2a7dac5a502ca064c4d880bd01ea3cd40ab4ec989be3b227d9c1431e163a127d8c39707991d961a487650edb1fe43b64ee59dca0c1a3b1c7fd0ec51e8e3d187f91f5f1fa43654fad8b1e3eae0b285a502563a041df817e9e7b164c79e4f3189ba161474186a11e613ea63658ee59dca1d8a7d3cf410fcd3e961fd87a98ffa1ea42894fa38d761afc2ec4fa185f6050a7cfcf4507713b1e26f8ec69f3b158c79d4f9b8d3a1b2a7ccc2eb19a53cae2c286a11e551dee3be877a9f2f1dc439683b502860d7479f4f9590061e6e3ef879a9f2701840a34f918d6e3a1a745c5a5074a3a2a7c7c53f0c361b3a7c6c59f1f050e1e1c38f8b86d20f327a5c1651e953e260638e989f0f00c40378f859d4e05fa7c1c137074e3a027c0c0cb00453dfe286841a9ea316941c58e8a8f7f1dc43bc87fd0f821ce43df8f5103111d063be87409efb163426785b69ef70c1c3b3c7ed0ecd3de60a18f778f763dd63f687309ee7163c27f4f1b9e3606227b8c7710ef21ff43e087390f7e06242ac85ac9edf16941d08e8a8cc716941d086629edb04941bf8f689ed7168c1cc8e809e9b3d3439c4f698a7a165c0b18f5703113d0e36c86d70bb11cfe39f8f43076d3d9e2d186db074a1bea27fc4df09fd3d961f084fa9ec71654262844308d13d862f6865a9ebf04dc7404f5d89be13ea7adc7c10f7d3d6608382e29eaf0d4c0a14f5582463cba04bc4010a59025604a8007012d3d4e36d836e9ea314242d64f4f8cde19c42ec4f278b363c9a7a6c7fd0f6d3d2e2d28391026e0652793c5ad0f6e1ff439c87fb1e4d26c609a89b082df05bc05e81929e5314dc26e8f289e933a0c7a3c3b51e8b1efc7a1c7c10ef13d063fe87fa9e7f042c0be4f3d823205f279dc59b0d720e143734f39873a04dc7454f378dce1fec3fe877107693cd608b811300453cce1fe843a9e633a8c2774f2f8b3a0dd40b181889e5b10743c4c7a30ff21e22795c4dd0a6213bc7518e829e5313bc0a187a30ff21cba793c1890a221b9a792c12b02b13c8e05c80f29e431f0439f4f1f8d963c763df87c10fe13c6e1da8f198e721ff43b84f17825e1b041904f1586f2348a331c12b1d1506be2cf8662805f00bc0d74f138a8e164c27e4f118b220f8427e4f0f8a86051a3a4c0690e921fd438a46158c2a184c2964f0d84461762785c7f11e131f0439a4ee98bf63ba2783c5ef0c593c1605285809ddb06a434b831b1dda074a781c5cd0cb53c061e4836e9db306a476c4eff809e14b277ec11f1df7164c0bf4ef98c1a10d277bc4710e853bd60d4869505c93bce0d4869905c91e163da87849de317d43524eef8802008a274c09d01610f761e784e907b93bb600982e89dd7151c2964ee989f21ab2754c0391d513b9e31e865a82e705d40b980228e3f1fdc38f4ee58ffa1f9a3f2c5f90cb51f463f287d09cf3068c73c445f88ca117c2c04ee3828e1c4e38987368377068c2f981ba9dc317e476fc1a303753b76029852c87ef0f441fb4edb8bfa06de0d181b69db3041c7624ed78fea1d223a6c1a3007617fc0dd470b8e161d32245c3d300a6122c30884049dab196431fc63f0c821602769c13906493b4604e823504351d563a587f70ea906f60d181bc8e3b11c438e4ecf87a200ec2ff83f29d9b0f4401d85ff07e907060cf81c08ea7068c2f981b688e31fd43a9446b88e215a42354ecb9d4e06023e9c65301621f4c391c7b50e453b262a38ec78b2613fa390c7210fca1e0a762c69505cd06d60d181b49d87068c01d85ff03712cbe32580a70459198e2c585450b6d197e32f85bd0cc52c660d0804503852c46393893b8ffa1ce2499c5f10c5524ae4958b2f126612bc24c893a92572c44499892f093a24aa588cb11162a127c58c4b11896e12ac5884ec18352059c0b582e6965f12f425884a5165d24ce4998937094624a2530c0430c0a070a50cca190c3e298275fc1691d7b029c2c04ebb814616024fac6cf135b0ee4388c7eb0fda1dd231ac635135a27d430e89f28e1f1fbc3f8870f0e221e3439a841b0a1e051275cc7ef1d6f1f7c3c64a0f8b3e152c26885b69363030475746358c6a26c430d89ae8c6b187c3108a0e8c6718d42dd86329d6b167c26f85450a592f860ef81d717c13ace08f817a9d63167c2618443091d3abe0b281929d5b3ab434286831c853ab6702867f1c0d3aae32286748dbf1b7c36e85d8887b05bc0114437887a146421b4ea987a213e42fd83f68c8f068c2ff81bc8c8b191c32285809d4f059c0b480229d4b153c0ae4ea38f723a863fc87a29d3f112424a4e9d983207ec60f42158346069410a4e9b8b4614b437785808f3b1c443ce450b8a22142c3734e998b420ff422184c1091d3a5e2cf84c707fa124a74ac3fd0b3e131c2474e938db61a641734e91828e0d4e39c87fd0e59057e373873f0f8220120aac15f0a3a05521a7c34f014a08b21a8c3530afe0d42747c5ef0c553a361af83b49d1705c40ca4e8986e63a1e16e83069d0b150c365455386f239fa281c4dd0a06154c2774e838b2e14c42c285ac9d0305940ca4e7f824e062273ec597097e14f42d845a98b0e165c25a853d0b5139ee2e885bd1cf300dc0de4e77820e0b9273ac19d035d) (q (ReplayFast.packedGroup 6 0xfe41eb87ab1d4213aa837d0611e163fda836c031011d41ae39d87990f7d1d1e3a38580a0d31b54833c6b30dcd401634e900489131914244844aa0cb044481e5063888e11a2830c125028d417e01a83f0a0bb17d432d505b888a160282cc58f141d04ce09c81329d473a8c27550578b2a3ef282acea10f7216b23c8c3d909da114c3c887a4a07b161481e505389da3a843dc85aa8e6b16241ec873509d915962b28804a0a311d4343879d8f3a1f82827c5ef1d1e171e2e386a4a09b163c7de504b8262008a824c53d0b61411e2fd83f2a08b3eec27546ad88861232353c6ad0b7e1a9a7d7c4ef1e523a842888faea087163c2db50418daa0dfc0af503f8ac211da81ec5ab0f723a843fb47b38b563a8c2774005800a1eca811c5f107e53dc633b84749e03071c1924ed3839a3b4a768cf010d8d1ff63e287fd1da20f5c34e850097c32f840a346478076191a5f0cf7517c13c0628684169da3186c3684be18f7616c2530c7b70b611ff680187c50c36105c28686ce8ff3110423a47f78d4213ba3fac03907e51fb60628fd08fd711742c047df8cd211d23a3c447004502ce3a3872301651f5e018803509f91f3e09c87c9809a14b2099c13300451efe2cc90228b2f165c7b8478d8b2e1efa387c5410e1d17ae17d878c805f17ac017426984d23c020eec1dd17c11f1e0f08a608f830684768418b8b3a062a2d8c5970b61070e0cf81c2843b068410e421b8342086a1edc3cf07b50f7e1e783de89e3137427844778b3211da277c4dd09dd13ae26e84ea8b5f165c2d746e78b361b9a0c7c59d031d061e2ce8186831b16740c646e98b361ba2372c59b0dc91bb62cd86ec88fb166423e447b8b3211ea23ac59908e911e62cc84788acb1f042b247af8f821eba3d8c7f70f611e063fb87808e8b1fdc3a247918fbe1e42394c7df0e511d463ef87508a271fb428947c58fda1faa3d6c7f90f591e3e3fc878e8ec31fe43b0475b8ff21d6a3b5c7fd0ed51dbe3b787d68f6b1dbc3e747878ede1e1a38cc7b50e3116e63fa85b88e4b1fd439245b98f8a16e23d9c7c90b711ec63e385b88acb1ecc2b247ad8f621592289c7ad0a251ebe3d785128f571eac289503b8d663f4e36a81631fa507160cf81c4a073049c0c4c59d031140de29e85ab8b2e16aa7b2c01905cd16462a385911ec940d60b2812b03291bae2cd86ea9d0b1adc74245538b3a154a7bec59f1ef93ffe2a78ffe9eb306a47ac4f1389be3c4a776c6131dd926c62d289b09d5f16947574ec583523b1274fc5a11d3d3a4e0d48e9287df0f441f743f587a20fd234dc4e30d350d3e0d3834e8373068c0dc41d3834a074a2dbc59f0b6d140626f850089fb137c27e444b87aa112a1f8c3d107e10fce1e883f2891f1684247440587a61012116c1a7045912462d08490891b168424644938b42124a24ac5a109291bee2d186fa85cf06a417342e983520ba2172c1a905c90b8e0d482e29cef06a473b41998b4a06620c9c5a5032506562d281948f13152c3c44fd1873a3f42597c1a7165d40ce0118f350252055a818c0950c662fea817c03508d140b6085817aa057059409b83a7033716940cd50298b0a3ca27c1c5a51f053a062d28e80a04f048c0888142a04b16540bd5023830e158423b50218026047a771cee30f853da60918f68a03f03140b883a1032f16940cb501d9f4e1b2a7afc5a307563d7a80dc5c70c5940660888ff4a027164c08e817a8833188420c47d18b420ff4296478d85fa36420b7c5a502dd1e2e0928f288f13167c2c684cb0b6d1e0e3e887828e1b1c343c547358f12105a27dcfbb0da1106626f80650a86404c288850d028e1ccc39a87df0f821e343f884190da20f5c34e84fa81831f7c286878d083502f605e80c1004540062a180650c42400280bc12b1d1516b62cb85aca02b1adc365501389be150c31090130d9e143c3f787f10fbe1f043c68735083204fc1eb810b09f9404e2a180650c4240460a38f0b0d9d403e2c684c308cd40363f486c6a017167409181888e231c441d9500989721a2a803c10b027d401608584fe8e73142439c50038fda1e2a398c7310fda1dd41da50019fe6051a7ffc12b010e055a7e1c59b0daa3f0a7fec6cf0fce1fee3fe859b0ff61b9a7fdcf1d0d9d3fe636a859b07021ae43734f279e4e1424283815e9fef1adc36744ed89ba13b27f2cfe507753fd63508f289f8316747e047398b3a0ee43b887750ffa1fb439c87eb03123fce28886ce94bf18743108a5e9fe30fec20d4fef8d1a1fac386c7ed0fb5001600287b50e193fb609181429fd7017c0a34e7f8b3a0e1473f4fe982aa055c09783329fcf14a40ab4fdb9d6e1cca5f8c6cf0cd21df67ed87ee8e571df43954be3981e2f8c0ed8bf08f2b1ff43ca41498c1219d209fc1490a1204fa39bc7370b3211e43be879e9fcb050c7f1cf750ee93d9626f8f649e23137c7884fe18c4214fc03183fb094a106a7efc7c31fbb1dec1dd4fdb8d161f763ef87dc9fb31dc41dc4fd7824a0c240f081469e37167478d4f1986ea048c1da8f191e5d3f563398e969fa70e0c0afc59b02bd3ece2a18fb29e6f166c79b4fd18b4a04dc0b8819a9f9f14a429383209f9b110c2c04fa19f421b2a78fc53b1d061a8478f431f9e16050a18ec31d0a560c7a7bfcf7f0d8d057e0af81889f9704647e4c12f0a9205627e3c56b0ada) (ReplayFast.packedGroup 6 0x277a4ccc99d0d9a26645558975139e2acc2c281231fe9267635b8ad9138a3c7c4ce49c5938a2b8a56cc6b707020e144bd8f1f13b126663598999138d2a3e5478adf15b237541288c4895bf08c4123824518992b6611c823b18b12a3e5478d83186e08fc6b84a8f951e30d41258d74957b08c412482451bd52a4e11c823d1c192a3e11a823318752a360039020941b00dc504c5fd0379276e0b2817e9397002400c811e92e32a4c55e89cb070625c24e3ca970d662a324cecaab15be28247b6899c938b0dfc5064999870627124bdcb4313322a3c4bd8ad913b62b8c350914120e11b3629d89988813137420487a10f4e3a843d487130fd2051420686cc938b271c8a489c4951b2a3c8a48a8c96bb1adc73b8b430d662a5c7b489ce942b048c7ab900a8a0700e41fb440b96ba2854576440989ba140c278840b028a1cb438987a90fe61022205c40b08261ea43f386cc828301840a051778aae16b28bac127024a255a50aca151eda26924ccc5350a862662217c58909dd108e21784230a5945ce306860b0a5945c633a82a2a2df12bc796516d8b123eec27751618f1e115a8a0c557212925c654989cb1ed225c269ed1411a79452e09286a1205145263509106a247448c2d55141a2920bbc8a549178d661adc48b51078b0a42523c5c1251f211a5e8838697065e0da40b5810b065205fc2c1858f0b2a4584359878b0a763c7c2d6899b15521eec0929140a2d73de42d4514d824a050a69ecd3d229a347a8b4caa9140e0e145ab5159820e047a8abcb65070a284a883c3290d2e455c5098b65220e2aea8abc36902d6042c1c58195024205fc2c1915716aa14dc8ac916782863ddc2d6510786d21ae40938385220e0c1c8b382ef07121a9c6a45167878234c28b2c53522c71a842c49094a2c32d5c59f8abf0a6a457e2c4915d8d421adc84a44ed87b213b2731c3d91cc5407680e86e6a2b714d455f86a10d6642528acc58f16b5455e19789a2a2ab1b2c78e85aa9cef1acc35b897496871acc35b8ab28d2f0cbc1b4816b06520e3436d910106ae39dc0838697023e1bec01883cb0dfa19cc14a81971685454668a80df1865453e2a187c51eea1b3c2888142968703ec8a891531686453c4a28915216225025a1caa7168642c45a05153940e27348588a0aa2a303ec509894d1692453e05c912c8f172d3c4cf8ab10d421e2a8a6c2eb19c1452e17c8cd0a29334641798cd4a28f15642ab815ea28b0e248a1c21f06ad44ee2ca817e844f089c2ec511ba276268a87bd091157e43dc4d350918a6a1acc84a86cb0b0a16243f387e90fe23d047508f090dce13c47a0859b09ba44bc88d8ff92122049489f87a908162b3a88dc3710b362a545588aa507061e244e68aa3032a048488d8144a2833dd40a1513f95c21e24569513d8d42266a7d3cfa71ff144be4b989a3134e25fc35b85350d4244ba89dcabb16ca2bac7bdcff90702049416e86b91ef544e64cd8aa916ae44de5aa8add226b0494899c6b71ff20e0416e8f7b9ef62002898c5350d6e44be80e8ff8a25b30445db80e9191144ae25f85aea2530de409385970769449e045832d025e3a92880c16b220144961f4811d1e2544468888432a2471fec3db51218012023a88fc0a1004544761558688a237102c3d4511985221bea3f2c6430fc9445e841847aa22b3e743db5113860e1d8c3965111806a0fda887c3d50b01102620486cca21b16142d54f4d9e9a3a0a837c0610c3641ba885c1d1004544261bf81630f6e24ec81c51078ed21d9c7908e7f900239fa793c16307061b5479346278c4e18a42ec51058ce629ca881c673054d440636d8354a1ff017c86687f11e12051a87ec29b0649428e05c90a308f143ee05c8186a1f316542c0509382c6424a87bc6b7024a41d287ac5f707e543ce30d853f0d6611041fd866908ea43a43cc50f18f2a11da877c65f1a7143b6202852ca083049c82050eb89d63eec36350e98f8a1b3a3d7c7af0fe1439e2898800a15742ac0c350e59276062a871c053080943868688ea6a1bf1d043f950dd8d261a9286dc7c50d95436636d86faa1af04bc0ae50d585f2334a869c3fd0919434603a90cf825a055a866c61d0da1432e28d852b02ad43262958158a18f15f423650c58172062a861c3fb0ff1414e2c28531095a0f648295055a0aa13ba860c5951ec6110c85fc3f50bee11b285ec19b2177032c06880229eff018c3108f7ea17302140aa50b7825605bc4d88f34a16b11ec071868a8d370b7c34d50b38bfe0fda858c6b71e3d42be0958eaea15b14ac0ae50ab8a1e11da27dc4fb09dd42a61bf81632071429e0969032a14b19a423d84790a1e428e2b08186a1430dfc7c84fb582563ed284fc04b042142761eb869d1eb9426e2938494a1330eac0ca50978f36200c3754737824602e439b81429e5b0f642c48f2d09d942563d184eea1270e0c8055091824a0512847c6991ced1b9623a8f950dc9050609180b9028242367ba906aa11705ac1b750898b1e05fa843c3fb017241ac801841a9f373e6c27f504182c6410283ec6b320f9421609187bf81721efa841c79b0e79025e0278096a0cb14f48325081828641fe28886caa0fb19a4372507b8c2e10e283cc55f0dc941de2b186e69f3b24ec7a08e7f9f3a39fa83ac6a102223eca839c6b30dc941c679d8fa71d091eae26e843b086e))) (q (q (ReplayFast.packedGroup 6 0x28ae1be8a2aa363181c0e151af8c0a070a886c531221946b631287b50e9d3bde77b821c97ef07940f38bf69ceb00a473a478788563b3a38dc7870e3546ae1ca8aaea35315347be51a78a9a05628d2c0d71fa1468e16783cca33f467c59b84b3095e2c928d0c63d0cb1467e25984b9162d467629c84a10b55466e082809f0045466629c85b0872304dc1c88198a12f19a43ef86b9212d465e2a4807b0236055a720c1191c7f164c0bd4d6598b2360c12a8e0c9abf390470186811c7d33b66af8d130d02356a66dc26122f52f9e08c84fc97b3101c3154bd597b207940ef81e917a92f665ec81e703b62f9a5eccd6517b1297e5e68ced03b2336a50cca1b14be286453d4de78062024a6bbcd771b3a08ec6384d77847e08e461f4c4f9bce313c1288d76a30b465c8c28c4d047a30ea8c2c2432309465e63a8da1047637aa8cad195047e09446bd519598a608e462151938a7612cc8aa519190da21bc7d1518f8c2e005c00783d110c2218c04684390c36216a8c6c015002e3e8a3d9c5310f65462e39587c2a3130b1c1375187983a08e460c518584aa35d28c1c409066d460611a8c5e9aff35fc6dd82371b1145fe0408075004535960f08d64a2fb07f40da4cbb9c3a32ec17e8d8aa2f717e40db51798a3a0e5474051678b0e16aa8aec3990179456e4d88efaa2a714f425d80610b623ddc830514b834a068c1095149806e00ec27e51478b263d7288ac1270d6e14ec1c29147222a16b28a2c16b030140163e28f7520094506085913f8b262662897c73d0f361cec2ce912ea273150c30d8061028e3f6c20e512f81720fec289855b08ed446e2a18142a22f150c83750f782d605fa802c543200a3a122afc55f08e940168028142a1431a547784f819e623ebc7408165032e047409a8f80a1231a942fd84fca11f15ac2b683569f371adc2a190a902c61cec4e287c502163e6a838c21f04dd3c462a38f108307164c08e8182a0ab01c4825c0c301f502f679880bca0530d5c84783509df73a9c77d40bd817a10f67988199032e04d421e4ff5817e030c0114faf8b2605940bd407d80fa01c4011417982f215b40c14f69856e34427a6c4cd0205389e29e85ac99a31b54891498b82e2065a366c51d0a5210e2205cf4d207110267b48e27065e102c3668ff508121a842c281111f5d10267138ff51ed20cbc20586cd08120ca466883c712e6161435086b70d961fc47ad85ab0fce1d8c4c58165134205f42598595132533467138ff50b0a3da4350832f08161b34204832913321654668899309662682668c5ab0f761f1436586b712e5328e2e686a892e3328c4b882f105da3352651cca31a320bdc6685021824e44ca7fac3c706520cbc2048e271ed2102c366902113362aa409286b72052281c5598add02d6266436d91450b06165453b8b331fea2d4432f86511a7140a60b28178a04344e41b4816b02f13fd62d687bb0f8a3dd47d04f6996aa0cbc7b489a29ee3161482a4f699c4e1614298832902222aec09291669c4f102c7138b5a9bf308c46fc4f5786fe049c5ae81630ed23c840c74e279c4e0cbc205899e9c4f102c2048e27169d3cc60988e809c4f1a847134e7782ca05f2713c1110d4e32aa6fecae116ba2ac2653c97305ba25fa38cc62500d21c643e64c9d888211e2559cb5d156642a25a1c6690dd52b7e09a904a8fbf12bc22083fb0fbd1e4625784411ee21e42557c0c5032d262e64e897e8ecb0b741bf876516b91ebe29a853f13151a5e1ca80c5033114de3d786ce88170ca419784090d2e14dc56f840b0b1e266435082dd168604443538cbf05c6059c5574b438b1e26645a147a38f4613aa64ec95916bb049c8504b438dfa44ba205c58f13321a9c350840b12fd2b8e30d8dfc95bf10242c78999065e0ca437e913895673c843b4453796aa0cbc20485370d2d271e88b818e8a6f2acc2c789991346044429b8aeb138e284a56cc16702f91a5e1948abb06521a5c5544ab38b1e0594557c3c702f926660b5836902f925c665382eb19391a5e3508409065e0ca4353897308170444655440988160ca4197897108122aa4366810b1e622ac2204c32f12e21b344cc84090d4e0ca434b8f5902162abc5598b4f15ba3db44cd4ab3865e2acc57086a105ba0dfc1cb8e269567161409386a109de1e843b19029214225fa557ca071416452c4ac4aab816a03ea4e3c16306fe27160938f57207105061fd8140933b1b6437d4999865e10241cc8165032e3dac2958131023e00dc4cc897106523dac098811f006e14ac0b28399032e042c1e383cb0dfa276c366856b0b061bec4ce8295151d267652a915d14ed2666168836d04da05fc2b582950df525c620486a7065e0ca434b8f5902162bac55d89a308162d6c7b68a131ed604c408f8037078e34f2205c6fd08131a5c19783292236102c2d383290d2e0cbc08591390a6a25ec4b88a9515de25fc09286a10b3642542048589227e2b3a4b8c97112f71adc3598abe92e344bc3508535212a1b2c2ab87e70ec63d0487b816512e22afc50b82dd024a0dfc18349718dce3fe41c189cc88170ca434b832f0216102c36689c70d6e44e48a48ae088170ca4197810b0d2e102c0b286cd227225c45af86a10daa42424b8c58522ba456a205c40b16ba44e48a98f1f12f62ac48208b5e881726642058971155d102e2058381070a) (ReplayFast.packedGroup 6 0x22143d887d4a4a7110405c8187210611da7f7cfef0d9d494615d82b51435493e1af8f189f43048c359837d1f42491e49d8f41248d3cee1b282b3077527160928143138a1cb42b18f411e7549360b183751f81492e91c86c107521bec15082a72496088406a924909fe13f42fd90dca4971b041d486fb05420a9c36b822101b2004c09c82e7064d3e863b88fa1076940662c49018a493045408e80229f43150c3f3872d1f411fee359837d07723f043b885630ff545861dc8fc10ee615642b09160a48f0df4833856320150d4e1ba812323820d4c78752458a861b3a808c5432021490e6918d21068233ca920c53f0b120f6435090eaa47f11041fd9204a47b069c826523b9b0e2a4c6eb523987461b6c8b8523793d62bfc4938a9b158e02e47ab4baf8d422c0a5d5c2c5038e04cc110829e971b2e345d5867d175d45c60b5836b228538962e581a70ba245c26f7c16902fd377e6ef8def1c4a0d147264ddfa46e37ac19f8ddea46f0d1c1a08e1ea46b08b42de81bca4670f4c270852ca4631944344522f8b86172c315914aa08b14d482250a7850a0a0437d4df597ce152482392089bb314748534d7f9afe376412482311be9376670b823d1bb1432628d90c89fcf170c2e585031fcd48b62b5857f02f53f9e31686cc9c9715e4753852d0b961012191c1a9034a0c8a705c5191fcd300e7058c0303d2392a915c087239a47724e7c375139d48a62a7815702b2022c1994fb78a6a3eda5f8c54f17ce046421581568edb1ffc3b683488f5b13742c487ac80db32743ce868a80d71acc5f8400180d6000403646c98d92141c36852278d6619a43758f95193948965949219156d487e2c48535243d1df63508535057618743be90cca44714fc2ce8b4115ba2aa41fd835f0d6e049c3b2855d0a6d488629a85890d42487490fc61b07b2411682286d0a43b1a8429a8aa3159e3ea635b8fa916b9383e1ba835f1c960dbc1648e0ea4372f9c9049197208d486635b87a2a42f04bc042832d02b948561d486c1025e0cb47805213819e3a7a908c84f10a6008a907c12d00ee055a906c11902f51e8e29f858907b21a843d1520b80f601bc826520982323b1a903cae122662ac2651c5bd1945481635986d50cd21b92901c6c10d760b92900c54b098e16da8b1c5430222458a049d013054e07440e3809301f5124e264849323ff14642db4493819219cc24951fd89fe472c34e83d70da23ae420b51fb899216dc28c851d091e15f40c951f98b1213b24e7c37306ee273a82ac2cd20a9464636091909abf3ab46af476582c61d927f5c5431fd545be299916ea3ef150c86644898ad21222796c5331e591cd6299873493a30dec4e847b38b0a1eca549c23115253fde2a18ff6a0c3150c83044f98bf613e28bec03322f91ebe2a187aea0c716548315099826e4262017c19d005d47d60958f50a39715148e551f38daa0ddc83351f1865604bc8d351ef8cd2157c37451ed8e7e062a8f5c63309b63542775c4df1dd547a626f859323cf1604244c0a3091110860268421080905be095815d02de3ee281ec3d10ba617042c9903ca3c70b548f151e59a460ec46824aaf82ca2aba8d5c1652355478e1b682729c67392471982f91b29478616a8276919347841b688c902f147861e88be711ba17045f685cf0cc2174c355919d1c92477e43588b50ca2235a8e6c5c90b8218b28cec6a111893d8e0bb918497db173c2e0865b1b69232608583d117ce2314464858517da2332464c8c907a2237435084ef1d421ee45f688cd239a125c8e888a520a6467445a8f6311752fb68d4858f116a283c37e8bed11ad232629885350a66232421988a0a38b47141e64db58b2a36d2807c2b71c192f9e2c98be69cdb0f441ea900e9cd715142c58f5c9adf0f541e984c90192123a219c3d107a617242e0854b09a210cc21a80890c592fb647188dd07a2173c2e485c10c56229425783d90c3639ac26488bb0cea19a47364be397da2f8c0f081e71add464e1e885d30b82152481ec6a51eb937463708580918314cc29f88c09b6b0f441ea846e917f14ec45f88af207a414c24b91d1113d361629d903c99a31acc6684d6d899a11a2607c1fd03712fb66078dd103b236d25eac587232507765ea8d8503ba35b40f18beca3bb0f441e9854f087135de3668ea4989f35dc62751db87061b9e37391d98a2206228ebc1ab230a094c8ca51d5a3a6378c1248dd2a3a708c411e8e069bf337e46c650c58b4613841e98e1b8d82386a454c38321892276454849b095a2272454c8a90942226a5f3c54917cd47461e883d3010e153c21a4dc198ae31a411b8c4a9b0b2f545fd8d8503b2370271ac59309f9386e097852c9b2f386c6cb82eb1c69473e0de82d11dbd1e4639a87a10f2a1e428e6c5310b55472e2c584fca393071c1cd832489f313e41fa4f9b86fe3e6a7d3c5431f4e3fda519d1c91509287651989ab070a28728e4ca730cd229f21acc1a9034e0d623e3c19f0f8d471e0d3822d0b9e008a8e2c29301f5470e0f28247143547060b1900a8e0b168c2cf8704a37f15cc2b89142a217012c02382a29593088488549ed959227b28dec383150d46ee02581d2a023048c80851b980620242820c6b9208126fe1be837b06ee26fa8dbc383146546d61bb89b493a30e141c089d0a363010c8d84ac986fe2b228d9c0452361)) (q (ReplayFast.packedGroup 6 0x2ac28cfc5a306521b0409c8a451dd647dc592919f2525116680e9295022a04741d781bf0b264a9c22c928d133e25142a1812321fe0b2c522528d875e06fc9538fb088b30ebc0df8fb105ae0b549548f59089a4a3422c52a9836a11344ce8a4514f206b43288d94a54f11341b6929b14f219446348e490792283470382471b294a962a1812302893bae2008eeaa5472cbc2c052a18c8608b294fc1a3034e09b294ec2eb1b314a6e1b6865ea52b4a5470fc3c702f111665708a79156219441b182dd1c3d115622a855508b140764cf8ae116be150c35986d50706407286fce8521be42a294ad295075e06fc4b7929994f24a5e3288d2aa52b11344b7865ea527019484f4a378c3a28da948c3cd071a1bfa947c3cd07261bfa811c42920454a0632f836d2501371e0e88326933b0e4c32f836d05aa2672600ce430c66151c7ae874d07ce10b46ca862d180207643078dc6a51b197c1b682d51f614a2e7ff87f0a513150c09190fea50f05ac36d8356a50b12042c0528383e20a82940c65f0bee0b446f7865907e61744214842b2432008a93fc2cb0799321664291c31b7549f68f08def0346415401151198cbe499c9388e6a933b1b0432f9123133a37bc17385c10b8617e40bf813304da15fc88c8326a4f719cc86c5279a2022b6c0d48022a4ef190c32c52758bda18ac939c5c50cb149c61b6905907e63b3c2fb91e0a4df0b1c3dc43218a36147419041cf841e073c10c526d82463eca935c5bd0b9a1a92934c0b908ed499e8918ef0a4cb1acc7d946938d261b842de90dc9f773eec8664a218d6e1acc510515d8d6e4572931ce431b2a079c60052198392085a723ce071c8619f472351f586d20e348d1515b824643ea8a2c5fb22461a9228bc5170b0144d60e3829ea24716fc2e68658a22b48b437d4b1d8a6a14fc58e509f8c421c3a848c12724b63ddc88d5069870a2712822c5fd1dbd3ffe7848fec8a03164c76485009cff1cec73f4f3d8e763a8e7ba8fea99a3100c24a4b4d95662b82585c5930b012c1635988849603164c564d0911d8d2ae6310858907b24112556c0a1054d2a7e06a8022952325fc7fc89a690e721cc10c496f86da05e249fc53b0b0e3a8a492c36d0799245e5908061128124461b691e0917f2a8c0308914916f1acc8b1489382221a8421748758b264512439d09f011d1fde1c190688f730e3c1e642a5854e2b2415241bf837e25bc3dc8891160a224c3fb810b023242dc5808f3d12491fde29d8587206a05943fb85ab0f761f145858a990d6e3edc7208b008fef12b425a8af51ffe24923dcc12b1e9647d47b588730d6e21d408581190f7245945a647b98232042c35b903506e204ac757844d0b0e14ec49f87b9096a126c48b88bf018e22dc85b47b98a7616ac89187b90daa3a843fb487596b221cc35b816510ea390459487a316a121d629d858702563dac8fa903506e23ffc5738b6312921b5425a912290e704ac7b591f51e9640d41b88aad10e621d45488ab90b0e14ec35986d5224612b425a8a9f122242dc7ff4b0b9e722c2c562496f837e25bc5844b0b8a760dc41d58cd1161525be4b78b59222a456c8af921906d22d4459489a111ae235489a811d22a60e6405e8948a43344545a8916b8b26276a89ac9a116c644d4573515d8d662ae28add219222b14ec2c38b291d471a84751496f96b214ec88a896f0216457c8ad836916a2268446b88d515ce4494092916b226625248ae8b62a2b714ec9318b5111ae23544a4912522b5498e08589a122d704948b5496fa22a25bc34e8ec916a14456350896f8a76161c88a9219021625bc35b86cb0fe23d6c8b384b5235625224b7cf4b12de497629d85ad0f761f147ba9080a4333ebc5a8515f9e962ada88ac4e71e961a9c8c18d2e837f06fc5844fd7a4322bd279ec4b51b093af608c81789d4712b41ec8ea30b553a3e2fe86a496a719cc37d857b0923124424a83fd09b526768d0899d0cb12b6e2d186db1d7a0d5a53ac66d14e9073e0e78e8e837f2d6450881bf13422d4c56d441d8c4210725a9c32b1f962d440978b590a76161c2d687b91d421a8421784eb02160f640ac854f16512b6e2c38ab70d6e14ec2d687b7127642a4573836902d63cf478f8b50837f2d6429d8587089a048c92d87b70f7624ec3b187c51eea06fc55b866d1fda051c5a8810b00b644fc5738f2702c647045b1818706e202d456d8949059e03ea56dc0b502463fac05c8a49168e0c260e382cb220506fe091853b0d6e44547428ff7215241847f68b630d3a185c2ef8ae700b6042c1b4838d22020b6c7eb8309149206fc30287c70e9e0b2c3da925d0426189420484070b2614067678500927f2ae48af8b52922f24fc48b9164925f12b449747f78fee2b6a930c5492411497e1c791a2a4bb150c0a386cf00b6185c10b525b8b0e389a92cc32905ae0e1a92bc53d0b0e3fb492acf771c4d472628d851d2391421608c8df520331f5c0ab4fc3856a0afc7dfd23912113cce15d82bf1201278e0b5836b02fd273e1af8fc2937f0ad41dc488582463f4a3eac6a1243d1ec61bc8375152d1ce64df89cf13c519b68b185112031193e2a584c71e6517a67df818c83d7058c1ba87392499067e51484b70246150c02f861d21fe3fac808872d0e66143435a86b112761e543a887dd210a07ac0f6868d0d16067c2f4864f0cda) (ReplayFast.packedGroup 6 0x2b3a3ffc6b309ba048c2a1859d02c61b5483387ff100220143d685131e4210fc22083f9031e2c6c05a84c9091d440e82c84090dfa22dc3ea83cd16ae440c1c48adca207186c2a18e5e916f0da48818b21116e2cb2881c61b0faa150c807cadd1cbe2d5a7fec3f107de3b3c01a85f104313f3e7e789a08acb058c36a84410aca419a7e7c6fd16c61acc8b18b509d57048c7e98adc9cbf1acc36a83831ff9391e350811122da43326ddc6510d191e1e30e805f2021116621886328113022410b438d872e1bfa137c1cf133e19b45a741cf8b26073c1c68e4721ee1a7473585451d8e391c2268eab08b21e1c1e58dbb078206bc01c90230dfa40f42cf85931f9e37bc137897f134e1acc1c186d520ce20043e287671f1e2d744c8897308560ca472f874d03ba257a137cec70216150c091826f0e9a0ca40a18f75201e2bbc73f8a94a01f25ec7e98ab3157d09be2c98def1d8e00e481e84df04de26740d38329026649248fb8eeb062234f27e7d00f205219447b48921238a3b4e4a78383124136ee01c81af092e1bf42a2903d089a416426492711b760fcc76985bd0b863bec008822d151d1e1e34e8e47089a39ac2a28ec722060f0c0d7903d0b2637bc7e780392046068c3c3874d24324922807c97f12ca23ac1b18651201d440e72384590dfa440c1e64fcfa1aa348222cc6fd08b13aae34e85451d8e39ac01c85f70cbe468432c86431d560f2c1e091e325063b82755c65f058e498a723c44d035e1bf41b4836d078e4a6c1e483bf0d3a15147638fcf02ee113473580392046164c26f919f0b7617fc1f38e4712fe25944d389910706194430d8e669c8f125c2cf8e47099221cc8e74e479da63aac723519f889a00e481185450b2639e480e8219233e473e81486511c0e31a46ca91c31c851b862de85bf0dc13f3e5b18ae714fa0e0c600ce391c02093c6314107820e0b9a4cecf591a790e361d781bf039e0e341e5869d0b2611344ce8945096e349c1e484db1a42151c89282f91eba334c1f391ce933b113416a82d70cbe29e452286510c3a30021c6c99f075e06fc2c9844d071a26744a284b71f9e0ca45588ab31e1a2b827e7c945148a187415e805f23d6343c6868b5f88622efa4cec5931e1a0e344cf81230a860ebc0df83c71f9e2d7c46688cb03063bec0098ae1133a478419b8edf07261b0409c85bf05ce371a8f0c32904022ac407d80b51ead267646688cb03063bec0098593089a47d48f0899d20aa0cda8facae1089a197c53c865106c636847069119848e31d27e7cae10d661b541c1906710021f14367861d148a0ca4903438d889a0ebc0df86ff1f620db494d9298839f164c1c681cf1e1b0da487b4e5f834a0c5418b8eeb249136ee5068ecf1cd51b0e811904f1cd5073e37e8545207a06bc2cf859309be11340e783c70796116488c91f5021604747e783291b7637bc72f8e6b0e9a478c13781a7249204cc8fb83e71dd61b0c35e8f0ca3ef135404a84030a5a0c5c06a8058a3c717dc92f86589cbf0474933904504ed36ee226865f036a499432891e31cbe36ec70b51e38b26478a8face1f039d446637e8545207a164c22690590306451408a911923ea47849388e6b24fa41128fac1af0992416424b844d1da619448fa8e6b1cbe385c7678dbb848a36ea8fad059030645142c98a0d23c749ac0bf8a8f02d208b28a2c5451ee6411c8e541cf8dfa073c1e483c3228a440e163844d0cbe440c4b289a712fe19441c191c586c639328a2cb6308ab2b9c1c18d22839f1bf40e7845502163f3e7e789732043269c810897e9f9f25ec93644559f9e073c22685450dfa11640d784971ee6472c1eb914512de1152548c0b9244d1156881896512e62a4447586510ffe02ac3c78454a207048c881501d88561f5c1f94fcf8dfa073c4bd844d08b206bc24b9059099240742a18fcf0216047488c86cb0fe23c24952805b23ea0db48e291e2a3eb125c8fa8ed29f9f06bc2649059092e1bf42a2844d1ee6472c4b791451f65073e37e8459039e3f3c8fb87b8a4f3392470486811c8949968148964a4c7045408e8545207a06bc2c992670cbe39ac2fb92810cb21d3492fc64304d947de37e844d06da4a6c8fb896511d6194415b80ab18b547de81491f58ca2381c7248c69048e28346ca5029824640a27e7c7b9089a151426f859f1ee6472c8a285fb0dfa0db41df86a50d2a1a447e7852d0242440a8cfc96512be194493151039a561944814ca852076296a0e7c1cf24bd40764d3897f132248fc4cb41cf8dfa06bc24b844d08b2416426481cf023a44641b68fb3a52e3b4a0e7c1af0992416424b86fd0a8a164c2268f73239625bc2fd91451d9e0fcc00581830fae3b141df80fb039e0c74319829b1da6391e3288e469da72a1452d8a63247e29ca22ccb6313422c14573438d871a4a5408583af037e267c2a1812308b2251487f926d148a1adc1948ab088b30e3422c9295075e06fc22683cb119623341b4811d1df6267c0858ed3066e0f04008859302d60da426f90290dfe168c36d85810c96112c06181c922053b4e8cf86fe871b11640b58369252a045408e810b075e06fc2c984df119a267c2a18123203a0e3493c91f5128a43fc7d98a450d5e1adc7698ab0a03b048c9328b5e88b34a541d781bf089a407422c83c70216047446688cb133e2b8477d919f21be)))) (q (q (ReplayFast.packedGroup 6 0x32167728e2b1cb60bac6db4c798232042c633d15d1c85245e22683f10c661a9c1c3c36d07920efc94d81b518ce245a0fbc26f0096163c2a685b7092e05640aa812905c60e1c5079201085610c40418be703ee05e25b7d23d1d4e170c0d186298ba219648c441f78d4e1bf4226836d07920efc94d81f7122e18a4350897a8c5332e46648681198d07de0da81f6870f05e41378633089a0e1c025854d02b204b40aa86fd06da0f2494d8629012200cc01a89c50d4e319a4e2d15d16a21e8c90e4629889a4a6c1df83c9070e1a9c13786330096055437e807b07e231e448b41f78d4e32140fb426f8096163c2a686fd0b3e3da44e2826f0596022c0a5829900ea045c6fe8f84853317242e986c5246509be4e2804b1ed23d6408b844d04de1a9c2c7854d0b6e1bf40c2815d024204b45b78a0f24023ef43148429053237bc16880d91b2e40cc2e7919d0cb2353c6b084511865365e0d28e249467174c2e783d51ba10a6680781bd05961a9c1e6820f0532113432f8e331b2e19445194fbd825a045c10a8e3da3ba3e125b7c54d02ba04b408b858f16de2e5c7c28ba98b86172c3154b978b8217243154b6f8a9a05740968529022e163c2db821516de37bc1689033079a085c1ea88c909aa0a5c14c849496df08542a6815d025a045c2c782cb043206f42e08f84938b3da408b844d04de1a9c02586fd0b1e15342db859f07920efc94d8177138a052c045808500ea0fc426a8dfd1f9e3ef463c8e3d0b022e5c81486a116de2ea42288bb09f7b0f542248f349c7b15dc71e4e61a2e618aa63ccc790d4249e263ccb212052186c7338e6108a231e24e2cf6902ee11341e4836d0096042c137858f0a9a16dc24b86fd0b3e05740908fbd1ffa480475586cd0c2e403c217c42f12f740a44e2442f8a6a1a842178ea112f64032814c18522d1403e55b8ae722662d8a7fec11709aa37f47fe81bd041e0864307862a9ffb04b429185c10dc23cd422485809f9f48945a84fbd8a9a057409683c920b2232407d8dfd017e3cd27b4c44d04de15340aa90d10102022c0bc86a7089a0db41e4929b1bfa41348ce91df1ac132163538cbb05ea49e23dcc6a703ef2d443508d2e8097163c78691f1022e044c085832b1f961a9c097854d02ba163c2db84970dfa113464281f70f720f0c07c8d5f0096024490082c70cbe45f448b8f01952238cc3288a850706296a3dcc54d0b1e16dc37e91f1190a0cac3dc432382d215e4097832324661f3c79a4a91938a14d4350842f1d421fa48668a909c8745945a841f78a9a163c2db86fd23e23214089812f065605740fb87b89c7b45cc370862a83ef0f0c0fb8d5e990b045c089832b1f961a9c097815d089a0db41e483bf2536357c0e381b5122e3c04215843118cf32147218c6708a238f2642c61d1436194452186a1190a385a780c9170d4e18cc7698d5d1dcb1a84590853f201d3b4e30d861d1471245e3538b5115ce245c5b14dfd8b86172c0d281a30c5608425afc53521291ffe3ff8b4f0a6a2d7c0e783af0d4206fc769810b085e1e8475087630fd24334522832f05964a3c9488dfc9da72d7c0bc4e4985da3b92696c12f1a5a044c0e38d5f864a0c7435e82e69a5b04bc8648f0096bf0f1c3ff86a706da0ebc2268b4f14f21a840df929b0ca2392248bc6a1070638ea45bc3c71d791ffe22681cf023215241c39125241e2f9c2a492090bf604642c991930d4a17547de438782322f9c6fa8ebd006a0f1c0aa426f82322f9c1978155011600d46fa41cf84de1bf40e7826f070e3f3c2c789a70ffe416490088eb132e12dc05c922707063c344bf47ff839e09bc1c389a70d66266c7e789910c3649023c3c65114c50e1e1c382ab0ffe3f3c2c786fd07920f2c16588b70a9648042db8497122e2d7c091903b0d66150c3c34b5f8a8624046af893c922f253c527861d00be34a42188bc2916f11347568633116e1acc48b8d4d147218746944917922e2c842b2c61b20210e1e3ff85431f9e163c37e83870aca0f1c696854b240216dc24b8b5f0d66458c76947878f0e28fc51484410cd2266408587369da725045218b41057a357e30e806a96bf253c52782bd0c3a017c5af8d0e9a5b113404a86331d5a22dc3598d2d1a9a24c451c82bd00be2efa696ca43122e187480848b796ae353459645658dfa1ffc7e7858f0aca22da548c901149e2a4451f48b7870e1bf43ff8fcf089a22dc7568d5f126228e415e8d04870f1bf43ff8fcf0b1e10241c385658a9648042db8497116e0f341b889c509ba16241b88d2d0712048c2b2903b15222b5a2b2c59d1242159449e4eab885610a410c8e47807642ca696c3710246253c5a580b91a0a322c0c68e47053a1cec69687c50cfa3fda4e2c94116ae2a445a048b78dfa11341b4836d25360efc81486511ed23b4c71c43878812048c2a1844d1ffa22dc1e683711abe2cb481d8acf070e2664551810b1389357e6af83d91a49391e1c78abe9abf150c4a08b570d6641bc755838715511ffe1678fcf089a41646af8ead0ffe18cc2a1858f0dfa419c6a68e46a0cf150c5218b2116ae187403284af0d66397c367909f15ba3ece08589989a9b186c1ec8d4c9d5b0fc401c81789c8f391c51c4d5f8ffe113494d836d06d2416431986fd078e3ab46af84c91f651ffe82c84090dfa22dc1e6837122062c8459687ff0712) (q (ReplayFast.packedGroup 6 0x8a636d83570c9219cc114827f09aa24ac225858117122e841d88b9c94eb1b6c360839f0df6036c226867309aa24ac0d7826f0d4e355a4cec7011be2050c53a899d1ddf0cd4769d2391da53b962c789e29da7113432f8d2b1cd319446018a54933b29d40a187011be2389436d839f0d821bec091844d06ba0dac32f899d0ce613544958e3f1aa53926187852c9c7f1944484499d889a1b6c1cf86c10df619940b585430b1e124c337899d0cda0a9653b8b411642194430d84af054926762c7859f09be404c8f48581228a112c08580a7223626747ba925117631dd41dd4a7582861c046f88a75066a2e7e1d18f15156d2e462a28f7294eb050c38086db02d6163c2cf844d0d820e7c37d8e3f06ae192491c8673045209fc32f844b0b02137c3538a7504de2e7c5c8824d176138fe38081430db60e7c36086fb1be205ac091844d06ba0dac71f869d0cde19cc13789490b1e167c26f854523d2404c73581af0b023b1c3618ecf0896042c053911b133a3dd419d877519a6308c69491c3077538fe1ae86db073e1b0437d844d0cde19cc71f8e438cda2d4271fc16b0246163c2cf84df202616048a2844b0216029c88d835b0e5e0b6c3b082fe9c7b0f4c7774e2b89be05ac2c7859f1d92472c93585c707ce176486e86950b020d6c114844a8f270ad4206c36507750d36206851286970c9c1a6834b0b020a7c24482a08e6b03c4395879286b3163c0b586db0b3e137c2c083d5224a0d642a586c1073e112437d8adb06ae192422544ed8b12186c27687351d4214343f48f8e9be3050c6f88e2582d642226f8c14306d629745848651089a197c6f89059124e02ac6174df18e022c240a1836b06ba37c47158baf15ee38944934e2b95ee249c90f8e2a9be31b6c226865f14ba19440b5858f0b3e38f434e8baf1cd6137c80981af15ee3b3c1f985810d86132430d8db30b7a31fc11d844b014e37c271ec44d0cbe2974328816b15ee186c257921f0d922c0c3f487ef202606bc3b087dd228a1b0c346810b18fe091c1804e2b9c4a2c0a48bc7e71f1d1b1626383fd0a96444432742a58882245a0cfc7c520061b4484e84168287050c715924f110e220c37181230a86163c0c28c030cda2a5456e84df0a8a0a944908ae7057e12dc0cf8e1f038e2b3c892844915ae1104362911b0e6e3dd433287751e76296c162924a8d8b167c08586c4854b19b456e8545110e220c09185430b1e113482c8acf035e2b9c6a78419092e132430d8a2915ae0fec8fe810b022a04748a786c30f3241ac6ac87f9016a194433282a514b538ce49882bf165138ae0a1924f1f422bba711c6c107521bea664c61b0d192c3e03080b907f642347874457896e02ac32884568183404406087328287048c2a18cc9158e226444b816320762acc3368b0f15362c0c26f85451c46249c7128af7224a2c2425b844915fe02e492981870a1a1cec7ba87c502861b2c085869d1ee51126360858f0b3e1f441fe84c7027204cc75384490b021bc42464e25824612c470f8b089c4719b458185450a86163c226905915ee06bc5848d4f0832125c264861b14622bfc169844107f647f4085811d229e1b0c3cc8d591a1e19e423a42a585a60ea41524e1fa27237441eb869d1cd537462a180610c36051c78586c89b2f13240d74d4fa4ce3d74763803921e9332652e8cc90ca22c22664cac714ba0d8c1b7844d21dd331e30d8fee98f317b43154c678c3a07aa3a4c7c700861d22601c379024627141da86b70246300c17d82ef2226446a601c6b702463a14724926c973348e452e4b1f8ef60d941d94a9180961c22510c39b054d271635b85430ee21dd43b187c51eea0c1c74282f5028526760e382cd053d25ee30d84af0d15245e34390510fb6143487448b78b86175435247ff8bfa4372370c013039a04e476283268b8f16ec2e346c58a8e3c4c76483e7207a1a942ea8691224a38fc0b48ea7085f04cc77541f79c6e0bdc6cc41cf8b82174c352404b839e1ffc2c781f7078e43dc0fb88b707820f1c1e5832f0096163c2a685b7092e1bf4217810b1eb205443628a0f2402319c4bd85350b121a848b284ef1f762882362c6a70c6627147699221148640a46018e2305de39a2217ce1f03ef163c78681f6870f39143108b1e84df1a845a841f78096163c2a685b7092e1bf42cf844d04de07dc0858119022e245c5079201085e052c212842b08620e1c37086c518f20b1c35381b51e011b861e683711522319a281c61503a50e1e353844d070d10be2c7891703ee045c08c826f0a9a11340ae8fe7025a10bc1e48503239a37bc8194503825a045c71e442f8a9a0574096858f122e480450781f7022e0464137804b0b6e125c37e859f085e140c6f78cc68a071bf4025826f03ee04642cf858f0a9a16dc24b8117122e283c900815d025a10bc353899c885f0484085844d06da4a6c0bb81b5201e140c30b842e8a07148c353844d0d9a140c2dd86e103a616040ee8b2f1436290c3508d7e8d8b1b140bf85790a59245e37e81f7023209bc0258cc9022e245c2c7854d1eb237bc63c8ed30b3e052c319811317311b1689186c5190b16ec9394b9985321a9c64281a31dbe008c2dd85bf009a1b145cc852c99931bf413781f70232045c48b863300963d642c7854d02ba04b46f78c79198e3b4c3538c84998f068c76f85c12065) (ReplayFast.packedGroup 6 0x163c2db863300961c04226812f210a19bc26a82a508fe2d423d0c61b146d11fe5908a4315ba186c15d83a91c1d0a96360839f1dca43643328b51164214fc15243238096024c54887010d8201b4097854d0b1e16dc2cf844d01b613543d0832d16f205640ae852d02260c8c23f85810de63a4c78b47a1889a2a442c780930a9a04bc03690850cde1e842268093152215342c785b700da036c26a804b0e0229d6360839f24f501b60498a910a9a163c2db812f17e2283c337894101262a442a6858f0b6e04bc5f891270cde01b43d0ca4315ba1e845a8406d8096024c54887010d8215342c785b7025e2fc489392010cde125c1cf90d90cca290c5a08b51057201b2513c385237919be025866f0e01289630e8a2c8f430afc63346d386f2049c2f4466f8096139c54880930da62ebc337854d0b1e16dc24b87a1124e13445128fd715311e8602584e71522024c3698baf0cde15342c785b7092e249c26892170f4228962758af68f432bd455c8a2e8da71a84369473587f614da369c093152215342c785b7092e1cd427586d30cde162429a87a109a22a8c91086b706f23b943658a630fe60ad458f47a18a6a245435b8379024e425436587e70fe61d8c3bd83071f220bb44908fc307651cd654880930a9a163c2db866f0da6252426892248da71a840498a910b1e19bc27386a70a9a16dc24b873509d61b4c49892170c661e8451c46d38d8214d42a685b7092e167450791272402240449e877d219a110433287e90752388c86c86d31242058c3d647358a9a2524268921716522ae4524466f89ce012c3378baf0e6913ae2c483d90c3613aa187c441061d1cd639a866f01b62a442c485350b1e012c0c28b091536487c35b8af70d9648043f48aff246e1e3c220845717311cd602584e71522024c3378baf0d4e1b04097854d0b1e16dc2cf8d2f065a1cd23d0c61d1ab91cd65c18b091462487c30e8af708463572337c6a10cde29d439a834b15291cd60498a750cde2a442c484e70a9a163c2db859f009605ac36d86a71a5e2e0c1998581087e2adc39a921f098e2a8a39acab7154e0afc05c8d150e6a0b1452a466f8d42139c54880930d4e1b04097854d0b1e16dc2cf804b089a34bc5c1832d0a5a19bc3d086331aba2894310861b0696289a512c34b144a187456547a187f2162429a854d0b6e125c900842502ae042c27790950f42144449d87951e5e1efc56b466f97061b0406d816b0db60e7c2c090d9091211fc64a866f06d60b648a84a7586f2049c35b85350b12425453a86ca80db187405c806c973f19bc2c04b9d8d420d2a5c4c61d037d06061b5818095b71b041cf90d894eb1f9c3f987630ef60c1c17683b494df17dc1f744eb8a7e13aa529c12f065a056a4fac54f023244949078be707a23a9c72049ad8d422d3a4cec37913e91e9615f861b03d50d2e0b1837506be0d2c2848f1a893f110405c830e86970dd40b1835f1d1a3c6c1a58774889314d4875409380962a440a18229012623ac4d082bf0e0211244cd8589093e265c22080b90e6a259415f86c3247225fa39ac4b701561cd422b449f91d60afc25b87a512fe1b6c33992391c4625944b980ab0ca2127a3d2c2bf03d61b0c30d80b51faa2642224c7010452050c049844911d626844cb80b9057e1134361897f2472259432f80ab0ca230ba361c16306ea0d7c8f644498a8a137c38082290286024c47589a1057e20e441d86c3224a11244b98379024e0ee47e0924d0ee615642b0897f0f1e48e422b89648d871c041148143012623ac4d082bf1322186c0f5897f0db619cc71183a312e60cd478a4093828641644c889a1095e186c361869d0a7e08a42c7913d0a8a1c046cb81af1cd6265c1eb844107f6105c0cf8eb70eea1e643f784770ff23e3c05a86650d6e25cc71183a90afe1b6c049897f01f20dd44ce44eb89d61e947508eb70fd23b42361c14320b226444d084af0c3614fc114858f089a487c364899b0fce1fbc3f985450e02365c0d787951d6e1dec6a7899708820fec7f884770ff247f402d80b50cca047436189ad06e20dd41bc897f12e61b0486c49ad933a25fc77283a312ca1944733499d86be0ecc15580fa92f7187436447878d6e0de44d686ca8cdf1b6c56d83570c97192c225466d857e0eea24fc379024e45821a5c51121b50c3e24f84768453260c0a1c701028637c41148eef1be20c3c11482bf0246050c38086db02d6163c360839f0df6199491c867306960eec1acc35d02fd0d2e25b87710eee24ec3ca87dd214648c453942299be20c3c380822902860d2c19a923907460d640558c6306f22ada1accc0314a50d2e36d844d0d820e7c37d8665247219bc3398e4306b20d742a5816b0246150c2c7859f09be40f42c0843f0896006c715810b223606bc7ba84970eea1cdc1dd82b314dd0c3e0a18df10e0208a43c39059089a0c3c19a9239074639a432f8e3906f22452187c78720b21b6c091844d0d820e7c37d8665247219bc339865f1c7e0d2c1878358869719b44a0430f8a9605ac2c7859f09be40f42c0844b0036029c715835b0216446c0d78d2b0e66125c187830d0fba44741a54787a0b22522324c61b1fed08a63808df10286267411483351da62e7a114c0db0db605ac2c7859f089a1b041cf86fb0cca29d425b82bf04520d741b583bb0eee1f744bd87870d11))) (q (q (ReplayFast.packedGroup 6 0x10342c681af0a8a125c267890f0eea01b4490864512fd1036567924f13210c8e569832302c60dd41a58ab306be01b434e86a1154a3c6c3ba8b330d8204bc28887c5035e39ac75a8f8f083e2c5a1c3c0570cde26542a68b3b235216342db84c315ce25245a3816306ea01b405c90e50ee10c8e569924f1325015e36d8af5081a153420c8789235216342db84970986015c35384830646186c24983710c120afc1c383b90d421dd43e286c88c1314fc2ce8941122a24f426e86b7024e1cd2249c3230c3618242498775057e1f141c386a10d91120e1cf86c121b21994342861b0f721a844a08b41057e0fec05c84828d0b2c84350877d1a5e0cb451c40578db6015c191890f0eea18241b88fc30771182630d8493057e3cec1dc837922e22952249c53f0b3a245449e86b706f2049c1fd8b7f0a6d0c8e719893116360c8c551405789be168c1cf86c1025e43642968665091618442028057064a0cb479984930c36243c56544938c6624c458d8a39017218746494419881a153457a866f08322ccc35385350d422e0c2c785b7092e182426884c712723f0c59880b909261e1c55246099a5e2c5c30d8d5d0f721b243198203154a1f9c3f98ce10d6e0de409387630ef60ed417583068833153426f81af0b16125c20c84d1098e24e459882bf0172124c3698aa48927168c1cf86c1025e449c86c852d147a19941fc861d09071a2c3ce847a8833125c26f8b170c36243c39d87db08322a942a9844b82c2390220cc497073e1b0424190d909aa199490b868b057628f2206caf5075e106422586a7081a0cd469786a1227a300c554440d88321e2457a844b0f5e1a9c36d839f0d8243643328737081a186c24988b3057e12f46868d511a4e0824319449395ea1b6c20c878908961a9c1cf86c121b2199439b840d0c3616341d78685094618243508493168118266978d5d067618241048c791a2a1a0c6b046859aa2349c319820d0412040a206c7af13222c8435081111aae3fb47ba87130eea1fcc8b886c914c61a1420647378f5e125c26784c30e6e186c45982bf0d161f843ed87e31e121f143bd86c907760bec7f6913c9167250458f88ea8e6f1ebc4c8893116362c8409186a102223ca42aa8736889716343c481af092e133c261844b1166300c4758991161e265a459caa3122a25cc322c1231c3d112e0d784970a8a1b6c2d1839f0d824364332844b0c36243c3ed8fc30d15112e26f899112622c6c2a1816b16ba05ea20ccaf50db6168c33789930246150c6018aa5073e1b0486c866508322c5c4598b330d4e1a840888f29170632ac2c1816b139648042c08645089522ce45988b509be06bc2c5849709a2131c49c8b311c5605ac5aec10b0b0210fc39b441998062a942a1861b08322ccc58fc6a102224a2c36444198c36048c0d785450b16106424b8a3d1c3e243c49c87db09921a2c59882ab056a0fec8358a6b016a087c89a4af58cde26542a68b3b0f1246a42c685b7092e130c5948949168e02e45878ab715ea137c353826f17052c3e05c853f0d6e0de4093912f03192bd659485a3073e1b0409790d90a5a122c308840519161f3c1968bb700c629224cac66f16761e244ca81af0d4e1ebc5a889a1165204447f6872f0e263a843f9826f1aae13c420786c8932b125c26784c3129226845948b4702462c3a2f4c54d0b1a16dc2618be7023240f493083eb07da171c93586a5232217a4210c5d5084241340968eb4931b25ec15d89899fba1fca3d3c3bb0ef61e9a473c6c11b8d239647284ab097a2622472c8e50946239a474c98d132a12944744acb8fb61a2a548c50920fd290648782bf1761120e2d186c1025e4364241852c946f0eec4cec90f0ee92476816911a921f186c29f87c5033e14347c74905875e1c223dccd2f1aba0cb4319466f809607ae1d780938b4e1c22036c3751d19012e0498a910a9a07ac08c844d17ce163c2db8f730bf640740ab812f0d3a01b4025866f241a05ac5848ac715ee186c36487e70ec62d7454d466f8a9a04642268be70b1e16dc7b985fb203a0f4489285e98a9a055c09685e887cf186c72f41eb809601b43378b0280db01b4548858f0126153422681eb07ce04647b9920d210a05e434e816102d604841ae8f1b06961e861bc8a9488ff0b4c10980fb051e09c21f3c1eb00da19bc0498a910a9a163c2db849708fe13243d083e713c62c8430d922287cf29dc15a865116420f9c55447a18cde2d4223fc1eb00961c04036866f16a20e1c15f847f0f410f9e35b853f198d0e1e5908aa90a7e186c35b899c83d707ac0498a910a9a163c1c3912517ce04647b9919307ce43442f4c6a50baa41321c3ca910b1e4804507806d0cde2d442f48387057e1e864878ab3123917a6337804b15221c042c78a0f00da2d4423f9201070d11fe15f82b5247224121c3caa916822504191c379024e02e42f441eb80da19bc049804b089a0ccc0f58633006a0c8c3d08d2886471a9c520826f070d00d65f38df5023200d40aa41eb809601b41998093152215342c785b7141e07ac5f38119085605520f5c04b00da0ccc380866f0f72290c15d861d1a0a0a940f58adc854b48e416c406d889a2a442c780930a9a04bc03690850cde0c8c152921712810a96191844d1522163c049854d025e01b4842866f0b6e0a942648940854b01b40498a910a9a) (ReplayFast.packedGroup 6 0x14442b0856308fa3e5437645cd8b9a0b9a2eec0250bba114420983da82a7013c029852d02a60cd2851cd0507923482660ccc119860be46575007a00e05ea530c37502c614ec1a9900b1f7a24ec0778a60a13f058c1ba818a8a170df42854ed39d323b4c14d829d0649142e7a0893b0a153c063ca893b1e0135fe3cd850508f515562d785b10aaa35fa3d5d18306691ce63d58738891315f4244469b8d7a1a6a58ec53b1639427629991f8a12b14fc8745085893a43ca840c4ab216941fe1e9918ea0e3150c87f4f7f8a7e3dfa837c54321013bee0c18efaa0d714d48834d299a5211a2833c50d0dd941460b18f4112761b548ed415f824e057a6bfc5091afd411e2ac85ae9aff02e46bf8478a05319cc8074eff817212a481485af06e21edc37d893b0f2a199477f4995932a1f0a804cf9d201140fe2548fe68a17062c0c685630a1540be25d9198a05312a42d78fe70f6d40467f38770a01f0e8c86c46eb92763d0437486eb0ac647622cbc37d0ee21de42cb8f411eb645dc285500d84e63b841364c3b849e30ea804c7b70b5d3ffe010800f023d3de67bc8e7c9ffb17cc73c4fef89ca138c1724e278dd614348f746678e5a3dd449d87bb1c4e1564805415f8d72057a002c66700093f9e3ca893b017206340c5850f207d3f7625f8fdc82b7022c0ad4fdd9e8a16c27edc7bb1eea3f527ebc54f2189056e2a786cd02b53f5629d8fec9f9f1a749308bae9f9b0de41dc4fc189c2443a7dec123249912862508a729f771a845a04fa9897e16c27c2c37d07693dce75385809ed30d8c56346a98b82174c3544f338f9e0242797c6a1202906060b581809e53048c88d4f1d8d422aa278dc2b30572286a5f0c5a11f992a7e25d806117c128d605c90a48ffb14ec30d8e1f09721eec51a87fc819f033c54f40598a4e016277fceff0952428a780c0b91e0136ee15b8dba9e2b1b045a94f01a1463bfe287847a9ddf165432b82770bfe11ba772c6731da7110c26090d28f6704443d94ed1888202e48554e91943e187455b4dcf8d42443478e879c9b5f15ec7114c0d981a36bc0ec8dce9d1b0b345c14e7f859241c227dc53b0b0a1a8427d4bd58d422f522d5c5ab1e3a25ea372c51b215915768028e7e8a2712bc3ef866908820fec3cc86e50aba144a734c58502221a8492e421597520852733cf0902160512721d0591c8513f62a490d109fa0fb40114a21838e2882722c4970201390e267913b0afa2c7a27cc03909f107360e680589c5709546884e1f897216c2707c5ff07e937c619a8d22976328547f6855924a91dbe3b7874e94570dd45154b078c36402227fc4fd208e13fa367c03703690d36091853f0b3a1acc923837d02be1f9c396900b0aba1b3c787834d0e752b4626290c0941f049c1bc818c87d3153c08d83e8930f06a40d2832688ef03ec08180b5092e11da3d8c5350d423ea23d5c37d0f61160e1ba837d15a110360258986870f14ec1bc9129081a0bbc1c344498352069c1a84435806e4112114c0570452260c2248b03161210d457b8b0723522ec457e443580ae1eac54d8449160608a44c18b07141e160c5d78434960f015c3d58a9b0d6e11245818f1f160d1eae02b8449160608a44c1870923522bf42c48b090f562bdc5d8cbaf243d1eae0978b030a6a021c2a7912702ae28c45d7810b09f7187427d44498452015c4c184490b4e46a40258afc889308a402b8983160e152444b88990b261b0c90489f5210a2bf434e8af7025e161c2568bb1153510d604384d10a6a13742a6859d024e1adc3d586cb0c2e11243f383d70f520fe421a46d18bee17d47ae431f828a3f6c7f8422980ae024c58382290f122bdc584861b1efa1514581854302462ebc088831f0da135fe3cf8741030d353e07d805b1fe108a602b813d01262c1c1148afc9a5317dc32d4cc78a861b4a517c61b0c4228ba63cc5c50cb5319e32d8d7e974305ac5d046c790021f143634c038c860d3a5d8c6b700d92e861b4913a973b16542be902f1d4d2e662be817e97073fd407d4b7f8c9a3704121824f1ba52de60918e91030d2d760298efe89db12bc2764b1fa17e11a2587c379024e3f0257ac4cf035d2b2e1048d42947717040114a358216453a4cac77b076d22a60b188a8920b3f8c1dd48b3857e02e41ba91ec87d30fa43eb914900791f8e39f81888933126486147b99e9e388a3d2c1c70d820ea4192479d8c421b223c3c3e117cd1cde546906c8e6b0ebc3804057875e015c38046d38d6e14da361ce410a9204645f3816902ce0fb40118fb9219d1ab61f085471c7a01cc21a468587c23c4483184188cdf18cc72246458c8a2c543108a3a8c8b187430d8a348c13163426191ff0d5917a626185b6892713440d7448382ba056419281d1237110be1068d50883344942179248870f1adc09383070ed23d6c7908386881b40543f387f112763d6c1c3c5530ab216b2191c16b2275015e02b890480db14ec8aa40578cde015c1c383230f121634206854d235216dc24b84c30832186c03686a709061e9456e8ad70d422c3c3dc8a94890725045ce892080db015c1c3866f06461e2420691a90b1a15342db84c30832125c487877500da248456b8b0f0bd110665678e3312622c6c05c86c2881b1e24206853f0c361064241834b0d9225fc56e87f102223ffa241c6a1227a493c56e44198f12)) (q (ReplayFast.packedGroup 6 0x42b467281f100a20a6c14b81cb0dca32fc06c90d90df60dbc00e81b31e8502ce2d182130432333c028814d05e618549018d0280031a9c2268da118ba38545fe80250002384c23083f51c2e17fc6c482550166179a041c04d0f1a132c91784c3235215342c7815721a205ec529812902d205ac7e582e3191201dc041881f123e244c27e82dd0d4e36846ff4083810623dc47988f111ea0b7457140839046245449084fd0f62250203bcc1f01ba2efa026c6fd009a0ccc682404d8dfa15340268fe9022e01dc0da81130346020c38d8e3d013208bc770874d0376343c60f8bbf1a16344401284510bba1c8405840838dfa15340268fe9022e01dc09781130b1e020c6f78a3b1dbe16fc0bf8ec10752239a041c6fd0a9a01347f4811700ee3b7c2dd812f02321a9c3c681772132020c5ba8091033a3452041c04d0f1a153426480fb21c6020a03bc54d00ee020e5ba809080ef153437e804d1fd204643538077010605dc84c8d15218a04bc08b878d033a46a426480fb00a6122c2028adb0b9632141b79033014209c20cec51f0d82168c6d08c1f177e037464480530916121406c861501420ea415040838a9a013437e8fe902321a9c68a8d0705f2333a03bc54d0dfa01347f481170b1e1e343c48077218a1b0409785a316ea05fc048842302d2100481985c3034a069c2e881dd04da196485940778a9a1bf40268fe902321a9c68a854d009a1bf47f4811920b22dd404884010f1a107c09786c10b46108c0bb9099098e044c2c78da1183e343c6858ccf177e177c1e7819d03ce037464480d90142028c677858104761bc4749802f1a26340c3a186030c761a3c2dc404d8b1e3284085817b0a9a3284085878d009a10ac78986a7010601dc21286fd0af205a40b581671476024419982e3021632ec1788cae8123168c70d404d8f1a024407a804d1911062e025864481233284085817906ba163c0bd816502c248b43c6845900b6125c37e8d0f0c6a013464480471f9602442438e230066333c0c586fb066643220c5cc8906e20a5c8f6818b19ca1cf40ed872901e623f2026cca10216163c0bd816702d6013421086a71a2a341418582f51a050136650810b245a1e34153858f02f615e42a685a30df634140a786730ce20132153c0b5054d10862c7878d0a9a04649308b010fae37d42e3869109861082650cca121e7054468242a78dee1b0437a82a69f97027c0b280d89947328c6674f33848635c263cc5bb18f1328e677823b183d184e651905c809b013429642a78df60a9c30991ba9b4325343508940975f2ebc586404d884a013420244218b1e15345f3903d16021f5c2104d83825a41325f8c26f16c1046e0978bf11f96046486d811b065a3ccc0ab4d758d663eda660c05711dd06460c892849527153490b46c78d8e2af45498dd48d8f360c6d082371ae917ae35986c70fed07de66085eb03ed362e17c8d8aa1df0bbc71b4e199b220bcc70c50e983fe1d4a4e3c3fb094a02e44e3507789563c0273ac26522f9179e2f382551ce9416e2c789da8bd316342f45043872a0f323b6c6d507020b743b68ff89c030f1c1df83c91c01176682d85d8a07314ac0cb91e70df538861d690348f1b153482145978ee2165c3c68f410a0e41da1cec39d2069369609b8e809b1f0e9c8744cf7872a40d2662c12d00ee3a9239fc73f207132fe8f28d20997b348465282fb1a5d32ce17882f519c132c61a28d31067e0d1c67a45c58b8a18ba1a2c33f068a33da656ccad1c4232f417c82eb197d32b66568cb11b4a0bd46c64cb185da0bec6c74cad995a32c41778cb2997b388465e82f31989388617e82f705e23882070c0e1183d3e4e7c99184a167286c85991d71f27465412b82411869000e0e18003043901fe2a08f9280e7040c080817f02f201fc039919a8d5b13348928f1107c2418c08a86ad2491425e1b689da82df133c0b7913b02f215f401c84689c870e1484b416f95ea390a0b6c12b02ba05bc07a816d032543b665290eb9eb2345a874c13701ae0662756c44d09ce0f647568bc8818f132406350e5a4c22f9c2fd81190b2615240aa901d035d436e2a489f50d86486a869c3a72069433e08c913e91ff0afc02b88fe86170c2c17150c3893a489a860c2e31eb204240ab50bf822e044c7fa4f9587123e5238dc74d1dbe17cc21c40f1a31603c2000c5e10826000438d83da8383086c3aa81c0a033007400d80111df528ee0d18a3b1dbd046e2a4811b20311a5e0958696a16b058c093837f031d42ce8c28275143542b62f087c707b61e043a54d659aca0a4c1364d65806e3b8414982729877359461d4b9f8db6168c5cf441b8a12143c20d4aad955a08b27b9d2010c6538de70e929d1c6d14960aa815d022e148c292812d1ee542ae2d281651f81429608b8178a0f314ec2d84f258f2a3d0423c4e7786563f2a1ded0351cee0ef4792504783ca39d20efcd811b26077c6b34caf995e0bd46cc419782ca065a6b2d0471aca091488c4d65a08e316c1288d64a08f094c12a824918b130ee8238c3b186e095c6b24c3b849a30ea823cd871886092c6d046158c2a43b27cac2c706ce0f32376c587096a16ba355c4df09c61aaa2b1c1650ac30da40bf448f8d821bea23cc47b08f2143483c40c7818e47ec2b4856d091e14a40c9455589523c043db90470aa911f60c6818b0a1e) (ReplayFast.packedGroup 6 0x14fc4458af3007b2f9c08c842107da360c0ab40018f1a125c37e858f000200f405682b901a6053c02642b9807a1bf42d382ad8f123884151cb0d019b033457e40d3815a00f4000878d092e1bf42c780d3029f130c710814f16110a362cc86b7024e40543f387950f52156c934414f93d62c340a78927242a0af45184191a12a1e620a7c14f13c6297415b8926829f16747e7814f12322b045618a870a7e186c05c83fb0d6e049c80a85370fce156c878414f95662a6a069c0ad007a1bf42a6858f0f1a135405f8b0d007a1bf457e85a70dfa00f4066c04b13d502fe2d18165206a04ac0c980cd0dee034c9198f3502f502ce7e785a315f6012c4f4901702ca40d4095819321322b1490686f303222a6416e86a71fde2e4a056c03d0dfa15342c7878d2352416402680b30107020c586409ba0b246a42c7854d02323904210817902d63fa417d836e810708a44f5404d801a222444a888d112237d43ea888e807b02b401e85c30346069c2e8804d235219641388868809b00f40008083057e207402b8e21101500f67108001007a020c15f80ad0a9a163c2d3804d013602a6660890681370afc04d9239242a02fc0548920817f015c47840a9904623e402587b1127225045f3811907da43840bd409b857e2532041ce2100cf2d8402b8a10807b02b437e854d0b1e1e348d49059099202cc01e82ad13c6026c03388490452234a033c06f0f1a03d403d80850a9a168c905814f02963cd411080a90aea020c2d186c10752019a04dc0fb0572030c05f92151fd2431479a403d8a9a163c37e8001015a1e34059803d01364944042905501f602fc8198f35051a422c0bc403d8a9a1bf42d1803d242a1b0486283a900ce03ec85f8fe880cf04bc2c789e30f1a132482c854d00f603d4037920b029e044c0a88f351abe088430a8575015100f600082bb0b4e15342c786fd235241643c680b30b4600f4042842100f603d40378067029e41340a58f35044202a42ba80838a060a8c37c829e807b41648d4854d0b4e03ec06180bf007a3fa408c8f3500cf020c42e88630faa217a01ec58f20b246a42a685a705f600f4819808300ce08a446e40679082212c3ea8842807b41648d4800f022e06c401e83ef14de019a17dd2611bea4524933904f08fd0ae650880fb016a08a459c8ae5168a2c9c55a90b508820fec8418476855b29ec02b89b8854f277416e89c88167168c0b290351f6a1bcc7e040ad9c42000415682b3056a08bc37e858f0b4602cc02080ad051a05ec089817f1ea63f047fa80fb010a0202146c11702f502b6117816b06de42940b3816b02d202b40a7c16902ce02ee7dc8b828167211c4688229103102b611780170b82173c8c986a9012e471c0de8c668137219c02b883c8103291c02b89ae809b013404088ed057e26ba040c8ff00ae291a026c2bb057201064a3805711ed006e57c804b13cd000600d90f30001006e2a6804d0002006c042808b010201d437e858f0f1a168c0bd817902d60dbc020904d247a170c0d281a30ba237f4138814f0cb2130c7e58e4b0dee0a7a020c6a70ba63b0404b8cb91bfe382410082f11b11006e04584208003013437e854d0b1e000400d903d0232498458090d102f605e493385d502d63a9c1b7914907d209c48278213051a0a44185401b800201343c686fd0a9a169c710801b0082132490b80b3175e0ccc0ce8b3d15762d245958b5506f211041fd84770f2e1e7c750877b213a0bec1d940678be211fa020c01b009a1a9c00081d50f1a04f42d384d508e60a9c64480771b4231745fe809b004a010403387150e2e1c9438f80bb015a02bc117804b0cbe251c3288e1686670674350804b16650c2e8659114854f1a9c68a878d0036000426a830b07fe17c42f980d5009a1534000801b0f1a135424382a716ea1214240922f0b1e00f408b919b06663a6a01ec03d20990ffe026854d0002006c3c684d5090e0a9c5ba8485245e168c1f7862b22e604b41998155209a080c01e4333825a484c79a430b803600043c684d5090e01342a68d1317e20a9c242922f0b1e343c33b8d110cbe29bc18581b104d605e40bf80d523350c2e109805124263cd401e9032854f1a9c68a8097a33a2372041c89b1142012c41f401b9c421e3482c84c7054e322400d8017003a036200dc04d1c4241643c684c7054e32245ba80010b1e025c09685a301b23f2c041801b02f61b6436b814d0c4e3aac6bb40978a9a013482c8b750f1a131c71086a700021bf42c785a302ae045c08982a71912025c2bd857f0dde1b6c749817f1d36108c1b783ff22963d0c0d98d151a060bcc66742a78d4e01dc6d08d14812f2dd42d180830022005404b840103921aec37b86f524060a843258e9b02d605dc153918d0c4e2ab40d98212854f1a9c2de822302a706f469e408381b23f2c75d4001809a1bf42a6858f0f1a168c265922f0002059481a812b032605ec84c86f70de6057408b811324662dd40a9874680031e3426580010106413c9304083810602ce3538d1481071e3426191a9009a125c37e8baf1b4248540ce80831e3a3f347dd83792021020e55d8b4906f23f9c7ec4001809a1e34265922f098646a422681d50dfa153409e8083022e044c08c800100ee32243538d15175e343c5ba8c1f01662efa0ceca1302531a8450340b3804a02cc7078d0b0826))))) (q (q (q (ReplayFast.packedGroup 6 0x121612b824319e9120e93586608903120460e8231183112061238235199911fe1198c1c88f311cc23ac22f0cbd11ce229845788ae093c1218cee88af33fc11a8d1088a7307c61782371839030609185430c3612f403080c100fd07460e886148837106c03f4445824a271221fc12520090bfe1ba816305fd10961be86ea88471d04403873d0f3602e43348478884341b40bd44179a120f246984405818a40aa200cadf0a590c9619586c106490ffe02d8ea4877b164c08c854907790fa62d28f8305310f5e33c868117590d6674583a50db640e2199cfe3027d0c762c5920086171634261846881e303c42d742ff8222285217ec1230ff50bee000870085770da482d403d807a4982156c595212d0a966ec815c851b1b0c4fa8df4841716544f1419b8b2a2e6423741778352069418e415782e21b6c1d283568007181c31d800282970824317411b8bda1962069c3ad01ae1bec2bd857f092a14a40cd40b1965e190c782822c80d7135c2c884d8809b12ac035401b8c72179c04e8ef6800302c4040804d003600043c6894d01a6130c01e8b491c42284c05c8c95050e0a2c6a4837906ea2aec56d8aea81a7153404080b100360004155858f0f1a034c7108a1281a7236c46e85a301a62bac1af837502c61cfc55d86c1075235245c0811b0d4d034e59e8b6102d648e432f8e4115021a9c059c6511ac102c6040804d0036000437e869d24c22fc405880b3202e0a940ce9239167a197c54083a3242a194455d83791a8902ce34e92610166006c040869d24c22bac1af80b1009a368400082ab0f1a034c1ba8163098e0edc3f18773024e3a8459e8b2b16aa2aec84e83d9242a0ea417e8d3f0e9a335a058c04d0a9a1a749308da10102006c00082ab0dfa163c3c684cb098638840ce80b102d6034e0a5835f15d502c60bd8359022e1a749308da111ba0aac24b85a302961b6c15280b1074648540a681570b0210fc222845b08ba111c79a80d300ea05740fd83bb0c021dc47d1879521b214b433283f908ea2d220a5caeb06ea058c8f680b9169102fe6a286771a8d02c61058632810302b405f808102ca00f4930819d016100f63c684cb0a9a1a9c0e78119007a175458040b18a9a006c056878d0b1e1bf4000804d017e132c261814b01020594134857f016205dc1b7830b1aba0b1431a40b182f2045c0588633172e082a058c0b1142109a61af89e08163396c30d89f6810315343c6858f0dfa000402680bf098605ec05684cb02960204058420b97520824105815d0a4a111c6ec40b182321a9c710828d05b218cc31a822f02fe0994134825d033a32046db8e731be600a431c809d01621c7410e428d858a08561b7817e829705ac80b82a5242a3904353817b033a052c0abc3a30db614847f790d904fe0d6a0a5c16b0db60e8c0a6810b0b463f0480b84970b0210fc222845b08ba111c0bf835d01a6052c10481fb0c023e8c86c852d0cca09fc1fc835b05b60bfc3af87610f2a1fa423a86c913e2186c500414d8352069c1ad414b8226045c0ae80752421034e08b814d029608546ec40bf815a020471089fe815b015c00d408180021bf404081190a9a11345f3858f0f1a49842fd901d1fd205ec14681788137138c17340818f1a020426385a7009615342c7809b017e27dc50387d51421026e46a88a30faa230a040c5a700961134026801b0dfa1e3426a808101360c0c35b9229015a388450340ad821602b4059ce21033902b62c48b5e8137169c025809b156e3d7c508409b8b4e012c04d8a071ebe2aa204dc54d00360134040844d0f1a13542d3804b0b1238843508535092e168c4e686c1224e26cc1d4877d12f619943f486fb1d4215dc277852d0216109470540818b4e012c095812f139a04ac2d3804b0b1e284450386b7025604842c488f9140611048b28fb702161f9c3f487630f1e3a2422b89e1030226ea026c01b00021e3424b86fd0a9a169c07b80f92352416426490af009a0484097809b010208a40568229142208a4503822913ee0ccc27540ad93de27e44fd89fd138614fc30d83fb0b32137436940818a9a1bf404d858f0f1a125c000801b01f246a482c84c901ee42bc0268b3d025e04b415580810216045c46e8b2b11b62d54753909d02fe0d743d34081855605e41ae8b6116922cac5aa8a131576110429983d907f616241bc83b30ee21dcc3ba87950f1e400c24c84530cee105a026d21b02ae042c0268b61167a2d245958b5507f614cc2c4879121390136114804d13fe27dc3ea8a06809b27f44f98a0504de1e8c55c86b70102485c4e4401b80021e3437e801b01ee42bc041401b8b4e1bf4156854d0dfa034c3c684970b1e169c05684d5009a02fc58680b305f60aec08c801a85771bf43c68497161a169c17d80d30576006e00d84eb15f90c2e31982090416055217dcaf10096279215dc54d0b1e1bf40008421241a05e47f4828d82d60b141b740ad8dfa02b4586403d8a9a00f2069c69d24c22eba056c54d0dfa1e3426188970002163c0568b09112e125c06982ab242a0aec1468afe857728bc512428d8d8248548628fcf092e168c36487e90fde3a843ee868d0d1619343328e230aee15ec916811b08de042c1eb828d09e2250215cc12f09050a3657b8a31219a053e75c8fe081a73f3c54d892715ee2bfc1fd828d1c4227aa056c54d0a6a) (q (ReplayFast.packedGroup 6 0xcac0c88a790a52298c29c806f14d612b41ec9053221a042c54087bb02aa42e4801805b083a286a037c4e70846297401a8a55065614a4531819114f22a0403781550216045c6c28ad1094101be0c88a7910d621a4037808500f6286c82b8a7d021613ea01aca810a52298c27e89bb084629740c88a7910d621a42ad8a77051a1b0c85283c70069156e49f87b114d62e8452d45298a52042c2118a5d0a9e021c29b8a55032229e443489f514ee2a0435086b720d514de19590d68a53021c27e89bb08462974434815506562a0452a89f502f229dc1b487b114b513f6211869714b9108e27e83af203e26ec1148a8083230bec37e8a8514fa2a043598529121202a425e861b0b4e1e347d689bb009629ac2618a730846064451a452994fa46a45358a8101521f5453b81af0dfa1324542908514e5056653c853b219e29dc0ac86a114d63dc42ca8fb28a0726ec53c85330452140c5d08a6b096629f20d0c1230ab906264848965137621ac43483af0e12169c2cf852914c6012c5358fa1150a06241bc8a7d14aa2b6c36086650ce629cc2558f010e5a3ca42658685034114ce48489bb12ca14cc3848529015114ce48489bb0a6629e429b84bf14f914de299850314f114ce4b286fd01522a1403086b30aca29f2294c0c114f9140e4b285430b621eec7ba90651faa450453b44fd875e0bec53c836f10d221ac27e89bb216e05e227eca5b10d621a41ba84fd14aa04bc86d835f1e9229da27eca5b02c60dd41d7886b10d2102c53b828d06de060a245c4ab0a0512160638f7d015229cc3ef8a6a831b3d043ca86690956389a0c4ca6302462424242893b031206348e08161016a02e452d8a730ce60ff474b849514f21c242b4853d0cce3fb41b48f3e890b24243db80a914f239f453e447d9cee056653b8a810b4e24fc53186ed0f6e24ec25a85870a9e0854542847d1ed626ec2428a55065639dc0ac8a770216361454044858f761f143db893b2152296c8678a77150214c4797447d8a5604bc0958a55137642a452d86db201e3bfc88242158dc61bfa054c0a900022a140548a6308fa2974294858f24024164242858f042a26ea242c78d092e29f4484850314e511f6294878d092e163c90090590f12169c24584fd1f5626ec242847d084622a452b804b14b111f623e8a64890b00042428a6c89fb169c27e8fad11dd14a60b5858f0a3e158452e451f875e0bea281c37d070113f6481804b120d122e2d38a7b14ce012c7d689b8890b00042d38a831f5a012c4de447d8b4e29c47d6804b136d08560b28214832704ac0628192870319a421180b908f90aee22283b88153298c4b28a7d057641643c4865f090a240c71f8a5d01523e0c1c044858f12152c2c7920114d6121452e8a73091629547c189bb02862a02245c2bf0b1e16dc24b83b90ee21dd47f389bb02ca2a047ba8125123912163c4858f14d629742cf85a706e212145428a81009626ec0b28f5f032e065452a85230a560dcc52d86db23ce4362242c37b06fa29541cacf8313750e0619a8d2a8577298c24286fd0f123d2c1c08a6914a2258c5368125057644cc52b4381890a1bf42c78f4b24022a145408a7d14e60aec1c090c3016a0e540cb448593761e2453585a700962a0223cc0b9094a0fec091908d00fd115e252908688a70b7470e42d79a2e3e64690408985ae02220f2cdc503ca36fa1c0ca550702296a1e7c3951f01074618a831703a1071602f816316f106860888a76805b12140d0802d05ca34920d0c02d038a090c11b8503045e30646148e9d1d8500b60e28243046e140c117802d1832307c8748c2c805b071412182370a0608bc0168413034230641e781b500662eca1e7c1fb04022efa186c5491eb9068622b802d08260c340e282371a0a39d45e1402d838a090c11b8c1f038a0c3423c84850bca0f3c1218639034219341178453036a39d4619803717663054016877f0f0a3b5c3e687c718360a1461886770c06188c34f85b8890b0714121850318310f760f083dc88f30714121850308f2009c60c848b046e07f4242448b846e122c5df4479838a08dc28184790c0a156c23c86050a52140c23c86050c0614ca23cc1c5046e140c28f855b0a3e14a428184790a3e321c1418cca88f3075427e85e5038a090c11b8503163214dc3e5878107b6113423c8c1b03de306229bc1d50bca189433b85370ab7333c67281f11a0914de294853399960a1466f452983f607bc67344fd8bca1d2c27e874e8a3f07541ee81c5046e140c242848b03fa081c22b448b999e0804682448597722efc0fd8bc287bb181420980270bca42b43e3865123590c363268484805b00b41ee42e5845e191a0e2c503199a14a424585290a06333411781c521d233f20e2c503199a08bc367851f177a140c666822f1d8633e464f8c1d0bba1dfc76b81b500163b6c0db8d010b7e33cc17a8cf105ca0c0c1868ce3008618140f081c48a531934239451f8a06333428f820119e5147e11780330369140e11e82551839115e669823d19e5114e1178edb08a6115c0fd8d2b048633ca229c45303f6308a27ec7810f6a0f6c3288624890b12146128c1d048230ba278c20702a20cea277c033181d13ae0838ec102f5138e2718ccd04a233d2271c23f04763352241c22f0905126667e823f1a6d122e0fd8cf2890b121467f823f1a71) (ReplayFast.packedGroup 6 0x36430d8d5b192619a405c882481e7169c02588a7113647cc40188050f363c84849882f23521e3440a849714690316452889901e6031428588dc818b163c85580c506a503ce45d83fb00022e5c2cc800f002e023c0798f8309420eb47408121107614a440f881b1282203c30d832c8a5301845e68bc706e62adc30d887686a71bcc0cb40f3800222ec25088c11076214c4118f550e7a1ca4091816306ea129403080b9138e0d4c84380f30cfa234a285c22910a5054e2e0800f02a507162a181c48a07151c81e44fda396283473544a18a8a40f216dc4ab0a7e186c1fd82da868b34c41a28d1a8933058c8ad42f185e232ec1798cae89230f441ea85951ad9121671b8d8b1c3111f63a088070e7a1e6c334838320ce11ea233c37708971b5433486e8884b0f441ea859508cd0fa62a6812b07d10bc665d8cc305e23662211d1d71f2510762d281372465102e24b91d111390ffe1238c6a872b1264616430987f6439a16dd0811fe10aee06f8bb28573315c61c82311895064615f837b031a3f620c4c37b0575056621d843707ca38f2065c3fb094619a42af9072818f018430d84bd1f1e1fbc3f88eb71e12106a01ac03512ca05645428a810d66031c52d8885031226ea063c19114ba0da40658a791502056454286b3006a25940638a551e7226ec091907514ee162c87b419195020564542803512ca06247d089ba8313031c7c18a5482b32a040638a55006a25941d48da51376056452e924f14b608a40c4415981961bf453c40cb818e29540658a5b15020e540ac8a5d006a259453082291211032e0ac8a5d006a259429e85a7018e29541cd8a810a062abc8d2890914e612a42d887c301961dec1ae83bb057e29f2065c0350b4e2a0428180c714aa3f4406889651cd229dc43588690196492443a41598b4e031c52a80351e96056452d85031501056601a8965018e29547a589bb024614f40b18159150a0e4c53e8191091e0ae43398a73094e16c43db87bb12763dd40c380b5059e03ec02d8146857319944848555220906460ac8a85018e29547a589bb0322298c53e8163006a259409185a70af61bc415c89091cfa1edc49d818721f602d45398e9909210ae60c88a630afe15ac434886b150200d44b282b924b63a0c53586ad14ed0ae60638a551e9626ec01a896502461eec7ba891c8323101c0638a5502b22a141c98f4b1376058c01a8965024614f453e8e1f09721edc3dd893b0f8a400c7ba8187016a0644484806121f629cc1848a1b03d7025430f86331799064654082cf018e295453e8393006a2594800861b14360c246a78a7282b3031c52a8f4b137600d44b2812320762a02063ca81006a25940ac8a790a7a031c4dd850314b6058c854837f21be3db439d893b0cce102c34e810b0f8a1edc8308a771d923fdc2d8841514c5056606389bb02b202a454082290d6e1bf45428a7d1f3a245a0acca81018e26ec01a8ab30a66296a063c03503d629e418182b9066a259454085430d6e0494054819116f62ddc0ac80c70fce3e9453942b9806a25940f58a79024a2a0435b907514ee15142c590050f321bf40548a8514fa121488b890883d70ffc01a8965024a05940f58371032a147429e8a8114fa3c7c20e8a77057216c20f5c3ff006a259409281eb14ba14f453e841d0b621edc3b18091060e296c16d838b06d23f1c2b1441d897e12cc25384b9121229ac5398f8914c50ffe35b8a80865b13746634325875a2aba15cc7bb0b2640120c8c03512ca2a0448480a9222e29f20acca810d6e3e3c53e4091824a3a1a01ac15914aa02440c88a791d060ae454287b71e823fe452d80350cc626ea15cc0351c4226ea0acc035137640d401a83a7137500d6048819114f23a0c3dd87c50a6200d452a8f2f150100d60c8803512120cb415c8a5b064a056454043258122064453c803512123a0c3e1877b0f6e297453a8a8506fa142c21280b50cca0ee41558a211e350ae6048819114f23a0c15c8a5d06ea0d7c7a342b9865a064453c80910b0a00d44848f27150a19cc1d486c10df615ec90a8a1b025e11f4195832514d63b4c53e82b9143218cc15e85191a1e0a0c24a432d825e02440c88a79006a242474187c30e561eec80187b70b0a29cc254903f01720cb452d8f2706ea2a1452e92150656286c5408a7d1fc20af453183ff01e50cb601a8909032229e453985550cca024474187b709521e5449d8adb150a28d453e4091806a24240c88a7914ee137c2a4841d1376108c53584b50dda1edc49d87950942296c1968a73207e02e4220926907f2433c52e8a0f06fa29540488a84865b064453c8035121210744dd842314d61bb43db8a77065a298c2a484df08962a147ce8a55025e1f4435e854902322c02225ca77089600d4484841d1376064453c842314d61bb43db893b14ee15241968a6307fa137c0488a550942296c2a990cf14b912860c88a79006a242420e89bb084629ac37687b70f2a24ec25a858714ee0cb4531854909be058c79390a91da22a1452a8a7307fa0242211ca77065a1e1c531441d80de29da196c0351212064453c902f24c21a743dd90030f8a064453c8539065a2a04930869d023240547e48a54865b2a0401a8909032229e425d85391efe405450d832d14a901be0b28e40806b108c52e803514aa01bc73b8a7680df108c52e803514aa))) (q (q (ReplayFast.packedGroup 6 0x121470c8e36890b43bc242449b8c7602748d8875504390ae615c849b1b0208d46b9449b848e08ec6e944818902328a248c37d0b2d122601390ac8867150454f41418a82050220ec247208d102e24886ac87ef09843f243e98c7a3d821dbcd6f01010e662ba848884c7098c60140a7814e192a1c9ce6d0101067e29f819e8717166c289431f8a820c7a1c0c53509d90d4e24e923e867f12dc6dd43398a7a2ec2196c8e511d10c4e29c8e1e85ff14f47f642f186fa289a174c2bf0fc60edc2848fdc82570afc58783b90ab21de47ad912a817b04ac8cb80bc85b71b7434d42ad8b2a164c1fb41e58492093c60c41df83ca0ab40ef41e583ca359a156c1d703b63812068c1a71e620ab48e3801701a210f20cac5a50b02148c0ca42ad834e002400e80a1087906de0db81b50b7a0024116429999da0a0e14186790cfa3562141cd110cee343a0e7c5bf2035034e745852b1ecd031633980d2812308b401640818122073c5d080c5039e020446e8283053244fc81e810b0a8e227445a883b0b0e3f6c81b429991ba0a0c06288bb233a231445a883b09361eca141c28301020cb446e40c5850623340e790cf11ba0a0c06288c9081248ac58e919d055a102c20e87bb0f8a0a6436440c5839e02040c288dd1176007400b80d91046174c2e090cf0d46467406242ad9742073a141c1cf06d238920a0c4a50281024644c808100ae2372040c0910102221a049c4e11465020604988cd10a60204141851d02e2003c010858f207a3aca141cf6f10a50206429866310a6024c46e809110fe02041f440cb8f322004065409390a6024c67b8091055a0a0c416887d1e9621bc8a991ab10250a0e7a8851d207a0e2c4c5901f1e720ab400b800f011e169c46e88bb0b92170416d82cb05060b1c31888650532136418981b918190b6e3d58f8a855b0ab446e850323390ab6281883b118a23747a58e830f761f14742887a839f0244443419189560e020c5c61f1fe1054e1e883d5099e163423440ad8db6168c1ea84e102d643e2048c09111b9025e36a907c8123235c05688bb05b6024425390790f6e24ec854887a81230ba415688bb05b6129c0568191031641e43db893b107622ec253816301220f442e785c1024647040c38371016a0bc4269865902a60db48ef81cf1ac2119c04b4153867a468c00785d30042170419482e71dbe073c488815285e3173c2e082f10cba477c6a942f185aa0402174c2ad11760b6c25380ad0322062c0c2801d002e036426b8c9101720ba440442ad91760b6c25380ad0322062c04882ad10760ba625390790f6e24ec24c8822855b41e43db893b21521ef43ee833d0ba600842488db5172e1934156868d05560bc417488291a3a470419f8bed06da34da178c491172e0cf42e9802105e20f1c1e08d371a860b9c19f8d1c85e31bfc5f6839312490b6e0c888cc855b186c45242998532186c31088608533227c30e885a8323062c04884a1067a003c2e980210b820b9c3548fff012e347c6558cb31a5e102476f418b815a02441e885c90b822f9c0c888c9065e18b491586a90532169c2a68f7d012e062c6ae429987a22f9c048819111920cbc915832b015a22ec46688c50f622adc42b8871094e373a0c8c0ad030a22ec00e801701b20f445f386a9012e208c062c0b9192902b6048833d09c202b42cf858f10a61bf416d40ad90a602447a580ad018a1bfc1cc903d0322102493f85d30b821a8c19e802105d2003c1b681bd1ffe0bc20c8c5c10b9218b404886ff03220e647b580c5067a00842e98f4b05d20ebc1e8800f002e0a6404686cd09b2109449582ad1cca39bc714833f23be0db472a42ad8c8a2e2483f4299a35602420c8c5cf0b821964156865a818b45e404840ad99ee024604988dd018a226445d80910322036c14c81850172427c3a0880723e602b417f8fd7119d02b605c909f0e82201c8f98789009622bc59f82bf015a3ef4418429981223e0c42941918122024c46e80c5053206444228f5f0e0d06462198f8d1019024604988dd018a226445d809103220a660258299102e124445642998866208a0c8c19115662ada0c8c0b9213e24ec3b882bf1f9a21ea048c87b0126237406288990d6e0dcc0c88849118e05942a5858f053220d42a181251f2e1d8c04841919132031446e80930a160dcc45d819108f60afc3ba87c51eea0d4c466854b05321e24380858f2156173c2e086f10de619646918d09017e2b2c19c435387a20f4c42288550a9600044138ff706a64182285c8230866233223dc2bf077110768b3910d11550c4e25484a710350bfe06283130a8e22f444c883311ba150c17f88448627226440b88dd1176007400b89cf119e168c360841d2466211406c83750172322c1898c8e853316940959035075a0a62233c547228d0d4e02d907a865b012c45640c5818a1c22079c125198d03162cf833d09c2163c06280f305b7059451940f3818a169c44c88bb01e6212446988d923e6012c40288af1e42424c41a91a91152206a079c0c5113222ec07988a111be212c1fd84a308ce19a440188050f363c8423d87df212602e445888372352207a079c5cf0b92031433a8b97113222ec079883f10aa128c30d91f30cd248fc40088031ce22104801879b0fba133c16d880c81e722642e785c9018a19d45cb88bb01e608a445d801d002e) (ReplayFast.packedGroup 6 0x1bae1238cd48dd331846c8823b1bc11a1669c868519a91b96368863e8dbb093c61142af835a0abc66746d9927a05b449846d793ee05b450146d3934219444c946cda27a268a365cda318ee08ec6f6415f870a057a338c54d0a6e016c8f8810b129a46a482c8a93167a2cac5b0867114991b1e36388fd00ca248a363c06100be28b2361c0c70a223742113c6df044d053e0a7879c82db1acc30d816c8cd71a845b24607856a3f920e1c60703861dbc3354669846a30922c8c69d0b21112e334844a8d7b128c66446b98e224052356c6b70bc72624365419f833e1dd2113c22706ad15be030806312b9006e11e801a883b178c20e43998ade0e6223ec4071d59116636a847c83f307e422c4143827a050a15dc8210189038e0608ace80ef44b403b80e305751aa64c0837512b51a8e05a830e8d3f3c444fb44fd8abe39821acc64709f905c60b883588d372cac7888b3c8d2f2aec1bc8a128d230f4c1ea84948d1f017c5e1412b86f204aa2cec59d0069176636f85d88d1b137c3688ed48c7f18fc32d468b81023fd2342c25518491a060b883a1228519c630f916e887b194459e4199920a4532062c3ad018a3cc4040843c818b0eb406280d70a560662333c67301023d3a331c9e106e62732293c73122990f8e2a584cb087610dc29383e31e9e403a330c61d1fd61444922465d825a0572329c6811aa1192e32880348b3b19445a842d185a23ec2291c61b1f4d12a61b9835f05ba12a41d943cf8a760f3a284d1091f51141e82887b71f5214242838fd28953148c1a44391872244aa253c0e91a09063625486b906f606345a186690f6e200c6bf8fa881e30adc0784495892a0202249c4430ce6426c807444b894e3c92202c655044609ca1e7cfa9077b3d1423d4391857e26521c5c2bf1fbd0bbe1778a4c86a70d4c1c58d9f04ae31021c5c25304aa31ca1a9cc7f1b66094472c418b84ee09b4368927682db425406540bd8b161514827855f0b39025e0d784c90dfa2bd4249809716562d945b08b3d169202f44d1854102da2aec35c835282db05b42028a1282db06bc24b849316562d842648b490dfa2d9457a8b3d0fbe1e6480189a302da29343cd880303164964575418b8706112a0b6c54100ca062a05ec09716c21bf45b28af5167a06bc2648b4909262cac0b683b70a8a02f45098e431cee2aea04bc4930b16151437e81af092e132404b8f0d0c950d4e092838a812f1bf457a85a7012e2d8c59d83911ef62adc202835287232bd404b8b3b0b4e26841de83538096284204bc6fd15ea124c0d784c9076e05b404b8353167e169c02591ab142d0d4e30d853f1cbe0f3c1a94097835e132424b86fd15ea124c2d38b2d162e2c6c334809708824814401850f0f3644cc64e8aa3016a0e4402589f682db170c45b859c817b02f41e0816c86a727fc1a98a028c972bbc5678ae715ae243c06546458a8a499c368859c8c6b16345f046318ba2170c32d462b8352068c65644ad895a46622d0c0810b423f02313c32f2171142e02186050e3104ee084813a8a07104c012424187a60f54246808084671b1c2818241046609346bd42419b0e09046b845038d8e2af4129923a846f140c11b8627046a142a313c2371bd6092c6294237849a093c11b8c4c8563189c1584615856e428a21ed0bb08790ac630a8d80836b06b41588d8080f706d4367807a8b9700b467f41e58b96079466e8247185d172e6678e2b183d08c611885ca83e708d465b4033806607cc0da44ed996a379417a8dda849313b412445cb8b9618ac12a8f328c5730dc11e8c488c4f47546b982371b2918962de85bf1eca08b2311c1f50ea518568e98dd28c0717fc23091a08c0305ac1ab45f19772076c5dd45918b2218ca2efc6d70d221bea177ca490c3628e2176c2d705da179c76c85f085db177c16bcd211a2e0b5c17682ef194a10d469745fb86a23bcc1ab45f19a42334c17b8ca48bcf348486a8d2e8bbf159c65e8ec5001641122b3c037020e16fc76f4345868a32c42b3834119e101ee03d815483c738140f18d9281cb03942c445dd865e45fc0aa435b8db60d6a2e5c2311b0e375c11d8c5a87b717941ed87830ca517268768cd305e634ba2ddc34f254516e67048d8105e637da2d7c137074e42f22cece6b0fea2e422cbc905028d0f6e2f2802b07b5039607280e701de2eda072cbbf01ca32222c4cd0d179603a461544ef8bf2099c277846104ce3b3476181ff0875161e11d823f170d00960f080250e9115ee0168c2f19fe08ec66e45758be607fc316426b8bf209ac73c41f783ee041c242456799623462272c4e517d1159671d83c71c9d158e19487a48ac304443508cc28abf17c42f78f5c8abb14ec2988b548ab7284425e89f68aab2adc25f891489cb13946e545538a8a2b2229cc3750f4114ce55b876515cd14a6694865e8a471dac3b844e583ce35a204dc4e5013508462c2806c83bf08440ef8a1a8a2f15e42b3817e8377080c0dd4515880e0252244c4130911144e28a85168a1708cc63a45038a06142c624824118b1142e12b82431ba9140e62d8dd7047e3832276cb7f1b8208d46f1424996fe381a118c231048e093c11a8d7a84630924621823118a5092611b8249186912ee25d84bf1629138626f8b0a89af165458f44a5894a12dc259892c894b24a425f8b12893b1f147ba9000890b)) (q (ReplayFast.packedGroup 6 0xdb41ae80350c2a114a0b8d0a302e22f0a132c4bd0c3601843878f8e84bb0a544c5420f8432083c214860f12650956267810282e30adc0b841df816a124a0ccc9d1138105c603080a8829b0594098c58f02f5038e0b29099066a163c1b586db014e034c74583a50b4205340ca878901c604d4098898b088e0a6c145802302f600dc107863303bd043e0b5858f088617a430487010de2144a086c6e30e01035e2558fe6816f0e8c1ad40ada176035c45c401b8a3e163c1d780ad00360dac01a873501c6029a00dc0ad00361cd47af8aeb15760dcc059c3af1ebe0eb46f840ad815a006c5b087351426493c575816b06d600d43c987710eea1ddc7ba87dd0166253482c8b2b0a82409c7f68b550216404c57a91448167284c091807f165602cc5a4864f0c2e0cfc7728b3c8167284c25590771fce199456d8696815b006c4d1405d8a86224a00dc3af0e0202b402e83250035029e0b286db074a034c0ca8399032d006e1d7805d1ebe0cd40b2835d0766150c2c7859f014e137c0b8801b02f6042c0cc401b875e167c2c784df02e20dbc0b2841b0a9644943468bc31a560aec15f805f1a0a09741328c2319e6006c66940a79ebe150c0b2835d205a09ba02ec35d0766106c2c783af00ba416411489ff13ee12bc3ea8a070a8a365c4878a030f321f6c22083fb08ee0aac164864b0d7901761ae83b30836001402e836b006a197c16d854506b20f8c47c89f700c2095202ec58f0b4e0314366845b057e15144fb855b146d00161ae83b30836163c2cf854b240216dc059800502d61b6c1b5868d09c200d41ac80a70af5001624b854b0a86163c2d380c5057e0eec3b887750f2a1f147ba843f08b6214442689ff14062734360845d0d3a178c3648a9120de143435a86b10c323c3c087810d061e1fe402e80b7000911762a58b91228e042c20f8fe502423ad222dc04b1e322b4a059c35d0766106c35386cd06d600d432f83e313fe04a405943e39f8605ac2a1812307c6042c7f2441b8b1e167c2d38b3b065a3d7c55b86b7024a458c5a884df02e22b9c1b98e890ec63f121d9c5a71342067c183832511d50c1e7af89730d6e0ebc19a89930b1e167c15f84b70836137c0b8897f194e0dcc1d9877b0a8a1dc43ba879f0ec6243c18389910242143c9008eaf0d46265a20dc6a7227a266c5cd853502e21ae41b9897e87c7150c2cf85a70096048c78c893915a60afc06086db07463f9458b8111166613847648b010d2a177c1ad8673014d0cb6508804b1675067e4c9804b12b103f630d8061097a106a062c72511f102b639a858d075e167c1ae80c502d61b6c1b5803501c602b426f854506b2138431a8f7d0f1206bc22e845b1eba1a7407e85430af6067c12a81e504fe0acc0308adb0d5a2a8a0cfc949126224f43c9861b09460fec0cf40fd93422644475832d133a3cea071c6db02d616341d28f5f0e3a065c0ca80d3066a117414a828b049102b6056878901c60b6c7be84cf01fa146c081828b201d0b6e3d782db05660eec3ba87c51eea0f8c29380c11e5204445904527833a281c088906e87c728448138b5085b723e44a089490246044430340e38d4e268441c899b227a0ad43c985350d5a1dd44b987c505b61b2430b861b07c62642062c7350b1a0ebc1ae87310a8a3df407181651ebe1e240bd833502160474062854303332f0c61188bf0332149c07483731241031641c80c481c71cc42a28f7d0b1a0d743c481af0bd2125c39f80e31e32284447c8a4113ed1cfe4d0897f12b223ac4cb81631165038e57389e101c62482398c7350b1a0d7439881651ebe1e240bd87af021609ba229c6a7122a368422989208e7b1a9c89e8ca71c3909be1d783350d4e34bc1378f1d227a066429382bf06e22abc6d04731875e0dbc1ae83af06961b3411484cf14220674081898d05a626ca366c5430d9a3c64508819d140e23e408882bf1fca14442f146cd95ce27844908add02460afc0888fe4869725fc4ac86cd06951cae7c68a948e4b23ac78c89208e3b163c740851d0b6d103e2a181230b2d09565e78bb904aa2eca18bc40f0e390c5618a8316847708ec5da410982120b8a38ece55180e104c728423b97e608ec5ee471b8022448238cc96f227600c426a458796e2161c5b647179b3e31cc11d8de88e23138c612452b8e222f120e1c6370385016629580588e23309406e8c8c8ccf01243e445d3978a30940758d34894b15b486343d38ba60f5433383d2882312f4252440f881e394c20a8c04881f103c2088c088df31b3c0bc44e58df21392383c25518d91be637c81db03c22f7237ccd9f181207646e545a59cae367412a8c708b3b167459944018b4a1002363cadf1d5d11be01d846e8d530284238c0d908e23b72274c0ed179513560b3811e88e3013c06c400388e2000a24ac40709a90f4e1e9849487e7101c1f94029847600a427444bb82a2379a25cc4291d9d0c5e18b852c896712cc25ac4b5097512ce25c84b3125d15a62b48b98897324dc25c8928881b10344aa42d9845e0b622c1c4af12691036206898e8adf0e140c8406580ca160c2b78377136a23ec02f86a88adf274c2b788f28b071b1c4a940658df228ac2c1837d00ca1aa237cc6c7130a0e0c4bb455b8ab623e237bc9e11ff2273220bc2b70706105a379c5bf1e051bbe6808d15046a30ca376c02d1a71) (ReplayFast.packedGroup 6 0x243c14187990ff10316353819d131a34bc6ae820d1365029e5b08229142201062c7805b02ca023c1b8812f076900160548001000a23ac1ae801b00b602a400080a7008200144a688f9018a3f0c2074005814e02a400085a7021a001407ec19f1345001602082bf014e02a400d805b06ba19b43ba87771eea1ca409f810b022200145098b55249e01ec2a28b0115d62d2435d9028800b0d74020801b00b602a405382bf0cda1dd47ba9003021a000420780fd000a27da086c10d00820afc05380a90002006c02d835d12b2268c1dd87770e5201ec4cb84c3021e06bc1a5410f807a043a086c041014e006c02d835d0cda1dd47ba813f022219b43ba8f75027e042c80187c5021a284c5aa81231e2201fc595410d857e103c07e869f0a4d01060538041015200044d080a70036016c1ae8a1116c2493c2078ae705660dac01a40a7815200042c7801b01261e24086813511d602a400d858f0002024c3c4810d026a029c7af805b122a24844a6812506e6150c7c8814d1cce1da209ac16506ba04d40008307134504d62c7801b00b60d74336812f8eea3dd4803410d815200042c7801b01261e2400089a108362d82084d0250afa2e7400684d6819b00f408640a9807a1c02049c1650126005c210409382ca108438d8007002a011c363407b89563c8a024c5e90f122bfc57b853f0c36115a01ec5a706ba0efc1e386fd06d201245b08b6315ce166c359803d1342150c7bd915f156e0cb45088789026a0e0c09187f716522d1c5ca8308807b2d8c57386d516c2169c2a6878d206a00f41968a1117e22d4426787890bd214cc29a894916522d1c2f5814f1a5a0bba024c36d06d21bf41e383c9077e006c1ae804915de2d9401a807b134e18544a79059012e023c5968b570d4e285c3ea87b10ac22cfc55f803122b20c847be407b96ca2bbc2d3878d206a00f450b8b570d4e012c33587b1167e2afc267878923e204bc4a78b2d02260adc30d8d5f03f2385201ec03d21c901261b683c707920efc00d804920b2025c353808f006a024c03d87af06d20c041b4835d0d42063c2b2407b86da00d400d8049078e0f2404291a900f64a6c0f2409386da00d400d83bf0092023c04b905901b60da41e383c906ba2bac5958b551426058c1c1876d157619c44d1812301264a6c82f8b3d087a398a049caeb0706416459584cf026a04045a480b509460552047c19701ea1c72024c36d06d21bf41e383c9077e006c1ae8035012602a4066929b011e1a9c0b68f4b1d021c740248109086249e439e86a1226e3c720b6c16d0d4230040c7c2bb1c1103362c7859f0f12012406682af02db2b744cd8b05140d03363c4804909ce033435387370ac1033629a8789031d02a657589a31ef62aec7a580cc81270f1c1df85a7206a02a4049816d21ca2ccc0258a0682db15343c4803d0bd22c840b68b40812702a43c683bf206a0db401a83690dfa0f1c1e4801b0b4e139c353809325361a8415c843124f10ae6350853505b6012c15c8ad285b727fc90f89f68573012c72f861b162d024e2a687890bd2024c15b86a11c221b5c1c18acf02da2b5a054c3bf206a0db401a836915d6253450982b707063802047c58f0b3e137c2a281af06b2023c203842b015239ac93586930b7608c2157c54506b2023a024c58f02ca3a040248420854f0adc6d0408f8fae137c04a808f10e6012427e42878ce636bc246418f932225fc1f38958826b17a430485190a36147487e8eb081c72c1455f40cd96c22bac4a68a13082e2d92049c6d9129d006e06681350126006c1928082819b033409a8f5f0002024c00d8a9b01c60cd456382dd21d60532066c09300362c2409a80010126006c2d38b0d13d6249c4c180cd0f12063c57b81af04df2ebc36140bf817e350a124c28f03b9083e2bc8b5c836b342461380e9178d06664d591b7144506560b882871786308c06e8c8a831f1e2426184cf15ee2bfc23c892682e32f0c2538c2281a303444f68a9c82bb137c372415582c611640c7413581261c02068c2f10331024e2c7859f077e0da41e483c70dfa0db40aa817102ca3a04049813502ba0d640ca8b91023a034415c803482e30efc1e483c70dfa05541b6836902e2025c1ac820f036a29fc4a582af149506d622a8a1082e30efc1e483c70dfa05540aec6a717e234ba0aac36d06d2163c0ae84a102aa3d2c740813502e206560cb8165116e1a4c7d79249014606520b8c3591722042c2e4415586d20db40ae820f06b2025c0aa835d049205c44b381b512c109261b4836d02ba025c1ac820f06ba09240b8c035036a05c4480424982aa0da41538d22841f0d640d7854509be163c2cf820f0432157c73586a524d61a4c82786f30b76101c12480a882bb05540ae91ab02aa057482c86a706d209bc3d782db16ae0c065038add07ce2c8216dc36d006a41641b4835d0d42159470482bb165a1f5412a8b3e85771a841ae8d750fd21d84153811107fe0c02153c97f07062562137c36d006a0da45098b6515d60e0c700810318c6133c127929b1c7105761b6835d0d4e0574697913d02e236820aec94d02e2268a0aac36906ba153481a853702aa430408c86a702ba2adc5f885651c3a0a9c1bf838515d105760aa83690a9a05740968113022e0db41378f7d01f64a6c01a82490142471a137c155023215341b485372182)))) (q (q (q (ReplayFast.packedGroup 6 0x2ee0ab80c516c502e64f080c515cd0176036807d00c60ca40aa805d136628a4091903b0dfa293a02ec06d00fa018c2a1858f02aa01fc02f80bb0172281c5088129022225ec3f487f11d423c2402e814513fe14443c480bd84ca27da05cc3290246055c0e280b9018e187415e9071017a3dcc7dd40c78dfa2d8a062c1231fd61ccc3a8805f0c3a0af483881ed05f204ba05dcadd13c22b9c350928880ff055449088f91292187472f86fd129d018e194832b12be23ac4d082bd0c3a169c0cf8789132202543198063017501f6062807d00da0ca41b6815500fe25145058b59148a012c091861d057a031c59b407f80fe23e450889b31cfa05b43dd85111d4501fe2c981231bde01fc81d813d1292235446b8b630866168c3608b29083205e209ec1232076058c2c987fd027a39f43db87bb12763dd4805818721f63fac1b880b5147e293c51c8e991e2904f62c98823104224c44a791250b461b0409984191dd63b2a03fc921145201fc57340c580fa164c036832906560db40aa88eb12be267c4bf883912b2268441d85070c3a0af44d380bd1bde168c36080c4818f02f42c89070818b073c319854708322c0203ec06d06520cac353807d018a25144d68a0b16b24a2452240c5818a39a450340c5824639a44a08a4316a201fe7f58f771cf901f6475895f227a063c4d0406d82aa01b40a8807d00fe25bc04b810b15d62aec4d18a131eda2d6a03fc07d157601f40a8806d02aa45d406286fd018e01fc071ca1320822d9203fc91f15ca277c57683851f3a06443968ad500fe0c7456640c78dfa25f44ab90411349031603e8a1302aa01b403e89a322ea05445ad8aeb129a3db4854810b0e7624ec7ba87b700fe16a434d407d82aa01b406282d506da054480c8097253e25bc08a8337021601f443d90551df501f60c180e300fa4154908407d80fa3db47ab88cd018d01f62c98ae115ce221c3fe909100fa2b3c7a68ad281c725644bf883b1eae031e03e8aaa818b05440368155018a2adc09e86fd035e125c0cb89cd0b4e012c071890b152e2a2c3598789018e2a220cbc5450b4e164c4b4895112ea012c3fb896d10021e24487896a827b03144e6815500da031455b897302a2164c091891515622a542838e7d0ffa058c55f87b70f762a8c49d8f75072e061c24c82ff016a2a9c0858e99027a2d4a062c15102aa031437e8197024a06844f09133142d068637e85450b2605547cd81a115dd065e03689590dfa01b40aa9020818b031450580c502aa2d32062c19702a2164c0e688f9142239f488b87bb018a27da0e6c59302aa2acc4908ae71cfa445c3dd80c5159d065e0368155133e256429d88eb134214244bf415180da1eaa039c595099a01ca05dc3cb17f501b61b68ebd065e0db40aa806d0b1e00046f783c1079607340a8896f214a0edc94f8113017505460a8819715760b74526894d16c2455c15e8dfa839b3d6456c82e2832f065c74889cd15522afc29a8e5e832f06040948a072262285a0c0c1270f6244cc5ab415195d61a9c54a8a2912422b9c4f08add15de0af435083851c2101b6197836d02aa060403682d512de429494f810b0226054480680fb0206028405a8497032e073446e80ba839b36145548f57140d065e0cb88810175065e6c28adc830305545708b5b1562282c3d88b4e80db0cbc0c0806d1576284c2ae894d0a122d82036c1971e3a155450f8aa90b0a01b20cbc6b7156623e40948a11140e12fc108418182aa0604575418f857a0f2c68a418182aa2a5419781550d6e28a4490816d15cd05d645b862a82db14ec30e8ffb1f51055e84981231e7901b603686b702ae2ada09ac175003204d20aac38906ce087c84782c702aa0604806803704d9055e29d8f1d0b550556204859313c5054e04080c90b820f4a0a7ce91157503c625f80f0825f0f1c097414d9aca03ea09ec51b0d762b2209ac2250bf504be1e58d0681a7034c12e81568243036c208410f82720732086c0050e1104260f0850a81eb001468340f389de391a068c45107b503362c58552818b151c21f40bd8796343a049c37d012502a6117848125420792053c3c90901024e3b8849112763d042ac85570dcd023e1b983b4810728444e6864913ed012631e848e80831abc79b403d856a0bf200dc73901a1001600d803d000a02a4000898280370104002858f007a006c02d8b0915fa012482c8af7095e023c2a28d970fae06bc27f8aff01ea042c58680830c363abc090831e811f2bf4584905915ee2c0c3ea8b0c8093001401e804115fa04f42c7801b00b6169c586870105463d7c0498a9b0a961adc2db842b22c62c0c71a8e6b02161a740534041800a00f400d804120b22bd42678153011e00c4568905916121c0457b8b03161a020c57f83fb0c3613747af859901e62a6a020c01b027a0104002803d00b62c2449389eb0f122bdc0918b0d0092151413740b389322c4403d40418b1e1e240494005807a010400282fb12b2015c4d140a7824a150c0a28f0b2029023e81281090afa001c26b4005800a0c940544041811e010400d803d000a0d74053905900b6284c5958123249e1504575836b006a0ad42cb408f803600140478371027a02cc02080cd16c9010600d803d000a0d7405390590b1e08a402089f70c3603142a28d9715ea19140d780bd140627fc24b80f907f6) (ReplayFast.packedGroup 6 0x17c5ee4085834e06a41a8804d006a068c6ee8d8d010a06b41658858822703c4026803506c60d1c1e58e2c81e3013401a8363034e0f2c6f04085834606a46fc4081a2e200d2010c00f034e447a00ec2511af1005e0078627010a044c08b8e8c801f02042508709001e020425088cc801f020481e8547009a229400784ad17da22d2007c081207a151c45283d117ce20ec28e88dd001e008400e80170f6e1eec3e280f110f63d2c908849d10ca0ca409e856311c504f682891c9110d03c6040903d0a8e22941e88be71076237432488d681070f240a84081810217042e7813d0cb102060418393010203c45cb408181060e4c2e080810d8a22940418393116a0f4446e88c51a9a235a09ec13d010503c62e085cf0cb2020c002808107aa131c74a824105160a540a240838e12233437f804d006a173c2e0865b0106208c07880ab1b6a22d2078c8c511ae01342e785c10cb6161446e80350102208c15b84bf221a1ef43ee8157084a13044528b070cca1a4405a80f082af013401a82b70b9e170432d91df18b60f2c634415582ca05320a9c2c90069054602681e50069053e1c58e7c829b00148444147a47200d20a2c23704e600d209ec08107a20f54185413199ea19a4683412d8afa15b4265846881fb09d42118034811f0dcc04782dd0ee21de43b58f5b01fa16b2094c05d01f504860c1828c823f024c7c241058a6216141de85ac81fb15642ab834881c726c477d40d3874a034a064c58f000a05ba063c0c704a6094461740c79832095c66e40c585e6334a05ecc1f184a091460c40498b460574368857f0092196a05dc0a70e21025e27191870e2101361b6804c80bb0324345404d8176013402e896f05aa4a7c1db858f02fe15f42bf80bd020a416404b83cd023e00dc018891104aa053493a8218817b163c2a68f870a4902ee02e82d5009a0e341e640838bae054a036c06d096624b42c1894280ff15243a69149208a0c3203ec55702bd01b625a8121164612c459a405d80ba0db403f405d81c6017455d806d018e01742d386fd157e27340258b05154a082c54a406d80ba0db4063858f1bde013455d887b10f225cc036854d00fa3cd408c86a71e3a331403a814f0cdd01f68d3812d02610176071804d018e017437e8f950175017603e80c70b1e169c1b686b7018a1bf402e80bd065a03f40418a1713ee1f9c1328f410216266437b40fd8096445c58b40bd8a861adc105913b02f2058408580fd017a284207ed069142a0dfc577405d809a163c2d3878924020cb407e8f9500ba278207ec04b167e15bc59840c580fa031c2d388f91292012c49c87890416031449889210a46253a03ec36d018e163c6f7804d00fa236c46e8b61134601b42a6878d02520a9424b90e5167a016c5aa80fd198a04b403a8b2b234e293430f810b1e5903f679a813080fb031c026807d1422256409489ff21ca281c09e89f7033a487a03ec04d018e169c025807d028a1b8c0a380fd21ca06045694147818e169c025814500fa049c094913312fd051606385a7028a03f40008b3e828b031c37e8129134d04c609881751d4d04f6026836d0b1e37bc9008cc5010204f479a85c30346069c314413d80da0db45b7813082530db40638789009a01b42a685e901020b1c0bc81190d4e44ec0b3820b05c615f4777929f07ea3a9c0cd80751dc21212071c36d009a0b1c82140c78dfe0316026836d05a201f41b6804d05d902ee57580e3157502e609a86df02e6008c1aa82e1044d01d603a865c80ff0134937407d809a3e52039c6db02e60d5a036c36d2149018e282814680bb3dec50b404d809a01741b6804d1e9645ac3d5405d878240d2026c15500da0cac194804d00ba163c5098aeb16c2268c5268063129a017c15e80b3169248040f58b2a80c70db42c782d512de025c82c929f02fe3ffc54686331d4e12ec01b80fb049209b202ec04d00da0ca41958a1316b62d844d18a4d0a7a05545758163024601744a682d512de042c17f872d1eea24ec3dd81870b6202d4722405d8a7a017c7718e7c809b01fc026896f02160b541b6929f00da0ca4195815500ba26cc5228a2912be2924432812305fe40ec7ba8e69149e1eec52185a30d820c4c80c84191471017603f804d12de042c16a836d253e01b419585170652055402e8593030640640bf900d00c615cc2bf807d122219341c786ff0d82123c0a98665052a19cc77d80fb0202016c3e784970a5e02e40398a1116522d1c0918621063d02e64d08991132e1874343870d1fe1017603f804d12de042c036832b075e017405c80c5017606fc59d40c59416012c59b40bb89f6281c92b8b328173267c4d084fb133501fe026896f05aa0db494f806d06520cac2d380970b1e41647ff8a8d02fe18cc75384bb04aa00dc07d826d051e077451e804b136501ce30e807280fb0454194874d208a28ec2b391470272146c1c78dc680e7150c326838f0dfe123c332829501f6040402d84970d0e1f843ed8f090f8a3fcc0a240638b264a7c205854703161d34822846680bb0cac4b78a8d1ffe0b541b6929f0a2e0ca489d871900e615cc75381030aa218cc01b84c503a20772026c06d00fa018c19481550dfa01344d98a29160a293a026c07d00ba0f2c37e806d00c6150c194832b02aa01fc02f80b90176284450b861d057a0134501831d2061)) (q (ReplayFast.packedGroup 6 0x8e61af897e8463017c05940ed929a23ac11880ed1eaa1cec3b383730f1508c648a8f8d11f2493c475422b8af2199c0394221844208fc115422f84722da210fc475009901b6365806d047e08e46224131843e04c2110c22118c1089e6d48c7b04a239320a8c67f0cf6089a097c2cb079201340978231025e0f2c1e4822f025e01340a8823d8c8604820a8c3c9012e0132097c12f05960f240a84237806e05e2097c3cb05560134669812f04a634aa119c179227600c40394231844a05e2117c5f50bcd08b62ca8222844b17e401b815a803b1c5c00e823f044908ae6b98c4b04a23782113cc831cba09446dc422584723102111c07302fd088662582391871007600e8c50843f087c125847e843f33bc11f8c1e8433033c354421186660ee20e9c5390cc504be09790a28213009c084414f8462053a0dcc19d03a504ce547813282a306e402640ed82aa23e2073cc3b02a103860ed8bea81bf037c0708c1101da3222070c0e701c1082e0bb815083f305ac0a640bd83f202f412586ea83f302f46838251199d075e5dd8bbf03ae2ee20bdc1a502dd05ce1e38173016f02dc69541738bfa05cc2ca848282e705cc0c6817a82e705cc0db8e8e82e749ac0b98472811f0d7c04741f39a6a30ac1288cd883d707ac35341e389ea1a9a0e8c1e303a2079c6c040c59a5e031468b41ed88c61faa0f5c119067507a6360832683a7013408641d183d2078a06fcd0d1856037c64841cf80ae2baa0e6c5f9037d04262f08413021107160b2913a837f08bc77340b9845e18c2024c22f009100d605c8034826b04d401a404d809a00d20dec22f18f106e611786f8836f08bc37941b3845e18fa0d8c681006906b62028034835308bc7b041a7845e14a20d2c22f2541068611790e8833f08bc309419d845e4172053c0a70069065e1179234832746fc01a418f845e45ea0c6c22f1419062e1178ec2830f195401a418184ce00d20bbc1b1006905d611781bc82e708bc1a7416f84c200d20b6c25b0069058e12f803482bf088c01a415d844200d20adc22f0371055e117822c82a309dc01a414f84e200d209ec657006904de0d98034826709b401a4121845e196a08fc2d30069044e60f824d185d000e76b8002801f003c09040e3801e038a05cc00f0171033e00780ce818f003c20040bb801e1762058c00f0b5d02be00787b8815b003c92440a7801e2eaa04cc00f026502460078efa8113003c7d14083801e3b2a039c00f1d4d008e0078022805b00b42d2406b801e01ca016c02d04a6095c61f4041843e00d200bc0fd04fe30ea004c4070c5d001602680051ec2190c1df803506ba02ec1f48082800b00140268035014e013437980090b2a0da42758005079200d41358e8f0dde13b40208088800b0134321865b0bee176c82e826307ee0efc1e48009089a31e401a83af000a1bfc2d183690b2a4a845978625002202640509063002e139c36884e10a320c843788e9f155a01ac0e980db03aa16e4056824701220b0c058802b015e1c841ef40b19b5619f46d640918eba1c7c057802b1a49005e02683690012190c32d92a104c616540bd8625077e001437f905d07ee0f2463c8035001a272c78b8091002e16e4056824719c20a9c5f840ad987231ac1798c5e81234a8400885a30c86074c55686f1016216e45c2824716d5010617a8040811307cc60b4083a1d2188c150406d9afa094462a4033814a44ea016cdb104a231f200ac0c70d09002e69a825718550026044804d006a00b400783c706d2005404880890106003402681b70066140400485bd045606f400585dd015900260488083006614041e38015011202b4041804d06d208b400481bd0be600cc01a8089036e0f1c00a8647000a189c0ad806c8067013401a808901060da40db83c7002a024432380051cf63ff4019822d00da119c4e5808b1aed01b603684db1c06093c63240b78dba341200ac083016e0da40268014816f013401a802d01110246041808906d201345048009009a00d4935809081130f1c94d8d2a80670da402680831cf608b40508ffd0d9e0efc1e383c9000a00cc0808aad011202dc2694033806603c614780fa816f19cc37f40ad809a00d40568c17049e32da041d29b010502b602680350da604442ce4041a30237da00ac2cb036d003600a800d112d007e1058034801b0034078888302d6007c4278041015a047c47040ad834e06a405b404191aa17440d185c306ba0d9422480350736082c43c8659025639fc410401f91aa069c0d483a106a240d4557835d1072053c410400d801e03c400f800d027a23540b28041107242bc71090d3032602d405688e110f20634410404186be14f40478879022604dc1d388e1130e1b541bb8040827b213c0b1837501e2005446a835f05d2208411488da822f0e2c7d440f181e2232a089c6c1034a06a41d58137064d03c600285d50346170c0d486a51a7902361628034810b069c0d1929f011900560268631002a0f1c1e4804d006a069c0d182b0802b013401a81a7035202141a8813d0ba2068c2e18117002a03c40898d8d047a196c6ef413d86c6220a08bc1a703460134046ca8f0069021602680350baa069c0d181a9078608cc1e08ef10909005604281a703520d440268035034600340d28015059e0b2c4088859035a366c6b4830510da05dc195882b011a) (ReplayFast.packedGroup 6 0x3340ce42a387fa0002066c0ed019a2512088c5a701ad03b62d3810c819b25241898155023a0ad447c80cd01da2482066c11d11d60ad44a686db05460c5c48a82df019a3ca47ba87750f263efa066c10b022203344a04317856a0de422289bf01010c4e08e88eb056a0eb447c924f07462482187c54b00010a2e14a828b02650c362bc82bc84a30a540a2404d809a0942185c04d1439012602680488037013400d4099809a0262032c04d00c90c2602684f0860f01345d74143809a050a182c04d0e090b6602682d8856b013449342a5809a2bfa124c04d161108a60268b0c83f3013457e41e7809a28c20efc04d13050616026833a82fb01344f54173809a2b1a093c04d0669038e52f81e70491035e026870281a705f4152816702d63b12049c15d0289021e04380008117022c0004057828a04cc2fc865880032ca4000809301a62b3c000805702aa2c9205acf9f2091015e05a80d700ae0dcc49880e306be0e42071c0b501ae38cc02b85590aae12a206bc0d7000300044fb40d7864a024a02bc1f91545000602681f900ae000448682291541000605a8001070e2caa000c093164a000402b818501ae049c071804d016a015c11483051235049e02b8b25012600040c280d7016a024c1bc8147056a0ee42228b2a81af2c940b988ea80af061404980b5057e0c1c02b812706f20c2459280011f9a10343b8924d1276035c4bc8a0f03be2c6a184c0b50256015e0fc80b500ae2a82183c0b503f22cac183847b088a2a8a183c0b503f20de455142fb888a3f320fcc1f90127024c59641f9816a2cac02b8f5f13ed05ce064840c812702d40b9809303f205ce10a8155009a085417d8173019202d4567899113ee0c167198fbc82e708542d38b2b13ee012c58b40e3816a493c56640b5809a2bda049cb2516522cac05a89f7060a38cc04940b58d66003459280b515460dec1e7893102e6038c58b8bd5164102d659287ed073a3f444988991016a39f43db8d8f08962c6a182c04d04510a46148814e81270df404983b88603013419842ff8ad615fc0bf42f5821605e2179c2c700650bc62de85c4800b001418b40b7800a02da089c0050225060e002818280db001403642ef800a1392110c0050441088e0028222803b001400e4233800a08ca0f9c00503e5082e002820a844f00141134151800a054211dc00504750bb6002839485d300144ed4237800a08da0d8c00503610b860028dee802f001400b406b800a01aa016c0050059002e002800a801f001400742dd800a0c8a042c0050109038e00280e285b700142b441f7800a07da16bc005250d00d60028034826b001409a42d5800a161a169c0050ba50b46002852a859f00145cf42cb800a1bb2164c00506a506b600281ac858f001487b42c5800a0b5a0a2c00502890b0e0028344857b001489d42bb800a145a15cc00509c5066e002819a8567001423e40e7800a039a158c005197d0abe0028448854f00149214193800a064a152c00512e1024600280908547001488042a1800a3bf2041c00501050a7e0028c46851b00146394283800a31ba13bc005193109d60028e2e84e700146994271800a394a137c0051b9109b60028c7684d7001469d40fd800a03f2133c00517b909960028b7c82ff00140bf4263800a0d5a130c0051c61097e0028bb484bb00146124257800a325a12ac00519d109360028dc2845f0014683422d800a2f1210fc00517f108660028c9a83d7001460941e9800a0d420f2c00517e506960028c608067001401981a4833300143004099833228ac04c41e3800a34d20e8c005189d04ce0028132838b00145b88587047e08ba098c0050261025e0028096838700141164179800a05e20bec00502f906ee0028ebc808b01140e1419d809a1c020c6c40709f105ee0028d3882e700140e240d3800a034a097c0051a6d00560028014816307440584037806e06ea08ec04d05f5044e0bc84d502fd02ce03080b2821b013438440bd971a0f5c5c58677171d0136097804d000a04c4002804d025e02dc05e821f0b2a05fc87b816902f502de05b8d391a22092c61740b7816e095c08940b79a0e093c6124005821a04bc02683c7000a02da078ca5f17c619dc1268cdc817714f47bc40b197fe2fdc5ed40a78a7a023a051c27901e102668da89a880fb40242ac807c80bb05ac2ca80ba8023004400985cd02ad00ae01585e508a21f4a024c173001a168c0f5825d033a1a9c19a84df09ee047436083a9038e012412a829f1db21b8404c8073014604cc3ff8580809300340f181eb033a097419a86a7023a04541d484f702e6029c02e8048814f00340f181eb033a097419a86a709be047408a80b107521b0427b85a302e60864024c0a7031a012407340a7838e0ea43608147014e3b64193419d83d607ec046817324d6067400a4099813207a20dcc099064d05ce93581b9021a01341e2817303c909763538ee917cd04a60a98128848b2e8c5d38677174903860708244819f033c6688022845b4294116425b8b7a055a058c165016109561d1928684a707846b1425186ca3da20edc1db1b7a07645fa41db83ce076c5f240e181c237340ec8c0a81c3079c070424d83ce076c5f74245848a369a124c1e1199509166b581e117bd089e113824504ae094c61e42458e0e366a110c2210dd109061bd83791369))) (q (q (ReplayFast.packedGroup 6 0x834693400b801605b40b78d0d035e354c00382050355002e00583f71aa506be2c480cc83571a0c329418986be079a0b9c58f061e16da0a1cadb000104965d98bbf09d20332055c0ab01990446094814481a7075400340bb858607a4000403d8b1e06aa000c173039e000454a8173017605544f0400195d6034c00080cb15a627840a1810c8003032c06980ed15c2019c57589e10002068406080e4800305e40b980d3007a03b457080cb00ce2784091810b1e521cb4399871312761e5439487f302220afc060830f038a2b5c25587bf00f60fe4286805b248a185c00041118b2a053417f82db094a388c23481250bee06fa065c155021900f60b9811115c22bbc033803d057e034c57582fd03121cac4f0403d80ce034c0218aeb13c200f42c7817905b60494085814d02c206ac021806701a61acc1a68f8f13aa1f141c080cb13b2275c0cf81ae838b0a8c02c8286837308f40e241ab861e06aa08cc7c51eea1982069c97f01a6047457040d392fe034c0dd8adc81a705e408581b880ff04642c9807f01a501960a9806483733cac5754005809a001205dc0bb15c22b748588aea817706ec57080bb12fd02be36083a9015e071c34a81b8836700c40388022835703ac2db4125834206bc2db846d08d20c3c09e803902b102ee05d8043014e0c0c09281d305ea0ce2092c04313c102ee092806705ea02ea033c10d02aa019c12440db81b612520b2c0db02c9036606d80d8834b036c28a410381b60b62066c1030199040608080cc810f021c066415382a603320d0c4cf0199067e26480cc81f303e4066411f823e0332038c0710199063e16680cc8187030c0664043808603320bac5730455038e02d80e2825309e4094406b855e01aa0b2c40709b1056e20383ee82b3101c1fa414b880e18ca000c43b000104b62148000824310ac000410987c20002080c4cd000103fe20f800081ef10b400040f3884e0002007c00f019903ae00084d101990396265800081bf0c5418040d581aa344a06bc0e501fe033206acbd101d230c2064c3111c9102ae5df858901d6307a052c313178d028e1b08004812703e40fe82d880d310dc16f4059898e0002022c15f0265010e1928165029a035a013c54f0001006e0418093015900560d18595046e088a008c127042d001600a80110036190c01381a90009009e23a802588c60bca00dc25d00360ae200ac0150037004406a80250036028a012c0d5004a0b640fd81a48037125c06a82ab0356006c326802504b21d6c3ec822d008a0a7c02180110506009c06d80f703d6016414680df0826078403487151dae46cc344405981aa07fc0c7402581aa08b402280250342004406a800500b20b640fd824d04c20334055848904e9016606d80f704ee08642818256804b08b402280dd019a016405280f304aa037401282ec80b3006c06a82cd19b5006e11680450022029406a817b05960164080801b050609bc138810901b6009200dc01b01b60324097850304a9032614683dd053d006e16c827f04fa032413681eb051a0a7c33b801a819309f406680c901ba0f7412b40598022029400282cb01aa048400084d100b1048605280f28213033406e827d04ed03ce00881008193033406e827d0431029606a81ff05b2004408681ff0c6615d4268854b1df1011606a8279008a0b2a051c1a10009011606a81ef031d004612e804501aa004402cc0cd04fa0b42022c0f302f6090c2e5401b83aa08540224011802200e40bc40118022006c1f880c90219006e82c810c8023164c07980d5020e03dc174817905fe0b1c0bf800d05ca3d8c05280730146004413f827b00b2089c37d81b90035041e0d7810c81e7042408380f30bee035423a812108c20f841f6814b059a04b20a5c175047504b6000818b05e2074420a801c8213033423a846105a503ce2fb80f31d9a0fbc230823d000203540e8823b082a06f400e814b044103ce079846108e903ce2fb847508ca042411e80f2821315dc2b8857f036503ce23a80d501e60c1408440f387ca05a40b3816b036e02e471e810d0192152c16c80f302b208240cf81f682130b9416a845e81f710e400040d5816e04c407d80d5000a041e2fb823c81ab035408684cf08e903ee32181a881ab033406a810d01f603d206ac21f04be0354123823502f6099c1fb81e4820308b4097841304e503ee074825c81bf0a0c084828c81ab087c127825e800f001c08640c581ce17d415a40958202037c0664077852604ca032d04b0199011e07d80c4800f053412d80e7000e163c08e808502f200c4039804700ca01dc06a82b480ef0474230812d01920252032c1010b6e152c04a4007829a096c0b48155000e019403b80c9056901de09980cd00ee036414a86090569019612d80e7029a05ac0bc85bf020e17d408e80648253028c14780c580ee0332032c1850189001e2c7825b01ce0474003806501ab17d42fb822480cb02140a6815b02ce001c094825b0af205ac2bf815502d2047406681330b3e01dc14981b501aa0a5414780e70c860c7423886fb0a96026403281d6863f057c18ed18d0339096e0bc8237086a3b7c11b811d0b1e17fc112ce6b0225056e0b5816902f202a411b822502b6096c0a243178d820672002c437000a0002189cc8f01ba309a16fc41300010ad60739277026501e603c8000819b) (ReplayFast.packedGroup 6 0x540338153031e005c00e82db08d1007603385f7031608f400e401788d6062c00b401f817206f40db81b9060a017200dc33d04d205f200ac085000e0334013823280232d044cd8231140d002e008812d00ce00d4005829900160054086803500460044033859f025a03fc079808d00360a0413c8155007202fc05d802b0a5a0c6c7768a1f028e007a00dc08d0016005401a801100ce04b400d80010312003a00dc08d001604342d9801505c2004407580590b3e03fc079814702aa006c0338a4f1366064451f401b828e01041b882a9010203642bb80290041002e01a800b003609fc07e401b801600d40734015806a00440968121001600ec00a800100aa0774144801a80ab0a14148401b83ba0bbc070827f0682006a00ac03b002200d40968121001601040a78285002900ee0088067006a04b4090800b01e20754086803500460044033859f025a03fc09080f3001600ec05e80df016100ee13c800b006a03f201cc5770a42429c1408279050a09140cc8098806b002c0088121025a043407580230b1e0b1c00080350027058c0948012806b04cc0468185032a0a9a015c055063204ea014c139062e14b2007c12f001e05ea011c11d0219008650f801f84820c2a00dc1db17ae094c6bc401594be038c2f840138426001a008c10d002217dc23083f30306056a008c011002606340bc401182a60042009c11d0026163c014817880270044005801307d60054046814a802b03f40aa800d023a007c17f827f01fa019c046827904f609f40af81a500a2029437d80f10131004e2a28ec70072004406d8115001a163c00580fd05c20b6c13f80ce8023002c073400f8cee09aa005c00f030200540d1803b0bfe391c1f9874d012201e40058064801f1d34015811f028a068c01d85ff055a0054723801300421d34015811f028a006c0d1803b0bfe0ab400a8e4700260fcc00780d7097203fc0ae8023021e0724008402b8e9a0234015401380260454041402b8016006e00a8e470bfe00ec1f982ad0e9a068c0fe8079003500560bc80150bfe00ec007874d151a13cc0158461006a01c4032403580260a8401a808d001500d60d181fd02ea0c7c0a2402b801e00ec00a801305422a3408480670e9a12940c08027097a00aa013c0710199003e00785ff0076009c3a681a30376391c0ac81c3011601d40fd800a801f1d3401d85ff0346003c08f8e4702b200d2010c0c300410146044819c808f0e7c0004031806205d200ec06d003a19ec0e8402d894a05fa00bc02d0592005c0a84027804e15240ac403f828e000201bc5b7000612f41874035810e0404066402f81a6017c0a940298072044a00cc33d0009002e08680070052002c2d9806700a2006406a8035006e011c042802f028a02dc14c80a1026e05dc101803f16ea307c688863700d2408c68580d117b2171c1498d151eba0ac418340698b3e18240728bd90c1a182c063805396ba036201fc0e90cf230ba017c067000e17e41fb813102ee00bc07482bf007e01a402992670b8e2f640724053986639ac183402f8262034c0174051801616d4086404f8472077a017ccef19ca126c60f4019806a00dc003800b008e021402885f9037e05dc0b7829d036a01dc3018019061e043200cc29d037e18f42438019032601ac0a486750c2203ea00cc0bb00020064132834116e50066243804f00a60064017405381360b9c0118699013e07b48d0404f8136004c029804f05c603246af4077808e17e431e848701b605942cf85b5002a0c3418e8b5c80d71bc437a806b041e098a028c251008d00d6023829b008e001c01b81f500520354088828f0bf204c40338177007e08bc677804700a2021414b81cb038e06d401a80dc807f03a433e8c2c806f00dc66780e7045e0be41758d152142340a01bc0e7005203a412e8c1905f20bac61990a1184100a6003803701ce00a45dc4037977e08b45d9824b02ee00fc03b8037177607c40b84077840605c2034c461204500fe5e78145177e011c14a80d50cf2019a01bcbcd177e08b45d9824b0016034c0b78bbd013a18141258047010a019c33e80d5090e0a740da834100021f040e0875706061c2c09a91af007e008c017cf3101b100a611682f905d62f4c8508bc08017000c09280ab01de0332001c00b0006034c0158cd903c60bdc65483091a4d002e00181d50056336401481e3179601a40ec8ceb0c1e3c1c01b4003801633ec0f18003012a0672001c0771a1a350400182891aa9000e0158cd90052352c00581d1005e1d0c67d8003050233aa04ac37106820b5c00040778056002c1558132805300ac0058133012a1d643918077089a00ac66c800b19f600a46154095801600ac0e88cfb03c630ac04e821d043618ec1a080951aa903761a0800080ef00ac66c81e305f20bdc6ab8ea9195100de17c8d568057002c67d81e3005608fc615402b80ee00dc0fe800b19f606046a9863918560274015874d1a9500de01b8d26812b0a246a04037812a01a401b8178812b01dc0fd874c80d335445e580691a9501de00381af0402349a005c0770016019a03bcc2b03e601dc13e8163011a09fc0a98c911aa6355403380dd0c6e19dc5e58d51029603dc0688d4a80ef07cc66c8c2b03c6034c6868095035e01dc003828b1a8205b46aa83b10e8a1d741608d270cfa10ba0b6c41d1aa2)) (q (ReplayFast.packedGroup 5 0x8e1b2800880430eec004400f801e0164086401f811a0692007c035001e00f4086400f800200d4019800f021900761af80098002032c08685a7001208a2007c19f000500060108001008600c4076800f0056047400e400fa49e003c076802a803303e40a68179000e05a40b381b28027039c0098132802b00542f780190412171c3164019802a17bc2e3862d040601aa00ac0150032063c3538107003e043400a926b0b8e067c33a804902f1007e0268046802b04342c7811d0b3e00640ce8015034617f40fd86ab21ba1a9c935812700ae151475f9149015d005600c806b002a017c0464015803201ac0ce810d023a03f400f812702860054046401f84fe01aa00cc18500fe1a9a00ac103040e0062007c58f002d0006011800f004e0094000801d014e014c29e801500d200c41b2801e8003008c0078001007201bc02980308003008c2988027004a008c007808f00a6000401840278046003c020802700fa0dec01880b5003a01bc02e40238056008c0aa80308047003c1bc8041023a007417d802c801f003c011801c80bb017401c40118022019a036c11900cd001600280da806f00dc033406b800a031202bc00500ad01a608b806680bf001423a405d820a019a02ac07b00cd014e095806680a3122c033404f800a046a026c00524cd011e14c806680830afc033403b8ca2019a01cc005166500ce2578066803b00144c9400f800a2cf4086815500ce0014086858f006a0afc01989ff05fa03047de8b3f00b2003c02382bb003900d60138002806700145524031800a27fa016c005167900ae0028b36804f019c00284b7097e12f424b8173166d00960028b3e804300140fc4009809605f2002c067021a00242ca8005006d000680b8000803f06c4000401d859e000200bc2c70001005636d8000801f05ac0004005821a0394004811d001e0694002800b011a02140d685b5057a066c0bc813d00a200c2007c10d023a0554261859f0b2a001400580090b6a0af40cd82c702f20b842bc813d030e0004085800f05a20d7c02780150549003e06c831d00a50016002800f01ce05142ca82bd0afa05a40b5846f032d003e0048067056e16540028085021a03942618155023a0534163800f02d200cc11980a9039a442a007c001014605f40ef80b30549001616e800f0126001200ac00901ca05540a0817c801f025c16e8025060a09ec13f819d021a165403380e505fe1bec29086bf1d7e055c2de8bd9009a003a004c00903420432004c595005a005c00a8153031e16540d481bd0bda1904004846901ee062c00f8004802f00540c7815300ce165400b801d0c7a0b6c0d3401d8b2a) (ReplayFast.packedGroup 4 0x23021a04742d380cb004e00040018061021a163c2cf82e1006e0014005800d0012001c26f85452396451c0568115002a100c0148ef5001e0234162400f802a00ac6824009821a163c0018037001600ac08e8001006200e400f8d0a800f032c08685a7140e00d45aa4003821a163c0bf800302a60214003806500e608dc1058045009e004a001c001004a000c00c80f901090006086815500020024023400180860004086819d1426008c01f803d005601b43ba801b00410026000810d033a008c01f803d0056023400d80f4800304342d3800f006a2d240218123021a00f4004805b0056010402a80110e4e1e5403180008023043401e802b0046003c396873312761ca401d8055007e2d2a004c10d007a00740658023011a00ac08e858f001e05cc0058043008e00bc347801702fe05e45d9822d17922d9c00a8161021600b47358009027e00441a180330e5d011e08685a7136600d45264043821a04742d3802792b200d44d1401d833a008c086803d005600fc00e80f48047009c02f802302f5000624f800080130844004404180a2002201dcf55001100e61598000806b012c00040338f5a0002018c3d9000100b6227800080570104004402780760002012c0330001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27477 : (runProg 6 (evenMask 217) (s27477,get4 s27477 0) p27477).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 15] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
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
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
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
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h26 h28 h62 h64 h70 h78 h80 h87 h90 h120 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s27477 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1029,(R Z5294 u120 120),Z1029,Z1029⟩,⟨(R u107 Z1819 107),(R Z6844 u28 28),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2574,(R Z7644 u28 28),Z2574,Z2574⟩⟩,⟨⟨Z181,(R Z4544 u124 124),Z181,Z181⟩,⟨(R u87 Z1179 87),(R (R (R Z5506 u62 62) u124 124) u126 126),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2026,(R Z7029 u70 70),Z2026,Z2026⟩,Z2853⟩,⟨⟨(R (R Z403 u70 70) u80 80),(R (R Z4797 u62 62) u126 126),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨(R (R u26 Z1333 26) u28 28),(R Z5775 u120 120),(R (R u26 Z1333 26) u28 28),(R (R u26 Z1333 26) u28 28)⟩,⟨Z2206,(R (R Z7330 u16 16) u80 80),Z2206,Z2206⟩,(R u128 (R (R (R Z3312 u120 120) u124 124) u126 126) 128)⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z5011,(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1585,(R (R Z6262 u16 16) u80 80),Z1585,Z1585⟩,⟨(R u109 Z2328 109),(R Z7424 u28 28),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4042 u62 62) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1071 87),Z5362,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1867,(R (R (R Z6921 u16 16) u70 70) u80 80),Z1867,Z1867⟩,⟨Z2648,Z7703,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z232 65),(R Z4612 u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1196 87),(R Z5677 u124 124),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2054,(R (R Z7176 u16 16) u80 80),Z2054,Z2054⟩,(R u26 Z2962 26)⟩,⟨⟨Z512,(R (R Z4857 u62 62) u126 126),Z512,Z512⟩,⟨Z1409,(R (R Z5805 u62 62) u126 126),Z1409,Z1409⟩,⟨(R u107 Z2233 107),(R (R (R Z7353 u16 16) u28 28) u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3375⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5052 u62 62) u120 120) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u87 Z1612 87),Z6606,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7457,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4224,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1104,(R Z5404 u120 120),Z1104,Z1104⟩,⟨(R u45 Z1892 45),(R Z6941 u70 70),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2713 113),(R Z7755 u28 28),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z331,(R Z4684 u124 124),Z331,Z331⟩,⟨(R Z1223 u23 23),Z5708,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2076,(R Z7248 u28 28),Z2076,Z2076⟩,(R u107 Z3044 107)⟩,⟨⟨(R Z587 u16 16),(R (R Z4892 u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1468,(R (R Z5841 u62 62) u126 126),Z1468,Z1468⟩,⟨(R u43 Z2251 43),(R (R Z7371 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3467⟩,⟨⟨(R Z958 u23 23),Z5248,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u128 Z1658 128),(R (R Z6768 u16 16) u80 80),(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u113 Z2509 113),Z7507,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3763⟩⟩,⟨⟨⟨Z159,(R Z4300 u120 120),Z159,Z159⟩,⟨Z1128,(R Z5478 u124 124),Z1128,Z1128⟩,⟨Z1981,(R (R Z6992 u28 28) u70 70),Z1981,Z1981⟩,⟨(R Z2785 u126 126),Z7798,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z357,(R (R Z4730 u62 62) u126 126),Z357,Z357⟩,⟨Z1299,(R (R Z5745 u62 62) u126 126),Z1299,Z1299⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7305 u16 16) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z3153 u126 126)⟩,⟨⟨Z618,Z4951,Z618,Z618⟩,⟨Z1521,(R (R (R (R Z5869 u62 62) u120 120) u124 124) u126 126),Z1521,Z1521⟩,⟨(R u45 Z2310 45),(R (R Z7393 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3564⟩,⟨⟨Z999,(R (R Z5266 u62 62) u126 126),Z999,Z999⟩,⟨Z1768,Z6788,Z1768,Z1768⟩,⟨(R u49 Z2525 49),(R Z7588 u28 28),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3976,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1033,Z5302,Z1033,Z1033⟩,⟨Z1840,Z6851,Z1840,Z1840⟩,⟨(R u113 Z2602 113),(R Z7650 u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z186,Z4554,Z186,Z186⟩,⟨(R u87 Z1183 87),Z5654,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2038,(R (R Z7056 u16 16) u80 80),Z2038,Z2038⟩,(R Z2864 u64 64)⟩,⟨⟨(R u65 Z446 65),(R (R Z4811 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1384 u28 28),(R (R (R Z5784 u62 62) u120 120) u126 126),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u43 Z2214 43),(R (R Z7335 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u128 (R (R (R Z3316 u120 120) u124 124) u126 126) 128)⟩,⟨⟨(R Z747 u16 16),Z5022,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u87 Z1600 87),Z6470,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2334 45),Z7432,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4076,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1082 87),(R (R Z5371 u62 62) u126 126),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1875,(R (R (R Z6925 u16 16) u70 70) u80 80),Z1875,Z1875⟩,⟨Z2670,Z7718,Z2670,Z2670⟩⟩,⟨⟨(R Z244 u70 70),Z4624,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u87 Z1200 87),(R (R Z5696 u62 62) u126 126),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2058,(R (R Z7182 u16 16) u80 80),Z2058,Z2058⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨(R u107 Z542 107),Z4868,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1444,(R (R (R Z5812 u62 62) u120 120) u126 126),Z1444,Z1444⟩,⟨(R u107 Z2239 107),(R (R (R Z7357 u16 16) u28 28) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3395⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5197,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u87 Z1616 87),Z6646,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R Z2456 u64 64),Z7464,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4240 u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1108,(R (R (R Z5413 u62 62) u120 120) u126 126),Z1108,Z1108⟩,⟨(R u109 Z1931 109),(R Z6959 u70 70),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2720 113),(R Z7764 u28 28),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u87 Z336 87),(R Z4700 u124 124),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1230 87),Z5716,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2084,Z7288,Z2084,Z2084⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R (R Z4899 u62 62) u120 120) u126 126),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1489,(R (R (R Z5850 u62 62) u124 124) u126 126),Z1489,Z1489⟩,⟨(R u107 Z2272 107),(R (R Z7375 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3498⟩,⟨⟨(R u87 Z968 87),(R Z5254 u120 120),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u128 Z1666 128),(R (R Z6772 u16 16) u80 80),(R u128 Z1666 128),(R u128 Z1666 128)⟩,⟨(R u113 Z2513 113),Z7532,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3773⟩⟩,⟨⟨⟨Z164,(R (R Z4362 u62 62) u126 126),Z164,Z164⟩,⟨Z1136,(R Z5485 u124 124),Z1136,Z1136⟩,⟨(R Z1991 u70 70),(R (R Z6997 u28 28) u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2795,Z7810,Z2795,Z2795⟩⟩,⟨⟨Z365,(R Z4747 u120 120),Z365,Z365⟩,⟨Z1306,(R Z5749 u120 120),Z1306,Z1306⟩,⟨Z2175,(R (R Z7311 u16 16) u80 80),Z2175,Z2175⟩,(R Z3235 u64 64)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4991,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u78 Z1548 78),(R Z6042 u70 70),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2315 109),Z7402,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3578⟩,⟨⟨Z1008,(R Z5273 u120 120),Z1008,Z1008⟩,⟨Z1772,Z6797,Z1772,Z1772⟩,⟨(R u49 Z2531 49),Z7600,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4006,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1037,(R (R (R Z5308 u62 62) u120 120) u126 126),Z1037,Z1037⟩,⟨Z1850,(R (R (R Z6885 u16 16) u70 70) u80 80),Z1850,Z1850⟩,⟨(R u113 Z2613 113),Z7665,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z190,(R Z4574 u120 120),Z190,Z190⟩,⟨(R u87 Z1187 87),(R Z5659 u120 120),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2046,(R (R Z7062 u16 16) u80 80),Z2046,Z2046⟩,(R u113 Z2921 113)⟩,⟨⟨(R u26 Z475 26),(R Z4845 u120 120),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1390,Z5789,Z1390,Z1390⟩,⟨(R u43 Z2224 43),(R (R Z7339 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3337⟩,⟨⟨Z764,(R (R Z5027 u62 62) u126 126),Z764,Z764⟩,⟨Z1604,Z6486,Z1604,Z1604⟩,⟨(R u109 Z2360 109),(R Z7444 u28 28),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4092,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1096,(R (R Z5380 u62 62) u126 126),Z1096,Z1096⟩,⟨Z1882,(R (R (R Z6929 u16 16) u70 70) u80 80),Z1882,Z1882⟩,⟨(R Z2678 u124 124),(R Z7736 u28 28),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4640 u124 124),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1214,(R (R Z5700 u62 62) u126 126),Z1214,Z1214⟩,⟨Z2062,Z7193,Z2062,Z2062⟩,(R u43 Z3002 43)⟩,⟨⟨(R u107 Z551 107),(R (R Z4874 u62 62) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1460 u90 90),(R (R Z5821 u62 62) u126 126),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2243 43),(R (R Z7362 u16 16) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3434⟩,⟨⟨Z921,(R Z5205 u124 124),Z921,Z921⟩,⟨Z1627,Z6694,Z1627,Z1627⟩,⟨(R (R Z2460 u16 16) u64 64),Z7475,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4247 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1112,Z5446,Z1112,Z1112⟩,⟨Z1962,(R Z6966 u70 70),Z1962,Z1962⟩,⟨Z2750,Z7776,Z2750,Z2750⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4710 u120 120) u124 124),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1238,Z5724,Z1238,Z1238⟩,⟨Z2093,(R (R Z7296 u16 16) u80 80),Z2093,Z2093⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨Z605,Z4925,Z605,Z605⟩,⟨Z1513,(R (R (R Z5858 u62 62) u120 120) u126 126),Z1513,Z1513⟩,⟨(R Z2294 u124 124),(R (R Z7383 u16 16) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3512⟩,⟨⟨(R u87 Z979 87),Z5258,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6776 u16 16) u80 80),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2517 113),Z7558,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3813⟩⟩,⟨⟨⟨Z173,Z4480,Z173,Z173⟩,⟨(R Z1144 u70 70),(R Z5491 u124 124),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R Z1995 u70 70),(R Z7003 u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u87 Z2831 87),Z7834,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z377 u16 16),Z4772,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u26 Z1315 26),Z5753,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2179,(R (R Z7321 u16 16) u80 80),Z2179,Z2179⟩,(R u128 Z3239 128)⟩,⟨⟨(R u109 Z660 109),(R Z4999 u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1572,(R (R Z6242 u16 16) u80 80),Z1572,Z1572⟩,⟨(R u109 Z2320 109),Z7411,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3614⟩,⟨⟨Z1017,Z5278,Z1017,Z1017⟩,⟨Z1779,Z6803,Z1779,Z1779⟩,⟨(R u113 Z2551 113),Z7623,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4034 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1041,(R Z5324 u124 124),Z1041,Z1041⟩,⟨Z1861,(R (R (R Z6917 u16 16) u70 70) u80 80),Z1861,Z1861⟩,⟨Z2639,(R Z7688 u28 28),Z2639,Z2639⟩⟩,⟨⟨Z194,(R (R Z4584 u62 62) u126 126),Z194,Z194⟩,⟨(R u87 Z1192 87),(R Z5668 u120 120),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2050,Z7138,Z2050,Z2050⟩,(R u113 Z2937 113)⟩,⟨⟨(R u78 Z498 78),Z4849,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1400,(R Z5798 u120 120),Z1400,Z1400⟩,⟨(R u107 Z2228 107),(R (R Z7344 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3357⟩,⟨⟨(R Z775 u80 80),Z5042,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1608,(R Z6550 u28 28),Z1608,Z1608⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7451 u28 28),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4114 u62 62) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1100,(R (R Z5388 u62 62) u126 126),Z1100,Z1100⟩,⟨Z1887,(R (R Z6936 u28 28) u70 70),Z1887,Z1887⟩,⟨(R u49 Z2688 49),(R Z7744 u28 28),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z309,(R (R Z4666 u62 62) u126 126),Z309,Z309⟩,⟨Z1218,(R Z5704 u120 120),Z1218,Z1218⟩,⟨Z2066,Z7236,Z2066,Z2066⟩,(R u43 Z3018 43)⟩,⟨⟨(R u107 Z558 107),(R (R Z4881 u62 62) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1464 u124 124),(R (R Z5832 u120 120) u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u43 Z2247 43),(R (R Z7366 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3460⟩,⟨⟨Z932,(R Z5218 u120 120),Z932,Z932⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z6764 u16 16) u80 80),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2505 49),Z7483,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3759⟩⟩,⟨⟨⟨Z139,Z4270,Z139,Z139⟩,⟨Z1121,(R Z5461 u124 124),Z1121,Z1121⟩,⟨Z1969,(R Z6973 u70 70),Z1969,Z1969⟩,⟨(R (R Z2781 u120 120) u126 126),Z7787,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z348,(R Z4720 u120 120),Z348,Z348⟩,⟨(R Z1253 u120 120),Z5738,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R Z2100 u120 120),(R (R Z7301 u16 16) u80 80),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z614 u80 80),(R (R Z4935 u62 62) u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1517,(R (R (R Z5864 u62 62) u120 120) u126 126),Z1517,Z1517⟩,⟨(R u45 Z2301 45),(R (R Z7388 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3524⟩,⟨⟨Z992,Z5262,Z992,Z992⟩,⟨Z1742,Z6781,Z1742,Z1742⟩,⟨(R u113 Z2521 113),Z7576,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3827⟩⟩,⟨⟨⟨Z177,(R (R Z4506 u62 62) u126 126),Z177,Z177⟩,⟨(R u87 Z1175 87),(R (R Z5501 u62 62) u126 126),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2020,(R Z7011 u70 70),Z2020,Z2020⟩,Z2844⟩,⟨⟨Z398,(R (R Z4782 u62 62) u126 126),Z398,Z398⟩,⟨(R u26 Z1325 26),Z5762,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2201,(R (R Z7325 u16 16) u80 80),Z2201,Z2201⟩,(R u128 Z3246 128)⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),Z5003,(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1578,(R (R (R Z6254 u16 16) u28 28) u80 80),Z1578,Z1578⟩,⟨(R u109 Z2324 109),Z7418,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3618⟩,⟨⟨Z1025,Z5285,Z1025,Z1025⟩,⟨Z1784,Z6820,Z1784,Z1784⟩,⟨(R u113 Z2555 113),Z7634,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3884,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1030,(R (R Z5296 u62 62) u126 126),Z1030,Z1030⟩,⟨(R u107 Z1828 107),Z6848,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2576 49),(R Z7646 u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z182,(R (R Z4546 u62 62) u126 126),Z182,Z182⟩,⟨(R u87 Z1180 87),(R Z5507 u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2028,(R Z7031 u70 70),Z2028,Z2028⟩,Z2856⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z4805,(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨Z1360,(R (R Z5777 u62 62) u126 126),Z1360,Z1360⟩,⟨(R u43 Z2211 43),(R (R Z7332 u16 16) u80 80),(R u43 Z2211 43),(R u43 Z2211 43)⟩,(R u128 (R (R Z3313 u124 124) u126 126) 128)⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R Z5019 u62 62) u126 126),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1588,(R (R Z6286 u16 16) u80 80),Z1588,Z1588⟩,⟨Z2329,Z7425,Z2329,Z2329⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4044 u62 62) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1072 87),Z5363,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1869,(R (R (R (R Z6922 u16 16) u28 28) u70 70) u80 80),Z1869,Z1869⟩,⟨Z2649,Z7707,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4614 u62 62) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1197 87),(R (R Z5678 u62 62) u126 126),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2055,(R (R Z7177 u16 16) u80 80),Z2055,Z2055⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R u43 Z519 43),Z4859,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1410,(R Z5807 u120 120),Z1410,Z1410⟩,⟨(R u107 Z2234 107),(R (R (R Z7354 u16 16) u28 28) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3378⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5054 u62 62) u124 124) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u87 Z1613 87),Z6610,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7458,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4232,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1105,(R (R Z5406 u62 62) u126 126),Z1105,Z1105⟩,⟨(R u109 Z1918 109),(R Z6942 u70 70),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2714 113),(R Z7759 u28 28),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u87 Z332 87),(R (R Z4686 u62 62) u126 126),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R Z1226 u23 23),Z5710,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2077,(R Z7255 u28 28),Z2077,Z2077⟩,(R u107 Z3045 107)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4894 u120 120),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1470,(R (R Z5845 u62 62) u126 126),Z1470,Z1470⟩,⟨(R u43 Z2252 43),(R (R Z7372 u16 16) u80 80),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3488⟩,⟨⟨(R Z959 u23 23),Z5250,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u128 Z1660 128),(R (R (R Z6769 u16 16) u28 28) u80 80),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u113 Z2510 113),(R Z7522 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3764⟩⟩,⟨⟨⟨Z160,(R Z4304 u124 124),Z160,Z160⟩,⟨Z1130,(R (R Z5479 u62 62) u126 126),Z1130,Z1130⟩,⟨Z1983,(R (R Z6993 u28 28) u70 70),Z1983,Z1983⟩,⟨(R (R Z2786 u120 120) u126 126),Z7799,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z359,(R (R Z4732 u62 62) u126 126),Z359,Z359⟩,⟨(R Z1301 u90 90),Z5746,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7307 u16 16) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3211⟩,⟨⟨(R u45 Z634 45),Z4958,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u26 Z1524 26),(R (R (R Z5871 u62 62) u120 120) u126 126),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u45 Z2311 45),Z7398,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3572⟩,⟨⟨Z1001,Z5267,Z1001,Z1001⟩,⟨Z1769,Z6790,Z1769,Z1769⟩,⟨(R u49 Z2526 49),(R Z7593 u28 28),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3982,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1034,(R (R Z5305 u62 62) u126 126),Z1034,Z1034⟩,⟨Z1841,Z6858,Z1841,Z1841⟩,⟨(R u113 Z2603 113),Z7652,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z187,Z4556,Z187,Z187⟩,⟨(R u87 Z1184 87),Z5655,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2041,(R (R (R Z7058 u16 16) u28 28) u80 80),Z2041,Z2041⟩,(R Z2865 u64 64)⟩,⟨⟨Z459,Z4838,Z459,Z459⟩,⟨Z1387,(R Z5785 u120 120),Z1387,Z1387⟩,⟨(R u43 Z2221 43),(R (R Z7336 u16 16) u80 80),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3322⟩,⟨⟨(R Z748 u16 16),Z5023,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1601,Z6474,Z1601,Z1601⟩,⟨(R u109 Z2356 109),(R Z7434 u28 28),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4078,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1084 87),Z5372,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1876,(R (R (R Z6926 u16 16) u70 70) u80 80),Z1876,Z1876⟩,⟨(R (R Z2675 u120 120) u124 124),Z7725,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z263,Z4628,Z263,Z263⟩,⟨Z1201,Z5697,Z1201,Z1201⟩,⟨Z2059,(R (R Z7186 u16 16) u80 80),Z2059,Z2059⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨(R u107 Z545 107),Z4869,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1445,(R (R (R Z5814 u62 62) u124 124) u126 126),Z1445,Z1445⟩,⟨(R u107 Z2240 107),(R (R (R Z7358 u16 16) u28 28) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3399⟩,⟨⟨Z883,Z5198,Z883,Z883⟩,⟨Z1617,Z6674,Z1617,Z1617⟩,⟨(R Z2457 u16 16),Z7469,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4244 u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1109,(R Z5414 u120 120),Z1109,Z1109⟩,⟨Z1939,(R (R Z6961 u28 28) u70 70),Z1939,Z1939⟩,⟨(R u113 Z2726 113),Z7771,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4702 u62 62) u126 126),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1232 87),(R Z5721 u120 120),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2086,(R (R Z7293 u16 16) u80 80),Z2086,Z2086⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨Z593,(R Z4900 u120 120),Z593,Z593⟩,⟨Z1497,(R (R Z5852 u62 62) u126 126),Z1497,Z1497⟩,⟨(R u107 Z2273 107),(R (R Z7377 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3500⟩,⟨⟨(R u87 Z969 87),(R Z5255 u124 124),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u128 Z1669 128),(R (R Z6773 u16 16) u80 80),(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u113 Z2514 113),Z7534,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3794⟩⟩,⟨⟨⟨Z166,(R (R Z4364 u62 62) u126 126),Z166,Z166⟩,⟨Z1139,(R (R Z5486 u62 62) u126 126),Z1139,Z1139⟩,⟨(R Z1992 u70 70),(R (R Z6999 u28 28) u70 70),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R Z2809 u23 23),Z7818,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z366,(R (R Z4749 u62 62) u126 126),Z366,Z366⟩,⟨(R u26 Z1312 26),(R (R (R Z5750 u62 62) u124 124) u126 126),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2176,(R (R Z7314 u16 16) u80 80),Z2176,Z2176⟩,(R Z3236 u64 64)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4993,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u78 Z1553 78),(R (R Z6062 u28 28) u70 70),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2316 109),Z7403,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3589⟩,⟨⟨(R Z1014 u28 28),(R (R Z5275 u62 62) u126 126),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1774,Z6798,Z1774,Z1774⟩,⟨(R u49 Z2532 49),Z7601,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4008,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1038,(R (R (R Z5310 u62 62) u124 124) u126 126),Z1038,Z1038⟩,⟨Z1853,(R Z6892 u70 70),Z1853,Z1853⟩,⟨(R u113 Z2616 113),Z7671,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z191,(R Z4576 u120 120),Z191,Z191⟩,⟨(R u87 Z1188 87),(R Z5660 u124 124),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2047,(R (R Z7063 u16 16) u80 80),Z2047,Z2047⟩,(R u113 Z2924 113)⟩,⟨⟨(R u78 Z486 78),(R Z4846 u124 124),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1392,Z5791,Z1392,Z1392⟩,⟨(R u43 Z2225 43),(R (R Z7340 u16 16) u80 80),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3339⟩,⟨⟨(R Z772 u80 80),(R (R Z5034 u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1605,Z6526,Z1605,Z1605⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7448 u28 28),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4104,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1097,Z5381,Z1097,Z1097⟩,⟨Z1884,(R (R (R Z6930 u16 16) u70 70) u80 80),Z1884,Z1884⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7737 u28 28),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R Z273 u14 14),(R (R Z4642 u62 62) u126 126),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1215,Z5701,Z1215,Z1215⟩,⟨Z2063,Z7200,Z2063,Z2063⟩,(R u43 Z3005 43)⟩,⟨⟨(R u107 Z554 107),Z4876,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R Z5826 u62 62) u126 126),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u43 Z2244 43),(R (R Z7363 u16 16) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3436⟩,⟨⟨Z922,(R (R Z5206 u62 62) u126 126),Z922,Z922⟩,⟨(R (R Z1647 u28 28) u64 64),(R (R (R Z6715 u16 16) u70 70) u80 80),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u128 Z2475 128),Z7479,(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4248 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1113,(R Z5450 u120 120),Z1113,Z1113⟩,⟨Z1964,(R Z6967 u70 70),Z1964,Z1964⟩,⟨(R Z2759 u62 62),Z7777,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z344,(R (R Z4712 u120 120) u124 124),Z344,Z344⟩,⟨Z1239,(R (R Z5730 u62 62) u126 126),Z1239,Z1239⟩,⟨(R Z2096 u120 120),(R (R (R Z7297 u16 16) u28 28) u80 80),(R Z2096 u120 120),(R Z2096 u120 120)⟩,Z3105⟩,⟨⟨Z607,Z4927,Z607,Z607⟩,⟨Z1514,(R Z5859 u120 120),Z1514,Z1514⟩,⟨(R u45 Z2297 45),(R (R Z7384 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3517⟩,⟨⟨Z986,Z5259,Z986,Z986⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6777 u16 16) u80 80),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2518 113),(R Z7568 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3816⟩⟩,⟨⟨⟨Z174,(R Z4498 u120 120),Z174,Z174⟩,⟨(R Z1145 u70 70),(R (R Z5492 u62 62) u126 126),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1996,(R Z7004 u70 70),Z1996,Z1996⟩,⟨(R u87 Z2833 87),Z7844,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z378 u16 16),Z4773,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u26 Z1316 26),Z5755,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2196,(R (R (R Z7322 u16 16) u28 28) u80 80),Z2196,Z2196⟩,(R u128 Z3241 128)⟩,⟨⟨(R u109 Z663 109),(R (R Z5000 u62 62) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1573,(R (R Z6244 u16 16) u80 80),Z1573,Z1573⟩,⟨(R u109 Z2321 109),(R Z7413 u28 28),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3615⟩,⟨⟨Z1018,(R Z5281 u120 120),Z1018,Z1018⟩,⟨Z1780,Z6809,Z1780,Z1780⟩,⟨(R u113 Z2552 113),Z7625,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4036 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1063 u23 23),(R (R Z5325 u62 62) u126 126),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1862,(R (R (R Z6918 u16 16) u70 70) u80 80),Z1862,Z1862⟩,⟨Z2645,(R Z7694 u28 28),Z2645,Z2645⟩⟩,⟨⟨(R u1 Z195 1),Z4592,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1193 87),(R (R Z5670 u62 62) u126 126),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2051,Z7140,Z2051,Z2051⟩,Z2942⟩,⟨⟨Z500,Z4850,Z500,Z500⟩,⟨Z1401,(R (R Z5800 u62 62) u126 126),Z1401,Z1401⟩,⟨(R u107 Z2229 107),(R (R Z7345 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3359⟩,⟨⟨Z776,(R (R Z5045 u62 62) u126 126),Z776,Z776⟩,⟨(R u87 Z1609 87),(R Z6562 u28 28),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7453,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4116 u62 62) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1101,(R Z5393 u120 120),Z1101,Z1101⟩,⟨Z1888,(R Z6937 u70 70),Z1888,Z1888⟩,⟨(R u49 Z2694 49),(R Z7746 u28 28),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z322,(R (R Z4668 u62 62) u126 126),Z322,Z322⟩,⟨Z1219,(R (R (R Z5705 u62 62) u124 124) u126 126),Z1219,Z1219⟩,⟨Z2067,(R Z7238 u28 28),Z2067,Z2067⟩,(R u107 Z3037 107)⟩,⟨⟨Z559,(R Z4885 u120 120),Z559,Z559⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R (R Z5833 u62 62) u120 120) u126 126),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u43 Z2248 43),(R (R Z7367 u16 16) u80 80),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3463⟩,⟨⟨(R Z933 u90 90),(R (R Z5220 u62 62) u126 126),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R Z6765 u16 16) u80 80),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2506 113),Z7484,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3760⟩⟩,⟨⟨⟨Z141,Z4280,Z141,Z141⟩,⟨Z1122,(R (R Z5462 u62 62) u126 126),Z1122,Z1122⟩,⟨Z1970,(R Z6978 u70 70),Z1970,Z1970⟩,⟨(R (R Z2782 u120 120) u126 126),Z7789,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z353,(R (R (R Z4722 u62 62) u124 124) u126 126),Z353,Z353⟩,⟨Z1254,(R Z5739 u120 120),Z1254,Z1254⟩,⟨(R Z2101 u120 120),(R (R Z7302 u16 16) u80 80),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u109 Z3147 109)⟩,⟨⟨Z615,Z4936,Z615,Z615⟩,⟨Z1518,(R (R (R Z5866 u62 62) u124 124) u126 126),Z1518,Z1518⟩,⟨(R u45 Z2306 45),(R (R Z7389 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3528⟩,⟨⟨Z993,Z5263,Z993,Z993⟩,⟨Z1754,(R Z6783 u28 28),Z1754,Z1754⟩,⟨Z2522,(R Z7578 u28 28),Z2522,Z2522⟩,Z3828⟩⟩,⟨⟨⟨Z178,(R (R Z4508 u62 62) u126 126),Z178,Z178⟩,⟨(R u87 Z1176 87),(R (R Z5503 u120 120) u124 124),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2021,(R Z7012 u70 70),Z2021,Z2021⟩,Z2846⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z4783,(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨(R u26 Z1326 26),(R Z5764 u120 120),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2202,(R (R Z7326 u16 16) u80 80),Z2202,Z2202⟩,Z3263⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z5007,(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1579,(R (R (R Z6255 u16 16) u28 28) u80 80),Z1579,Z1579⟩,⟨(R u109 Z2325 109),Z7419,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3619⟩,⟨⟨Z1026,Z5286,Z1026,Z1026⟩,⟨(R u43 Z1789 43),Z6824,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2556 113),Z7635,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3885,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1031,(R Z5299 u120 120),Z1031,Z1031⟩,⟨Z1833,Z6849,Z1833,Z1833⟩,⟨(R u49 Z2579 49),(R Z7647 u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z184,(R (R Z4547 u62 62) u126 126),Z184,Z184⟩,⟨(R u87 Z1181 87),(R (R Z5508 u62 62) u126 126),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2029,(R Z7032 u70 70),Z2029,Z2029⟩,Z2859⟩,⟨⟨(R u65 Z437 65),Z4807,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1371,(R Z5779 u120 120),Z1371,Z1371⟩,⟨(R u43 Z2212 43),(R (R (R Z7333 u16 16) u28 28) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u128 (R (R Z3314 u120 120) u126 126) 128)⟩,⟨⟨Z724,Z5020,Z724,Z724⟩,⟨Z1591,(R Z6310 u28 28),Z1591,Z1591⟩,⟨(R u45 Z2330 45),Z7429,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4048,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1076,Z5364,Z1076,Z1076⟩,⟨Z1870,(R (R (R Z6923 u16 16) u70 70) u80 80),Z1870,Z1870⟩,⟨Z2651,Z7708,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4616 u62 62) u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1198 87),(R (R Z5685 u62 62) u126 126),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2056,(R (R (R Z7178 u16 16) u28 28) u80 80),Z2056,Z2056⟩,(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,⟨⟨(R u43 Z522 43),(R Z4864 u120 120),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1411,(R (R Z5809 u62 62) u126 126),Z1411,Z1411⟩,⟨(R u107 Z2237 107),(R (R (R Z7355 u16 16) u28 28) u80 80),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3382⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5055 u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1614,Z6614,Z1614,Z1614⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7459,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4236,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1106,(R (R Z5410 u62 62) u126 126),Z1106,Z1106⟩,⟨(R u109 Z1924 109),(R Z6943 u70 70),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2718 113),(R Z7761 u28 28),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u87 Z334 87),(R (R Z4688 u62 62) u126 126),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1228 87),(R Z5713 u120 120),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2079,Z7263,Z2079,Z2079⟩,(R Z3047 u124 124)⟩,⟨⟨(R Z589 u28 28),(R (R Z4896 u62 62) u126 126),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1471,(R (R Z5847 u120 120) u124 124),Z1471,Z1471⟩,⟨(R u107 Z2269 107),(R (R Z7373 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3489⟩,⟨⟨Z960,Z5252,Z960,Z960⟩,⟨Z1662,(R (R Z6770 u16 16) u80 80),Z1662,Z1662⟩,⟨(R u113 Z2511 113),(R Z7526 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3765⟩⟩,⟨⟨⟨Z161,(R (R Z4308 u62 62) u126 126),Z161,Z161⟩,⟨Z1132,Z5481,Z1132,Z1132⟩,⟨Z1986,(R (R Z6995 u28 28) u70 70),Z1986,Z1986⟩,⟨Z2787,Z7803,Z2787,Z2787⟩⟩,⟨⟨Z360,Z4742,Z360,Z360⟩,⟨(R Z1304 u90 90),(R (R Z5747 u120 120) u124 124),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7308 u16 16) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4964 u62 62) u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u26 Z1530 26),(R (R (R Z5872 u62 62) u124 124) u126 126),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 Z2312 45),Z7399,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3574⟩,⟨⟨Z1002,Z5268,Z1002,Z1002⟩,⟨Z1770,Z6793,Z1770,Z1770⟩,⟨(R u49 Z2528 49),(R Z7595 u28 28),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3984,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1035,Z5306,Z1035,Z1035⟩,⟨Z1847,Z6869,Z1847,Z1847⟩,⟨(R u113 Z2604 113),Z7656,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z188,Z4558,Z188,Z188⟩,⟨(R u87 Z1185 87),Z5657,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2043,(R (R Z7059 u16 16) u80 80),Z2043,Z2043⟩,(R Z2866 u64 64)⟩,⟨⟨(R u26 Z462 26),Z4840,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1388,(R (R (R Z5786 u62 62) u124 124) u126 126),Z1388,Z1388⟩,⟨(R u43 Z2222 43),(R (R Z7337 u16 16) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3325⟩,⟨⟨(R Z749 u16 16),(R Z5025 u120 120),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1602,Z6478,Z1602,Z1602⟩,⟨(R u109 Z2357 109),Z7435,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4080,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1093,Z5373,Z1093,Z1093⟩,⟨Z1879,(R (R (R Z6927 u16 16) u70 70) u80 80),Z1879,Z1879⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7733 u28 28),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R Z268 u14 14),Z4632,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1212,(R Z5698 u120 120),Z1212,Z1212⟩,⟨Z2060,Z7191,Z2060,Z2060⟩,(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,⟨⟨(R u107 Z547 107),Z4871,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1447,(R (R Z5816 u62 62) u126 126),Z1447,Z1447⟩,⟨(R u107 Z2241 107),(R (R (R Z7359 u16 16) u28 28) u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3432⟩,⟨⟨(R u26 Z894 26),Z5199,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u87 Z1618 87),Z6678,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7471,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4245 u62 62) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1110,(R (R (R Z5415 u62 62) u124 124) u126 126),Z1110,Z1110⟩,⟨Z1943,(R Z6962 u70 70),Z1943,Z1943⟩,⟨Z2734,Z7772,Z2734,Z2734⟩⟩,⟨⟨Z341,(R (R Z4704 u62 62) u126 126),Z341,Z341⟩,⟨(R u87 Z1233 87),(R Z5722 u124 124),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2088,(R (R Z7294 u16 16) u80 80),Z2088,Z2088⟩,(R Z3076 u28 28)⟩,⟨⟨Z594,(R (R (R Z4901 u62 62) u124 124) u126 126),Z594,Z594⟩,⟨Z1499,(R Z5853 u120 120),Z1499,Z1499⟩,⟨(R u107 Z2275 107),(R (R Z7378 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3501⟩,⟨⟨Z970,(R (R Z5256 u62 62) u126 126),Z970,Z970⟩,⟨(R Z1672 u80 80),(R (R Z6774 u16 16) u80 80),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u113 Z2515 113),Z7541,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3799⟩⟩,⟨⟨⟨Z167,Z4470,Z167,Z167⟩,⟨(R Z1142 u70 70),Z5487,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R Z1993 u70 70),(R Z7001 u70 70),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R Z2813 u23 23),Z7824,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z369,Z4768,Z369,Z369⟩,⟨(R u26 Z1313 26),(R Z5751 u124 124),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2177,(R (R Z7315 u16 16) u80 80),Z2177,Z2177⟩,Z3237⟩,⟨⟨(R u109 Z657 109),Z4994,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u78 Z1559 78),(R Z6066 u70 70),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2317 109),Z7406,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3591⟩,⟨⟨(R Z1015 u28 28),Z5276,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1775,Z6801,Z1775,Z1775⟩,⟨(R u113 Z2549 113),Z7602,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4016,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1039,(R Z5311 u124 124),Z1039,Z1039⟩,⟨Z1856,(R (R (R Z6901 u16 16) u70 70) u80 80),Z1856,Z1856⟩,⟨(R u113 Z2617 113),Z7680,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z192,(R Z4578 u124 124),Z192,Z192⟩,⟨(R u87 Z1190 87),(R (R Z5661 u62 62) u126 126),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2048,(R (R Z7066 u16 16) u80 80),Z2048,Z2048⟩,(R u113 Z2928 113)⟩,⟨⟨(R u78 Z492 78),(R (R Z4847 u62 62) u126 126),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1394,(R Z5792 u120 120),Z1394,Z1394⟩,⟨(R u107 Z2226 107),(R (R Z7341 u16 16) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3351⟩,⟨⟨(R Z773 u80 80),(R Z5038 u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u87 Z1606 87),(R Z6537 u28 28),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7449 u28 28),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4108 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1098,Z5382,Z1098,Z1098⟩,⟨Z1885,(R Z6933 u70 70),Z1885,Z1885⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7738 u28 28),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z300,(R (R Z4644 u62 62) u126 126),Z300,Z300⟩,⟨Z1216,(R (R Z5702 u120 120) u124 124),Z1216,Z1216⟩,⟨Z2064,(R Z7217 u28 28),Z2064,Z2064⟩,(R u43 Z3007 43)⟩,⟨⟨(R u107 Z556 107),Z4878,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z5828 u120 120),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u43 Z2245 43),(R (R Z7364 u16 16) u80 80),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3437⟩,⟨⟨(R Z930 u90 90),Z5207,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z6722 u70 70),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u128 Z2478 128),Z7480,(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4252,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1114,(R (R Z5452 u62 62) u126 126),Z1114,Z1114⟩,⟨Z1966,(R Z6968 u70 70),Z1966,Z1966⟩,⟨Z2770,Z7782,Z2770,Z2770⟩⟩,⟨⟨(R u87 Z345 87),(R (R (R Z4714 u62 62) u120 120) u126 126),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1241,(R Z5735 u124 124),Z1241,Z1241⟩,⟨(R Z2098 u120 120),(R (R Z7298 u16 16) u80 80),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z612 u80 80),Z4928,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1515,(R (R (R Z5860 u62 62) u124 124) u126 126),Z1515,Z1515⟩,⟨(R u45 Z2299 45),(R (R Z7385 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3519⟩,⟨⟨Z989,Z5260,Z989,Z989⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6779,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2519 113),Z7569,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3820⟩⟩,⟨⟨⟨Z175,(R Z4500 u120 120),Z175,Z175⟩,⟨(R Z1146 u70 70),(R Z5495 u120 120),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2017,(R Z7005 u70 70),Z2017,Z2017⟩,(R Z2834 u120 120)⟩,⟨⟨Z386,Z4775,Z386,Z386⟩,⟨(R u26 Z1317 26),(R Z5757 u120 120),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2197,(R (R Z7323 u16 16) u80 80),Z2197,Z2197⟩,(R u128 Z3242 128)⟩,⟨⟨(R u109 Z664 109),Z5001,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1575,(R (R Z6246 u16 16) u80 80),Z1575,Z1575⟩,⟨(R u109 Z2322 109),Z7414,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3616⟩,⟨⟨Z1019,(R Z5282 u124 124),Z1019,Z1019⟩,⟨Z1781,Z6813,Z1781,Z1781⟩,⟨(R u113 Z2553 113),Z7628,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4038 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1065 u23 23),Z5353,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1863,(R (R (R Z6919 u16 16) u70 70) u80 80),Z1863,Z1863⟩,⟨Z2646,(R Z7695 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u1 Z200 1),Z4596,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1194 87),Z5671,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2052,(R (R Z7173 u16 16) u80 80),Z2052,Z2052⟩,Z2946⟩,⟨⟨(R u78 Z503 78),Z4853,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1407,Z5802,Z1407,Z1407⟩,⟨(R u107 Z2230 107),(R (R Z7348 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3372⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5046,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1610,Z6578,Z1610,Z1610⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7455,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3686⟩⟩,⟨⟨⟨(R Z87 u70 70),Z4196,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1102,(R (R Z5395 u62 62) u126 126),Z1102,Z1102⟩,⟨Z1889,(R Z6938 u70 70),Z1889,Z1889⟩,⟨(R u113 Z2708 113),(R Z7749 u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z328,Z4676,Z328,Z328⟩,⟨Z1220,(R Z5706 u124 124),Z1220,Z1220⟩,⟨Z2068,Z7239,Z2068,Z2068⟩,(R u107 Z3041 107)⟩,⟨⟨Z565,(R (R Z4887 u62 62) u126 126),Z565,Z565⟩,⟨Z1466,(R (R (R Z5835 u62 62) u124 124) u126 126),Z1466,Z1466⟩,⟨(R u43 Z2249 43),(R (R Z7368 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3464⟩,⟨⟨(R Z934 u90 90),Z5221,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1652,(R (R Z6766 u16 16) u80 80),Z1652,Z1652⟩,⟨(R u113 Z2507 113),Z7496,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3761⟩⟩,⟨⟨⟨Z146,Z4284,Z146,Z146⟩,⟨Z1123,(R (R Z5471 u62 62) u126 126),Z1123,Z1123⟩,⟨Z1972,(R Z6980 u70 70),Z1972,Z1972⟩,⟨(R Z2783 u120 120),Z7791,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z354,(R (R (R Z4724 u62 62) u124 124) u126 126),Z354,Z354⟩,⟨(R u26 Z1255 26),(R (R Z5741 u62 62) u126 126),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7303 u16 16) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z616 u80 80),Z4941,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1519,(R Z5867 u124 124),Z1519,Z1519⟩,⟨(R u45 Z2307 45),(R (R Z7390 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3546⟩,⟨⟨Z995,(R Z5264 u120 120),Z995,Z995⟩,⟨Z1755,Z6784,Z1755,Z1755⟩,⟨(R u49 Z2523 49),Z7579,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3829⟩⟩,⟨⟨⟨Z179,Z4520,Z179,Z179⟩,⟨(R u87 Z1177 87),(R (R (R Z5504 u62 62) u120 120) u126 126),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2022,(R Z7023 u70 70),Z2022,Z2022⟩,Z2847⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z4789,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R u26 Z1327 26),(R (R Z5766 u62 62) u126 126),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2203,(R (R Z7327 u16 16) u80 80),Z2203,Z2203⟩,(R u128 Z3300 128)⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z5009 u124 124),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1582,(R (R Z6260 u16 16) u80 80),Z1582,Z1582⟩,⟨(R u109 Z2326 109),Z7420,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3620⟩,⟨⟨Z1027,(R Z5288 u120 120),Z1027,Z1027⟩,⟨(R u107 Z1815 107),Z6827,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2557 113),Z7638,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3886,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1032,(R (R Z5301 u62 62) u126 126),Z1032,Z1032⟩,⟨Z1837,Z6850,Z1837,Z1837⟩,⟨(R u49 Z2588 49),(R Z7648 u28 28),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z185,(R (R Z4548 u62 62) u126 126),Z185,Z185⟩,⟨(R u87 Z1182 87),Z5653,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2032,(R (R Z7053 u16 16) u80 80),Z2032,Z2032⟩,(R Z2861 u64 64)⟩,⟨⟨(R u65 Z440 65),(R Z4810 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1383 u28 28),(R (R Z5781 u62 62) u126 126),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2213 43),(R (R Z7334 u16 16) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩,⟨⟨(R Z746 u16 16),Z5021,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1599,Z6314,Z1599,Z1599⟩,⟨(R u45 Z2331 45),Z7430,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4056,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1077,(R Z5369 u120 120),Z1077,Z1077⟩,⟨Z1874,(R (R (R Z6924 u16 16) u70 70) u80 80),Z1874,Z1874⟩,⟨Z2664,Z7710,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z239 65),Z4620,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1199 87),(R (R Z5691 u62 62) u126 126),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2057,(R (R Z7179 u16 16) u80 80),Z2057,Z2057⟩,(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,⟨⟨(R u43 Z531 43),(R (R Z4866 u62 62) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1412,(R (R Z5811 u120 120) u124 124),Z1412,Z1412⟩,⟨(R u107 Z2238 107),(R (R (R Z7356 u16 16) u28 28) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3392⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5056 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u87 Z1615 87),Z6618,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2435,Z7463,Z2435,Z2435⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4238 u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1107,(R (R Z5412 u120 120) u124 124),Z1107,Z1107⟩,⟨(R u109 Z1925 109),(R Z6950 u70 70),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2719 113),(R Z7763 u28 28),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z335,(R Z4696 u120 120),Z335,Z335⟩,⟨(R u87 Z1229 87),(R (R Z5715 u62 62) u126 126),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2080,Z7285,Z2080,Z2080⟩,(R Z3073 u64 64)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z4898 u120 120) u124 124),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1477,(R (R (R Z5848 u62 62) u120 120) u126 126),Z1477,Z1477⟩,⟨(R u107 Z2270 107),(R (R Z7374 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3495⟩,⟨⟨(R u87 Z967 87),Z5253,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u128 Z1664 128),(R (R Z6771 u16 16) u80 80),(R u128 Z1664 128),(R u128 Z1664 128)⟩,⟨(R u113 Z2512 113),(R Z7527 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3767⟩⟩,⟨⟨⟨Z162,(R Z4360 u124 124),Z162,Z162⟩,⟨Z1134,(R Z5484 u120 120),Z1134,Z1134⟩,⟨Z1990,(R (R Z6996 u28 28) u70 70),Z1990,Z1990⟩,⟨Z2790,Z7808,Z2790,Z2790⟩⟩,⟨⟨Z363,Z4744,Z363,Z363⟩,⟨(R Z1305 u90 90),(R (R (R Z5748 u62 62) u120 120) u126 126),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2155,(R (R (R Z7310 u16 16) u28 28) u80 80),Z2155,Z2155⟩,(R Z3234 u64 64)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4965,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1547,(R (R Z5967 u16 16) u80 80),Z1547,Z1547⟩,⟨(R u109 Z2314 109),(R Z7401 u28 28),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3575⟩,⟨⟨Z1005,Z5271,Z1005,Z1005⟩,⟨Z1771,Z6794,Z1771,Z1771⟩,⟨(R u49 Z2529 49),Z7599,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4004,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1036,(R (R Z5307 u120 120) u124 124),Z1036,Z1036⟩,⟨Z1849,Z6875,Z1849,Z1849⟩,⟨(R u113 Z2605 113),Z7662,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z189,Z4566,Z189,Z189⟩,⟨(R u87 Z1186 87),Z5658,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2044,(R (R Z7060 u16 16) u80 80),Z2044,Z2044⟩,(R u49 Z2902 49)⟩,⟨⟨(R u26 Z473 26),Z4843,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1389,(R (R Z5788 u62 62) u126 126),Z1389,Z1389⟩,⟨(R u43 Z2223 43),(R (R Z7338 u16 16) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3335⟩,⟨⟨Z750,(R Z5026 u124 124),Z750,Z750⟩,⟨(R u87 Z1603 87),Z6482,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7442,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4088,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1095,(R Z5378 u120 120),Z1095,Z1095⟩,⟨Z1880,(R (R (R Z6928 u16 16) u70 70) u80 80),Z1880,Z1880⟩,⟨(R Z2677 u120 120),(R Z7734 u28 28),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4636 u120 120),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1213,(R Z5699 u124 124),Z1213,Z1213⟩,⟨Z2061,(R Z7192 u28 28),Z2061,Z2061⟩,Z2999⟩,⟨⟨(R u107 Z548 107),(R Z4872 u120 120),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1456,(R Z5819 u120 120),Z1456,Z1456⟩,⟨Z2242,(R (R (R Z7360 u16 16) u28 28) u80 80),Z2242,Z2242⟩,Z3433⟩,⟨⟨Z906,(R Z5204 u120 120),Z906,Z906⟩,⟨Z1625,Z6690,Z1625,Z1625⟩,⟨(R (R Z2459 u16 16) u64 64),Z7474,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4246 u62 62) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1111,(R (R Z5417 u62 62) u126 126),Z1111,Z1111⟩,⟨Z1950,(R Z6965 u70 70),Z1950,Z1950⟩,⟨Z2737,Z7774,Z2737,Z2737⟩⟩,⟨⟨(R u87 Z342 87),Z4708,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1235 87),(R (R Z5723 u62 62) u126 126),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2090,(R (R Z7295 u16 16) u80 80),Z2090,Z2090⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨Z599,(R (R Z4903 u62 62) u126 126),Z599,Z599⟩,⟨Z1500,(R (R Z5855 u62 62) u126 126),Z1500,Z1500⟩,⟨(R u107 Z2277 107),(R (R Z7381 u16 16) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3506⟩,⟨⟨Z971,Z5257,Z971,Z971⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6775 u16 16) u80 80),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2516 113),Z7552,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3800⟩⟩,⟨⟨⟨Z172,Z4472,Z172,Z172⟩,⟨Z1143,(R Z5490 u120 120),Z1143,Z1143⟩,⟨(R Z1994 u70 70),(R Z7002 u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u87 Z2828 87),Z7833,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z372,Z4769,Z372,Z372⟩,⟨(R u26 Z1314 26),(R (R Z5752 u62 62) u126 126),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2178,(R (R Z7320 u16 16) u80 80),Z2178,Z2178⟩,(R u128 Z3238 128)⟩,⟨⟨(R u109 Z659 109),(R Z4998 u120 120),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z6094 u70 70),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 Z2319 109),Z7408,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3613⟩,⟨⟨Z1016,Z5277,Z1016,Z1016⟩,⟨Z1778,Z6802,Z1778,Z1778⟩,⟨(R u113 Z2550 113),Z7608,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4032,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1040,(R (R Z5312 u62 62) u126 126),Z1040,Z1040⟩,⟨Z1858,(R (R Z6907 u28 28) u70 70),Z1858,Z1858⟩,⟨Z2628,Z7683,Z2628,Z2628⟩⟩,⟨⟨Z193,(R (R Z4582 u62 62) u126 126),Z193,Z193⟩,⟨(R u87 Z1191 87),Z5662,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2049,Z7086,Z2049,Z2049⟩,(R u113 Z2934 113)⟩,⟨⟨(R u78 Z496 78),Z4848,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1395,(R (R Z5794 u62 62) u126 126),Z1395,Z1395⟩,⟨(R u107 Z2227 107),(R (R (R Z7343 u16 16) u28 28) u80 80),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3352⟩,⟨⟨(R Z774 u80 80),(R (R Z5040 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u87 Z1607 87),(R Z6538 u28 28),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7450 u28 28),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4112 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1099,Z5384,Z1099,Z1099⟩,⟨Z1886,(R Z6934 u70 70),Z1886,Z1886⟩,⟨(R u49 Z2682 49),(R Z7739 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z304,(R Z4658 u120 120),Z304,Z304⟩,⟨Z1217,(R (R (R Z5703 u62 62) u120 120) u126 126),Z1217,Z1217⟩,⟨Z2065,(R Z7228 u28 28),Z2065,Z2065⟩,(R u43 Z3009 43)⟩,⟨⟨(R u107 Z557 107),(R Z4879 u120 120),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R Z5830 u62 62) u126 126),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u43 Z2246 43),(R (R Z7365 u16 16) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3439⟩,⟨⟨(R Z931 u90 90),Z5215,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z6732 u16 16) u80 80),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R Z2483 u80 80),Z7481,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4268,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1115,Z5456,Z1115,Z1115⟩,⟨Z1967,(R (R Z6972 u28 28) u70 70),Z1967,Z1967⟩,⟨Z2779,Z7783,Z2779,Z2779⟩⟩,⟨⟨(R u87 Z346 87),(R (R (R Z4716 u62 62) u120 120) u126 126),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1244,(R (R Z5736 u62 62) u126 126),Z1244,Z1244⟩,⟨(R Z2099 u120 120),(R (R Z7299 u16 16) u80 80),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z613 u80 80),(R Z4934 u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1516,(R (R Z5862 u62 62) u126 126),Z1516,Z1516⟩,⟨(R u45 Z2300 45),(R (R Z7386 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3521⟩,⟨⟨Z990,Z5261,Z990,Z990⟩,⟨Z1731,Z6780,Z1731,Z1731⟩,⟨(R u113 Z2520 113),Z7574,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3825⟩⟩,⟨⟨⟨Z176,(R Z4504 u124 124),Z176,Z176⟩,⟨(R Z1147 u70 70),(R (R Z5497 u62 62) u126 126),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z2018,(R Z7006 u70 70),Z2018,Z2018⟩,Z2841⟩,⟨⟨Z389,(R Z4780 u120 120),Z389,Z389⟩,⟨(R u26 Z1324 26),(R (R Z5759 u62 62) u126 126),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2200,(R (R Z7324 u16 16) u80 80),Z2200,Z2200⟩,(R u128 Z3244 128)⟩,⟨⟨(R u78 Z703 78),Z5002,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1576,(R (R (R Z6253 u16 16) u28 28) u80 80),Z1576,Z1576⟩,⟨(R u109 Z2323 109),Z7417,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3617⟩,⟨⟨Z1021,(R (R Z5283 u62 62) u126 126),Z1021,Z1021⟩,⟨Z1782,(R Z6819 u28 28),Z1782,Z1782⟩,⟨(R u113 Z2554 113),(R Z7633 u28 28),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4040 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1070 87),(R (R Z5361 u62 62) u126 126),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1864,(R (R (R Z6920 u16 16) u70 70) u80 80),Z1864,Z1864⟩,⟨Z2647,Z7701,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z231 65),(R Z4608 u120 120),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1195 87),(R Z5676 u120 120),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2053,(R (R Z7175 u16 16) u80 80),Z2053,Z2053⟩,(R u26 Z2950 26)⟩,⟨⟨(R Z509 u90 90),(R Z4856 u124 124),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1408,(R Z5803 u120 120),Z1408,Z1408⟩,⟨(R u107 Z2232 107),(R (R Z7351 u16 16) u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3373⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5049 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1611,Z6594,Z1611,Z1611⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7456,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3688⟩⟩,⟨⟨⟨Z88,Z4220,Z88,Z88⟩,⟨Z1103,(R (R Z5401 u62 62) u126 126),Z1103,Z1103⟩,⟨Z1890,(R Z6940 u70 70),Z1890,Z1890⟩,⟨(R u113 Z2712 113),(R Z7754 u28 28),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u87 Z329 87),(R Z4680 u120 120),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1221,(R (R Z5707 u62 62) u126 126),Z1221,Z1221⟩,⟨Z2069,Z7246,Z2069,Z2069⟩,(R u107 Z3042 107)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4890 u120 120),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1467,(R (R Z5837 u62 62) u126 126),Z1467,Z1467⟩,⟨(R u43 Z2250 43),(R (R Z7370 u16 16) u80 80),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3465⟩,⟨⟨Z936,Z5247,Z936,Z936⟩,⟨(R u128 Z1655 128),(R (R Z6767 u16 16) u80 80),(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R u113 Z2508 113),(R Z7502 u28 28),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3762⟩⟩,⟨⟨⟨Z158,Z4292,Z158,Z158⟩,⟨Z1125,(R Z5477 u120 120),Z1125,Z1125⟩,⟨Z1975,(R (R Z6982 u28 28) u70 70),Z1975,Z1975⟩,⟨(R (R Z2784 u120 120) u126 126),Z7792,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z356,(R Z4728 u124 124),Z356,Z356⟩,⟨Z1293,Z5742,Z1293,Z1293⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7304 u16 16) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z617 u80 80),(R (R Z4950 u62 62) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u26 Z1520 26),(R (R Z5868 u62 62) u126 126),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 Z2309 45),(R (R Z7392 u16 16) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3563⟩,⟨⟨Z996,(R Z5265 u124 124),Z996,Z996⟩,⟨Z1756,Z6785,Z1756,Z1756⟩,⟨(R u49 Z2524 49),Z7584,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3830⟩⟩,⟨⟨⟨Z180,Z4536,Z180,Z180⟩,⟨(R u87 Z1178 87),(R Z5505 u120 120),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2023,(R Z7027 u70 70),Z2023,Z2023⟩,Z2852⟩,⟨⟨(R Z402 u70 70),(R Z4796 u124 124),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R (R u26 Z1330 26) u28 28),(R (R Z5772 u62 62) u126 126),(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨Z2204,(R (R Z7328 u16 16) u80 80),Z2204,Z2204⟩,(R u128 (R (R (R Z3311 u120 120) u124 124) u126 126) 128)⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R Z5010 u62 62) u126 126),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1584,(R (R Z6261 u16 16) u80 80),Z1584,Z1584⟩,⟨(R u109 Z2327 109),Z7421,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3632⟩,⟨⟨Z1028,(R (R Z5290 u62 62) u126 126),Z1028,Z1028⟩,⟨(R u107 Z1818 107),(R Z6843 u28 28),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2558 113),Z7641,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27477 ok27477)
