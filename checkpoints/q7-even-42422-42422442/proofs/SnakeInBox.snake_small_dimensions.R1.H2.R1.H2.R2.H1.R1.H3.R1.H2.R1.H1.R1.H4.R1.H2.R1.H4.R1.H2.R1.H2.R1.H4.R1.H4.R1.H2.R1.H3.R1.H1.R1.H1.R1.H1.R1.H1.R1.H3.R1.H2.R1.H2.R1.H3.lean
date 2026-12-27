import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s22064 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008906378532012060) (lf 57349) (lf 57349)) (node (lf 130304007577771) (lf 1044912086343680012) (lf 130304007577771) (lf 130304007577771)) (node (lf 8389402717) (lf 130855843250256) (lf 8389402717) (lf 8389402717)) (lf 3522833)) (node (node (lf 2885804043) (lf 116559507521576) (lf 2885804043) (lf 2885804043)) (node (lf 3825655849) (lf 12617678868) (lf 3825655849) (lf 3825655849)) (lf 7449927719) (lf 3318163)) (node (node (lf 1261021641035644936) (lf 136355548954736) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 106115691421857) (lf 846770199440212004) (lf 106115691421857) (lf 106115691421857)) (lf 69826438291535) (lf 11275624488)) (node (node (lf 127005875298439) (lf 6494001586253917896712) (lf 127005875298439) (lf 127005875298439)) (node (lf 53331750412361) (lf 1098975073886732336) (lf 53331750412361) (lf 53331750412361)) (lf 8121147495) (lf 8264916047727113371672))) (node (node (node (lf 1597587) (lf 1117005965339246620) (lf 1597587) (lf 1597587)) (node (lf 130304812884109) (lf 8707908114877520871436) (lf 130304812884109) (lf 130304812884109)) (lf 1843297) (lf 3178789)) (node (node (lf 94567463469188) (lf 100067101294636) (lf 94567463469188) (lf 94567463469188)) (node (lf 66524279021593) (lf 11007164452) (lf 66524279021593) (lf 66524279021593)) (lf 136905372803303) (lf 3309929)) (node (node (lf 1269899) (lf 9372062982216054931510) (lf 1269899) (lf 1269899)) (node (lf 1026937276696404162) (lf 12617809956) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 62129856946225) (lf 16913031292)) (node (node (lf 57727112241161) (lf 78074720927756) (lf 57727112241161) (lf 57727112241161)) (node (lf 132506252353743) (lf 130853695766576) (lf 132506252353743) (lf 132506252353743)) (lf 8523833451) (lf 9371765728147973521432))) (node (node (node (lf 11074117765) (lf 8264898036627138740254) (lf 11074117765) (lf 11074117765)) (node (lf 132504104607917) (lf 129751902421006) (lf 132504104607917) (lf 132504104607917)) (lf 1876131) (lf 3391797)) (node (node (lf 5435940873) (lf 9298167914032467279916) (lf 5435940873) (lf 5435940873)) (node (lf 1126003272882405530) (lf 96767761121328) (lf 1126003272882405530) (lf 1126003272882405530)) (lf 7181262891) (lf 3219847)) (node (node (lf 104464276209806) (lf 9150512912042392404040) (lf 104464276209806) (lf 104464276209806)) (node (lf 15638077641) (lf 129753513033766) (lf 15638077641) (lf 15638077641)) (lf 132507057856721) (lf 1008922871206674499)) (node (node (lf 128104447402121) (lf 882793497290637324) (lf 128104447402121) (lf 128104447402121)) (node (lf 134704470204565) (lf 134152364916786) (lf 134704470204565) (lf 134704470204565)) (lf 139105067245757) (lf 900806791724777500))) (node (node (node (lf 2751668233) (lf 7084369466302363254814) (lf 2751668233) (lf 2751668233)) (node (lf 3825508373) (lf 93468420816916) (lf 3825508373) (lf 3825508373)) (lf 7315693637) (lf 3408201)) (node (node (lf 5704491029) (lf 131954281152576) (lf 5704491029) (lf 5704491029)) (node (lf 106115691372703) (lf 1062957274937262148) (lf 106115691372703) (lf 106115691372703)) (lf 139104396091627) (lf 900827138058944536)) (node (node (lf 1466531) (lf 630578718380752904) (lf 1466531) (lf 1466531)) (node (lf 100948774286038799349235726) (lf 1098981674580869162) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 68727597867093) (lf 1116976278524887064)) (node (node (lf 11611234443) (lf 765688906225369100) (lf 11611234443) (lf 11611234443)) (node (lf 2039961) (lf 13960183888) (lf 2039961) (lf 2039961)) (lf 17114808558) (lf 11543085084)))) (node (node (node (node (lf 1106053) (lf 1008911876090232860) (lf 1106053) (lf 1106053)) (node (lf 103915460059277) (lf 1044938477039058956) (lf 103915460059277) (lf 103915460059277)) (node (lf 6241820701) (lf 130857453863016) (lf 6241820701) (lf 6241820701)) (lf 3490073)) (node (node (lf 13624254603) (lf 139649252048936) (lf 13624254603) (lf 13624254603)) (node (lf 35737953558553) (lf 8707908119275567382548) (lf 35737953558553) (lf 35737953558553)) (lf 16040911015) (lf 3473761)) (node (node (lf 88520954912905) (lf 139654620758136) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115624304816) (lf 792723698129174564) (lf 106115624304816) (lf 106115624304816)) (lf 132507192058063) (lf 1080956277062393896)) (node (node (lf 8486322021408760414342) (lf 7010555456314998652936) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6510223433) (lf 12617908272) (lf 6510223433) (lf 6510223433)) (lf 2039929) (lf 109961363914776))) (node (node (node (lf 2483101701) (lf 1144030862041055260) (lf 2483101701) (lf 2483101701)) (node (lf 8707709974640019669132) (lf 134149814779916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 193520556818512) (lf 3162407)) (node (node (lf 1171471) (lf 131952938975276) (lf 1171471) (lf 1171471)) (node (lf 12685041835) (lf 1062940782262845478) (lf 12685041835) (lf 12685041835)) (lf 136905372803241) (lf 3162479)) (node (node (lf 1279072873654468620) (lf 9150539929242110165056) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 5302198343) (lf 129753378816036) (lf 5302198343) (lf 5302198343)) (lf 62129722695761) (lf 878307492667850806)) (node (node (lf 31338833158153) (lf 6567707499954620760076) (lf 31338833158153) (lf 31338833158153)) (node (lf 131955422773448) (lf 11945836594) (lf 131955422773448) (lf 131955422773448)) (lf 2072827) (lf 9371810764144247308312))) (node (node (node (lf 13221798021) (lf 9150359766565317345310) (lf 13221798021) (lf 13221798021)) (node (lf 131954281685164) (lf 87970862792724) (lf 131954281685164) (lf 131954281685164)) (lf 1990891) (lf 3375425)) (node (node (lf 5436219405) (lf 9372080991117006307372) (lf 5436219405) (lf 5436219405)) (node (lf 16980091053) (lf 11812470832) (lf 16980091053) (lf 16980091053)) (lf 15906726059) (lf 3473789)) (node (node (lf 123708011454617) (lf 9150593983432754987092) (lf 123708011454617) (lf 123708011454617)) (node (lf 614411) (lf 96768432144426) (lf 614411) (lf 614411)) (lf 1085498367919587536) (lf 1144052856904466556)) (node (node (lf 128104984289417) (lf 10738565132) (lf 128104984289417) (lf 128104984289417)) (node (lf 581655) (lf 1044949469739221048) (lf 581655) (lf 581655)) (lf 139104127525053) (lf 1134993975837704220))) (node (node (node (lf 79791760605869319544422404) (lf 7822284265248361283614) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1387139474911428628) (lf 8560081965106489327636) (lf 1387139474911428628) (lf 1387139474911428628)) (lf 16443580645) (lf 3391821)) (node (node (lf 954846693886673028) (lf 116561655005256) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 17114325175) (lf 1062977066146562152) (lf 17114325175) (lf 17114325175)) (lf 132507057823917) (lf 107213926793244)) (node (node (lf 95119098552453) (lf 846754804398145544) (lf 95119098552453) (lf 95119098552453)) (node (lf 114912858300559) (lf 127554758180906) (lf 114912858300559) (lf 114912858300559)) (lf 139104933028083) (lf 6715326495137909162008)) (node (node (lf 26941055131685) (lf 6567833600744187363340) (lf 26941055131685) (lf 26941055131685)) (node (lf 1007691) (lf 16376103028) (lf 1007691) (lf 1007691)) (lf 140204511707326) (lf 1144008871808172060)))) (node (node (node (node (lf 1597573) (lf 1144019866924613660) (lf 1597573) (lf 1597573)) (node (lf 97318390243469) (lf 12617613324) (lf 97318390243469) (lf 97318390243469)) (lf 15101305045) (lf 3440925)) (node (node (lf 13624500363) (lf 8855301938875533361192) (lf 13624500363) (lf 13624500363)) (node (lf 4362543145) (lf 129752305074196) (lf 4362543145) (lf 4362543145)) (lf 62129453998121) (lf 3162467)) (node (node (lf 87971199090824) (lf 8265006136212335362102) (lf 87971199090824) (lf 87971199090824)) (node (lf 106115489988768) (lf 801730897383931940) (lf 106115489988768) (lf 106115489988768)) (lf 1144046262788374758) (lf 13087801408)) (node (node (lf 31338833174565) (lf 1044909887320424456) (lf 31338833174565) (lf 31338833174565)) (node (lf 794705) (lf 8707800048277673082928) (lf 794705) (lf 794705)) (lf 1693419988264484920) (lf 131951596797976))) (node (node (node (lf 4630618117) (lf 1144037459110920220) (lf 4630618117) (lf 4630618117)) (node (lf 7583703085) (lf 792721504877281294) (lf 7583703085) (lf 7583703085)) (lf 843877) (lf 3162411)) (node (node (lf 927828394254614662) (lf 7379517379178834346028) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16845873323) (lf 93469226237994) (lf 16845873323) (lf 16845873323)) (lf 9150666052579048063144) (lf 3506545)) (node (node (lf 10551960982613777399830) (lf 9150593972437638709312) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12101424440460528091144) (lf 8560081975002093977638) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 13577312605488510795824) (lf 1144021519950659638)) (node (node (lf 57728186064937) (lf 9002677717688710758412) (lf 57728186064937) (lf 57728186064937)) (node (lf 696403) (lf 114361155321906) (lf 696403) (lf 696403)) (lf 2056435) (lf 9298239960631389061144))) (node (node (node (lf 2617434119) (lf 105563719991326) (lf 2617434119) (lf 2617434119)) (node (lf 16308953267) (lf 6493992585651732906004) (lf 16308953267) (lf 16308953267)) (lf 1990819) (lf 3506497)) (node (node (lf 1225023082331226120) (lf 131953610063926) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 35738356211743) (lf 12617777208) (lf 35738356211743) (lf 35738356211743)) (lf 16846250155) (lf 3383707)) (node (node (lf 123158188531870) (lf 9372026976508780085344) (lf 123158188531870) (lf 123158188531870)) (node (lf 5436383245) (lf 9002812842170206535722) (lf 5436383245) (lf 5436383245)) (lf 1085497268139327664) (lf 10200776728)) (node (node (lf 1044928033423917192) (lf 738667308461096972) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1745097) (lf 1099005860212703288) (lf 1745097) (lf 1745097)) (lf 1139548160517701820) (lf 864783491727163420))) (node (node (node (lf 900803497552822404) (lf 9150539910550412492830) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 34638441930791) (lf 96766955749396) (lf 34638441930791) (lf 34638441930791)) (lf 15906676933) (lf 3375445)) (node (node (lf 116558434312324) (lf 131955623329876) (lf 116558434312324) (lf 116558434312324)) (node (lf 1581121) (lf 6494001601647080685604) (lf 1581121) (lf 1581121)) (lf 9298240007368016167084) (lf 107214597963804)) (node (node (lf 8412490009117514285188) (lf 738678308946083848) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114363102478478) (lf 801737494453698608) (lf 114363102478478) (lf 114363102478478)) (lf 139104933028053) (lf 9150296712871999160344)) (node (node (lf 59926403964965) (lf 8707655913298387664908) (lf 59926403964965) (lf 59926403964965)) (node (lf 2056413) (lf 129755526299716) (lf 2056413) (lf 2056413)) (lf 3326211) (lf 13825064988)))) (node (node (node (node (lf 1204363) (lf 1135017065582231580) (lf 1204363) (lf 1204363)) (node (lf 130304007577741) (lf 107761535320076) (lf 130304007577741) (lf 130304007577741)) (lf 794719) (lf 3359007)) (node (node (lf 368653) (lf 9298167911833444024360) (lf 368653) (lf 368653)) (node (lf 8120639529) (lf 90170691354660) (lf 8120639529) (lf 8120639529)) (lf 108807456308923179341512744) (lf 3342691)) (node (node (lf 1946378251) (lf 9150593966940080570422) (lf 1946378251) (lf 1946378251)) (node (lf 1614019) (lf 1062939679261130788) (lf 1614019) (lf 1614019)) (lf 1144045712696983758) (lf 15033983072)) (node (node (lf 26940786663433) (lf 8560172030501967134728) (lf 26940786663433) (lf 26940786663433)) (node (lf 7583965257) (lf 8781695110963702595632) (lf 7583965257) (lf 7583965257)) (lf 8523849851) (lf 7084369463003828371480))) (node (node (node (lf 10000343173) (lf 1144050653250650140) (lf 10000343173) (lf 10000343173)) (node (lf 7583834161) (lf 12617629710) (lf 7583834161) (lf 7583834161)) (lf 1892581) (lf 3178801)) (node (node (lf 1006739465) (lf 9371765739143089799212) (lf 1006739465) (lf 1006739465)) (node (lf 855787295240175770) (lf 1062942981286101034) (lf 855787295240175770) (lf 855787295240175770)) (lf 9150666052578913616040) (lf 3424633)) (node (node (lf 105014166282383) (lf 9372062987713613070400) (lf 105014166282383) (lf 105014166282383)) (node (lf 14027399365) (lf 12617826342) (lf 14027399365) (lf 14027399365)) (lf 132507192107185) (lf 1144021520621748288)) (node (node (lf 92919941079177) (lf 765699906978791436) (lf 92919941079177) (lf 92919941079177)) (node (lf 12544200348022960848916) (lf 127555295051826) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 1711436586065756268) (lf 9372080980121890029592))) (node (node (node (lf 11208351879) (lf 131951999451166) (lf 11208351879) (lf 11208351879)) (node (lf 7852204083) (lf 765693304271880212) (lf 7852204083) (lf 7852204083)) (lf 7852597349) (lf 3227973)) (node (node (lf 1220629) (lf 109964048269376) (lf 1220629) (lf 1220629)) (node (lf 1432213954964668446) (lf 107764757299268) (lf 1432213954964668446) (lf 1432213954964668446)) (lf 68727060930605) (lf 1597475)) (node (node (lf 352291) (lf 1540191) (lf 352291) (lf 352291)) (node (lf 12249052440094292082700) (lf 1098971775351849002) (lf 12249052440094292082700) (lf 12249052440094292082700)) (lf 137455330025650) (lf 927825091356753944)) (node (node (lf 1342130966025822242) (lf 90169349013516) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 2040033) (lf 15972810808) (lf 2040033) (lf 2040033)) (lf 14093884496544902529118) (lf 1080956277062172700))) (node (node (node (lf 900812294652502148) (lf 9372080983420424912926) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12752183474) (lf 1098959680723943444) (lf 12752183474) (lf 12752183474)) (lf 15369543845) (lf 3490133)) (node (node (lf 2080563207) (lf 131956428636256) (lf 2080563207) (lf 2080563207)) (node (lf 175926223028272) (lf 91270471270436) (lf 175926223028272) (lf 175926223028272)) (lf 1135039063399366828) (lf 139651063988252)) (node (node (lf 10847144912192706764834) (lf 6125057697579801018376) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 5436465225) (lf 97868346441776) (lf 5436465225) (lf 5436465225)) (lf 1117027414004498644) (lf 7084306412609045069848)) (node (node (lf 59926672416781) (lf 8560090967907697573900) (lf 59926672416781) (lf 59926672416781)) (node (lf 2056347) (lf 8781695128555888640080) (lf 2056347) (lf 2056347)) (lf 3326217) (lf 16643981340))))) (node (node (node (node (node (lf 90117) (lf 1116992771199516700) (lf 90117) (lf 90117)) (node (lf 103915460059301) (lf 1062926485121597452) (lf 103915460059301) (lf 103915460059301)) (node (lf 6510321693) (lf 134154378182736) (lf 6510321693) (lf 6510321693)) (lf 3375385)) (node (node (lf 9597722763) (lf 123156577386536) (lf 9597722763) (lf 9597722763)) (node (lf 3825655833) (lf 104463537258516) (lf 3825655833) (lf 3825655833)) (lf 6912794663) (lf 3375457)) (node (node (lf 1261038683667218452) (lf 138554572243056) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 106115691323553) (lf 8707628904894762926116) (lf 106115691323553) (lf 106115691323553)) (lf 13503584177088541573222) (lf 819747502097350696)) (node (node (lf 819747502366670982) (lf 8560036922513145774088) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5436465225) (lf 11811618864) (lf 5436465225) (lf 5436465225)) (lf 8121147447) (lf 9371720692151699734552))) (node (node (node (lf 7158066364012550996100) (lf 1080980466318344220) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709976289488486564) (lf 127552744914956) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1585320401457348688) (lf 3195173)) (node (node (lf 11543879818) (lf 105564659515436) (lf 11543879818) (lf 11543879818)) (node (lf 12819341491) (lf 765703206855852070) (lf 12819341491) (lf 12819341491)) (lf 128108608430249) (lf 3342697)) (node (node (lf 1279038238836817932) (lf 9372080996614564446262) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 954873085387358340) (lf 104464611000356) (lf 954873085387358340) (lf 954873085387358340)) (lf 62129856913489) (lf 17046683683)) (node (node (lf 31339370061861) (lf 720657313635139596) (lf 31339370061861) (lf 31339370061861)) (node (lf 132506252353737) (lf 134152230699056) (lf 132506252353737) (lf 132506252353737)) (lf 17114833147) (lf 7379562404179991855128))) (node (node (node (lf 13221601413) (lf 94568603549726) (lf 13221601413) (lf 13221601413)) (node (lf 132504104607913) (lf 747685509006147604) (lf 132504104607913) (lf 132504104607913)) (lf 1925351) (lf 3359031)) (node (node (lf 5436219407) (lf 9371954890327439704108) (lf 5436219407) (lf 5436219407)) (node (lf 1126004372394033306) (lf 1044931881311469616) (lf 1126004372394033306) (lf 1126004372394033306)) (lf 16040960235) (lf 3391869)) (node (node (lf 106113677910169) (lf 8855446071655795523656) (lf 106113677910169) (lf 106113677910169)) (node (lf 128107132035209) (lf 6567833617236861780010) (lf 128107132035209) (lf 128107132035209)) (lf 132507057856689) (lf 1080980466318344227)) (node (node (lf 97318121808009) (lf 936836692819181580) (lf 97318121808009) (lf 97318121808009)) (node (lf 1098999269653250196) (lf 1540152) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 139104664527069) (lf 954849988058529820))) (node (node (node (lf 4899151881) (lf 9150404802561591132190) (lf 4899151881) (lf 4899151881)) (node (lf 7852204069) (lf 6567833605142233874452) (lf 7852204069) (lf 7852204069)) (lf 7315693605) (lf 3424585)) (node (node (lf 117108257235091) (lf 136352327729216) (lf 117108257235091) (lf 117108257235091)) (node (lf 140200686117047) (lf 13154648132) (lf 140200686117047) (lf 140200686117047)) (lf 132507057873069) (lf 1135014318682636312)) (node (node (lf 1351717) (lf 846753704886501384) (lf 1351717) (lf 1351717)) (node (lf 100949364644900102929465358) (lf 12617859114) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8389599349) (lf 1134990677302804504)) (node (node (lf 15772000427) (lf 846770197829599244) (lf 15772000427) (lf 15772000427)) (node (lf 1007709) (lf 15570796648) (lf 1007709) (lf 1007709)) (lf 17114808510) (lf 1008900880973791260)))) (node (node (node (node (lf 1138821) (lf 1080969471201902620) (lf 1138821) (lf 1138821)) (node (lf 130304812884139) (lf 1062952875548573708) (lf 130304812884139) (lf 130304812884139)) (node (lf 1024093) (lf 134155988795496) (lf 1024093) (lf 1024093)) (lf 3522841)) (node (node (lf 10403045515) (lf 8264961092519480180776) (lf 10403045515) (lf 10403045515)) (node (lf 66524816023607) (lf 8781695095570539806740) (lf 66524816023607) (lf 66524816023607)) (lf 1908841) (lf 3490145)) (node (node (lf 10805780629) (lf 139654889193596) (lf 10805780629) (lf 10805780629)) (node (lf 106115624304800) (lf 8560081973902582349860) (lf 106115624304800) (lf 106115624304800)) (lf 140203907735759) (lf 12215148598)) (node (node (lf 1035927981061849222) (lf 8560081958509419560968) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7583965257) (lf 7674701315354766327856) (lf 7583965257) (lf 7583965257)) (lf 66528306077753) (lf 113259898847256))) (node (node (node (lf 4630585349) (lf 1080987063388209180) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488437388) (lf 738678309348737038) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 123709890896033) (lf 3211559)) (node (node (lf 5301854223) (lf 136350985551916) (lf 5301854223) (lf 5301854223)) (node (lf 12685041819) (lf 1098969579281874982) (lf 12685041819) (lf 12685041819)) (lf 132506789159081) (lf 3342703)) (node (node (lf 1279072873654419468) (lf 9298113881832055013440) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1646665) (lf 130852890460196) (lf 1646665) (lf 1646665)) (lf 62129722695729) (lf 900827140072210486)) (node (node (lf 57728185999397) (lf 666609714423037964) (lf 57728185999397) (lf 57728185999397)) (node (lf 131956429430990) (lf 12617924658) (lf 131956429430990) (lf 131956429430990)) (lf 17114816755) (lf 9298113859841822457880))) (node (node (node (lf 1006706695) (lf 9297933719155262193694) (lf 1006706695) (lf 1006706695)) (node (lf 131954281685160) (lf 103364831641620) (lf 131954281685160) (lf 131954281685160)) (lf 1925315) (lf 3408193)) (node (node (lf 5436219401) (lf 105565330604086) (lf 5436219401) (lf 5436219401)) (node (lf 139101174472877) (lf 103366039699506) (lf 139101174472877) (lf 139101174472877)) (lf 16846282987) (lf 3506557)) (node (node (lf 105563922088088) (lf 9298167936022699835476) (lf 105563922088088) (lf 105563922088088)) (node (lf 15772278987) (lf 801734195918815274) (lf 15772278987) (lf 15772278987)) (lf 1085498367919587504) (lf 711652306021744664)) (node (node (lf 792726454291169416) (lf 6272631652368769122316) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 974871) (lf 13959299128) (lf 974871) (lf 974871)) (lf 1139548161054703836) (lf 1144001175226662940))) (node (node (node (lf 92919001325703) (lf 9150449838557864919070) (lf 92919001325703) (lf 92919001325703)) (node (lf 1499191) (lf 8707655917696434176020) (lf 1499191) (lf 1499191)) (lf 15638241477) (lf 3457357)) (node (node (lf 116558434312338) (lf 136352864600136) (lf 116558434312338) (lf 116558434312338)) (node (lf 17114325151) (lf 15570567272) (lf 17114325151) (lf 17114325151)) (lf 139104396091565) (lf 1335324)) (node (node (lf 125905692598437) (lf 720657313366704136) (lf 125905692598437) (lf 125905692598437)) (node (lf 131405666967695) (lf 129753781469226) (lf 131405666967695) (lf 131405666967695)) (lf 136905641320661) (lf 7084261376612771282968)) (node (node (lf 26941055131661) (lf 792710503989641228) (lf 26941055131661) (lf 26941055131661)) (node (lf 614427) (lf 114361960628286) (lf 614427) (lf 614427)) (lf 3162371) (lf 12214255644)))) (node (node (node (node (lf 1138823) (lf 927851479636181020) (lf 1138823) (lf 1138823)) (node (lf 130304007577765) (lf 7674701295563557027852) (lf 130304007577765) (lf 130304007577765)) (lf 16980386013) (lf 3473693)) (node (node (lf 1155085) (lf 9150449844055423057960) (lf 1155085) (lf 1155085)) (node (lf 4362543129) (lf 134150351650836) (lf 4362543129) (lf 4362543129)) (lf 66527500509225) (lf 3195235)) (node (node (lf 1269787) (lf 9150449851752004452406) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 8707664933691781955620) (lf 1597507) (lf 1597507)) (lf 1080995317913796814) (lf 13423370312)) (node (node (lf 22542605918217) (lf 9127264264) (lf 22542605918217) (lf 22542605918217)) (node (lf 925777) (lf 8781587024572645507120) (lf 925777) (lf 925777)) (lf 1693419988130267192) (lf 136349643374616))) (node (node (node (lf 2483200005) (lf 1117024657037197340) (lf 2483200005) (lf 2483200005)) (node (lf 4362477609) (lf 10738581518) (lf 4362477609) (lf 4362477609)) (lf 876645) (lf 3195179)) (node (node (lf 113259295359110) (lf 8264961094718503436332) (lf 113259295359110) (lf 113259295359110)) (node (lf 12819259563) (lf 103365502828586) (lf 12819259563) (lf 12819259563)) (lf 8855486620552901755048) (lf 3252619)) (node (node (lf 10551960982613777399822) (lf 9150666030031676768320) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12101532526851584983048) (lf 96768163708966) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 13577312605488242360368) (lf 900827140743299136)) (node (node (lf 57727649128457) (lf 81373255860236) (lf 57727649128457) (lf 57727649128457)) (node (lf 1744981) (lf 8707908135768241799218) (lf 1744981) (lf 1744981)) (lf 2056427) (lf 9372026936926361485336))) (node (node (node (lf 4765048839) (lf 109961766567966) (lf 4765048839) (lf 4765048839)) (node (lf 1089971177395601554) (lf 90169885884436) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 8929278100447367282850) (lf 3522881)) (node (node (lf 1225023082331209736) (lf 136351656640566) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 69823350956087) (lf 127554087092280) (lf 69823350956087) (lf 69823350956087)) (lf 15772246187) (lf 3408255)) (node (node (lf 123158188531864) (lf 9372081019704308629600) (lf 123158188531864) (lf 123158188531864)) (node (lf 7315529741) (lf 97867943788586) (lf 7315529741) (lf 7315529741)) (lf 1990771) (lf 819738698689249304)) (node (node (lf 1044931881915957384) (lf 846766899294666764) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 2040021) (lf 15570108472) (lf 2040021) (lf 2040021)) (lf 9335178535360133824700) (lf 900812289282998300))) (node (node (node (lf 900812293645844612) (lf 9298113863140357341214) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 65424767508519) (lf 97866467393556) (lf 65424767508519) (lf 65424767508519)) (lf 15906676901) (lf 3391829)) (node (node (lf 2080579607) (lf 136353669906516) (lf 2080579607) (lf 2080579607)) (node (lf 35738356228145) (lf 747687701855387684) (lf 35738356228145) (lf 35738356228145)) (lf 1080994218402152620) (lf 107215269134364)) (node (node (lf 1026913085091496068) (lf 765699906710355976) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 130855844044942) (lf 8560090987698906873904) (lf 130855844044942) (lf 130855844044942)) (lf 139104664461525) (lf 9297870665461944008728)) (node (node (lf 59926403964941) (lf 9002803818478277361676) (lf 59926403964941) (lf 59926403964941)) (node (lf 1810587) (lf 130855037943876) (lf 1810587) (lf 1810587)) (lf 3350935) (lf 14227767324)))) (node (node (node (node (lf 1335435) (lf 1144024264971190300) (lf 1335435) (lf 1335435)) (node (lf 103915460010125) (lf 8707800028486463782924) (lf 103915460010125) (lf 103915460010125)) (lf 778319) (lf 3473695)) (node (node (lf 3020136461) (lf 9371954888128416448552) (lf 3020136461) (lf 3020136461)) (node (lf 8120639513) (lf 103365100175396) (lf 8120639513) (lf 8120639513)) (lf 108807751456828358694338600) (lf 3178857)) (node (node (lf 10671579283) (lf 9298167919530025418806) (lf 10671579283) (lf 10671579283)) (node (lf 1663171) (lf 1098968476816965668) (lf 1663171) (lf 1663171)) (lf 1974385) (lf 16107724912)) (node (node (lf 57727649128487) (lf 107761266884616) (lf 57727649128487) (lf 57727649128487)) (node (lf 7584096337) (lf 127555160834096) (lf 7584096337) (lf 7584096337)) (lf 8389615731) (lf 8264961083723387158552))) (node (node (node (lf 11074084997) (lf 1144052852273938460) (lf 11074084997) (lf 11074084997)) (node (lf 11216124835161333661736) (lf 7674728318260832927758) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 1925349) (lf 3211569)) (node (node (lf 3288457229) (lf 8265042159511796252716) (lf 3288457229) (lf 3288457229)) (node (lf 1126004373065187498) (lf 1098971778305130538) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 7449976939) (lf 3449251)) (node (node (lf 87971601793166) (lf 9372081002112122585152) (lf 87971601793166) (lf 87971601793166)) (node (lf 128107132035269) (lf 107763280150566) (lf 128107132035269) (lf 128107132035269)) (lf 132507192074449) (lf 1135017070347386952)) (node (node (lf 128104447402149) (lf 792721504743063564) (lf 128104447402149) (lf 128104447402149)) (node (lf 12544308438262509879316) (lf 8781713126461723738162) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1711436586065756252) (lf 756691601501437980))) (node (node (node (lf 1122313) (lf 136350046027806) (lf 1122313) (lf 1122313)) (node (lf 3422855189) (lf 846770198366470164) (lf 3422855189) (lf 3422855189)) (lf 7047258181) (lf 3293509)) (node (node (lf 1946361877) (lf 113262583201856) (lf 1946361877) (lf 1946361877)) (node (lf 12953575607) (lf 134153036365940) (lf 12953575607) (lf 12953575607)) (lf 7584194605) (lf 13087473688)) (node (node (lf 1351843) (lf 720652915320127496) (lf 1351843) (lf 1351843)) (node (lf 12249124504285802479628) (lf 11408965674) (lf 12249124504285802479628) (lf 12249124504285802479628)) (lf 2007157) (lf 954846689523630104)) (node (node (lf 10994736873683535806474) (lf 91268860657676) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1843353) (lf 16375513144) (lf 1843353) (lf 1843353)) (lf 14093884496544902398014) (lf 1116985074618007580))) (node (node (node (lf 1138699) (lf 94569274638376) (lf 1138699) (lf 1138699)) (node (lf 12282380454) (lf 9932570644) (lf 12282380454) (lf 12282380454)) (lf 1892455) (lf 3539285)) (node (node (lf 3691241495) (lf 136354475212896) (lf 3691241495) (lf 3691241495)) (node (lf 1441187619047669808) (lf 6494019616045590200356) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1957999) (lf 13087522846)) (node (node (lf 10847144904496058220550) (lf 6493992579054663139336) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6510223439) (lf 1044931877552980016) (lf 6510223439) (lf 6510223439)) (lf 1135041812513980628) (lf 8264898033328603856920)) (node (node (lf 59926403915789) (lf 8707664920497642422284) (lf 59926403915789) (lf 59926403915789)) (node (lf 137453719077018) (lf 127557308317776) (lf 137453719077018) (lf 137453719077018)) (lf 3375377) (lf 16912449564))))) (node (node (node (node (node (lf 90119) (lf 900825483422728220) (lf 90119) (lf 90119)) (node (lf 95119232770189) (lf 9395699724) (lf 95119232770189) (lf 95119232770189)) (node (lf 761941) (lf 8781713156148537688168) (lf 761941) (lf 761941)) (lf 3408153)) (node (node (lf 10403029131) (lf 131952670539816) (lf 10403029131) (lf 10403029131)) (node (lf 8120639543) (lf 107762072190996) (lf 8120639543) (lf 8120639543)) (lf 16040927463) (lf 3408225)) (node (node (lf 1261038683667218440) (lf 139654083887216) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 106115557105825) (lf 93469494558756) (lf 106115557105825) (lf 106115557105825)) (lf 13503521126143666995278) (lf 900827139132686376)) (node (node (lf 1035927981128999074) (lf 91268592222216) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 62128917192783) (lf 882808892869345328) (lf 62128917192783) (lf 62128917192783)) (lf 8523800691) (lf 100065759117336))) (node (node (node (lf 1089541) (lf 1117009263874179100) (lf 1089541) (lf 1089541)) (node (lf 8707655931444491223180) (lf 129751768203276) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1585320401457348688) (lf 3227941)) (node (node (lf 94567463469188) (lf 116559775957036) (lf 94567463469188) (lf 94567463469188)) (node (lf 12819341483) (lf 801732003874881574) (lf 12819341483) (lf 12819341483)) (lf 128108474212521) (lf 3195245)) (node (node (lf 10478164980977407000588) (lf 7822320312737077985344) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1026930679425286276) (lf 114360215797796) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 62129856913457) (lf 17046683715)) (node (node (lf 26940786647049) (lf 6272559594774731063308) (lf 26940786647049) (lf 26940786647049)) (node (lf 1080987069898670280) (lf 1044932977064607794) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 16980599027) (lf 7822284261949826400280))) (node (node (node (lf 11074183301) (lf 6715389548831227346974) (lf 11074183301) (lf 11074183301)) (node (lf 105564995944616) (lf 765699907515662356) (lf 105564995944616) (lf 105564995944616)) (lf 1990887) (lf 3244351)) (node (node (lf 3288440841) (lf 9372026947921477763116) (lf 3288440841) (lf 3288440841)) (node (lf 12953559213) (lf 1062946279820984368) (lf 12953559213) (lf 12953559213)) (lf 16846266603) (lf 3416479)) (node (node (lf 123705863954585) (lf 8855446074954330406990) (lf 123705863954585) (lf 123705863954585)) (node (lf 1663051) (lf 792726996664057898) (lf 1663051) (lf 1663051)) (lf 132507057660081) (lf 1080980466318344259)) (node (node (lf 128104984289445) (lf 1044923083876270092) (lf 128104984289445) (lf 128104984289445)) (node (lf 778263) (lf 1044942872669356088) (lf 778263) (lf 778263)) (lf 139104664527037) (lf 1008893184392282140))) (node (node (node (lf 4899282953) (lf 9297978755151535980574) (lf 4899282953) (lf 4899282953)) (node (lf 7852204053) (lf 792714902036152340) (lf 7852204053) (lf 7852204053)) (lf 6778560549) (lf 3457353)) (node (node (lf 117108257235077) (lf 138551351017536) (lf 117108257235077) (lf 117108257235077)) (node (lf 140200686117023) (lf 1062963872007028816) (lf 140200686117023) (lf 140200686117023)) (lf 139104127639725) (lf 1144021517937393688)) (node (node (lf 3020234789) (lf 76974940848136) (lf 3020234789) (lf 3020234789)) (node (lf 100949364644900102929432590) (lf 107763548586026) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8121131093) (lf 1143997876691763224)) (node (node (lf 1053936882281627786) (lf 8707628891700623392780) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 761883) (lf 15839232108) (lf 761883) (lf 761883)) (lf 140204511707326) (lf 1080958476085461020)))) (node (node (node (node (lf 1204357) (lf 1116998268757737500) (lf 1204357) (lf 1204357)) (node (lf 130303739125901) (lf 1071960074803331084) (lf 130303739125901) (lf 130303739125901)) (node (lf 761885) (lf 130857722298476) (lf 761885) (lf 761885)) (lf 3375389)) (node (node (lf 11476787339) (lf 7379562412976084877352) (lf 11476787339) (lf 11476787339)) (node (lf 31339772715033) (lf 127553281785876) (lf 31339772715033) (lf 31339772715033)) (lf 66528037642313) (lf 3514795)) (node (node (lf 10268876937) (lf 7379562420672666271798) (lf 10268876937) (lf 10268876937)) (node (lf 869299194305052832) (lf 8707655926492527198244) (lf 869299194305052832) (lf 869299194305052832)) (lf 140203773452495) (lf 13087719478)) (node (node (lf 1384489) (lf 96766150443016) (lf 1384489) (lf 1384489)) (node (lf 663625) (lf 107763951239216) (lf 663625) (lf 663625)) (lf 1693419988264583272) (lf 116558433779736))) (node (node (node (lf 1409392645) (lf 1117015860944044060) (lf 1409392645) (lf 1409392645)) (node (lf 1450033) (lf 747685508603494414) (lf 1450033) (lf 1450033)) (lf 15101206689) (lf 3227943)) (node (node (lf 113810124955783) (lf 138550008840236) (lf 113810124955783) (lf 113810124955783)) (node (lf 16845873331) (lf 11141382182) (lf 16845873331) (lf 16845873331)) (lf 136904835670185) (lf 3457393)) (node (node (lf 1302559) (lf 9371900858127027437632) (lf 1302559) (lf 1302559)) (node (lf 57729796874309) (lf 134151425392676) (lf 57729796874309) (lf 57729796874309)) (lf 62129722499121) (lf 1116992774085738550)) (node (node (lf 57727112224777) (lf 846758103201513484) (lf 57727112224777) (lf 57727112224777)) (node (lf 1080987069898670280) (lf 8560172053591711318066) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 17114816747) (lf 9371900836136794882072))) (node (node (node (lf 2617319431) (lf 9371720695450234617886) (lf 2617319431) (lf 2617319431)) (node (lf 1466419) (lf 1062937482922655764) (lf 1466419) (lf 1466419)) (lf 1925283) (lf 3440961)) (node (node (lf 1225023080049508360) (lf 116560447045686) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 138551351550124) (lf 1062947379332612146) (lf 138551351550124) (lf 138551351550124)) (lf 16040943819) (lf 3539325)) (node (node (lf 123156108132504) (lf 9371954912317672259668) (lf 123156108132504) (lf 123156108132504)) (node (lf 1053955576127045770) (lf 8560090984400371990570) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 8892402629997261095088) (lf 756688302966538264)) (node (node (lf 1044931881915957412) (lf 6493992581253686394892) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 12618104422855913029654) (lf 1062977062656868408) (lf 12618104422855913029654) (lf 12618104422855913029654)) (lf 1139548161054703804) (lf 11274616860))) (node (node (node (lf 110512261243017) (lf 9298023791147809767454) (lf 110512261243017) (lf 110512261243017)) (node (lf 34638441930803) (lf 8781442893991406600212) (lf 34638441930803) (lf 34638441930803)) (lf 15638241445) (lf 3359055)) (node (node (lf 954846693886673028) (lf 138552290541646) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 140200551833759) (lf 15839002732) (lf 140200551833759) (lf 140200551833759)) (lf 139104127590573) (lf 1597468)) (node (node (lf 774711505958748292) (lf 846758102933078024) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 131405532717199) (lf 130853293113386) (lf 131405532717199) (lf 131405532717199)) (lf 139104664576213) (lf 8264852997332330070040)) (node (node (lf 59926672416811) (lf 7010555458514021908492) (lf 59926672416811) (lf 59926672416811)) (node (lf 1007643) (lf 114362363281476) (lf 1007643) (lf 1007643)) (lf 3252619) (lf 12885426204)))) (node (node (node (node (lf 1204359) (lf 1080973869248479260) (lf 1204359) (lf 1204359)) (node (lf 103915728511117) (lf 104463000387596) (lf 103915728511117) (lf 103915728511117)) (lf 16980353237) (lf 3490077)) (node (node (lf 3020136461) (lf 8265042157312772997160) (lf 3020136461) (lf 3020136461)) (node (lf 8120705081) (lf 765702107344224292) (lf 8120705081) (lf 8120705081)) (lf 108807751488355205487820872) (lf 3228003)) (node (node (lf 2080612379) (lf 9298023804341949300790) (lf 2080612379) (lf 2080612379)) (node (lf 565315) (lf 97867541135396) (lf 565315) (lf 565315)) (lf 1144046262788374734) (lf 13826023502)) (node (node (lf 57727112241189) (lf 12617580552) (lf 57727112241189) (lf 57727112241189)) (node (lf 62128917192777) (lf 114361021104176) (lf 62128917192777) (lf 62128917192777)) (lf 16712114409) (lf 138548666662936))) (node (node (node (lf 4630814725) (lf 1135039055815114780) (lf 4630814725) (lf 4630814725)) (node (lf 62126769446953) (lf 96766553096206) (lf 62126769446953) (lf 62126769446953)) (lf 876647) (lf 3244331)) (node (node (lf 113260302033034) (lf 9150404810258172526636) (lf 113260302033034) (lf 113260302033034)) (node (lf 12819194011) (lf 882798996190953514) (lf 12819194011) (lf 12819194011)) (lf 9150634525732254580904) (lf 3375481)) (node (node (lf 10551960982613777367054) (lf 9298239982621621616704) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12101532530700077023240) (lf 1044926379994841126) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 132507192107241) (lf 954870336271843392)) (node (node (lf 57728185999369) (lf 738678309214519308) (lf 57728185999369) (lf 57728185999369)) (node (lf 64327135043605) (lf 8781695112063214223410) (lf 64327135043605) (lf 64327135043605)) (lf 2072701) (lf 9298275989428408090648))) (node (node (node (lf 9597689991) (lf 116558836432926) (lf 9597689991) (lf 9597689991)) (node (lf 3825623077) (lf 6494019607249497178132) (lf 3825623077) (lf 3825623077)) (lf 1876069) (lf 3547567)) (node (node (lf 3422724115) (lf 138550679928886) (lf 3422724115) (lf 3422724115)) (node (lf 69823350956063) (lf 129753110380600) (lf 69823350956063) (lf 69823350956063)) (lf 1941613) (lf 3473791)) (node (node (lf 303139) (lf 9372081032898448162936) (lf 303139) (lf 303139)) (node (lf 7315431437) (lf 1044928579018096682) (lf 7315431437) (lf 7315431437)) (lf 16443662515) (lf 864774695634042904)) (node (node (lf 1044931881915941000) (lf 8707601870102859120652) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1745049) (lf 1071986461069115448) (lf 1745049) (lf 1745049)) (lf 1139544861982818492) (lf 954855485616750620))) (node (node (node (lf 7379454317793297612932) (lf 9371954882630858309662) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 93696104730989123407855638) (lf 103364025581588) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16443547845) (lf 3424597)) (node (node (lf 3691192343) (lf 138552693194836) (lf 3691192343) (lf 3691192343)) (node (lf 1441187619047669808) (lf 8560036937906308562980) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1135039063399415980) (lf 116559171977244)) (node (node (lf 1026915284114751620) (lf 1062937482117349384) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130855776895118) (lf 8707664940288851722288) (lf 130855776895118) (lf 130855776895118)) (lf 1135043461982863588) (lf 92369177608216)) (node (node (lf 26941055082509) (lf 96766418878476) (lf 26941055082509) (lf 26941055082509)) (node (lf 2056395) (lf 134153572876356) (lf 2056395) (lf 2056395)) (lf 3547567) (lf 15033171996)))) (node (node (node (node (lf 1597579) (lf 954876376337989660) (lf 1597579) (lf 1597579)) (node (lf 130304812884133) (lf 8781587004781436207116) (lf 130304812884133) (lf 130304812884133)) (lf 1040479) (lf 3490079)) (node (node (lf 94567463469188) (lf 9298239969427482083368) (lf 94567463469188) (lf 94567463469188)) (node (lf 66524816023593) (lf 1044925284241702948) (lf 66524816023593) (lf 66524816023593)) (lf 108807751488355205487591464) (lf 3211625)) (node (node (lf 1302683) (lf 9371954895824997842998) (lf 1302683) (lf 1302683)) (node (lf 5704851525) (lf 11006312484) (lf 5704851525) (lf 5704851525)) (lf 62129856946281) (lf 16644595832)) (node (node (lf 31338833174537) (lf 114358336749576) (lf 31338833174537) (lf 31338833174537)) (node (lf 123709085573321) (lf 8781713125362212110384) (lf 123709085573321) (lf 123709085573321)) (lf 8389615723) (lf 9150404799263056248856))) (node (node (node (lf 13221568645) (lf 92369580261406) (lf 13221568645) (lf 13221568645)) (node (lf 106114751766697) (lf 114358739402766) (lf 106114751766697) (lf 106114751766697)) (lf 1990885) (lf 3244337)) (node (node (lf 5435940877) (lf 8855446056262632734764) (lf 5435940877) (lf 5435940877)) (node (lf 1126004373065187482) (lf 11409817642) (lf 1126004373065187482) (lf 1126004373065187482)) (lf 7315742763) (lf 3506553)) (node (node (lf 104464343359642) (lf 8265069196502723313736) (lf 104464343359642) (lf 104464343359642)) (node (lf 114912455598217) (lf 114360350015526) (lf 114912455598217) (lf 114912455598217)) (lf 132507192074417) (lf 1144024269602144328)) (node (node (lf 97318121824393) (lf 87970325921804) (lf 97318121824393) (lf 97318121824393)) (node (lf 16443416725) (lf 129754318340146) (lf 16443416725) (lf 16443416725)) (lf 1711436586065690716) (lf 10603446300))) (node (node (node (lf 1677795335) (lf 138549069316126) (lf 1677795335) (lf 1677795335)) (node (lf 7852154917) (lf 8707628896098669903892) (lf 7852154917) (lf 7852154917)) (lf 7047258149) (lf 3342661)) (node (node (lf 46731190542357) (lf 116561118134336) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953575583) (lf 1540256) (lf 12953575583) (lf 12953575583)) (lf 8389500973) (lf 878301993096364056)) (node (node (lf 1368227) (lf 6051162634893771505672) (lf 1368227) (lf 1368227)) (node (lf 12249124504285802430476) (lf 882808892466692138) (lf 12249124504285802430476) (lf 12249124504285802430476)) (lf 68727597867123) (lf 1008889885857382424)) (node (node (lf 10994736873683535806474) (lf 6494019602851450667020) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 2040009) (lf 12752224318) (lf 2040009) (lf 2040009)) (lf 14093884496544365527102) (lf 1134999473395925020))) (node (node (node (lf 1006739467) (lf 100066832859176) (lf 1006739467) (lf 1006739467)) (node (lf 12752183462) (lf 882808890990297108) (lf 12752183462) (lf 12752183462)) (lf 7449944167) (lf 3359063)) (node (node (lf 1253401) (lf 138553498501216) (lf 1253401) (lf 1253401)) (node (lf 175926222979120) (lf 6567806592340562624548) (lf 175926222979120) (lf 175926222979120)) (lf 69826572574799) (lf 900827138461597726)) (node (node (lf 88859811120682653817520134) (lf 8560027915313891016712) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7583965263) (lf 1062946276330897456) (lf 7583965263) (lf 7583965263)) (lf 1135043461982748884) (lf 9150341748868272947224)) (node (node (lf 97318390292645) (lf 9002812825677532119052) (lf 97318390292645) (lf 97318390292645)) (node (lf 6510321749) (lf 8781713142954398154832) (lf 6510321749) (lf 6510321749)) (lf 3457297) (lf 17046683676))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 954868679756480540) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739125925) (lf 882808890453426188) (lf 130303739125925) (lf 130303739125925)) (node (lf 8389369941) (lf 129757942218856) (lf 8389369941) (lf 8389369941)) (lf 3424537)) (node (node (lf 11476770955) (lf 138549740404776) (lf 11476770955) (lf 11476770955)) (node (lf 35737953558569) (lf 114359142055956) (lf 35737953558569) (lf 35737953558569)) (lf 15638257831) (lf 3440993)) (node (node (lf 1261038683667202056) (lf 138555109113976) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 869299194305052832) (lf 6567833613938326896676) (lf 869299194305052832) (lf 869299194305052832)) (lf 132507192090831) (lf 954870334661230632)) (node (node (lf 1035920284480454790) (lf 792708304966385672) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6510223439) (lf 1098981674983522352) (lf 6510223439) (lf 6510223439)) (lf 8523800631) (lf 105563317338136))) (node (node (node (lf 1409359877) (lf 1135023662652096540) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488486540) (lf 130851279847436) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 193520556818524) (lf 3326245)) (node (node (lf 11543879812) (lf 123156845821996) (lf 11543879812) (lf 11543879812)) (node (lf 12819341467) (lf 91270202982438) (lf 12819341467) (lf 12819341467)) (lf 136905372803273) (lf 3342701)) (node (node (lf 1279072873654468628) (lf 9150485886046581620800) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1026937276495052932) (lf 127554355527716) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 62129856716849) (lf 17047249022)) (node (node (lf 57727649128485) (lf 6493920523659648335884) (lf 57727649128485) (lf 57727649128485)) (node (lf 123159329751240) (lf 1062947375842525234) (lf 123159329751240) (lf 123159329751240)) (lf 16980599019) (lf 9150449835259330035736))) (node (node (node (lf 13221666949) (lf 7379472335485979164702) (lf 13221666949) (lf 13221666949)) (node (lf 131953275011240) (lf 792721505279934484) (lf 131953275011240) (lf 131953275011240)) (lf 1892547) (lf 3350935)) (node (node (lf 5435924489) (lf 9298276000423524368428) (lf 5435924489) (lf 5435924489)) (node (lf 16980123837) (lf 1098975076840013872) (lf 16980123837) (lf 16980123837)) (lf 15906726091) (lf 3441021)) (node (node (lf 123708011454623) (lf 8855446078252865290324) (lf 123708011454623) (lf 123708011454623)) (node (lf 647243) (lf 8707655929791062081578) (lf 647243) (lf 647243)) (lf 132506789224625) (lf 1144030866671910996)) (node (node (lf 128104447385737) (lf 1062937482385784844) (lf 128104447385737) (lf 128104447385737)) (node (lf 974919) (lf 13153894456) (lf 974919) (lf 974919)) (lf 139104664395965) (lf 1116979577059786780))) (node (node (node (lf 40134926082057) (lf 7379562407478526738462) (lf 40134926082057) (lf 40134926082057)) (node (lf 7852040213) (lf 846773496901402644) (lf 7852040213) (lf 7852040213)) (lf 15906709733) (lf 3375437)) (node (node (lf 83572884127876) (lf 139650862661696) (lf 83572884127876) (lf 83572884127876)) (node (lf 12819292319) (lf 13959954512) (lf 12819292319) (lf 12819292319)) (lf 139104396091621) (lf 107212987154460)) (node (node (lf 88255274378863047984037892) (lf 720654014831771656) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 131405666967755) (lf 114360618450986) (lf 131405666967755) (lf 131405666967755)) (lf 8389566549) (lf 86871619387416)) (node (node (lf 1417261) (lf 93467883945996) (lf 1417261) (lf 1417261)) (node (lf 1007699) (lf 15973449838) (lf 1007699) (lf 1007699)) (lf 17114710206) (lf 1116987273641295900)))) (node (node (node (node (lf 1335429) (lf 1135012667535654940) (lf 1335429) (lf 1335429)) (node (lf 103915728511141) (lf 1098981672567603212) (lf 103915728511141) (lf 103915728511141)) (node (lf 8389369885) (lf 134156257230956) (lf 8389369885) (lf 8389369885)) (lf 3391773)) (node (node (lf 11476885643) (lf 8265006128515753967656) (lf 11476885643) (lf 11476885643)) (node (lf 66524279136281) (lf 8781713109969049321492) (lf 66524279136281) (lf 66524279136281)) (lf 66528037642281) (lf 3539297)) (node (node (lf 10805780617) (lf 7822284278442500816950) (lf 10805780617) (lf 10805780617)) (node (lf 106115624206496) (lf 96768029491236) (lf 106115624206496) (lf 106115624206496)) (lf 9372026984762366017742) (lf 12886237248)) (node (node (lf 26940786663461) (lf 8707664918298619166728) (lf 26940786663461) (lf 26940786663461)) (node (lf 7584096337) (lf 8560226095687728234544) (lf 7584096337) (lf 7584096337)) (lf 1693419988264583224) (lf 123155503644696))) (node (node (node (lf 2483134469) (lf 1135030259721961500) (lf 2483134469) (lf 2483134469)) (node (lf 4362477613) (lf 765699907113009166) (lf 4362477613) (lf 4362477613)) (lf 123709823778976) (lf 3326247)) (node (node (lf 86871016292486) (lf 139649520484396) (lf 86871016292486) (lf 86871016292486)) (node (lf 12684976283) (lf 792727003643379754) (lf 12684976283) (lf 12684976283)) (lf 9150666052579048063176) (lf 3482023)) (node (node (lf 10551960965571011592206) (lf 8855446067257749012544) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57729259970569) (lf 792724797640802342) (lf 57729259970569) (lf 57729259970569)) (lf 62129454063665) (lf 1135007172595253302)) (node (node (lf 31339370061833) (lf 8707529812508821061644) (lf 31339370061833) (lf 31339370061833)) (node (lf 131956429430984) (lf 8560226096787239862322) (lf 131956429430984) (lf 131956429430984)) (lf 2089211) (lf 9150593950447406153752))) (node (node (node (lf 2617368583) (lf 100066161770526) (lf 2617368583) (lf 2617368583)) (node (lf 12282388627) (lf 10738630676) (lf 12282388627) (lf 12282388627)) (lf 1990851) (lf 3473729)) (node (node (lf 1225023082331226124) (lf 123157516910646) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 1564735) (lf 11946688562) (lf 1564735) (lf 1564735)) (lf 16040943787) (lf 3359103)) (node (node (lf 1008911880453079192) (lf 9298240000213807661152) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 7315529797) (lf 8707664936990316838954) (lf 7315529797) (lf 7315529797)) (lf 1085498367919390896) (lf 774702701744455704)) (node (node (lf 8560081976655523119240) (lf 6567779557548658819084) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1843413) (lf 1071984262045827128) (lf 1843413) (lf 1843413)) (lf 1139548161054572732) (lf 819747494782369820))) (node (node (node (lf 756688309476966532) (lf 9371810767442782191646) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 31339772796967) (lf 9002803822876323872788) (lf 31339772796967) (lf 31339772796967)) (lf 16443613413) (lf 3457359)) (node (node (lf 116558232961156) (lf 123159530176596) (lf 116558232961156) (lf 116558232961156)) (node (lf 1144019871287656606) (lf 16375873652) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 1135039063399416036) (lf 100066497314844)) (node (node (lf 1026915284316102818) (lf 8707529810309797806088) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 130855844045002) (lf 134151828045866) (lf 130855844045002) (lf 130855844045002)) (lf 139104933028069) (lf 8855148807692109463576)) (node (node (lf 24741897609229) (lf 7231916387398939181068) (lf 24741897609229) (lf 24741897609229)) (node (lf 1810635) (lf 127556503011396) (lf 1810635) (lf 1810635)) (lf 3293443) (lf 13422362652)))) (node (node (node (node (lf 1597575) (lf 1117002666804314140) (lf 1597575) (lf 1597575)) (node (lf 130304812916909) (lf 7674728317161321299980) (lf 130304812916909) (lf 130304812916909)) (lf 138553499295956) (lf 3522845)) (node (node (lf 237581) (lf 9150593959243499175976) (lf 237581) (lf 237581)) (node (lf 3825541145) (lf 792723705108496420) (lf 3825541145) (lf 3825541145)) (lf 108807751488355205487820840) (lf 3309923)) (node (node (lf 1946378259) (lf 9371810780636921724982) (lf 1946378259) (lf 1946378259)) (node (lf 581699) (lf 1044925280483213348) (lf 581699) (lf 581699)) (lf 1144046262788341966) (lf 14228676692)) (node (node (lf 31339370061863) (lf 104462731952136) (lf 31339370061863) (lf 31339370061863)) (node (lf 6510223433) (lf 8707908134668730171440) (lf 6510223433) (lf 6510223433)) (lf 16712106216) (lf 139648178307096))) (node (node (node (lf 9463472261) (lf 1135043453861691420) (lf 9463472261) (lf 9463472261)) (node (lf 7583703081) (lf 9529917454) (lf 7583703081) (lf 7583703081)) (lf 106994141370981130044981282) (lf 3326251)) (node (node (lf 113260302033030) (lf 9297978762848117375020) (lf 113260302033030) (lf 113260302033030)) (node (lf 16845889707) (lf 1044928582776586282) (lf 16845889707) (lf 16845889707)) (lf 9150666052579047833768) (lf 3408249)) (node (node (lf 88521357615247) (lf 9298276011418640646208) (lf 88521357615247) (lf 88521357615247)) (node (lf 12101532530700077006856) (lf 11140530214) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 132507192107217) (lf 1135014321366990912)) (node (node (lf 97318121824421) (lf 747685508469276684) (lf 97318121824421) (lf 97318121824421)) (node (lf 12544308438262509879364) (lf 9003056040948131495986) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 14020088513050675347548) (lf 9372062965723380514840))) (node (node (node (lf 11208302727) (lf 123155906297886) (lf 11208302727) (lf 11208302727)) (node (lf 3825623061) (lf 6567806583544469602324) (lf 3825623061) (lf 3825623061)) (lf 7315726437) (lf 3195205)) (node (node (lf 12013707411) (lf 139650191573046) (lf 12013707411) (lf 12013707411)) (node (lf 69823216672799) (lf 1310776) (lf 69823216672799) (lf 69823216672799)) (lf 8389533805) (lf 3506559)) (node (node (lf 319523) (lf 1540179) (lf 319523) (lf 319523)) (node (lf 12249124504285802479684) (lf 1062942977796014122) (lf 12249124504285802479684) (lf 12249124504285802479684)) (lf 16846315699) (lf 900803493189877784)) (node (node (lf 1342096881098178570) (lf 9002749775282748817420) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 1843401) (lf 15838576696) (lf 1843401) (lf 1843401)) (lf 2089087) (lf 1008898681950502940))) (node (node (node (lf 900812294652502150) (lf 9298275992726942973982) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 104465887019174) (lf 882786895388934164) (lf 104465887019174) (lf 104465887019174)) (lf 16443547813) (lf 3473749)) (node (node (lf 2080563219) (lf 139652204838996) (lf 2080563219) (lf 2080563219)) (node (lf 175926223028280) (lf 9002758795676143108132) (lf 175926223028280) (lf 175926223028280)) (lf 1135037413930598572) (lf 116561319460892)) (node (node (lf 10846928731713944436742) (lf 10738532360) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1712209) (lf 8781451916583824146480) (lf 1712209) (lf 1712209)) (lf 1135043461982863572) (lf 6715371531134182948888)) (node (node (lf 59926672416805) (lf 801717703244398604) (lf 59926672416805) (lf 59926672416805)) (node (lf 1663131) (lf 8707908152260916215888) (lf 1663131) (lf 1663131)) (lf 3178761) (lf 16107044892)))) (node (node (node (node (lf 1335443) (lf 1080977167783411740) (lf 1335443) (lf 1335443)) (node (lf 130303739076749) (lf 114358605185036) (lf 130303739076749) (lf 130303739076749)) (lf 778271) (lf 3522847)) (node (node (lf 9463480452) (lf 9298275998224501112872) (lf 9463480452) (lf 9463480452)) (node (lf 66524816023577) (lf 1062939682751217700) (lf 66524816023577) (lf 66524816023577)) (lf 108807751488355205353373736) (lf 3228009)) (node (node (lf 1269907) (lf 9298276005921082507318) (lf 1269907) (lf 1269907)) (node (lf 97926681115941660810297348) (lf 1062952877159186468) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 62129856946257) (lf 16912769148)) (node (node (lf 57728185999399) (lf 846754804666581004) (lf 57728185999399) (lf 57728185999399)) (node (lf 132505178595529) (lf 129754184122416) (lf 132505178595529) (lf 132505178595529)) (lf 8523833459) (lf 9297978751853001097240))) (node (node (node (lf 10000375941) (lf 7084306415907579953182) (lf 10000375941) (lf 10000375941)) (node (lf 132503030833321) (lf 127552879132686) (lf 132503030833321) (lf 132503030833321)) (lf 1876163) (lf 3326257)) (node (node (lf 3288457225) (lf 9150593961442522431532) (lf 3288457225) (lf 3288457225)) (node (lf 1126004373065121946) (lf 801737501433020464) (lf 1126004373065121946) (lf 1126004373065121946)) (lf 7449960491) (lf 3187075)) (node (node (lf 855771900802187406) (lf 8855365006862502707272) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 128106595131529) (lf 127554489745446) (lf 128106595131529) (lf 128106595131529)) (lf 132507191877809) (lf 1008922871206674467)) (node (node (lf 128104984289447) (lf 103364831576076) (lf 128104984289447) (lf 128104984289447)) (node (lf 134705007206549) (lf 130853829984306) (lf 134705007206549) (lf 134705007206549)) (lf 1711436585663037532) (lf 819741997224149020))) (node (node (node (lf 1677795333) (lf 139648580960286) (lf 1677795333) (lf 1677795333)) (node (lf 7852154901) (lf 9002776801278559600660) (lf 7852154901) (lf 7852154901)) (lf 7852630117) (lf 3375433)) (node (node (lf 5704458261) (lf 123158187999296) (lf 5704458261) (lf 5704458261)) (node (lf 17114341567) (lf 936856485370658884) (lf 17114341567) (lf 17114341567)) (lf 110016824881924623630630956) (lf 878307490654584856)) (node (node (lf 1400995) (lf 6124949611188743929864) (lf 1400995) (lf 1400995)) (node (lf 1695823) (lf 1062952877561839658) (lf 1695823) (lf 1695823)) (lf 66528306159701) (lf 1080947480969052184)) (node (node (lf 1342130965958639626) (lf 6567806579146423091212) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 1646745) (lf 13154877508) (lf 1646745) (lf 1646745)) (lf 14093884494345342271550) (lf 1144006672784883740))) (node (node (node (lf 2885787659) (lf 105564391079976) (lf 2885787659) (lf 2885787659)) (node (lf 4362543159) (lf 1098981673104474132) (lf 4362543159) (lf 4362543159)) (lf 7047274535) (lf 3424599)) (node (node (lf 31337759285257) (lf 139653010145376) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115691421873) (lf 765702100364902436) (lf 106115691421873) (lf 106115691421873)) (lf 69826438324303) (lf 954870333990141982)) (node (node (lf 127005875314855) (lf 90169080578056) (lf 127005875314855) (lf 127005875314855)) (node (lf 663631) (lf 1071953475719856176) (lf 663631) (lf 663631)) (lf 8523817079) (lf 94568200896536)) (node (node (lf 97318390292621) (lf 97865930522636) (lf 97318390292621) (lf 97318390292621)) (node (lf 794717) (lf 129756331606096) (lf 794717) (lf 794717)) (lf 3490065) (lf 864791188308672540))))))
set_option maxRecDepth 524288 in
private def p22064 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34e04b80d2998334b4461468181c233022f7c0070d0217ba30fc403022a107c30f44f982be13e26a5c0f30205307e20f82d7183d1b462068d4a8cf31a3433c46018caa1802336c6d10cd931960af8c649aa70fb41f181269aa3040c6a7c6070c9935361d880e10aca10241dd4ceb8832306c6758c2a8d5b1abc3564d4b812e04aa6a4c0f51a011a2e345868d0ca20bf2657c41f195d34d62c786c39a6a1b0a619c41d1865351e080840d19f13516695858e99bb107466e4d438b3234fa697c3b101ba34ba6a0c11d028134fe2b18cbc9a7b15b42294d3b9842159465a45b7880e16da69cc103193a163a69bc2db194134d636286b69a67185434686ca8b6f16642bf83b10ac216da698c5630b7530ce61981309a5f15841dd4d2d85d23282656c131195a0bea339c36b016916de1dd86730cf21b1434686b70da61b2c2c685d90a3a16da695c49f0d6d34a62b2858e997b10642008cbc8c871b443214d278d6e163a692cce70d6919f6368867d0799348e1f68ce08ca71954329466f8d5e19ba690c5a30bc5347e03181049a3b03740814d1b812e2722618c41f05ae30c268cc5630b1d345e1758c269a2b12342c84d13890e12ca688c59919c1336e1638cda9a1f036c0934d0d87920402685c06302013426236816e986316646188c1e9a0f0e5c2124d0585ba309a367c6d10d9e338a60dc4031835187e60d80f30d1e04c432a861e9a072b4456d826315350fe61fc85ce9a03100c60d810319ff1a1c303c6bb0c0d33f62b38cc8986330c46704caf995e04c266dc5a90b9d186632486510da21a3430c868b02620f9421345ad85a6336c671413d85ca04f41fc85e28b5716b42d5845299d300fc07380190149187630e8ce905f133ee346868a99f3049c67bc60f0c09329e08a80f3194e04c203ccc35020501de03b800900f133d620985ce98f712142338c7a99e7028c678c097142133061d88cc0998b107421386830da218643678cc499930ec46644cef984233b617b8ceb8d1633a634686509997332c3394ce78da21b3a667c3b10ab6333a672c0b90249338e20e858705a6176a670c41d0b0e0b5c2ed4cdf85ce309a66ec5db19b71b3c3688cd98c920bda65dc41f080232ec6554cd78d8a1b0a66ac6c70cea0eea669c6790d1a1b2c2dd46618d8a198261cc5bb1872308233ac6bb0ce933461d88ccf8776310c6104ccd883a166465585db0d86332e36286d299930eec0818cc78ce61b143024cc582620f2c2ed4cc38b5e0b7c2f14cc1877619d435d8611024d32fe24285e0997b16ec65dc427187330e43614cb987da16ea65bc5690ade114a307c6c50c1d32d62c78cb38d161a3435e4cb185a2308c657c2f7195b18643688648995716642dd4ca9822a308c653c1270c321b443064167806a059a652c08709f1328e2678510994316bc2f14c9f807e029264ec6bd0c131a343044c9b810e027264cc467096132361388481191931de2438c76992f171423784f6992b122428840a788de173a051c0a30016029a62fc489099e317c0c54c93897e076a648c487037e31ca647c4850a21076e04081da991b05540c88178991702340f24c898c621882643c009015d196e340865a990b18a43104c838b8a0b32640c0d7007e039a26fc51d09bd31fe18a83b5063d1a9e31186a70475137e25d84de98fb011c1e080ee98f714d425944cd808e1332359c6390a5608ea34fc6b30d3d31e6090811f004531de02c818a982f18d42f68c5a8bd717ac003460b88fa149424b45f582b6305a2eac5f50c1517362e683f10ba90c9e18c83268d4b137c11d86a70d4931d60ad8041043605b2639c059030d1a9e360863a8be717cc35346298d7e18a2316c15b009211e40b945ed8bda18b234cc4370be61a62638c4bd03b1131626284c707f531be11d8c6d8c521afc31c418188a6008c0c0827c98d7056c23b855502ea00341294c698aaa15d2633c62b0c671b043194c61836e056c6338171087210ec6304c678012002c0c3844303c9319626481e498c70c640248479064918c635f863098c3061c62fc01303c91966359865898bb056c024847902e1189635986248d2b17b434a843689f3133c0f244f589ea10ec27c4c5b82b2013c0bd40b78da2186205ac0b5002602da62cc5550af1315e1c6839306fe24fa62ac04d08fe05ea629c1d3039611b42574c5181220fea627c57f0b22313617d86b90d761932332c42d0bc20fd41b744b98d5e199225bc4b9087212da625c2390f2125f60cd818f12f9312604381ff0139311e267851289a313440f24c458b6616c422944cd86320f0423a83268997133426583fa98871a1424fc6c50ce5127624f84310939310620483b9187f049433a86bb0c2130f62018125084a30ee3078c398d8a1a1261bc34706b10f161e583c50bb517962d785e48a2f16a42e945158a2e110c28a4c358c321b443014c338bb630c630e868d0dad0aee26983fa85730aec1fc82b8985f11f425f85048237046c0a04c2d88d212ba615c29505ed30a611c8393012e033a611c41f022a308a272c4e509da114a613c11d02793096147858e98470b4460f4c2188320ff4213491398420a4c141891298431e9c13f879c983f03ec0984c1d88320e6c2144c1b8722108a044c08501120fea60cc44d0876305e0228174982b035c1294c1382aa059a608c03f013d) (q (ReplayFast.packedGroup 6 0x230469688c8918336c466048b78fc230d445b88a2917322e467e48b79186380c6d888c7118222da461c8c5118603742048c210d0a127c1dd855b1b62368445b4db19c0a30826d0cd491b9a21ea462ccc31189230607a828f01ba341c20c88c0986b30d44524ce584a215ea61ac8a31c0e1f8461a877f028e104c4218def025d315609784131bdd30d63bf88a30fc2381c0a38c351b6203cc62a857f1b41315608a83d91ade231a097c0f3022a03742048c55077619c433d80b70c2e33940974d8d9a6e213261ace171145307e61a8c1e9b1322b407981151b1a34bc62f80b91b1136c6425851b1b61385e28d8cc3119236c627a8db09c2b036c14d84189c27036c14184189c23010404e4e0f85b60c2245cc2831171381e4518e070fc20b1c67948c39986230a701c8c1116622fc06e8e029c1b11f421b4e07914a1dfc3f08e07114d382e1b583ac9c13166466a4e07915a306c702c685093e36e2701c28f1a0d38061418cc89bff0a0c0814dfd810e07926fdcd230d0537e62a185969bef0c6c1fd4dc18ac637026fac243061137ce347860101a137c61fe84249bdf156c66d4ded80c6123464e4deb89a602440f24de9808205d26f3c57f0b1d129621d81e48947128c25284529bcb06945c1442380c2108a6f1c65d0c4d3786238832487630c7407083b0983f045460f4ddf81c22a026c3c0ab1b210d761db8d8706b929fe2bb856701c229fa6e2c60d016e19b46e2812e9bbb11142ba4ddb88ea0c826ecc2850b1d16ee3078cd70b75375e1f4835a9bab09845904dd3822a049a6e8ccfb0849373e02183229b0b0ff41c4831d1b09373625485969b9701640c5455984a2156250bc097142d37262c38d809b8f11e41934dc587920d826e1c4c309e50d6604b83589b830a6c2c74dbf890a144a6decd450775176627d85d89b77010c1924c5598aa0eea19bc337066a0ed46864db9880e037c2b383ba9b6f0d6c33586129b6b01540384db18146135c6d84db385d632826d8c097144936be2f185e1059e13ec09a83630c3719bc30d4dad81be33226d5c29b020636a61e5858e86b310343078669024a0fac1ac4cc7998e041a6d3cd4d0aca35126d2c3e90bb1368e1f685da9a4702dc6738d23183d368614d856501be34e26cfc34b0a0e0dba6cec29b1acd366e6c78bec9ac316642bf85d8993b041464e8d609b3300640734d97811a13e26cac105193a30926c9c57f0bb535861478d60820b03d414781049b230ca41b045f1892e17c434e4d8f807a0c8a052c083014936266c486709b1b103c06e8c3f1a5d362e0798115025d310e62183b69b1302dc0974d878cd619da6c2c3b9093e1a142124d838afe36062cc85da9aff047409d45bb9aa616ea693c4d70a6115f623a83248aef15f421e85769a0f158420383bb1992127c680c3cb1a4d33461f58360994f12240c5497d88ba1894609467f881a037468e831d12f917be2f7867e98e311ac1924c5f81ba34bc62accc702013106024847902e930f6659841a9873183c35c497d998e0ee2362c46b0641108e14684228d03102434046c1880230e220cc4191a01186620c8618883f107c65343b18762310235fc41918791aee1fe8cd08d73103c68746af8832341a0b3c46502cd1aae2078caa89bf115c26f41db82ae076a354c15f18bd1a8e0cc897c8d1b068462a442982b231c2099c41f026505de0ab817688371064214417b82ae05ea0bcc15702f1075e0ac81d683bb05640ee41d982b207620efc15903bd0c7e18a831e86c3106c1b043bb87620eea1dbc3b1076d176e20e85da825f107c0974135883e04d22eec41d0bb9176620e85d886cb106c1b2436388360d8a2ffc68d0bfd185634686148be31b042f846578d82195a311c6c10c4519ae357866a8bfb1abc2fe43cd8d760f3234bc6bb0d7119a636286688c831b1432046478c8e1aaa349c6470d451976323865c886f1afc21b45eb8d7e17aa348c6bf0d5110de34884368cff1a5c21b45f18d2610da1e6c67f0799001e2f880069afb11fc0bec15702f935ee07d8131883e04c2212c4190849177e20e85de984b160c6124c7782ba31da649c1591925322e0af8c8a98e705746394ca582be329262cc47718b113460af84d082eb056c0ba417382b605ca190c319064105be0ad816e82e3056c0b8416d82b605b20c4c15d0311062e0ae818a830f05740c3418582ba06120c1c15d03050d3618d834c86470c64191432586320c920f2c15f03c9094e0b08252982b058460a4d7985ce350267fc2e31a4132460ae8c9098c307f4630442381ea10640828cff08453496692858e9a6b10042cc857f1a6935de06f8d589aeb0b9c13c4cd58ace33526a4c419051a35226b7c5671add35ce08a8c3099ab0ec42078cd48cf319e43654661865230dc19886610cd135c623684b299ab16ec0708cd49837106460d4d2f881e34ba6b7c40f0d01109e20c84269adb041464e85909ad7051466f4d69828a309a6b3c57f0b32103c2b18d359a6a16ea6b2c41f01e604c2684c15b1a11169e2d385a508a5198e35d86628cab33fc08344e189ce138230bc6550c2d138627084529ac732cc2c84965812e25926b0c5830b210bb617685e28cbf19b432f43b987620ee26afc0970251357604b8391143d356e06d84091ab315946644d57881203746644cad883e32b26aac60f0c95) (ReplayFast.packedGroup 6 0x1bbc0114c358afe0b54666467d88160c746a2441d81be30d21f3c41d19ce19f41f38d92877310141dc4d5f881a357a199c0f506651b062b386c09ca7132474d4e3b83d6394a49fc38f127d261e0d589869adf16646714c99890a3262580c087160117a601d8e3a82cf05540b345578892111428985570bd116de20e85b6827b051c09e4cd582863412669cd6f07da33525fcc56719a52fde5fb8b8f0a422fe274fc51106e9260e0e1817092f31c6c27e87268d4725e474f86a315ea06944c14eaf879604c2756c24306213aae15a83fa9d533a9c5ab81f716893a9e0f481f116f93a962d485d09d4716a41fd4ea193d6280c0f689e09d3f25e44c58b0b03262cc274ec60f1abd3a6e10084f2995303842048ca89a4f0a7c08145bf8726349a2dcc5b907c616fa38fc71f0e42114a160c16102be0b02459c08711651a360ab868c9d33015c0374e4b8082392a74bc46d1d2b01040b84e93834e07d443d4e9180260792747c46d038e00ec0b8418983820622746c6910d353a2e22184f29d130d0c0394189890e015c0c44e87897a07726b6c0f31ad93a1624481849d0712fc2ea4e8189fa1fc273fc2d505ae232a73ec057030d39ee02b81829cf3015c73bc487030d39d62cc8cc49ce701347314e71837a015c24481869cdf02040ee417d809a05f2736c4bf03b939ae2928e6988fa1262733c04f1cc5399625e86210c620762731c48102f53986027847f02f5397e25383a69cbb126472dc6930c5d2f462448c72970332240ee4b1b96362f440d38b80930f069c0d6898680eb0f741f080749cb300a46094e57899208046454e1d88fa117470e802f805e304a72ac33d18c5394e03f81dc9ca315541294e31806e38c271fc26104ae2c1a49fc37b071224fa6fdc4c309dd37465278aa104c22b5a543ca87164a09845e5438187021092643c0591bf51b5e6e886d6864b00f4235833f06492d7e2648473040e13ca58fc48f091a2252580c2051c2124661418918930308041f8497b88e211d42e6497992f6069c0cd81b312f125ee4bd81ad032a2602505ca0b171125ee71f897a94172c840fa8a1093c7321c04f49d394162c044f181f113a52c060f98b009417282c58f81ef16bd393e1f885ce9c9b002c00c80e8993314d464c408b826e022c0574e4b88e605c2724c23d06112e9e300868e962311dc0b74b0183f62c024fbc1e903da07ac5888ba718aa27da723cb791706096412b8255174629c46928b0e9c8b30ec0944e43961e27640fc8b289c8309545504e3f83422bc271ec48f1ac6109a71dc1c302d938e600c80ee9c6f0a1414d87849b97372c4e781e913d1372e0f781eb160d2bf64ef8b4303ea2bf245fc47302dd0f9601f80ee825712246e5412382460f94095479d8bae22fc3ce44e7882a139c2b985ca9c6b028c4e44e33808638c6041809e9c5f1544716c3a71c5715441b5854a9c53111c22585129bf7062c24485e8916303ec2c182d7116234566fd8426987b0e5461e8d149c4f1554712c46f0ae9388e08e814c87e30fc41f982be9c43025c1c680cc9c3f05041fb837098ab010462a4e1d89321a4c313430d85ba0c3270dc2dd023a0af209fc11d027d3866642817a9c2f15945774e078ace1aea20cc0f3083138161b583aa9c07021c700c037013d37fe0708a4e9bdf13ac2e84dd3823e094a3dfc0f501e61efa6d8c0db149d35162b08d449b4303745274d8d8d2e16426a2cd45076d362622484f286bb101418e835c80f303ec03c8d7a99a7334c1dd4d5998062ec412e8b249a5f13742de4d25808a343623b8174999f03cc03c8d648f3b161c3ce4cc987c6109a659c15903d2059a62ac473043e05d261ac565080a36f21dcc31d077119e633c8caa8d871b0c65548c98ac6231e2cc8d250bb523062c78cb3084922fe2bf85830f4122ee34b86070b220f2c08148b98016079245bc08103ad22d61d0842e9167083463244a5810e1292458c3e507c630ca425c23d04551eae2b285630f55211e1cd8424908b100c6e9478385a203ec30c82f680cf019c452441981b610622eac63103b90cce06d8dfe80cf1dfc4518067028e1f8420480dd06660f5c1ec8c551092211c0318565077619ec2ea829b020d0cce451840906660f643c1884b109234bc2cc856119a51e0e09788ab0ac222b2199c333066f0f644554333866636246c6433381ba1024199884b11622112199c0dd081203cc66188b91191019e3bf87830fc2228c4638337058e22cc03388bf01ba05341708df510f60a84030810711821812033c0dd08120f7445d80670ade03ac16382db1bea0c8443d831d052e29da033c597091612a443d8067063a0ee433b867b0972175468683329167037420482c7199e22ca078c0dd14f503ae078800d01d522ce0a682e1061217342a280a31ab919fe1638e0e866f03742048337116603d433f88b7117d19fe07a828301ba1024664855b0b2e129c33f88ba866f228c19b814d186a03d445a8d49814633f604b8a04986b30d414188b5916a0a8443d82c70486330616e83088d7f0e4404b86be986b037420c48c7986a22a245bc28f1ab11e0e3f087831c1222b2458c0f50ace380219bc0dd081230843428687093e198c30383bb0ab6165c24584a9094e21ec6a488b1072e018419b4783914622dc6618782918b3084461c6851183127c6a648b7916e))) (q (ReplayFast.packedGroup 6 0x2c0374f718c5e18dc663c17b000a077225ac46b09690b961728d208773331c1dc4a7394e6098412d8ba894e729ec12a8a729edf293c12d8ace9edb26541978bde9ed70f741ec83ae9ed30d2c1ba4e29802a006405945ab8256122405a8e290a2a144c176843b0b553d9e292852b18193d9616283109a7b0e4404c8ba79b4a2b0e5d380ce95332b0c54c4173807611b40b944e7882a139c69e85ca9ec73534070867b0c2e048a7b0c38d1339321e64381408e17229c455870b10850d8e3368ce706c535962b08d6495a7069c0174a9d96122c5c0cd8af295332a5c54c81b115392b0e56181a703462b4a561cac303562b027afc5a319e93d7617882951225107e06d841e9b4b0ffc2134d7f882a168c2e543c795262f6c1308b2c86cb05146bf436386ca0d8c1e38da49eb7081c76b4f59882a15c466d4f578fc2028c68d4f5584721a2c4234f538992322a385c7e10e161dfc4628e1587aa2292385c7e101e63852330c27f05e917660b0815d04ee1c2a248c3790cc10cd62aa857a81a308dc24880d1066a02a41e385d906e93d462448ca28daf03ec36b461d811a1872757c1bf049533261cb841a8bbb02dc67385dd0bbe0fb4757461988ee15ea1e2c2d50c92194430c8ce719f633241e24f4f8b3209fc2d64f4d8d0610927a5c46f0af5344626c8cd18b3216f2143c28705f5108e1cd84228daf161c61943c9880234441cd86d6826b005c00e80af06e104ce33680b7015604d409983c919a11e6614d82850f313d2611780ce9e8f2c1459481f313b13d162008caa9d770ff475d4f4381e6349a1dbc3fd076d3d0626c85bc9a330a5468c4f3f845e08cc43d4d358536158c69a4f3d84823b1a79dc6570d393ce61508e3c9e6f157434c4d2b8aca353469585929e3f100c78f84249e6b03741dd4d5b81e60a6c6ad43cd879a1a1a762c3fd01be15947624f3387122362798c29b05321de2797ccdd1e533ca417b4eb981ae01140774cbf997e3ae461685ca9e5b0a2c14f879a995f191c317464d85aa0bda321c2f7195e190c3264f2b92ee2a840c98aac9e53192c3078d52999f045406d8cce9e4f06647394f2581be20a2791c0df0fe53c860b0815f05713c7e342860f10893c76194837906613c6e2b18dd89a9733dc6a54f19881e13747888d339a6616f278bc44309e13c5635e8f1399f636a25fcc4d51d4207cc0fc8b44880f101c5fc4d5585f235540944cad85a203ec6564f11881a3a7261acc3505ed3c365778aeb0b162b5a781c22f05f13a7604a81289c2f0b443f5461d80b202ba098c61d02611996332850b07420fbc1b74da98802109a6c6c6470c4d30d66d48cae8c870f2c6c642759e1a3c0c2058563186a09d465e83ed0ffa109c74e868484eb3c0c13a8f0d1c2e0f3c3214f0f959225dc0d28aa09e1b3c0c13a82cf1941371605583471b8a04a2785c2330f9909d62b1829504ea0bdc6d4cda90c993c0e78187830ff633ac16a890b1a5a2352781ce17079e23f270bcf031c2e23d2783c5651e0d36de04b8db71abd3c2626b882a9c2f16242bb8e169e0f04543404f038b1215dc2b18aee8f070a2c3c14c4f863a10141db44938926313a30dc0ab068e186a697c20519350ba617485e6864311c4190411180b60442626c40b1a5d186e09a861b1e05163e626858e89a7134c1a64f0584720bf261bc37f186d36a634b8da89e070dfc1b04d87871a0d1c6c349038ac6240a780c22f115d3bfe04c8a249acb0a7c2bf82d51ac93ade75b86b68ccb142c33288b497f3037c5fc4efd83d22c8277dc5830516163a75cc467095d08d647c82351105190e16a88fe84eb102c75c41038b06192432686430d2e181c13a8c2504be040a77cc0411da5377621c8ddc9dc310e47704ef7839631dc0ea4e9f888e112c18d8e9e9deb01540574ef3847a0c426e3c0491b8d3bc603189769ddf25ec1904da3808a05ca6b2c58f0d6a02dc6738da31ac935b60308d6c9ddb011476b4eeb810602ba774c441089a13ca773c4db046202644f84d89887a3622772cce71b253276030848f19393b8e771847107f616cc2774c71867631c2771c471098e13ba770c44309dd34e60798d389dbf10ec22485749dbb3b647124ad595aa293407f897497ab0a6c14c877a979b2df45e6852517a93af60e68ebd03a93b6e5c18bd90a4a2f4a75fc5551d7d3b6621e844909dd0dee1bd841a91930a144644ed788e605d203cc2d700f13b560f082be9b5f0dfc6d74ed388ee05ca464c57f11913b462d185d0883b0a6c20e4cb58ac632d2621c3ff0aca310a65ac57f19693b3e2bb8a789d9b05945904ecb84820c22271c4e308a53b2626e809906b53b1e16f83089d8b109c34386970c0e36aa6ecc5831bb13b0e18e8bec9d83015c0394c4387120c7462184249d7f11dc2ba4d77853635da75ec05703153aee2b283ba9d730bdc657864b07da3ade66b8d309aef10741e58d769d63002400580ae989f0b546274cd985aa336405b8ce71d613ad611782fc99c30b5465783ed19b901e607a810300f2180c1f68ce719c1375e1f18dd699b30a7c66c4d77880a35da759c56309ae16e2758c2d51b260fb46b24e9b816e339c09983ed1b2524ae2b18565125535165cd8541173d3336514825d13fd2e165e38bd706aa2812533cb85170e0ed453346f780aa00dc03946f58dea1bdc01146f18de2) (q (ReplayFast.packedGroup 6 0x6445bd4a31863a2e32517c25104f1268e4d18da4945b025c6d28c3b024528ae1458cac914f0a5445349c5853e341a2dbc0dd0b6d27060758a4e9377036c6a343b985260ee24dcc3291f2d26de2108066824f049c67b8f42934730ec6af497586860eba15dc2bb058525ce0e08e7892e3155460a4967858e256e16d830a8d4333dc68e465b966a069c59746338c1e357a1dcc0df077117e6207841e8bd7037c75d449d917e2c442e6449b828e337a235c40d1b89117e261853909e5077e1b780b481ab11ac6dd402581aa2a84012804b15c5009e23f84991cb6316a012c0d51542009c01281f303ce077c05189c483bf00940f984d503ce077c7c98fb083bf079c4e040ff8d221412015c63303bd009e06a8aa1004e0cbc56e802503e613540f38fb30bd2028c4ad402795ba00940f981ed01aa009c0158a9718ea26ea015c02715ba009422f81f303ce3ed40b685e902de00244ad8439030e26dc0d0802a804f00940f981ed01aa079c0138a97137601046868ac1158e099412c8a4701fe2afa013c02708fe00940f981e708be06dc55389b700823434555826504b2290c55280ff81ae03bc1ea80e6804f0634230802503e607b406a81e7004e03fc54b89bb0bf201042f58d0d15822b1c2c58f3b0936127452340ff804e196c01281f303ce117c0db89b701fe28b222fc0d51541009e0c68027004a07cc06a81e718b6117c35081b7014626d2350c0a3136d009e23080268cb70634015802503e607b406a81e70bd617e40e189b51456029601b80a48bf3079c54b89bb146200ec05245eb83ce25c44ad896701ff0104052402b88fe0cbc230868d004f136c72e40259562035454a84d503ce009c0128abb02da01141328a44804f2acc0c680ff156a1184013832b01aa2a5426a81e708be00947c985e9036e2aec55b89731546162c23f8fc309363cec4dc869d148a0104015445f89aa3eca07fc0d5152a012e0f38c40804f035454a804b004e035454a80ff038a2adc0db8aa308fe17ac22b818d09aa25cc1978ab103ce009455d845f0b16011404c849b1372127634e802b8cae00aa07fc0d5152a079c62e8ab501fe25d222fca4504ca2ac207fc04102d9009e06a8a9509aa079c5628fb1008205b40f380d5152a13545628fb100822abc6868abb08be17ac4b9818d004e17d42368479156e2ad4197852b0056196c3508fbb093900ae015832f063e0ecc0778019193d009e06a8a950bd625cc52280270097318c55a4027804e06340f380d5152a13545628fb10082268c32e85f9156203fc025832f156e27062368de89347009c0f380d5152a13545628fb10082343455d845f18fe0cbc55b846d02e917ae26a8fb301aa2a540f3803b1306070c23c8ab50bd625d61aa89b88bef004c04e45eb9ee602720bec47f009e3e62034c1bf1a25012e034804b014a28ba06ac1f1157900960f38b111a4a11dc6868de9031a0094024803b13462b144ba8f93036e3f0455c8a4d15c23ef45748ad51552056403f831508fe013403485f70c5217ac0be80d504d631ac56649a3831a079c4d18fb1138e27044ad8f93036e11844e289b7137a0cbc23f804d01fe01a42fc869309b612627e3c3b515c53f1623f8f989f8307cc7e0497592ea07cc4b949838076260a6f0c03d1bc115ee55981ef15351126224857a9f872ae47e0c35515693efe2e28edf09ed3ef6574832f15c13eee2c58ab09f73272456481eb15793ede22484f69f6b079c0514fb383ce2b140518fb0958b2b140fc81f3155d2b1655c81eb15893ec64dd89c703da26e2143c233050d040e07a81029a0f037468345dd85aa17726f1c465063e378c0b34faf80b202ca7d6c2cb1bdd3c466a081509d930d1c76448c7802e007405945db8ac215fc4634131822a04c417c83cb0c92192c673860f1aa6176a30fc2d50c3d313678883ed18993eae08e83fa9e6b102479a4d4f85fa353c0834fa98ada16a460a82bc9b23004c04f4125881203740924383870636427d3c41507f5047e15c82bf023e394214ecc1b053a1a2a561cac308493e9616782f89b8b045404b837f1b8917fe2ff86509f470dac28a4fa188ee368a7cfc16102ba09da7cec11d0b5e0bac15f4cc7890212fc6634f9b8c5218c462d843503b53e660bd8e5b092d3e5e16a80f30c353d5e2758f7e9e2f0bac6904dbd88ce13ba32ac655084d35b62b2829b1b79040605c8100995b04546564d4982c2057c16148719a9221dc2b388709a93158c2b28872913f159c44f4afb83e62bea694c4391e2d24ae49589370ace24a21a6c4cb06ce0d32453c57f1a51019e453806707b61dfa4d0c0971341019e03388a6866f123c1508d6c80cf019c19b4d4780c6351a033c0fd1eae352417883cf00cd35263f088a3053e3522259c4b307ba12c27cacbc31642064459c4f93838a34227c8c30315a13e3e16d8c149dab0b7c6904c79804631e476a4cb184fe32c279dc02708b20cbc1da831f1e76126a642c02902fa321460945e9841e17a27c6c46303f600ba7c5c56317b53d062078f409f1305341854f8785963b2a7c2c55b0d553e062cc8f809f07161c1698f2e9f030a242d64f7f8b520b242e84f7d847618f42f68e66982f305c0ed4f7b890e31ca7bcca4b15b609945684e6f897a39ba7bbc1e709e53dd603f8e86896b0cfc25a4f738026002c039406f8026) (ReplayFast.packedGroup 6 0xf3c38b83a107ae1c4c18e8319071a2fb2074c561189d008607480210e360c640088017026a0f6420983db0e3a0f5c1e785a30db61c4c38b848d063a01c40318998826b04d438e871b0e42135c21f844b09de00840588011003a111c376872b073a027c38984af012e1234510413587b20082074c0b100420c6c22584470a220dbc1ce8713002e004407486db00e2018c008801d0dda027c4b240e98042005c00e86e7015e00440a28acd0dd9008638d80b10636112c223802101d204d41d7836f0bd61442067c231019d04d607483af026903a638d8719073603a429945eb85ca1c8426b87288a67109420186ec81d303a41ee871c81d31a1424f871907be0f4436d85eb0e2d008638d87190e22008438e86ed080603a438983df0db60a7c7aa40e98e361c641cd80210e3a106c34486ad0e2a02c418d848d0a6613ec386836e804300841e9871680430ecc1ee87130022008400b86ed07c21b6c03880e902a61b8a398cfa51a411c3638d83770e321c4438e87310e42100439a8d2d0e1a0a2c7aa47358e32100420d868519ae1cce39385991a611cc638d83770e321c4420d868f0c021bb43988a450dcd1cc639886ed06ee1c6420d8685093e10546a687168e631c6438d838f07fe1bb476a8711084a1a0c05b85a9156e1bec6118d2d0e191cae38d80b106360dbc21f8dfb0dda004400e809f0726025c50d4729816213ec38c839b08021ca434486ad0a1614c466187148e53109438c47158e2208e438d470781060dac7d747058a7e381237ec409083d16ae0ae85aa8df302345544035806a378a37ac1f515a51bce0f68e6e8de3104c45a4135863604d2374c5b504e91b9e74f80b089a7087c72540918122134a221cc730886322a0c0cf9f030104d609a80b08dcb0a5479846e1882637ba364c04501cd16c61c88ba687d310342d883eb07d234cc6af45b1881a025c1ad8db70cd60fb436485bc8ab316c42ac44cb8556132a36fcb1903f2274232dc65b0dbe2a740cb819f1615196e370865b034606ac59846e195e62bc40d88af48dbf063c0ca8a428dbb264c0c98b1c8db3132464b4449887611222f8cae506aa2b7a2efc9ab136209644d445db88c639622c3c271047631b40bc428786aa2f7a058c715050e1bb409680b08a03166478c442f88263d5a1bdc41306af10bc1ed814a8163004400e8017013e02c405589a0819f025406742eb8e1a22c4393428786ae1bec00e801715761bec00e8017050e0bac2c342878df6047427f837b050e0f5c1e785010bbe341461386df0e6e1ca439a8739059e176a2efc1470dbe1cdc39487350e661bcc03180f518bd14061e7837b05e21bec08e84ff0a020a1a1bdc3db06af1c6437d835706f5161e0598d4086f71bec3888db30e4e0dec1e8842106f6143c38a8011002e0e1c20d868319ce0f540a9807119be25dc39d8d6f0dba018c395450f882a2afa1bdcdb3050e1c54287874706f61a1424f8d4d0df1143e14387150afe0044010801d002e143c2c386f5052a34ea2c3c8c50e2d143e379873511860dea280c5010e721d1c3a486f9138a1b92280c44b089e111c21f871f0e221b6c7c0870c827f3c4409f44ff8636104c7514287850e1c641ec871c86af0b744638d4085130d8c7a642878e3a0a1c00b801d0162108438a828906270f741d3428986320e1c1ee8289015628ec1e98717063a1c4a144c3190022007437086fd063a027c50b86e6850f1c742278021003a005c144811d050e0b7457085a9058e0af455d8252850f1c446d9871508420044225801d088e027c14383ab0a1e0e1c376809712f22872143cdb30e4e1c74210896b07fe1c541c384250d06339c143870d0b0e0b4c2ef42878e3a0ffc38a8387084a1a3c32986850cd21a0c673851b084225ac28084ff0be21c341698ce3050e0fa42cf83130db20d5a2f8c71d0022007404f8715070e108401080170be21bc404b8a1f1cbe288a2f8c71507fe0e1c212868f0ca60b4c143871d0022007404f831907a61c541c384210be2129c25483a70e0a3b0c38345f19446025c37643578be2116c22b8356851316d421f844b051213bc21083ab0e2a0e1c18c8011003a2fb45ff809f07030d5450f42898dd21c442da871508020e1c6d9842515d21a1c30383e1070230ec39880f50512347c1ee873c98770e1c20084250d06339c6b7870c8dd3335438a86db05ba10041c384250d0a183c33483d30e2e3b2459a86e918730b147654b35812e0374091496b99be0f840a946e380c603744b543818dc60e0436e86e50d06339c6b74b2f98721a12574c01d002e2aea570c44b089e111c21f871e95ab08e417d4acd813e346a563cb29144a07bc5b54ac596c62e240f68be495830254722473b8dc6018c39d46ff874a2ffa370c3d30dfd0e061c083dd0dc112e625c8f1c957f16a455b4abb816635e255bc11d1bed05ce0e38172956b352c0914ab3858e0b1427a44e389d2138a558c6470c6d2abe23b833495570c241888aa982723bd24f0c4bd1c75197e4f589d103d227821b0c329063a0d1c78e865f06c1176e14785da954f12a42a545578aae094a552c1a316652a8e07a8e1287cf0b4c07a8d1f07ce180a1aec09706b92a5e12489f482070a3c169810305f5168e2d18cbe952b036c6a74a4d81d629ea523c0db081235b2522c0a918510ee603183b89487)))) (q (q (ReplayFast.packedGroup 6 0x1e3f98007157e0b04280c11513450b0616080068947136c45643eb99f636921acc14319bd0b061ed88ee800f001c3f942bd822a140208bc0091b21001e08b8007028e341208bc78d10aa001c08a80f307ae26ec47440cd858a2b7202fc0a31421001e00387f280bb025c2d840078f1a045c1ac82dd000e025c075805d01b626ca02ecf870145001e08b835911de2aa460d868f0c021a1433482c705ba16a408e82bf057a0b042068d79049e0944054808d012e0e442d880cd00b6017c030806300ba0fac3a18745000d0fae11680cf114a004444088e903c6128c0ea816902d606021f4c37507550d660a680eb1b61046626b839307d1045e3c68949128d001e06d86bf06b20fac08b811906b6001c230865d063d252606d8a2c928f03ac04b840d1296036c09186170d9a330c4a685991b3a32ac2de89490ab6135c4f2894695e7335c3078c4c95e30fbc1fa85ce95d302544e44ae597120c0c5ee48478806211a570c095045e355256fc57f1e712b4e14a82fc959b0b4c4664acb82a22b7255fccd510a92aee03b899286c70e141b14ab9887233942cb4ab585422f0a4f2ca81058a165c4f2826695532a8c4664719812a048a082cc1f02091a2e11c868a812302441fd47138e321c4c3aa41ad932a2c840d68be2954b065459c4a9f931a196a3bec6e505260a443be4a2194420f923a3c74717522c541318bc0953b273c58381f916251d1e3a38b1d04ba2f6a54dcdcb15f917de00485f694772e2451d8b62931b2a6c4c68189153a2e0c0c78b36953b06445524a9b963a2c3c0d7819712fe062457c4a79931a2c7458781af12fd263653c89930346263253cc1a91bc929ce5b18efd171122e645c817094df0b1c75245a5858e17322b6c4150b4a15b42e746a1822a03cc350812494cb2e1c50781eb16c128ee0f58a10916b28ec45a49c581c2102461f8d4c916b27145844425884a22d2531c0eb1b410f0e20a83c294bf07ac5318a6f04b229923d6c0e101b61eb252cc1f91685295e52b8a5916b2097c5a54a5794ae297c12b8b5094af099412c8a5694a3099450249a7934e07ac0f98a6a934f269c0f689ae888f3b5c21fc447087d29160f481ed1651290e0f481f513cd287650e8b0e93bb130c29a8c8e916b22d44ee81fb15f527764e681f113b928ee7548aff03da2c62299c07f0a663e3238fca730e3e294a12dca3b1486299412d8b709487098412a8a6294772c2471f8a5094430064006809c943b2d240f789f494372e7c50bc1fb13e90f1e4ec8b0f03d62c12073c1090072039a133c3c704ce098c1328a5284cf29ec1338b1c93e311b42fa49e59b9a34224eac0a31409272e23b8de8938f391c5ad81e903da07ac58e8bd718aa28124e2cea7168926c614d80db156926ae1168e4303ee07d451249a995da0c145cf49a5851a234a4d0c23d110526661cd8df3183925c64cc82db05fe08f44d2897113423de40068e5092e326947c78971087a368c68149a595a22b2c12a825904ae2b6c54d8fa1149526867bc8ed315a22a6c1308a4a93371b2c30a812293330b141854979882a145a344c68910f925ae4b581a9035e2c2a4b5cb7b034a2c5a4b2c3911be2038434286d18c1e1b42463c6851b49231608a8d5e9187103c67c8d26916b10945868b4703de27c23a4cf130ca11d1e12a8259165904860f28deb02420fea2ddc40f0b751cf602a836b01670234059473b88ba06b4609473988723a2a39bc07f032607bc0584735804a271c55c81ef153d12c623681c509611cce2618dbc8be317c44e1472b87362212394c473043a17d2393ce3113291c8614d88fa8e3f2c7412b8b148e3b05fc13e471b81d62a0238cc0e101b61e9238bc00b1b311c562b18f151bb11c4e06f88068e230a6c06f856514f11c3614a8bc28df70bcc5e146ed9f2a21ea304c5631a621b2c36386090d2e36aa371c233110d1b6e0758dde8d5f04e40a8468991120b5c41e465f867a363a323c19b1cc114ce29986208c6f06e473e45eb890205e2281c4bf1cda149423e86370c8e140a2d1c6210c62075a299c6311d0d144e22e819508fe1262285c5390986144a257c1bd1cf112360278176889f12047338caf0a09112e0f381ed0bea2692223cbf91d4207ac5ab443f97f22df2212c42503ea07e40f58b02884b0e7c4ea81e913c90e7e0f681f7139502be21c843b0a21005e00b801d015d0e061c68ec286370c6c50c8bed06a62fc218dc31b17fe0d44512431b869e0e0218cc3030272052c1ed815085d7002c71c42b78902321209ac17718ce10a2058c4bf1ce6319c0ee4071856e3aaa010c65f00422c240f58afe804307d40f78b44802304d438c80110e3a01c4390848d06ee1004212868519ae1ccc058831b0042142c1ba80a9091a0e7c38980710e4204d438c837708021094347860105d6388437642eb804202c4246839f0e2601c439080110e3a04d438c837708021094342849f01d21c5c03183d50db501c60588021091a0e7c38981350e32004438e80710a1e310c38b407180221c7409a87190162008424683ff073e1c4c18d844b089e0074223843f002e1bec05783750d5e13ec285853f0d061c9c1758ce70bba3584388867f0e3d004601080b1091a0e7c38983190022005c1f086db00e2018c1e98717063a266a246c6ed026a1c64008801d013e357209ac0b10042) (q (ReplayFast.packedGroup 6 0x335c0988403025a26ec392872312160b6414a8d311a32158c322859d0b3616042c987810b711db66d9876c8f03115c34a476d89fa1db460d868f0ca604c44398ad28edb04c460d868f0ca61db43c086870d2e26ec78082f3059213ac46b85831df634ec2ad897911ed1e0660d86870d2e04c446b8f1b12151db6569813089fb13f42d6cd2d0b5919e621788ce8b5b10bc47f44fd885e233c098842f0b0623fc21781311e2e23f4207856309fa1afc35b44fd9a3204c217cc3d10f1109d627e827505f2306c342860f080623ca13ac2f9026210bc13a87810eda0254117811505aa355478183e315290be621782f102a6337c17c8c1b0d1e194c13a86791e061dfa17cc131085e0bc40a982750f0202541178cdf1e5a1e6c2d683e305f113f657e8c1b0d0a183c20184fd11e723cc74e81150ecd23ce13a877e89fb10bc17887770f2d0d8e27e83628e1b0b24275897884eb1c3413a82c9085e0bc4096814f11e604c213ac131085e0bc4096814f04e91c363868af495f7053c57d470d85921c340984afd885e1e3a57dc29515ad2bd621782f102a604c457a8cdf0ecd1da638a876895eb1e143c787150f292b661d0837a9557025c3504a959dca19224eac0a3012a2842455cbed1b9e287a270c4e10b9521ce11c8904877715841dd442f879e0d842178a4907b60442319c0eb1d9d10be0988295079e0d84319857f1b4e034c04b8873085e2752439c3cf0c6622ac09882950afe369c6b3887291570f3c1b08131052a15fc6d388ab022118ce54a8131149a0f3c42a83cf0c6623da54ac131079e0d840888a4d812e3d8a42fcd2110bd25361648bc28efb253447144818902141239dc2f10ef914ce0f88532873f07e41cf429d853a04c2014c0290e751b6610586d88deb117437a4a499e0e04c24ddcceb0261201e00388069297010c63843618b120d82484c08d15550d361f7834c91eb11bc7df48f3852a2b42461c1030f0921d61668bc2824f036c2068115024d14062958be2820704c414f85630206036c1f685bb1a02230a098c361026223cc1e7850107aa21d21c1c347070521d61b0813111e5187e5878b8304aa2de2280c8f5129614041b0887510b6187c484494b8a0223d46968c1b0d0602dc1b089ba8ae715cc28b48f586c20bc40a98cdf12262b5a43ac3610f25140647d836187b20d8409883d311de140442a46d190ea036c1498ad90da123ae15c8dd3057d107e167841e86c30f641b0411b9c52046a455c8f51ad63d3c46646bf8c1e335c65c8d5e86c30d8409883e107a622ac17886be91570f4c16988ef04fe33b46d2436182620f4c1b046cf81b60a4c36786d19e52337417b83cb1aa10d866d988f686170de41b0413186161b4457a8a49081238240988afb14991b461858a490da2252c42d8af5149235ac46946d195fa2bd4524879305261b44480842f07ae22ac475806315292bf657f830b15ea29244a58e0915f92bfe5248907061629242cc84070f252bee57d894c95fb21dc6b5891e95f710bc48346d18526038478286d10c952bd64b28af487f3025445643f387e60fe257aca4911f50c2e524830b12112b8615282a904f12b6e6b9878495b30b5442b46cf85a6233a17cc2d31aaa1b3c17c40238022008a33dcf350cf6185c59a4ad585e20b4c73f884e949b045416a8a4c957f028c4d94aa9863a2f7a098c2d501c204c2526cae1136d29261ec8a488d9f19241f686ce933702544cd8f40945703845154a4987c22922525c15315b929261788153076603ac6ff467985a61e121ddc679077527060bf81cc929703844a3c27f1f050c2e1858d2d128e32a446949478616251c4e080e1145a252a515c5670b7527966e38bde938318cc42d49bb91a6308c42d494d847224024a5c30b11f51bee37d8bdc915708bc45549479a5a0c2c0708f5d07662932478c3b30b6a159c76748e980aa02ca452c11b04a51e365258ad9076a2b6a3bbc1531a2d1d0e01b8f73013d1cc60608a3886170f841ec830b0e6234b41d980eb05e204b40a78da101c232a452482910eee04546e6855b0d011cc66968db3076603ac178814f0e621da4070827f14911cc606e829314910c2e1f0830a8c130384703430b87b20c2c62584090f1e109c34786530e62334c3ca430b81ba0bc40a983b313810446479878d0616044430487428e8b10bc4db4609928e34b4466411191e61e34069830b0222001c4778c1b0c121afe2d888cc8c131a1c30383328b63054c66f41119b66044421789b7045e025414f82fd0c96183c452411191ee367447a4103881e036c30440d391e223cc081830b01a604442d886bf10aa0d9405488f7119a2b3414588e915a91afe185810301a604442d888550c67051468b45b1847228ac46641118206034c18581111ad62152088cd2d047223dc16a811505f218cc32540d38616034c477800718361a3c30086530d0602dc466828b1846215456a8c29059e02a409f40d38616034c11c88ef012e16c40548d7910a9034e1858103000e04b408a8151047223bc1c78c1b0d7e1a3c06c86010222034a081c8f10f1a23cc3a2830b128e36cc47b82390205251e65888548e8b1e34479830b0e8a23346bc80a904722b4c474c64f0bfa30a23a2c8cd0e8a0c2a452c0db02451d16696874391ee336442a465d825a052c374430b800e2372160c1490615) (ReplayFast.packedGroup 6 0xf641e785bc8c83079c04c85f981460b1c50845ef89b613743d845bd800e15dc07580e11526159c3d587b487cb035c1f2416b83ce27520b1c10311fe05ac0b185ad829209d216cc4dd144909d60f380951c69049e163812682c70f640b5816303ce0b1c4ea41638f6e1ee42b183cf0aee1eb40758a928207040c03341138d9a3e12081c11302c616b416c80fd020609d447e41038206058c2d682d90bde23ea089c10302c616b408982d9022a103c2cc85f90d72185c36685bd058a0b3c76584d711f10b661e782c505b1185650886051329044e08181630b5a23fc1ec83cf000e04bc08982cb05b1181605c8a388bdf025c4d845bb85360a0c49045ad8206058c12683d901fa00b41e781111ab6238a0b1c16307c216ea0b1c16311f616b408185ef1e0e001a2f7c3d50b77058c3c7449b822a126c691860d1aa516b6126816382c626dc13482cb07b616b224dc2d70dad09a61ed80f882c7040c0b1826902c6126c4db42c3818a2842134c9b7029203320b1c3d902d60d6401683cf12561aac36586151189040e08182c304d216ec42b8103058609a42dd806701fa0b2c0b185ef07a60b841658bc306120a5c14d823d112d17be16580fd024e0b2c06d80fd0bba17bc0758a748bdf105416580db05ba04745408fa919b5177614d891885b303f416c45bb81fa26dc16585ad879e058a134c103058609a4126459d805a0f6443583e3079e21a2203c06300c22232134c02d11460b2407e83cf01d603f406d840714ea0a6c134448b81fa0a6c489440787a61c6a161c1030586122c47e859d02060b0c24584068b430c1456b440791fe166420383d3000d167e14b82831115167608182c3091623f417b88fa85b30b64003448b87b2122a2cdc2c51c1d16461e780068b0302e4508449b879e0b140b1448b81b610bc07e83cf01d615dc4388a92885f051c07e83cf14c6001a1f1c57f148d0b0e16183d904990d6601688e48587040c161835886c309446ba4359805a24ec49c82f78ac6036c2dd86b70c0a36aa161c02d11c6367447242758596049e7ac81628207040c09382c304ea040c093824c8587040c3c78127936e0f6c09342c1805a2382093c76701f20b2c09341038206019a14ec2991b4d044e2b3856512a9040e08181130f1e09341ac885684d300b4471411384d2044c16d82c50581044e6b5811284d303e424d8766820709a4081878f04eb335442b42698206093601688de82c71b6c0034131850a369a081c131020600b4428816301f105ae01688e682c735a4167802d1196239447388e31b921b4c51583d311b9040e0818131858a049c3b3812982922b72093c14715b9040e07c8103022700b44284103805a35a41678103122a245c20685630b32044c6c941039ad20b3c01688e511ce10342b1810282271afc36941038d7e1b4c6e440f98f0e00b6098802d024e04c401680fd020603e4089842f05e22bea089c5af18361a3c32986870c0e04c4201802d053e26ec06d833305ee2b4c16786551176044c02d848b036634b41168c8703a621f207cc103025200b460d86850c1e05ac06d80f88253047460d868f0ca61a14320860f0d0e04c4201802d053e03f41b08ec51376036c5698111059e195445d81230282016c14e822d005a036c08e816b02620a7c09485a91f4e37ac161824d04d2058c77b8e92820709d421788571e2e040a13ac02d085e1b4414e827485ef306c342860f0806343c01642d981d60374540416b885e0bc4098802d053e03f40b5814f15ad05ae0b5829d885e0bc401680fd0b6105ae016816b02620a7c4a64275805a10bc36788fe82d70a740b58274853b10bc4678129005a10bc65880fd05e21ddc42b4103805a10bc08188fc84eb2354081802c825300b407e812902d6230c46a416b98361a1c3038333005904a6217802d0206036c4a98947123503de0b5822a805b04a401689bb05aa292407b82751a5a0f5447b42899c4e1c7a094c131005a306c342849f1a9a0a2413a83d510a903e638c884281ef03dc0168c1b0d0602dc611827514920f5446640f7805a306c347865302620a2414a82f715aa03dc0168c1b0d1e194c0988289052a0bdc167885e81ef04c4144802d10ba1c54427402d82620a5413a82d9053a0b5408a81310afe10bc66e82f719c23cbc61a83e30b42167c324864b01ee03e42ee8e9b0c1e190c23e812908b200b403e83d514921cfc3a085ee85b316b414e8cb10cf10a762178857051309d416c8581051204c460d868319ce0a741798d9305a70fb44d1429d85a635e4054805c8513306c347865302622b4c1168d670afe369c16982e71af20a747cf86870d2e379c2ad85590b22122c20182f1045e3d54144894d1c290a2600880a910ea240c5e1859b0aa238ac2a5837711da13ec144459b843a2704271429d8262306c34386971bce156c34786530afe369c6b38ad308060a747aa86e31e7e2204386888485a704c414a8c1b0d1e194c75a813118361a1c34b8de70ab6100c2bf859b05a622846d38d671eaa2b3446a870d11a1145e16484eb0a2d166e6768c1a8b27025c6eb458185b209d421781310afe0a546d383d511dd13f605280831c22072a14ec23305390b6627e876d1a5a306c347865302620b647808ad285b335e405482e708060b641648391012e1bec56142d984d6306c34386970d0a))) (q (ReplayFast.packedGroup 6 0x9121a7c1c3164207ec03340d5814603520fec99500d2028c508804303fa2f942a282bd818e2f820fec99500d2028c508849b0086031c5f083a10b4204740fe8b6303e6019a0fecdeb01722b7451c842b191616cc1fd40698fea0f5c0348043047e1d0c50882bd07f215140fe42bd80d2010c11f807703fa0e842d088e906c907f63a180d480d30f5c0344113818e2842034c04300d2151410c80d5879e0af2034c04317ca01a45088211015a06b42a380d5069d02b611f87cc80d32654021823f07f2031c0fe8be10a8e06b43e6404380d220ac24d839317c20ebc02187d7015a0cf41a18bdf17c6044c1098b2103c306ac5e1411390561f5c5f2811306aa14742e68a1117ce3be47388aa5164102b63eb882b07262f844ca80ad0432084c5088b21035a02e40c98a3919222ce2056c9950fae2f940898f7f082a02b40f08a1104222c8419cc1a9178507865f2809306aa279411440ad83fa07fc0d68a1101170cec143404380d220ac1c98be1075e126c11e804300da292a021c069093608f40c681e70b7a265402182010432084c5b18a11164202e41a88add14722f7c0a886af015a0fc4045404380d2126c415839317c216f45f281e1142207fc108804283c30ebc1aa833917bd01a603480a3142202644db406987ae0e6410981e1073a265403483db0c8519165f38737167101a64ca8b21035a064c23380691671190e3a680630fa510d621a824a873b0f6c03b439987ae0e740f083f914221d0c4ca8be504960e641f88435860625c21fccbe5012608a46318286873b2f940f081ff0496284421a85a3132a031c5f0839d0b4204f41fc45a386aa2f7c19e84d786a62f8221ac1ff142207841258be5025226540638be1073210ac4b8439987b629bc32184d70fba019440c4129825201da0f0c1e703c2080410c821314222c841eb8b63031a0e6421a899506a22f7c1e7832081170c6404582bf0b523b8a1a8c07f02ce188431881dd017212fc51c835117ce0dac5f0443596c601fc0c681c917c611742d1802e87f30fe43fb41e187ae2f941cc864503c2104421a82290086373c40a8aa9104510d620881ff142210d44ca80c717c210ac56e41e197ca19141cc81e100861fda322c21118c60e2e1438a1080870ad44ca8b6317ca08f40c681e7164208a42ed838b0c422f9c3188e8700f6020404f8a3900860dac1a742b597ca2d8c25e818d03ce07240e181bd17c608a459c8e3108fe305c51c41e1847a07f40f081ff164228441ed82b4886b363c14342b5831a3e3431386930c4218a42318399056a26541aa8bdf017228e421a8643902a018c3af4435818e2f8421a836b17c614745f3443598e22f0c023826115010ad60c681c9037a2f0c5f18b3908fe190c294851d086a2f845f382b50e7a2f7451c82710919190e405875f053e125a21ac5290a3a2f845f3873d069a28e4038804f17ba09c46be434f97c2075e1a78bde800b18a431888b703ae076451c8005086a12fc0bd8be717a22ce2320c0831471113e59c84bb089d120e20585990afe3adc6e040538906014c0bd46178c8e2ce215ecbe114220d4c1a882bc8c27395c51c461186d6311a2fec0c3017e17f211ac235125e08dc44745fd97c2265403683ae82d705ac5f045f9847e028a2d6c0610b59177674684948a2b08e43f643f98a2a2f9c74087fc8717079c1258211043206345908be50bb614743108be30c5218c475783f886fb0df41c5893c8b7b0eac5f085bd06fe25122dec3ab07262f822ddc7a300ca1de20b5c0c90186032c0b545a18b421ef22d6c0631129168605a8a390b3f02ac3f8459d8f820c743e144e182ce2c8226ec31d1035128e0f78a1089371f8c051848b81322842217c3db0fe90fe66638b3887530ebc5f0439998ae0ea45f042bd97ca0c845ef4275881633420b5ca390e4e28420b1c1630fca137441a416389b626da083c1070946253a089cf09105d041e26e84d71179040e067816b0205033e06782c70206033c0b18275020e001c66988fc820f0f4c081816301fa036c0678107022609d415e41138b42044a15ec72102c5044e0f38a7b17061c5c0898b1d0d92306412781e5138d09d606d80fd079e001c07583d90aee2a4c2b381e707f22afa091c2a91c8d041e06782c7020d044e0f381f504e9041e1cc810302c6033c08380db057a0a0c2cf891d123616644cd809511a2048c6e6861702250e660b180cf020e177415ec10303ce058c06d80fd012a29ec13acce91409041e1ec842f079e001c1638106849b0a6c1418862820f03f407580db0aee1c440838e0910ee126c48f41078b7623c44aa40cf82c6040c13a824d07b20af406d802d019e041c14d886b012a03cc09186110c0e342c2454107819e03f42ce83cf0222025435040cf83ce0b3420985a901b603f40168ab71af20b9c08e80a91a92041c14b829b06c2224c38e80950246184430986750bfa0f3c0888f350ab6033c2708932819f00b406783990915041e06d80fd005a0f3c08883e3012a048c3088607020e018c245c3d7124d0af60168939005a02547b183cf125909d60818163049a0f6424581e7014602545024269887a3eda0b1c1630b5a040c1348095020509a60f385f882c7040c13a82690b5a16f4320826902c6040c15e88fc8c83050c42b45bd84d21e3a2d6c24d04d3040c13486410b5a) (q (ReplayFast.packedGroup 6 0xf346f8415982520cac02d807b1caa2f7c0248c55142200c40508be308b60c541bb8b89008610840f3820702b104a602d807b0076012462a8a11171202ec56e8a39021e36d2050c07b00b60124747821f0c8a012402d80430842168203dcb8902d62c845c4805b0092010c210807b14220284195834317c611742de40a19642010c02d804900f628445058b89084237845ef83f1073a188c28d85410a6e18ec5f18be70176069c51c869516c62b7437c86fb0475016e050804900b6022c24540a180b6028402482130fc102864ca80a117c2044c02d808b009102864ca8b2100b601240458a11092a0fe2045c2190145016e4ca8b890586016c62a804880b726545c482c31712265402480430146079c02d832b02d62c845c4842102522f8c1a4802880b72e24024804302d62654210812903fa2f8a024c0a117ca284426b80a114222f94024805b16423954143405b80860d9402480a114222f942d184210c2e2f8c1bb83af0a3614fc5f381e108fa12ec0fd815508ae016c7c68e1d06aa18843138bdf0be61a4c20d803d0afa137c24b868717d2198c2ae8331062e10da024c0a114222654302899501162f8c02480ad836a2f0a024cbe5035a0284508835517be11e402480ad02eb079c0ba40ad869e0cac5f2808b17c6115c1b2804308421c145f385030d361a4423e851d097602b41d5835f0a0902b63f080ad06c90d3e1b280a114222f940218421069e0eba045c99506ca02845088be50086151c04582bc87fb06745e141ad814228444ca836517ca010c0d6834f057906b60508a1117ca06b414343518a760d421b2cb8902d60d944ca80a114222f945c48043084202ec1aa85a314722f7c1d783a7064a38aa1b2c0a107fe2842059c059016502860508be50086108405182111642083407f832f8cf21902106c0a304222c840ff8b6303ce10844ca839117c2157c2ed86210c6208347378a38841b028c0f382111642176c31386930c4218c4314846303fe2d8c719870517be2f9c1978cc7075e2ce41958c910a062f8a050c0a1006e2e245f280430842028c04f808704460d94227816a81432e244ca80a1008205ee04f808302f5028659080a30446021c04f803f01422a020bdc0bf147102861308bc281030acc5d5400188ba11fc289869b0d3a18a4311817b0002304a001ce6d0006304a03dcb21171200dc26a809308420ddc2d08be3034e020464d80a116c629cc03d869517ce14dc6e183af09ea25ec19583fc810310842d08be3034e0ddc26a809303ce08345b1869517ce14dc70283af14720cac19e808107fb2f7c65980350c420ff46f886310d0a077433484c106b51a562d08be308ba069c34a832b067a39ac5ef869d0c4632ca34ac5a117c614940d383a71bc20d7c5ef8c2f1b1a32ca2d0c54112e9126e05f899488cb14dc6e1434988ba06943138693017e16820fecb2108ba26545c481a5075e14dc5f381fd17be3db4735869d0c46059c05f81e714e63d4c51c412996422e2423385410692079c094434992962f7c23284210a820ebc1958377034a13540498e59006a18841fe8df10c621a1405f866914720d6c24d834917ce39b44598b628cf3185c0f08be28c8300dc6248b6303e2118c25e861717c61904195833d17be10ac0b38be70c4e1a4c28146418c2e2f8c01b8c4916c60ebc29f8be708fa190437b80731472015c60b8b388c8300dc6248b63037a08fc59c80a1182e190230bc54712e9113e0c680371a5e2d8c227848197c611860d88bc2889f12f41a18659075e0e9c37b80570a3614ec1af8a3916722f9c3798ab109010d96210802701ff0e445f04027971200dc5f28e5517be11846978b63158a0d94195834301fe2f8c51c852b0de6009c31a8b390d3e126423d863686cb00dc6978b6317122f941d783a706be0d9451c844f0de62f8c2a586350a1217b431b8616889f146c0e386590a76015c2278be68cb300dc74446558872061a07fcbe517c6115c5c4852b0082020c050820516c612f43298b390e0e2f9c2a58e6b08fa0eac34d835f01fd194e23f84990d263dc22c2ce2d075d157e59083391329140e28e8e68865f146c2a3853f17c62f9c1978e68892b2c844ca81ef16c6395c30241ad932a06b41ffc0c5171106b659081fb132a0cac021842107fe2f8419d8be3035a02e451c870517ce147470e43ff818e26520accb6302b201fc1ff80bb1472126c5f38525097e11f473685030c6a1a7c32c86951cd6125418f85850362157c4604645971228440648be08c2711cc10989828b7b1bd40d386270d2602ec2d0ce6b14722f9c24dc5371c0910b60f084bf1702059a215c7051ce228e459c81951f3618840b343f980fa010c21083f917c600a43108631017228e43828e5717ce39b45b143f98a8a010c21084671ca62d8c05c83ab14720dac648864487e32c840b383a983462f0a1ceca111712010c21080c907510e6605d8a3886cb00ec02a8e2b038e01ca1a8c485038e35c21a7c51b132a010c21080c717c2151c29f8be7069e0d7c1d3434f89762f8c23e899506aa2f7c6318b21035a07ec2ed80ff0c4101f603f807d0c262d8a15ec421075e0af20fec4711b7504a627984c914e5035669687ea80871fd40218b8902d610b456e4069818a2652021c06909360f5c0fe804300d2028c508849b01aa15145f2834f0252) (ReplayFast.packedGroup 6 0x28440fc80bb14722f0c018802d15ba1abc2c38bdc804f05dc5f18be503262e242958b39000206341cc83ab004e15445f081db16022f945c4852b08ae2d8c56284bd0712194a1d5c17703260734000439982ee064c0e98000856b2f945c4852b006200b456283f883270fc40bb8031005a2f940008193038600dc6248b2116c607c415a88a283270eac4ca8be31672063459081930a3a14a45f38be103161c145b1807b1471064e2fc805a82ef2f940c98b8907fa14b45f0852117ce00040bb84ad09520e640e389950856382c51c442b817e2e221fec00102ee12a402d4177806200b45f2800103262e240bb8a1103f2228c1158365838e01a20bbc19317122f9400081770a3614842968be717c20e640e3836513290e662428b89006200b45f28001164207dc45182230c2228e456e85fd02a505de018802d16720e640e38995178601341fe893316022e24018802d031a2b1411d863d0bda0a140bb43fd838e26540c68b01171200c40168be5158a05f4215439997ca2ce45c48325147200c4016818d164207dc45182230e4e02060fb8031005a05f45f380cb17c214ec0404325831a0c9459081c709350c96018802d03ee118c11d863d0c4a39640b38995064a2f7a0c9cb39006200b45f28001031a07140e48b21132a2f0c0c98a1103f63e344518621047e08a431480b91472031c5f0808117ce32345ee86af15b9064e0c9851b07322d8c0ff82488733000459c839917ca07145908463178607244ca818d03e2065a1ccc1c5164207244ca8be5031a28e403d83cd16c501ee0f8807a832700040e48be50bf208340ed4157812a1fda07fc2111c210206242861080f73e6c31085da80b70b043fb400181fe2f9459c8b890102016c5f1807b000200ec0ab8399142202ec0c9439997122f8c0cd887b01022f94295807b0002115c013820517c22d8c1fe84bd0656194a0abc0ff1672020402d8be300f62e245f280010076079c56281f902e2129450840019712066c5f2852b006200b459081f710f608ac000823b065618f437b85ed0c8e28e203dcb89033611fc4ca807b07320b0c0cd887b009a2f94295870908ae11fc0ab8041040a3b4c5b185cd17d212f47b8889d1e6e3f121cccb8917ca079c56281f903af28442528e9480f72f945c4852b086d016e07f8b3901022e245f2805b073226540eb88850a5a14845f0807b17cd075e1cc899517ca2e241ff805b10f608ac0eb8be106861d0a0ebc3fd067e075a1ccc08100622e245f280cb17c200b41ff805b02fa2f9c1b2c0bf1c0a28e20bec52104e502065c48be50a360d942c4808117c615442a5847f08ae066c0be849714721a6c31486310732119439e802716c6278450843998d1a2652040cb8917ca00c401684a707fe016c43d8399132a10d429d8be1085a08ac01d80c3010228e2216cbe117120ff637b80c314710e6602d842c86cb146c5c48be507fa2f8c2a8854b03360d942328027142207e443d82270e7a0e62232cb8903362f94018802d164207dc43d82230e7a28e422dcc6f0c8d0d9628d83fd17c611fc5c4819b086e26541618b8917c6066c5f2845708fe154428d845b06561264580869316c62b141b2445b971202fc2c28a38886f26545f2845717122c840fb802910f6189c11580bf0d2628e424c8e331ed90ff65c48be5006200b41fe842d132a10d429d8be117ca121425a81d6886b2f945c483ff10f6146c018802d0a9e2f9c1a18f7d1472020437b803b045510b61ff851b04e610ae5f3853b0837032c5f043ff83ce07e40fb8a111d2e2c821fec05b17110fe6637868c81ff03fc1f8ca11012e00c20c9ca3900aa168c03940ff81fe064c0ff824683c3224401687d883b724bc016882a832703fc049822d00622f9459c8b63097a091c1088b21086a076c05481931106100c3958ac28327064c39341db96722f7410881e71472076c31a85ed1f2a078424640ff81fe0f360ff80a281ff03fc1d5c211014503fe07f824117ca2d8c59081f10dd903fe0188b39164200b443f88df032a2f8c2a380fe873b237c1bac02d0fe90d9625e8f7086bf1b9439d82970f4d0d4623f8496869f14543fb42338466203a1a4cf0b0fd90ce669686a8866300ec74c431f8b3e1ef218bc31712c602ec4b44317817e03144cf42878c62331a139cc6f1e4d07f625e81f3182d07861388bc2835b14fc3398db31f45065e72c86210c52013456e831917ba09c40bb418b899e05aa015c02b0c560ff4739416b83fe37f20accc911472324c31a86250672176a094c0a5147102861028ca481030154039407b86860d4202dc1971785014e24484cf031634b4288405181022f72024c05703821962021c489099e0dac0958d2d0a3100c6024805b0062184c0288be10722010a028c03100922c840458a110132014402d8043084200c40248545075e0cf45ef861717c60eac1bb808b142201f411684d50fca014c27d853107d61ac2029c4f517ce014c1ba8f6907de0fd405384f280a7395c2168b6280a3016c0218421006201242a283af067a2f7c30b8be30116284403e81e704022d8c215842d17cd00c65c4816b01422f8c02d807b007601242398b890086255c4ac83771caa2f7c22d8c55142200c4094832b02b211940b88be7031a06e4292847d09322ce45e1869b0d3a18a432b8e630bd6014c18f805104e6))))) (q (q (q (ReplayFast.packedGroup 6 0x145c48003006200045f3805117c6014c425809308fa12ec29081f708c600b411d86a50c7a18e420786250d3e1a442ed81670a0612442824053800a00040018b2117ca2e240fb804100922f9c29080510a9622a2028cb8903820c441848995009f02fc0948a38809301045908be5000a2e240fb8003006200b400088a30456012424480431946014c0528057004d010e5c4817d0aa2010c51c8e03093501260028031005a2f945c48be70a4223845f2800517122f9c2908041031a2c840fb8031005a00042a581c1132a1a9c2ed404196422f940028b8903ee0004027887b045601045c4804917ce1484442404197120124020404f96420ea45c4404989122f4451c8e7d093501062a5854f1ef60124013c49b147100165908003000200140208489004e08f412183391945009e5f280030082062c5088001091206f44ca8027194602943024041809e00040df8be317ca2f9c28e81bd132a06340018031005a009c49783cd142207ec70e832b0579009e018802d047e028c02888a2800b000400180051ce22f440c58614800b2c845f28be7000a01040138be30a3a2214120887b01460142013c00100062f9464884af14722654013807b087605ac2c040278482009c43d805183f62842002c031005a010443f400397ca0004001851b000a01445c4852b17c606ec0c94051800a000c28d8b6317ca00040db811717ce12247388bd1132a064c0c38a3917c60144056887b0422160208bc1b70a3614740c98be2800b000c28d8b63006200b45f28001164207c40028b89044614b4295852111462f845f18be7022e07041848995085628e463b82e31f45045e1d4887a800b000c28d8be5000200140df81bd17c6265428e852917ce2f8408b823d0146284405c8a3906d616aa08bcb21000200140de8b6317ca07c4018802d114608a410688de800b2d8c5f28b2103e20004020887b0452001408b8be6800b000c5b18be5000a0002020cb2102f60002002c1f10a3a147c5f18be1009205644ca4003800201040028003036e06e40bbcb89132a0c44184842b147205dc1614003800a06340208be516c600c40168001164207c4231804f1712000c5f381a503aa015c18482db194d069601881c106220c244ca842b1472025c0bb8a10800708ec31e86390c4a18c4001417d838214ec20d8994809f00c411e8cf2800b013c5b18b89158a00c4016817d17c6069411d80050c7106962308b8882fb00040be8193009e2b145c4817d16c600c40168be50002069411381ad044e152c2a7848700922654639842b147106965f28c5d17be0d5402f405183ce07cc2fb8a10809f00045f2804102fa013c4428bc303262f8c0da80511329064e236807a809f090462e804f071505f65f28b6300022c840f8817d1712088c43d81a5034e26544b98be282fb01045b18b2117ca07c4000817d02f622120bec24110f605ee5e181a9035605ea020c031005a0004020817d036e06ec0dc8b89158a2654451842b044e28e40c987070835064e2a5805a82fb01045f28b63006200b40008b2103e2228c1148223037a08fc106892e80832d8c018802d17ca00040be819317122b144518227008206b65e88a390de618c431c823b017e030c4ca844f17c101060be8193006200b456288a3044e2f0c018802d171200040208891036206bc0bdcbe31cf22652020c041171200042a5854f009205ec4ca419781822f820c9c17d006233c4108824482fb2f945b18031005a000459081f1114608a40be81178912045c0c3417d806200b45b18be5164207c4451822304522f0c1258031005a2f9400081171cee2f8c2a481ab065e0834447417780b204e4775415785b61aa2094c1390c3903fe0dd834300763b02052cd2d025501ee24384b280d310e421d8e91030d014601d805706620f7c039404f81fe3a540098654804f06fc2fb8e76800300040c6803117ca2ce40168027009e2e24028807b142207e40528be30a56116c51c890900d102965c48a11031a02ec51c836517ca2e2450881f9006200b4590822b1f1a365c3118be70c76148411d407b967201ec58081cc80f7021c5c48be500f6146c290852d17ce2f84242861114722e2405f8e01132902060f381e480f72e240c6832514722c04590808112122652028c04f171200c40168be5000206345b18ac5097a01445088e3b0a6618c459080c50c72265411d81c70a0101460278ac5171200c40168b3917ca00040c6805117c614ac15a845b132a38c451c4051809e01441118b3917122b140138031005a2f94000818d038e2654184842b02fa0b7451c8be70ce6106a028c04f158a2e24018802d16722f94000818d00a22f8c29582b508b604a44ca4051809e2b145c48b3917ca0004028852d17c2252c5ef807b09fa28e203dcac516c606342158f9b132a18840e384e080a300c4016818d04760c9431e8a390c4a029404189950bb63844590404f804e2ce45f28001047a01445f180a3142201ec28e852917ce2f840d68a39009e2c840e180b91329013e027847f031a38647c6407b847a028c508824302ae22a2028c027000208f459c8be5031a07140e48b21132a2f0c231807b16c6028c50881fb1f1a02e43108a390c52365c5f382b7191a09bc028407b88c607c403d81971471009e59c8be5000206340bb8be308fe064c5c4852b004e) (q (ReplayFast.packedGroup 6 0x79c16680531b660dec06081c1014604cc1a7824903b6026402981e706ee34b416684130b5e385c0eb89ed054e0a8c27f83fb13d2074477385c50e72362477484c513e6114c239825d1399074640f83670bc104ce6d981d0818304cc0e081e70146014c0f38ed5018104ce0f380531a5a070405180990266202c3ff8231050a09244f541338132079c0e080a3026507060298cc300a634b40e081e7059a36cc1bd837703a2074c0eb81db87b220320ebce170155074e33283d9104107461ec87c68383014c66187ed00a619940f382f1059a34b46d9829506f60ddc3de822f1c2e167c17a85ff038106d60da864300ca1d5a0e3cd791149071636283210aa1070e1e98f24826708bc54b40ab815604cc2fd81c181323d220dfc09905b106f603b8993036b03f4030864280a70f640294193876600b43894053879e064c02940ad949e3f1c57740538ff20f6c05682c7032602b400380530aee20ec2b080eb0eca3c945494053815a001c2bf8405036a014c1dd41b5883a1d8a0b1c3291b0e186c33783cb0daa3602067cf6302f902b61ed80ac8183058c0da40ad818202b421080cf101902b60608787018210840de80ad019e20420dec0c10842033c40782c90536228c05181b2836b13d477f40c1818200b43b083cf035a00b41eb83b9102d030601681b5005603046bb83cf105106d601681bd059206d20dec7631aee0f3c41341b5852a028c4db81b3813228120d7c3d70fdd030620580c081eb10240168799155621842b280f51b5906b60888824834b20dc0168936834324d40168834833321b401687c8832f243449280f50506355a0c9c421019d0086223802083170b244db417d90d200b43e1417b90ce00b43e0417785360a143cf41598f32244a0abc29b0ec9032e06280cb142504ae4958632807f00b4178803f0ec1045e01687f6815b15fc08180ad0ea9044e16b88c881ff2e2c4f680c7131103062cc857f1d6e3462058c02d0f7902b62b18dc108161b0a045c02d0ff901f601687f880f700b43fd405785aa1ef201fc02d0ec619743a540318222201a015c02d0ea1009e01687cc800b00b43f74001800a0004018808b19e100160138b89000a2654018802d00562f8c0d9887e8057009c000846700f626545c48b3903320014018802d10fe009e5c48995006200040c68157018a032c5088be1010638cc1d780a3013e2f7c19581e7043e00fc5908a8101c200d2002c99500020014013802b0a8a090c1208be100ae21ec3988e5702562d8c59081ef00bd015e01380010056150c5f180ad132900ae0138005132a000402b80b116c600ac5e88c9102562f9c5f18b21097e091c0f3821900522844310807d0ba902c610080691ca5015e0138005132a00c4000823d037e06dc5f18b210056395c5b1805717ce028c25f8a1100fa02545c0802880af000407f8117194100ae0bd802782ee00164ca80011672001401385390a8a150c5f38be117c603040584027800a146c59c8995006200b45c48199004e2f9c13981e7018a017a013c995000a2e2400085370835001659c899500020014013802b17c6015c5f38113016328e472b8b630162022c50840b1834200c4058800080af26540bd870517c20684442839b110500ae0138005132a2ce400081591cae2d8c02b8be7097e05f4508807d005505f6045800080af000402b8c9882f726540898a3882b328e40138995022700040458580804f001459c8995006200b40008b890332044c5f38f27019618ac3178be10c461a4c0ac8be30a4a09cc013845508e23db47354159971206640ac402783ce028c01380008227055c4ca8b891c0a106a027c1e70e71009e51d804f1415001659c8995006200040c680050226395c11e8b63004e2f9c0518a11016301f404a80b0804f00140898001047a009c7d1867306d60b94694850a822726545c48113083505ae0f38dc28227001459c899503a62e240c6800102262f9c793862b0c46056600083af06762f7c0628a111166028c5b1821f19662c82089c4c306d636fa002c995147200140cb402797c226540518112800b055c11e8001000a009c27a400582ae08f40028001047a117c23981d0800b0004233800508ce117a0abca3908562652095c1b70253084c45f41178986122428882e3025503fe2618c94814f3ccc46f40a5926600b441940a1927e250c1bc894480af0f7463d405381c2037c3a84051871e0df2021c4c90085013e1038049899222e2021c5a9024101064d68a07076a283a013c3e9000a0fbc1fa80a6800b13cc26383e8800715ec4df40018002000c0028c611712009c0dc8995008202841614041800a0004013800318c22e240dc899500820c44027830880830014000802703762f8c5f2800318c2152c5c4852b058200c2013c001000600146308041004e383c7424027800200140018c6117122f945f38521004e22140008003000a31845c4804314723dec2404043800a000c0008043040a284463080bb1711010e6308b89088628e405d81d6804f31845c4854b0a9e3dec07f8026808331845c4804109122f4431b80a1062d01066308b89006200b45f28be70a4223845f28c61171200c4016854b1ef60ffc51c88a3040a02ec50840058006000400280410092014424480431d8e328a021c0430456055c6fa4051809201040c68b2117ca) (ReplayFast.packedGroup 6 0x33406881470292019406182411986046c08288d111ae08dc46985b70b2104160308149051a264c0378e0119f9030e0a381491d8e046c08281af00c2076c4c9807700de3bd41d18a3701862f2a11bc91f062e2192082c149028e046c03081af058608dc4808859020a24120d7c1af11a60a845c141af851a2e0a08dc79506761e12068c1af06c6034417083d304fa09e408d8d7881a301941b180cd068603e417680f9068a0184467828d132639ec06843659a6e040a1b1c1af06bf03341adc3e102990d1e16b890a835f01940d7834701f223ea1a3c065035e033455a834581f20cce0a1878e835f06bc199810300c90cce03280cd064b0534169c3d501c10b0e11b88d0835f3cf4066814d00ca0f5406e88fb01ba0a641614119832225fa032c0cd00ca0f640a487510ff201840a482a113260f5c03b4065819a06bc199814d05a60b8476587f50ff60534170832507a6001c2cc8c210d061a1c3478ce70cc618043a887f700c204641cd80a902820fdc1ee80770fde267403283ac864b0d143b1882f106a20dc1508324868b1fd420087510fee2b7c3fc4333835e0ccc16d8eca86670b4c1f087f50ff610043fb87f90afe0a6471e42d399861ff20d7ccc305a603340a381490fd61ff43a8828d0f7e1ef469186031a3e06ba169c0cd06661fd4169814d06870b747654333819a050c66183330f7a1fac3fa87fd1a461a0c1ee8cc90fdd0cce3fc83330f790b663b0829905b10cee3cb8d730ecd0ce64678857022a30c447f43378fea1fac1e487f686671fd43f5833191621ff2009c2c505be16bc00943258afe0c92197c05302050c962478d6318390c5e468857f066d0b0e00382c31a550be63a880df15010bd607088fa85db08dc47c42e589da08042bc825105710b8e1628cdb130217320c2c00701d629fa0c1c1850306111400a825285b310043b08cb5084d0b4e3fd84010fd61fdc211875084e7040c416401d9136210444587d71ae6226200cc89700a61f6a009c01d0026002c00c82728587123c47c42c18eca1d4c0898762857b1dcc3b48770856f03841ea82b6802f005c3734125822a049215dc2c505be392215bc2b7058a0b7c21080531f11089e790822703c61c7422942b7822a04942108053029a0b144ad41258202049215acd7b11ad09ce7908c7883b70a844d2412595b61e5a080cb2f183503864b2800681bb001c07081010806109c06e86090d7615943ca83e1120d0406003860904e503ce029840310ba235468a890a81a32f0c0ed8ae480cb019406840dd8d0e181c342860f0d0602dc08a80dd01e6362c0808124854f0b6c187427390ba014e02983df04e603e401688d901f200b446e80e11b0909ce1ea80528493390456741e595ae2b3c1378aac825714745c940f999aa014e016805301f2306c139842100a616c207cc0f900a7252402941278a1e1054272857308a5046e02c8c731cee2ae208cc061046e2662029c05305ba328202ec11b0aad014e08e8119024e0b1c2d4805d02561e843db80531836001c3438fa70d2e37642ad8af08257017408c82dd024e0b1c08e85a9057e04ac3c98c1b0d0a127c6a68007082a3e9c6f58fad0f2104ae3ce88470d0a127c3c98d4d000e38dc61e82f880bb1e5c16e811d024e0b1c2d482bf02321e4c60d8685093e353400384151f4e37ac7d687910736049c08e82dd023235e4054879318361a1424f8d4d000e10542d482c7057e3e9c6f58fad068a19a4201824906d20db404b805d06b608b40f284d50a561c741e885d3185a2fda093c119024e1ee43db82d31a7d049e3ca81191a861e4a08cc1270f2a04643c8812b05170b7461c412b82561dfa139c6870c0e0ccc46542498f160e141b18f4c8463288c502858b145102ae1bf80aa844706341af420d83f208320acc2950f3102867ae815880a30144050417d800e05f210fc0310dc108660188f5e84270a2c1f342118b660aea106c44b073d08167b5836e83cb08dc3ba41db84e22ce20ebc7cb005a21ba0e9ce431356285c4d441d19356286c72141c184860c3a0cbca1d14860f1a0c9c9e703f62c120c5c031073904f60a98ac8826700c41ba41318e920bf2095caf3118d04462078ac11b5103d60128aec819f2e7c5228b6a818307ac5b5409b940a2e0c0fc8bd680a7160c098403180a6330c1ec83db0062030401680531a5a062c1648db302b20254051814b137900c601880c106b2046402d40318182014c3328031027a0f641e7800707ae026c42d8115012e11ac1d88940813700c406780c080630f6c060802d00a6103409983cf00621e940be841f194100c60608133079e00c402983d9005a21ac3d386fd025e0b3c690892a80630304016858901360f3c018409b81823c1c02980c1005a026c451858901ea1dac2b2867a81eb0ecc07581930b5e00b417681590256104c1eb84eb0b96156c6ed8a77063a065c3d140cf879e2934003409b80a6330c1ec80c1005a238c06080531b66026c0678115005a03d44e283db038103d669680fd079e03d408840cf9b6600b443583cf019d07061e787a48183014c66181c10182062a0e0c0530b5e07040e88ca10bc20b3c27d834f0fda198432786ad0ff616fc3fb41d18382014c2d7866503a6167c07d81d10fe1074e0298db30f7907461a38dae8383035402941339b66014a060c0531986))) (q (ReplayFast.packedGroup 6 0x34f2079c08d1bd613441fd40b385b60f4c05940f199a216e42b18838819b10841ea814d05b603340e0806481b707cc5a440cd9a6e0f4c06d83d5019902ce00980a3061202cc0cb88f501a30aa43a340cd8842053406680d1052e2b5a06dc0130842028c1ea814d15d102fe00980a301322722032c06501f2004c3f08013017d034616c8764819b1f7c3a68d350fb502de60d86850c1e02dc06d877e816f21146a98d3f1091019669b83d507a6004c05b806501871f9c3f48d350e9d019600980651092350c42640b787a610841ea814d080202dc6d4868519ae2b5c3fc87f71a22055a05bc3d50842053405b8ad704c6099412c8aa1149e2b3c06b86c8817f16d427a80a3037d02de65e83ed022102ce0e98308812f2a8457681fb1391019608a81010efd01761aa8bc6802f159444f4013802e0f841ec80170026019433f82db048216a466180cd059601747118d79057e09f405982011ea229bc1f7820480cb005c1ec801700ca09041f080f280cb004c2d480171eb203341658097029a03cc16e8e1b05c6047c2b781ff0402019204bc3e1002d0196728800d064e3dac18d405d86be005e00982cb012e005c20982db14de19fc17183cf05c9005e00b80f7016e025c00b805d05c23e7c0098f87019a050c67f82cb0b5204741b082bf03c6019441589510afe0a6c5238007024e0f4438e85ad1575019600985a9012e005c17082cb023a0afc0f18361016e01747cf8cff00ca1c7409380070fea0f8c47f40658026025c00b82e1016e01747c380cd02862f5403283d1000e03ac07887f4816f005c02e83330199017604b801700260b2c066814305c2034407c8f9f0b5204741b082bf03c60a6c7628007024e1c741e881bc802f03340a680170ff20f5417a4017812e03340a682db016e0b4c00b80131f0e23e411e8883091e0a641c98bcb17a60d041d74017819a025c0a6801319fe0b6c7c38017016e0b4c05f8a2f05963c84061871d09ca017404983d5000e215c08a89c4818715fc441829d07aa001a05fc0b70026025c066814d19fe0b4c47f40b78fea025c00982db1f0e1fdc009809705b602dc2bf8c1d0d0e1a5c05f823d05c61f342ad848f0b1902fe009867f012d02de0098cff0ff9025e04b80bf016e03340a3884e816f02fc05b88cf01f21faa05bc0b7018503ee3d780fb0ee102fe04b80b7019a02fc0a3885b002603340a384131eae03f442c81471bda0f5c42940fd819a051c3b340bf816e03340a680bf01ef23ec07c87f8817f033405b814d01ee004c165828f022602fc066814d11f232744d080fc822703dc14780cd016e053400982cb022602fe12084eb1f0e2e0c2e681390ab628dc05f8d94822703dc06680b7029a03e400982cb0fee03e464e82dd1c921f3207dc0f90ec103de06680b7029a1e3c068c0f90ea1025e04b80b7002616a416580d10826173c2ad878501f61faa04bc0f7016e004c76a85a901a2104c10f8f7f19b613542ad80970ff203ee0978590812f1edc3ce809681ef02dc07b8583002616a40688413043e3dfc66d84d50ab6025c1478c251a721ad469180db0ff9025e07d8751022a1e5c16b8d231866199c3c880970726375a068c12d0187053406640b7818603dc05b8102818710bc05bc0cd0286004c05b80c301c2105442d8cdb1b4a156c34386971bb2213a061c0cd016e050c3de40b7802603dc06880e1082a3d5c16580e10ada105420181150b523dfc26a8113059e36943418685016e19a46bd80c311a233141cd859282270c2410088ea81a3034407bced5002503463f583310ff101e61c88393071a250a032c589096e01dc2d68bd5163e264200ecb37130a06a457c401380260f640684013803a08f42cd801301a200c400e823d1d8e03dc03281130236241c42e81770f2a036c03c88d48237248c4aa87b910f20a141a38cce82270f6c06840f78062051c18640d1803a08f42cd80d081e70b1407e814d06210346068801311fa019400980f281a30aec00e40658ff6004e08d801307b2004c068814700ca00c400e823d1d8e0f3c003818501d615dc3fc871105821d2a068c01d002600c47794065802600c400e823d02920c42009c11b003a08f407e801319860ce403240c3822a0ad2009c01300ca0f4c07040138236004a02ec0f7044d004e009806502060174032805306490176009806502060b1400e823d060e0b74009806501c20f545688125049a0af2009c0c300ca16bc00e823d058a3d9416f801301a205347118e1b1f3a01740f18c87030a044c0b485e70a1a0f4462983af1b6a387a089c1cd039636f4700822a81a301941ea8cd3000d0196068828b01a2007403282c506b63ab2032c11b035e019440087c51062044c416406580ca1fe20d7c0c301a3034408dc01d047a166a082cc210d0a127c6dc875081a3034400e823d01fb0b1466040d18f7a330c19b87fc80cb1c543f5401d80ca221c00e80fd08420d9406840fd81fa019408240fd81a2019444182b710790076032888700ca21f400e80cd00ca03446618147107a35cc444401d80ca007407e80cd029a041606880f91105007603280cd003a05243ba401d80ca0334068810500ca007441e4105828603e43bd401d881e01940968115198600743448e751111034603287cc81870b1479e4065858a0344061806508420d92061c0d107b2) (q (ReplayFast.packedGroup 6 0x31742d2847302e201141e182c70b52001c024878d0606393a024c0130b4a11cc024413b94ca299c02081eb14b60ed45ae4085810a04ea0c9c629050d004600884e28323004427341618022169a086c011196d042e008845282032b1c7a381f1032503064ae819112bd02be0098a0b00cd005e05783d30182005c01282cd043a0a2206cc1cd004d01e61d78079150d030600b8025059a087413340af802e0094166821d04ce1c7c052c46f0669005e01282cd043a085c01880d90182029407583e1021a042c1ef857703aa29e43a381e1054632846138101005a058400b87d4814b0f4c0608025059a087410b8ed91dba1d1c60a8d2d014a02bc6fd40a5837a3b6c5ed81a10ac602920dec747049e061c06c81bf037a07540738f0d0ef906fe0d181b1164d06f601881e1047208d451687d0835f1b9439d8892833b05440ce8ad681831ccc06041a983521f4414087fe83530a4413f87ce833b054412440c19db203020b0c0310f761f7c3ee8cbb0fad03060608c15004a0b3410e87470b2a3892060c0c1004a00c417482cd043a085c0b08187033a05420cfcb2504c6300a0cec32f069d061e5878b8304c62e8a0b0c01108ce13bc263800f1dc2311401881611f5600c4012815081830094166821d018203c656b80f1154103062ca8edc8147295c06080a282d32cb40f78a2882330c14009801f00cd033e5118b2703de2da2060c26504be033a051ca5f0bbd007600e86dd033a046204bc4a31641009604b80c10146004c033830f054a009204bc0c10146025c009806705fe061c63082a9160209dc0b4819f050602644de419f812e061c58082c700260304051803100ce17bc1ef809900f20ebc4e141878146004c0338025018106160c2818704ae083452a418794b2277a0c2c9a703da07cc12b89e8824710fc091825702ed048e5ba89fb03d62d3a060c0a315662bb2051c097156600c400980a313522f5c0608a911a4a17d44f88c0f087a301c2cb82590b162ef460a8d2d020f000c13940c18026019c1328257181e2ef44e582a901822892051c2c7002600c408383050602019c00181690246028c0c381848247004c03381f303f2048c5a4418793ea28540f6826d13ce0aa44ff4185940a07e45c1418184ae27ea0bbc9a714b905be54e8b7503ea27ea0b6c013014505a626d88d082cb1a24001888282c30efc20b40978026028c55980968257004c033812b0849057e54e8a5304ae1b7a067c9f716e1030e1c9837f0722251204ec03119e900862758066803f2af455081ef1391006e3458c1c801f003c01686ea801f1c3c0b482c7019e030c00f8013001e006c04e815b02ba0734009806708a211340af800f088205842128a9b004213c412a826f04b212a42ba8af6819f030c00f801300ce1c04226815f02b6110414084f71169030e061801f02b605740678a9f0e05033e16d85d88187176416d815b003e05740e6801300ce113422080cf095213c406140cf8e5e114422085750e5a057c0ad856317462dbc0f48b2c8187057c0ad872f11a21364067401f802205a4009806708a211340ad801f001e006c220816105fe06040b6872f018613c446884d9177a2f5c12a8b2881870044226801f05fe003c00d844108a20604182801300ce056c121870302ca027406186ee82db05a4182815d02c207920b4cf210026019c0af815b02c22c845d58a7304aa3e420abcb8316b607b45eb412f802628ec03340978026019c0978305012d04e666580e8825f004c0e9806682570c1439a41278452274c0334125878a0b54615411f878a1932088cf6f1541019e03387e100a6210c3f0802d1146000c45087e1022a00b4451811101c23d644568cc3186222ba08dc283083104463f08111136e1c2a089c5990d8104460298066819b08b406680dc820b067c1a84101911a1f4441f888f072a3c7a07ec2091bf9009e013887e81f309f4151827a81ef03dc5c78b970a3e2e6207bc0f70a52148c5ce40f782562e4206ecbf70a4e14b460240cd8a4a14bc5fe40b385220a543ed4065852a1fe2001c2db00ca0b1c0598df500061f341638013093a3b343f040b3819a037403280f7016616a416382db002604746bc8361057e322c72b8deb087617347d3857881670b1c16d80b281ef037403282c700063d6400380eb05f1037606e82db01ee03340db827c81ef0194163800307c21fe41ea80070aca1aec6ea8bc281bb004c12380cd8cfe019600180650ff5000e03280130842014c169814d0006259c456400380a61084169814d01ba038416d8013019a0b1c2d484150ba2028c6fa88bf0086000a066c05308420b4c0a680dd00ca03341218ad7110e0a5c3ca40cd80a6108406640dd85b60374029842105a63e2206ec01300ca0b1c456805308420b4c0a680e105b6037456b824707a609f45178ae1036e03d45508e2501e3098c57740dd80a6108416980cd829a0a9a061c095136902de6738d830ff1019603280070b6a03740828d3700ca001c2da80dd0ace0f7c6108685093e0edc66b8f4509b902ce2108f8880cb019400987e107a634dc03280b300260f5405b40b3802603e466a80c280cb033407c8d79016603dc032824305b634dc1e9840108420f4413e8da903761a1466b80f109aa38ba07bc01305b605b40b780090872061c13e40b3819a35e405480b3045a) (ReplayFast.packedGroup 6 0x36410f800b045200c423b815b0aaa081c15582a318b20f4413e83fb0e3a06ec085834b01ee014437f40d9813608f41148031041611dc0ad84d5023e061409a8555040e0aac15681bb02fe042c06c809502aa171c62c83d10275055606c847709aa026c105823d023e06142aa815b026a08a4103817f021606ec15682ab006202542e383dd02770fec265834b0a960e94066805a81b3047c23b84d50136082c11e8185058e3afc1e98334802f087c00582a9013608a4105828501b206ec10a80170a962344696800281b30aa404d82a5052a0a140188277058e056406c87ff07aa2184783890e826b135404d823d041611dc0c28133854609f41034125805a09fc4014121901a014c498411f8552026c11e820b041e07e408dc9ff04ae26ca07cc9e703da289204dc23d01da026a07bc551069a152a076c5c5046e03cc1e98f4a81bb0de45f640d99222014c3ff40c9844606ba017c031005d029e15780dc814b172c20a823e802b333400a4075802601d40528609014e350c17b892d07aa1ea2053c01311c502964068d43102101d6696801311c61c54465404d87a603aa01ac24915ad009e018801302a1005e00b802716fa2dd412b8a6a804f009c01a825714da1474534403596f614745bf402796ee14745b94017802e14842958a8b176a095c5e74017979a005c12b8a890a4a2a3a00bcbb30a4a2eea008c04d0269002600b80210012004471383d301490046007801700ea009c01a8009040608041338011182a111475e401184a21c74008402780ea00d400480170042080c10084d50026328401380a70192060c19781a906920bf43258cd70cb61f7413a87de8193004c03a8ca1004e029c197820119be00c40a9834907c202cc5c140a7865e1fb2013c01700ea328401a8021040608040098027014e239c018839d11ca350c54c88e307c2053a053c02d024101d61518008806b080c00b8009001e00d40088013040207ec2a0855504ce035c08d818700620a8c1558251131a009c2558075031231dc0a080f680eb00c40e580a701ce00b40158c270f7900d600b8009027600841018445090e12842ba826701f2305200ac9cf04b2275a004c1330012049410181fb0062004c00a8aa1005f04240a9401593b203144bf400984061d1c0048017024a133400a845d02aa00840f081fb040200bc03a86210c4e1a4c0648e250aa600d45a48b8d174212fc18a8e0c806b005c010845d040207ec26680750c4e1a4c0648577076614dc06c8035171903665c6832d172900be00b80d900120494266801508ba07840fd802f01da2fca017cb65143201fc0178c891cd903660048017002a11740aa802103c20c540b386270d26036423e860b0b1238942a98699097e2d4c12a8b5a81b3005c0fd80d901db14dc08f40d9977e09545ec40c987c2162400b851b001e125c23d80110ad603aa03ac167005e27ba004c017024a005410081a7032a2ccc0c68987001201d200ac125002e080c10080d9031e00540c680c9001201d44b589910346262a03ac021007239f403a8ddc8193032458d825d174900560c7801501da097460540ed831e2ee2064c25504c62eda00ac18f024a005c0f081fb04021334064825513f22eb45a6801500fe059c29b86211d062ed2064cb7b178a28045aa816700fe03243108bc90c6214dc7368bce802b2ebc4fc80c916e50026010801500120ef42bb83e101d9063e10182010c3e005c2a081fb023f063c08f8bb081b307ec06c8133031f063c12a80c913fd063e0648a048267080c100861e81b3036400b82010a822e5459e80170a6a150409281e10406063c6ac8c0116ce13340c98bed0c4232ca06cc0170402135406c8d45171d036659f82030402004c0c780d8824b080c38f412180561ef200bc1e9002d047e12a8bca81ef054407b411b833e2f2a07bc977018a272206ac391072623e2059c02d016500ae099802b07c2035403e802d024a1ff2015c03106ea035401582930235035607b802d01a9046e08f808a81c7038c01140f784fe0b44016813301ee0f4c67787f281ef04cc3c1807c81c300b440b40dd84220482000c001046a2e22066c0f7019a14ac06e405f93fe26cc12f8a2880071fdc02d805f00a6000c46880e105a62a8c3b740e180b6017c00188d1022a100c00980e11a46183474e40e180b6017c070800311a2046c1ea87b281e7079c134406783ce03ca009c01300cd01a60f380688087079c02142458a2e019a120c1e718c908fe0f38a20847b079c4e5412183ce0482008c01100cd08e60f38c82846f079c47a423583ce260a115c1e71f2508a60f38b10844f079c6f442259efe019a110c1e71bd5087e0f38d0c843b087c033421b83ce3b5a10bc1e71dd908560f384f8841f079c723420d83ce22fa105c1e71a4908260f38c9e840f079c635420583ce3062101c21d00cd080610b806683ff083c03341fb8442019a0f8c21b00cd07a6164806683cb082403341e3842a019a0f0c20b00cd076e103806683a7080c03341cd8402019a0e0c1e7048906fe11f8066837b079c27a41a183ce13da0b8c22500cd04ee2748066812b079c166405f8fee23e40098067012a004c018805e808b004c163804508ee3a5450880498026026403340458092004c62e85a508e605c402283c30016134c1638067000e319409d40498026)))) (q (q (ReplayFast.packedGroup 6 0x1774282404180b2223a00ac32f1a7a2022006cb2b16da07bc513400b8062104c76840078026092a000c0130132001c0b68013002a00040058539098606841638a3a801705b4502800b002600540228175001a02fc0218001008201446e682c701e60c042f387290062001c0b680490462013c0838252809f028c2ef825713f901260058013002a01140ba800d00860b1c079872902da06ec02482530235012605f8045060209f2022c04102da001c09740438016083400940418026002c0008243041900060058015002600940208043045a0f6400040418026009400380bf02da01041818a3a8083002c0ad8015002606f40278161004a001c020809d079e316415c4041802606f46908003002a3ddc263800b008a05ac012816d0082012402181b7144e288c00180130a46285450289db143e09c41f480a904fa34f44674049941214945064043802605b4003802514750106009804f001612c401283088017001c05f816d0026002c0b68007032e004a00ac473000e05b40098197002611cc00380bf02da002e1828096800f02fc0b680130992001c0968147028601240058041037a06842398467002a010c1218df904620064120806901f6018403780c112c100561548015199a2742021c07100250106163800705ba0c24163800b07e6001c16e8e570281002e264801308de06842e18042800f004c04c800b000e104c0218012800f002c01884c902da004c0d0846f08e20f3c00380410016004c1e780bf02923934120400b899202fc0b6801300160b1c36c8305034211cc066400b815e002c04540af818602fc0b68013015e14e412185430606179404c8a23142a276450281ab02c902be0b680ae818705b45af80af002606f476a804f02da395c065809919460fa40618a1e81b32c74596858b164d03360688a0a817f02fc00940c386ee0dcc06140cb837a131c578846f1eed025e04b89e681171324045400b80163d6a063c5090a0e043205bc021037e2a9a058c295024902ae0958126813708e4004402382ba008a048c42502e1022e040801280cf066c329403f87b200fa031c03107420e345f0403f87ae00b4018803f0742019c031875b0eae0c741c688ab17da024c19080cc80c700fc1d083d70062018c045829f07420f5c01687ef071a2f2a045c2f1034a06b40458eef0701018e01f83a107ae0bc403181ad01b2022a031c3d7005a15fc14f80ab0fdd00fe1eb802d01ba00fc048802d0fde175c03189b9016202dc0d6830b0152026a05bc02d0afe0a7c055c67d0fe502463ad87570ec20c7406580e8807f037401682f10122052c05b803f01561d2a05bc3d7005a0bc405b881902f602ae3a282d5015502de1bf8ae7005a3bc44dc865f0b3a2b8a048c02d023a02dc41288270eb60a7c04840b781ba0f5c0168031018e03843ab80b70ec5031e1eb82f10062069404580b788263bbc2d4831d016e031a070c11d005a0a7c3fd80918afe00c420987450b5208bc2e7855b0b1e0b3c04882be81bb0f5c0168813103a0ee43ac40cd9b8e049a065c677097219dc33586710cda0c742028c3701720e0a063c31d01b902de018821d0ba208bc2a28b8c813700b43f887f90fde1ff43a88d79065215fc10987ea80f701ec01681b481170384493407b880e16ea038c4731415019e1d082f100ce0d5c038807b0742019c046861d1dea02dc332805705e20fbc1b7853d07ae032c17782b304f501c6063807b00ce02347588ef5016e199402b83d700e2104419183d908220f5c1788ad9005a0e84332808b019a026c40b40cd805a0bc406681d70f921f0c0bd81391b05033601686e91032026e1c685f081170e847158319013501c603d808d00ce3bd41eb80c7074202dc3328057011615341b68071019700b407f80cb1ec21fba045c3a107b201ec046806707ae367c04082f115b219940df822d00ae02cc04540c780f602341d080671b3e020430e82f11dea07340ed80c703be0fbc1ab40c7805a0bc41d0866513ba0f5c0e786a3079e07141a487d314621f5205bc07b00ce02344f14057805a015c3fe408b81160bc4063802d05f602dc324407b87b201ec0338665079e0f6c01680cd0ea10366031838d063a366c4ce40cd805a1fe43fd87fd0fe635943de407b87420332033c3a100f61bc403380cd86e20fd4110821c80cf104c09b80670e8901ee1ec83db005a1fe403d8665005a1ff42418750818f00b40cc81a510761f7411984931031026e5f58997018e285202cc0530fa1008e041805900450146105821f0076036406681150c3203dc04d805101da25ba04dc0f314d5014606681150c322abc06c809b047a082c02840f7841603640668115155e186404d825701ee045c11e805181e60314028411781e62dd207bc0f7022b0f4c00b40f7819a036410f803b155e03b44c740cd81b208f410585c5022a03341108122819b04541fb82c7002e15a42b885c70b8a036410f800b047a08a4018820b08ee056c10382a902660f740bb81bb02fe0f84085871309960d2c07b8117074a033208ac5c70b82171406c823d0416045415583fa822b048c15783fa802f036411e821f0416005c75f8edf046e002c040812280a306044d7401781b2026c11e80310416156c2e2805102462b8400b82c7024a0284090880d10d60f5408a8681125101462e385c10b8a) (q (ReplayFast.packedGroup 6 0x9c1074035800e07c462a85e9047a00341328259004a2a445de8027812a0ab40524003800e07c462a85e9047a00341328259044e10ec21c8025002e003c0f6852b14c22d4c04a82ad1d7235fc0c88002800f0094003801713ce281401385e9007605cc4fa806714460024512806b006a276c0dc8ed31452165c02680c90212272201ac4bd036211fc04881d8804f001c50289d904c209544d989ff01ae039c4e44025802e05b40128001015500960b680130bd200ec033400d802e2dbc60781ed1745001e0038013008a003438f802f0069003600381e9000e004c0188025001a054c1f08555005e009c00b8093001201140b8857508ea00f400e81bf00da01e201ec00900ba2f5a00ec013003a02cc14c806e804b00340038009008a374406b8c7d008d00360038013008a099c01780f0800f01140498017032e046402280170126040404d8093008a005c0cb8101004a14e400685450a36001c06780311bf2013c0f78169097e03645928459008623ea012c045002e024c08080250136013c13381ef005e2a82003c0450126005c0038197020207242a180250381001e00b8093001201140b881c900a20154003803d067e01ca003c017012600240228171000e151c00480930635001e00b8093001201140b881c9000d014600b8093001201140b881c90026092c2a3805100c20d4c51e4061802e024c004804502e2004c0e4824b0a8e02f4573802f150d01460048a41017a2ffa027c017160a2dbc1318b5a808b011401d8ed302e6165c027807f0076011431680930bd2019c009806100a1013e04985e90076019c009807f005e01147698009181e013c548407f8bd2024c01d8067001201143168046809f09940284045812617a401d8067002e011455e80130062043c0a940458bd2024c02881b90076019c0048173009e01145cd8087173d019e10d802a808b146c0dc85e9009e2ccc0b98b9b08fe0634018801300122e7c02281fd0a5228d45ca836b075a01b409e404f8bd205cc0f5800900ce146c022804f0a5614bc5ff8009002600c405d8aed14820dac1d6806d02a5013e28d81eb001200c4603852d17f602ec51f836b075a0d5419e804e80cf02340f5800900fe17a40498051031a05cc0188067180e02ec23f8a41012207747368433181a020418d836b074e0cac24c869b0d2618a431f808e812318d431885ed0c72023e0bc827f0475020600481730bd200c472a855101aa2ffa033c08d03d617a40498051037206340b9808113c218d431885ed0c7208ec13f81790862019a046c1eb001217a40498051037205cc59f8b410a56021e22b808100cf12f40f9835318c639541958bfb167a019c5ca408182e607cc0c681b906aa2e345f78b3b08ae278431a86310d3e18e408282950475018601d80c91da604241aa8bf504ca2a12028c01717062d6c0f5800902e22f5c0b98bd300a218b402e405197ae115c29584bd03722cdc033832b18c62e12026ca51136500ae00b8059173e036c4fa4017802e07a400b81d305521c7c00b801300a2013401885b1002e0a940098023005615dc1e0804d001207940508b8480a3013400b80130552074c0188090809b0a9400b8013004602340154045811e302460385211735005e015822105620abc00b85c707f5005e04a8025058e0aa400b8305048608a4026808100a20f842bb82b10089014638b8110809b0b1c2248017048608a418282b10552011608883bf0089005e0158017047200ac028808703a1005e000802b00a2021c00b83e1055201340304087805601441548087012d005e015801703a200ac1638edf01f9025e104871e80bf090c012402b81a2074c02f82050055017e06881d3013203441548b0100bd008e6508022811f3d9c5cf851d0a562e82011c3d3012e0f8401880eb011e008c1978a7b05260f743ae875b1b0a1d5a04bc08f00460cbc4038023065e00c440483dd1b0a2012047c3e100460cbc3a8832f1e45008e1f08031029e0f4c0758023149d022604f817080d728942958a22809f2fc42958bee808f2b8c1aa8aec80831f7402988988073003c262820d08e61c7408540238e2600b4011402b81021c5c1ea82ea804700ac3a580df02f900460f48010803b00c405980408023022404780970e8e035c01183e501de00e402380090e8e0aa40b882a3002600c4051832f027e324400e8b85011609ac0088b0504c62dba008c04f12fe2ca40088af8809f098c60785331451008e0188013011e025c3a382a3055202240048023182a1114051832f027e022c58e8bd716b6013c0f18c91140a14cc0c6801d06aa12d45e3404f8e8e0024007898d02e2013c640809d0f9a01ac77b4023812e15643a382a30552022406b8009002600c40518cdf038e054c13e80e51922008c0b840a382a203c204bc0970111027607280e2811f02242d7808f0e8e025e1de85768123053c01a408f8546178a044c26708d2002438f8c690b8e0892024c089009205c2046c3d50aed022e058880d050a1ffa038c075101d01be018893100ea0692030c06104b501a6412802d1251016611689ab00d203e402c8a1080d307e45f2822d00a2303c0f58b6b05522ef412c8bd680c3057c0fa81f7140609540b7405980a20aa45148a0504b227fa027c08d01060242024c08f18a1011615282a9014d010e23e8387072e) (ReplayFast.packedGroup 5 0xe8c002402180320872009c0130ff5000600c8000800f1fc40168006802f15dc00b401f80c600761eb80048027004c1ac400f802624aa006c01311bd001e00988da80030f840068013001e0084003857107c203ac1eb807700f60004389801c80030f5c00080eb004600b401f8765038620a426e801e801f00840df800f000e02dc06384a90aa20f64189402f80fa004c471401b852a006a002c00500262362015c01302a500460098010801b004c00640239b660f841ec80228053004c1ce4009852a0022013c0130fd90096009805a8047053400140138026006604c8fb5003100060008eee803f000453e401d800225b200cc0011421005e0008be8802b000451c401180022b2a006c153000500260008bc2800f00042e6400395ba000600380090006004c18280010055000e003800303660024018815102a60f840088003012a0474006832f000e005c04582e71af20d840548015045a01640cb85c9007100460c58003001200c40a8800d065e054c1f0822f0022022c6bc80a91a790046001818b1d6a0fac328400383d200c41ce800900620544006832f02a60f840388065000e000c008822d001200c40a8800d065e054c1f087fb026201d2008ca05132603145c1400d801200c46d981508013001c001801713922af44bb80b9018a28cc564800d003e2a840048aed1eea18d43128f8d00523cac6488aea801b001c4e4800312ee031456481ff000e003400b80951f7203d4025822b0b8a085c2cb83c3015a3c34034400d802e004c7dc80f5003e017c09440078022001c00180171f6a078c0048abd15423c3c5768e65001900467da81f0800f00447da800707c200640f4857680330f5400340119f6a078c003816d006205441f08023000600c40088a7903aa00740208f8b0031008e7da81e8800f05b400b803102a6001c6e881f118aa03d2006c00312ee00242ed8aec800f1c5c6084003804a008c017800301e200340018025000e008c00481e3006e005c0188027033a0f9415683bf00920222013c025000e008c017802701060212013c0071822008e001871f004e2c7453d8033001a00245eb800703c62e0c0018b1d002e2d6c01282a3004600442148bd30c6a069c4be4027801a0024001802716520984548402780061c7c003800d03c6009400b8027160a2c3c1518b2300460bcc0088429164e18c40d886b2804f001c00681e304c229c40d1801714c2000c38f802505462a0c01182f3002210a454686310d6500367da80068007001c00b81f10bd231540ab800703e231542f4823d001a05cc00b8265006a009c00181ed16d1009e0038c550bd207c411e802514e2))) (q (ReplayFast.packedGroup 3 0x4c00a811307a6005a00cc29500320fac35e4019804a00542ad88a70ac6005c00c8012804b00446f3801c802b0074008cdb30022007c00a4019882a0062000c0010049008e01f80248033006401240218062009200ac00b016a0052002c0050049002e005831e803b002c3fe401780161fca007c00b0f790036013800b801a0f3c007800b004a00341ec802f01a6353433a86c71d65002e0068421001e040c1ec80130432156c00584d501a60034019801c801f0034210802d07b2040c2d78021001e005a00fc01f004900360168023001900ce1c6835c8047014c011401980320912018c0190e89008e2108010800b) (q (ReplayFast.packedGroup 1 0x6c00680010052004400e8003000a05141e78022800b0004014801f000e0dfc008801d00ae003c00580b5147a001401081630025000600c802f0002) (ReplayFast.packedGroup 0 0x6800107b200240174001800600ac01483e1005e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22064 : (runProg 6 (evenMask 217) (s22064,get4 s22064 0) p22064).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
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
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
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
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h26 h30 h38 h64 h72 h78 h87 h90 h92 h93 h102 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u105 := (R u108 (R u107 Z2226 107) 108)
  have u111 := (R u108 (R u107 Z2227 107) 108)
  have u99 := (R u108 (R u107 Z2228 107) 108)
  have u123 := (R u108 (R u107 Z2229 107) 108)
  have u75 := (R u108 (R u107 Z2230 107) 108)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s22064 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5133 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1125,(R Z6996 u92 92),Z1125,Z1125⟩,⟨(R u45 Z2332 45),(R (R Z7841 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3399⟩,⟨⟨(R u1 Z206 1),(R (R Z5334 u23 23) u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1415 26),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u26 Z1415 26),(R u26 Z1415 26)⟩,(R u49 Z2588 49),Z3756⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z5581 u23 23) u87 87),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1654,(R Z7414 u30 30),Z1654,Z1654⟩,Z2804,(R (R Z4258 u23 23) u87 87)⟩,⟨⟨Z982,Z6794,Z982,Z982⟩,⟨Z2054,(R Z7650 u92 92),Z2054,Z2054⟩,(R u43 Z3007 43),Z4961⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5175 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1141,Z7027,Z1141,Z1141⟩,Z2435,Z3488⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z5419 u23 23) u87 87),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1433,(R (R (R Z7306 u16 16) u64 64) u128 128),Z1433,Z1433⟩,Z2659,Z3799⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5706,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1778 u102 102),(R (R (R Z7460 u30 30) u64 64) u128 128),(R Z1778 u102 102),(R Z1778 u102 102)⟩,Z2844,(R (R Z4416 u23 23) u87 87)⟩,⟨⟨Z999,(R (R Z6900 u64 64) u128 128),Z999,Z999⟩,⟨Z2083,(R (R Z7686 u64 64) u128 128),Z2083,Z2083⟩,(R u45 Z3119 45),Z5001⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5203,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1242,(R (R Z7169 u64 64) u128 128),Z1242,Z1242⟩,(R u113 Z2510 113),Z3564⟩,⟨⟨(R u8 Z360 8),Z5501,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u93 Z1517 93),(R (R Z7333 u16 16) u92 92),(R u93 Z1517 93),(R u93 Z1517 93)⟩,(R u49 Z2700 49),Z3868⟩,⟨⟨(R (R Z776 u75 75) u111 111),Z5799,(R (R Z776 u75 75) u111 111),(R (R Z776 u75 75) u111 111)⟩,⟨(R u108 Z1880 108),(R (R Z7563 u64 64) u128 128),(R u108 Z1880 108),(R u108 Z1880 108)⟩,Z2878,Z4675⟩,⟨⟨Z1025,(R Z6925 u16 16),Z1025,Z1025⟩,⟨Z2201,(R (R Z7732 u64 64) u128 128),Z2201,Z2201⟩,Z3191,(R Z5064 u78 78)⟩⟩,⟨⟨⟨(R u8 Z158 8),Z5248,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u26 Z1321 26),(R (R Z7226 u64 64) u128 128),(R u26 Z1321 26),(R u26 Z1321 26)⟩,(R u49 Z2528 49),Z3653⟩,⟨⟨(R u26 Z478 26),(R (R Z5547 u23 23) u87 87),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1604,(R Z7379 u16 16),Z1604,Z1604⟩,Z2762,Z4088⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6721 u92 92),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2018,(R Z7603 u30 30),Z2018,Z2018⟩,Z2958,(R Z4918 u78 78)⟩,⟨⟨(R u93 Z1076 93),(R Z6961 u92 92),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R (R Z5088 u23 23) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5152 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1129,(R Z7004 u30 30),Z1129,Z1129⟩,⟨(R u45 Z2336 45),(R (R Z7847 u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3437⟩,⟨⟨(R u65 Z227 65),(R (R Z5339 u23 23) u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1419,Z7283,Z1419,Z1419⟩,(R u113 Z2614 113),Z3761⟩,⟨⟨Z602,(R (R Z5585 u23 23) u87 87),Z602,Z602⟩,⟨(R (R Z1673 u92 92) u128 128),(R Z7424 u92 92),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,Z2819,Z4299⟩,⟨⟨Z986,Z6821,Z986,Z986⟩,⟨(R u38 Z2060 38),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u38 Z2060 38),(R u38 Z2060 38)⟩,Z3052,(R (R Z4970 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5182 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1146,(R (R Z7036 u64 64) u128 128),Z1146,Z1146⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3498⟩,⟨⟨Z300,(R (R Z5427 u23 23) u87 87),Z300,Z300⟩,⟨(R u93 Z1497 93),(R Z7316 u16 16),(R u93 Z1497 93),(R u93 Z1497 93)⟩,Z2672,Z3818⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5776,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u43 Z1789 43),(R (R Z7485 u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2852,Z4476⟩,⟨⟨Z1003,Z6906,Z1003,Z1003⟩,⟨(R (R Z2098 u72 72) u102 102),(R (R (R Z7696 u64 64) u92 92) u128 128),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,(R u109 (R u93 Z3141 93) 109),Z5020⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5219,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1251 u72 72) u87 87),(R (R Z7178 u16 16) u92 92),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,(R u113 Z2515 113),Z3614⟩,⟨⟨(R u8 Z369 8),Z5508,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u93 Z1554 93),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u93 Z1554 93),(R u93 Z1554 93)⟩,(R u113 Z2714 113),Z3877⟩,⟨⟨Z822,Z5854,Z822,Z822⟩,⟨(R u45 (R u38 Z1899 38) 45),(R (R Z7577 u64 64) u128 128),(R u45 (R u38 Z1899 38) 45),(R u45 (R u38 Z1899 38) 45)⟩,(R Z2887 u128 128),Z4732⟩,⟨⟨Z1034,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1034,Z1034⟩,⟨(R u43 Z2223 43),(R Z7754 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3204,(R Z5071 u78 78)⟩⟩,⟨⟨⟨Z165,Z5271,Z165,Z165⟩,⟨(R (R u26 Z1328 26) u30 30),Z7233,(R (R u26 Z1328 26) u30 30),(R (R u26 Z1328 26) u30 30)⟩,(R u113 Z2550 113),Z3672⟩,⟨⟨(R Z507 u78 78),(R (R Z5553 u23 23) u87 87),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1611 93),(R Z7388 u16 16),(R u93 Z1611 93),(R u93 Z1611 93)⟩,Z2773,(R Z4132 u78 78)⟩,⟨⟨Z921,(R Z6739 u30 30),Z921,Z921⟩,⟨Z2026,(R (R Z7626 u64 64) u128 128),Z2026,Z2026⟩,Z2973,Z4925⟩,⟨⟨Z1096,Z6971,Z1096,Z1096⟩,⟨(R u45 Z2309 45),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R (R Z3263 u111 111) u123 123),(R Z5101 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5156 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1133,(R (R (R Z7008 u30 30) u64 64) u128 128),Z1133,Z1133⟩,(R u109 Z2356 109),Z3454⟩,⟨⟨(R u65 Z239 65),Z5378,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1424 26),(R (R Z7289 u64 64) u128 128),(R u26 Z1424 26),(R u26 Z1424 26)⟩,Z2647,Z3765⟩,⟨⟨(R (R Z612 u75 75) u92 92),Z5667,(R (R Z612 u75 75) u92 92),(R (R Z612 u75 75) u92 92)⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z7434 u92 92),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,(R Z2835 u87 87),(R (R Z4384 u23 23) u87 87)⟩,⟨⟨Z991,(R Z6843 u92 92),Z991,Z991⟩,⟨(R u38 (R u8 Z2064 8) 38),Z7674,(R u38 (R u8 Z2064 8) 38),(R u38 (R u8 Z2064 8) 38)⟩,(R (R Z3077 u44 44) u64 64),(R (R Z4975 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5186 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u8 Z1217 8),(R Z7056 u16 16),(R u8 Z1217 8),(R u8 Z1217 8)⟩,(R u49 Z2490 49),Z3517⟩,⟨⟨(R Z348 u72 72),Z5445,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u93 Z1501 93),(R (R Z7322 u16 16) u92 92),(R u93 Z1501 93),(R u93 Z1501 93)⟩,Z2676,Z3831⟩,⟨⟨(R Z747 u16 16),Z5780,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1859 u44 44),Z7507,(R Z1859 u44 44),(R Z1859 u44 44)⟩,(R Z2864 u64 64),Z4512⟩,⟨⟨Z1007,Z6915,Z1007,Z1007⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7722 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u109 (R u93 Z3150 93) 109),Z5052⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5225 u23 23) u87 87),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1293 93),Z7190,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u113 Z2519 113),Z3618⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z5528 u23 23) u87 87),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1578,(R (R (R Z7353 u16 16) u30 30) u92 92),Z1578,Z1578⟩,(R u113 Z2725 113),Z3881⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z5865,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R u38 Z1956 38),Z7586,(R u38 Z1956 38),(R u38 Z1956 38)⟩,(R Z2892 u128 128),(R (R (R Z4907 u23 23) u78 78) u87 87)⟩,⟨⟨(R Z1039 u92 92),(R Z6936 u92 92),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z7761 u92 92),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,(R Z3208 u128 128),(R Z5078 u78 78)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5300,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1365,(R (R Z7237 u64 64) u128 128),Z1365,Z1365⟩,(R u113 Z2554 113),Z3707⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R Z5573 u23 23) u87 87),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1625,Z7399,Z1625,Z1625⟩,Z2782,(R Z4144 u78 78)⟩,⟨⟨Z932,(R Z6764 u16 16),Z932,Z932⟩,⟨(R (R Z2044 u99 99) u111 111),(R Z7633 u92 92),(R (R Z2044 u99 99) u111 111),(R (R Z2044 u99 99) u111 111)⟩,Z2984,Z4934⟩,⟨⟨Z1102,Z6978,Z1102,Z1102⟩,⟨(R u109 Z2316 109),(R (R Z7829 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3327,(R (R (R Z5108 u23 23) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5163 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1137,(R (R Z7021 u64 64) u128 128),Z1137,Z1137⟩,(R u45 (R u43 Z2383 43) 45),Z3460⟩,⟨⟨(R u38 (R u8 Z263 8) 38),Z5410,(R u38 (R u8 Z263 8) 38),(R u38 (R u8 Z263 8) 38)⟩,⟨(R u26 Z1428 26),(R (R Z7297 u16 16) u92 92),(R u26 Z1428 26),(R u26 Z1428 26)⟩,Z2651,Z3774⟩,⟨⟨(R u45 Z627 45),Z5699,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7449 u92 92),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R Z2839 u87 87),(R (R Z4404 u23 23) u87 87)⟩,⟨⟨Z995,Z6864,Z995,Z995⟩,⟨(R u8 Z2068 8),Z7679,(R u8 Z2068 8),(R u8 Z2068 8)⟩,(R u45 Z3108 45),Z4992⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5191 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u8 Z1221 8),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u8 Z1221 8),(R u8 Z1221 8)⟩,(R u113 Z2506 113),Z3545⟩,⟨⟨(R u8 Z354 8),Z5453,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u93 Z1513 93),(R Z7328 u16 16),(R u93 Z1513 93),(R u93 Z1513 93)⟩,Z2680,Z3860⟩,⟨⟨Z758,Z5787,Z758,Z758⟩,⟨(R u108 Z1874 108),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u108 Z1874 108),(R u108 Z1874 108)⟩,Z2870,Z4588⟩,⟨⟨Z1018,(R Z6919 u16 16),Z1018,Z1018⟩,⟨(R Z2177 u44 44),(R (R Z7726 u64 64) u128 128),(R Z2177 u44 44),(R Z2177 u44 44)⟩,(R (R Z3180 u30 30) u64 64),Z5056⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5231 u23 23) u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1311 26),(R Z7217 u92 92),(R u26 Z1311 26),(R u26 Z1311 26)⟩,(R u49 Z2524 49),Z3635⟩,⟨⟨Z459,(R (R Z5542 u23 23) u87 87),Z459,Z459⟩,⟨(R (R Z1598 u23 23) u29 29),(R (R Z7363 u16 16) u30 30),(R (R Z1598 u23 23) u29 29),(R (R Z1598 u23 23) u29 29)⟩,Z2749,(R (R Z3918 u23 23) u87 87)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u38 Z1965 38),(R Z7595 u92 92),(R u38 Z1965 38),(R u38 Z1965 38)⟩,(R (R Z2942 u105 105) u123 123),(R Z4914 u78 78)⟩,⟨⟨(R (R Z1064 u23 23) u29 29),(R (R Z6945 u64 64) u128 128),(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R (R (R Z7767 u64 64) u92 92) u128 128),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,(R Z3232 u64 64),(R Z5084 u78 78)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5312,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R (R Z1409 u75 75) u92 92) u123 123),(R Z7255 u92 92),(R (R (R Z1409 u75 75) u92 92) u123 123),(R (R (R Z1409 u75 75) u92 92) u123 123)⟩,(R u113 Z2558 113),Z3713⟩,⟨⟨(R u43 Z530 43),(R (R Z5577 u23 23) u87 87),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z7410 u64 64) u128 128),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R Z2786 u102 102),(R Z4188 u78 78)⟩,⟨⟨(R Z958 u23 23),Z6779,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u38 Z2050 38),(R (R Z7642 u64 64) u128 128),(R u38 Z2050 38),(R u38 Z2050 38)⟩,(R Z2996 u90 90),Z4942⟩,⟨⟨Z1111,Z6987,Z1111,Z1111⟩,⟨(R u109 Z2327 109),Z7834,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3359,(R (R (R Z5112 u23 23) u78 78) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5135 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1126,(R Z6997 u92 92),Z1126,Z1126⟩,⟨(R u45 Z2333 45),(R (R Z7842 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3432⟩,⟨⟨(R u65 Z221 65),(R (R Z5335 u23 23) u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1416 26),(R (R Z7271 u64 64) u128 128),(R u26 Z1416 26),(R u26 Z1416 26)⟩,(R u49 Z2591 49),Z3758⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z5582 u23 23) u87 87),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1659,Z7419,Z1659,Z1659⟩,(R Z2809 u23 23),Z4266⟩,⟨⟨(R Z983 u87 87),Z6801,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u8 Z2056 8),(R (R (R Z7651 u64 64) u92 92) u128 128),(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R u43 Z3009 43),Z4965⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5179 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1143,(R (R Z7030 u64 64) u128 128),Z1143,Z1143⟩,(R (R Z2456 u44 44) u64 64),Z3489⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R (R Z5421 u23 23) u87 87),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R u93 Z1493 93),(R Z7307 u16 16),(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2664,Z3800⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z5707,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R Z1779 u102 102),(R (R Z7467 u64 64) u128 128),(R Z1779 u102 102),(R Z1779 u102 102)⟩,Z2846,(R (R Z4417 u23 23) u87 87)⟩,⟨⟨Z1000,(R Z6901 u16 16),Z1000,Z1000⟩,⟨Z2092,(R (R Z7687 u64 64) u128 128),Z2092,Z2092⟩,(R u109 Z3134 109),Z5012⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5208 u23 23) u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1245,(R Z7174 u16 16),Z1245,Z1245⟩,(R u113 Z2511 113),Z3572⟩,⟨⟨(R u8 Z363 8),Z5502,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u93 Z1518 93),(R Z7338 u16 16),(R u93 Z1518 93),(R u93 Z1518 93)⟩,(R u113 Z2708 113),Z3874⟩,⟨⟨Z809,Z5807,Z809,Z809⟩,⟨Z1882,Z7567,Z1882,Z1882⟩,Z2879,Z4677⟩,⟨⟨Z1027,(R Z6926 u16 16),Z1027,Z1027⟩,⟨(R Z2206 u105 105),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R Z2206 u105 105),(R Z2206 u105 105)⟩,Z3201,(R Z5067 u78 78)⟩⟩,⟨⟨⟨(R u8 Z159 8),Z5255,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u26 Z1322 26),Z7227,(R u26 Z1322 26),(R u26 Z1322 26)⟩,(R u49 Z2529 49),Z3654⟩,⟨⟨Z489,(R (R Z5548 u23 23) u87 87),Z489,Z489⟩,⟨Z1605,(R (R (R Z7382 u16 16) u64 64) u128 128),Z1605,Z1605⟩,Z2764,Z4116⟩,⟨⟨Z883,(R Z6722 u30 30),Z883,Z883⟩,⟨Z2020,(R (R (R Z7604 u30 30) u64 64) u128 128),Z2020,Z2020⟩,(R u26 Z2959 26),(R Z4919 u78 78)⟩,⟨⟨(R u93 Z1077 93),(R Z6962 u30 30),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z2300 45),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R (R (R Z3260 u111 111) u123 123) u128 128),(R Z5097 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5153 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1130,(R Z7005 u30 30),Z1130,Z1130⟩,⟨(R u45 (R u38 Z2337 38) 45),(R (R Z7848 u64 64) u128 128),(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,Z3439⟩,⟨⟨(R u65 Z231 65),Z5358,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1420,Z7284,Z1420,Z1420⟩,Z2628,Z3762⟩,⟨⟨(R u108 Z604 108),(R (R Z5586 u23 23) u87 87),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R (R Z1674 u92 92) u128 128),Z7429,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,Z2821,(R (R Z4374 u23 23) u87 87)⟩,⟨⟨(R Z988 u87 87),Z6824,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u38 Z2061 38),Z7661,(R u38 Z2061 38),(R u38 Z2061 38)⟩,Z3067,(R (R Z4972 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5183 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1147,(R Z7053 u16 16),Z1147,Z1147⟩,Z2476,Z3500⟩,⟨⟨(R u8 Z309 8),(R (R Z5428 u23 23) u87 87),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u93 Z1498 93),(R Z7318 u16 16),(R u93 Z1498 93),(R u93 Z1498 93)⟩,Z2673,Z3825⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z5777,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1837,(R (R Z7487 u64 64) u128 128),Z1837,Z1837⟩,Z2853,Z4480⟩,⟨⟨Z1004,(R Z6907 u92 92),Z1004,Z1004⟩,⟨(R (R Z2099 u72 72) u102 102),(R (R (R Z7704 u30 30) u64 64) u128 128),(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,(R u109 Z3143 109),Z5045⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5220,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R Z7179 u16 16) u30 30),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,(R u113 Z2516 113),Z3615⟩,⟨⟨(R u8 Z372 8),(R (R Z5522 u23 23) u87 87),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1560,(R (R Z7344 u16 16) u30 30),Z1560,Z1560⟩,(R u113 Z2718 113),Z3878⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z5855,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨(R u109 Z1930 109),(R Z7578 u92 92),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z2888 u128 128),(R Z4904 u78 78)⟩,⟨⟨(R Z1036 u92 92),Z6933,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u43 Z2224 43),(R (R (R Z7758 u64 64) u92 92) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3205 u128 128),(R Z5072 u78 78)⟩⟩,⟨⟨⟨Z175,Z5274,Z175,Z175⟩,⟨Z1360,Z7234,Z1360,Z1360⟩,(R u113 Z2551 113),Z3675⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R Z5556 u23 23) u87 87),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u93 Z1614 93),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u93 Z1614 93),(R u93 Z1614 93)⟩,Z2775,(R (R (R Z4134 u23 23) u78 78) u87 87)⟩,⟨⟨Z922,(R Z6748 u16 16),Z922,Z922⟩,⟨Z2032,(R (R Z7629 u64 64) u128 128),Z2032,Z2032⟩,Z2975,Z4927⟩,⟨⟨Z1098,(R Z6972 u92 92),Z1098,Z1098⟩,⟨(R u45 Z2310 45),(R (R Z7807 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3317,(R (R (R Z5103 u23 23) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5158 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1134,Z7010,Z1134,Z1134⟩,(R u109 Z2358 109),Z3455⟩,⟨⟨Z247,Z5379,Z247,Z247⟩,⟨(R u26 Z1425 26),(R (R Z7292 u64 64) u128 128),(R u26 Z1425 26),(R u26 Z1425 26)⟩,Z2648,Z3767⟩,⟨⟨Z618,Z5669,Z618,Z618⟩,⟨Z1678,Z7440,Z1678,Z1678⟩,(R Z2836 u87 87),(R (R Z4388 u23 23) u87 87)⟩,⟨⟨Z992,(R (R (R Z6847 u64 64) u92 92) u128 128),Z992,Z992⟩,⟨(R u38 (R u8 Z2065 8) 38),Z7675,(R u38 (R u8 Z2065 8) 38),(R u38 (R u8 Z2065 8) 38)⟩,(R (R Z3078 u44 44) u64 64),(R (R Z4976 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5187 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u8 Z1218 8),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u8 Z1218 8),(R u8 Z1218 8)⟩,(R u49 Z2491 49),Z3519⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z5449,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u93 Z1503 93),(R (R Z7323 u16 16) u30 30),(R u93 Z1503 93),(R u93 Z1503 93)⟩,Z2677,Z3854⟩,⟨⟨(R Z748 u16 16),Z5783,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1861 u44 44),(R (R Z7511 u64 64) u128 128),(R Z1861 u44 44),(R Z1861 u44 44)⟩,(R Z2865 u64 64),Z4556⟩,⟨⟨Z1008,(R (R Z6916 u64 64) u128 128),Z1008,Z1008⟩,⟨Z2155,Z7723,Z2155,Z2155⟩,(R u109 (R u93 Z3151 93) 109),Z5053⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5226 u23 23) u87 87),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1304 u90 90),(R (R Z7201 u64 64) u128 128),(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u113 Z2521 113),Z3619⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R Z5529 u23 23) u87 87),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1579,(R (R Z7357 u16 16) u92 92),Z1579,Z1579⟩,(R u113 Z2726 113),Z3882⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z5868,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R u38 Z1959 38),(R (R Z7587 u64 64) u128 128),(R u38 Z1959 38),(R u38 Z1959 38)⟩,Z2893,(R Z4909 u78 78)⟩,⟨⟨(R Z1040 u92 92),(R Z6937 u30 30),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R (R (R Z7762 u64 64) u92 92) u128 128),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3209,(R Z5079 u78 78)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5301,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1369,(R (R Z7247 u64 64) u128 128),Z1369,Z1369⟩,(R u113 Z2555 113),Z3708⟩,⟨⟨(R u43 Z519 43),(R (R Z5574 u23 23) u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1630,(R Z7401 u92 92),Z1630,Z1630⟩,(R Z2783 u102 102),(R Z4152 u78 78)⟩,⟨⟨(R Z933 u90 90),(R Z6766 u16 16),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R (R Z2047 u99 99) u111 111),Z7638,(R (R Z2047 u99 99) u111 111),(R (R Z2047 u99 99) u111 111)⟩,Z2989,Z4935⟩,⟨⟨Z1105,Z6980,Z1105,Z1105⟩,⟨(R u109 Z2317 109),(R (R Z7831 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3328,(R (R (R Z5109 u23 23) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5164 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1138,Z7023,Z1138,Z1138⟩,(R u45 (R u43 Z2393 43) 45),Z3464⟩,⟨⟨(R u38 Z267 38),Z5411,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u26 Z1429 26),(R (R Z7298 u16 16) u30 30),(R u26 Z1429 26),(R u26 Z1429 26)⟩,Z2652,Z3793⟩,⟨⟨(R u109 Z657 109),Z5700,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7451 u92 92),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2840,(R (R Z4408 u23 23) u87 87)⟩,⟨⟨Z996,(R (R Z6868 u64 64) u128 128),Z996,Z996⟩,⟨(R u8 Z2069 8),(R (R Z7681 u64 64) u128 128),(R u8 Z2069 8),(R u8 Z2069 8)⟩,(R u45 Z3111 45),Z4997⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5192 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1223 u23 23),Z7152,(R Z1223 u23 23),(R Z1223 u23 23)⟩,(R u113 Z2507 113),Z3546⟩,⟨⟨(R u8 Z356 8),Z5476,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u93 Z1514 93),(R Z7330 u16 16),(R u93 Z1514 93),(R u93 Z1514 93)⟩,(R u49 Z2682 49),Z3861⟩,⟨⟨(R (R Z772 u75 75) u111 111),Z5788,(R (R Z772 u75 75) u111 111),(R (R Z772 u75 75) u111 111)⟩,⟨Z1875,(R (R Z7551 u64 64) u128 128),Z1875,Z1875⟩,Z2872,Z4616⟩,⟨⟨Z1019,(R Z6920 u16 16),Z1019,Z1019⟩,⟨(R Z2178 u44 44),Z7727,(R Z2178 u44 44),(R Z2178 u44 44)⟩,(R (R Z3181 u30 30) u64 64),(R Z5057 u78 78)⟩⟩,⟨⟨⟨Z141,(R (R Z5232 u23 23) u87 87),Z141,Z141⟩,⟨(R u26 Z1315 26),(R Z7218 u30 30),(R u26 Z1315 26),(R u26 Z1315 26)⟩,(R u49 Z2525 49),Z3639⟩,⟨⟨(R u26 Z471 26),(R (R Z5544 u23 23) u87 87),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u93 Z1599 93),(R (R Z7368 u16 16) u30 30),(R u93 Z1599 93),(R u93 Z1599 93)⟩,(R u38 Z2750 38),(R (R Z4068 u23 23) u87 87)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6715 u16 16),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u38 Z1967 38),(R (R (R Z7596 u64 64) u92 92) u128 128),(R u38 Z1967 38),(R u38 Z1967 38)⟩,Z2946,(R Z4915 u78 78)⟩,⟨⟨(R Z1065 u23 23),(R (R Z6958 u64 64) u128 128),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R (R (R Z7768 u64 64) u92 92) u128 128),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,(R Z3234 u64 64),(R Z5085 u78 78)⟩⟩,⟨⟨⟨Z194,(R (R Z5313 u23 23) u87 87),Z194,Z194⟩,⟨(R (R (R Z1410 u75 75) u92 92) u123 123),(R (R (R Z7256 u64 64) u92 92) u128 128),(R (R (R Z1410 u75 75) u92 92) u123 123),(R (R (R Z1410 u75 75) u92 92) u123 123)⟩,Z2575,Z3715⟩,⟨⟨(R u43 Z531 43),(R (R Z5578 u23 23) u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1650 u16 16) u64 64),Z7411,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,Z2787,(R (R Z4200 u23 23) u87 87)⟩,⟨⟨(R Z959 u23 23),Z6781,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u38 Z2051 38),(R Z7647 u92 92),(R u38 Z2051 38),(R u38 Z2051 38)⟩,(R Z2997 u90 90),Z4947⟩,⟨⟨Z1114,Z6988,Z1114,Z1114⟩,⟨(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R Z7836 u64 64) u128 128),(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R u109 (R Z2328 u105 105) 109) u111 111)⟩,Z3392,(R (R (R Z5113 u23 23) u78 78) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5148 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1127,(R (R (R Z7000 u64 64) u92 92) u128 128),Z1127,Z1127⟩,⟨(R u45 (R u38 Z2334 38) 45),Z7843,(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,Z3433⟩,⟨⟨(R u65 Z225 65),(R (R Z5336 u23 23) u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1417 26),(R (R Z7277 u64 64) u128 128),(R u26 Z1417 26),(R u26 Z1417 26)⟩,(R u113 Z2602 113),Z3759⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z5583 u23 23) u87 87),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1665,(R (R Z7422 u64 64) u128 128),Z1665,Z1665⟩,(R Z2810 u23 23),Z4280⟩,⟨⟨(R Z984 u87 87),(R (R Z6805 u64 64) u128 128),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z2057,(R Z7653 u30 30),Z2057,Z2057⟩,(R u43 Z3011 43),(R (R Z4967 u23 23) u87 87)⟩⟩,⟨⟨⟨Z35,(R Z5180 u78 78),Z35,Z35⟩,⟨Z1144,(R (R Z7033 u64 64) u128 128),Z1144,Z1144⟩,(R (R Z2457 u16 16) u44 44),Z3491⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z5425 u23 23) u87 87),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u93 Z1494 93),(R Z7309 u16 16),(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2670,Z3811⟩,⟨⟨(R Z693 u16 16),Z5755,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1780 u102 102),(R (R Z7478 u64 64) u128 128),(R Z1780 u102 102),(R Z1780 u102 102)⟩,Z2847,(R (R Z4419 u23 23) u87 87)⟩,⟨⟨Z1001,Z6904,Z1001,Z1001⟩,⟨(R Z2096 u102 102),(R Z7692 u92 92),(R Z2096 u102 102),(R Z2096 u102 102)⟩,(R u109 Z3137 109),Z5015⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5210,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1248 u72 72) u87 87),(R Z7175 u16 16),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,(R u113 Z2512 113),Z3609⟩,⟨⟨(R u8 Z365 8),Z5505,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u93 Z1547 93),(R Z7339 u16 16),(R u93 Z1547 93),(R u93 Z1547 93)⟩,(R u113 Z2712 113),Z3875⟩,⟨⟨Z810,Z5843,Z810,Z810⟩,⟨Z1890,(R Z7568 u92 92),Z1890,Z1890⟩,Z2882,Z4679⟩,⟨⟨Z1028,(R Z6927 u16 16),Z1028,Z1028⟩,⟨(R u43 Z2221 43),(R Z7749 u92 92),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3202,(R Z5068 u78 78)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z5256,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u26 Z1323 26),(R Z7228 u92 92),(R u26 Z1323 26),(R u26 Z1323 26)⟩,(R u49 Z2532 49),Z3656⟩,⟨⟨Z500,(R (R Z5549 u23 23) u87 87),Z500,Z500⟩,⟨Z1608,(R Z7384 u16 16),Z1608,Z1608⟩,Z2769,Z4120⟩,⟨⟨(R u26 Z894 26),(R (R Z6730 u64 64) u128 128),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z2021,(R (R Z7617 u64 64) u128 128),Z2021,Z2021⟩,(R u26 Z2962 26),(R Z4920 u78 78)⟩,⟨⟨(R Z1091 u87 87),Z6967,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u45 Z2301 45),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R (R Z3261 u111 111) u128 128),(R Z5098 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5154 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1131,(R Z7006 u30 30),Z1131,Z1131⟩,⟨(R u45 (R u38 Z2338 38) 45),(R (R Z7850 u64 64) u128 128),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,Z3451⟩,⟨⟨(R u65 Z232 65),Z5373,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1421,(R (R Z7286 u64 64) u128 128),Z1421,Z1421⟩,Z2645,Z3763⟩,⟨⟨(R u108 Z606 108),Z5663,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1675 u128 128),Z7430,(R Z1675 u128 128),(R Z1675 u128 128)⟩,Z2830,(R (R Z4376 u23 23) u87 87)⟩,⟨⟨Z989,(R (R Z6828 u64 64) u128 128),Z989,Z989⟩,⟨(R u38 (R u8 Z2062 8) 38),(R (R Z7672 u64 64) u128 128),(R u38 (R u8 Z2062 8) 38),(R u38 (R u8 Z2062 8) 38)⟩,(R (R Z3073 u44 44) u64 64),(R (R Z4973 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5184 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1201,(R Z7054 u16 16),Z1201,Z1201⟩,(R u108 Z2479 108),Z3501⟩,⟨⟨Z344,(R (R Z5429 u23 23) u87 87),Z344,Z344⟩,⟨(R u93 Z1499 93),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2674,Z3829⟩,⟨⟨Z724,Z5778,Z724,Z724⟩,⟨Z1849,(R (R Z7488 u64 64) u128 128),Z1849,Z1849⟩,Z2856,Z4502⟩,⟨⟨Z1005,(R Z6908 u30 30),Z1005,Z1005⟩,⟨(R Z2100 u72 72),Z7713,(R Z2100 u72 72),(R Z2100 u72 72)⟩,(R u109 Z3145 109),Z5046⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5221,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1254,(R Z7184 u16 16),Z1254,Z1254⟩,(R u113 Z2517 113),Z3616⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z5526 u23 23) u87 87),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R (R Z1571 u78 78) u90 90),(R Z7349 u16 16),(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,(R u113 Z2719 113),Z3879⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z5856,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨(R Z1939 u102 102),Z7583,(R Z1939 u102 102),(R Z1939 u102 102)⟩,Z2889,(R Z4905 u78 78)⟩,⟨⟨(R Z1037 u92 92),Z6934,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R (R u43 Z2225 43) u44 44),(R Z7759 u92 92),(R (R u43 Z2225 43) u44 44),(R (R u43 Z2225 43) u44 44)⟩,(R Z3206 u128 128),(R (R (R Z5074 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨Z187,Z5275,Z187,Z187⟩,⟨Z1361,Z7235,Z1361,Z1361⟩,(R u113 Z2552 113),Z3680⟩,⟨⟨(R Z509 u90 90),(R (R Z5570 u23 23) u87 87),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1617,(R (R (R Z7394 u16 16) u64 64) u128 128),Z1617,Z1617⟩,Z2778,(R (R (R Z4136 u23 23) u78 78) u87 87)⟩,⟨⟨(R Z930 u90 90),(R Z6755 u30 30),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z2038,(R (R Z7631 u64 64) u128 128),Z2038,Z2038⟩,Z2978,Z4932⟩,⟨⟨Z1099,Z6974,Z1099,Z1099⟩,⟨(R u45 Z2311 45),(R (R Z7822 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3322,(R (R (R Z5105 u23 23) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5161 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1135,(R (R Z7015 u64 64) u128 128),Z1135,Z1135⟩,(R u109 Z2361 109),Z3456⟩,⟨⟨(R u8 Z261 8),Z5385,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u26 Z1426 26),(R Z7294 u16 16),(R u26 Z1426 26),(R u26 Z1426 26)⟩,Z2649,Z3769⟩,⟨⟨(R u45 Z622 45),Z5670,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7443 u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R Z2837 u87 87),(R (R Z4396 u23 23) u87 87)⟩,⟨⟨Z993,(R (R (R Z6855 u30 30) u64 64) u128 128),Z993,Z993⟩,⟨Z2066,(R (R Z7677 u64 64) u128 128),Z2066,Z2066⟩,(R u108 Z3092 108),(R (R Z4977 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5188 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1219,(R (R Z7117 u64 64) u128 128),Z1219,Z1219⟩,(R u49 Z2495 49),Z3521⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z5451,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u93 Z1506 93),(R Z7325 u16 16),(R u93 Z1506 93),(R u93 Z1506 93)⟩,Z2678,Z3858⟩,⟨⟨(R Z749 u16 16),Z5784,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1862 u44 44),(R Z7526 u92 92),(R Z1862 u44 44),(R Z1862 u44 44)⟩,Z2867,Z4568⟩,⟨⟨Z1009,(R Z6917 u16 16),Z1009,Z1009⟩,⟨Z2175,Z7724,Z2175,Z2175⟩,Z3158,Z5054⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5229 u23 23) u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u26 Z1309 26),Z7215,(R u26 Z1309 26),(R u26 Z1309 26)⟩,Z2522,Z3620⟩,⟨⟨(R u1 Z414 1),(R (R Z5530 u23 23) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1582,(R (R Z7358 u16 16) u92 92),Z1582,Z1582⟩,Z2734,Z3884⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5872,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u38 Z1962 38),(R Z7592 u92 92),(R u38 Z1962 38),(R u38 Z1962 38)⟩,(R u113 Z2928 113),(R Z4911 u78 78)⟩,⟨⟨(R Z1041 u92 92),Z6942,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z7763 u92 92),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,(R Z3210 u128 128),(R Z5082 u78 78)⟩⟩,⟨⟨⟨Z191,Z5306,Z191,Z191⟩,⟨Z1383,(R (R Z7248 u30 30) u92 92),Z1383,Z1383⟩,(R u113 Z2556 113),Z3710⟩,⟨⟨(R u43 Z522 43),(R (R Z5575 u23 23) u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1646 u16 16) u30 30),Z7406,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,(R Z2784 u102 102),(R Z4166 u78 78)⟩,⟨⟨(R Z934 u90 90),(R Z6775 u16 16),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R (R Z2048 u99 99) u111 111),Z7639,(R (R Z2048 u99 99) u111 111),(R (R Z2048 u99 99) u111 111)⟩,(R Z2994 u90 90),(R (R Z4938 u23 23) u87 87)⟩,⟨⟨Z1107,(R (R Z6981 u64 64) u128 128),Z1107,Z1107⟩,⟨(R u109 Z2325 109),(R (R Z7832 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3339,(R (R (R Z5110 u23 23) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5172 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1139,Z7024,Z1139,Z1139⟩,(R u45 (R u43 Z2394 43) 45),Z3465⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z5413,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1431,(R Z7302 u16 16),Z1431,Z1431⟩,Z2653,Z3794⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5701,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u38 Z1742 38),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u38 Z1742 38),(R u38 Z1742 38)⟩,Z2841,(R (R Z4412 u23 23) u87 87)⟩,⟨⟨Z997,(R (R Z6873 u64 64) u128 128),Z997,Z997⟩,⟨Z2080,Z7682,Z2080,Z2080⟩,(R u45 Z3113 45),Z4999⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5194 u23 23) u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1238,(R (R Z7162 u64 64) u128 128),Z1238,Z1238⟩,(R u113 Z2508 113),Z3547⟩,⟨⟨(R u8 Z357 8),Z5499,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u93 Z1515 93),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u93 Z1515 93),(R u93 Z1515 93)⟩,(R u49 Z2688 49),Z3863⟩,⟨⟨(R (R Z773 u75 75) u111 111),Z5797,(R (R Z773 u75 75) u111 111),(R (R Z773 u75 75) u111 111)⟩,⟨Z1876,(R (R Z7556 u64 64) u128 128),Z1876,Z1876⟩,Z2873,Z4620⟩,⟨⟨Z1021,(R (R Z6922 u16 16) u92 92),Z1021,Z1021⟩,⟨(R u108 Z2197 108),(R (R Z7729 u64 64) u128 128),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R (R Z3182 u30 30) u64 64),(R (R (R Z5059 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u8 Z146 8),(R (R Z5233 u23 23) u87 87),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u26 Z1316 26),Z7223,(R u26 Z1316 26),(R u26 Z1316 26)⟩,(R u49 Z2526 49),Z3641⟩,⟨⟨Z472,(R (R Z5545 u23 23) u87 87),Z472,Z472⟩,⟨(R u93 Z1601 93),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u93 Z1601 93),(R u93 Z1601 93)⟩,(R u38 Z2754 38),Z4076⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6716,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u38 Z1969 38),(R Z7598 u30 30),(R u38 Z1969 38),(R u38 Z1969 38)⟩,Z2947,(R Z4916 u78 78)⟩,⟨⟨(R Z1067 u29 29),Z6959,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,(R Z3235 u64 64),(R Z5086 u78 78)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5328 u23 23) u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R Z1411 u75 75) u92 92) u123 123),(R Z7258 u30 30),(R (R (R Z1411 u75 75) u92 92) u123 123),(R (R (R Z1411 u75 75) u92 92) u123 123)⟩,(R u49 Z2576 49),Z3716⟩,⟨⟨Z565,(R (R Z5579 u23 23) u87 87),Z565,Z565⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z7412,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,Z2795,Z4220⟩,⟨⟨Z960,Z6788,Z960,Z960⟩,⟨(R u38 Z2052 38),(R Z7648 u92 92),(R u38 Z2052 38),(R u38 Z2052 38)⟩,(R Z2998 u90 90),Z4949⟩,⟨⟨Z1122,Z6990,Z1122,Z1122⟩,⟨(R u45 Z2330 45),Z7837,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3395,(R (R (R Z5114 u23 23) u78 78) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5151 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1128,(R Z7002 u30 30),Z1128,Z1128⟩,⟨(R u45 Z2335 45),(R (R Z7845 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3434⟩,⟨⟨(R u65 Z226 65),(R (R Z5338 u23 23) u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1418,(R (R Z7282 u64 64) u128 128),Z1418,Z1418⟩,(R u113 Z2605 113),Z3760⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z5584 u23 23) u87 87),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R Z1672 u92 92),Z7423,(R Z1672 u92 92),(R Z1672 u92 92)⟩,Z2816,Z4292⟩,⟨⟨(R Z985 u87 87),(R Z6819 u92 92),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u8 Z2058 8),(R Z7658 u30 30),(R u8 Z2058 8),(R u8 Z2058 8)⟩,(R u43 Z3018 43),(R (R Z4969 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5181 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1145,(R (R Z7035 u64 64) u128 128),Z1145,Z1145⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3496⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R (R Z5426 u23 23) u87 87),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R u93 Z1495 93),(R (R Z7310 u16 16) u92 92),(R u93 Z1495 93),(R u93 Z1495 93)⟩,Z2671,Z3817⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5758,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1782 u102 102),(R (R Z7482 u64 64) u128 128),(R Z1782 u102 102),(R Z1782 u102 102)⟩,Z2850,(R (R Z4420 u23 23) u87 87)⟩,⟨⟨Z1002,Z6905,Z1002,Z1002⟩,⟨(R (R Z2097 u72 72) u102 102),(R Z7693 u92 92),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,(R u109 Z3139 109),Z5018⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5213,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1250 u72 72) u87 87),(R Z7176 u16 16),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,(R u113 Z2513 113),Z3613⟩,⟨⟨(R u8 Z366 8),Z5506,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u93 Z1549 93),(R Z7341 u16 16),(R u93 Z1549 93),(R u93 Z1549 93)⟩,(R u113 Z2713 113),Z3876⟩,⟨⟨Z813,Z5853,Z813,Z813⟩,⟨(R u45 (R u38 Z1892 38) 45),Z7574,(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,Z2885,Z4692⟩,⟨⟨Z1031,(R Z6928 u16 16),Z1031,Z1031⟩,⟨(R u43 Z2222 43),(R (R (R Z7753 u64 64) u92 92) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3203,(R Z5070 u78 78)⟩⟩,⟨⟨⟨Z161,Z5268,Z161,Z161⟩,⟨(R u26 Z1327 26),(R Z7229 u30 30),(R u26 Z1327 26),(R u26 Z1327 26)⟩,(R u113 Z2549 113),Z3671⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z5550 u23 23) u87 87),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u93 Z1610 93),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u93 Z1610 93),(R u93 Z1610 93)⟩,Z2771,(R Z4124 u78 78)⟩,⟨⟨Z906,(R Z6732 u16 16),Z906,Z906⟩,⟨Z2025,(R (R Z7622 u64 64) u128 128),Z2025,Z2025⟩,(R u26 Z2965 26),(R (R Z4923 u23 23) u87 87)⟩,⟨⟨Z1095,(R (R Z6970 u64 64) u128 128),Z1095,Z1095⟩,⟨(R u45 Z2307 45),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R (R (R Z3262 u111 111) u123 123) u128 128),(R Z5099 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5155 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1132,(R Z7007 u30 30),Z1132,Z1132⟩,⟨(R u45 Z2339 45),(R (R Z7851 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3452⟩,⟨⟨(R u65 Z237 65),Z5377,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1423,Z7287,Z1423,Z1423⟩,Z2646,Z3764⟩,⟨⟨(R u108 Z609 108),Z5666,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R (R Z1676 u92 92) u128 128),(R (R Z7433 u64 64) u128 128),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,Z2834,(R (R Z4382 u23 23) u87 87)⟩,⟨⟨Z990,Z6835,Z990,Z990⟩,⟨(R u38 Z2063 38),Z7673,(R u38 Z2063 38),(R u38 Z2063 38)⟩,(R (R Z3075 u44 44) u64 64),(R (R Z4974 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5185 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u8 Z1215 8),(R Z7055 u16 16),(R u8 Z1215 8),(R u8 Z1215 8)⟩,(R (R Z2485 u111 111) u128 128),Z3506⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R Z5430 u23 23) u87 87),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u93 Z1500 93),(R Z7320 u16 16),(R u93 Z1500 93),(R u93 Z1500 93)⟩,Z2675,Z3830⟩,⟨⟨(R Z746 u16 16),Z5779,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1853,(R Z7502 u92 92),Z1853,Z1853⟩,Z2859,Z4506⟩,⟨⟨Z1006,Z6913,Z1006,Z1006⟩,⟨(R (R Z2101 u72 72) u102 102),Z7718,(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,(R u109 (R u93 Z3147 93) 109),Z5048⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5223 u23 23) u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1292 93),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u113 Z2518 113),Z3617⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R Z5527 u23 23) u87 87),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1572,(R (R (R Z7352 u16 16) u64 64) u128 128),Z1572,Z1572⟩,(R u113 Z2720 113),Z3880⟩,⟨⟨(R Z826 u78 78),Z5864,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u38 Z1955 38),Z7584,(R u38 Z1955 38),(R u38 Z1955 38)⟩,(R Z2890 u128 128),(R Z4906 u78 78)⟩,⟨⟨Z1038,Z6935,Z1038,Z1038⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z7760 u92 92),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,(R Z3207 u128 128),(R Z5076 u78 78)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5276,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1362,Z7236,Z1362,Z1362⟩,(R u113 Z2553 113),Z3684⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z5572 u23 23) u87 87),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R Z1623 u87 87),(R (R (R Z7397 u16 16) u64 64) u128 128),(R Z1623 u87 87),(R Z1623 u87 87)⟩,(R Z2781 u102 102),(R Z4142 u78 78)⟩,⟨⟨(R Z931 u90 90),Z6760,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R (R Z2043 u99 99) u111 111),(R (R Z7632 u64 64) u128 128),(R (R Z2043 u99 99) u111 111),(R (R Z2043 u99 99) u111 111)⟩,Z2983,Z4933⟩,⟨⟨Z1101,Z6975,Z1101,Z1101⟩,⟨(R u109 Z2315 109),(R (R Z7826 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3325,(R (R (R Z5106 u23 23) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5162 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1136,Z7016,Z1136,Z1136⟩,(R (R Z2381 u78 78) u102 102),Z3458⟩,⟨⟨(R u38 (R u8 Z262 8) 38),Z5409,(R u38 (R u8 Z262 8) 38),(R u38 (R u8 Z262 8) 38)⟩,⟨(R u26 Z1427 26),(R Z7295 u16 16),(R u26 Z1427 26),(R u26 Z1427 26)⟩,Z2650,Z3773⟩,⟨⟨(R u45 Z625 45),Z5671,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z7448 u92 92),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R Z2838 u87 87),(R (R Z4400 u23 23) u87 87)⟩,⟨⟨Z994,(R (R Z6862 u64 64) u128 128),Z994,Z994⟩,⟨(R u8 Z2067 8),Z7678,(R u8 Z2067 8),(R u8 Z2067 8)⟩,(R (R (R Z3100 u92 92) u123 123) u128 128),(R (R Z4978 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5190 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u8 Z1220 8),(R (R (R Z7136 u64 64) u92 92) u128 128),(R u8 Z1220 8),(R u8 Z1220 8)⟩,(R u49 Z2505 49),Z3525⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z5452,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u93 Z1507 93),(R Z7327 u16 16),(R u93 Z1507 93),(R u93 Z1507 93)⟩,Z2679,Z3859⟩,⟨⟨Z752,Z5786,Z752,Z752⟩,⟨(R Z1863 u44 44),(R (R (R Z7530 u64 64) u92 92) u128 128),(R Z1863 u44 44),(R Z1863 u44 44)⟩,Z2869,Z4584⟩,⟨⟨Z1016,(R Z6918 u16 16),Z1016,Z1016⟩,⟨(R Z2176 u44 44),Z7725,(R Z2176 u44 44),(R Z2176 u44 44)⟩,(R Z3179 u64 64),Z5055⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5230 u23 23) u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 Z1310 26),Z7216,(R u26 Z1310 26),(R u26 Z1310 26)⟩,(R u49 Z2523 49),Z3633⟩,⟨⟨(R u65 Z440 65),(R (R Z5531 u23 23) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1591,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z1591,Z1591⟩,(R u38 Z2748 38),Z3885⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u38 Z1964 38),(R Z7593 u92 92),(R u38 Z1964 38),(R u38 Z1964 38)⟩,(R u113 Z2937 113),(R Z4912 u78 78)⟩,⟨⟨(R (R Z1063 u23 23) u29 29),Z6944,(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R (R (R Z7765 u64 64) u92 92) u128 128),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3211,(R Z5083 u78 78)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5310,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R Z1407 u75 75) u92 92),(R Z7250 u92 92),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,(R u113 Z2557 113),Z3712⟩,⟨⟨(R u43 Z525 43),(R (R Z5576 u23 23) u87 87),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z7409,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R Z2785 u102 102),(R Z4168 u78 78)⟩,⟨⟨(R Z957 u23 23),(R (R (R Z6778 u16 16) u64 64) u128 128),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z2049,Z7640,Z2049,Z2049⟩,(R Z2995 u90 90),Z4940⟩,⟨⟨Z1108,(R Z6982 u92 92),Z1108,Z1108⟩,⟨(R u109 Z2326 109),Z7833,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3351,(R (R (R Z5111 u23 23) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5174 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1140,(R (R Z7026 u64 64) u128 128),Z1140,Z1140⟩,(R u45 (R u43 Z2395 43) 45),Z3467⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z5415,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1432,(R Z7303 u16 16),Z1432,Z1432⟩,Z2654,Z3795⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5705,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1755,(R Z7457 u30 30),Z1755,Z1755⟩,Z2843,(R (R Z4414 u23 23) u87 87)⟩,⟨⟨Z998,(R Z6892 u30 30),Z998,Z998⟩,⟨Z2081,(R (R Z7684 u64 64) u128 128),Z2081,Z2081⟩,(R u45 Z3117 45),Z5000⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5198,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1240,(R (R Z7166 u64 64) u128 128),Z1240,Z1240⟩,(R u113 Z2509 113),Z3551⟩,⟨⟨(R u8 Z359 8),Z5500,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u93 Z1516 93),(R Z7332 u16 16),(R u93 Z1516 93),(R u93 Z1516 93)⟩,(R u49 Z2694 49),Z3866⟩,⟨⟨(R Z774 u111 111),Z5798,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1879,(R (R Z7560 u64 64) u128 128),Z1879,Z1879⟩,Z2876,Z4673⟩,⟨⟨Z1022,(R (R Z6923 u16 16) u30 30),Z1022,Z1022⟩,⟨Z2200,(R (R Z7731 u64 64) u128 128),Z2200,Z2200⟩,(R (R Z3184 u30 30) u64 64),(R Z5061 u78 78)⟩⟩,⟨⟨⟨(R u8 Z152 8),(R (R Z5234 u23 23) u87 87),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u26 Z1317 26),Z7225,(R u26 Z1317 26),(R u26 Z1317 26)⟩,(R u49 Z2527 49),Z3652⟩,⟨⟨(R u26 Z475 26),(R (R Z5546 u23 23) u87 87),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u93 Z1602 93),(R Z7377 u16 16),(R u93 Z1602 93),(R u93 Z1602 93)⟩,Z2756,Z4084⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6717,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1996,(R Z7601 u30 30),Z1996,Z1996⟩,Z2949,(R Z4917 u78 78)⟩,⟨⟨(R (R Z1068 u23 23) u29 29),Z6960,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,(R Z3236 u64 64),(R Z5087 u78 78)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5330 u23 23) u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1414 26),(R Z7263 u30 30),(R u26 Z1414 26),(R u26 Z1414 26)⟩,(R u49 Z2579 49),Z3719⟩,⟨⟨Z579,(R (R Z5580 u23 23) u87 87),Z579,Z579⟩,⟨Z1653,(R Z7413 u92 92),Z1653,Z1653⟩,Z2801,Z4232⟩,⟨⟨Z971,(R (R Z6792 u64 64) u128 128),Z971,Z971⟩,⟨(R u38 (R u8 Z2053 8) 38),(R Z7649 u92 92),(R u38 (R u8 Z2053 8) 38),(R u38 (R u8 Z2053 8) 38)⟩,(R u43 Z3005 43),(R (R Z4952 u23 23) u87 87)⟩,⟨⟨Z1124,(R (R Z6991 u64 64) u128 128),Z1124,Z1124⟩,⟨(R u45 (R u38 Z2331 38) 45),(R (R Z7839 u64 64) u128 128),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,Z3397,(R Z5128 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22064 ok22064)
